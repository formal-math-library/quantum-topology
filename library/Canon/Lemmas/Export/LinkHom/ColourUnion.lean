/-
Colour values of disjoint unions and renamed cobordisms.
-/
import Canon.Lemmas.BarNatan.Union.Entry
import Canon.Lemmas.Export.LinkHom.ColourGluing

/-!
# Colour values of disjoint unions

The values between colourings are multiplicative: the value of a disjoint union of cobordisms
between the colourings of the two parts is the product of the two values.  Renaming the loops of
the ends renames the colours.  So the value of a combination of cobordisms, each placed beside one
fixed cobordism, is the product of the value of the combination and the value of that cobordism.

## Main results

* `Export.cobordismValue_disjointUnion`;
* `Export.cobordismValue_transport`;
* `Export.colourValue_mapDomain`: values of combinations follow those of their cobordisms.
-/

open CategoryTheory Finset

namespace Export

open BarNatan BarNatan.Cobordism

/-- The factor of the image of a set of ports is the factor of the set in the colours read
back. -/
theorem componentValue_map {α β : Type*} (f : α ↪ β) (col : β → Bool) (w : ℤ) (K : Finset α) :
    componentValue col w (K.map f) = componentValue (col ∘ f) w K := by
  unfold componentValue
  refine sum_congr rfl fun b _ => if_congr ?_ rfl rfl
  simp

variable {O O' P P' A A' B B' : Smoothing 0}

/-- Renamed loops keep the value, between the renamed colours. -/
theorem cobordismValue_transport (a : O.Iso P) (b : O'.Iso P') (x : P.Loop → Bool)
    (y : P'.Loop → Bool) (C : Cobordism O O') :
    cobordismValue x y (C.transport a b) = cobordismValue (x ∘ a.loop) (y ∘ b.loop) C := by
  set e := (portEquiv a b).toEmbedding
  have himg : univ.image (C.transport a b).cls =
      (univ.image C.cls).map ⟨Finset.map e, Finset.map_injective e⟩ := by
    rw [map_eq_image, image_image, ← univ_map_equiv_to_embedding (portEquiv a b), map_eq_image,
      image_image]
    refine image_congr fun p _ => ?_
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, e,
      transport_cls, Equiv.symm_apply_apply]
  rw [cobordismValue_eq, cobordismValue_eq, himg, prod_map, transport_closed]
  refine congrArg₂ (· * ·) (prod_congr rfl fun K _ => ?_) rfl
  have hsup : (K.map e).sup (C.transport a b).genus = K.sup C.genus := by
    rw [sup_map]
    refine sup_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, transport_genus, e, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply]
  have hcol : portColour x y ∘ e = portColour (x ∘ a.loop) (y ∘ b.loop) := by
    funext p
    rcases p with i | l | l
    exacts [i.elim0, rfl, rfl]
  simp only [Function.Embedding.coeFn_mk]
  rw [componentValue_map, hsup, partWeight_map, hcol]

/-- **Values of disjoint unions multiply.** -/
theorem cobordismValue_disjointUnion (x : A.Loop → Bool) (y : B.Loop → Bool)
    (x' : A'.Loop → Bool) (y' : B'.Loop → Bool) (C : Cobordism A A') (D : Cobordism B B') :
    cobordismValue (O := A.union B) (O' := A'.union B') (Sum.elim x y) (Sum.elim x' y')
        (C.disjointUnion D) =
      cobordismValue x x' C * cobordismValue y y' D := by
  set el : Finset (Port A A') ↪ Finset (Port (A.union B) (A'.union B')) :=
    ⟨Finset.map (leftPort A A' B B'), Finset.map_injective _⟩
  set er : Finset (Port B B') ↪ Finset (Port (A.union B) (A'.union B')) :=
    ⟨Finset.map (rightPort A A' B B'), Finset.map_injective _⟩
  have hdisj : Disjoint ((univ.image C.cls).map el) ((univ.image D.cls).map er) := by
    rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨_, hp, rfl⟩ := mem_map.1 hK
    obtain ⟨p, -, rfl⟩ := mem_image.1 hp
    obtain ⟨_, -, hr⟩ := mem_map.1 hK'
    have hmem : leftPort A A' B B' p ∈ el (C.cls p) :=
      mem_map_of_mem _ ((mem_cls C).2 (C.rel.refl p))
    rw [← hr] at hmem
    obtain ⟨q, -, hq⟩ := mem_map.1 hmem
    simpa [unionSide_leftPort, unionSide_rightPort] using congrArg (unionSide A A' B B') hq
  have himg : univ.image (C.disjointUnion D).cls =
      ((univ.image C.cls).map el).disjUnion ((univ.image D.cls).map er) hdisj := by
    ext K
    simp only [mem_disjUnion, mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      rcases exists_leftPort_or_rightPort z with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨_, ⟨p, rfl⟩, (cls_leftPort C D p).symm⟩
      · exact Or.inr ⟨_, ⟨p, rfl⟩, (cls_rightPort C D p).symm⟩
    · rintro (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
      · exact ⟨_, cls_leftPort C D p⟩
      · exact ⟨_, cls_rightPort C D p⟩
  have hl : portColour (O := A.union B) (O' := A'.union B') (Sum.elim x y) (Sum.elim x' y') ∘
      leftPort A A' B B' = portColour x x' := by
    funext p
    rcases p with i | l | l
    exacts [i.elim0, rfl, rfl]
  have hr : portColour (O := A.union B) (O' := A'.union B') (Sum.elim x y) (Sum.elim x' y') ∘
      rightPort A A' B B' = portColour y y' := by
    funext p
    rcases p with i | l | l
    exacts [i.elim0, rfl, rfl]
  refine (cobordismValue_eq (O := A.union B) (O' := A'.union B') _ _ _).trans ?_
  rw [cobordismValue_eq, cobordismValue_eq, himg, prod_disjUnion, prod_map,
    prod_map, disjointUnion_closed, Multiset.map_add, Multiset.prod_add, mul_mul_mul_comm]
  congr 2
  · refine prod_congr rfl fun K _ => ?_
    have hsup : (K.map (leftPort A A' B B')).sup (C.disjointUnion D).genus = K.sup C.genus := by
      rw [sup_map]
      refine sup_congr rfl fun p _ => ?_
      rw [Function.comp_apply, disjointUnion_genus, unionSide_leftPort, Sum.elim_inl]
    simp only [el, Function.Embedding.coeFn_mk]
    rw [componentValue_map, hsup, partWeight_leftPort, hl]
  · refine prod_congr rfl fun K _ => ?_
    have hsup : (K.map (rightPort A A' B B')).sup (C.disjointUnion D).genus = K.sup D.genus := by
      rw [sup_map]
      refine sup_congr rfl fun p _ => ?_
      rw [Function.comp_apply, disjointUnion_genus, unionSide_rightPort, Sum.elim_inr]
    simp only [er, Function.Embedding.coeFn_mk]
    rw [componentValue_map, hsup, partWeight_rightPort, hr]

/-- The sum of the values along a map that multiplies values by `c`. -/
private theorem sum_mapDomain_cobordismValue {x : O.Loop → Bool} {y : O'.Loop → Bool}
    {x₁ : P.Loop → Bool} {y₁ : P'.Loop → Bool} {c : GaussianInt}
    (f : Cobordism O O' → Cobordism P P')
    (hf : ∀ C, cobordismValue x₁ y₁ (f C) = cobordismValue x y C * c)
    (z : Cobordism O O' →₀ ℤ) :
    ((Finsupp.mapDomain f z).sum fun C r => r • cobordismValue x₁ y₁ C) =
      (z.sum fun C r => r • cobordismValue x y C) * c := by
  rw [Finsupp.sum_mapDomain_index (h := fun C r => r • cobordismValue x₁ y₁ C)
    (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _]
  simp only [Finsupp.sum, Finset.sum_mul, hf, smul_mul_assoc]

/-- A combination of cobordisms carried along a map that multiplies values by `c` has its value
multiplied by `c`. -/
theorem colourValue_mapDomain {x : O.Loop → Bool} {y : O'.Loop → Bool} {x₁ : P.Loop → Bool}
    {y₁ : P'.Loop → Bool} {c : GaussianInt} (f : Cobordism O O' → Cobordism P P')
    (hf : ∀ C, cobordismValue x₁ y₁ (f C) = cobordismValue x y C * c)
    (z : Cob3.freeOf O ⟶ Cob3.freeOf O') :
    colourValue x₁ y₁ ((Finsupp.mapDomain f (z : Cobordism O O' →₀ ℤ) : Cobordism P P' →₀ ℤ) :
        Cob3.freeOf P ⟶ Cob3.freeOf P') =
      colourValue x y z * c :=
  sum_mapDomain_cobordismValue f hf z

end Export
