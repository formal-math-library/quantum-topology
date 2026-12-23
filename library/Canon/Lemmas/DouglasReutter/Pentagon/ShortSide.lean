/-
The composites along the short side of the pentagon.
-/
import Canon.DouglasReutter.PentagonComposition
import Canon.Lemmas.Bicategory.Semistrict.InterchangeLoop
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace

/-!
# Composition along the short side of the pentagon

In a prefusion 2-category with a pivotal structure the composites along the short side of the
pentagon, over a family `g` of 1-morphisms on the triangle `024` containing every simple one up to
isomorphism, span the 2-morphisms from `[((012)3)4]` to `[0(1(234))]`, and the composites in the
two directions pair to the product of the two pairings, divided by the dimension of `g`: the map
`SC₊` is invertible with inverse `dim [024] • SC₋∨` (Lemma 4.3.7 of Douglas and Reutter).

## Main results

* `DouglasReutter.tracePairing_composeShort_eq_zero`,
  `DouglasReutter.dim_mul_tracePairing_composeShort`: the pairing of the two composites.
* `DouglasReutter.mem_span_composeShortPos`: the composites span.
* `DouglasReutter.eq_sum_composeShortPos`: the expansion of a 2-morphism in them.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Whisker

variable {M : SemistrictMonoidal B} {P : M.PlanarPivotal} (S : Pivotal P) {a b c : B}

/-- The back trace of a 2-endomorphism whiskered by the identity of an equality of objects. -/
theorem backTrace_eqToHom_whiskerLeft (e : a = b) {f : b ⟶ c} (α : f ⟶ f) :
    S.backTrace (eqToHom e ◁ α) = S.backTrace α := by
  subst e
  rw [show eqToHom rfl = 𝟙 a from rfl, id_whiskerLeft, S.backTrace_comp_comm, Category.assoc]
  simp

/-- The back trace of a 2-endomorphism conjugated along an equality of 1-morphisms. -/
theorem backTrace_eqToHom_conj {f g : a ⟶ b} (e : f = g) (α : g ⟶ g) :
    S.backTrace (eqToHom e ≫ α ≫ eqToHom e.symm) = S.backTrace α := by
  subst e
  simp

omit [Bicategory.Strict B] in
/-- A 2-morphism between 1-morphisms composed with the identity of an equality of objects is
whiskered by it. -/
theorem exists_eq_eqToHom_whiskerLeft (e : a = b) {f g : b ⟶ c}
    (φ : eqToHom e ≫ f ⟶ eqToHom e ≫ g) : ∃ ψ : f ⟶ g, φ = eqToHom e ◁ ψ := by
  subst e
  refine ⟨(λ_ f).inv ≫ (φ : 𝟙 a ≫ f ⟶ 𝟙 a ≫ g) ≫ (λ_ g).hom, ?_⟩
  change _ = 𝟙 a ◁ _
  simp only [id_whiskerLeft, Category.assoc, Iso.hom_inv_id_assoc]
  exact ((Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (Iso.hom_inv_id (λ_ g))).trans (Category.comp_id φ))).symm

end Whisker

section Square

variable {a b c d e : B} {p : a ⟶ b} {r : b ⟶ d} {f : a ⟶ c} {p' : c ⟶ d}
  (ψ : f ≫ p' ≅ p ≫ r)

/-- The composite of a 2-morphism into `r ≫ g`, the square and one out of `p' ≫ g`. -/
abbrev crossPos {A : b ⟶ e} {C : c ⟶ e} {g : d ⟶ e} (x : A ⟶ r ≫ g) (y : p' ≫ g ⟶ C) :
    p ≫ A ⟶ f ≫ C :=
  p ◁ x ⊗≫ ψ.inv ▷ g ⊗≫ f ◁ y

/-- The composite in the opposite direction. -/
abbrev crossNeg {A : b ⟶ e} {C : c ⟶ e} {g : d ⟶ e} (x : r ≫ g ⟶ A) (y : C ⟶ p' ≫ g) :
    f ≫ C ⟶ p ≫ A :=
  f ◁ y ⊗≫ ψ.hom ▷ g ⊗≫ p ◁ x

omit [Bicategory.Strict B] in
/-- A 2-morphism of the middle 1-morphism passes from one half to the other. -/
theorem crossPos_comp_middle {A : b ⟶ e} {C : c ⟶ e} {g g' : d ⟶ e} (x : A ⟶ r ≫ g)
    (u : g ⟶ g') (y : p' ≫ g' ⟶ C) :
    crossPos ψ (x ≫ r ◁ u) y = crossPos ψ x (p' ◁ u ≫ y) := by
  calc
    _ = p ◁ x ⊗≫ ((p ≫ r) ◁ u ≫ ψ.inv ▷ g') ⊗≫ f ◁ y := by bicategory
    _ = p ◁ x ⊗≫ (ψ.inv ▷ g ≫ (f ≫ p') ◁ u) ⊗≫ f ◁ y := by rw [whisker_exchange]
    _ = _ := by bicategory

omit [Bicategory.Strict B] in
/-- The composite of the two directions. -/
theorem crossPos_comp_crossNeg {A : b ⟶ e} {C : c ⟶ e} {g g' : d ⟶ e} (x : A ⟶ r ≫ g)
    (y : p' ≫ g ⟶ C) (x' : r ≫ g' ⟶ A) (y' : C ⟶ p' ≫ g') :
    crossPos ψ x y ≫ crossNeg ψ x' y' =
      p ◁ x ≫ (𝟙 (p ≫ r ≫ g) ⊗≫ ψ.inv ▷ g ⊗≫ f ◁ (y ≫ y') ⊗≫ ψ.hom ▷ g' ⊗≫
        𝟙 (p ≫ r ≫ g')) ≫ p ◁ x' := by
  bicategory

end Square

variable [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)
  {O O' Q Q' Z : B} (t : O ⟶ O') (f : Q ⟶ Q') {A : M.tensorObj O' Q ⟶ Z}
  {C : M.tensorObj O Q' ⟶ Z}

include h in
/-- The composite along the square is bilinear. -/
theorem exists_crossPos₂ (g : M.tensorObj O' Q' ⟶ Z) :
    ∃ L : (A ⟶ (M.tensorLeft O').obj f ≫ g) →ₗ[k] ((M.tensorRight Q').obj t ≫ g ⟶ C) →ₗ[k]
        ((M.tensorRight Q).obj t ≫ A ⟶ (M.tensorLeft O).obj f ≫ C),
      ∀ x y, L x y = crossPos (M.interchange t f) x y := by
  have := h.locallyLinear
  refine ⟨LinearMap.mk₂ k (crossPos (M.interchange t f)) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;>
    intros <;>
    simp only [crossPos, bicategoricalComp, LocallyLinear.whiskerLeft_add (k := k),
      LocallyLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul]

include h in
/-- The composites with every middle 1-morphism from a complete family span. -/
theorem mem_span_crossPos {P : M.PlanarPivotal} {ι : Type*}
    (G : ι → (M.tensorObj O' Q' ⟶ Z)) (hG : ∀ g : M.tensorObj O' Q' ⟶ Z, Simple g →
      ∃ i, Nonempty (g ≅ G i))
    (φ : (M.tensorRight Q).obj t ≫ A ⟶ (M.tensorLeft O).obj f ≫ C) :
    φ ∈ Submodule.span k {φ' | ∃ (i : ι) (x : A ⟶ (M.tensorLeft O').obj f ≫ G i)
      (y : (M.tensorRight Q').obj t ≫ G i ⟶ C), φ' = crossPos (M.interchange t f) x y} := by
  have := h.locallyLinear
  have := (h.isFiniteSemisimpleCategory (M.tensorObj O' Q') Z).toIsSemisimpleCategory
  obtain ⟨m, hm⟩ := P.exists_eq_interchange_crossing t f φ
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ :=
    IsPresemisimple.isSemisimpleObject ((M.tensorLeft O').obj (P.dual f) ≫ A)
  choose j hj using fun l => hG (S l) (hS l)
  have hsum : ∑ l, (e.inv ≫ b.π l ≫ (hj l).some.hom) ≫ (hj l).some.inv ≫ b.ι l ≫ e.hom =
      𝟙 ((M.tensorLeft O').obj (P.dual f) ≫ A) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _)]
    rw [← Preadditive.sum_comp, Limits.IsBilimit.total hb]
    simp
  have hφ : φ = crossPos (M.interchange t f) (𝟙 A ⊗≫ P.leftUnit f O' ▷ A ⊗≫
      𝟙 ((M.tensorLeft O').obj f ≫ (M.tensorLeft O').obj (P.dual f) ≫ A))
      ((M.tensorRight Q').obj t ◁ (∑ l, (e.inv ≫ b.π l ≫ (hj l).some.hom) ≫
        (hj l).some.inv ≫ b.ι l ≫ e.hom) ≫ m) := by
    rw [hsum, whiskerLeft_id]
    exact hm.trans (congrArg (crossPos _ _) (Category.id_comp m).symm)
  obtain ⟨L, hL⟩ := exists_crossPos₂ h t f ((M.tensorLeft O').obj (P.dual f) ≫ A)
    (A := A) (C := C)
  let F : ((M.tensorLeft O').obj (P.dual f) ≫ A ⟶ (M.tensorLeft O').obj (P.dual f) ≫ A) →+
      ((M.tensorRight Q').obj t ≫ (M.tensorLeft O').obj (P.dual f) ≫ A ⟶ C) :=
    AddMonoidHom.mk' (fun u => (M.tensorRight Q').obj t ◁ u ≫ m) fun u v => by
      rw [LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp]
  rw [hφ, ← hL]
  change L _ (F _) ∈ _
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun l _ => Submodule.subset_span ?_
  refine ⟨j l, (𝟙 A ⊗≫ P.leftUnit f O' ▷ A ⊗≫
      𝟙 ((M.tensorLeft O').obj f ≫ (M.tensorLeft O').obj (P.dual f) ≫ A)) ≫
      (M.tensorLeft O').obj f ◁ (e.inv ≫ b.π l ≫ (hj l).some.hom),
    (M.tensorRight Q').obj t ◁ ((hj l).some.inv ≫ b.ι l ≫ e.hom) ≫ m, ?_⟩
  rw [crossPos_comp_middle, hL]
  refine congrArg (crossPos _ _) ?_
  simp only [F, AddMonoidHom.mk'_apply, whiskerLeft_comp, Category.assoc]

variable [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P)

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The trace of a composite of the two directions is that of the two partial loops. -/
theorem backTrace_crossPos_comp_crossNeg {g g' : M.tensorObj O' Q' ⟶ Z}
    (x : A ⟶ (M.tensorLeft O').obj f ≫ g) (y : (M.tensorRight Q').obj t ≫ g ⟶ C)
    (x' : (M.tensorLeft O').obj f ≫ g' ⟶ A) (y' : C ⟶ (M.tensorRight Q').obj t ≫ g') :
    S.backTrace (crossPos (M.interchange t f) x y ≫ crossNeg (M.interchange t f) x' y') =
      S.backTrace (partialLoop (P.unitL ((M.tensorRight Q').obj t))
          (P.adj ((M.tensorRight Q').obj t)).counit (y ≫ y') ≫
        partialLoop (P.unitL ((M.tensorLeft O').obj f))
          (P.adj ((M.tensorLeft O').obj f)).counit (x' ≫ x)) := by
  rw [crossPos_comp_crossNeg, S.backTrace_comp_comm, Category.assoc, ← whiskerLeft_comp,
    ← S.backTrace_rightTrace, P.toPlanarPivotal.rightTrace_eq_rightTrace_partialLoop,
    partialLoop_comp_whiskerLeft, P.partialLoop_interchange,
    P.toPlanarPivotal.rightTrace_eq_rightTrace_partialLoop, partialLoop_whiskerLeft_comp,
    S.backTrace_rightTrace]

include h in
/-- Composites through non-isomorphic simple 1-morphisms pair to zero. -/
theorem backTrace_crossPos_comp_crossNeg_eq_zero {g g' : M.tensorObj O' Q' ⟶ Z} [Simple g]
    [Simple g'] (hne : IsEmpty (g ≅ g')) (x : A ⟶ (M.tensorLeft O').obj f ≫ g)
    (y : (M.tensorRight Q').obj t ≫ g ⟶ C) (x' : (M.tensorLeft O').obj f ≫ g' ⟶ A)
    (y' : C ⟶ (M.tensorRight Q').obj t ≫ g') :
    h.endUnitEquiv
      (S.backTrace (crossPos (M.interchange t f) x y ≫ crossNeg (M.interchange t f) x' y')) =
      0 := by
  have := (h.isFiniteSemisimpleCategory (M.tensorObj O' Q') Z).toIsSemisimpleCategory
  rw [backTrace_crossPos_comp_crossNeg]
  have hc : ∀ u : g ⟶ g', u = 0 := fun u => by
    by_contra hu
    have := IsPresemisimple.isIso_of_simple hu
    exact hne.false (asIso u)
  rw [hc (partialLoop _ _ _), Limits.zero_comp]
  have h0 := h.backTrace_smul S (0 : k) (0 : g ⟶ g)
  rw [zero_smul, zero_smul] at h0
  rw [h0]
  exact map_zero _

include h in
/-- Composites through one simple 1-morphism pair to the product of the pairings of their
halves, divided by its dimension. -/
theorem dim_mul_backTrace_crossPos_comp_crossNeg {g : M.tensorObj O' Q' ⟶ Z} [Simple g]
    (x : A ⟶ (M.tensorLeft O').obj f ≫ g) (y : (M.tensorRight Q').obj t ≫ g ⟶ C)
    (x' : (M.tensorLeft O').obj f ≫ g ⟶ A) (y' : C ⟶ (M.tensorRight Q').obj t ≫ g) :
    h.dim S g * h.endUnitEquiv
      (S.backTrace (crossPos (M.interchange t f) x y ≫ crossNeg (M.interchange t f) x' y')) =
      h.endUnitEquiv (S.backTrace (x ≫ x')) * h.endUnitEquiv (S.backTrace (y ≫ y')) := by
  rw [backTrace_crossPos_comp_crossNeg]
  set c := partialLoop (P.unitL ((M.tensorRight Q').obj t))
    (P.adj ((M.tensorRight Q').obj t)).counit (y ≫ y') with hc
  set c' := partialLoop (P.unitL ((M.tensorLeft O').obj f))
    (P.adj ((M.tensorLeft O').obj f)).counit (x' ≫ x) with hc'
  have hy : S.backTrace (y ≫ y') = S.backTrace c := by
    rw [← S.backTrace_rightTrace, P.toPlanarPivotal.rightTrace_eq_rightTrace_partialLoop,
      S.backTrace_rightTrace]
  have hx : S.backTrace (x ≫ x') = S.backTrace c' := by
    rw [S.backTrace_comp_comm, ← S.backTrace_rightTrace,
      P.toPlanarPivotal.rightTrace_eq_rightTrace_partialLoop, S.backTrace_rightTrace]
  obtain ⟨s, hs⟩ := h.exists_eq_smul_id g c
  obtain ⟨s', hs'⟩ := h.exists_eq_smul_id g c'
  rw [hx, hy, hs, hs', Linear.smul_comp, Category.id_comp, h.backTrace_smul, h.backTrace_smul,
    h.backTrace_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  change h.dim S g * (s * (s' * h.dim S g)) = s' * h.dim S g * (s * h.dim S g)
  ring

section Pentagon

variable {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)
  {g g' : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄}

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The second half of the short side starts, along associativity, with `t₀₁₂ ⊠ O₂₄`. -/
theorem assoc_comp_assocLeft (g : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) :
    eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ≫ assocLeft M t₀₁₂ g =
      (M.tensorRight O₂₄).obj t₀₁₂ ≫ g := by
  simp [assocLeft]

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The positive composite is a composite along the square, conjugated. -/
theorem composeShortPos_eq (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ g)
    (a₃ : assocLeft M t₀₁₂ g ⟶ assocRight M t₁₂₄ t₀₁₄) :
    ∃ (h₁ : _ = _) (h₂ : _ = _),
      composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ a₁ a₃ =
        eqToHom h₁ ≫ (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
          crossPos (M.interchange t₀₁₂ t₂₃₄) (g := g) a₁
            (eqToHom (assoc_comp_assocLeft t₀₁₂ g).symm ≫
              eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ◁ a₃)) ≫ eqToHom h₂ := by
  have hY : eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) =
      eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫
          eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) := by
    rw [M.tensorLeft_tensorLeft_obj_eq, eqToHom_trans_assoc]
  have hw := whiskerLeft_congr hY a₃
  refine ⟨(pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄).symm, ?_, ?_⟩
  · rw [pentagon_eq₃]
    simp only [Category.assoc, M.tensorLeft_tensorLeft_obj_eq, eqToHom_trans_assoc]
  · simp only [comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hw
    replace hw := (comp_eqToHom_iff _ _ _).1 ((eqToHom_comp_iff _ _ _).1 hw)
    simp [composeShortPos, crossPos, bicategoricalComp, Strict.associator_eqToIso, hw]
    rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The negative composite is a composite along the square, conjugated. -/
theorem composeShortNeg_eq (b₁ : assocRight M t₂₃₄ g ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ g) :
    ∃ (h₁ : _ = _) (h₂ : _ = _),
      composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ b₁ b₃ =
        eqToHom h₁ ≫ (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
          crossNeg (M.interchange t₀₁₂ t₂₃₄) (g := g) b₁
            (eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ◁ b₃ ≫
              eqToHom (assoc_comp_assocLeft t₀₁₂ g))) ≫ eqToHom h₂ := by
  have hY : eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) =
      eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫
          eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) := by
    rw [M.tensorLeft_tensorLeft_obj_eq, eqToHom_trans_assoc]
  have hw := whiskerLeft_congr hY b₃
  refine ⟨?_, pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄, ?_⟩
  · rw [pentagon_eq₃]
    simp only [Category.assoc, M.tensorLeft_tensorLeft_obj_eq, eqToHom_trans_assoc]
  · simp only [comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hw
    replace hw := (comp_eqToHom_iff _ _ _).1 ((eqToHom_comp_iff _ _ _).1 hw)
    simp [composeShortNeg, crossNeg, bicategoricalComp, Strict.associator_eqToIso, hw]
    rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] in
include S in
/-- The trace of the two halves of the second 2-morphism along associativity. -/
theorem backTrace_conj_assocLeft (g : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄)
    (a₃ : assocLeft M t₀₁₂ g ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ g) :
    S.backTrace ((eqToHom (assoc_comp_assocLeft t₀₁₂ g).symm ≫
        eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ◁ a₃) ≫
      eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ◁ b₃ ≫ eqToHom (assoc_comp_assocLeft t₀₁₂ g)) =
      S.backTrace (a₃ ≫ b₃) := by
  rw [Category.assoc, ← whiskerLeft_comp_assoc]
  exact (backTrace_eqToHom_conj S (assoc_comp_assocLeft t₀₁₂ g).symm _).trans
    (backTrace_eqToHom_whiskerLeft S _ _)

omit [∀ a b : B, Preadditive (a ⟶ b)] in
include S in
/-- The trace of the composite of the two sides is that of the composites along the square. -/
theorem backTrace_composeShort (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ g)
    (a₃ : assocLeft M t₀₁₂ g ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₁ : assocRight M t₂₃₄ g' ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ g') :
    S.backTrace (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ a₁ a₃ ≫
        composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g' t₀₃₄ b₁ b₃) =
      S.backTrace (crossPos (M.interchange t₀₁₂ t₂₃₄) (g := g) a₁
          (eqToHom (assoc_comp_assocLeft t₀₁₂ g).symm ≫
            eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ◁ a₃) ≫
        crossNeg (M.interchange t₀₁₂ t₂₃₄) (g := g') b₁
          (eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ◁ b₃ ≫
            eqToHom (assoc_comp_assocLeft t₀₁₂ g'))) := by
  obtain ⟨h₁, h₂, hp⟩ := composeShortPos_eq t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ a₁ a₃
  obtain ⟨h₃, h₄, hn⟩ := composeShortNeg_eq t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ b₁ b₃
  rw [hp, hn]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp_assoc]
  exact (backTrace_eqToHom_conj S h₁ _).trans (backTrace_eqToHom_whiskerLeft S _ _)

include h in
/-- **The short side composites through non-isomorphic simple 1-morphisms pair to zero.** -/
theorem tracePairing_composeShort_eq_zero [Simple g] [Simple g'] (hne : IsEmpty (g ≅ g'))
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ g)
    (a₃ : assocLeft M t₀₁₂ g ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₁ : assocRight M t₂₃₄ g' ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ g') :
    h.tracePairing S _ _ (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g' t₀₃₄ b₁ b₃)
      (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ a₁ a₃) = 0 := by
  change h.endUnitEquiv (S.backTrace (_ ≫ _)) = 0
  rw [backTrace_composeShort]
  exact backTrace_crossPos_comp_crossNeg_eq_zero h _ _ S hne _ _ _ _

include h in
/-- **The short side composites through one simple 1-morphism** pair to the product of the
pairings on the two tetrahedra, divided by its dimension (Lemma 4.3.7). -/
theorem dim_mul_tracePairing_composeShort [Simple g]
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ g)
    (a₃ : assocLeft M t₀₁₂ g ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₁ : assocRight M t₂₃₄ g ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ g) :
    h.dim S g * h.tracePairing S _ _
        (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ b₁ b₃)
        (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ a₁ a₃) =
      h.tracePairing S _ _ b₁ a₁ * h.tracePairing S _ _ b₃ a₃ := by
  change _ * h.endUnitEquiv (S.backTrace (_ ≫ _)) =
    h.endUnitEquiv (S.backTrace (_ ≫ _)) * h.endUnitEquiv (S.backTrace (_ ≫ _))
  rw [backTrace_composeShort, ← backTrace_conj_assocLeft S t₀₁₂ t₁₂₄ t₀₁₄ g a₃ b₃]
  exact dim_mul_backTrace_crossPos_comp_crossNeg h _ _ S _ _ _ _

omit [IsAlgClosed k] in
include h in
/-- The composite along the short side is bilinear. -/
theorem exists_composeShortPos₂ (g : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) :
    ∃ L : (assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ g) →ₗ[k]
        (assocLeft M t₀₁₂ g ⟶ assocRight M t₁₂₄ t₀₁₄) →ₗ[k] _,
      ∀ a₁ a₃, L a₁ a₃ = composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄ a₁ a₃ := by
  have := h.locallyLinear
  refine ⟨LinearMap.mk₂ k (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ g t₀₃₄) ?_ ?_ ?_ ?_,
    fun _ _ => rfl⟩ <;>
    intros <;>
    simp only [composeShortPos, LocallyLinear.whiskerLeft_add (k := k),
      LocallyLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul]

omit [IsAlgClosed k] in
include h in
/-- **The short side composites span**: `SC₊` is surjective. -/
theorem mem_span_composeShortPos (P : M.PlanarPivotal) {ι : Type*}
    (G : ι → (M.tensorObj O₀₂ O₂₄ ⟶ O₀₄))
    (hG : ∀ g : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄, Simple g → ∃ i, Nonempty (g ≅ G i))
    (φ : pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :
    φ ∈ Submodule.span k {φ' | ∃ (i : ι) (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ (G i))
      (a₃ : assocLeft M t₀₁₂ (G i) ⟶ assocRight M t₁₂₄ t₀₁₄),
        φ' = composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ (G i) t₀₃₄ a₁ a₃} := by
  have := h.locallyLinear
  have e₃ : eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫
          eqToHom (M.tensorObj_assoc O₀₁ O₁₂ O₂₄) ≫ assocRight M t₁₂₄ t₀₁₄ =
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ := by
    rw [pentagon_eq₃]
    simp only [Category.assoc, M.tensorLeft_tensorLeft_obj_eq, eqToHom_trans_assoc]
  have e₆ := pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄
  obtain ⟨ψ, hψ⟩ := exists_eq_eqToHom_whiskerLeft (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄)
    (eqToHom e₆ ≫ φ ≫ eqToHom e₃.symm)
  have hφ : φ = eqToHom e₆.symm ≫
      (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ψ) ≫ eqToHom e₃ := by
    rw [← hψ]
    simp
  rw [hφ]
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    (mem_span_crossPos (P := P) h t₀₁₂ t₂₃₄ G hG ψ)
  · rintro _ ⟨i, x, y, rfl⟩
    obtain ⟨a₃, ha₃⟩ := exists_eq_eqToHom_whiskerLeft (M.tensorObj_assoc O₀₁ O₁₂ O₂₄)
      (eqToHom (assoc_comp_assocLeft t₀₁₂ (G i)) ≫ y)
    obtain ⟨h₁, h₂, hp⟩ := composeShortPos_eq t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ (g := G i) x a₃
    refine Submodule.subset_span ⟨i, x, a₃, ?_⟩
    rw [hp, ← ha₃]
    simp
  · have h0 : ∀ {a b c : B} (f : a ⟶ b) (u v : b ⟶ c), f ◁ (0 : u ⟶ v) = 0 := fun f u v => by
      rw [← zero_smul k (0 : u ⟶ v), LocallyLinear.whiskerLeft_smul, zero_smul]
    simp [h0]
  · intro u v _ _ hu hv
    rw [LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add]
    exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    rw [LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ r hu

include h in
/-- **The expansion along the short side**: `dim [024] • SC₋∨` is the inverse of `SC₊`
(Lemma 4.3.7).  Here `G` lists each simple 1-morphism on `024` once up to isomorphism, and the
families `d₁` and `d₃` are dual to the bases `e₁` and `e₃` under the trace pairings. -/
theorem eq_sum_composeShortPos {ι : Type*} [Fintype ι] (G : ι → (M.tensorObj O₀₂ O₂₄ ⟶ O₀₄))
    (hGs : ∀ i, Simple (G i))
    (hG : ∀ g : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄, Simple g → ∃ i, Nonempty (g ≅ G i))
    (hG' : ∀ i j, i ≠ j → IsEmpty (G i ≅ G j))
    {κ₁ κ₃ : ι → Type*} [∀ i, Fintype (κ₁ i)] [∀ i, Fintype (κ₃ i)]
    (e₁ : ∀ i, Module.Basis (κ₁ i) k (assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ (G i)))
    (e₃ : ∀ i, Module.Basis (κ₃ i) k (assocLeft M t₀₁₂ (G i) ⟶ assocRight M t₁₂₄ t₀₁₄))
    (d₁ : ∀ i, κ₁ i → (assocRight M t₂₃₄ (G i) ⟶ assocLeft M t₀₂₃ t₀₃₄))
    (d₃ : ∀ i, κ₃ i → (assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ (G i)))
    (hd₁ : ∀ i j a, h.tracePairing S _ _ (d₁ i j) a = (e₁ i).repr a j)
    (hd₃ : ∀ i j a, h.tracePairing S _ _ (d₃ i j) a = (e₃ i).repr a j)
    (φ : pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :
    φ = ∑ i, h.dim S (G i) • ∑ j, ∑ l,
      h.tracePairing S _ _
          (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ (G i) t₀₃₄ (d₁ i j) (d₃ i l)) φ •
        composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ (G i) t₀₃₄ (e₁ i j) (e₃ i l) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    (mem_span_composeShortPos h t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ P G hG φ)
  · rintro _ ⟨m, a₁, a₃, rfl⟩
    rw [Finset.sum_eq_single m]
    · have := hGs m
      obtain ⟨L, hL⟩ := exists_composeShortPos₂ h t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ (G m)
      conv_lhs => rw [← hL, ← (e₁ m).sum_repr a₁, ← (e₃ m).sum_repr a₃]
      simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hL, smul_smul, smul_smul, dim_mul_tracePairing_composeShort, hd₁, hd₃, mul_comm]
    · intro i _ hi
      have := hGs i
      have := hGs m
      simp [tracePairing_composeShort_eq_zero h S _ _ _ _ _ _ (hG' m i hi.symm)]
    · simp
  · simp
  · intro u v _ _ hu hv
    conv_lhs => rw [hu, hv]
    simp [add_smul, Finset.sum_add_distrib]
  · intro r u _ hu
    conv_lhs => rw [hu]
    simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]
    simp only [smul_comm r]

end Pentagon

end DouglasReutter
