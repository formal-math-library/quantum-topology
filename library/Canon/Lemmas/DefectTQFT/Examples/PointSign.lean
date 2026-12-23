import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Examples.PointData
import Canon.Lemmas.DefectTQFT.Bord.Staircase
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The theory that counts the points with the second label

For the data of points on lines every manifold goes to the field and a bordism to minus one to
the number of its points with the second label.

## Main definitions

* `DefectTQFT.PointModel.secondPoints`: these points.
* `DefectTQFT.PointModel.signTheory`: the theory.
-/

noncomputable section

namespace DefectTQFT.PointModel

open CategoryTheory MonoidalCategory StratifiedComplex Finset

variable {P Q : StratifiedComplex pointData.Label 0}

/-- The second label of points. -/
abbrev secondLabel : Σ i, pointData.Label i := ⟨0, false⟩

/-- The points with the second label. -/
def secondPoints (P : StratifiedComplex pointData.Label 0) : Finset ℕ := by
  classical exact P.vertexFinset.filter fun v => P.label {v} = some secondLabel

theorem mem_secondPoints {v : ℕ} :
    v ∈ secondPoints P ↔ P.label {v} = some secondLabel := by
  classical
  rw [secondPoints, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact P.finite_vertices.mem_toFinset.2 (by show (P.label {v}).isSome = true; rw [h]; rfl)

theorem mem_vertexFinset_of_mem {v : ℕ} (h : v ∈ secondPoints P) : v ∈ P.vertexFinset := by
  classical
  rw [secondPoints, mem_filter] at h
  exact h.1

/-- An isomorphism keeps the number of such points. -/
theorem card_secondPoints_of_iso (e : Iso P Q) :
    (secondPoints P).card = (secondPoints Q).card := by
  suffices key : ∀ {P Q : StratifiedComplex pointData.Label 0}, Iso P Q →
      (secondPoints P).card ≤ (secondPoints Q).card from
    le_antisymm (key e) (key e.symm)
  intro P Q e
  classical
  have himg : ∀ v ∈ secondPoints P, ∃ w, w ∈ secondPoints Q ∧ ∃ x : P.Space,
      P.support x.1 = {v} ∧ Q.support (e.toHomeomorph x).1 = {w} := by
    intro v hv
    rw [mem_secondPoints] at hv
    have hvP : v ∈ P.vertices := by show (P.label {v}).isSome = true; rw [hv]; rfl
    have hx : Pi.single v (1 : ℝ) ∈ P.points := mem_points_of_mem_faces (s := {v}) hvP
      (fun w => by rcases eq_or_ne w v with rfl | hw <;> simp [*])
      (fun w hw => Pi.single_eq_of_ne (by simpa using hw) _) (by simp)
    have hsupp : P.support (Pi.single v (1 : ℝ)) = {v} := by
      ext w
      simp only [StratifiedComplex.support, mem_filter, mem_singleton]
      refine ⟨fun h => by_contra fun hw => h.2 (Pi.single_eq_of_ne hw _), ?_⟩
      rintro rfl
      exact ⟨P.finite_vertices.mem_toFinset.2 hvP, by simp⟩
    have hl := e.labelAt_eq ⟨_, hx⟩
    rw [labelAt, labelAt, hsupp, hv] at hl
    have hc := Q.card_le hl
    have hne := (nonempty_of_mem_faces (e.toHomeomorph ⟨_, hx⟩).2.2.2.1).card_pos
    obtain ⟨w, hw⟩ := card_eq_one.1 (le_antisymm (by simpa using hc) hne)
    exact ⟨w, mem_secondPoints.2 (hw ▸ hl), ⟨_, hx⟩, hsupp, hw⟩
  choose f hf x hxv hxw using himg
  refine card_le_card_of_injOn (fun v => if h : v ∈ secondPoints P then f v h else 0)
    (fun v hv => by simpa [mem_coe.1 hv] using hf v hv) fun a ha b hb hab => ?_
  simp only [dif_pos (mem_coe.1 ha), dif_pos (mem_coe.1 hb)] at hab
  have hsingle : ∀ {R : StratifiedComplex pointData.Label 0} (p : R.Space) (u : ℕ),
      R.support p.1 = {u} → p.1 = Pi.single u 1 := fun {R} p u hu => by
    funext w
    rcases eq_or_ne w u with rfl | hw
    · have := sum_eq_one R p (s := {w}) (singleton_subset_iff.2
        (mem_filter.1 (hu.symm ▸ mem_singleton_self w : w ∈ R.support p.1)).1) hu.subset
      simpa using this
    · rw [eq_zero_of_support_subset p hu.subset (by simpa using hw), Pi.single_eq_of_ne hw]
  have he : e.toHomeomorph (x a (mem_coe.1 ha)) = e.toHomeomorph (x b (mem_coe.1 hb)) :=
    Subtype.ext ((hsingle _ _ (hxw a _)).trans (hab ▸ (hsingle _ _ (hxw b _)).symm))
  have := hxv a (mem_coe.1 ha)
  rw [e.toHomeomorph.injective he, hxv b] at this
  exact (singleton_injective this).symm

/-- Renaming keeps the number of such points. -/
theorem secondPoints_map {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) :
    secondPoints (P.map f) = (secondPoints P).image f := by
  classical
  ext w
  rw [mem_secondPoints, mem_image]
  constructor
  · intro h
    have hw : w ∈ (P.map f).vertexFinset :=
      (P.map f).finite_vertices.mem_toFinset.2 (by
        show ((P.map f).label {w}).isSome = true; rw [h]; rfl)
    rw [vertexFinset_map hf, mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨v, mem_secondPoints.2 ?_, rfl⟩
    rw [← image_singleton, label_map_image hf (singleton_subset_iff.2 hv)] at h
    exact h
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ P.vertexFinset := (mem_vertexFinset_of_mem hv)
    rw [← image_singleton, label_map_image hf (singleton_subset_iff.2 hv')]
    exact mem_secondPoints.1 hv

/-- The strata of an object have positive index. -/
theorem label_obj_ne_second (M : DefectObj pointData) (s : Finset ℕ) :
    M.complex.label s ≠ some secondLabel := fun h => by
  have := M.complex.card_le (s := s) h
  have hs : s.Nonempty := nonempty_of_mem_faces (P := M.complex) (by
    rw [mem_faces, h]; rfl)
  have := hs.card_pos
  simp only [secondLabel, Fin.val_zero] at *
  omega

/-- The cylinder has no such point. -/
theorem secondPoints_prism (M : DefectObj pointData) :
    secondPoints (Prebordism.prism M.complex) = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  rw [mem_secondPoints] at hv
  change Prebordism.prismLabel M.complex {v} = some secondLabel at hv
  unfold Prebordism.prismLabel at hv
  split_ifs at hv
  exact label_obj_ne_second M _ hv

/-- The number of such points of a composite is the sum. -/
theorem card_secondPoints_comp {M N R : DefectObj pointData} {W : Prebordism M N}
    {V : Prebordism N R} (hW : W.HasEnds) (hV : V.HasEnds) :
    (secondPoints (W.comp V).complex).card =
      (secondPoints W.complex).card + (secondPoints V.complex).card := by
  classical
  rw [← card_image_of_injective (secondPoints W.complex) (f := fun v : ℕ => 3 * v)
      (fun a b h => by simp only at h; omega),
    ← card_image_of_injective (secondPoints V.complex) (f := fun v : ℕ => 3 * v + 2)
      (fun a b h => by simp only at h; omega),
    ← secondPoints_map (P := W.complex) (Prebordism.injOn_three _),
    ← secondPoints_map (P := V.complex) (Prebordism.injOn_three_add_two _),
    ← card_union_of_disjoint]
  swap
  · refine disjoint_left.2 fun p hp hp' => ?_
    exact Set.disjoint_left.1 (Prebordism.disjoint_map_three W.complex V.complex)
      ((W.complex.map _).finite_vertices.mem_toFinset.1 (mem_vertexFinset_of_mem hp))
      ((V.complex.map _).finite_vertices.mem_toFinset.1 (mem_vertexFinset_of_mem hp'))
  congr 1
  ext p
  rw [mem_union, mem_secondPoints, mem_secondPoints, mem_secondPoints, Prebordism.comp_complex]
  show ((((W.complex.map (3 * ·)).label {p}).or
    (((Prebordism.prism N.complex).map (Prebordism.collarMap W V)).label {p})).or
      ((V.complex.map (3 * · + 2)).label {p})) = some secondLabel ↔ _
  have hmid : ((Prebordism.prism N.complex).map (Prebordism.collarMap W V)).label {p} ≠
      some secondLabel := fun h => by
    have h' := secondPoints_map (P := Prebordism.prism N.complex)
      (Prebordism.injOn_collarMap hW hV)
    rw [secondPoints_prism, image_empty] at h'
    have := mem_secondPoints.2 h
    rw [h'] at this
    exact notMem_empty p this
  have hcross : (V.complex.map (3 * · + 2)).label {p} = some secondLabel →
      ((Prebordism.prism N.complex).map (Prebordism.collarMap W V)).label {p} = none ∧
        (W.complex.map (3 * ·)).label {p} = none := by
    intro h
    have hp := mem_secondPoints.2 h
    rw [secondPoints_map (Prebordism.injOn_three_add_two _), mem_image] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    refine ⟨Option.not_isSome_iff_eq_none.1 fun hs => ?_,
      Option.not_isSome_iff_eq_none.1 fun hs => ?_⟩
    · have hm : 3 * v + 2 ∈
          ((Prebordism.prism N.complex).map (Prebordism.collarMap W V)).vertices := hs
      rw [vertices_map (Prebordism.injOn_collarMap hW hV)] at hm
      obtain ⟨q, hq, hqe⟩ := hm
      have hq2 : q % 3 = 2 := by
        have := Prebordism.collarMap_mod W V q
        omega
      rw [Prebordism.collarMap_high W V hq2] at hqe
      rw [mem_vertices_prism] at hq
      have hl := hV.label_in {q / 3} hq
      rw [image_singleton, show V.inMap (q / 3) = v by omega, mem_secondPoints.1 hv] at hl
      exact label_obj_ne_second N _ hl.symm
    · have := Prebordism.mod_of_mem_map_three (W := W.complex) (p := 3 * v + 2) hs
      omega
  constructor
  · intro h
    cases h1 : (W.complex.map (3 * ·)).label {p} with
    | some y => left; rw [h1, Option.some_or, Option.some_or] at h; exact h
    | none =>
      rw [h1, Option.none_or] at h
      cases h2 : ((Prebordism.prism N.complex).map (Prebordism.collarMap W V)).label {p} with
      | some y => rw [h2, Option.some_or] at h; exact absurd (h2.trans h) hmid
      | none => right; rwa [h2, Option.none_or] at h
  · rintro (h | h)
    · rw [h, Option.some_or, Option.some_or]
    · obtain ⟨h1, h2⟩ := hcross h
      rw [h1, h2, Option.none_or, Option.none_or, h]

/-- The number of such points of a disjoint union is the sum. -/
theorem card_secondPoints_tensor {M M' N N' : DefectObj pointData} (W : Prebordism M N)
    (V : Prebordism M' N') :
    (secondPoints (W.tensor V).complex).card =
      (secondPoints W.complex).card + (secondPoints V.complex).card := by
  classical
  rw [← card_image_of_injective (secondPoints W.complex) (f := fun v : ℕ => 2 * v)
      (fun a b h => by simp only at h; omega),
    ← card_image_of_injective (secondPoints V.complex) (f := fun v : ℕ => 2 * v + 1)
      (fun a b h => by simp only at h; omega),
    ← secondPoints_map (P := W.complex) (injOn_two_mul _),
    ← secondPoints_map (P := V.complex) (injOn_two_mul_add_one _),
    ← card_union_of_disjoint]
  swap
  · refine disjoint_left.2 fun p hp hp' => ?_
    exact Set.disjoint_left.1 (disjoint_map_two W.complex V.complex)
      ((W.complex.map _).finite_vertices.mem_toFinset.1 (mem_vertexFinset_of_mem hp))
      ((V.complex.map _).finite_vertices.mem_toFinset.1 (mem_vertexFinset_of_mem hp'))
  congr 1
  ext p
  rw [mem_union, mem_secondPoints, mem_secondPoints, mem_secondPoints]
  show ((W.complex.map (2 * ·)).label {p}).or ((V.complex.map (2 * · + 1)).label {p}) =
    some secondLabel ↔ _
  cases h1 : (W.complex.map (2 * ·)).label {p} with
  | some y =>
    rw [Option.some_or]
    refine ⟨Or.inl, fun h => h.elim id fun h => ?_⟩
    have hW : ((W.complex.map (2 * ·)).label {p}).isSome = true := by rw [h1]; rfl
    have hV : ((V.complex.map (2 * · + 1)).label {p}).isSome = true := by rw [h]; rfl
    exact (Set.disjoint_left.1 (disjoint_map_two W.complex V.complex) hW hV).elim
  | none => simp [Option.none_or]

/-- The number of such points of a bordism with collars. -/
theorem card_secondPoints_collared {M N : DefectObj pointData} {W : Prebordism M N}
    (hW : W.HasEnds) :
    (secondPoints W.collared.complex).card = (secondPoints W.complex).card := by
  show (secondPoints (((Prebordism.cylinder M).comp W).comp (Prebordism.cylinder N)).complex).card
    = _
  rw [card_secondPoints_comp ((Prebordism.hasEnds_cylinder M).comp hW)
      (Prebordism.hasEnds_cylinder N), card_secondPoints_comp (Prebordism.hasEnds_cylinder M) hW]
  simp [Prebordism.cylinder, secondPoints_prism]

variable (k : Type) [Field k]

/-- Minus one to the number of such points, on morphisms. -/
def signOf {M N : DefectObj pointData} (φ : M ⟶ N) : k :=
  Quotient.lift (fun W : DefectBordism M N => (-1 : k) ^ (secondPoints W.complex).card)
    (fun W V h => by
      obtain ⟨e, -⟩ := (h : W.toPrebordism.collared.IsoRelEnds V.toPrebordism.collared)
      have := card_secondPoints_of_iso e
      rw [card_secondPoints_collared W.hasEnds, card_secondPoints_collared V.hasEnds] at this
      exact congrArg _ this) φ

theorem signOf_toHom {M N : DefectObj pointData} (W : DefectBordism M N) :
    signOf k W.toHom = (-1 : k) ^ (secondPoints W.complex).card :=
  rfl

theorem signOf_id (M : DefectObj pointData) : signOf k (𝟙 M) = 1 := by
  rw [← DefectBordism.toHom_cylinder, signOf_toHom]
  show (-1 : k) ^ (secondPoints (Prebordism.prism M.complex)).card = 1
  simp [secondPoints_prism]

theorem signOf_comp {M N R : DefectObj pointData} (φ : M ⟶ N) (ψ : N ⟶ R) :
    signOf k (φ ≫ ψ) = signOf k φ * signOf k ψ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  rw [DefectBordism.toHom_comp, signOf_toHom, signOf_toHom, signOf_toHom, ← pow_add]
  exact congrArg _ (card_secondPoints_comp W.hasEnds V.hasEnds)

theorem signOf_tensor {M M' N N' : DefectObj pointData} (φ : M ⟶ N) (ψ : M' ⟶ N') :
    signOf k (φ ⊗ₘ ψ) = signOf k φ * signOf k ψ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  rw [signOf_toHom, signOf_toHom, ← pow_add]
  exact congrArg ((-1 : k) ^ ·) (card_secondPoints_tensor W.toPrebordism V.toPrebordism)

theorem signOf_renameHom {M N : DefectObj pointData} (f : ℕ → ℕ)
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f) :
    signOf k (DefectObj.renameHom f hf hN) = 1 := by
  show (-1 : k) ^ (secondPoints (Prebordism.prism M.complex)).card = 1
  simp [secondPoints_prism]

/-- The theory: the field on objects, the sign on morphisms. -/
def signTheory : DefectObj pointData ⥤ ModuleCat.{0} k where
  obj _ := 𝟙_ (ModuleCat.{0} k)
  map φ := signOf k φ • 𝟙 _
  map_id M := by rw [signOf_id, one_smul]
  map_comp φ ψ := by
    rw [signOf_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

theorem signTheory_map {M N : DefectObj pointData} (φ : M ⟶ N) :
    (signTheory k).map φ = signOf k φ • 𝟙 (𝟙_ (ModuleCat.{0} k)) :=
  rfl

instance monoidal_signTheory : (signTheory k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{0} k))
      μIso_hom_natural_left := fun {M N} φ R => by
        simp only [signTheory_map]
        rw [show signOf k (φ ▷ R) = signOf k φ from
          (signOf_tensor k φ (𝟙 R)).trans (by rw [signOf_id, mul_one])]
        simp [signTheory]
      μIso_hom_natural_right := fun {M N} R φ => by
        simp only [signTheory_map]
        rw [show signOf k (R ◁ φ) = signOf k φ from
          (signOf_tensor k (𝟙 R) φ).trans (by rw [signOf_id, one_mul])]
        simp [signTheory, MonoidalLinear.whiskerLeft_smul]
      associativity := fun M N R => by
        simp only [signTheory_map]
        rw [show signOf k (α_ M N R).hom = 1 from signOf_renameHom k _ _ _]
        simp [signTheory, unitors_equal]
      left_unitality := fun M => by
        simp only [signTheory_map]
        rw [show signOf k (λ_ M).hom = 1 from signOf_renameHom k _ _ _]
        simp [signTheory]
      right_unitality := fun M => by
        simp only [signTheory_map]
        rw [show signOf k (ρ_ M).hom = 1 from signOf_renameHom k _ _ _]
        simp [signTheory, unitors_equal] }

instance braided_signTheory : (signTheory k).Braided where
  braided X Y := by
    simp only [signTheory_map]
    rw [show signOf k (β_ X Y).hom = 1 from signOf_renameHom k _ _ _]
    simp [signTheory, Functor.LaxMonoidal.μ, ← unitors_equal]

end DefectTQFT.PointModel
