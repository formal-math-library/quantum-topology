/-
Tests for the object labelled by the diagram `[2, 1]`.
-/
import Canon.KazhdanWenzl.ClassicalRep
import Canon.KazhdanWenzl.HookObject
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.DeterminationClassical
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Neighbours
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# Tests for the object labelled by the diagram `[2, 1]`

* `TubaWenzl.isHookObject_iff`: in a category labelled by Young diagrams under the one-box rule, the
  hook objects are the objects with the label `[2, 1]`.
* `TubaWenzl.existsUnique_isHookObject_orthogonalRep`,
  `TubaWenzl.existsUnique_isHookObject_symplecticRep`: the representation categories of `O(N)` and
  `Sp(N)` have one hook object.
* `TubaWenzl.isHookObject_weight_iff`: among the simple objects labelled by weights of an orthogonal
  Lie algebra, the hook object has the weight `2ε₁ + ε₂`.
* `TubaWenzl.IsHookObject.nontrivial_cube`: it occurs in the third tensor power.
-/

section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module YoungDiagram

universe v u

namespace TubaWenzl

/-- The hook object depends only on the isomorphism class of the vector object. -/
theorem IsHookObject.of_iso {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    {V V' W : C} (h : IsHookObject V W) (e : V ≅ V') : IsHookObject V' W := by
  obtain ⟨sW, hW, Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩ := h
  exact ⟨sW, ⟨fun i => hW.false (i ≪≫ e.symm)⟩, Y, Z, sY, sZ, hYZ,
    ((Iso.refl _).homCongr (e ⊗ᵢ e)).symm.nontrivial,
    ((Iso.refl _).homCongr (e ⊗ᵢ e)).symm.nontrivial,
    ((Iso.refl _).homCongr (whiskerLeftIso Y e)).symm.nontrivial,
    ((Iso.refl _).homCongr (whiskerLeftIso Z e)).symm.nontrivial⟩

/-- A hook object occurs in the third tensor power of the vector object. -/
theorem IsHookObject.nontrivial_cube {A : Type u} [Category.{v} A] [Preadditive A] [HasKernels A]
    [MonoidalCategory A] [IsSemisimple A] {V W : A} (h : IsHookObject V W) :
    Nontrivial (W ⟶ (V ⊗ V) ⊗ V) := by
  obtain ⟨-, -, Y, -, sY, -, -, hY, -, hW, -⟩ := h
  obtain ⟨i, hi⟩ := exists_ne (0 : Y ⟶ V ⊗ V)
  obtain ⟨f, hf⟩ := exists_ne (0 : W ⟶ Y ⊗ V)
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (IsSemisimple.isSemisimpleObject _) hi
  refine ⟨f ≫ i ▷ V, 0, fun h0 => hf ?_⟩
  rw [← Category.comp_id f, ← id_whiskerRight, ← hr, comp_whiskerRight, ← Category.assoc, h0,
    zero_comp]

/-! ### Categories labelled by Young diagrams -/

section Diagrams

/-- The hook is the only diagram besides one box that is one box away from two diagrams that are one
box away from one box. -/
theorem eq_hookThree {y z w : YoungDiagram} (hyz : y ≠ z) (hw : w ≠ oneBox) (hy : Adjacent oneBox y)
    (hz : Adjacent oneBox z) (hyw : Adjacent y w) (hzw : Adjacent z w) : w = hookThree := by
  have hbot {x : YoungDiagram} (hx : Adjacent x w) : x ≠ ⊥ := by
    rintro rfl
    exact hw ((oneBox_bot_iff w).1 hx)
  have key (h : Adjacent twoCol w) (h' : Adjacent twoRow w) : w = hookThree := by
    rcases (adjacent_twoCol_iff w).1 h with rfl | rfl | rfl
    · rcases h' with ⟨hle, -⟩ | ⟨-, hc⟩
      · exact absurd (cells_subset_iff.2 hle) (by decide)
      · exact absurd hc (by decide)
    · rfl
    · exact absurd rfl hw
  rcases ((oneBox_box_iff y).1 hy).resolve_left (hbot hyw) with rfl | rfl <;>
    rcases ((oneBox_box_iff z).1 hz).resolve_left (hbot hzw) with rfl | rfl
  exacts [absurd rfl hyz, key hzw hyw, key hyw hzw, absurd rfl hyz]

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [IsTensor ℂ A] {S : Set YoungDiagram} {L : YoungDiagram → A}

/-- The diagrams one box away are the labels in the product with the object of one box. -/
theorem nontrivial_hom_box_iff (h : IsBoxRuleLabelling S L) {μ ν : YoungDiagram} {T U : A}
    (hμ : μ ∈ S) (hν : ν ∈ S) (i : T ≅ L ν) (j : U ≅ L μ) :
    Nontrivial (T ⟶ U ⊗ L oneBox) ↔ Adjacent μ ν := by
  classical
  have : Module.Finite ℂ (T ⟶ U ⊗ L oneBox) := IsLocallyFinite.finite_hom _ _
  rw [← finrank_pos_iff (R := ℂ), (Linear.homCongr ℂ i (whiskerRightIso j _)).finrank_eq,
    IsBoxRuleLabelling.finrank_hom_box ℂ h hμ hν]
  split_ifs with ha <;> simp [ha]

/-- **The label `[2, 1]`.** In a category labelled by Young diagrams under the one-box rule, an
object is a hook object for the object of one box exactly if its label is `[2, 1]`. -/
theorem isHookObject_iff (h : IsBoxRuleLabelling S L) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    {μ : YoungDiagram} (hμ : μ ∈ S) {W : A} (i : W ≅ L μ) :
    IsHookObject (L oneBox) W ↔ μ = hookThree := by
  have hs := h.2.2.2.1
  have hne {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S) (e : μ ≠ ν) : IsEmpty (L μ ≅ L ν) :=
    ⟨fun i => e (IsBoxRuleLabelling.label_eq h hμ hν ⟨i⟩)⟩
  constructor
  · rintro ⟨-, hw, Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩
    obtain ⟨y, ⟨hy, ⟨a⟩⟩, -⟩ := h.2.2.2.2.1 Y sY
    obtain ⟨z, ⟨hz, ⟨b⟩⟩, -⟩ := h.2.2.2.2.1 Z sZ
    refine eq_hookThree (y := y) (z := z) ?_ ?_
      ((nontrivial_hom_box_iff h h.2.1 hy a (Iso.refl _)).1 hY)
      ((nontrivial_hom_box_iff h h.2.1 hz b (Iso.refl _)).1 hZ)
      ((nontrivial_hom_box_iff h hy hμ i a).1 hWY) ((nontrivial_hom_box_iff h hz hμ i b).1 hWZ)
    · rintro rfl
      exact hYZ.false (a ≪≫ b.symm)
    · rintro rfl
      exact hw.false i
  · rintro rfl
    have := hs _ hμ
    refine ⟨Simple.of_iso i, ⟨fun j => (hne hμ h.2.1 (ne_of_cells_ne (by decide))).false
      (i.symm ≪≫ j)⟩, L twoRow, L twoCol, hs _ h₂, hs _ h₁₁,
      hne h₂ h₁₁ (ne_of_cells_ne (by decide)),
      (nontrivial_hom_box_iff h h.2.1 h₂ (Iso.refl _) (Iso.refl _)).2 ?_,
      (nontrivial_hom_box_iff h h.2.1 h₁₁ (Iso.refl _) (Iso.refl _)).2 ?_,
      (nontrivial_hom_box_iff h h₂ hμ i (Iso.refl _)).2 ?_,
      (nontrivial_hom_box_iff h h₁₁ hμ i (Iso.refl _)).2 ?_⟩
    all_goals exact Or.inl ⟨cells_subset_iff.1 (by decide), by decide⟩

/-- In a category labelled by Young diagrams under the one-box rule with the labels `[2]`, `[1, 1]`
and `[2, 1]` there is one hook object. -/
theorem existsUnique_isHookObject (h : IsBoxRuleLabelling S L) {V : A} (e : L oneBox ≅ V)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (h₂₁ : hookThree ∈ S) :
    ∃ W, IsHookObject V W ∧ ∀ W', IsHookObject V W' → Nonempty (W' ≅ W) := by
  refine ⟨L hookThree, ((isHookObject_iff h h₂ h₁₁ h₂₁ (Iso.refl _)).2 rfl).of_iso e,
    fun W hW => ?_⟩
  obtain ⟨μ, ⟨hμ, ⟨i⟩⟩, -⟩ := h.2.2.2.2.1 W hW.1
  obtain rfl := (isHookObject_iff h h₂ h₁₁ hμ i).1 (hW.of_iso e.symm)
  exact ⟨i⟩

end Diagrams

/-! ### The orthogonal and symplectic groups -/

/-- **The orthogonal groups.** For `3 ≤ N` the representation category of `O(N)` has a hook object
for the vector representation, and it is unique. -/
theorem existsUnique_isHookObject_orthogonalRep {N : ℕ} (hN : 3 ≤ N) :
    ∃ W, IsHookObject (OrthogonalRep.vector N) W ∧
      ∀ W', IsHookObject (OrthogonalRep.vector N) W' → Nonempty (W' ≅ W) := by
  have := isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_orthogonal N)
  let 𝒞 := BraidedCategorification.self ℂ
    (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory
  obtain ⟨L, hL, ⟨e⟩, -⟩ :=
    exists_determined_labelling_orthogonal hN 𝒞 𝒞 (OrthogonalRep.vector N) rfl
  obtain ⟨h₂, h₁₁, -, h₂₁, -⟩ := threeBoxes_permissibleOrthogonal hN
  exact existsUnique_isHookObject hL e h₂ h₁₁ h₂₁

/-- **The symplectic groups.** For `2 ≤ N` the representation category of the group of symplectic
`2N × 2N` matrices has a hook object for the vector representation, and it is unique. -/
theorem existsUnique_isHookObject_symplecticRep {N : ℕ} (hN : 2 ≤ N) :
    ∃ W, IsHookObject (SymplecticRep.vector N) W ∧
      ∀ W', IsHookObject (SymplecticRep.vector N) W' → Nonempty (W' ≅ W) := by
  have := isTensor_polynomial (isSemisimpleRepresentation_symplectic N)
    (exists_inv_polynomial_symplectic N)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_symplectic N)
  let 𝒞 := BraidedCategorification.self ℂ
    (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory
  obtain ⟨L, hL, ⟨e⟩, -⟩ :=
    exists_determined_labelling_symplectic hN 𝒞 𝒞 (SymplecticRep.vector N) rfl
  obtain ⟨h₂, h₁₁, -, h₂₁, -⟩ := threeBoxes_permissibleSymplectic hN
  exact existsUnique_isHookObject hL e h₂ h₁₁ h₂₁

/-! ### Categories labelled by weights -/

section Weights

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] {n : ℕ} {S loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → C} {X : C}

/-- **The weight `2ε₁ + ε₂`.** Let the simple objects be labelled by dominant weights of `𝔰𝔬_N` with
`5 ≤ N`, and let the product with the simple object `X` add a weight of the vector representation.
Then the simple object of the weight `x` is a hook object for `X` exactly if `x` is `2ε₁ + ε₂`. -/
theorem isHookObject_weight_iff [Simple X] (hL : IsVectorLabelling S loop L X) {i₀ i₁ : Fin n}
    (h01 : i₁ ≠ i₀) (hS : ∀ x ∈ S, x i₁ ≤ x i₀ ∧ ∀ i, i ≠ i₀ → |x i| ≤ x i₁) (h0 : 0 ∉ loop)
    (h1 : Pi.single i₀ 1 ∉ loop) (h2 : Pi.single i₀ 2 ∈ S)
    (h11 : Pi.single i₀ 1 + Pi.single i₁ 1 ∈ S) {x : Fin n → ℤ} (hx : x ∈ S) :
    IsHookObject X (L x) ↔ x = Pi.single i₀ 2 + Pi.single i₁ 1 := by
  obtain ⟨hv, ⟨e⟩⟩ := hL.exists_iso h0 (i₀ := i₀) (dominant_of h01 hS)
  have hsq {y : Fin n → ℤ} (hy : y ∈ S) : Nontrivial (L y ⟶ X ⊗ X) ↔
      IsVectorNeighbour loop (Pi.single i₀ 1) y :=
    ((Iso.refl _).homCongr (whiskerRightIso e X)).nontrivial_congr.trans (hL.nontrivial_iff hv hy)
  have hne {y z : Fin n → ℤ} (hy : y ∈ S) (hz : z ∈ S) (h : y ≠ z) : IsEmpty (L y ≅ L z) :=
    ⟨fun i => h ((hL.existsUnique _ (hL.simple y hy)).unique ⟨hy, ⟨Iso.refl _⟩⟩ ⟨hz, ⟨i⟩⟩)⟩
  have htwo : (Pi.single i₀ 2 : Fin n → ℤ) = Pi.single i₀ 1 + Pi.single i₀ 1 := by
    rw [← Pi.single_add]
    rfl
  constructor
  · rintro ⟨-, hw, Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩
    obtain ⟨y, ⟨hy, ⟨a⟩⟩, -⟩ := hL.existsUnique Y sY
    obtain ⟨z, ⟨hz, ⟨b⟩⟩, -⟩ := hL.existsUnique Z sZ
    have hyx := (hL.nontrivial_iff hy hx).1
      ((Iso.refl _).homCongr (whiskerRightIso a X)).symm.nontrivial
    have hzx := (hL.nontrivial_iff hz hx).1
      ((Iso.refl _).homCongr (whiskerRightIso b X)).symm.nontrivial
    have hxe : x ≠ Pi.single i₀ 1 := by
      rintro rfl
      exact hw.false e.symm
    have hpos := dominant_of h01 hS x hx
    have hzero {y : Fin n → ℤ} (h : IsVectorNeighbour loop y x) : y ≠ 0 := by
      rintro rfl
      obtain ⟨-, h⟩ | h := h
      exacts [h0 h, hxe (h.eq_single hpos.1 hpos.2)]
    have hx1 := (abs_nonneg _).trans ((hS x hx).2 i₁ h01)
    have key (h : IsVectorNeighbour loop (Pi.single i₀ 2) x)
        (h' : IsVectorNeighbour loop (Pi.single i₀ 1 + Pi.single i₁ 1) x) :
        x = Pi.single i₀ 2 + Pi.single i₁ 1 := by
      have hx2 := (h.common h01 h' hxe hx1).2
      obtain ⟨rfl, -⟩ | ⟨i, rfl | rfl⟩ := h
      · simp [h01] at hx2
      · by_cases hi : i₁ = i
        · rw [hi]
        · simp [h01, hi] at hx2
      · by_cases hi : i₁ = i
        · subst hi
          simp [h01] at hx2
        · simp [h01, hi] at hx2
    rcases (((hsq hy).1 (a.homCongr (Iso.refl _)).symm.nontrivial).eq_of_single h01 h1
      (hS y hy).2).resolve_left (hzero hyx) with rfl | rfl <;>
    rcases (((hsq hz).1 (b.homCongr (Iso.refl _)).symm.nontrivial).eq_of_single h01 h1
      (hS z hz).2).resolve_left (hzero hzx) with rfl | rfl
    exacts [(hYZ.false (a ≪≫ b.symm)).elim, key hyx hzx, key hzx hyx,
      (hYZ.false (a ≪≫ b.symm)).elim]
  · rintro rfl
    refine ⟨hL.simple _ hx, ⟨fun i => (hne hx hv fun h => ?_).false (i ≪≫ e)⟩, L _, L _,
      hL.simple _ h2, hL.simple _ h11, hne h2 h11 fun h => ?_, (hsq h2).2 (.inr ⟨i₀, .inl htwo⟩),
      (hsq h11).2 (.inr ⟨i₁, .inl rfl⟩), (hL.nontrivial_iff h2 hx).2 (.inr ⟨i₁, .inl rfl⟩),
      (hL.nontrivial_iff h11 hx).2 (.inr ⟨i₀, .inl (by rw [htwo, add_right_comm])⟩)⟩
    all_goals simpa [h01] using congrFun h i₁

end Weights

end TubaWenzl

end
