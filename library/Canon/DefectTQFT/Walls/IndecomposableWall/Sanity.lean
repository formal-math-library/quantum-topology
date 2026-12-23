/-
Tests for direct sums of domain walls and indecomposable walls.
-/
import Canon.DefectTQFT.Walls.IndecomposableWall
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.LabelSum
import Canon.Lemmas.DefectTQFT.Walls.TwoSidedLabels
import Canon.Lemmas.DefectTQFT.Walls.SumLabels

/-!
# Tests for indecomposable domain walls

* The pairs over themselves and the field are the sum of their two coordinates, so they are
  decomposable; they are not the sum of the first coordinate with itself, as the actions matter.
* With the pairs acting from both sides, each summand needs the same coordinate on both sides: the
  actions matter on the right as on the left.
* A label is indecomposable exactly when its algebra is nonzero and has no bimodule idempotents but
  zero and the identity.
* The field through a coordinate labels an indecomposable wall: it is no sum, not even of itself
  with itself.
* The matrices over two copies of the field are no sum of two copies of the pairs, although they
  are so as spaces: the multiplications matter.
* A wall isomorphic to an indecomposable one is indecomposable; a zero wall is none.
* The actions from the right on the summands determine that on the sum.
-/

noncomputable section

namespace DefectTQFT.IndecomposableWallSanity

open scoped TensorProduct
open CategoryTheory Limits MonoidalCategory MonObj TensorCat AlgebraOverModels DomainWallModels
  SumLabels WallLabel

universe v u

/-- A map to the unit that respects the unit and the action through a character is that
character. -/
theorem eq_character {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]
    (c p : A ⟶ 𝟙_ C) (h1 : η[A] ≫ p = 𝟙 _)
    (h : μ[A] ≫ p = A ◁ p ≫ c ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) : p = c := by
  have h2 := congrArg (fun t => (ρ_ A).inv ≫ A ◁ η[A] ≫ t) h
  simp only [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h1] at h2
  simpa [unitors_equal] using h2

section General

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B]
  [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A wall equivalent in the bicategory of labels to an indecomposable one is indecomposable:
indecomposability is a property of the wall, not only of the algebra that labels it. -/
theorem isIndecomposable_of_equivalence [Preadditive E] [MonoidalPreadditive E]
    [IsIdempotentComplete E] {F G : WallLabel A B} (e : Bicategory.Equivalence F G)
    (hF : IsIndecomposable F) : IsIndecomposable G :=
  have h := (Walls.wallLabel_isIndecomposable_iff F).1 hF
  (Walls.wallLabel_isIndecomposable_iff G).2
    ⟨Walls.not_isZero_of_wallLabel_equivalence ⟨e⟩ h.1,
      Walls.forall_idempotent_of_wallLabel_equivalence ⟨e⟩ h.2⟩

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A label is indecomposable exactly when its algebra is nonzero and has no idempotents but zero
and the identity among the endomorphisms that commute with multiplication from both sides. -/
theorem isIndecomposable_iff [Preadditive E] [MonoidalPreadditive E] [IsIdempotentComplete E]
    (F : WallLabel A B) :
    IsIndecomposable F ↔ ¬ IsZero F.algebra.obj ∧ ∀ e : F.algebra.obj ⟶ F.algebra.obj,
      F.algebra.obj ◁ e ≫ μ[F.algebra.obj] = μ[F.algebra.obj] ≫ e →
      e ▷ F.algebra.obj ≫ μ[F.algebra.obj] = μ[F.algebra.obj] ≫ e →
      e ≫ e = e → e = 0 ∨ e = 𝟙 _ :=
  (Walls.wallLabel_isIndecomposable_iff F).trans (and_congr_right fun _ =>
    forall_congr' fun _ => ⟨fun h hl hr => h ⟨hl, hr⟩, fun h he => h he.1 he.2⟩)

end General

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The pivotal structure of rational vector spaces with the trivial twist. -/
local instance : PivotalCategoryB (FGModuleCat.{0} ℚ) := vecTwistPivotal

/-- The pairs with counit one on each coordinate. -/
local instance pairsFrobenius : FrobeniusObj pairsObj :=
  SymmetricFrobeniusModels.pairs

attribute [local instance] doubledTrace

/-- Tensoring with a space preserves colimits. -/
local instance tensorRight_preserves (X : FGModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

/-- Two elements of `B` that act in the same way on both summands, from the right, act in the same
way on the sum. -/
theorem actRight_eq_of_isDirectSum {A B : FGModuleCat.{0} ℚ} [MonObj A] [MonObj B]
    {F F₁ F₂ : WallLabel A B} (h : IsDirectSum F F₁ F₂) {a b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B}
    (h₁ : F₁.algebra.obj ◁ a ≫ F₁.algebra.bimodule.actRight =
      F₁.algebra.obj ◁ b ≫ F₁.algebra.bimodule.actRight)
    (h₂ : F₂.algebra.obj ◁ a ≫ F₂.algebra.bimodule.actRight =
      F₂.algebra.obj ◁ b ≫ F₂.algebra.bimodule.actRight) :
    F.algebra.obj ◁ a ≫ F.algebra.bimodule.actRight =
      F.algebra.obj ◁ b ≫ F.algebra.bimodule.actRight := by
  obtain ⟨p₁, p₂, -, -, -, -, r₁, r₂, ⟨hl⟩⟩ := h
  refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
  · change (_ ≫ _) ≫ p₁ = (_ ≫ _) ≫ p₁
    rw [Category.assoc, Category.assoc, r₁, whisker_exchange_assoc, whisker_exchange_assoc, h₁]
  · change (_ ≫ _) ≫ p₂ = (_ ≫ _) ≫ p₂
    rw [Category.assoc, Category.assoc, r₂, whisker_exchange_assoc, whisker_exchange_assoc, h₂]

/-- The pairs are the sum of their two coordinates. -/
theorem pairs_isDirectSum : IsDirectSum pairsLabel (coordinateLabel 0) (coordinateLabel 1) :=
  ⟨coordinate 0, coordinate 1, SumLabels.coordinate_isMonHom 0, SumLabels.coordinate_isMonHom 1,
    coordinate_comp_mul 0, coordinate_comp_mul 1, coordinate_comp_rightUnitor 0,
    coordinate_comp_rightUnitor 1, ⟨coordinatesIsLimit⟩⟩

/-- The pairs label a decomposable wall. -/
theorem pairs_not_isIndecomposable : ¬ IsIndecomposable pairsLabel := fun h =>
  (h.2 _ _ pairs_isDirectSum).elim not_isZero_unit not_isZero_unit

/-- The pairs are not the sum of the first coordinate with itself. -/
theorem pairs_not_sum_first_twice :
    ¬ IsDirectSum pairsLabel (coordinateLabel 0) (coordinateLabel 0) := by
  rintro ⟨p₁, p₂, h₁, h₂, l₁, l₂, -, -, ⟨hl⟩⟩
  have e₁ := eq_character (coordinate 0) p₁ h₁.one_hom l₁
  have e₂ := eq_character (coordinate 0) p₂ h₂.one_hom l₂
  obtain ⟨s, hs₁, hs₂⟩ := BinaryFan.IsLimit.lift' hl (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
    (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ _)
  simp only [BinaryFan.fst, BinaryFan.snd, BinaryFan.mk_fst, BinaryFan.mk_snd] at hs₁ hs₂
  change s ≫ p₁ = 𝟙 _ at hs₁
  change s ≫ p₂ = 0 at hs₂
  rw [e₁] at hs₁
  rw [e₂, hs₁] at hs₂
  exact not_isZero_unit ((IsZero.iff_id_eq_zero _).2 hs₂)

/-- The pairs over themselves from both sides are the sum of their two coordinates, each on both
sides. -/
theorem regular_isDirectSum : IsDirectSum regularLabel (betweenLabel 0 0) (betweenLabel 1 1) := by
  have hl (i : Fin 2) : (𝟙 pairsObj ▷ pairsObj ≫ μ[pairsObj]) ≫ coordinate i =
      pairsObj ◁ coordinate i ≫ coordinate i ▷ 𝟙_ _ ≫ μ[𝟙_ (FGModuleCat.{0} ℚ)] := by
    rw [id_whiskerRight, Category.id_comp, IsMonHom.mul_hom, tensorHom_def', Category.assoc]
  have hr (i : Fin 2) : (pairsObj ◁ 𝟙 pairsObj ≫ μ[pairsObj]) ≫ coordinate i =
      coordinate i ▷ pairsObj ≫ 𝟙_ _ ◁ coordinate i ≫ μ[𝟙_ (FGModuleCat.{0} ℚ)] := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, IsMonHom.mul_hom,
      MonoidalCategory.tensorHom_def, Category.assoc]
  exact ⟨coordinate 0, coordinate 1, SumLabels.coordinate_isMonHom 0,
    SumLabels.coordinate_isMonHom 1, hl 0, hl 1, hr 0, hr 1, ⟨coordinatesIsLimit⟩⟩

/-- They are no such sum when the pairs act on the second summand through different coordinates
from the left and from the right. -/
theorem regular_not_sum_exchanged :
    ¬ IsDirectSum regularLabel (betweenLabel 0 0) (betweenLabel 1 0) := by
  rintro ⟨-, p, -, hp, -, l, -, r, -⟩
  let f : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := p.hom.hom
  have h1 : f 1 = 1 := congrArg (fun t => t.hom.hom (1 : ℚ)) hp.one_hom
  have hl : f (![1, 0] * 1) = (![1, 0] : Fin 2 → ℚ) 1 * f 1 :=
    congrArg (fun t => t.hom.hom ((![1, 0] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : Fin 2 → ℚ))) l
  have hr : f (1 * ![1, 0]) = f 1 * (![1, 0] : Fin 2 → ℚ) 0 :=
    congrArg (fun t => t.hom.hom ((1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (![1, 0] : Fin 2 → ℚ))) r
  rw [_root_.mul_one] at hl
  rw [_root_.one_mul, hl, h1] at hr
  simp at hr

/-- The field through a coordinate labels an indecomposable wall. -/
theorem coordinate_isIndecomposable (i : Fin 2) : IsIndecomposable (coordinateLabel i) := by
  refine (Walls.wallLabel_isIndecomposable_iff _).2
    ⟨not_isZero_unit, fun (e : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ _) _ (hee : e ≫ e = e) => ?_⟩
  let g : ℚ →ₗ[ℚ] ℚ := e.hom.hom
  have h1 : g (g 1) = g 1 := congrArg (fun t => t.hom.hom (1 : ℚ)) hee
  have h2 : g (g 1) = g 1 * g 1 := by
    exact (congrArg g (_root_.mul_one (g 1)).symm).trans (g.map_smul (g 1) 1)
  rcases eq_or_ne (g 1) 0 with h0 | h0
  · exact Or.inl (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring h0)))
  · refine Or.inr (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_)))
    change g 1 = (1 : ℚ)
    exact mul_left_cancel₀ h0 ((h2.symm.trans h1).trans (_root_.mul_one _).symm)

/-- The field through a coordinate is not the sum of two copies of itself. -/
theorem coordinate_not_sum_twice (i : Fin 2) :
    ¬ IsDirectSum (coordinateLabel i) (coordinateLabel i) (coordinateLabel i) := fun h =>
  ((coordinate_isIndecomposable i).2 _ _ h).elim not_isZero_unit not_isZero_unit

/-- The zero algebra labels no indecomposable wall. -/
theorem zero_not_isIndecomposable :
    ∃ F : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ)),
      IsZero F.algebra.obj ∧ ¬ IsIndecomposable F :=
  ⟨zeroLabel, isZero_zeroSpace, fun h => h.1 isZero_zeroSpace⟩

/-- No algebra map goes from the matrices to the pairs. -/
theorem no_hom_matrices_pairs (f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Fin 2 → ℚ)
    (hm : ∀ a b, f (a * b) = f a * f b) (h1 : f 1 = 1) : False := by
  have he : f (Matrix.single 0 0 1) = f (Matrix.single 1 1 1) := by
    have ha : (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.single 0 0 1 := by simp
    have hb : (Matrix.single 1 0 1 * Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.single 1 1 1 := by simp
    rw [← ha, ← hb, hm, hm, mul_comm]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : f (Matrix.single 0 0 1) * f (Matrix.single 0 0 1) = 0 := by
    nth_rewrite 2 [he]
    rw [← hm, show (Matrix.single 0 0 1 * Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 by
      simp, map_zero]
  have hz : f (Matrix.single 0 0 1) = 0 := funext fun j => mul_self_eq_zero.1 (congrFun h0 j)
  rw [hone, map_add, ← he, hz] at h1
  simpa using congrFun h1 0

/-- The matrices are not the sum of two copies of the pairs. -/
theorem matrices_not_sum_pairs : ¬ IsDirectSum matricesLabel unitPairsLabel unitPairsLabel := by
  rintro ⟨p, -, hp, -⟩
  let f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Fin 2 → ℚ := p.hom.hom
  refine no_hom_matrices_pairs f (fun a b => congrArg (fun t => t.hom.hom (a ⊗ₜ[ℚ] b)) hp.mul_hom)
    ?_
  have h := congrArg (fun t => t.hom.hom (1 : ℚ)) hp.one_hom
  change f (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = algebraMap ℚ (Fin 2 → ℚ) 1 at h
  rw [map_one (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)), map_one (algebraMap ℚ (Fin 2 → ℚ))] at h
  exact h

end DefectTQFT.IndecomposableWallSanity

end
