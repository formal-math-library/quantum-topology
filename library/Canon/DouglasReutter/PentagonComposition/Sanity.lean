import Canon.DouglasReutter.PentagonComposition
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.RootBichar
import Canon.Lemmas.Bicategory.GradedWords.TwistedSpherical
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.DouglasReutter.ConstLinePentagon
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Lemmas.DouglasReutter.QuarterChar
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the pentagon composition maps

* The transposes are characterised by the factorwise trace pairings.
* For a spherical structure the pairing of the transposes is that of the front trace.
* A labelling with values in a skeleton has non-zero composition maps: for the lines of one degree
  `g` they send identity matrices to the matrices with the entry `(c g g)⁻¹`, `c g g`, `1` and `1`,
  and are surjective.
* The maps sum over the labels of the inner triangles and do not see those of the labelling: with
  other lines there the same summand gives the same values.
* A component `Z±` pairs with negative 2-morphisms to the trace of the pentagonator endomorphism,
  that is to the 10j symbol.
* For the lines of one degree `g` in the 2-category of words these values are `c g g` and its
  inverse.
-/

namespace DouglasReutter.PentagonCompositionSanity

open CategoryTheory Bicategory SemistrictMonoidal GradedWords SimplexLabel
open scoped TensorProduct DirectSum

universe w' w v u

section Halves

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)
  {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The positive long side followed by the negative short side is the pentagonator endomorphism
of a positive 4-simplex. -/
theorem composeLongPos_comp_composeShortNeg
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄) :
    composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀ ≫
        composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃ =
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁ := by
  simp only [composeLongPos, composeShortNeg, pentagonPos, Category.assoc]

/-- The positive short side followed by the negative long side is the pentagonator endomorphism
of a negative 4-simplex. -/
theorem composeShortPos_comp_composeLongNeg
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃ ≫
        composeLongNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ b₀ =
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄ := by
  simp only [composeShortPos, composeLongNeg, pentagonNeg, Category.assoc]

theorem exists_composeLongPos_eqToHom (e₄ : assocLeft M t₀₁₂ t₀₂₃ = assocRight M t₁₂₃ t₀₁₃)
    (e₂ : assocLeft M t₀₁₃ t₀₃₄ = assocRight M t₁₃₄ t₀₁₄)
    (e₀ : assocLeft M t₁₂₃ t₁₃₄ = assocRight M t₂₃₄ t₁₂₄) :
    ∃ e, composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ (eqToHom e₄) (eqToHom e₂)
      (eqToHom e₀) = eqToHom e := by
  simp [composeLongPos, eqToHom_map, pentagonSource, e₄, pentagon_eq₁, e₂, pentagon_eq₂, e₀]

theorem exists_composeLongNeg_eqToHom (e₄ : assocRight M t₁₂₃ t₀₁₃ = assocLeft M t₀₁₂ t₀₂₃)
    (e₂ : assocRight M t₁₃₄ t₀₁₄ = assocLeft M t₀₁₃ t₀₃₄)
    (e₀ : assocRight M t₂₃₄ t₁₂₄ = assocLeft M t₁₂₃ t₁₃₄) :
    ∃ e, composeLongNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ (eqToHom e₄) (eqToHom e₂)
      (eqToHom e₀) = eqToHom e := by
  simp [composeLongNeg, eqToHom_map, pentagonSource, ← e₄, pentagon_eq₁, ← e₂, pentagon_eq₂, ← e₀]

end Halves

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} (σ : SimplexLabel M 4)
  (ω : Skeleton M) {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k) [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P) (hσ : σ.IsIn ω)

open scoped Classical in
/-- The factorwise pairing of a summand of the short side. -/
noncomputable def shortPairing (s : Bool) (g : σ.ShortLabel ω) :
    σ.ShortSpace ω k (!s) g →ₗ[k] Module.Dual k (σ.ShortSpace ω k s g) :=
  TensorProduct.dualDistrib k _ _ ∘ₗ
    TensorProduct.map (signDual h S _ _ s).toLinearMap (signDual h S _ _ s).toLinearMap

open scoped Classical in
/-- The factorwise pairing of a summand of the long side. -/
noncomputable def longPairing (s : Bool) (l : σ.LongLabel ω) :
    σ.LongSpace ω k (!s) l →ₗ[k] Module.Dual k (σ.LongSpace ω k s l) :=
  TensorProduct.dualDistrib k _ _ ∘ₗ
    TensorProduct.map (signDual h S _ _ s).toLinearMap (TensorProduct.dualDistrib k _ _ ∘ₗ
      TensorProduct.map (signDual h S _ _ s).toLinearMap (signDual h S _ _ s).toLinearMap)

open scoped Classical in
/-- Pairing `SC∨ x` with `a ⊗ b` is pairing `x` with `SC (a ⊗ b)`. -/
theorem shortSideDual_pairing (s : Bool) (g : σ.ShortLabel ω) (x : σ.PentagonSpace (!s))
    (t : σ.ShortSpace ω k s g) :
    shortPairing σ ω h S s g (DirectSum.component k _ _ g (σ.shortSideDual ω h S hσ s x)) t =
      signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x
        (σ.shortSide ω h hσ s (DirectSum.lof k _ _ g t)) := by
  have : Finite (σ.ShortLabel ω) := (ω.finite_hom h _ _ _).to_subtype
  have := Fintype.ofFinite (σ.ShortLabel ω)
  have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h s L R
  let e := (TensorProduct.congr
    (signDual h S (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1) s)
    (signDual h S (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)) s)
      ).trans (TensorProduct.dualDistribEquiv k _ _)
  let r := (σ.shortSide ω h hσ s ∘ₗ DirectSum.lof k _ _ g).dualMap
    (signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x)
  have hc : DirectSum.component k _ _ g (σ.shortSideDual ω h S hσ s x) = e.symm r := by
    unfold shortSideDual
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrFun (LinearEquiv.apply_symm_apply
      (DirectSum.linearEquivFunOnFintype k (σ.ShortLabel ω) (σ.ShortSpace ω k (!s))) _) g
  rw [hc]
  exact LinearMap.congr_fun (e.apply_symm_apply r) t

set_option maxHeartbeats 800000 in
-- the unifier compares nested dual and tensor spaces of the three factors
open scoped Classical in
/-- Pairing `LC∨ x` with `a ⊗ b ⊗ c` is pairing `x` with `LC (a ⊗ b ⊗ c)`. -/
theorem longSideDual_pairing (s : Bool) (l : σ.LongLabel ω) (x : σ.PentagonSpace (!s))
    (t : σ.LongSpace ω k s l) :
    longPairing σ ω h S s l (DirectSum.component k _ _ l (σ.longSideDual ω h S hσ s x)) t =
      signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x
        (σ.longSide ω h hσ s (DirectSum.lof k _ _ l t)) := by
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  have := Fintype.ofFinite (σ.LongLabel ω)
  have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h s L R
  let e := (TensorProduct.congr
    (signDual h S (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3)) (assocRight M l.2.2.1.1 l.2.1.1) s)
    ((TensorProduct.congr
      (signDual h S (assocLeft M l.2.1.1 (σ.tri 0 3 4)) (assocRight M l.2.2.2.1 (σ.tri 0 1 4)) s)
      (signDual h S (assocLeft M l.2.2.1.1 l.2.2.2.1)
        (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)) s)).trans
          (TensorProduct.dualDistribEquiv k _ _))).trans (TensorProduct.dualDistribEquiv k _ _)
  let r := (σ.longSide ω h hσ s ∘ₗ DirectSum.lof k _ _ l).dualMap
    (signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x)
  have hc : DirectSum.component k _ _ l (σ.longSideDual ω h S hσ s x) = e.symm r := by
    unfold longSideDual
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrFun (LinearEquiv.apply_symm_apply
      (DirectSum.linearEquivFunOnFintype k (σ.LongLabel ω) (σ.LongSpace ω k (!s))) _) l
  rw [hc]
  exact LinearMap.congr_fun (e.apply_symm_apply r) t

/-- In a spherical 2-category the pairing on the pentagon spaces and on the tetrahedral spaces is
the front 2-spherical trace of the composite, of either sign. -/
theorem signDual_eq_frontTrace (hS : S.IsSpherical) {A X : B} (L R : A ⟶ X) :
    (∀ (y : SignHom false L R) (x : SignHom true L R),
      signDual h S L R true y x = h.endUnitEquiv (S.frontTrace (x ≫ y))) ∧
    ∀ (x : SignHom true L R) (y : SignHom false L R),
      signDual h S L R false x y = h.endUnitEquiv (S.frontTrace (y ≫ x)) := by
  refine ⟨fun y x => ?_, fun x y => ?_⟩ <;> rw [hS.frontTrace_eq_backTrace] <;> rfl

open scoped Classical in
/-- In a spherical 2-category `SC-∨` is the transpose of `SC-` under the front traces. -/
theorem shortSideDual_pairing_frontTrace (hS : S.IsSpherical) (g : σ.ShortLabel ω)
    (x : σ.PentagonSpace true) (t : σ.ShortSpace ω k false g) :
    shortPairing σ ω h S false g
        (DirectSum.component k _ _ g (σ.shortSideDual ω h S hσ false x)) t =
      h.endUnitEquiv (S.frontTrace (σ.shortSide ω h hσ false (DirectSum.lof k _ _ g t) ≫ x)) :=
  (shortSideDual_pairing σ ω h S hσ false g x t).trans ((signDual_eq_frontTrace h S hS _ _).2 x _)

open scoped Classical in
/-- In a spherical 2-category `LC-∨` is the transpose of `LC-` under the front traces. -/
theorem longSideDual_pairing_frontTrace (hS : S.IsSpherical) (l : σ.LongLabel ω)
    (x : σ.PentagonSpace true) (t : σ.LongSpace ω k false l) :
    longPairing σ ω h S false l
        (DirectSum.component k _ _ l (σ.longSideDual ω h S hσ false x)) t =
      h.endUnitEquiv (S.frontTrace (σ.longSide ω h hσ false (DirectSum.lof k _ _ l t) ≫ x)) :=
  (longSideDual_pairing σ ω h S hσ false l x t).trans ((signDual_eq_frontTrace h S hS _ _).2 x _)

omit [IsAlgClosed k] in
open scoped Classical in
/-- The short side map of the sign `true` on a pure tensor. -/
theorem shortSide_true_lof (g : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    :
    σ.shortSide ω h hσ true (DirectSum.lof k _ _ g (a₁ ⊗ₜ[k] a₃)) =
      composeShortPos M (σ.tri 0 1 2) (σ.tri 2 3 4) (σ.tri 0 2 3) (σ.tri 1 2 4)
        (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) a₁ a₃ := by
  unfold shortSide
  erw [DirectSum.toModule_lof]
  rfl

omit [IsAlgClosed k] in
open scoped Classical in
/-- The short side map of the sign `false` on a pure tensor. -/
theorem shortSide_false_lof (g : σ.ShortLabel ω)
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    :
    σ.shortSide ω h hσ false (DirectSum.lof k _ _ g (b₁ ⊗ₜ[k] b₃)) =
      composeShortNeg M (σ.tri 0 1 2) (σ.tri 2 3 4) (σ.tri 0 2 3) (σ.tri 1 2 4)
        (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) b₁ b₃ := by
  unfold shortSide
  erw [DirectSum.toModule_lof]
  rfl

omit [IsAlgClosed k] in
open scoped Classical in
/-- The long side map of the sign `true` on a pure tensor. -/
theorem longSide_true_lof (l : σ.LongLabel ω)
    (a₄ : SignHom true (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (a₂ : SignHom true (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (a₀ : SignHom true (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))
    :
    σ.longSide ω h hσ true (DirectSum.lof k _ _ l (a₄ ⊗ₜ[k] (a₂ ⊗ₜ[k] a₀))) =
      composeLongPos M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
        (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) (σ.tri 0 3 4) a₄ a₂ a₀ := by
  unfold longSide
  erw [DirectSum.toModule_lof]
  rfl

omit [IsAlgClosed k] in
open scoped Classical in
/-- The long side map of the sign `false` on a pure tensor. -/
theorem longSide_false_lof (l : σ.LongLabel ω)
    (b₄ : SignHom false (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (b₂ : SignHom false (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (b₀ : SignHom false (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))
    :
    σ.longSide ω h hσ false (DirectSum.lof k _ _ l (b₄ ⊗ₜ[k] (b₂ ⊗ₜ[k] b₀))) =
      composeLongNeg M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
        (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) (σ.tri 0 3 4) b₄ b₂ b₀ := by
  unfold longSide
  erw [DirectSum.toModule_lof]
  rfl

/-- `Z+` extracts the matrix coefficients of the pentagonator endomorphism: paired with
`b₁ ⊗ b₃` it is the trace of the endomorphism of the five 2-morphisms, as in the 10j symbol. -/
theorem zPos_pairing (l : σ.LongLabel ω) (g : σ.ShortLabel ω)
    (a₄ : SignHom true (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (a₂ : SignHom true (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (a₀ : SignHom true (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    shortPairing σ ω h S false g (σ.zPos ω h S hσ l g (a₄ ⊗ₜ[k] (a₂ ⊗ₜ[k] a₀))) (b₁ ⊗ₜ[k] b₃) =
      h.endUnitEquiv (S.backTrace (pentagonPos M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1
        (σ.tri 0 2 3) (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) g.1 (σ.tri 0 3 4)
        (M.interchange (σ.tri 0 1 2) (σ.tri 2 3 4)).hom a₄ a₂ a₀ b₃ b₁)) := by
  classical
  refine (shortSideDual_pairing σ ω h S hσ false g _ _).trans ?_
  simp only [LinearMap.comp_apply]
  rw [longSide_true_lof, shortSide_false_lof]
  refine congrArg h.endUnitEquiv ((S.backTrace_comp_comm _ _).trans (congrArg S.backTrace ?_))
  exact composeLongPos_comp_composeShortNeg M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `Z-` extracts the matrix coefficients of the negative pentagonator endomorphism. -/
theorem zNeg_pairing (g : σ.ShortLabel ω) (l : σ.LongLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₄ : SignHom false (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (b₂ : SignHom false (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (b₀ : SignHom false (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4))) :
    longPairing σ ω h S false l (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃))
        (b₄ ⊗ₜ[k] (b₂ ⊗ₜ[k] b₀)) =
      h.endUnitEquiv (S.backTrace (pentagonNeg M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1
        (σ.tri 0 2 3) (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) g.1 (σ.tri 0 3 4)
        (M.interchange (σ.tri 0 1 2) (σ.tri 2 3 4)).inv a₁ a₃ b₀ b₂ b₄)) := by
  classical
  refine (longSideDual_pairing σ ω h S hσ false l _ _).trans ?_
  simp only [LinearMap.comp_apply]
  rw [shortSide_true_lof, longSide_false_lof]
  refine congrArg h.endUnitEquiv ((S.backTrace_comp_comm _ _).trans (congrArg S.backTrace ?_))
  exact composeShortPos_comp_composeLongNeg M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end General

section State

open PreAbstractSimplicialComplex

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {V : Type w'} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V}

/-- A state with values in a skeleton labels every simplex with values in that skeleton. -/
theorem isIn_simplexLabel (Γ : State M K) (ω : Skeleton M) (hΓ : Γ.IsIn ω) {p : ℕ}
    (τ : Fin (p + 1) ↪o V) (hτ : Finset.univ.map τ.toEmbedding ∈ K.faces) :
    (Γ.simplexLabel τ hτ).IsIn ω :=
  ⟨fun _ _ _ => hΓ.1 _, fun a b c hab hbc => by
    exact hΓ.2 ⟨(τ a, τ b, τ c), τ.lt_iff_lt.2 hab, τ.lt_iff_lt.2 hbc,
      mem_faces_of_subset hτ (by intro x; simp; rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
        ⟨τ a, by simp⟩⟩⟩

end State

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] (c : Bichar G k)

/-- The labelling of the 4-simplex with the line of `g` on every triangle. -/
def constLabel (g : G) : SimplexLabel (semistrict c) 4 :=
  ⟨fun _ _ _ => ⟨MonoidalSingleObj.star _, isSimple_deloop _⟩,
    fun _ _ _ _ _ => ⟨(line g : Word G k), simple_line g⟩⟩

/-- The constant labelling takes its values in the skeleton of the lines. -/
theorem constLabel_isIn (g : G) : (constLabel c g).IsIn (lineSkeleton c) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => ⟨g, rfl⟩⟩

/-- The line of `g` on the triangle `024`. -/
def constShort (g : G) : (constLabel c g).ShortLabel (lineSkeleton c) :=
  ⟨(line g : Word G k), g, rfl⟩

/-- The only object on the edge `13` and the line of `g` on the three triangles of the long
side. -/
def constLong (g : G) : (constLabel c g).LongLabel (lineSkeleton c) :=
  ⟨⟨MonoidalSingleObj.star _, trivial⟩, ⟨(line g : Word G k), g, rfl⟩,
    ⟨(line g : Word G k), g, rfl⟩, ⟨(line g : Word G k), g, rfl⟩⟩

/-- The multi-index of the pentagon labels of the constant labelling. -/
abbrev constIx (g : G) : List (G × ℕ) := [(g, 0)] ++ ([(g, 0)] ++ [(g, 0)])

/-- The pentagon labels of the constant labelling have one multi-index, that of three lines. -/
theorem Ix_pentagonLabels_const (g : G) :
    Ix (Word.letters ((constLabel c g).pentagonLabels 0)) = {constIx g} ∧
      Ix (Word.letters ((constLabel c g).pentagonLabels 3)) = {constIx g} := by
  have hx : Ix (Word.letters (line g : Word G k)) = {[(g, 0)]} := Ix_line g
  have e3 : Word.letters ((constLabel c g).pentagonLabels 3) =
      (line g : Word G k).letters ++ ((line g : Word G k).letters ++ (line g : Word G k).letters) := by
    simp only [pentagonLabels, constLabel, Matrix.cons_val, letters_comp,
      letters_tensorLeft_obj, letters_assocRight, List.append_assoc]
    erw [letters_eqToHom]
    rfl
  exact ⟨(congrArg Ix (letters_pentagonSource c _ _ _)).trans
      (Ix_append_eq_singleton hx (Ix_append_eq_singleton hx hx)),
    (congrArg Ix e3).trans (Ix_append_eq_singleton hx (Ix_append_eq_singleton hx hx))⟩

omit [AddCommGroup G] [Field k] in
theorem mem_Ix_line_append_line (g : G) : ([(g, 0)] ++ [(g, 0)] : List (G × ℕ)) ∈
    Ix ((line g : Word G k).letters ++ (line g : Word G k).letters) :=
  append_mem_Ix_append (by simp [Ix_line]) (by simp [Ix_line])

/-- The labelling with the line of `g` on the six outer triangles and the line of `0` on the
inner triangles `024`, `013`, `123` and `134`. -/
def innerLabel (g : G) : SimplexLabel (semistrict c) 4 :=
  ⟨fun _ _ _ => ⟨MonoidalSingleObj.star _, isSimple_deloop _⟩,
    fun a b d _ _ =>
    ⟨(line (if (a.1, b.1, d.1) ∈ [(0, 2, 4), (0, 1, 3), (1, 2, 3), (1, 3, 4)] then 0 else g) :
      Word G k), simple_line _⟩⟩

/-- This labelling takes its values in the skeleton of the lines. -/
theorem innerLabel_isIn (g : G) : (innerLabel c g).IsIn (lineSkeleton c) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => ⟨_, rfl⟩⟩

/-- The line of `g` on the triangle `024`, as a label over which the short side of `innerLabel`
sums. -/
def innerShort (g : G) : (innerLabel c g).ShortLabel (lineSkeleton c) :=
  ⟨(line g : Word G k), g, rfl⟩

/-- The line of `g` on the triangles `013`, `123` and `134`, as a label over which the long side
of `innerLabel` sums. -/
def innerLong (g : G) : (innerLabel c g).LongLabel (lineSkeleton c) :=
  ⟨⟨MonoidalSingleObj.star _, trivial⟩, ⟨(line g : Word G k), g, rfl⟩,
    ⟨(line g : Word G k), g, rfl⟩, ⟨(line g : Word G k), g, rfl⟩⟩

section Singleton

variable {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : Deloop G k}
  (t₀₁₂ : (semistrict c).tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : (semistrict c).tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : (semistrict c).tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : (semistrict c).tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : (semistrict c).tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : (semistrict c).tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : (semistrict c).tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : (semistrict c).tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : (semistrict c).tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : (semistrict c).tensorObj O₀₃ O₃₄ ⟶ O₀₄)
  {g : G} (h₀₁₂ : Word.letters t₀₁₂ = (line g : Word G k).letters)
  (h₁₂₃ : Word.letters t₁₂₃ = (line g : Word G k).letters)
  (h₂₃₄ : Word.letters t₂₃₄ = (line g : Word G k).letters)
  (h₀₁₃ : Word.letters t₀₁₃ = (line g : Word G k).letters)
  (h₀₂₃ : Word.letters t₀₂₃ = (line g : Word G k).letters)
  (h₁₂₄ : Word.letters t₁₂₄ = (line g : Word G k).letters)
  (h₁₃₄ : Word.letters t₁₃₄ = (line g : Word G k).letters)
  (h₀₁₄ : Word.letters t₀₁₄ = (line g : Word G k).letters)
  (h₀₂₄ : Word.letters t₀₂₄ = (line g : Word G k).letters)
  (h₀₃₄ : Word.letters t₀₃₄ = (line g : Word G k).letters)

include h₀₁₂ h₁₂₃ h₂₃₄ h₀₁₃ h₀₂₃ h₁₂₄ h₁₃₄ h₀₁₄ h₀₂₄ h₀₃₄

/-- For ten words with the letters of the line of `g` the positive short side has the inverse
interchanger as its entry. -/
theorem toFun_composeShortPos_line
    (a₁ : assocLeft (semistrict c) t₀₂₃ t₀₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₀₂₄)
    (a₃ : assocLeft (semistrict c) t₀₁₂ t₀₂₄ ⟶ assocRight (semistrict c) t₁₂₄ t₀₁₄) :
    Hom.toFun (composeShortPos (semistrict c) t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃)
        (constIx g) (constIx g) =
      Hom.toFun a₁ ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)]) * (c g g)⁻¹ *
        Hom.toFun a₃ ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)]) := by
  have hI : ∀ {L : List (Finset (G × ℕ))}, L = (line g : Word G k).letters →
      Ix L = {[(g, 0)]} := fun e => e ▸ Ix_line g
  have e₄ : assocRight (semistrict c) t₁₂₃ t₀₁₃ = assocLeft (semistrict c) t₀₁₂ t₀₂₃ :=
    hom_eq_of_letters_eq (by rw [letters_assocRight, letters_assocLeft, h₁₂₃, h₀₁₃, h₀₁₂, h₀₂₃])
  have e₂ : assocRight (semistrict c) t₁₃₄ t₀₁₄ = assocLeft (semistrict c) t₀₁₃ t₀₃₄ :=
    hom_eq_of_letters_eq (by rw [letters_assocRight, letters_assocLeft, h₁₃₄, h₀₁₄, h₀₁₃, h₀₃₄])
  have e₀ : assocRight (semistrict c) t₂₃₄ t₁₂₄ = assocLeft (semistrict c) t₁₂₃ t₁₃₄ :=
    hom_eq_of_letters_eq (by rw [letters_assocRight, letters_assocLeft, h₂₃₄, h₁₂₄, h₁₂₃, h₁₃₄])
  have hm := mem_Ix_line_append_line (k := k) g
  obtain ⟨e, he⟩ := exists_composeLongNeg_eqToHom (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄
    t₁₃₄ t₀₁₄ t₀₃₄ e₄ e₂ e₀
  rw [← toFun_vcomp_eqToHom _ e, ← he, composeShortPos_comp_composeLongNeg,
    toFun_pentagonNeg_of_Ix_eq_singleton c _ _ _ _ _ _ _ _ _ _ (hI h₀₁₂) (hI h₁₂₃) (hI h₂₃₄)
      (hI h₀₁₃) (hI h₀₂₃) (hI h₁₂₄) (hI h₁₃₄) (hI h₀₁₄) (hI h₀₂₄) (hI h₀₃₄),
    toFun_eqToHom_self e₀ (by rw [letters_assocRight, h₂₃₄, h₁₂₄]; exact hm),
    toFun_eqToHom_self e₂ (by rw [letters_assocRight, h₁₃₄, h₀₁₄]; exact hm),
    toFun_eqToHom_self e₄ (by rw [letters_assocRight, h₁₂₃, h₀₁₃]; exact hm), deg_singleton]
  ring

/-- For ten words with the letters of the line of `g` the negative short side has the
interchanger as its entry. -/
theorem toFun_composeShortNeg_line
    (b₁ : assocRight (semistrict c) t₂₃₄ t₀₂₄ ⟶ assocLeft (semistrict c) t₀₂₃ t₀₃₄)
    (b₃ : assocRight (semistrict c) t₁₂₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₄) :
    Hom.toFun (composeShortNeg (semistrict c) t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
        (constIx g) (constIx g) =
      Hom.toFun b₃ ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)]) * c g g *
        Hom.toFun b₁ ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)]) := by
  have hI : ∀ {L : List (Finset (G × ℕ))}, L = (line g : Word G k).letters →
      Ix L = {[(g, 0)]} := fun e => e ▸ Ix_line g
  have e₄ : assocLeft (semistrict c) t₀₁₂ t₀₂₃ = assocRight (semistrict c) t₁₂₃ t₀₁₃ :=
    hom_eq_of_letters_eq (by rw [letters_assocRight, letters_assocLeft, h₁₂₃, h₀₁₃, h₀₁₂, h₀₂₃])
  have e₂ : assocLeft (semistrict c) t₀₁₃ t₀₃₄ = assocRight (semistrict c) t₁₃₄ t₀₁₄ :=
    hom_eq_of_letters_eq (by rw [letters_assocRight, letters_assocLeft, h₁₃₄, h₀₁₄, h₀₁₃, h₀₃₄])
  have e₀ : assocLeft (semistrict c) t₁₂₃ t₁₃₄ = assocRight (semistrict c) t₂₃₄ t₁₂₄ :=
    hom_eq_of_letters_eq (by rw [letters_assocRight, letters_assocLeft, h₂₃₄, h₁₂₄, h₁₂₃, h₁₃₄])
  have hm := mem_Ix_line_append_line (k := k) g
  obtain ⟨e, he⟩ := exists_composeLongPos_eqToHom (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄
    t₁₃₄ t₀₁₄ t₀₃₄ e₄ e₂ e₀
  rw [← toFun_eqToHom_vcomp e, ← he, composeLongPos_comp_composeShortNeg,
    toFun_pentagonPos_of_Ix_eq_singleton c _ _ _ _ _ _ _ _ _ _ (hI h₀₁₂) (hI h₁₂₃) (hI h₂₃₄)
      (hI h₀₁₃) (hI h₀₂₃) (hI h₁₂₄) (hI h₁₃₄) (hI h₀₁₄) (hI h₀₂₄) (hI h₀₃₄),
    toFun_eqToHom_self e₀ (by rw [letters_assocLeft, h₁₂₃, h₁₃₄]; exact hm),
    toFun_eqToHom_self e₂ (by rw [letters_assocLeft, h₀₁₃, h₀₃₄]; exact hm),
    toFun_eqToHom_self e₄ (by rw [letters_assocLeft, h₀₁₂, h₀₂₃]; exact hm), deg_singleton]
  ring

end Singleton

section Values

variable (h : (semistrict c).IsPrefusion k) (g : G)

open scoped Classical in
/-- `SC+` sends two identity matrices of the lines of `g` to the matrix with the entry
`(c g g)⁻¹`, the inverse interchanger. -/
theorem shortSide_true_const :
    Hom.toFun ((constLabel c g).shortSide (lineSkeleton c) h (constLabel_isIn c g) true
      (DirectSum.lof k _ _ (constShort c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))))
      (constIx g) (constIx g) = (c g g)⁻¹ := by
  have hm := mem_Ix_line_append_line (k := k) g
  rw [shortSide_true_lof]
  refine (toFun_composeShortPos_line c _ (constLong c g).2.2.1.1 _ (constLong c g).2.1.1 _ _
    (constLong c g).2.2.2.1 _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ _).trans ?_
  erw [toFun_eqToHom_self _ hm]
  rw [one_mul, mul_one]

open scoped Classical in
/-- `SC-` sends two identity matrices of the lines of `g` to the matrix with the entry `c g g`,
the interchanger. -/
theorem shortSide_false_const :
    Hom.toFun ((constLabel c g).shortSide (lineSkeleton c) h (constLabel_isIn c g) false
      (DirectSum.lof k _ _ (constShort c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))))
      (constIx g) (constIx g) = c g g := by
  have hm := mem_Ix_line_append_line (k := k) g
  rw [shortSide_false_lof]
  refine (toFun_composeShortNeg_line c _ (constLong c g).2.2.1.1 _ (constLong c g).2.1.1 _ _
    (constLong c g).2.2.2.1 _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ _).trans ?_
  erw [toFun_eqToHom_self _ hm]
  rw [one_mul, mul_one]

open scoped Classical in
/-- `LC+` sends three identity matrices of the lines of `g` to the identity matrix. -/
theorem longSide_true_const :
    Hom.toFun ((constLabel c g).longSide (lineSkeleton c) h (constLabel_isIn c g) true
      (DirectSum.lof k _ _ (constLong c g) (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)))))
      (constIx g) (constIx g) = 1 := by
  rw [longSide_true_lof]
  obtain ⟨e, he⟩ := exists_composeLongPos_eqToHom (semistrict c)
    ((constLabel c g).tri 0 1 2) (constLong c g).2.2.1.1 ((constLabel c g).tri 2 3 4)
    (constLong c g).2.1.1 ((constLabel c g).tri 0 2 3) ((constLabel c g).tri 1 2 4)
    (constLong c g).2.2.2.1 ((constLabel c g).tri 0 1 4) ((constLabel c g).tri 0 3 4)
    (hom_eq_of_letters_eq rfl) (hom_eq_of_letters_eq rfl) (hom_eq_of_letters_eq rfl)
  rw [he]
  exact toFun_eqToHom_self e ((Ix_pentagonLabels_const c g).1 ▸ Finset.mem_singleton_self _)

open scoped Classical in
/-- `LC-` sends three identity matrices of the lines of `g` to the identity matrix. -/
theorem longSide_false_const :
    Hom.toFun ((constLabel c g).longSide (lineSkeleton c) h (constLabel_isIn c g) false
      (DirectSum.lof k _ _ (constLong c g) (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)))))
      (constIx g) (constIx g) = 1 := by
  rw [longSide_false_lof]
  obtain ⟨e, he⟩ := exists_composeLongNeg_eqToHom (semistrict c)
    ((constLabel c g).tri 0 1 2) (constLong c g).2.2.1.1 ((constLabel c g).tri 2 3 4)
    (constLong c g).2.1.1 ((constLabel c g).tri 0 2 3) ((constLabel c g).tri 1 2 4)
    (constLong c g).2.2.2.1 ((constLabel c g).tri 0 1 4) ((constLabel c g).tri 0 3 4)
    (hom_eq_of_letters_eq rfl) (hom_eq_of_letters_eq rfl) (hom_eq_of_letters_eq rfl)
  rw [he]
  exact toFun_eqToHom_self e ((Ix_pentagonLabels_const c g).2 ▸ Finset.mem_singleton_self _)

/-- A linear map on a triple tensor product is homogeneous in each of the three factors. -/
theorem apply_smul_tmul_three {V₁ V₂ V₃ W : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃] [AddCommGroup W] [Module k W]
    (φ : V₁ ⊗[k] (V₂ ⊗[k] V₃) →ₗ[k] W) {r s t : k} (a : V₁) (b : V₂) (x : V₃) :
    φ ((r • a) ⊗ₜ[k] ((s • b) ⊗ₜ[k] (t • x))) = (r * s * t) • φ (a ⊗ₜ[k] (b ⊗ₜ[k] x)) := by
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul]
  ring_nf

set_option maxHeartbeats 1000000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- On scalar multiples of identity matrices the entry of `LC±` is the product of the three
scalars: none of the three tetrahedra `0123`, `0134`, `1234` is lost. -/
theorem longSide_scalars_const (r s t : k) :
    Hom.toFun ((constLabel c g).longSide (lineSkeleton c) h (constLabel_isIn c g) true
      (DirectSum.lof k _ _ (constLong c g) ((r • eqToHom (hom_eq_of_letters_eq rfl)) ⊗ₜ[k]
        ((s • eqToHom (hom_eq_of_letters_eq rfl)) ⊗ₜ[k]
          (t • eqToHom (hom_eq_of_letters_eq rfl))))))
      (constIx g) (constIx g) = r * s * t := by
  refine (congrArg (fun φ => Hom.toFun φ (constIx g) (constIx g))
    (apply_smul_tmul_three (((constLabel c g).longSide (lineSkeleton c) h
      (constLabel_isIn c g) true).comp (DirectSum.lof k _
        (fun l => (constLabel c g).LongSpace (lineSkeleton c) k true l) (constLong c g)))
      _ _ _)).trans ?_
  exact (congrArg (fun x => r * s * t * x) (longSide_true_const c h g)).trans (mul_one _)

/-- A linear map into a space of 2-morphisms between two words with one multi-index each is
surjective when one of its values has a non-zero entry there. -/
theorem surjective_of_toFun_ne_zero {V : Type*} [AddCommGroup V] [Module k V] {A X : Deloop G k}
    {S T : A ⟶ X} {x y : List (G × ℕ)} (hS : Ix (Word.letters S) = {x})
    (hT : Ix (Word.letters T) = {y}) (f : V →ₗ[k] (S ⟶ T)) (v : V)
    (hv : Hom.toFun (f v) x y ≠ 0) : Function.Surjective f := fun φ =>
  ⟨(Hom.toFun φ x y / Hom.toFun (f v) x y) • v,
    hom_ext_of_Ix_eq_singleton hS hT (by rw [map_smul]; exact div_mul_cancel₀ _ hv)⟩

set_option maxHeartbeats 800000 in
-- the unifier compares the spaces of the summands of both sides and signs
open scoped Classical in
/-- For a labelling with values in the skeleton of the lines the short and long side maps of
either sign are surjective, the pentagon spaces of the lines of `g` being lines: they do not
vanish. -/
theorem surjective_sides_const (s : Bool) :
    Function.Surjective ((constLabel c g).shortSide (lineSkeleton c) h (constLabel_isIn c g) s) ∧
      Function.Surjective
        ((constLabel c g).longSide (lineSkeleton c) h (constLabel_isIn c g) s) := by
  obtain ⟨h0, h3⟩ := Ix_pentagonLabels_const c g
  cases s
  · exact ⟨surjective_of_toFun_ne_zero h3 h0 _ _
        (ne_of_eq_of_ne (shortSide_false_const c h g) (c.ne_zero g g)),
      surjective_of_toFun_ne_zero h3 h0 _ _
        (ne_of_eq_of_ne (longSide_false_const c h g) one_ne_zero)⟩
  · exact ⟨surjective_of_toFun_ne_zero h0 h3 _ _
        (ne_of_eq_of_ne (shortSide_true_const c h g) (inv_ne_zero (c.ne_zero g g))),
      surjective_of_toFun_ne_zero h0 h3 _ _
        (ne_of_eq_of_ne (longSide_true_const c h g) one_ne_zero)⟩

open scoped Classical in
/-- The short side is a sum over all labels `[024]`: the label on `024` of the labelling itself
does not enter. -/
theorem shortSide_inner :
    Hom.toFun ((innerLabel c g).shortSide (lineSkeleton c) h (innerLabel_isIn c g) false
      (DirectSum.lof k _ _ (innerShort c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))))
      (constIx g) (constIx g) = c g g := by
  have hm := mem_Ix_line_append_line (k := k) g
  rw [shortSide_false_lof]
  refine (toFun_composeShortNeg_line c _ (innerLong c g).2.2.1.1 _ (innerLong c g).2.1.1 _ _
    (innerLong c g).2.2.2.1 _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ _).trans ?_
  erw [toFun_eqToHom_self _ hm]
  rw [one_mul, mul_one]

open scoped Classical in
/-- The long side is a sum over all labels of the inner triangles: the labels of the labelling
itself on them do not enter. -/
theorem longSide_inner :
    Hom.toFun ((innerLabel c g).longSide (lineSkeleton c) h (innerLabel_isIn c g) true
      (DirectSum.lof k _ _ (innerLong c g) (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)))))
      (constIx g) (constIx g) = 1 := by
  rw [longSide_true_lof]
  obtain ⟨e, he⟩ := exists_composeLongPos_eqToHom (semistrict c)
    ((innerLabel c g).tri 0 1 2) (innerLong c g).2.2.1.1 ((innerLabel c g).tri 2 3 4)
    (innerLong c g).2.1.1 ((innerLabel c g).tri 0 2 3) ((innerLabel c g).tri 1 2 4)
    (innerLong c g).2.2.2.1 ((innerLabel c g).tri 0 1 4) ((innerLabel c g).tri 0 3 4)
    (hom_eq_of_letters_eq rfl) (hom_eq_of_letters_eq rfl) (hom_eq_of_letters_eq rfl)
  rw [he]
  exact toFun_eqToHom_self e ((Ix_pentagonLabels_const c g).1 ▸ Finset.mem_singleton_self _)

/-- Only the summand of the line of `g` contributes to the short side: the summand of every
other line is zero. -/
theorem shortSpace_eq_zero_of_ne {d : G} (hd : d ≠ g)
    (t : (constLabel c g).ShortSpace (lineSkeleton c) k true ⟨(line d : Word G k), d, rfl⟩) :
    t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a b =>
    have ha : a = 0 := by
      refine eq_zero_of_Ix_eq_singleton (x := [(g, 0)] ++ [(g, 0)]) (y := [(g, 0)] ++ [(d, 0)])
        ?_ ?_ ?_ a
      · exact (congrArg Ix (letters_assocLeft c _ _)).trans
          (Ix_append_eq_singleton (Ix_line g) (Ix_line g))
      · exact (congrArg Ix (letters_assocRight c _ _)).trans
          (Ix_append_eq_singleton (Ix_line g) (Ix_line d))
      · simp only [deg_append, deg_singleton]
        exact fun e => hd (add_left_cancel e).symm
    rw [ha, TensorProduct.zero_tmul]

end Values

section Twisted

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k) (χ : AddChar G k)
  (hχ : ∀ g, χ g ^ 4 = 1) (g : G)

/-- With the structure twisted by `χ` two opposite 2-morphisms between words of three lines of
`g` pair to the product of their entries times the product of the dimensions of the lines. -/
theorem signDual_false_twisted {A X : Deloop G k} {L R : A ⟶ X}
    (hL : Ix (Word.letters L) = {constIx g}) (hR : Ix (Word.letters R) = {constIx g})
    (x : SignHom true L R) (y : SignHom false L R) :
    signDual h (pivotalT c χ hχ) L R false x y =
      (χ g ^ 2) ^ 3 *
        (Hom.toFun y (constIx g) (constIx g) * Hom.toFun x (constIx g) (constIx g)) := by
  refine (tracePairingT_apply c χ hχ h L R x y).trans ?_
  simp only [hL, hR, Finset.sum_singleton]
  rw [char_neg_mul_char_neg_of_pow_four hχ, deg_append, deg_append, deg_singleton,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

open scoped Classical in
/-- For the pivotal structure twisted by `χ` the transpose `SC-∨` of the identity of the source
word pairs with two identity matrices to the product of the dimensions of the three lines of
that word and of `c g g`. -/
theorem shortSideDual_const_twisted :
    shortPairing (constLabel c g) (lineSkeleton c) h (pivotalT c χ hχ) false (constShort c g)
      (DirectSum.component k _ _ (constShort c g)
        ((constLabel c g).shortSideDual (lineSkeleton c) h (pivotalT c χ hχ) (constLabel_isIn c g)
          false (eqToHom (hom_eq_of_letters_eq (List.append_assoc _ _ _)))))
      (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)) =
        (χ g ^ 2) ^ 3 * c g g := by
  refine (shortSideDual_pairing _ _ h (pivotalT c χ hχ) _ false _ _ _).trans ?_
  refine (signDual_false_twisted c h χ hχ g (Ix_pentagonLabels_const c g).1
    (Ix_pentagonLabels_const c g).2 _ _).trans (congrArg ((χ g ^ 2) ^ 3 * ·) ?_)
  exact (congrArg₂ (· * ·) (shortSide_false_const c h g) (toFun_eqToHom_self _
    ((Ix_pentagonLabels_const c g).1 ▸ Finset.mem_singleton_self _))).trans (mul_one _)

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- For the pivotal structure twisted by `χ` the transpose `LC-∨` of the identity of the source
word pairs with three identity matrices to the product of the dimensions of its three lines. -/
theorem longSideDual_const_twisted :
    longPairing (constLabel c g) (lineSkeleton c) h (pivotalT c χ hχ) false (constLong c g)
      (DirectSum.component k _ _ (constLong c g)
        ((constLabel c g).longSideDual (lineSkeleton c) h (pivotalT c χ hχ) (constLabel_isIn c g)
          false (eqToHom (hom_eq_of_letters_eq (List.append_assoc _ _ _)))))
      (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))) =
        (χ g ^ 2) ^ 3 := by
  refine (longSideDual_pairing _ _ h (pivotalT c χ hχ) _ false _ _ _).trans ?_
  refine (signDual_false_twisted c h χ hχ g (Ix_pentagonLabels_const c g).1
    (Ix_pentagonLabels_const c g).2 _ _).trans ?_
  exact (congrArg ((χ g ^ 2) ^ 3 * ·) ((congrArg₂ (· * ·) (longSide_false_const c h g)
    (toFun_eqToHom_self _ ((Ix_pentagonLabels_const c g).1 ▸ Finset.mem_singleton_self _))).trans
      (mul_one _))).trans (mul_one _)

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- For the twisted structure `Z+` has the coefficient `c g g` times the product of the dimensions
of the three lines of the source word. -/
theorem zPos_const_twisted :
    shortPairing (constLabel c g) (lineSkeleton c) h (pivotalT c χ hχ) false (constShort c g)
      ((constLabel c g).zPos (lineSkeleton c) h (pivotalT c χ hχ) (constLabel_isIn c g)
        (constLong c g) (constShort c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))))
      (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)) =
        (χ g ^ 2) ^ 3 * c g g := by
  refine (shortSideDual_pairing _ _ h (pivotalT c χ hχ) _ false _ _ _).trans ?_
  refine (signDual_false_twisted c h χ hχ g (Ix_pentagonLabels_const c g).1
    (Ix_pentagonLabels_const c g).2 _ _).trans (congrArg ((χ g ^ 2) ^ 3 * ·) ?_)
  exact (congrArg₂ (· * ·) (shortSide_false_const c h g) (longSide_true_const c h g)).trans
    (mul_one _)

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- For the twisted structure `Z-` has the coefficient `(c g g)⁻¹` times the product of the
dimensions of the three lines of the source word. -/
theorem zNeg_const_twisted :
    longPairing (constLabel c g) (lineSkeleton c) h (pivotalT c χ hχ) false (constLong c g)
      ((constLabel c g).zNeg (lineSkeleton c) h (pivotalT c χ hχ) (constLabel_isIn c g)
        (constShort c g) (constLong c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)))
      (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))) =
        (χ g ^ 2) ^ 3 * (c g g)⁻¹ := by
  refine (longSideDual_pairing _ _ h (pivotalT c χ hχ) _ false _ _ _).trans ?_
  refine (signDual_false_twisted c h χ hχ g (Ix_pentagonLabels_const c g).1
    (Ix_pentagonLabels_const c g).2 _ _).trans (congrArg ((χ g ^ 2) ^ 3 * ·) ?_)
  exact (congrArg₂ (· * ·) (longSide_false_const c h g) (shortSide_true_const c h g)).trans
    (one_mul _)

end Twisted

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- For the lines of one degree `g` and identity matrices on the five tetrahedra `Z+` has the
coefficient `c g g`. -/
theorem zPos_const (g : G) :
    shortPairing (constLabel c g) (lineSkeleton c) h (pivotal c) false (constShort c g)
      ((constLabel c g).zPos (lineSkeleton c) h (pivotal c) (constLabel_isIn c g) (constLong c g) (constShort c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))))
      (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)) = c g g := by
  have hx : Ix (Word.letters (line g : Word G k)) = {[(g, 0)]} := Ix_line g
  have hm : ([(g, 0)] ++ [(g, 0)] : List (G × ℕ)) ∈ Ix
      ((line g : Word G k).letters ++ (line g : Word G k).letters) :=
    append_mem_Ix_append (by rw [hx]; exact Finset.mem_singleton_self _)
      (by rw [hx]; exact Finset.mem_singleton_self _)
  refine (zPos_pairing _ _ h (pivotal c) (constLabel_isIn c g) _ _ _ _ _ _ _).trans ?_
  refine (endUnitEquiv_backTrace_pentagonPos c _ _ _ _ _ _ _ _ _ _ hx hx hx hx hx hx hx hx hx hx
    h _ _ _ _ _).trans ?_
  erw [toFun_eqToHom_self _ hm]
  simp

/-- For the lines of one degree `g` and identity matrices on the five tetrahedra `Z-` has the
coefficient `(c g g)⁻¹`. -/
theorem zNeg_const (g : G) :
    longPairing (constLabel c g) (lineSkeleton c) h (pivotal c) false (constLong c g)
      ((constLabel c g).zNeg (lineSkeleton c) h (pivotal c) (constLabel_isIn c g) (constShort c g) (constLong c g)
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl)))
      (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k]
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl))) =
      (c g g)⁻¹ := by
  have hx : Ix (Word.letters (line g : Word G k)) = {[(g, 0)]} := Ix_line g
  have hm : ([(g, 0)] ++ [(g, 0)] : List (G × ℕ)) ∈ Ix
      ((line g : Word G k).letters ++ (line g : Word G k).letters) :=
    append_mem_Ix_append (by rw [hx]; exact Finset.mem_singleton_self _)
      (by rw [hx]; exact Finset.mem_singleton_self _)
  refine (zNeg_pairing _ _ h (pivotal c) (constLabel_isIn c g) _ _ _ _ _ _ _).trans ?_
  refine (endUnitEquiv_backTrace_pentagonNeg c _ _ _ _ _ _ _ _ _ _ hx hx hx hx hx hx hx hx hx hx
    h _ _ _ _ _).trans ?_
  erw [toFun_eqToHom_self _ hm]
  simp

end Words

section Example

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The 2-category of words graded by `ℤ/4` with the bicharacter of `i` is prefusion, and there the
coefficients of `Z+` and `Z-` for the lines of degree `1` are `i` and `-i`. -/
theorem values_zmod_four :
    let c := rootBichar 4 Complex.I Complex.I_pow_four
    let σ := constLabel c 1
    let ω := lineSkeleton c
    let h := isPrefusion c
    let S := pivotal c
    let hσ := constLabel_isIn c 1
    shortPairing σ ω h S false (constShort c 1)
        (σ.zPos ω h S hσ (constLong c 1) (constShort c 1)
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ]
            (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl))))
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl)) = Complex.I ∧
      longPairing σ ω h S false (constLong c 1)
        (σ.zNeg ω h S hσ (constShort c 1) (constLong c 1)
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl)))
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ]
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl))) =
        -Complex.I := by
  intro c σ ω h S hσ
  have e : c 1 1 = Complex.I := rootBichar_one_one 4 Complex.I Complex.I_pow_four
  exact ⟨(zPos_const c (isPrefusion c) 1).trans e,
    (zNeg_const c (isPrefusion c) 1).trans (by rw [e, Complex.inv_I])⟩

open scoped Classical in
/-- With the spherical structure twisted by `j ↦ i ^ j` the lines of degree `1` have dimension
`-1`, and the transposes take the values `-i` and `-1`. -/
theorem dual_values_zmod_four :
    let c := rootBichar 4 Complex.I Complex.I_pow_four
    let σ := constLabel c 1
    let ω := lineSkeleton c
    let h := isPrefusion c
    let S := pivotalT c ZMod.stdAddChar stdAddChar_pow_four
    let hσ := constLabel_isIn c 1
    S.IsSpherical ∧
      shortPairing σ ω h S false (constShort c 1)
        (DirectSum.component ℂ _ _ (constShort c 1) (σ.shortSideDual ω h S hσ false
          (eqToHom (hom_eq_of_letters_eq (List.append_assoc _ _ _)))))
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl)) =
          -Complex.I ∧
      longPairing σ ω h S false (constLong c 1)
        (DirectSum.component ℂ _ _ (constLong c 1) (σ.longSideDual ω h S hσ false
          (eqToHom (hom_eq_of_letters_eq (List.append_assoc _ _ _)))))
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ]
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl))) = -1 := by
  intro c σ ω h S hσ
  have e : c 1 1 = Complex.I := rootBichar_one_one 4 Complex.I Complex.I_pow_four
  refine ⟨isSpherical_pivotalT c _ _,
    (shortSideDual_const_twisted c (isPrefusion c) _ stdAddChar_pow_four 1).trans ?_,
    (longSideDual_const_twisted c (isPrefusion c) _ stdAddChar_pow_four 1).trans ?_⟩
  · rw [e, stdAddChar_one_sq]; ring
  · rw [stdAddChar_one_sq]; ring

end Example

end DouglasReutter.PentagonCompositionSanity
