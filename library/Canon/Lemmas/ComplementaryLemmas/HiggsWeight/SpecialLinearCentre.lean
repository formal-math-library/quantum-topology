import Canon.Lemmas.ComplementaryLemmas.HiggsWeight.CentralTranslation
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.GlobalPoints
import Canon.Lemmas.LanglandsTheory.RunDetExamples.AdjointTwist
import Canon.Lemmas.StatementNotions.AdjointSectionBracket.TrivialTorsor

/-!
# The centre of `SL₂`

A point of the group scheme `SL₂` over `ℚ` with values in a scheme `W` is a matrix of global
functions of `W` with determinant one. If the global functions are a domain, the centre of `SL₂` has
exactly the two points `±1` over `W`.

## Main results

* `ComplementaryLemmas.HiggsWeight.card_centreSections_slTwo`: the centre has two sections
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite WithConv
open HopfAlgebra HopfAlgebra.SpecialLinearFunctions ClassicalLanglands LanglandsTheory.RunDetExamples
open AlgebraicGeometry
open scoped MonObj

namespace ComplementaryLemmas.HiggsWeight

/-- The group scheme `SL₂` over `ℚ`. -/
abbrev slTwo : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))

variable {W W' : Over (Spec (CommRingCat.of ℚ))}

/-- The matrix of a point of `SL₂`. -/
def pointMatrix (g : W ⟶ slTwo) : Matrix (Fin 2) (Fin 2) (globalFunctions W) :=
  ((globalPointsEquiv W).symm g).ofConv.mapMatrix (generic ℚ 2)

/-- A point is determined by its matrix. -/
theorem pointMatrix_injective : Function.Injective (pointMatrix (W := W)) := by
  intro g h e
  refine (globalPointsEquiv W).symm.injective (ofConv_injective (algHom_ext fun i j => ?_))
  exact congrFun (congrFun e i) j

/-- The matrix of a product. -/
theorem pointMatrix_mul (g h : W ⟶ slTwo) : pointMatrix (g * h) = pointMatrix g * pointMatrix h := by
  rw [pointMatrix, map_mul, mapMatrix_mul]
  rfl

/-- The matrix of a pullback. -/
theorem pointMatrix_comp (f : W' ⟶ W) (g : W ⟶ slTwo) :
    pointMatrix (f ≫ g) = (pointMatrix g).map (globalMap f) := by
  obtain ⟨a, rfl⟩ := (globalPointsEquiv W).surjective g
  rw [comp_globalPointsEquiv, pointMatrix, pointMatrix, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply]
  rfl

/-- Every matrix of determinant one is the matrix of a point. -/
theorem exists_pointMatrix (N : Matrix (Fin 2) (Fin 2) (globalFunctions W)) (hN : N.det = 1) :
    ∃ g : W ⟶ slTwo, pointMatrix g = N :=
  ⟨globalPointsEquiv W (toConv (lift N hN)), by
    ext i j
    rw [pointMatrix, MulEquiv.symm_apply_apply]
    exact lift_entry N hN i j⟩

/-- The determinant of the matrix of a point is one. -/
theorem det_pointMatrix (g : W ⟶ slTwo) : (pointMatrix g).det = 1 := by
  rw [pointMatrix, ← AlgHom.map_det, det_generic, map_one]

/-- The points of the centre are `±1`. -/
theorem mem_center_slTwo_iff [IsDomain (globalFunctions W)] (z : W ⟶ slTwo) :
    z ∈ (GroupScheme.center slTwo).obj (op W) ↔ pointMatrix z = 1 ∨ pointMatrix z = -1 := by
  constructor
  · intro hz
    have key (N : Matrix (Fin 2) (Fin 2) (globalFunctions W)) (hN : N.det = 1) :
        pointMatrix z * N = N * pointMatrix z := by
      obtain ⟨g, rfl⟩ := exists_pointMatrix N hN
      have h := hz (𝟙 W) g
      rw [Category.id_comp, Category.comp_id] at h
      rw [← pointMatrix_mul, ← pointMatrix_mul]
      exact congrArg pointMatrix h
    have h1 := key !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
    have h2 := key !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])
    have hd := det_pointMatrix z
    obtain ⟨a, b, c, d, hM⟩ : ∃ a b c d, pointMatrix z = !![a, b; c, d] :=
      ⟨_, _, _, _, Matrix.eta_fin_two _⟩
    rw [hM] at h1 h2 hd ⊢
    have hc : c = 0 := by
      have h := congrFun (congrFun h1 0) 0
      simpa [Matrix.mul_apply] using h
    have hb : b = 0 := by
      have h := congrFun (congrFun h2 0) 0
      simpa [Matrix.mul_apply] using h
    have ha : a = d := by
      have h := congrFun (congrFun h1 0) 1
      simpa [Matrix.mul_apply, hb] using h
    subst hb hc ha
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_self_eq_one_iff] at hd
    rcases hd with rfl | rfl
    · exact Or.inl Matrix.one_fin_two.symm
    · refine Or.inr ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · intro hz T f h
    refine pointMatrix_injective ?_
    rw [pointMatrix_mul, pointMatrix_mul, pointMatrix_comp]
    rcases hz with hz | hz <;> rw [hz]
    · rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]
    · rw [Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _), neg_one_mul,
        mul_neg_one]

/-- Over a scheme whose global functions are a domain the centre of `SL₂` has two sections. -/
theorem card_centreSections_slTwo [IsDomain (globalFunctions W)] :
    Nat.card (centreSections slTwo W) = 2 := by
  obtain ⟨e, he⟩ := exists_pointMatrix (W := W) (-1) (by simp [Matrix.det_fin_two])
  have h1 : pointMatrix (1 : W ⟶ slTwo) = 1 := by
    rw [pointMatrix, map_one, mapMatrix_one]
  have h : (centreSections slTwo W : Set (W ⟶ slTwo)) = {1, e} := by
    ext z
    refine (mem_center_slTwo_iff z).trans ?_
    rw [← he, ← h1, pointMatrix_injective.eq_iff, pointMatrix_injective.eq_iff]
    rfl
  rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq, Set.ncard_pair]
  rintro rfl
  rw [h1] at he
  have h2 := congrFun (congrFun he 0) 0
  have := algebraRat.charZero (globalFunctions W)
  rw [Matrix.one_apply_eq, Matrix.neg_apply, Matrix.one_apply_eq, self_eq_neg] at h2
  exact one_ne_zero h2

/-- The global functions of the point, as the curve times itself, are a domain. -/
theorem isDomain_globalFunctions_point : IsDomain (globalFunctions
    ((Over.pullback (𝟙 (Spec (CommRingCat.of ℚ)))).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))))) := by
  let Y := (Over.pullback (𝟙 (Spec (CommRingCat.of ℚ)))).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))
  have : IsIso (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).hom :=
    inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℚ))))
  have : IsIso Y.hom := inferInstanceAs (IsIso (Limits.pullback.snd _ _))
  have e : Γ(Spec (CommRingCat.of ℚ), ⊤) ≅ Γ(Y.left, ⊤) := Scheme.Γ.mapIso (asIso Y.hom).op
  exact ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).symm ≪≫
    e).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain ℚ
end ComplementaryLemmas.HiggsWeight
