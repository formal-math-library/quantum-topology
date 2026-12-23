import Canon.Topology.VectorBundle.Classical.Defs
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

open Set
open scoped unitInterval

noncomputable section

namespace HT.Witnesses.Topology.VectorBundle.Classical.Defs

/-- The punctured complex plane `ℂ \ {0}`. -/
abbrev PuncturedPlane : Type := {z : ℂ // z ≠ 0}

/-- The squaring map `z ↦ z²` of the punctured plane. -/
def squareMap (z : PuncturedPlane) : PuncturedPlane := ⟨(z : ℂ) ^ 2, pow_ne_zero 2 z.2⟩

/-- The squaring map is a (two-sheeted) covering map. -/
theorem isCoveringMap_squareMap : IsCoveringMap squareMap :=
  isCoveringMap_npow (𝕜 := ℂ) 2 two_ne_zero

/-- The `0`-sphere `S⁰ = {±1} ⊆ ℝ¹`. -/
abbrev ZeroSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1

/-- The point `±1` of `S⁰`, the sign given by a boolean. -/
def zeroSpherePt (b : Bool) : ZeroSphere :=
  ⟨EuclideanSpace.single 0 (if b then 1 else -1), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    cases b <;> simp⟩

/-- A point of `S⁰ ⊆ ℝ¹` has coordinate `1` or `-1`. -/
lemma zeroSphere_coord (x : ZeroSphere) : x.1 0 = 1 ∨ x.1 0 = -1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] at h
  exact (abs_eq zero_le_one).1 h

/-- `S⁰` is the two-point set `{1, -1}`. -/
def zeroSphereEquiv : ZeroSphere ≃ Bool where
  toFun x := decide (0 < x.1 0)
  invFun := zeroSpherePt
  left_inv x := by
    apply Subtype.ext
    ext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rcases zeroSphere_coord x with h | h <;> simp [zeroSpherePt, h]
  right_inv b := by cases b <;> simp [zeroSpherePt]

/-- A square root of a point of the punctured plane. -/
def sqrtPt (w : PuncturedPlane) : PuncturedPlane :=
  ⟨(w : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹, fun h => w.2 (by
    rw [← Complex.cpow_nat_inv_pow (w : ℂ) two_ne_zero, h, zero_pow two_ne_zero])⟩

lemma sqrtPt_sq (w : PuncturedPlane) : ((sqrtPt w : ℂ)) ^ 2 = w :=
  Complex.cpow_nat_inv_pow (w : ℂ) two_ne_zero

lemma neg_sqrtPt_ne (w : PuncturedPlane) : -(sqrtPt w : ℂ) ≠ sqrtPt w := fun h =>
  (sqrtPt w).2 (by linear_combination -h / 2)

/-- The fibre of the squaring map over `w` is the pair `{r, -r}`, `r = √w`. -/
def squareFiberEquiv (w : PuncturedPlane) : squareMap ⁻¹' {w} ≃ Bool where
  toFun z := decide ((z.1 : ℂ) = sqrtPt w)
  invFun b := ⟨if b then sqrtPt w else ⟨-(sqrtPt w : ℂ), neg_ne_zero.2 (sqrtPt w).2⟩, by
    cases b
    · exact Subtype.ext (by simp [squareMap, sqrtPt_sq])
    · exact Subtype.ext (by simp [squareMap, sqrtPt_sq])⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    have hz' : (z : ℂ) ^ 2 = (sqrtPt w : ℂ) ^ 2 := by
      rw [sqrtPt_sq]; exact congrArg Subtype.val hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz' with h | h
    · apply Subtype.ext; simp only [h, decide_true, if_true]; exact Subtype.ext h.symm
    · apply Subtype.ext
      simp only [h, neg_sqrtPt_ne, decide_false]
      exact Subtype.ext h.symm
  right_inv b := by cases b <;> simp [neg_sqrtPt_ne]

/-- The squaring map `ℂ \ {0} → ℂ \ {0}`, `z ↦ z²`, is a `0`-spherical fibration: a covering
map (so a Hurewicz fibration, Hatcher Prop. 1.30) whose fibres `{r, -r}` are copies of
`S⁰ ⊆ ℝ¹`. Up to homotopy it is the double cover `S¹ → S¹`, the sphere bundle of the Möbius
line bundle; its total space is connected, so it is not the product `B × S⁰ → B`.
Catalogue: ht-def-spherical-fibration-2. -/
theorem squareMap_isSphericalFibration : IsSphericalFibration 0 squareMap where
  continuous := isCoveringMap_squareMap.continuous
  isHFibration Z _ e h hh := by
    let swap : C(Z × I, I × Z) := ⟨Prod.swap, continuous_swap⟩
    let H : C(I × Z, PuncturedPlane) := h.comp ⟨Prod.swap, continuous_swap⟩
    have H0 : ∀ z, H (0, z) = squareMap (e z) := fun z => hh z
    refine ⟨(isCoveringMap_squareMap.liftHomotopy H e H0).comp swap, fun z => ?_, fun w => ?_⟩
    · exact isCoveringMap_squareMap.liftHomotopy_zero H e H0 z
    · exact congr_fun (isCoveringMap_squareMap.liftHomotopy_lifts H e H0) (w.2, w.1)
  fiber_homotopyEquiv w := by
    have : Finite (squareMap ⁻¹' {w}) := Finite.of_equiv _ (squareFiberEquiv w).symm
    have : Finite ZeroSphere := Finite.of_equiv _ zeroSphereEquiv.symm
    exact ⟨Homeomorph.toHomotopyEquiv
      { toEquiv := (squareFiberEquiv w).trans zeroSphereEquiv.symm
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }⟩

end HT.Witnesses.Topology.VectorBundle.Classical.Defs

