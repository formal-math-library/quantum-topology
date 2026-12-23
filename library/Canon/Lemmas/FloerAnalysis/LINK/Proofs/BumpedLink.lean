/-
A link pushed along parallels in its tubes, out of the tubes over one short interval on each
component.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.ProductCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bumped links

In a tube the components may be moved along parallels at a variable radius.  With the radius
`1 + κ (cos x - cos ε)` at the distance `x` from a chosen parameter the moved link is outside the
tube exactly over an interval of half width `ε` on every component, and it is isotopic to the
link.

## Main definitions and results

* `FloerAnalysis.Link.bump κ ε x`: the radius;
* `FloerAnalysis.Link.bumpedLink`: the moved link;
* `FloerAnalysis.Link.isotopicB_bumpedLink`: it is isotopic to the link.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Link

variable {κ ε x : ℝ}

/-- The radius at the distance `x` from the middle of the bump. -/
def bump (κ ε x : ℝ) : ℝ := 1 + κ * (Real.cos x - Real.cos ε)

/-- The radius has period `2π`. -/
theorem bump_add_int_mul (κ ε x : ℝ) (k : ℤ) : bump κ ε (x + k * (2 * π)) = bump κ ε x := by
  rw [bump, bump, Real.cos_add_int_mul_two_pi]

/-- The radius is smooth. -/
theorem contDiff_bump (κ ε : ℝ) : ContDiff ℝ ∞ (bump κ ε) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.sub contDiff_const))

/-- The radius differs from one by at most `2κ`. -/
theorem abs_bump_sub_one_le (hκ : 0 ≤ κ) (ε x : ℝ) : |bump κ ε x - 1| ≤ 2 * κ := by
  have h1 := Real.cos_le_one x
  have h2 := Real.neg_one_le_cos x
  have h3 := Real.cos_le_one ε
  have h4 := Real.neg_one_le_cos ε
  rw [bump, abs_le]
  constructor <;> nlinarith

/-- The radius exceeds one exactly on the interval of half width `ε`. -/
theorem one_lt_bump_iff (hκ : 0 < κ) (hε : 0 ≤ ε) (hεπ : ε ≤ π) (hx : |x| ≤ π) :
    1 < bump κ ε x ↔ |x| < ε := by
  rw [bump, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hκ, sub_pos, ← Real.cos_abs x,
    Real.strictAntiOn_cos.lt_iff_gt ⟨hε, hεπ⟩ ⟨abs_nonneg x, hx⟩]

/-- The radius is one exactly at the ends of the interval. -/
theorem bump_eq_one_iff (hκ : κ ≠ 0) (hε : 0 ≤ ε) (hεπ : ε ≤ π) (hx : |x| ≤ π) :
    bump κ ε x = 1 ↔ |x| = ε := by
  rw [bump, add_eq_left, mul_eq_zero, or_iff_right hκ, sub_eq_zero, ← Real.cos_abs x,
    Real.injOn_cos.eq_iff ⟨abs_nonneg x, hx⟩ ⟨hε, hεπ⟩]

/-- Every parameter is a short distance from the middle of a bump, up to whole turns. -/
theorem exists_eq_add_int_mul (a s : ℝ) : ∃ (x : ℝ) (k : ℤ), |x| ≤ π ∧ s = a + x + k * (2 * π) := by
  refine ⟨toIocMod Real.two_pi_pos (-π) (s - a), toIocDiv Real.two_pi_pos (-π) (s - a), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc Real.two_pi_pos (-π) (s - a)
    rw [abs_le]
    exact ⟨h1.le, by linarith⟩
  · rw [← zsmul_eq_mul]
    linarith [toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (s - a)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The components moved to the radius `u` times the bump along the parallels at the angles
`θ`. -/
def bumpedLink (T : Knot.Tube L) (a θ : Fin n → ℝ) (ε κ u : ℝ) : Knot.Link (𝓡 3) M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun i s := T i (s, ((u * bump κ ε (s - a i) : ℝ) : ℂ) * Circle.exp (θ i))
  contMDiff' i := Knot.Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_id
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_bump κ ε).comp (contDiff_id.sub contDiff_const)))).mul contDiff_const)
  periodic' i s := by
    show T i (s + 2 * π, _) = _
    rw [T.periodic, show s + 2 * π - a i = s - a i + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      bump_add_int_mul]
  mfderiv_ne_zero' i s := by
    have h : Differentiable ℝ fun s : ℝ =>
        ((u * bump κ ε (s - a i) : ℝ) : ℂ) * (Circle.exp (θ i) : ℂ) :=
      (Complex.ofRealCLM.differentiable.comp ((((contDiff_bump κ ε).comp
        (contDiff_id.sub contDiff_const)).differentiable (by simp)).const_mul u)).mul_const _
    exact Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id s)
      (h s).hasDerivAt (Or.inl one_ne_zero) (T.mfderiv_injective i _)
  injective' _ _ _ _ h := ⟨(T.injective h).1, (T.injective h).2.2⟩

/-- The components of the moved link. -/
theorem bumpedLink_apply (T : Knot.Tube L) (a θ : Fin n → ℝ) (ε κ u : ℝ) (i : Fin n) (s : ℝ) :
    bumpedLink T a θ ε κ u i s =
      T i (s, ((u * bump κ ε (s - a i) : ℝ) : ℂ) * Circle.exp (θ i)) := rfl

/-- **The moved link is isotopic to the link.** -/
theorem isotopicB_bumpedLink (T : Knot.Tube L) (a θ : Fin n → ℝ) (ε κ : ℝ) :
    L.IsotopicB (bumpedLink T a θ ε κ 1) := by
  have hF : Knot.Link.IsSmoothFamily fun u => bumpedLink T a θ ε κ u := fun i => by
    show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ =>
      T i (p.2, ((p.1 * bump κ ε (p.2 - a i) : ℝ) : ℂ) * (Circle.exp (θ i) : ℂ))
    exact (T.contMDiff i).comp ((Knot.Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Knot.Link.contMDiff_prod_iff_contDiff.2
        ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
          ((contDiff_bump κ ε).comp (contDiff_snd.sub contDiff_const)))).mul contDiff_const)))
  have h := Knot.Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : bumpedLink T a θ ε κ 0 = L := Knot.Link.ext fun i s => by
    simp [bumpedLink_apply, T.core]
  rwa [h0] at h

end FloerAnalysis.Link
