/-
The cyclic order of a finite set of points of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finite.Prod

/-!
# The next point on the circle

Every point of a finite set of the circle has a next one in the positive direction, possibly
itself after a full turn, and going to the next one permutes the set.

## Main results

* `FloerAnalysis.Surgery.exists_cyclicSucc`: the permutation.
-/

open Set
open scoped Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- Angles with one point that differ by less than a full turn are equal. -/
theorem eq_of_exp_eq_of_abs_lt {s t : ℝ} (h : Circle.exp s = Circle.exp t)
    (hlt : |s - t| < 2 * π) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.two_pi_pos
  have h1 : (m : ℝ) < 1 := by nlinarith [(abs_lt.1 hlt).2]
  have h2 : (-1 : ℝ) < m := by nlinarith [(abs_lt.1 hlt).1]
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : (-1 : ℤ) < m := by exact_mod_cast h2
    omega
  simpa [this] using hm

/-- **Going to the next point.**  A finite set of the circle has a permutation taking each point
to the first one met from it in the positive direction. -/
theorem exists_cyclicSucc {U : Set Circle} (hU : U.Finite) :
    ∃ e : Equiv.Perm U, ∀ (u : U) (θ : ℝ), Circle.exp θ = u →
      ∃ θ', θ < θ' ∧ θ' ≤ θ + 2 * π ∧ Circle.exp θ' = e u ∧
        ∀ t ∈ Ioo θ θ', Circle.exp t ∉ U := by
  have := hU.to_subtype
  have hπ := Real.two_pi_pos
  -- the first point after a given angle
  have hfirst : ∀ θ : ℝ, Circle.exp θ ∈ U →
      ∃ θ', θ < θ' ∧ θ' ≤ θ + 2 * π ∧ Circle.exp θ' ∈ U ∧ ∀ t ∈ Ioo θ θ', Circle.exp t ∉ U := by
    intro θ hθ
    set T := {t : ℝ | t ∈ Ioc θ (θ + 2 * π) ∧ Circle.exp t ∈ U}
    have hT : T.Finite := by
      refine Set.Finite.of_finite_image (hU.subset (image_subset_iff.2 fun t ht => ht.2))
        fun s hs t ht h => eq_of_exp_eq_of_abs_lt h (abs_lt.2 ⟨?_, ?_⟩)
      · linarith [hs.1.1, ht.1.2]
      · linarith [hs.1.2, ht.1.1]
    obtain ⟨θ', ⟨hθ', hmem⟩, hmin⟩ := hT.exists_minimalFor (fun t => t) T
      ⟨θ + 2 * π, ⟨by linarith, le_rfl⟩, by rwa [Circle.exp_add_two_pi]⟩
    refine ⟨θ', hθ'.1, hθ'.2, hmem, fun t ht htU => ?_⟩
    have := hmin (j := t) ⟨⟨ht.1, ht.2.le.trans hθ'.2⟩, htU⟩ ht.2.le
    linarith [ht.2]
  choose g hg1 hg2 hg3 hg4 using fun u : U =>
    hfirst (Complex.arg (u : Circle)) (by rw [Circle.exp_arg]; exact u.2)
  let F : U → U := fun u => ⟨Circle.exp (g u), hg3 u⟩
  -- the choice of the angle does not matter
  have hF : ∀ (u : U) (θ : ℝ), Circle.exp θ = u → ∃ θ', θ < θ' ∧ θ' ≤ θ + 2 * π ∧
      Circle.exp θ' = (F u : Circle) ∧ ∀ t ∈ Ioo θ θ', Circle.exp t ∉ U := by
    intro u θ hθ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hθ.trans (Circle.exp_arg (u : Circle)).symm)
    have he : ∀ t, Circle.exp (t + m * (2 * π)) = Circle.exp t := fun t => by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    refine ⟨g u + m * (2 * π), by linarith [hg1 u], by linarith [hg2 u], he _, fun t ht htU => ?_⟩
    refine hg4 u (t - m * (2 * π)) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    rwa [← he, sub_add_cancel]
  have hinj : Function.Injective F := by
    intro u v huv
    obtain ⟨θu, hu1, -, hu3, hu4⟩ := hF u _ (Circle.exp_arg (u : Circle))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hu3.trans (congrArg Subtype.val huv))
    have hv : Circle.exp (Complex.arg (v : Circle) + m * (2 * π)) ∈ U := by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]
      exact v.2
    have hu : Circle.exp (Complex.arg (u : Circle)) ∈ U := by rw [Circle.exp_arg]; exact u.2
    rcases lt_trichotomy (Complex.arg (u : Circle))
        (Complex.arg (v : Circle) + m * (2 * π)) with h | h | h
    · exact absurd hv (hu4 _ ⟨h, by linarith [hg1 v]⟩)
    · refine Subtype.ext ?_
      rw [← Circle.exp_arg (u : Circle), h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one,
        Circle.exp_arg]
    · refine absurd ?_ (hg4 v (Complex.arg (u : Circle) - m * (2 * π))
        ⟨by linarith, by linarith⟩)
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
      exact hu
  exact ⟨Equiv.ofBijective F ⟨hinj, Finite.surjective_of_injective hinj⟩, hF⟩

end FloerAnalysis.Surgery
