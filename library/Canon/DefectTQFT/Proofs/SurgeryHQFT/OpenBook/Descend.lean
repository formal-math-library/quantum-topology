/-
The new solid tori of a surgery of coefficient zero, read on the discs about the slots.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube

/-!
# Continuity of the open book at the holes

Near a hole the open book runs into the new solid torus of the component: the direction from the
slot is the angle of the core and the time enters only through the disc coordinate.  The map of a
new solid torus is periodic in the angle of the core, so it descends along directions.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.periodic_solidTorus`: the periodicity.
* `DefectTQFT.SurgeryHQFT.OpenBook.continuousOn_solidTorus`: the descent along directions.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Filter Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- A map of `ℝ × ℂ` that is periodic in the first variable, read along directions. -/
theorem continuousOn_solidTorus {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {h : ℝ × ℂ → M} (hh : Continuous h) (hper : ∀ a z, h (a + 2 * Real.pi, z) = h (a, z))
    {S : Set E} {e : E → ℂ} {z : E → ℂ} (he : ContinuousOn e S) (hz : ContinuousOn z S)
    (hne : ∀ x ∈ S, e x ≠ 0) : ContinuousOn (fun x => h (-Complex.arg (e x), z x)) S := by
  intro x₀ hx₀
  have hint : ∀ (a : ℝ) (j : ℤ) (u : ℂ), h (a + j * (2 * Real.pi), u) = h (a, u) := fun a j u =>
    (Function.Periodic.int_mul (f := fun b => h (b, u)) (fun b => hper b u) j) a
  set c := Complex.arg (e x₀)
  have heq : ∀ x ∈ S, h (-Complex.arg (e x), z x) =
      h (-(Complex.arg (e x / e x₀) + c), z x) := fun x hx => by
    have := Complex.arg_mul_coe_angle (div_ne_zero (hne x hx) (hne x₀ hx₀)) (hne x₀ hx₀)
    rw [div_mul_cancel₀ _ (hne x₀ hx₀), ← Real.Angle.coe_add,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
    obtain ⟨j, hj⟩ := this
    rw [← hint (-(Complex.arg (e x / e x₀) + c)) (-j)]
    congr 2
    push_cast
    linarith
  have h1 : Complex.arg (e x₀ / e x₀) = 0 := by rw [div_self (hne x₀ hx₀), Complex.arg_one]
  have hA : ContinuousWithinAt (fun x => Complex.arg (e x / e x₀)) S x₀ := by
    refine (ContinuousAt.comp_continuousWithinAt
      (g := Complex.arg) (f := fun x => e x / e x₀) ?_ ((he x₀ hx₀).div_const _))
    rw [div_self (hne x₀ hx₀)]
    exact Complex.continuousAt_arg (by simp)
  exact ((hh.continuousAt.comp_continuousWithinAt
    ((hA.add continuousWithinAt_const).neg.prodMk (hz x₀ hx₀))).congr heq (heq x₀ hx₀))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {m : ℕ}
  {K : Knot.Link (𝓡 3) Y m}

/-- **A new solid torus is periodic along its core.** -/
theorem periodic_solidTorus {M : Type*} [TopologicalSpace M] [T2Space M] (T : Knot.Tube K)
    (i : Fin m) {s : ℤ} {h : ℝ × ℂ → M} (hh : Continuous h) {g : Y → M}
    (hglue : ∀ (y : K.complement) (t u θ : ℝ), (y : Y) = T i (θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * I)) →
      g y = h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * I))) (a : ℝ) (z : ℂ) :
    h (a + 2 * Real.pi, z) = h (a, z) := by
  refine congrFun ((hh.comp (by fun_prop : Continuous fun z : ℂ => (a + 2 * Real.pi, z))).ext_on
    (dense_compl_singleton (0 : ℂ)) (hh.comp (by fun_prop : Continuous fun z : ℂ => (a, z)))
    fun z hz => ?_) z
  simp only [Function.comp]
  have e : z = Complex.exp ((Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz),
      Complex.norm_mul_exp_arg_mul_I]
  rw [e]
  set u := Real.log ‖z‖
  set θ := Complex.arg z
  let y : K.complement := ⟨T i (θ + (s : ℝ) * a, Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)),
    T.mem_complement i _ (Complex.exp_ne_zero _)⟩
  rw [← hglue y a u θ rfl]
  refine (hglue y _ u θ (T.apply_eq_iff.2 ⟨rfl, ?_, -s, ?_⟩)).symm
  · rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  · push_cast
    ring

end DefectTQFT.SurgeryHQFT.OpenBook
