/-
The turning of a trivialisation along the three edges of a triangle in the plane.
-/
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# Turning along three arcs

For a disk in the plane, as its own first symmetric product, the number by which a
trivialisation multiplies has no zero on the closed disk, so its argument has no increase along
the boundary.  Cut into the three edges of a triangle, this compares the boundary angles in any
trivialisation with twice the arguments of unit tangent vectors of the curves.

## Main results

* `FloerAnalysis.TriangleTurning.sub_add_sub_add_sub_eq_zero`: no increase along three arcs.
* `FloerAnalysis.TriangleTurning.increase_eq_of_isBoundaryAngle`: the sum of the increases of
  three boundary angles is that of twice the arguments of the tangent lines.
-/

noncomputable section

namespace FloerAnalysis

namespace TriangleTurning

open Complex Metric Set HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open scoped Real

/-- Let `ψ` be continuous and without zeros on the closed unit disk and let the circle be cut
into the arcs `[-π / 2, π / 2]`, `[π / 2, π]`, `[π, 3π / 2]`.  Continuous functions on the arcs
that are twice an argument of `ψ` there increase by zero in sum. -/
theorem sub_add_sub_add_sub_eq_zero {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, ψ z ≠ 0) {fa fc fb : ℝ → ℝ}
    (ha : ContinuousOn fa (Icc (-(π / 2)) (π / 2))) (hc : ContinuousOn fc (Icc (π / 2) π))
    (hb : ContinuousOn fb (Icc π (3 * π / 2)))
    (ea : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      Complex.exp (fa t * I) = (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ 2)
    (ec : ∀ t ∈ Icc (π / 2) π,
      Complex.exp (fc t * I) = (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ 2)
    (eb : ∀ t ∈ Icc π (3 * π / 2),
      Complex.exp (fb t * I) = (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ 2) :
    (fa (π / 2) - fa (-(π / 2))) + (fc π - fc (π / 2)) + (fb (3 * π / 2) - fb π) = 0 := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun t => if t ≤ π then fc t else fb t - fb π + fc π with hf
  have hf1 : ∀ t ∈ Icc (π / 2) π, f t = fc t := fun t ht => if_pos ht.2
  have hf2 : ∀ t ∈ Icc π (3 * π / 2), f t = fb t - fb π + fc π := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hf]
    · exact if_neg (not_le.2 hlt)
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq hψ h0 2 (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith) (by linarith) (ϑ₁ := fa) (ϑ₂ := f) ha ?_ ea ?_
  · rw [e, hf1 (π / 2) ⟨le_rfl, by linarith⟩, hf2 (3 * π / 2) ⟨by linarith, le_rfl⟩] at key
    linarith
  · rw [e, ← Icc_union_Icc_eq_Icc (b := π) (by linarith) (by linarith)]
    exact (hc.congr hf1).union_of_isClosed
      (((hb.sub continuousOn_const).add continuousOn_const).congr hf2) isClosed_Icc isClosed_Icc
  · intro t ht
    rw [e] at ht
    rcases le_total t π with hle | hle
    · rw [hf1 t ⟨ht.1, hle⟩]
      exact ec t ⟨ht.1, hle⟩
    · rw [hf2 t ⟨hle, ht.2⟩]
      have h1 := ec π ⟨by linarith, le_rfl⟩
      have h2 := eb π ⟨le_rfl, by linarith⟩
      have h3 : Complex.exp (((fc π - fb π : ℝ) : ℂ) * I) = 1 := by
        rw [show ((fc π - fb π : ℝ) : ℂ) * I = (fc π : ℂ) * I - (fb π : ℂ) * I by push_cast; ring,
          Complex.exp_sub, h1.trans h2.symm, div_self (Complex.exp_ne_zero _)]
      rw [show ((fb t - fb π + fc π : ℝ) : ℂ) * I =
          (fb t : ℂ) * I + ((fc π - fb π : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_add, h3, mul_one]
      exact eb t ⟨hle, ht.2⟩

/-- Along the edges of a triangle in the plane, if the tangent lines of the curves are spanned by
unit vectors `v t` with `v t ^ 2 = exp (i g t)`, the increases of the boundary angles in any
trivialisation and those of the functions `g` have one sum. -/
theorem increase_eq_of_isBoundaryAngle {A B C : Set ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    {Ψ : ℂ → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)} {ϑa ϑc ϑb : ℝ → ℝ}
    (hΨ : IsTrivialization (planeDisk u) Ψ)
    (ha : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (planeDisk u) Ψ
      (-(π / 2)) (π / 2) ϑa)
    (hc : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => C) (planeDisk u) Ψ (π / 2) π ϑc)
    (hb : IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => B) (planeDisk u) Ψ π (3 * π / 2) ϑb)
    {va vc vb : ℝ → ℂ} {ga gc gb : ℝ → ℝ}
    (hga : ContinuousOn ga (Icc (-(π / 2)) (π / 2))) (hgc : ContinuousOn gc (Icc (π / 2) π))
    (hgb : ContinuousOn gb (Icc π (3 * π / 2)))
    (hva : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      (∀ τ, IsTangentVector A (u (circlePt t)) τ → ∃ r : ℝ, τ = r * va t) ∧
        va t ^ 2 = Complex.exp (ga t * I))
    (hvc : ∀ t ∈ Icc (π / 2) π,
      (∀ τ, IsTangentVector C (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vc t) ∧
        vc t ^ 2 = Complex.exp (gc t * I))
    (hvb : ∀ t ∈ Icc π (3 * π / 2),
      (∀ τ, IsTangentVector B (u (circlePt t)) τ → ∃ r : ℝ, τ = r * vb t) ∧
        vb t ^ 2 = Complex.exp (gb t * I)) :
    (ϑa (π / 2) - ϑa (-(π / 2))) + (ϑc π - ϑc (π / 2)) + (ϑb (3 * π / 2) - ϑb π) =
      (ga (π / 2) - ga (-(π / 2))) + (gc π - gc (π / 2)) + (gb (3 * π / 2) - gb π) := by
  have key := sub_add_sub_add_sub_eq_zero (continuousOn_scalar hΨ)
    (fun z hz => scalar_ne_zero hΨ hz) (fa := fun t => ϑa t - ga t) (fc := fun t => ϑc t - gc t)
    (fb := fun t => ϑb t - gb t) (ha.1.sub hga) (hc.1.sub hgc) (hb.1.sub hgb)
    (fun t ht => exp_eq_of_isBoundaryAngle ha ht (hva t ht).1 (hva t ht).2)
    (fun t ht => exp_eq_of_isBoundaryAngle hc ht (hvc t ht).1 (hvc t ht).2)
    (fun t ht => exp_eq_of_isBoundaryAngle hb ht (hvb t ht).1 (hvb t ht).2)
  linarith

end TriangleTurning

end FloerAnalysis
