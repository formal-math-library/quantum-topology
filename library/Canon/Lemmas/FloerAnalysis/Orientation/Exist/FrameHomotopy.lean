/-
Homotopies from the identity to fields of invertible real matrices on a torus.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames

/-!
# Frames homotopic to constant ones

A field of invertible matrices on a torus with given values of positive determinant at finitely many
points can be chosen homotopic to the identity: a real function that separates the points, times the
parameter of the homotopy, is put into a loop of matrices through these values.

## Main results

* `FloerAnalysis.Orientation.exists_matrixHomotopy`: the homotopy.
-/

open scoped ContDiff
open Set Function

namespace FloerAnalysis.Orientation

/-- **Frames with given values at finitely many points are joined to the identity**: there is a
smooth homotopy of fields of invertible real matrices on the torus from the identity to a field with
given values of positive determinant at finitely many points. -/
theorem exists_matrixHomotopy {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {P : Set (Fin d → Circle)} (hP : P.Finite) (A : (Fin d → Circle) → Matrix n n ℝ)
    (hA : ∀ σ ∈ P, 0 < (A σ).det) :
    ∃ M : ℝ → (Fin d → Circle) → Matrix n n ℝ,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) i j) ∧
      (∀ t σ, (M t σ).det ≠ 0) ∧ (∀ σ, M 0 σ = 1) ∧ ∀ σ ∈ P, M 1 σ = A σ := by
  classical
  obtain ⟨f, hf⟩ := countable_iff_exists_injOn.1 hP.countable
  let c : (Fin d → Circle) → ℝ := fun σ => ((f σ : ℝ) + 1)⁻¹
  have hpos : ∀ σ, 0 < c σ := fun σ => by positivity
  have harg : ∀ σ, Complex.arg (Circle.exp (c σ)) = c σ := fun σ =>
    Circle.arg_exp (by linarith [hpos σ, Real.pi_pos])
      (by linarith [show c σ ≤ 1 from inv_le_one_of_one_le₀ (by simp), Real.two_le_pi])
  let e : (Fin d → Circle) → Fin 1 → Circle := fun σ _ => Circle.exp (c σ)
  have he : InjOn e P := fun σ hσ τ hτ h => hf hσ hτ <| by
    have h1 : Circle.exp (c σ) = Circle.exp (c τ) := congrFun h 0
    have h2 : c σ = c τ := by rw [← harg σ, h1, harg τ]
    simpa [c] using h2
  have he1 : ∀ σ, e σ ≠ 1 := fun σ h => (hpos σ).ne' <| by
    have h1 : Circle.exp (c σ) = 1 := congrFun h 0
    rw [← harg σ, h1]
    simp
  obtain ⟨b, hbs, -, hb⟩ := exists_matrixField hP (fun σ => Matrix.of fun _ _ : Fin 1 => c σ)
    fun σ _ => by simpa using hpos σ
  obtain ⟨N, hNs, hNd, hN⟩ := exists_matrixField ((hP.image e).insert 1)
    (update (A ∘ invFunOn e P) 1 1) fun τ hτ => by
      rcases hτ with rfl | ⟨σ, hσ, rfl⟩
      · simp
      · rw [update_of_ne (he1 σ), comp_apply, he.leftInvOn_invFunOn hσ]
        exact hA σ hσ
  refine ⟨fun t σ => N fun _ => Circle.exp (t * b σ 0 0), fun i j => ?_, fun t σ => hNd _,
    fun σ => ?_, fun σ hσ => ?_⟩
  · exact (hNs i j).comp (contDiff_pi.2 fun _ => contDiff_fst.mul ((hbs 0 0).comp contDiff_snd))
  · have h := hN 1 (mem_insert _ _)
    rw [update_self] at h
    simpa using! h
  · have h := hN (e σ) (mem_insert_of_mem _ (mem_image_of_mem e hσ))
    rw [update_of_ne (he1 σ), comp_apply, he.leftInvOn_invFunOn hσ] at h
    simpa [hb σ hσ, e] using h

end FloerAnalysis.Orientation
