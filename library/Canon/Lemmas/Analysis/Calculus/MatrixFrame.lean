/-
Frames of idempotent matrices over the strip.
-/
import Canon.Lemmas.Analysis.Calculus.ProjectionTransport
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Frames of families of idempotent matrices

A smooth family over the strip of idempotent matrices of trace `g`, constant near the two ends,
has a smooth family of `g` columns spanning the ranges, constant there too.

## Main result

* `ProjectionTransport.exists_matrix_frame`.
-/

open Set Module
open scoped ContDiff Matrix

noncomputable section

namespace ProjectionTransport

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {g : ℕ}

/-- **Frames of idempotent matrices over the strip.** -/
theorem exists_matrix_frame {P : ℝ × ℝ → Matrix n n 𝕜} {R : ℝ} {Pp Pm : Matrix n n 𝕜}
    (hP : ∀ i j, ContDiffOn ℝ ∞ (fun x => P x i j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hidem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), P x * P x = P x)
    (htr : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (P x).trace = g)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ x.2 → P x = Pp)
    (hm : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), x.2 ≤ -R → P x = Pm) :
    ∃ (F : ℝ × ℝ → Matrix n (Fin g) 𝕜) (T : ℝ) (Fp Fm : Matrix n (Fin g) 𝕜),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => F x i j) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), P x * F x = F x ∧
        ∀ v, F x *ᵥ v = 0 → v = 0) ∧
      (∀ x, T ≤ x.2 → F x = Fp) ∧ ∀ x, x.2 ≤ -T → F x = Fm := by
  let toC : Matrix n n 𝕜 →ₗ[𝕜] (n → 𝕜) →L[𝕜] (n → 𝕜) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap
  have htoC : ∀ A v, toC A v = A *ᵥ v := fun A v => Matrix.toLin'_apply A v
  have hs : ContDiffOn ℝ ∞ (fun x => toC (P x)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun x => fun i j => P x i j) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hP i j
    let L : (n → n → 𝕜) →ₗ[ℝ] (n → 𝕜) →L[𝕜] (n → 𝕜) :=
      { toFun := fun A => toC (Matrix.of A)
        map_add' := fun A B => by rw [← map_add]; rfl
        map_smul' := fun r A => by
          ext v i
          simp [htoC, Matrix.mulVec, dotProduct, Finset.smul_sum] }
    exact (LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn h
  have hi : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), toC (P x) * toC (P x) = toC (P x) :=
    fun x hx => ContinuousLinearMap.ext fun v => by
      simp [htoC, Matrix.mulVec_mulVec, hidem x hx]
  have hr : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), finrank 𝕜 (toC (P x)).range = g := by
    intro x hx
    have hproj : LinearMap.IsProj (LinearMap.range (Matrix.toLin' (P x)))
        (Matrix.toLin' (P x)) := ⟨fun v => LinearMap.mem_range_self _ v, fun v hv => by
      obtain ⟨w, rfl⟩ := hv
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hidem x hx]⟩
    have h := hproj.trace
    rw [Matrix.trace_toLin'_eq, htr x hx] at h
    exact Nat.cast_injective h.symm
  obtain ⟨F, T, Fp, Fm, hF, hPF, hFp, hFm⟩ := exists_frame (g := g) (R := R) (Pp := toC Pp)
    (Pm := toC Pm) hs hi hr
    (fun x hx hR => by rw [hp x hx hR]) fun x hx hR => by rw [hm x hx hR]
  let toM : ((Fin g → 𝕜) →L[𝕜] (n → 𝕜)) → Matrix n (Fin g) 𝕜 := fun A =>
    Matrix.of fun i j => A (Pi.single j 1) i
  have htoM : ∀ A v, toM A *ᵥ v = A v := fun A v => by
    have hA : LinearMap.toMatrix' A.toLinearMap = toM A := by
      ext i j
      simp [toM, LinearMap.toMatrix'_apply]
    rw [← hA, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨fun x => toM (F x), T, toM Fp, toM Fm,
    fun i j => contDiffOn_pi.1 (((ContinuousLinearMap.apply 𝕜 (n → 𝕜)
      (Pi.single j 1 : Fin g → 𝕜)).restrictScalars ℝ).contDiff.comp_contDiffOn hF) i,
    fun x hx => ⟨?_, fun v hv => ?_⟩,
    fun x hx => congrArg toM (hFp x hx), fun x hx => congrArg toM (hFm x hx)⟩
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, htoM, ← htoC]
    exact congrArg (fun A : (Fin g → 𝕜) →L[𝕜] (n → 𝕜) => A (Pi.single j 1)) (hPF x hx).1
  · rw [htoM] at hv
    exact (injective_iff_map_eq_zero _).1 (hPF x hx).2 v hv

end ProjectionTransport
