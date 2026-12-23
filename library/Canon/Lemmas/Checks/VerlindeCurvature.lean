/-
Parallel sections of the Verlinde bundle vanish where Hitchin's connection is curved.
-/
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# Parallel sections and the curvature of Hitchin's connection

The curvature of Hitchin's connection in the Verlinde bundle is a scalar two-form.  A section which
is parallel along all paths of Teichmüller space vanishes at the points where this form is not zero.
Hence covariantly constant sections are taken of the projectivised bundle, where the derivative of a
section may be a multiple of the section.

* `Checks.VerlindeCurvature.eq_zero_of_parallel`: the vanishing.
-/

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace Checks.VerlindeCurvature

/-- The commutator of the covariant derivatives kills a family that both of them kill. -/
theorem curvatureOnFamily_eq_zero {A V X : Type*} {velocity : (ℝ → A) → ℝ → V}
    {u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)} {Γ : ℝ → ℝ → A} {S : A → X → ℂ}
    (h₁ : ∀ σ τ, covDerivAlong velocity u (fun σ' => Γ σ' τ) (fun σ' => S (Γ σ' τ)) σ = 0)
    (h₂ : ∀ σ τ, covDerivAlong velocity u (Γ σ) (fun τ' => S (Γ σ τ')) τ = 0) (σ τ : ℝ) :
    curvatureOnFamily velocity u Γ S σ τ = 0 := by
  have h0 : ∀ (c : ℝ → A) t, covDerivAlong velocity u c (fun _ => 0) t = 0 := fun c t => by
    funext p
    simp [covDerivAlong]
  simp [curvatureOnFamily, h₁, h₂, h0]

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}

/-- **Only zero is parallel where the connection is curved.**  Let the scalar two-form `α` be the
curvature of the connection `∇̂ᵗ - u` in the Verlinde bundle.  A smooth section that is parallel
along every path vanishes at a point where `α` is not zero on two coordinate vectors. -/
theorem eq_zero_of_parallel
    {α : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ]
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℂ}
    (hα : ∀ Γ, IsSmoothMarkingFamily Γ → ∀ S, Q.IsSmoothVerlindeSection k S → ∀ σ τ : ℝ, ∀ p,
      curvatureOnFamily markingVelocity u Γ S σ τ p =
        α (Γ σ τ) (markingVelocity (fun σ' => Γ σ' τ) σ) (markingVelocity (Γ σ) τ) * S (Γ σ τ) p)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S)
    (hpar : ∀ c, IsSmoothMarkingCurve c → ∀ t,
      covDerivAlong markingVelocity u c (fun τ => S (c τ)) t = 0)
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hΓ : IsSmoothMarkingFamily Γ) {σ τ : ℝ}
    (hne : α (Γ σ τ) (markingVelocity (fun σ' => Γ σ' τ) σ) (markingVelocity (Γ σ) τ) ≠ 0) :
    S (Γ σ τ) = 0 := by
  funext p
  have h := hα Γ hΓ S hS σ τ p
  rw [curvatureOnFamily_eq_zero (fun σ τ => hpar _ (hΓ.2.1 τ) σ) fun σ τ => hpar _ (hΓ.1 σ) τ] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hne

end Checks.VerlindeCurvature
