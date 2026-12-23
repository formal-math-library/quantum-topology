/-
The constant of a fibre BV integral with a quadratic exponent.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Phase
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.TorsionBasis

/-!
# The constant of the fibre integral

For a reversed quadratic form whose differential squares to zero, the Gaussian normalisation
times a half-density on an adapted basis is a power of `2πħ` times a power of `i/ħ` times the
half-density on the torsion basis `Φ u, e, D e`, with no phase and no determinant left.

## Main results

* `BVBFV.IsAdapted.exists_normalisation_mul_eq`
-/

open Module

noncomputable section

namespace BVBFV

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

/-- **The constant of the fibre integral** is the half-density on the torsion basis, times powers
of `2πħ` and `i/ħ`. -/
theorem IsAdapted.exists_normalisation_mul_eq {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {D : ∀ g k, V g →ₗ[ℝ] V k} {J : ∀ g, V g →ₗ[ℝ] V g} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
    {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
    {v : GradedBasis V} (h : IsAdapted b Φ L u e f v) (hb : IsOddSymplectic b)
    (hΦ : ∀ g, Function.Injective (Φ g))
    (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, Q g k x y = 0) → x = 0)
    (hD : ∀ g k x y, b (g - 1) k (D g (g - 1) x) y = Q g k x y)
    (hsq : ∀ g k l x, D k l (D g k x) = 0)
    (hDW : ∀ g, ∀ x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g,
      D g (g - 1) x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) (g - 1))
    (hJW : ∀ g, ∀ x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g,
      J g x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g)
    (hJQ : ∀ g k x y, Q g k (J g x) (J k y) = -Q g k x y)
    (hQ : ∀ g k x y, Q g k x y ≠ 0 → g + k = 0)
    (hQsymm : ∀ g k x y, Q g k x y = koszulSign ℝ g k * Q k g y x)
    (hdet : (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) (ħ : ℝ) :
    ∃ w : GradedBasis V,
      (∀ k x, x ∈ Set.range (w k) ↔ (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨
        ∃ r, (⟨(e r).1 - 1, D (e r).1 ((e r).1 - 1) (e r).2⟩ : Σ g, V g) = ⟨k, x⟩) ∧
      gaussianNormalisation (fun r => (e r).1)
          (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ * T v =
        ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (e r).1} : ℂ) / 2) *
          (Complex.I / ħ) ^ (Fintype.card {r // Odd (e r).1} / 2) * T w := by
  obtain ⟨-, hfin, hdeg, hsymm, -⟩ := hb
  have hW : ∀ g, ∀ x ∈ L g, x ∈ orthogonal b L g ∧
      x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g := fun g x hx => by
    rw [← (hL g).2] at hx
    exact Submodule.mem_inf.1 hx
  have hiso : ∀ g k, ∀ x ∈ L g, ∀ y ∈ L k, b g k x y = 0 := fun g k x hx y hy =>
    mem_orthogonal_iff.1 (hW g x hx).1 k y hy
  have horth : ∀ g, ∀ x ∈ L g, ∀ k z, b g k x (Φ k z) = 0 := fun g x hx k z =>
    mem_orthogonal_iff.1 (hW g x hx).2 k _ ⟨z, rfl⟩
  obtain ⟨w, hw, hber⟩ := h.exists_torsionBasis hdeg hsymm hiso horth hfin hΦ hD hQ hdet
  refine ⟨w, hw, ?_⟩
  rw [hT v w, hber, Complex.real_smul]
  show gaussianNormalisation (fun r => (e r).1)
      (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ * T v = _
  rw [gaussianNormalisation_of_reversed hD hsq hDW hL hnd hJW (fun g k x _ y _ => hJQ g k x y) hQ
    hQsymm h.mem h.span_eq hdet]
  push_cast
  ring

end BVBFV
