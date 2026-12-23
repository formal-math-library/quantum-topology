/-
Twist invariant data for Hitchin's formula on the irreducible locus.
-/
import Canon.Lemmas.Checks.HitchinSingular.Proofs.General
import Canon.Lemmas.FurtherNotions.HitchinOperator.PotentialMean
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloCone.Phases

/-!
# Twist invariant data for Hitchin's formula

A family of logarithms of the densities of the Kähler forms becomes invariant under the twists by
taking means over them, and it can be normalised at one class of the irreducible locus.  The
functions of order zero of Hitchin's operators that vanish at this class are then its derivatives.

## Main result

* `HitchinSingular.exists_isInvariantFrame`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open Supplements FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}

/-- **Twist invariant data for Hitchin's formula** exist on the irreducible locus when there is a
smooth family of densities, where closed one-forms are exact and holomorphic functions constant. -/
theorem exists_isInvariantFrame (hφ : IsDensityFamily Q C r φ) (hr : moduliDim g n = 2 * r)
    (hexact : letI := Q.charted
      letI := Q.isManifold
      ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 (moduliDim g n)) γ →
        Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 → ∃ f : irreducibleModuli g n d → ℝ,
          ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
            ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w])
    (hconst : letI := Q.charted
      ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
        (a : irreducibleModuli g n d → ℂ), (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
          (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c) :
    ∃ (q : ℕ) (H : Fin q → irreducibleModuli g n d → ℝ)
      (X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ),
        IsInvariantFrame Q C r H X Y W φ ψ := by
  let := Q.charted
  let := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).preconnectedSpace
    Q.two_le_genus Q.rank_pos
  obtain ⟨ρ⟩ := nonempty_irreducibleRep Q.two_le_genus d
  obtain ⟨m₀⟩ : Nonempty (irreducibleModuli g n d) := ⟨ρ.toModuli⟩
  have : ConnectedSpace (irreducibleModuli g n d) := { toNonempty := ⟨m₀⟩ }
  obtain ⟨q, H, hH, h0, hσ⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH h0
  -- the densities
  obtain ⟨φ, hφ, hφχ⟩ := hφ.exists_invariant
  have hφ₀ : ContDiff ℝ ∞ fun y => -φ y m₀ := (contMDiff_iff_contDiff.1
    (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m₀))))).neg
  have hφ' := isDensityFamily_add hφ hφ₀
  have hφχ' : ∀ y χ m, -φ y m₀ + φ y (twistModuli χ m) = -φ y m₀ + φ y m := fun y χ m =>
    congrArg (-φ y m₀ + ·) (hφχ y χ m)
  -- the functions of order zero
  obtain ⟨ψ, hψ, -⟩ := exists_isPotentialFamily_re hφ' hr hexact
  obtain ⟨ψ, hψ, hψχ⟩ := hψ.exists_invariant (fun m v => (contDiff_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) C.isTeichmullerPoint_lift C.contDiff_lift
    m v).differentiable (by simp)) hφχ'
  have hψ' := isPotentialFamily_sub hψ (e := fun y a => ψ y a m₀) fun a => contMDiff_iff_contDiff.1
    ((hψ.contMDiff a).comp (contMDiff_id.prodMk (contMDiff_const (c := m₀))))
  refine ⟨q, H, X, Y, W, _, _,
    ⟨hfr, hφ'.contMDiff, fun _ _ _ => mul_inv_cancel_left₀ two_ne_zero _, fun y v w hvw m => ?_⟩,
    hφ', hψ', hσ, hφχ', fun y a χ m => congrArg (· - ψ y a m₀) (hψχ y a χ m)⟩
  obtain ⟨b, hb⟩ := exists_sum_potential_eq hr hexact hconst hφ' hψ' hvw
  have h1 := hb m₀
  simp only [sub_self, mul_zero, Finset.sum_const_zero, neg_add_cancel, deriv_const,
    Complex.ofReal_zero, zero_add] at h1
  rw [hb m, ← h1, add_zero]

end HitchinSingular

end
