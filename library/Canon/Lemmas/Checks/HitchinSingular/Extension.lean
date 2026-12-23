/-
Hitchin's operators on the irreducible locus keep holomorphic sections continuous.
-/
import Canon.Lemmas.Checks.HitchinSingular.Scalar
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator
import Canon.Lemmas.FurtherProofs.LaszloHitchin.OperatorAt

/-!
# Hitchin's operators near the reducible classes

Let the moduli space be singular along the reducible classes.  Hitchin's operators, made of his
tensor and of functions on the irreducible locus, differ by a number on the holomorphic sections
from every operator with the same equation, second order part and symmetry.  So they keep these
sections continuous on the whole moduli space when one such operator does.

## Main results

* `HitchinSingular.hasContinuousExtension_moduliOperator`
* `HitchinSingular.isCoordinateFamily_of_hasHeatLaws`
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin FurtherNotions.ExplicitFormula QuantumRep.SUn
open Disproofs
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- The second order part of an operator depends only on its values on smooth sections. -/
theorem hasSecondOrderSymbol_congr {σ : IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {R : IrrTotal Q → (irreducibleModuli g n d → ℝ) → EuclideanSpace ℝ (Fin (moduliDim g n)) → Prop}
    {D D' : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) R σ D)
    (h : ∀ s ∈ Q.smoothSections k, D' s = D s) :
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) R σ D' := by
  refine ⟨FurtherNotions.HitchinOperator.hasOrderAtMostTwo_congr hD.1 h, fun s hs f hf p X h1 hX => ?_⟩
  have hf2 : Q.IsSmoothFunction fun m => f m ^ 2 := by
    simpa only [pow_two] using isSmoothFunction_mul hf hf
  rw [h _ (ofReal_mul_mem_smoothSections hf2 hs)]
  exact hD.2 s hs f hf p X h1 hX

variable {C : TeichmullerCoordinates g N}
  {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} (hφ : IsDensityFamily Q C r φ)
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
  (hψ : IsPotentialFamily Q C r φ ψ) (hr : moduliDim g n = 2 * r)
  (hH : ∀ χ : Fin g × Fin 2 → ZMod n,
    ∃ σ : Equiv.Perm ι, ∀ i m, H (σ i) (twistModuli χ m) = H i m)
  (hφχ : ∀ y χ m, φ y (twistModuli χ m) = φ y m)
  (hψχ : ∀ y a χ m, ψ y a (twistModuli χ m) = ψ y a m)
  (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
    HasNoInvariantField Q hh)
  (hconst : letI := Q.charted
    ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (a : irreducibleModuli g n d → ℂ), (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c)

include hF hφ hψ hr hH hφχ hψχ hQ hconst

/-- Hitchin's operators keep holomorphic sections continuous, where an operator with their
properties does. -/
theorem hasContinuousExtension_moduliOperator {y : EuclideanSpace ℝ (Fin N)} {a : Fin N}
    {U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ} (hU : IsOperatorAt Q k (C.lift y)
      (C.isTeichmullerPoint_lift y) (coordVariation Q C y a) U) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y)) :
    HasContinuousExtension (fun p : IrrTotal Q => p.1) (moduliOperator Q C X Y W φ ψ k y a s) := by
  let := Q.charted
  have hJ := contMDiff_complexStructure_dual (C := C) hF
  obtain ⟨L, hL⟩ := hU.exists_linearMap
  obtain ⟨L', hL'⟩ := exists_linearMap_moduliOperator (φ := φ) (ψ := ψ) hF hJ k y a
  have hsym := hasSecondOrderSymbol_moduliOperator (φ := φ) (ψ := ψ) hF hJ (k := k) y a
  have hsol := holdsWhereLocally_of_isPotentialFamily hF hφ hψ hr k y a
  have hΨ := commutesWithPullback_of_invariant hF hφ hH hφχ hψχ k y a
  obtain ⟨b, hb⟩ := exists_eq_add_mul (k := k) (hQ _ (C.isTeichmullerPoint_lift y))
    (hconst _ (C.isTeichmullerPoint_lift y))
    (fun s hs => (hL s hs).symm ▸ hU.mem_smoothSections s hs)
    (fun s hs => (hL' s hs).symm ▸
      moduliOperator_mem_smoothSections hF hJ hφ.contMDiff hψ.contMDiff y a hs)
    (fun s hs O hO hol p hp => by
      beta_reduce
      rw [hL s hs]
      exact hU.solves_locally s hs O hO hol p hp)
    (fun s hs O hO hol p hp => by
      beta_reduce
      rw [hL' s hs]
      exact hsol s hs O hO hol p hp)
    (hasSecondOrderSymbol_congr hU.symbol hL) (hasSecondOrderSymbol_congr hsym hL')
    (fun χ Ψ s hs => by
      rw [hL s hs, hL _ (comp_restrict_mem_smoothSections Ψ hs), hU.commutesWithTwists χ Ψ s hs])
    (fun χ Ψ s hs => by
      rw [hL' s hs, hL' _ (comp_restrict_mem_smoothSections Ψ hs), hΨ χ Ψ s hs])
  obtain ⟨F, hF', hFs⟩ := hs.2.2
  obtain ⟨F', hF'', hFs'⟩ := hU.continuous_extension s hs
  refine ⟨fun q => F' q + b * F q, hF''.add (continuous_const.mul hF'), fun p => ?_⟩
  rw [← hL' s hs.1, hb Set.univ isOpen_univ s ⟨hs.1, fun p _ => hs.2.1 p⟩ p trivial, hL s hs.1]
  exact congrArg₂ (fun z w => z + b * w) (hFs' p) (hFs p)

/-- **Hitchin's operators on the irreducible locus** have the properties of the operators of
Hitchin's connection, where operators with the laws of the heat equation exist. -/
theorem isCoordinateFamily_of_hasHeatLaws {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : HasHeatLaws Q k u) : IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k) := by
  refine isCoordinateFamily_of_hasContinuousExtension hF hφ hψ hH hφχ hψχ hr k fun y a s hs => ?_
  have h0 : ∀ {z U}, z = y → IsOperatorAt Q k (C.lift z) (C.isTeichmullerPoint_lift z)
      (coordVariation Q C y a) U → IsOperatorAt Q k (C.lift y) (C.isTeichmullerPoint_lift y)
        (coordVariation Q C y a) U := fun hz hU => hz ▸ hU
  exact hasContinuousExtension_moduliOperator hF hφ hψ hr hH hφχ hψχ hQ hconst
    (h0 (by rw [zero_smul, add_zero]) (isOperatorAt_of_hasHeatLaws hu
      (C.isSmoothMarkingCurve_line y (EuclideanSpace.single a 1)) 0)) hs

end HitchinSingular

end
