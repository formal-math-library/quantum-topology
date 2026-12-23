/-
Curve operators on the space of a splitting at a root of unity of order twice an odd number.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSurjectivity
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.WRT.SO3Implementers.TransparentColour
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection

/-!
# The polynomials that kill curve operators

A null skein of the thickened surface acts by zero on the space of a splitting, as this space is
an image of the state space of the standard handlebody.  At a primitive `2r`-th root of unity
with `r = 2m + 1` the operator of a simple closed curve is therefore killed by `S_(r-1)` and by
`T_r + 2`.

## Main results

* `WRT.HeegaardSplitting.aeval_flatLift_chebyshev_mem_nullSkeinIdeal`: the two null skeins;
* `WRT.HeegaardSplitting.aeval_skeinOperator_curveClass_eq_zero`: the two polynomials.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff
open Skein Skein.OtherBridge Canon

namespace WRT.HeegaardSplitting

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A polynomial in a curve that is a null skein kills the operator of the curve. -/
private theorem aeval_eq_zero_of_mem_nullSkeinIdeal {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (ρ : Skein.SkeinAlgebra oF ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A))
    (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (γ : SimpleClosedCurve (𝓡 2) F) {Q : ℂ[X]}
    (hQ : aeval (Canon.SkeinAlgebra.mk oF.toOther ℂ A γ.flatLift) Q ∈
      Canon.QuantumRep.nullSkeinIdeal oF.toOther ℂ A) :
    aeval (ρ (Skein.curveClass oF ℂ A γ.range)) Q = 0 := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨c, hc, Θ, hΘs, hΘ⟩ := s.exists_stateSpace_intertwiner ΦL hΦL ΦS hΦS π hπ hp hA
  let G : ClosedOrientedManifold 2 := { carrier := F, orientation := oF.toOther }
  have h0 := (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).1 hQ G [g] c hc id contMDiff_id
    Function.injective_id (isOrientationPreserving_id _)
  change bhmvRepresentation ℂ A hc
    (Canon.SkeinAlgebra.inducedMap ℂ A contMDiff_id Function.injective_id
      (isOrientationPreserving_id oF.toOther) _) = 0 at h0
  rw [Canon.SkeinAlgebra.map_id_apply] at h0
  rw [show Skein.curveClass oF ℂ A γ.range =
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A γ.flatLift) from
      ((hπ γ.flatLift _ (thickeningClass_flatLift γ)).trans
        (Skein.curveClass_of_boundaryless _ ℂ A γ.range).symm).symm,
    aeval_algHom_apply, aeval_algHom_apply, hρ]
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := hΘs w
  rw [hΘ _ (isTQFTOperator_bhmvRepresentation ℂ A hc), h0, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

omit [CompactSpace F] in
/-- At order `2r`, `r = 2m + 1`, the polynomials `S_(r-1)` and `T_r + 2` in a curve are null
skeins. -/
theorem aeval_flatLift_chebyshev_mem_nullSkeinIdeal {m : ℕ} (hm : 1 ≤ m) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (γ : SimpleClosedCurve (𝓡 2) F) :
    aeval (Canon.SkeinAlgebra.mk oF.toOther ℂ A γ.flatLift)
        (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) ∈ Canon.QuantumRep.nullSkeinIdeal oF.toOther ℂ A ∧
      aeval (Canon.SkeinAlgebra.mk oF.toOther ℂ A γ.flatLift)
        (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) ∈
          Canon.QuantumRep.nullSkeinIdeal oF.toOther ℂ A := by
  have hA' := IsPrimitiveRoot.coe_units_iff.1 hA
  refine ⟨?_, Canon.QuantumRep.aeval_chebyshevC_add_two_mem_nullSkeinIdeal ⟨m, rfl⟩ hA γ⟩
  have hne : A ^ 4 ≠ 1 := hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have h := Canon.QuantumRep.aeval_flatLift_mem_nullSkeinIdeal (o := oF.toOther) (R := ℂ) (A := A)
    (r := 2 * m + 1) (fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => hne (by
      have e : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      rw [zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add] at e
      simpa using e))
    (by omega) (by rw [show 4 * (2 * m + 1) = 2 * (2 * m + 1) * 2 by ring, pow_mul,
      hA'.pow_eq_one, one_pow])
    (fun x hx => (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (by omega))) γ
  simpa using h

/-- **The operator of a curve at order `2r`, `r = 2m + 1`,** is killed by `S_(r-1)` and by
`T_r + 2`. -/
theorem aeval_skeinOperator_curveClass_eq_zero {m : ℕ} (hm : 1 ≤ m) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (ρ : Skein.SkeinAlgebra oF ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A))
    (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (γ : SimpleClosedCurve (𝓡 2) F) :
    aeval (ρ (Skein.curveClass oF ℂ A γ.range)) (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0 ∧
      aeval (ρ (Skein.curveClass oF ℂ A γ.range))
        (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0 := by
  obtain ⟨hS, hC⟩ := aeval_flatLift_chebyshev_mem_nullSkeinIdeal (oF := oF) hm hA γ
  exact ⟨s.aeval_eq_zero_of_mem_nullSkeinIdeal (by omega) hA ρ hρ γ hS,
    s.aeval_eq_zero_of_mem_nullSkeinIdeal (by omega) hA ρ hρ γ hC⟩

end WRT.HeegaardSplitting

end
