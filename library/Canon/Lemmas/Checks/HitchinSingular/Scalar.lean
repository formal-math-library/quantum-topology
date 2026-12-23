/-
Operators on local holomorphic sections over the irreducible locus that differ by a number.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ReducibleModuli
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.InvariantField
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts

/-!
# Operators that differ by a number on local holomorphic sections

Hitchin's operators in one direction of Teichmüller space are determined up to a number on the
sections that are holomorphic on an open set of the irreducible locus, by their equation there,
their second order part and their invariance under the torsion points of the Jacobian, where the
irreducible locus has neither invariant holomorphic vector fields nor holomorphic functions but
the constants.  It may be singular along the reducible classes.

## Main results

* `HitchinSingular.exists_eq_mul`: first order operators;
* `HitchinSingular.exists_eq_add_mul`: two solutions of Hitchin's equation.
-/

open Filter FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- An invariant operator with symbol zero in degree two that keeps sections holomorphic on open
sets is on these sections the multiplication by a number. -/
theorem exists_eq_mul (hQ : HasNoInvariantField Q hh)
    (hconst : letI := Q.charted
      ∀ a : irreducibleModuli g n d → ℂ, (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c)
    {D : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hol : ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O, D s ∈ holomorphicOn Q k h hh O)
    (hDΨ : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      ∀ s ∈ Q.smoothSections k, D (s ∘ Ψ.restrict) = D s ∘ Ψ.restrict)
    (hD : ∀ s ∈ Q.smoothSections k, ∀ f : irreducibleModuli g n d → ℝ, Q.IsSmoothFunction f →
      ∀ (p : IrrTotal Q) (X : EuclideanSpace ℝ (Fin (moduliDim g n))), f (Q.projIrr p) = 0 →
        (∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) →
          D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0) :
    ∃ a : ℂ, ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O, ∀ p ∈ O, D s p = a * s p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hJ := (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli).hasHolomorphicCoordinates.hasHolomorphicFunctionsAt hh
  have hD' := isFirstOrder_moduliLine hh hol hD
  obtain ⟨a, ha, hDa⟩ := hD'.exists_isHolomorphicFunctionAt_mul (hQ.isFieldOf_zero hJ
    (LaszloCone.hasConeCharts (d := d) Q.two_le_genus
      Q.rank_pos).hasPhaseFunctions.nonempty_bundleLift_isTwist hD' hDΨ)
  obtain ⟨c, hc⟩ := hconst a ha
  refine ⟨c, fun O hO s hs p hp => ?_⟩
  rw [← hc (Q.projIrr p)]
  refine hDa _ s hs.1 ?_ p rfl
  filter_upwards [exists_projIrr_eq_mem_nhds Q hO hp] with x hx q hq
  obtain ⟨q', hq', rfl⟩ := hx
  exact (isHolomorphicAt_iff_of_projIrr_eq hh hs.1 hq).2 (hs.2 q' hq')

/-- **Uniqueness of Hitchin's operators.**  Two invariant operators with one second order part that
solve Hitchin's equation at the sections holomorphic on open sets differ on these by a number. -/
theorem exists_eq_add_mul (hQ : HasNoInvariantField Q hh)
    (hconst : letI := Q.charted
      ∀ a : irreducibleModuli g n d → ℂ, (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c)
    {J' : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n))}
    {σ : IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {L L' : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hL : ∀ s ∈ Q.smoothSections k, L s ∈ Q.smoothSections k)
    (hL' : ∀ s ∈ Q.smoothSections k, L' s ∈ Q.smoothSections k)
    (hsol : HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
        (J' (Q.projIrr p)) (Q.cov k s p) (Q.cov k (L s) p))
    (hsol' : HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
        (J' (Q.projIrr p)) (Q.cov k s p) (Q.cov k (L' s) p))
    (hsym : HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) σ L)
    (hsym' : HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) σ L')
    (hΨ : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      CommutesWithPullback (Q.smoothSections k) L Ψ.restrict)
    (hΨ' : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      CommutesWithPullback (Q.smoothSections k) L' Ψ.restrict) :
    ∃ a : ℂ, ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O, ∀ p ∈ O,
      L' s p = L s p + a * s p := by
  obtain ⟨a, ha⟩ := exists_eq_mul (k := k) hQ hconst (D := L' - L)
    (fun O hO s hs => ⟨sub_mem (hL' s hs.1) (hL s hs.1), fun p hp =>
      isHolomorphicAt_sub_of_deformation (hL' s hs.1) (hL s hs.1) (hsol' s hs.1 O hO hs.2 p hp)
        (hsol s hs.1 O hO hs.2 p hp)⟩)
    (fun χ Ψ s hs => congrArg₂ (· - ·) (hΨ' χ Ψ s hs) (hΨ χ Ψ s hs))
    (fun s hs f hf p X h0 hX => (congrArg₂ (· - ·) (hsym'.2 s hs f hf p X h0 hX)
      (hsym.2 s hs f hf p X h0 hX)).trans (sub_self _))
  exact ⟨a, fun O hO s hs p hp => by
    rw [← ha O hO s hs p hp, LinearMap.sub_apply, Pi.sub_apply, add_sub_cancel]⟩

end HitchinSingular

end
