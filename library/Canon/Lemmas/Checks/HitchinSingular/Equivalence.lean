/-
Operators with the laws of the heat equation and one family of such operators.
-/
import Canon.Lemmas.Checks.HitchinSingular.Scalar
import Canon.Lemmas.FurtherProofs.LaszloHitchin.OperatorAt

/-!
# The operators with the laws of the heat equation

The operators with the laws of the heat equation of Hitchin's connection are, up to operators of
order one that vanish on the local holomorphic sections, one family of such operators and numbers.

## Main results

* `HitchinSingular.isOperatorAt_of_eq_add_smul`: numbers.
* `HitchinSingular.hasHeatLaws_iff`
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {J' : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
    EuclideanSpace ℝ (Fin (moduliDim g n))} {U U' : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ} {a : ℂ}

/-- An operator whose values at the sections holomorphic on open sets are, up to a number, those of
a solution of Hitchin's equation is a solution. -/
theorem solvesLocally_of_eq_add_mul (hU : IsOperatorAt Q k h hh J' U)
    (ha : ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O, ∀ p ∈ O, U' s p = U s p + a * s p) :
    HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
        (J' (Q.projIrr p)) (Q.cov k s p) (Q.cov k (U' s) p) :=
  fun s hs O hO hol p hp w w' w'' hw' hw'' => by
    have h1 : U' s =ᶠ[𝓝 p] U s + a • s :=
      Filter.eventually_of_mem (hO.mem_nhds hp) fun q hq => ha O hO s ⟨hs, hol⟩ q hq
    have h2 : ∀ v, Q.cov k (U' s) p v = Q.cov k (U s) p v + a * Q.cov k s p v := fun v => by
      rw [← Q.cov_smul k hs.1, ← Q.cov_add k (hU.mem_smoothSections s hs).1
        (Submodule.smul_mem _ a hs).1]
      simp only [QuantumModuli.cov, covDeriv, h1.mfderiv_eq, h1.self_of_nhds]
      rfl
    have h3 := hU.solves_locally s hs O hO hol p hp w w' w'' hw' hw''
    have h4 : Q.cov k s p w' = Complex.I * Q.cov k s p w := hol p hp w w' hw'
    rw [h2, h2]
    linear_combination h3 + a * h4

/-- A number may be added to an operator with the properties of Hitchin's operator. -/
theorem isOperatorAt_of_eq_add_smul (hU : IsOperatorAt Q k h hh J' U)
    (ha : ∀ s ∈ Q.smoothSections k, U' s = U s + a • s) : IsOperatorAt Q k h hh J' U' where
  mem_smoothSections s hs := by
    rw [ha s hs]
    exact add_mem (hU.mem_smoothSections s hs) (Submodule.smul_mem _ a hs)
  map_add s hs s' hs' := by
    rw [ha s hs, ha s' hs', ha _ (add_mem hs hs'), hU.map_add s hs s' hs', smul_add,
      add_add_add_comm]
  map_smul b s hs := by
    rw [ha s hs, ha _ (Submodule.smul_mem _ b hs), hU.map_smul b s hs, smul_add, smul_comm]
  solves_locally := solvesLocally_of_eq_add_mul hU fun O _ s hs p _ => congrFun (ha s hs.1) p
  continuous_extension s hs := by
    obtain ⟨F, hF, hFs⟩ := hU.continuous_extension s hs
    obtain ⟨F', hF', hFs'⟩ := hs.2.2
    exact ⟨fun x => F x + a * F' x, hF.add (continuous_const.mul hF'), fun p => by
      rw [ha s hs.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hFs, ← hFs']⟩
  symbol := by
    refine ⟨fun s hs b e f hb he hf p h1 h2 h3 => ?_, fun s hs f hf p X h0 hX => ?_⟩
    · rw [ha _ (ofReal_mul_mem_smoothSections
        (isSmoothFunction_mul (isSmoothFunction_mul hb he) hf) hs), Pi.add_apply,
        hU.symbol.1 s hs b e f hb he hf p h1 h2 h3, Pi.smul_apply, h1]
      simp
    · have hf2 : Q.IsSmoothFunction fun m => f m ^ 2 := by
        simpa only [pow_two] using isSmoothFunction_mul hf hf
      rw [ha _ (ofReal_mul_mem_smoothSections hf2 hs), Pi.add_apply,
        hU.symbol.2 s hs f hf p X h0 hX, Pi.smul_apply, h0]
      simp
  commutesWithTwists χ Ψ s hs := by
    rw [ha s hs, ha _ (comp_restrict_mem_smoothSections Ψ hs), hU.commutesWithTwists χ Ψ s hs]
    rfl

/-- **The operators with the laws of the heat equation** are the operators of a family `uG` with
these laws, up to numbers, at the sections that are holomorphic on open sets. -/
theorem hasHeatLaws_iff
    (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
      HasNoInvariantField Q hh)
    (hconst : letI := Q.charted
      ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
        (a : irreducibleModuli g n d → ℂ), (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
          (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c)
    {u uG : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hG : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, IsOperatorAt Q k (c t) (hc.1 t)
      (Q.complexStructureVariation c hc t) (uG (c t) (markingVelocity c t))) :
    HasHeatLaws Q k u ↔ Q.IsOperatorForm k u ∧ Q.CommutesWithTwists k u ∧
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ,
        (∃ a : ℂ, ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k (c t) (hc.1 t) O, ∀ p ∈ O,
          u (c t) (markingVelocity c t) s p = uG (c t) (markingVelocity c t) s p + a * s p) ∧
        ∀ s ∈ Q.smoothSections k, ∀ f, Q.IsSmoothFunction f → ∀ p, f (Q.projIrr p) = 0 →
          u (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
            uG (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p := by
  refine ⟨fun hu => ⟨hu.toIsOperatorForm, hu.commutesWithTwists, fun c hc t => ⟨?_, ?_⟩⟩,
    fun ⟨hu, hΨ, h⟩ => ?_⟩
  · exact exists_eq_add_mul (hQ _ _) (hconst _ _) (hG c hc t).mem_smoothSections
      (hu.mem_smoothSections c hc t) (hG c hc t).solves_locally (hu.solves_locally c hc t)
      (hG c hc t).symbol (hu.symbol c hc t) (hG c hc t).commutesWithTwists
      (hu.commutesWithTwists c hc t)
  · intro s hs f hf p hp
    obtain ⟨X, hX⟩ := exists_curvatureForm_eq Q (hc.1 t) (Q.projIrr p)
      (show EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ from
        letI := Q.charted
        mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f (Q.projIrr p)).toLinearMap
    exact ((hu.symbol c hc t).2 s hs f hf p X hp hX).trans
      ((hG c hc t).symbol.2 s hs f hf p X hp hX).symm
  · have hsol := fun c hc t => solvesLocally_of_eq_add_mul (hG c hc t) (h c hc t).1.choose_spec
    refine ⟨⟨hu, fun c hc t s hs p => hsol c hc t s hs.1 _ isOpen_univ (fun q _ => hs.2.1 q) p
      trivial, fun c hc t s hs => ?_⟩, hsol, fun c hc t => ⟨hu.order_le_two c hc t,
        fun s hs f hf p X hp hX => ((h c hc t).2 s hs f hf p hp).trans
          ((hG c hc t).symbol.2 s hs f hf p X hp hX)⟩, hΨ⟩
    obtain ⟨a, ha⟩ := (h c hc t).1
    obtain ⟨F, hF, hFs⟩ := (hG c hc t).continuous_extension s hs
    obtain ⟨F', hF', hFs'⟩ := hs.2.2
    exact ⟨fun x => F x + a * F' x, hF.add (continuous_const.mul hF'), fun p => by
      rw [ha _ isOpen_univ s ⟨hs.1, fun q _ => hs.2.1 q⟩ p trivial, ← hFs, ← hFs']⟩

end HitchinSingular

end
