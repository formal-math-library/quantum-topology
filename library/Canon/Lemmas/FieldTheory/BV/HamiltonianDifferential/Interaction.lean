/-
The observables of an interaction that is local over every compact set.
-/
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Factorization
import Canon.Lemmas.FurtherTheory.BV.InteractionAlgebra

/-!
# The P₀ factorization algebra of an interaction

For an interaction that is local over every compact set the map `Q + {S, -}` is over each compact
set the bracket with the cut-off action.  So the theorem on classical observables holds for it.

## Main results

In the namespace `BVTheory.ClassicalTheory.IsClassicalInteraction`:

* `isHamiltonianDifferential`: the differential.
* `observables_isP0FactorizationAlgebra`: the theorem.
-/

open scoped Manifold ContDiff
open Set FurtherNotions.PrefactorizationAlgebra
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory.ClassicalTheory.IsClassicalInteraction

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}
  {S : Jet T.bundle} (hS : T.IsClassicalInteraction S)
include hS

/-- **The differential of an interaction is Hamiltonian**, also when the order of the interaction is
bounded only near each point. -/
theorem isHamiltonianDifferential :
    IsHamiltonianDifferential T.linearTheory (T.differentialWith S) where
  exists_eq_poissonBracket hC hW hCW := by
    obtain ⟨ψ, hψ, hψc, hψW, h1⟩ := exists_cutoff_within (n := n) hC hW hCW
    have hP := LInfinityTheory.cutoffPairing_mem_of_subset (T := T.linearTheory) hψ hψc hψW
    have hP2 := LInfinityTheory.hasSmoothFirstDerivative_cutoffPairing (T := T.linearTheory) hψ
    have hJ := hS.isClassicalObservable_cutJet hψ hψc hψW
    have hJ2 := hS.hasSmoothFirstDerivative_cutJet hψ hψc
    exact ⟨_, isClassicalObservable_of_coeff fun j =>
        Submodule.add_mem _ (hP.coeff j) (hJ.coeff j), fun k =>
      ⟨_, (LInfinityTheory.isFirstDerivative_firstDerivative hP2 k).add T.isSmoothPositiveDensity
        (hP.coeff _) (hJ.coeff _) (Classical.epsilon_spec (hJ2 k))⟩,
      fun hO _ hs => hS.differentialWith_eq_poissonBracket hψ hψc hO h1 hs⟩
  congr_le hO hO' _ h := hS.differentialWith_congr hO.isDistribution hO'.isDistribution h
  leading {U p O} hO k h := by
    have h0 : bracketId T.density T.coevaluation S O k = 0 := by
      refine neg_eq_zero.2 (Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => ?_)
      replace hab : a + b = k := by simpa using hab
      by_cases ha : a < 2
      · rw [hS.eq_zero (1 + a) (by omega), crossId_zero_left T.isSmoothPositiveDensity _
          (hO.isDistribution _)]
        rfl
      · rw [h (1 + b) (by omega)]
        exact funext fun w => Finset.sum_eq_zero fun _ _ => rfl
    funext w
    by_cases hw : IsSmoothKernel w
    · rw [T.differentialWith_apply S O hw, h0, opDerivationSmooth_apply _ _ hw]
      exact add_zero _
    · simp [differentialWith, onSmooth_of_not _ hw, opDerivationSmooth, hw]
  d_d hU hO := hS.differentialWith_differentialWith hU hO

/-- **Classical observables form a P₀ factorization algebra**, also if the order of the interaction
`S` is bounded near each point only.  This is the statement of
`BVTheory.LInfinityTheory.observables_isP0FactorizationAlgebra` with the differential `Q + {S, -}`;
the bracket of observables and those with smooth first derivative come from the pairing alone. -/
theorem observables_isP0FactorizationAlgebra [SecondCountableTopology M] :
    ((∀ U : Opens M,
        IsCommDGAlgebraOn ℝ
            (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
            (observableOne T.bundle) observableMul (T.differentialWith S) ∧
          (∀ p, IsConvenientOn (observableValue (U : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} ∧
            IsScalarlyBoundedMap (observableValue (U : Set M)) (observableValue (U : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} (T.differentialWith S) ∧
            ∀ V : Opens M, U ≤ V → IsScalarlyBoundedMap (observableValue (U : Set M))
              (observableValue (V : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} id) ∧
          ∀ p q, ∀ B ⊆ {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O},
            ∀ B' ⊆ {O : Jet T.bundle | IsClassicalObservable (U : Set M) q O},
            IsScalarlyBounded (observableValue (U : Set M)) B →
              IsScalarlyBounded (observableValue (U : Set M)) B' →
                IsScalarlyBounded (observableValue (U : Set M)) (Set.image2 observableMul B B')) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        F.IsAlgebraOfElements e
            (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
            (observableOne T.bundle) observableMul (T.differentialWith S) ∧
          (SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0}) ∧
          ∀ (k : ℕ) (U : Fin k → Opens M) (W : Opens M) (hU : ∀ i, U i ≤ W)
            (h : Pairwise fun i j => Disjoint (U i) (U j)) (p : Fin k → ℤ) (r : ℤ)
            (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)),
            e W r (F.prod U hU h hr a) =
              (List.ofFn fun i => e (U i) (p i) (a i)).foldr observableMul
                (observableOne T.bundle))) ∧
    ((∀ U : Opens M,
        IsP0AlgebraOn ℝ (T.linearTheory.smoothObservables U) (observableOne T.bundle) observableMul
            (T.differentialWith S) T.linearTheory.poissonBracket ∧
          IsQuasiIsoOn (T.linearTheory.smoothObservables U) (fun _ => T.differentialWith S)
            (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
            (fun _ => T.differentialWith S) id) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        F.IsAlgebraOfElements e T.linearTheory.smoothObservables (observableOne T.bundle)
            observableMul (T.differentialWith S) ∧
          (SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0}) ∧
          ∀ {U V : Opens M} (h : U ≤ V) (p q : ℤ) (a : (F.obj U).X p) (b : (F.obj U).X q)
            (c : (F.obj U).X (p + q + 1)),
            e U (p + q + 1) c = T.linearTheory.poissonBracket (e U p a) (e U q b) →
              e V (p + q + 1) ((F.extend h).f _ c) = T.linearTheory.poissonBracket
                (e V p ((F.extend h).f p a)) (e V q ((F.extend h).f q b))) ∧
      ∀ U₁ U₂ : Opens M, Disjoint U₁ U₂ → ∀ p q, ∀ A ∈ T.linearTheory.smoothObservables U₁ p,
        ∀ B ∈ T.linearTheory.smoothObservables U₂ q, T.linearTheory.poissonBracket A B = 0) :=
  hS.isHamiltonianDifferential.observables_isP0FactorizationAlgebra

end BVTheory.ClassicalTheory.IsClassicalInteraction
