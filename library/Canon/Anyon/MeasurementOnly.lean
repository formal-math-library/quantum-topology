import Canon.Anyon.MeasurementOnly.Layout
import Canon.Anyon.MeasurementOnly.Measurement

/-!
# Measurement-only topological quantum computation

An operation on computational anyons is simulated by measurements alone when an adaptive protocol
of pairwise charge measurements on the anyons and finitely many ancillary pairs, none of which
moves, carries it out up to a phase and restores the pairs.

## Main definitions

* `Anyon.totalInner`: the inner product of states of all total charges.
* `Anyon.pairwiseEffect`: the effect of an outcome of a pairwise measurement.
* `Anyon.layoutPreparation`: the computational state beside the prepared pairs.
* `Anyon.IsMeasurementSimulable b U`: the operation `U` can be simulated by measurements.
* `Anyon.ChargePreservingBraid b`, `Anyon.circuitMor`: circuits of braids.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The inner product on `⊕_c Hom(c, X)`, the orthogonal sum of those of the summands, of which
`Anyon.totalNormSq` is the squared norm. -/
noncomputable def totalInner {X : C} (Φ Ψ : TotalState X) : ℂ :=
  ∑ᶠ c, stateInner (Φ c) (Ψ c)

/-- The effect on `⊕_c Hom(c, x₀ ⊗ ⋯ ⊗ x_{N-1})` of the outcome `z` of a pairwise charge
measurement along a curve. -/
noncomputable def pairwiseEffect {N : ℕ} (x : Fin N → C) (γ : PairCurve N) (z : SimpleClass C)
    (Φ : TotalState (chargeObj x)) : TotalState (chargeObj x) :=
  applyTotal (curveProj z γ x) Φ

/-- The preparation of a layout whose computational charges are `b`: the computational anyons
beside ancillary pairs of total charge `1`, on the line of all the points of the layout. -/
noncomputable def layoutPreparation {n : ℕ} (b : Fin n → C) (l : List (Slot C))
    (h : computationalCharges l = List.ofFn b) :
    chargeObj b ⟶ chargeObj (allCharges l).get :=
  eqToHom (congrArg chargeTensor h.symm) ≫ prepare l ≫
    eqToHom (congrArg chargeTensor (List.ofFn_get (allCharges l)).symm)

/-- The operation `U` on the computational anyons of charges `b` can be simulated by measurements
alone: there are a layout with a positive finite number of ancillary pairs, each with charges
`(x, x̄)` for a computational charge `x`, an adaptive protocol of pairwise charge measurements on
its points and a phase `θ` depending only on the recorded outcomes, such that over the unit
computational states `ψ` the expected numbers of measurements have a finite supremum, and from each
of them the protocol halts with probability `1` and on halting leaves `e^{iθ} U ψ` beside the
restored pairs. For a unitary `U` on simple charges this is `TensorCat.Measurement.Simulable` beside
such pairs (`Published.Links.MeasurementSimulation.isMeasurementSimulable_iff`). A forced
measurement needs at most `d²` attempts on average
(`FurtherTheorems.ForcedMeasurement.expectedSteps_le`).

Convention: the computational points keep their order on the line and each pair stands at two neighbouring points; as a forced measurement needs at most `d²` attempts on average, the finite length of the series is asked as a bound on its expectation uniform in the state.

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.5 -/
def IsMeasurementSimulable {n : ℕ} (b : Fin n → C) (U : chargeObj b ⟶ chargeObj b) : Prop :=
  ∃ (l : List (Slot C)) (hl : computationalCharges l = List.ofFn b),
    ancillaryCharges l ≠ [] ∧ (∀ x ∈ ancillaryCharges l, x ∈ Set.range b) ∧
    ∃ (P : AdaptiveProtocol (PairCurve (allCharges l).length) (SimpleClass C))
      (θ : List (SimpleClass C) → ℝ),
      (⨆ ψ : {ψ : TotalState (chargeObj b) // totalNormSq ψ = 1},
        P.expectedSteps totalInner (pairwiseEffect (allCharges l).get)
          (applyTotal (layoutPreparation b l hl) ψ.1)) < ⊤ ∧
      ∀ ψ : TotalState (chargeObj b), totalNormSq ψ = 1 →
        Filter.Tendsto (fun k => P.notHaltedProbability totalInner
            (pairwiseEffect (allCharges l).get) k (applyTotal (layoutPreparation b l hl) ψ))
          Filter.atTop (nhds 0) ∧
        ∀ h : List (SimpleClass C),
          P.HaltsWith totalInner (pairwiseEffect (allCharges l).get) h
            (applyTotal (layoutPreparation b l hl) ψ) →
          P.finalState totalInner (pairwiseEffect (allCharges l).get) h
            (applyTotal (layoutPreparation b l hl) ψ) =
            Complex.exp ((θ h : ℂ) * Complex.I) •
              applyTotal (U ≫ layoutPreparation b l hl) ψ

/-- The braids whose permutation carries each of the charges `b` to a position of equal charge: the
coloured braids of the colouring `b`, the stabiliser of `b` (`Anyon.range_chargePreservingBraid`).
They only index the transformations, which are given by `Anyon.braidMor`.

See more: standard textbooks -/
def ChargePreservingBraid {n : ℕ} (b : Fin n → C) : Type :=
  {g : Braid.BraidGroup n // ∀ i, b (Braid.BraidGroup.toPerm n g i) = b i}

/-- The operation of a circuit of charge-preserving braids, the first of the list being applied
first. It is the operation of the product of the braids (`Anyon.exists_circuitMor_eq_prod`).

See more: bfn-measurement-only-topological p.7 -/
def circuitMor {n : ℕ} (b : Fin n → C) :
    List (ChargePreservingBraid b) → (chargeObj b ⟶ chargeObj b)
  | [] => 𝟙 _
  | g :: w => braidMor g.1 b b g.2 ≫ circuitMor b w

end Anyon
