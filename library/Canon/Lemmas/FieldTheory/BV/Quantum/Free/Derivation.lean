/-
Linear vector fields act on the quantum observables of a free theory.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Anticommutator
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.ScaleDerivation

/-!
# Derivations of the quantum observables of a free theory

A differential operator of odd degree that annihilates the propagators between the scales acts on
the quantum observables of a free theory by a derivation, which is the same at all scales.

## Main results

* `BVTheory.GaugeFixing.isScaleDerivation_affineDerivation`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {a : ℤ}

/-- The exponential of an invariant contraction commutes with the operator. -/
theorem IsInvariantContraction.expContract_map {E : FieldBundle n M} {P : Kernel E 2} {d : ℤ}
    {D : Jet E →ₗ[ℝ] Jet E} {X : Series E} (h : IsInvariantContraction P D)
    (hP : IsContractionKernel P) (hX : ∀ i, IsClassicalObservable univ d (X i)) :
    expContract P (fun i => D (X i)) = fun i => D (expContract P X i) := by
  have hD : ∀ j i, (observableContract P)^[j] (D (X i)) = D ((observableContract P)^[j] (X i)) :=
    fun j i => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
          h d _ ((hX i).iterate_observableContract hP j)]
  funext i
  simp only [expContract, hD, map_sum, map_smul]

variable [MeasurableSpace M] [SecondCountableTopology M] [BorelSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {A : FieldOp T.bundle} {Φ : ℕ → Parametrix G}

/-- **A differential operator of odd degree that annihilates the propagators** acts on the quantum
observables of a free theory by a derivation. -/
theorem GaugeFixing.isScaleDerivation_affineDerivation (h : T.interaction = 0)
    (hA : IsFieldOperator a A) (ha : Odd a)
    (hP : ∀ j P, IsPropagatorDifference (Φ 0) (Φ j) P → ∑ i, applyAt 1 A i P = 0) :
    (G.freeQuantisation h).IsScaleDerivation Φ a fun _ => affineDerivation 0 A := by
  have hA' := (hA.isOddFieldMap ha).isOddAffineField
  refine IsOddAffineField.isScaleDerivation (A := fun _ => A) (fun _ => hA')
    (fun j P hjP p X Y hX hXY => ?_) fun U C hU hC hCU => ?_
  · have hPc := hjP.isContractionKernel
    have hD := hA'.isInvariantContraction hPc.isSmoothKernel hPc.apply_eq_zero (hP j P hjP)
    rw [(isObservableFlow_zero_iff hPc hX).1 hXY]
    exact (isObservableFlow_zero_iff hPc fun i => hA'.isOddDerivation.mem p _ (hX i)).2
      (hD.expContract_map hPc hX).symm
  · have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    obtain ⟨C', hC', hCC', hC'U⟩ := exists_compact_between hC hU hCU
    obtain ⟨r, hr⟩ := hA.isDiffOp
    exact ⟨C', C', hCC', hC', hC'U, .of_forall fun _ u hu hu0 x hx =>
      hr.apply_eq_zero_of_eventuallyEq hu (hu0 x hx)⟩

end BVTheory
