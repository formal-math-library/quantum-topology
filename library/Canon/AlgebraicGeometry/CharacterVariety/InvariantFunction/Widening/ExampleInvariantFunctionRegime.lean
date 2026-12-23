import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.RingTheory.Noetherian.Basic

open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

namespace LieGroup.ExampleRegime

/-- Probe off the regime (infinitely many components): the discrete group `ℤ` is a Lie group over
the one-point model space, it has infinitely many connected components, and `n ↦ n` is an
invariant function on it.
Catalogue: qt-def-invariant-class-function-on-a-lie-group. -/
theorem invariantFunction_int_discrete :
    (letI : ChartedSpace (Fin 0 → ℝ) (Multiplicative ℤ) := ChartedSpace.ofDiscreteTopology;
    letI : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ (Multiplicative ℤ) :=
      { toIsManifold := IsManifold.of_discreteTopology ∞
        contMDiff_mul := contMDiff_of_discreteTopology
        contMDiff_inv := contMDiff_of_discreteTopology };
    Infinite (ConnectedComponents (Multiplicative ℤ)) ∧
      ∃ f : InvariantFunction 𝓘(ℝ, Fin 0 → ℝ) (Multiplicative ℤ),
        ∀ n : Multiplicative ℤ, f n = (n.toAdd : ℝ)) := by
  let _ : ChartedSpace (Fin 0 → ℝ) (Multiplicative ℤ) := ChartedSpace.ofDiscreteTopology
  let _ : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ (Multiplicative ℤ) :=
    { toIsManifold := IsManifold.of_discreteTopology ∞
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  refine ⟨Infinite.of_injective ((↑) : Multiplicative ℤ → ConnectedComponents (Multiplicative ℤ))
    fun x y h => ?_, ⟨⟨fun n => (n.toAdd : ℝ), contMDiff_of_discreteTopology,
      fun P A => by rw [mul_inv_cancel_comm]⟩, fun _ => rfl⟩⟩
  rw [ConnectedComponents.coe_eq_coe', connectedComponent_eq_singleton] at h
  exact h

/-- The space `ℕ →ᵇ ℝ` of bounded real sequences is infinite-dimensional. -/
theorem not_finiteDimensional_boundedSeq : ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) := by
  intro hfin
  let v : ℕ → (ℕ →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfDiscrete (fun m => if m = n then (1 : ℝ) else 0) 1
      fun x y => by split_ifs <;> norm_num
  have hv : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hs i hi
    have h := congrArg (BoundedContinuousFunction.evalCLM ℝ i) hs
    rw [map_sum, map_zero] at h
    simpa [v, BoundedContinuousFunction.evalCLM, hi] using h
  have : Finite ℕ := hv.finite_of_isNoetherian
  exact not_finite ℕ

/-- Probe off the regime (infinite dimension): on the Lie group `(ℕ →ᵇ ℝ)ˣ`, modelled on the
infinite-dimensional space `ℕ →ᵇ ℝ`, evaluation at `0` is an invariant function, and its
equivariant differential is `F̃(A) X = A(0) X(0)`.
Catalogue: qt-def-equivariant-differential-of-an-invariant-function. -/
theorem invariantFunction_boundedSeq :
    ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) ∧
      ∃ f : InvariantFunction 𝓘(ℝ, ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ)ˣ, (∀ A, f A = (A : ℕ →ᵇ ℝ) 0) ∧
        ∀ A (X : ℕ →ᵇ ℝ), f.equivariantDifferential A X = (A : ℕ →ᵇ ℝ) 0 * X 0 := by
  have hc : ContMDiff 𝓘(ℝ, ℕ →ᵇ ℝ) 𝓘(ℝ, ℝ) 1 fun A : (ℕ →ᵇ ℝ)ˣ => (A : ℕ →ᵇ ℝ) 0 :=
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℕ) : (ℕ →ᵇ ℝ) →L[ℝ] ℝ).contDiff.comp_contMDiff
      Units.contMDiff_val
  refine ⟨not_finiteDimensional_boundedSeq, ⟨fun A => (A : ℕ →ᵇ ℝ) 0, hc, fun P A => ?_⟩,
    fun _ => rfl, fun A X => ?_⟩
  · have h1 : ((↑P⁻¹ : ℕ →ᵇ ℝ) * P) 0 = 1 := by rw [Units.inv_mul]; rfl
    simp only [Units.val_mul, BoundedContinuousFunction.mul_apply] at h1 ⊢
    linear_combination ((A : ℕ →ᵇ ℝ) 0) * h1
  let L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ := (A : ℕ →ᵇ ℝ) 0 • BoundedContinuousFunction.evalCLM ℝ 0
  have hsymm : ∀ u : (ℕ →ᵇ ℝ)ˣ,
      (extChartAt 𝓘(ℝ, ℕ →ᵇ ℝ) (1 : (ℕ →ᵇ ℝ)ˣ)).symm (u : ℕ →ᵇ ℝ) = u := fun u => by
    rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id]
    exact (chartAt (ℕ →ᵇ ℝ) (1 : (ℕ →ᵇ ℝ)ˣ)).left_inv (by rw [Units.chartAt_source]; trivial)
  have key : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℕ →ᵇ ℝ) 𝓘(ℝ, ℝ) (1 : (ℕ →ᵇ ℝ)ˣ)
      fun B : (ℕ →ᵇ ℝ)ˣ => L B) L ((1 : (ℕ →ᵇ ℝ)ˣ) : ℕ →ᵇ ℝ) := by
    refine L.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨1, rfl⟩] with y hy
    obtain ⟨u, rfl⟩ := hy
    show extChartAt 𝓘(ℝ, ℝ) _ (L ((extChartAt 𝓘(ℝ, ℕ →ᵇ ℝ) (1 : (ℕ →ᵇ ℝ)ˣ)).symm u : _)) = L u
    rw [hsymm, extChartAt_model_space_eq_id]
    rfl
  have h : HasMFDerivAt 𝓘(ℝ, ℕ →ᵇ ℝ) 𝓘(ℝ, ℝ) (fun B : (ℕ →ᵇ ℝ)ˣ => L B) 1 L :=
    ⟨L.continuous.continuousAt.comp Units.continuous_val.continuousAt, key.hasFDerivWithinAt⟩
  show mfderiv 𝓘(ℝ, ℕ →ᵇ ℝ) 𝓘(ℝ, ℝ) (fun B : (ℕ →ᵇ ℝ)ˣ => L B) 1 X = _
  rw [h.mfderiv]
  rfl

end LieGroup.ExampleRegime
