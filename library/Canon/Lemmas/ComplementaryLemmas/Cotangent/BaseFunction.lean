/-
The Hamiltonian flow of a function of the base point.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.HamiltonEquations

/-!
# Functions of the base point

The Hamiltonian flow of `f ∘ π`, for a function `f` on the manifold, moves every covector `ξ` over
`x` to `ξ - t df_x`.
-/

open Set Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The derivative of the projection of the cotangent bundle, in coordinates. -/
theorem mfderiv_proj_apply (p : CotangentBundle I M) (v : E × (E →L[ℝ] ℝ)) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r : CotangentBundle I M => r.proj) p v = v.1 := by
  have h := mfderiv_proj_tangentCoordChange I p p (mem_extChartAt_source p) v
  rwa [tangentCoordChange_self (mem_extChartAt_source p),
    tangentCoordChange_self (mem_extChartAt_source p.proj)] at h

/-- In the chart at its own base point a covector is unchanged. -/
theorem covectorInChart_self (x : M) (ξ : E →L[ℝ] ℝ) :
    covectorInChart I x (⟨x, ξ⟩ : CotangentBundle I M) = ξ := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [covectorInChart_eq_tangentCoordChange I _ (mem_chart_source H x)]
  exact congrArg ξ (tangentCoordChange_self (mem_extChartAt_source x))

/-- A curve in a fibre of the cotangent bundle has the derivative of the curve of covectors. -/
theorem hasMFDerivWithinAt_fibre {x : M} {f : ℝ → E →L[ℝ] ℝ} {f' : E →L[ℝ] ℝ} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt f f' S s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun r => (⟨x, f r⟩ : CotangentBundle I M)) S s
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((0, f') : E × (E →L[ℝ] ℝ))) := by
  refine ⟨?_, ?_⟩
  · exact (FiberBundle.continuous_totalSpaceMk (E →L[ℝ] ℝ) (fun x : M =>
      TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) x).continuousAt.comp_continuousWithinAt
        h.continuousWithinAt
  · have h1 : HasFDerivWithinAt (fun r => (extChartAt I x x, f r))
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((0, f') : E × (E →L[ℝ] ℝ))) S s :=
      (hasDerivWithinAt_const s S (extChartAt I x x)).prodMk h
    have h2 : writtenInExtChartAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s
        (fun r => (⟨x, f r⟩ : CotangentBundle I M)) = fun r => (extChartAt I x x, f r) :=
      funext fun r => Prod.ext rfl (covectorInChart_self x (f r))
    rw [h2]
    simp only [mfld_simps, extChartAt, chartAt_self_eq]
    exact h1

/-- **The flow of a function of the base point**: the base point stays, and the covector loses the
derivative of the function, once in every unit of time. -/
theorem mem_hamiltonianFlow_comp_proj {f : M → ℝ} {x : M} {D : E →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f x D) (ξ : E →L[ℝ] ℝ) (t : ℝ) :
    ((⟨x, ξ⟩ : CotangentBundle I M), (⟨x, ξ - t • D⟩ : CotangentBundle I M)) ∈
      hamiltonianFlow I (fun q => f q.proj) t := by
  refine ⟨fun s => ⟨x, ξ - s • D⟩, fun s _ => ?_, ?_, rfl⟩
  · have h1 : (cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -f q.proj)
        ⟨x, ξ - s • D⟩ = ((0, -D) : E × (E →L[ℝ] ℝ)) := by
      refine hamiltonianVectorField_cotangent (F := fun q => f q.proj) fun w => ?_
      have h2 : HasMFDerivAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (fun r : CotangentBundle I M => r.proj) ⟨x, ξ - s • D⟩ _ :=
        ((Bundle.contMDiffAt_proj _ (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
      refine (DFunLike.congr_fun (HasMFDerivAt.comp _ hf h2).mfderiv w).trans ?_
      change D (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (fun r : CotangentBundle I M => r.proj) _ w) = _
      rw [mfderiv_proj_apply]
      change D w.1 = w.2 0 - (-D) w.1
      rw [map_zero, zero_sub, neg_apply, neg_neg]
    rw [h1]
    have h4 := ((hasDerivWithinAt_id s (uIcc 0 t)).smul_const D).const_sub ξ
    rw [one_smul] at h4
    exact hasMFDerivWithinAt_fibre h4
  · change (⟨x, ξ - (0 : ℝ) • D⟩ : CotangentBundle I M) = _
    rw [zero_smul, sub_zero]

end ComplementaryLemmas
