/-
Fields along a curve with given values and derivatives at a point.
-/
import Canon.Lemmas.BareCurves.Persistence.FlatCharts
import Canon.Lemmas.BareCurves.Position.Charts
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Fields with a given jet at a point

## Main result

* `BareCurves.exists_field_jet`: fields along a curve, tangent to the threefold at the boundary.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {u : S → X}
  {c : OpenPartialHomeomorph X E}

/-- **Fields with a given jet** at a point `p`, in a chart `c` where the vectors in `T` are tangent
to the threefold at the boundary.  They vanish away from `p`. -/
theorem exists_field_jet (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hub : MapsTo u ((𝓡∂ 2).boundary S) (range i)) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {p : S} (hp : u p ∈ c.source) {T : Submodule ℝ E} (hT : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S →
      ∀ e ∈ T, ∃ m, i m = u q ∧ ∃ a, chartField c e (u q) = threefoldDeriv i m a) {e₀ e₁ : E}
    (h₀ : e₀ ∈ T) (h₁ : e₁ ∈ T) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) {O : Set S}
    (hO : O ∈ 𝓝 p) :
    ∃ ξ : S → E, IsSmoothAlong u ξ ∧
      (∀ q ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u q ∧ ∃ a, ξ q = threefoldDeriv i m a) ∧
      (∀ q ∉ O, ∀ᶠ r in 𝓝 q, ξ r = 0) ∧ coordinatesDeriv c (u p) (ξ p) = e₀ ∧
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => coordinatesDeriv c (u q) (ξ q)) p k : E) = e₁ := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hk
  let t (q : S) : ℝ := l (extChartAt (𝓡∂ 2) p q - extChartAt (𝓡∂ 2) p p)
  have hcu := hu.continuous.continuousAt.eventually (c.open_source.mem_nhds hp)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p).mem_iff.1
    (hcu.and (hT.and hO))
  have ht {q : S} (hq : q ∈ tsupport χ) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ t q :=
    l.contDiff.contMDiff.contMDiffAt.comp q
      ((contMDiffAt_extChartAt' (χ.tsupport_subset_chartAt_source hq)).sub contMDiffAt_const)
  have hadd (a b : ℝ) (x : X) : a • chartField c (e₀ + b • e₁) x =
      a • chartField c e₀ x + (a * b) • chartField c e₁ x := by
    rw [mul_smul, ← smul_add]
    let D : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c x)
    exact congrArg (a • ·) ((map_add D _ _).trans (congrArg (_ + ·) (map_smul D _ _)))
  let ξ (q : S) : E := χ q • chartField c (e₀ + t q • e₁) (u q)
  have hξ : (fun q => coordinatesDeriv c (u q) (ξ q)) =ᶠ[𝓝 p] fun q => e₀ + t q • e₁ := by
    filter_upwards [χ.eventuallyEq_one, hcu] with q h1 h2
    exact (congrArg (coordinatesDeriv c (u q)) ((congrArg (· • _) h1).trans
      (one_smul ℝ _))).trans (mfderiv_chartField hc h2 _)
  refine ⟨ξ, fun q => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
  · by_cases hq : q ∈ tsupport χ
    · obtain ⟨h1, h2⟩ := contMDiffAt_field_iff.1
        (contMDiffAt_chartField hc e₀ hu.contMDiffAt (hχ hq).1)
      have h3 := (contMDiffAt_field_iff.1
        (contMDiffAt_chartField hc e₁ hu.contMDiffAt (hχ hq).1)).2
      exact contMDiffAt_field_iff.2 ⟨h1, ((χ.contMDiffAt.smul h2).add
        ((χ.contMDiffAt.mul (ht hq)).smul h3)).congr_of_eventuallyEq
          (.of_forall fun r => by simp only [ξ, hadd, map_add, map_smul]; rfl)⟩
    · refine (contMDiff_field_zero hu q).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with r hr
      exact congrArg (fun e => (⟨u r, e⟩ : TangentBundle 𝓘(ℝ, E) X))
        ((congrArg (· • _) hr).trans (zero_smul ℝ _))
  · by_cases h : χ q = 0
    · obtain ⟨m, hm⟩ := hub hq
      exact ⟨m, hm, 0, (congrArg (· • _) h).trans
        ((zero_smul ℝ _).trans (map_zero (threefoldDeriv i m)).symm)⟩
    · obtain ⟨m, hm, a, ha⟩ := (hχ (subset_tsupport _ h)).2.1 hq (e₀ + t q • e₁)
        (T.add_mem h₀ (T.smul_mem _ h₁))
      exact ⟨m, hm, χ q • a, (congrArg (χ q • ·) ha).trans (map_smul (threefoldDeriv i m) _ a).symm⟩
  · have h : q ∉ tsupport χ := fun h => hq (hχ h).2.2
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with r hr
    exact (congrArg (· • _) hr).trans (zero_smul ℝ _)
  · refine hξ.self_of_nhds.trans ?_
    simp [t]
  · rw [hξ.mfderiv_eq]
    have h1 : HasFDerivAt (fun y => e₀ + l (y - extChartAt (𝓡∂ 2) p p) • e₁) (l.smulRight e₁)
        (extChartAt (𝓡∂ 2) p p) :=
      ((l.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).smul_const e₁).const_add e₀
    have h2 := (h1.hasMFDerivAt.comp p (mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
      (mem_chart_source _ p)).hasMFDerivAt).mfderiv
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ p)] at h2
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L k) h2).trans ?_
    refine (congrArg (fun v => l v • e₁)
      (tangentCoordChange_self (mem_extChartAt_source p))).trans ?_
    rw [hl, one_smul]

end BareCurves
