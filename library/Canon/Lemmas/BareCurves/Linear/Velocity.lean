/-
The velocity of moving surfaces and the linearised equation of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FamilyDifferential
import Canon.Lemmas.Manifold.FieldExtension
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Canon.Lemmas.FurtherProofs.OoguriVafa.Reparametrise

/-!
# The velocity of moving surfaces

A surface moves through surfaces whose tangent planes are complex.  Then its velocity solves the
linearised equation of holomorphic curves, up to tangent vectors of the surface.  Only the motion
after the given time matters.

## Main definition

* `BareCurves.IsCurveNear J i f p`: the map `f` parametrises a curve near the point `p`.

## Main results

* `BareCurves.contMDiffAt_velocity`: the velocity is a smooth field.
* `BareCurves.linearisedEquation_velocity_mem_range`: the linearised equation.
* `BareCurves.exists_velocity_eq_threefoldDeriv`: the velocity of a point on a threefold.
* `BareCurves.IsBorderedCurve.velocity_mem_range`: **the velocity of moving curves**.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {t : ℝ}

/-- The velocity of a moving point in a chart. -/
private theorem tangentCoordChange_velocity {c : ℝ → X}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t) {x₀ : X}
    (hx₀ : c t ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    tangentCoordChange 𝓘(ℝ, E) (c t) x₀ (c t) (velocity E c t) =
      deriv (fun r => extChartAt 𝓘(ℝ, E) x₀ (c r)) t := by
  rw [extChartAt_source] at hx₀
  have h := mfderiv_comp t ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hx₀)) hc
  rw [mfderiv_extChartAt_eq_tangentCoordChange hx₀, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {w : ℝ → S → X}
  {p : S}

/-- The tangent vectors of a surface in a chart. -/
private theorem tangentCoordChange_curveDeriv {u : S → X}
    (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u p) {x₀ : X}
    (hx₀ : u p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p) (curveDeriv u p v) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) x₀ (u q)) p v := by
  rw [extChartAt_source] at hx₀
  have h := mfderiv_comp p ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hx₀)) hu
  rw [mfderiv_extChartAt_eq_tangentCoordChange hx₀] at h
  exact (DFunLike.congr_fun h v).symm

section Velocity

variable (hw : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => w q.1 q.2) (t, p))
include hw

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A moving surface in a chart. -/
private theorem contMDiffAt_inChart : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
    (fun q : ℝ × S => extChartAt 𝓘(ℝ, E) (w t p) (w q.1 q.2)) (t, p) :=
  (contMDiffAt_extChartAt (n := ∞)).comp (t, p) hw

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The velocity of a moving surface in a chart. -/
private theorem eventually_velocity_inChart : ∀ᶠ q in 𝓝 p,
    tangentCoordChange 𝓘(ℝ, E) (w t q) (w t p) (w t q) (velocity E (fun r => w r q) t) =
      deriv (fun r => extChartAt 𝓘(ℝ, E) (w t p) (w r q)) t := by
  have h1 : ContinuousAt (fun q => (t, q)) p := by fun_prop
  have h2 := h1.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hw.of_le (by simp)))
  have h3 := (ContinuousAt.comp (f := fun q => (t, q)) hw.continuousAt
      h1).preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (w t p))
  filter_upwards [h2, h3] with q hq hq'
  have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun r => w r q) t :=
    ContMDiffAt.comp (f := fun r => (r, q)) t hq (contMDiffAt_id.prodMk contMDiffAt_const)
  exact tangentCoordChange_velocity (c := fun r => w r q) (h4.mdifferentiableAt (by simp)) hq'

/-- The velocity of a moving surface is a smooth field. -/
theorem contMDiffAt_velocity : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨w t q, velocity E (fun r => w r q) t⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  refine contMDiffAt_field_iff.2 ⟨hw.comp p (contMDiffAt_const.prodMk contMDiffAt_id), ?_⟩
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_velocity_inChart hw)
  have h3 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : S × ℝ => extChartAt 𝓘(ℝ, E) (w t p) (w q.2 q.1)) (p, t) :=
    ContMDiffAt.comp (f := Prod.swap) (p, t) (contMDiffAt_inChart hw)
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have h4 : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ).tangent) ∞
      (fun q : S => (q, (⟨t, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))) p :=
    contMDiffAt_id.prodMk contMDiffAt_const
  refine ((contMDiffAt_mfderiv_family (f := fun q r => extChartAt 𝓘(ℝ, E) (w t p) (w r q))
    (v := (p, (⟨t, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))) h3).comp p h4).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  simp only [mfderiv_eq_fderiv]
  rfl

/-- The derivatives of a moving surface in a chart. -/
theorem hasDerivAt_mfderiv_inChart : HasDerivAt (fun r => (mfderiv (𝓡∂ 2) 𝓘(ℝ, E)
      (fun q => extChartAt 𝓘(ℝ, E) (w t p) (w r q)) p : EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
    (alongDeriv (w t) (fun q => velocity E (fun r => w r q) t) p) t := by
  have h := hasDerivAt_mfderiv_family
    (f := fun r q => extChartAt 𝓘(ℝ, E) (w t p) (w r q)) (contMDiffAt_inChart hw)
  have h' := EventuallyEq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, E)) (eventually_velocity_inChart hw)
  rw [← h'] at h
  exact h

/-- The tangent vectors of a moving surface in a chart. -/
theorem eventually_curveDeriv_inChart : ∀ᶠ r in 𝓝 t,
    w r p ∈ (extChartAt 𝓘(ℝ, E) (w t p)).source ∧ ∀ a,
      tangentCoordChange 𝓘(ℝ, E) (w r p) (w t p) (w r p) (curveDeriv (w r) p a) =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) (w t p) (w r q)) p a := by
  have h1 : ContinuousAt (fun r => (r, p)) t := by fun_prop
  filter_upwards [h1.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hw.of_le (by simp))), (ContinuousAt.comp (f := fun r => (r, p)) hw.continuousAt
      h1).preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (w t p))] with r hr hr'
  have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) 1 (w r) p :=
    ContMDiffAt.comp (f := fun q => (r, q)) p hr (contMDiffAt_const.prodMk contMDiffAt_id)
  exact ⟨hr', tangentCoordChange_curveDeriv (h2.mdifferentiableAt (by simp)) hr'⟩

/-- The structures at a moving point in a chart, when their parameter moves too. -/
theorem hasDerivAt_structureInChart {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {J' : Q → EndoField E X} {e : ℝ → Q} {c : Q} (hJ : ContDiffAt ℝ ∞
      (fun q : Q × E => structureInChart (J' q.1) (w t p) q.2)
        (e t, extChartAt 𝓘(ℝ, E) (w t p) (w t p))) (he : HasDerivAt e c t) :
    HasDerivAt (fun r => structureInChart (J' (e r)) (w t p) (extChartAt 𝓘(ℝ, E) (w t p) (w r p)))
      (fderiv ℝ (structureInChart (J' (e t)) (w t p)) (extChartAt 𝓘(ℝ, E) (w t p) (w t p))
        (velocity E (fun r => w r p) t) +
          fderiv ℝ (fun e => structureAt (J' e) (w t p)) (e t) c) t := by
  set x₀ := w t p with hx₀
  set y₀ := extChartAt 𝓘(ℝ, E) x₀ x₀
  have hc : HasDerivAt (fun r => extChartAt 𝓘(ℝ, E) x₀ (w r p)) (velocity E (fun r => w r p) t)
      t := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => extChartAt 𝓘(ℝ, E) x₀ (w r p)) t :=
      ContMDiffAt.comp (f := fun r => (r, p)) t (contMDiffAt_inChart hw)
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have h2 := (h1.contDiffAt.differentiableAt (by simp)).hasDerivAt
    rwa [← (eventually_velocity_inChart hw).self_of_nhds,
      tangentCoordChange_self (mem_extChartAt_source x₀)] at h2
  have h1 := (hJ.differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.comp y₀ (hasFDerivAt_prodMk_right (e t) y₀)).fderiv
  have h3 := (h1.comp (e t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (e t) y₀)).fderiv
  have h4 : ((fun q : Q × E => structureInChart (J' q.1) x₀ q.2) ∘ fun e => (e, y₀)) =
      fun e => structureAt (J' e) x₀ := funext fun e => structureInChart_self x₀
  rw [h4] at h3
  refine (h1.comp_hasDerivAt t (he.prodMk hc)).congr_deriv ?_
  have h5 : (c, velocity E (fun r => w r p) t) = (0, velocity E (fun r => w r p) t) + (c, 0) := by
    simp
  rw [h5, map_add, h3]
  exact congrArg (· + _) (DFunLike.congr_fun h2 (velocity E (fun r => w r p) t)).symm

/-- **The velocity of a moving surface** whose tangent planes are complex from the time `t` on, for
structures that change too, solves up to tangent vectors the linearised equation, with a term for
the change of the structures. -/
theorem linearisedEquation_velocity_mem_range [FiniteDimensional ℝ E] {J' : ℝ → EndoField E X}
    {τ : ℝ → ℝ} {τ' : ℝ} (hJ : IsSmoothFamily J' (τ t)) (hτ : HasDerivAt τ τ' t)
    (hi : Function.Injective (curveDeriv (E := E) (w t) p))
    (hh : ∀ v, curveDeriv (w t) p (turn v) =
      structureAt (J' (τ t)) (w t p) (curveDeriv (w t) p v))
    (hr : ∀ᶠ r in 𝓝[>] t, ∀ v, structureAt (J' (τ r)) (w r p) (curveDeriv (w r) p v) ∈
      range (curveDeriv (E := E) (w r) p)) (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation (J' (τ t)) (w t) (fun q => velocity E (fun r => w r q) t) p v +
      τ' • deriv (fun s => structureAt (J' s) (w t p)) (τ t) (curveDeriv (w t) p (turn v)) ∈
        range (curveDeriv (E := E) (w t) p) := by
  set x₀ := w t p with hx₀
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀
  let D (r : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) x₀ (w r q)) p
  let N (r : ℝ) : E →L[ℝ] E := structureInChart (J' (τ r)) x₀ (extChartAt 𝓘(ℝ, E) x₀ (w r p))
  obtain ⟨O, hO, -, hO'⟩ := hJ
  have hD : HasDerivAt D _ t := hasDerivAt_mfderiv_inChart hw
  have hN : HasDerivAt N _ t := hasDerivAt_structureInChart hw
    (contDiffAt_structureInChart_family (hO'.contMDiffAt (prod_mem_nhds hO univ_mem))) hτ
  rw [fderiv_eq_smul_deriv] at hN
  have hT := eventually_curveDeriv_inChart hw
  have hDt : D t = curveDeriv (w t) p := ContinuousLinearMap.ext fun a =>
    (hT.self_of_nhds.2 a).symm.trans (tangentCoordChange_self hx)
  obtain ⟨Λ, hΛ⟩ := (curveDeriv (E := E) (w t) p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := Λ.toContinuousLinearMap
  have hA : A.comp (D t) = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.ext fun a => hDt ▸ DFunLike.congr_fun hΛ a
  -- the tangent vector that the structure makes of `turn v`
  let f (r : ℝ) : E := N r (D r (turn v))
  let b (r : ℝ) : EuclideanSpace ℝ (Fin 2) := (A.comp (D r)).inverse (A (f r))
  have hNt (a : E) : N t a = structureAt (J' (τ t)) x₀ a :=
    DFunLike.congr_fun (structureInChart_self x₀) a
  have hf : HasDerivAt f _ t := hN.clm_apply (hD.clm_apply (hasDerivAt_const t (turn v)))
  have hft : f t = D t (-v) := by
    rw [← turn_turn, hDt, hh]
    exact (hNt _).trans (by rw [hDt])
  have hb : HasDerivAt b (deriv b t) t := by
    have h1 : DifferentiableAt ℝ ContinuousLinearMap.inverse (A.comp (D t)) := by
      rw [hA]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) _).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun r => A.comp (D r)) t :=
      ((hasDerivAt_const t A).clm_comp hD).differentiableAt
    exact ((DifferentiableAt.comp t h1 h2).clm_apply
      (A.differentiableAt.comp t hf.differentiableAt)).hasDerivAt
  have hbt : b t = -v := by
    have h1 : b t = (A.comp (D t)).inverse (A.comp (D t) (-v)) := by
      simp only [b, hft]
      rfl
    rw [h1, hA]
    exact ContinuousLinearMap.isInvertible_equiv.inverse_apply_self _
  have hfb : ∀ᶠ r in 𝓝[>] t, f r = D r (b r) := by
    have h1 : ∀ᶠ r in 𝓝 t, (A.comp (D r)).IsInvertible :=
      ((hasDerivAt_const t A).clm_comp hD).continuousAt.eventually
        (show ∀ᶠ L in 𝓝 (A.comp (D t)), L.IsInvertible from
          hA ▸ ContinuousLinearEquiv.nhds (.refl ℝ (EuclideanSpace ℝ (Fin 2))))
    filter_upwards [hr, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hT] with r hr h1 h2
    obtain ⟨b', hb'⟩ := hr (turn v)
    have h3 : f r = D r b' := by
      have h4 := structureInChart_tangentCoordChange (J := J' (τ r))
        (mem_extChartAt_source (I := 𝓘(ℝ, E)) (w r p)) h2.1 (curveDeriv (w r) p (turn v))
      rw [h2.2, structureInChart_self, ← hb', h2.2] at h4
      exact h4
    have h4 : b r = b' := by
      simp only [b, h3]
      exact h1.inverse_apply_self b'
    rw [h3, h4]
  have h1 := (uniqueDiffWithinAt_Ioi t).eq_deriv _ hf.hasDerivWithinAt
    ((hD.clm_apply hb).hasDerivWithinAt.congr_of_eventuallyEq hfb (by rw [hbt, hft]))
  refine ⟨deriv b t, ?_⟩
  rw [hbt, hNt, hDt, map_zero, add_zero, map_neg, add_apply, smul_apply] at h1
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply]
  linear_combination (norm := abel) -h1

end Velocity

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- A point that moves on a submanifold from the time `t` on has a velocity tangent to it. -/
theorem exists_velocity_eq_threefoldDeriv [FiniteDimensional ℝ E]
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {c : ℝ → X}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c t) (h : ∀ᶠ r in 𝓝[>] t, c r ∈ range i) {m : M}
    (hm : i m = c t) : ∃ v, velocity E c t = threefoldDeriv i m v := by
  obtain ⟨U, ρ, hU, hmU, hρ, hρi⟩ := Manifold.IsEmbeddedSubmanifold.exists_localRetraction
    (i := i) ⟨hi.isEmbedding, hi.contMDiff, hi.isImmersion.injective_mfderiv (by simp)⟩ m
  have hcm : ρ (c t) = m := hm ▸ hρi m hmU
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun r => ρ (c r)) t :=
    (hρ.contMDiffAt (hU.mem_nhds (hm ▸ hmU))).comp t hc
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => ρ (c r)) t := hγ.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i (ρ (c t)) :=
    (hi.contMDiff _).mdifferentiableAt (by simp)
  have h3 : (fun r => i (ρ (c r))) =ᶠ[𝓝[≥] t] c := by
    rw [← Ioi_union_left, nhdsWithin_union, nhdsWithin_singleton]
    refine eventually_sup.2 ⟨?_, by simp [hcm, hm]⟩
    filter_upwards [h, nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hm ▸ hmU)))] with r hr hr'
    obtain ⟨m', hm'⟩ := hr
    have h4 := hρi m' (hm' ▸ hr')
    rw [← hm', h4]
  have hu := (uniqueDiffOn_Ici t t self_mem_Ici).uniqueMDiffWithinAt
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t : ℝ →L[ℝ] E) = (threefoldDeriv (E := E) i (ρ (c t))).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => ρ (c r)) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    (mfderivWithin_eq_mfderiv hu (hc.mdifferentiableAt (by simp))).symm.trans
      ((h3.mfderivWithin_eq (by simp [hcm, hm])).symm.trans
        ((mfderivWithin_eq_mfderiv hu (h2.comp t h1)).trans (mfderiv_comp t h2 h1)))
  rw [hcm] at h4
  exact ⟨_, congrArg (fun L : ℝ →L[ℝ] E => L 1) h4⟩

/-- Near the point `p` the map `f` parametrises a curve for `J` with boundary on the threefold. -/
def IsCurveNear (J : EndoField E X) (i : M → X) (f : S → X) (p : S) : Prop :=
  ∃ (v : BareMap (range i)) (φ : S → v.carrier), v.IsHolomorphic (fun _ => J) ∧
    (∀ᶠ q in 𝓝 p, v.toFun (φ q) = f q) ∧ MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p ∧
    Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p) ∧
    (p ∈ (𝓡∂ 2).boundary S → φ p ∈ (𝓡∂ 2).boundary v.carrier)

/-- **The velocity of moving curves.** It is tangent to the threefold at the boundary, and solves
the linearised equation up to tangent vectors, with a term for the change of the structures. -/
theorem IsBorderedCurve.velocity_mem_range [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    {J' : ℝ → EndoField E X} {τ : ℝ → ℝ} {τ' : ℝ} (hu : IsBorderedCurve (J' (τ t)) i (w t))
    (hJ : IsSmoothFamily J' (τ t)) (hτ : HasDerivAt τ τ' t)
    (hw : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => w q.1 q.2) (t, p))
    (h : ∀ᶠ r in 𝓝[>] t, IsCurveNear (J' (τ r)) i (w r) p) :
    (p ∈ (𝓡∂ 2).boundary S → ∀ m, i m = w t p → ∃ v,
      velocity E (fun r => w r p) t = threefoldDeriv i m v) ∧ ∀ v,
    linearisedEquation (J' (τ t)) (w t) (fun q => velocity E (fun r => w r q) t) p v +
      τ' • deriv (fun s => structureAt (J' s) (w t p)) (τ t) (curveDeriv (w t) p (turn v)) ∈
        range (curveDeriv (E := E) (w t) p) := by
  refine ⟨fun hp m hm => exists_velocity_eq_threefoldDeriv hu.isSmoothEmbedding (ContMDiffAt.comp
    (f := fun r => (r, p)) t hw (contMDiffAt_id.prodMk contMDiffAt_const)) ?_ hm,
    linearisedEquation_velocity_mem_range hw hJ hτ (hu.injective p) (hu.isHolomorphic p) ?_⟩
  · filter_upwards [h] with r ⟨v, φ, _, h1, _, _, h2⟩
    change w r p ∈ range i
    rw [← h1.self_of_nhds]
    exact v.mapsTo_boundary (h2 hp)
  · obtain ⟨O, hO, hO', -⟩ := hJ
    filter_upwards [h, nhdsWithin_le_nhds (hτ.continuousAt hO)]
      with r ⟨v, φ, hv, h1, h2, h3, _⟩ h4 a
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p
    have h5 : curveDeriv (E := E) (w r) p = (curveDeriv v.toFun (φ p)).comp D :=
      (EventuallyEq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, E)) h1).symm.trans
        (mfderiv_comp p ((hv.1 _).mdifferentiableAt (by simp)) h2)
    obtain ⟨b, hb⟩ : ∃ b, D b = turn (D a) := h3.2 _
    refine ⟨b, ?_⟩
    rw [h5, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb,
      hv.curveDeriv_turn ((hO' _ h4).comp_self _), h1.self_of_nhds]

end BareCurves
