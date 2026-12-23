import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Projections of a cobordism near a point

A linear map to the plane that is injective on the tangent plane of a cobordism at an inner point
takes the surface near that point one to one onto a neighbourhood. A linear form that vanishes on
the tangent planes at points that come arbitrarily near an inner point vanishes on the plane there.

## Main results

* `Canon.LinkCobordism.exists_projection_nhds`;
* `Canon.LinkCobordism.tangentSpan_le_ker_of_mem_closure`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- A linear map that is injective on the tangent plane at an inner point takes the surface near
the point one to one onto a neighbourhood of the image. -/
theorem exists_projection_nhds (hp : p ∈ S.carrier) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    (P : SpaceTime →L[ℝ] ℝ × ℝ) (hP : ∀ v ∈ tangentSpan S.carrier p, P v = 0 → v = 0) :
    ∃ O ∈ 𝓝 p, InjOn P (O ∩ S.carrier) ∧ ∀ O' ∈ 𝓝 p, P '' (O' ∩ S.carrier) ∈ 𝓝 (P p) := by
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp hint
  obtain ⟨hdom, hpθ⟩ := (θ i).right_inv p hi hp
  set φ := (θ i).toFun
  set y₀ := (θ i).inv p
  have hinj : Injective (P.comp (fderiv ℝ φ y₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    refine (injective_iff_map_eq_zero _).1 ((θ i).injective_fderiv hdom) u (hP _ ?_ hu)
    rw [← hpθ, (θ i).tangentSpan_eq hdom]
    exact ⟨u, rfl⟩
  let E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (P.comp (fderiv ℝ φ y₀)).toLinearMap hinj).toContinuousLinearEquiv
  have hgd : HasStrictFDerivAt (P ∘ φ) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) y₀ := by
    refine ((P.hasStrictFDerivAt).comp y₀ (((θ i).contDiffAt_toFun hdom).hasStrictFDerivAt
      (by simp))).congr_fderiv ?_
    ext <;> rfl
  set e := hgd.toOpenPartialHomeomorph (P ∘ φ)
  have hsrc : y₀ ∈ e.source := hgd.mem_toOpenPartialHomeomorph_source
  have hO : (θ i).source ∩ (θ i).inv ⁻¹' e.source ∈ 𝓝 p :=
    inter_mem ((θ i).isOpen_source.mem_nhds hi)
      (((θ i).contDiffAt_inv hi).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc))
  refine ⟨_, hO, fun q hq q' hq' he => ?_, fun O' hO' => ?_⟩
  · obtain ⟨-, hqθ⟩ := (θ i).right_inv q hq.1.1 hq.2
    obtain ⟨-, hqθ'⟩ := (θ i).right_inv q' hq'.1.1 hq'.2
    have : (θ i).inv q = (θ i).inv q' := e.injOn hq.1.2 hq'.1.2 (by
      show P ((θ i).toFun _) = P ((θ i).toFun _)
      rw [hqθ, hqθ', he])
    rw [← hqθ, ← hqθ', this]
  · have hy : φ ⁻¹' O' ∩ (θ i).dom ∈ 𝓝 y₀ :=
      inter_mem (((θ i).contDiffAt_toFun hdom).continuousAt.preimage_mem_nhds (show O' ∈ 𝓝 (φ y₀)
          by rwa [hpθ]))
        ((θ i).isOpen_dom.mem_nhds hdom)
    have hmap : Filter.map (P ∘ φ) (𝓝 y₀) = 𝓝 (P (φ y₀)) := hgd.map_nhds_eq_of_equiv
    rw [hpθ] at hmap
    refine mem_of_superset (hmap ▸ image_mem_map hy) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ y, ⟨hy.1, ((θ i).mapsTo y hy.2).2.1⟩, rfl⟩

/-- A linear form that vanishes on the tangent planes at points coming arbitrarily near an inner
point vanishes on the tangent plane there. -/
theorem tangentSpan_le_ker_of_mem_closure (hp : p ∈ S.carrier) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    (Q : SpaceTime →L[ℝ] ℝ)
    (hcl : p ∈ closure {q ∈ S.carrier | tangentSpan S.carrier q ≤ LinearMap.ker Q.toLinearMap}) :
    tangentSpan S.carrier p ≤ LinearMap.ker Q.toLinearMap := by
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp hint
  obtain ⟨hdom, hpθ⟩ := (θ i).right_inv p hi hp
  rw [← hpθ, (θ i).tangentSpan_eq hdom]
  rintro _ ⟨u, rfl⟩
  set g : SpaceTime → ℝ := fun q => Q (fderiv ℝ (θ i).toFun ((θ i).inv q) u)
  have hg : ContinuousAt g p :=
    Q.continuous.continuousAt.comp (((((θ i).contDiffAt_toFun hdom).continuousAt_fderiv
      (by simp)).clm_apply continuousAt_const).comp ((θ i).contDiffAt_inv hi).continuousAt)
  show g p = 0
  by_contra hne
  obtain ⟨q, ⟨hqg, hqs⟩, hq, hker⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem (hg.eventually_ne hne) ((θ i).isOpen_source.mem_nhds hi))
  obtain ⟨hqd, hqθ⟩ := (θ i).right_inv q hqs hq
  refine hqg (hker ?_)
  have := (θ i).tangentSpan_eq hqd
  rw [hqθ] at this
  rw [this]
  exact ⟨u, rfl⟩

end Canon.LinkCobordism

end
