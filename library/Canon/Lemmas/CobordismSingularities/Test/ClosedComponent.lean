import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.NonemptyFibre
import Canon.Lemmas.Bordism.Higher.StrBox
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Ultrafilter

/-!
# Closed components of curves with coloured boundary along paths

For a family of 1-dimensional bordisms with coloured boundary cut in one direction, having a
compact component that avoids the boundary and the two outer intervals is constant along the
parameters: near each point the members are one short curve, and the points where such a
component could be lost, those of the boundary and of the intervals, do not end.

## Main results

* `CobordismSingularities.Test.IsProductLike.isClopen`: the topological argument.
* `CobordismSingularities.Test.isProductLike_pts`: families of curves satisfy its hypotheses.
* `CobordismSingularities.Test.hasClosedPart_spatial_iff`: the members over two vertices agree.
-/

open Filter Set Topology HigherBord

namespace CobordismSingularities.Test

section Topology

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- Over `s` some non-empty part, open and closed in the fibre of `π`, lies in `G`. -/
def HasClosedPart (π : X → S) (G : Set X) (s : S) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (π ⁻¹' {s} ∩ U).Nonempty ∧ π ⁻¹' {s} ∩ U ⊆ G ∧
    π ⁻¹' {s} ⊆ U ∪ V ∧ π ⁻¹' {s} ∩ (U ∩ V) = ∅

/-- The facts about a family `π` of spaces that make having a closed part in `G` constant along
the parameters. -/
structure IsProductLike (π : X → S) (G C : Set X) : Prop where
  continuous : Continuous π
  subset : G ⊆ C
  isClosed : IsClosed C
  compact : ∀ N, IsCompact N → IsCompact (C ∩ π ⁻¹' N)
  isOpenMap : IsOpenMap π
  bad : ∀ x ∉ interior G, ∀ U ∈ 𝓝 x, π '' (U \ G) ∈ 𝓝 (π x)
  slices : ∀ x, ∃ U ∈ 𝓝 x, ∀ s, IsPreconnected (U ∩ π ⁻¹' {s})

/-- The parameters over which there is a closed part in `G` form an open and closed set. -/
theorem IsProductLike.isClopen [RegularSpace X] [T2Space S] [LocallyCompactSpace S] {π : X → S}
    {G C : Set X} (h : IsProductLike π G C) : IsClopen {s | HasClosedPart π G s} := by
  have hsingle : ∀ s, IsClosed (π ⁻¹' {s}) := fun s => isClosed_singleton.preimage h.continuous
  refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
  · refine isClosed_iff_clusterPt.2 fun s hs => ?_
    let P : Set S := {s | HasClosedPart π G s}
    have : (𝓝 s ⊓ 𝓟 P).NeBot := hs
    obtain ⟨N, hN, hNs⟩ := exists_compact_mem_nhds s
    let u : Ultrafilter S := Ultrafilter.of (𝓝 s ⊓ 𝓟 P)
    have hu : ↑u ≤ 𝓝 s ⊓ 𝓟 P := Ultrafilter.of_le _
    have huP : P ∈ u := hu (mem_inf_of_right (mem_principal_self P))
    have hus : ↑u ≤ 𝓝 s := hu.trans inf_le_left
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · obtain ⟨q, U, -, -, -, ⟨x, -⟩, -⟩ := Ultrafilter.nonempty_of_mem huP
      exact (hX.false x).elim
    have hch : ∀ t, ∃ U V : Set X, ∃ x : X, t ∈ P → IsOpen U ∧ IsOpen V ∧
        (π x = t ∧ x ∈ U) ∧ π ⁻¹' {t} ∩ U ⊆ G ∧ π ⁻¹' {t} ⊆ U ∪ V ∧
          π ⁻¹' {t} ∩ (U ∩ V) = ∅ := fun t => by
      by_cases ht : t ∈ P
      · obtain ⟨U, V, hU, hV, ⟨x, hx⟩, hG, hc, hd⟩ := ht
        exact ⟨U, V, x, fun _ => ⟨hU, hV, hx, hG, hc, hd⟩⟩
      · exact ⟨∅, ∅, x₀, fun h => absurd h ht⟩
    choose U V x hUV using hch
    -- near every point the parts agree with the slices
    have dich : ∀ W : Set X, (∀ t, IsPreconnected (W ∩ π ⁻¹' {t})) →
        (∀ᶠ t in (u : Filter S), W ∩ π ⁻¹' {t} ⊆ U t) ∨
          ∀ᶠ t in (u : Filter S), W ∩ π ⁻¹' {t} ⊆ V t := by
      intro W hW
      rw [← Ultrafilter.eventually_or]
      filter_upwards [huP] with t ht
      obtain ⟨hU, hV, -, -, hc, hd⟩ := hUV t ht
      exact isPreconnected_iff_subset_of_disjoint.1 (hW t) _ _ hU hV (inter_subset_right.trans hc)
        (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ inter_subset_right))
    have meets : ∀ W : Set X, ∀ y ∈ interior W, π y = s →
        ∀ᶠ t in (u : Filter S), (W ∩ π ⁻¹' {t}).Nonempty := fun W y hy hys => by
      have := hus (hys ▸ h.isOpenMap.image_mem_nhds (isOpen_interior.mem_nhds hy))
      filter_upwards [this] with t ht
      obtain ⟨z, hz, hzt⟩ := ht
      exact ⟨z, interior_subset hz, hzt⟩
    let U₀ : Set X := {y | ∃ W ∈ 𝓝 y, (∀ t, IsPreconnected (W ∩ π ⁻¹' {t})) ∧
      ∀ᶠ t in (u : Filter S), W ∩ π ⁻¹' {t} ⊆ U t}
    let V₀ : Set X := {y | ∃ W ∈ 𝓝 y, (∀ t, IsPreconnected (W ∩ π ⁻¹' {t})) ∧
      ∀ᶠ t in (u : Filter S), W ∩ π ⁻¹' {t} ⊆ V t}
    have hsub : ∀ y, π y = s → ∀ W₁ ∈ 𝓝 y, (∀ᶠ t in (u : Filter S), W₁ ∩ π ⁻¹' {t} ⊆ U t) →
        ∀ W₂ ∈ 𝓝 y, ¬ ∀ᶠ t in (u : Filter S), W₂ ∩ π ⁻¹' {t} ⊆ V t := by
      intro y hy W₁ h₁ hU₁ W₂ h₂ hV₂
      obtain ⟨t, ht, h1, h2, z, ⟨hz1, hz2⟩, hzt⟩ :=
        ((Filter.Eventually.and huP) <| hU₁.and <| hV₂.and <|
        meets (W₁ ∩ W₂) y (mem_interior_iff_mem_nhds.2 (inter_mem h₁ h₂)) hy).exists
      exact eq_empty_iff_forall_notMem.1 (hUV t ht).2.2.2.2.2 z ⟨hzt, h1 ⟨hz1, hzt⟩, h2 ⟨hz2, hzt⟩⟩
    have hmem : ∀ y, y ∈ U₀ ∨ y ∈ V₀ := fun y => by
      obtain ⟨W, hW, hWc⟩ := h.slices y
      exact (dich W hWc).imp (fun e => ⟨W, hW, hWc, e⟩) fun e => ⟨W, hW, hWc, e⟩
    have hUo : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun y ⟨W, hW, hWc, e⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hW] with z hz using ⟨W, hz, hWc, e⟩
    have hVo : IsOpen V₀ := isOpen_iff_mem_nhds.2 fun y ⟨W, hW, hWc, e⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hW] with z hz using ⟨W, hz, hWc, e⟩
    have hfib : ∀ y, π y = s → y ∈ U₀ → y ∉ V₀ := fun y hy ⟨W, hW, _, e⟩ ⟨W', hW', _, e'⟩ =>
      hsub y hy W hW e W' hW' e'
    have hxC : ↑(u.map x) ≤ 𝓟 (C ∩ π ⁻¹' N) := by
      rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      filter_upwards [huP, hus hNs] with t ht htN
      obtain ⟨-, -, ⟨hxt, hxU⟩, hG, -⟩ := hUV t ht
      exact ⟨h.subset (hG ⟨hxt, hxU⟩), show π (x t) ∈ N by rwa [hxt]⟩
    obtain ⟨y, -, hy⟩ := (h.compact N hN).ultrafilter_le_nhds (u.map x) hxC
    have hys : π y = s := by
      refine tendsto_nhds_unique ((h.continuous.tendsto y).comp hy) ?_
      refine (tendsto_congr' ?_).2 hus
      filter_upwards [huP] with t ht using (hUV t ht).2.2.1.1
    have hyU : y ∈ U₀ := (hmem y).resolve_right fun ⟨W, hW, _, e⟩ => by
      have hxW : ∀ᶠ t in (u : Filter S), x t ∈ W := hy hW
      obtain ⟨t, h1, h2, ht⟩ := (hxW.and (e.and huP)).exists
      obtain ⟨-, -, ⟨hxt, hxU⟩, -, -, hd⟩ := hUV t ht
      exact eq_empty_iff_forall_notMem.1 hd (x t) ⟨hxt, hxU, h2 ⟨h1, hxt⟩⟩
    have hUG : π ⁻¹' {s} ∩ U₀ ⊆ G := by
      rintro z ⟨hzs, W, hW, -, e⟩
      by_contra hzG
      have hbad := h.bad z (fun hi => hzG (interior_subset hi)) W hW
      rw [show π z = s from hzs] at hbad
      obtain ⟨t, ⟨w, ⟨hwW, hwG⟩, hwt⟩, h2, ht⟩ :=
        ((Filter.Eventually.and (hus hbad) (e.and huP))).exists
      exact hwG ((hUV t ht).2.2.2.1 ⟨hwt, h2 ⟨hwW, hwt⟩⟩)
    exact ⟨U₀, V₀, hUo, hVo, ⟨y, hys, hyU⟩, hUG, fun z _ => hmem z,
      eq_empty_iff_forall_notMem.2 fun z ⟨hzs, hzU, hzV⟩ => hfib z hzs hzU hzV⟩
  · rintro s ⟨U, V, hU, hV, ⟨x, hxs, hxU⟩, hG, hcov, hd⟩
    have hdV : ∀ y, π y = s → y ∈ U → y ∉ V := fun y hy hyU hyV =>
      eq_empty_iff_forall_notMem.1 hd y ⟨hy, hyU, hyV⟩
    have hK : π ⁻¹' {s} ∩ U = π ⁻¹' {s} \ V := by
      ext y
      exact ⟨fun hy => ⟨hy.1, hdV y hy.1 hy.2⟩,
        fun hy => ⟨hy.1, (hcov hy.1).resolve_right hy.2⟩⟩
    have hKint : π ⁻¹' {s} ∩ U ⊆ interior G := by
      rintro y ⟨hys, hyU⟩
      by_contra hy
      obtain ⟨w, ⟨hwU, hwG⟩, hws⟩ :=
        mem_of_mem_nhds (h.bad y hy U (hU.mem_nhds hyU))
      exact hwG (hG ⟨hws.trans hys, hwU⟩)
    have hKcl : IsClosed (π ⁻¹' {s} ∩ U) := hK ▸ (hsingle s).sdiff hV
    have hKc : IsCompact (π ⁻¹' {s} ∩ U) :=
      (h.compact {s} isCompact_singleton).of_isClosed_subset hKcl fun y hy =>
        ⟨h.subset (hG hy), hy.1⟩
    obtain ⟨O, hO, hKO, hOsub⟩ := hKc.exists_isOpen_closure_subset
      ((isOpen_interior.inter hU).mem_nhdsSet.2 fun y hy => ⟨hKint hy, hy.2⟩)
    obtain ⟨N, hN, hNs⟩ := exists_compact_mem_nhds s
    have hfr : IsCompact (frontier O ∩ π ⁻¹' N) :=
      (h.compact N hN).of_isClosed_subset
        (isClosed_frontier.inter (hN.isClosed.preimage h.continuous)) fun y hy =>
          ⟨h.subset (interior_subset (hOsub (frontier_subset_closure hy.1)).1), hy.2⟩
    have hns : s ∉ π '' (frontier O ∩ π ⁻¹' N) := by
      rintro ⟨y, ⟨hy, -⟩, rfl⟩
      rw [hO.frontier_eq] at hy
      exact hy.2 (hKO ⟨rfl, (hOsub hy.1).2⟩)
    filter_upwards [hNs, (hfr.image h.continuous).isClosed.isOpen_compl.mem_nhds hns,
      hxs ▸ h.isOpenMap.image_mem_nhds (hO.mem_nhds (hKO ⟨hxs, hxU⟩))] with t htN ht htO
    obtain ⟨z, hzO, hzt⟩ := htO
    refine ⟨O, (closure O)ᶜ, hO, isClosed_closure.isOpen_compl, ⟨z, hzt, hzO⟩,
      fun y hy => interior_subset (hOsub (subset_closure hy.2)).1, fun y hy => ?_,
      eq_empty_iff_forall_notMem.2 fun y hy => hy.2.2 (subset_closure hy.2.1)⟩
    by_contra hy'
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hy'
    refine ht ⟨y, ⟨?_, by rwa [mem_preimage, show π y = t from hy]⟩, hy⟩
    rw [hO.frontier_eq]
    exact ⟨hy'.2, hy'.1⟩

end Topology

section Curves

variable {r d l : ℕ} {k : Fin d → ℕ}

/-- Near a point of a family of curves a functional that is not zero on the vertical vectors is a
coordinate along the fibres. -/
theorem exists_curveChart (σ : PBordSimplex r 1 d k l) {x : Total r d l} (hx : x ∈ σ.M)
    (ℓ : Ambient r d l →L[ℝ] ℝ) {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace σ.M x)
    (hℓ : ℓ (v.1, v.2, 0) ≠ 0) {P : Set (Ambient r d l)} (hP : P ∈ 𝓝 x.toAmbient) :
    ∃ ε > 0, ∃ S ∈ 𝓝 x.2.2, ∃ W : Set (Ambient r d l), W ⊆ P ∧ W ∈ 𝓝 x.toAmbient ∧
      ∃ γ : ℝ → ExtSimplex l → Total r d l,
        (∀ a s, |a - ℓ x.toAmbient| < ε → s ∈ S →
          γ a s ∈ σ.M ∧ (γ a s).toAmbient ∈ W ∧ ℓ (γ a s).toAmbient = a ∧ (γ a s).2.2 = s) ∧
        (∀ y ∈ σ.M, y.toAmbient ∈ W →
          |ℓ y.toAmbient - ℓ x.toAmbient| < ε ∧ y.2.2 ∈ S ∧ γ (ℓ y.toAmbient) y.2.2 = y) ∧
        ContinuousOn (fun q : ℝ × ExtSimplex l => γ q.1 q.2)
          (Metric.ball (ℓ x.toAmbient) ε ×ˢ S) := by
  obtain ⟨-, c, F, hc, hFeq, -, hT⟩ := σ.submersion x hx
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hFeq
  have hv0 : fderiv ℝ F x.toAmbient ((v.1, v.2, 0) : Ambient r d l) = 0 := by
    simpa using tangentSpace_le_ker hFeq hv
  let D := (fderiv ℝ F x.toAmbient).prod (ℓ.prod (Ambient.simplexChart r d l))
  have hΦ : HasStrictFDerivAt
      (fun e : Ambient r d l => (F e, ℓ e, Ambient.simplexChart r d l e)) D x.toAmbient :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk
      (ℓ.hasStrictFDerivAt.prodMk (Ambient.simplexChart r d l).hasStrictFDerivAt)
  have hDs : Function.Surjective D := by
    rintro ⟨a, t, w⟩
    obtain ⟨e, he⟩ : (a, w) ∈
        ((fderiv ℝ F x.toAmbient).prod (Ambient.simplexChart r d l)).range := by
      rw [range_prod_simplexChart hsurj hT]
      trivial
    refine ⟨e + ((t - ℓ e) / ℓ (v.1, v.2, 0)) • (v.1, v.2, 0), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · show fderiv ℝ F x.toAmbient _ = a
      rw [map_add, map_smul, hv0, smul_zero, add_zero]
      exact congrArg Prod.fst he
    · show ℓ _ = t
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ]
      ring
    · show Ambient.simplexChart r d l _ = w
      have h0 : Ambient.simplexChart r d l ((v.1, v.2, 0) : Ambient r d l) = 0 := by
        funext j
        rfl
      rw [map_add, map_smul, h0, smul_zero, add_zero]
      exact congrArg Prod.snd he
  have hfin : Module.finrank ℝ (Ambient r d l) =
      Module.finrank ℝ ((Fin c → ℝ) × ℝ × (Fin l → ℝ)) := by
    rw [← hc]
    simp
  let D' : Ambient r d l ≃L[ℝ] ((Fin c → ℝ) × ℝ × (Fin l → ℝ)) :=
    (LinearEquiv.ofBijective D.toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hDs,
        hDs⟩).toContinuousLinearEquiv
  have hΦ' : HasStrictFDerivAt
      (fun e : Ambient r d l => (F e, ℓ e, Ambient.simplexChart r d l e))
      (D' : Ambient r d l →L[ℝ] _) x.toAmbient := hΦ
  let e := hΦ'.toOpenPartialHomeomorph _
  have he : ∀ z, e z = (F z, ℓ z, Ambient.simplexChart r d l z) := fun z => rfl
  have hxe : x.toAmbient ∈ e.source := hΦ'.mem_toOpenPartialHomeomorph_source
  have hFx : F x.toAmbient = 0 := ((Set.ext_iff.1 hMU x.toAmbient).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  let O := e.source ∩ U ∩ interior P
  have hO : IsOpen O := (e.open_source.inter hU).inter isOpen_interior
  have hxO : x.toAmbient ∈ O := ⟨⟨hxe, hxU⟩, mem_interior_iff_mem_nhds.2 hP⟩
  have hcs : Continuous fun q : ℝ × ExtSimplex l =>
      ((0 : Fin c → ℝ), q.1, fun j : Fin l => q.2.1 (Fin.castSucc j)) :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)))
  have himg : e '' O ∈ 𝓝 ((0 : Fin c → ℝ), ℓ x.toAmbient, fun j : Fin l =>
      x.2.2.1 (Fin.castSucc j)) := by
    have h1 := (e.isOpen_image_of_subset_source hO fun z hz => hz.1.1).mem_nhds
      (mem_image_of_mem e hxO)
    rwa [show e x.toAmbient = ((0 : Fin c → ℝ), ℓ x.toAmbient, fun j : Fin l =>
      x.2.2.1 (Fin.castSucc j)) from (he _).trans (by rw [hFx]; rfl)] at h1
  obtain ⟨A, hA, S, hS, hAS⟩ := mem_nhds_prod_iff.1 (hcs.continuousAt.preimage_mem_nhds
    (x := (ℓ x.toAmbient, x.2.2)) himg)
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  let W : Set (Ambient r d l) := O ∩ {z | |ℓ z - ℓ x.toAmbient| < ε} ∩
    {z | ∀ q : ExtSimplex l, q.1 = z.2.2 → q ∈ S}
  let γ : ℝ → ExtSimplex l → Total r d l := fun a s =>
    ((e.symm ((0 : Fin c → ℝ), a, fun j : Fin l => s.1 (Fin.castSucc j))).1,
      (e.symm ((0 : Fin c → ℝ), a, fun j : Fin l => s.1 (Fin.castSucc j))).2.1, s)
  have key : ∀ a s, |a - ℓ x.toAmbient| < ε → s ∈ S → γ a s ∈ σ.M ∧
      (γ a s).toAmbient ∈ W ∧ ℓ (γ a s).toAmbient = a ∧
      e.symm ((0 : Fin c → ℝ), a, fun j : Fin l => s.1 (Fin.castSucc j)) = (γ a s).toAmbient := by
    intro a s ha hs
    obtain ⟨z, hz, hez⟩ := hAS (mk_mem_prod (hεA ha) hs)
    have hsymm : e.symm ((0 : Fin c → ℝ), a, fun j : Fin l => s.1 (Fin.castSucc j)) = z := by
      rw [← show e z = ((0 : Fin c → ℝ), a, fun j : Fin l => s.1 (Fin.castSucc j)) from hez]
      exact e.left_inv hz.1.1
    rw [he] at hez
    obtain ⟨y, hy, hyz⟩ : z ∈ Total.toAmbient '' σ.M :=
      ((Set.ext_iff.1 hMU z).2 ⟨congrArg Prod.fst hez, hz.1.2⟩).1
    have hys : y.2.2 = s := ExtSimplex.ext_castSucc fun j =>
      (congrArg (fun q => q.2.2 (Fin.castSucc j)) hyz).trans
        (congrFun (congrArg (fun q => q.2.2) hez) j)
    have hγ : γ a s = y := by
      simp only [γ]
      rw [hsymm, ← hyz, ← hys]
      rfl
    refine ⟨hγ ▸ hy, ?_, ?_, by rw [hsymm, hγ, hyz]⟩
    · rw [hγ, hyz]
      refine ⟨⟨hz, ?_⟩, fun q hq => ?_⟩
      · show |ℓ z - _| < ε
        rwa [show ℓ z = a from congrArg (fun q => q.2.1) hez]
      · rwa [show q = s from
          (Subtype.ext (hq.trans ((congrArg (fun q => q.2.2) hyz).symm))).trans hys]
    · rw [hγ, hyz]
      exact congrArg (fun q => q.2.1) hez
  refine ⟨ε, hε, S, hS, W, fun z hz => interior_subset hz.1.1.2, ?_, γ, fun a s ha hs => ?_,
    fun y hy hyW => ?_, ?_⟩
  · refine inter_mem (inter_mem (hO.mem_nhds hxO) ?_) ?_
    · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
    · obtain ⟨S', hS', hSS'⟩ := mem_nhds_induced (Subtype.val) x.2.2 S |>.1 hS
      filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds hS']
        with z hz q hq
      exact hSS' (show q.1 ∈ S' from hq ▸ hz)
  · obtain ⟨h1, h2, h3, -⟩ := key a s ha hs
    exact ⟨h1, h2, h3, rfl⟩
  · obtain ⟨⟨⟨⟨hys, hyU⟩, -⟩, hlt⟩, hyS⟩ := hyW
    have hs : y.2.2 ∈ S := hyS y.2.2 rfl
    refine ⟨hlt, hs, ?_⟩
    have hFy : F y.toAmbient = 0 := ((Set.ext_iff.1 hMU y.toAmbient).1 ⟨⟨y, hy, rfl⟩, hyU⟩).1
    have : e.symm ((0 : Fin c → ℝ), ℓ y.toAmbient, fun j : Fin l =>
        y.2.2.1 (Fin.castSucc j)) = y.toAmbient := by
      rw [show ((0 : Fin c → ℝ), ℓ y.toAmbient, fun j : Fin l => y.2.2.1 (Fin.castSucc j)) =
        e y.toAmbient from ((he _).trans (by rw [hFy]; rfl)).symm]
      exact e.left_inv hys
    simp only [γ, this]
    rfl
  · have hmaps : MapsTo (fun q : ℝ × ExtSimplex l =>
        ((0 : Fin c → ℝ), q.1, fun j : Fin l => q.2.1 (Fin.castSucc j)))
        (Metric.ball (ℓ x.toAmbient) ε ×ˢ S) e.target := by
      rintro ⟨a, s⟩ ⟨ha, hs⟩
      obtain ⟨z, hz, hez⟩ := hAS (mk_mem_prod (hεA ha) hs)
      exact (show e z = _ from hez) ▸ e.map_source hz.1.1
    have h := e.symm.continuousOn.comp hcs.continuousOn hmaps
    exact h.fst.prodMk (h.snd.fst.prodMk continuous_snd.continuousOn)

end Curves

section Pts

open Bundle

variable {l : ℕ} {k : Fin 1 → ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (p : StableBdryTuple F E 1 1 1 k l)

/-- Extending vectors of `ℝ^r` by zero to sequences is continuous. -/
theorem continuous_extendZero (r : ℕ) : Continuous (extendZero r) := by
  refine continuous_pi fun q => ?_
  unfold extendZero
  split
  · exact continuous_apply _
  · exact continuous_const

/-- The points of a family of curves with coloured boundary. -/
def Pts : Set (TotalInf 1 l) := (fun z => z.1.1) '' p.1.2 0

/-- Their parameters. -/
def ptsParam (y : Pts p) : ExtSimplex l := y.1.2.2

/-- The points between the outer intervals. -/
def midPts : Set (Pts p) :=
  {y | (p.1.1 0).b 0 y.1.2.2 ≤ y.1.2.1 0 ∧ y.1.2.1 0 ≤ (p.1.1 0).a (Fin.last (k 0)) y.1.2.2}

/-- Those of them off the boundary. -/
def innerPts : Set (Pts p) := {y | y ∈ midPts p ∧ y.1.1 0 ≠ 0}

/-- A family with the doubles of the curves: at the boundary a vertical vector leaves the
hyperplane, and one that does so inside an interval keeps the time. -/
theorem exists_family : ∃ (r : ℕ) (σ : PBordSimplex r 1 1 k l), σ.I = p.1.1 ∧
    Pts p = Total.toInf '' {x ∈ σ.M | 0 ≤ extendZero r x.1 0} ∧
    (∀ x ∈ σ.M, extendZero r x.1 0 = 0 → ∃ v ∈ verticalSpace σ.M x, extendZero r v.1 0 ≠ 0) ∧
    ∀ (j : Fin (k 0 + 1)), ∀ x ∈ σ.M, extendZero r x.1 0 = 0 →
      (σ.I 0).a j x.2.2 ≤ x.2.1 0 → x.2.1 0 ≤ (σ.I 0).b j x.2.2 →
        ∃ v ∈ verticalSpace σ.M x, extendZero r v.1 0 ≠ 0 ∧ v.2 0 = 0 := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hσI, hσG⟩ := hr 0
  have htr0 := htr 0
  rw [← hσG] at htr0
  refine ⟨r, σ.toPBordSimplex, hσI.trans hI, ?_, fun x hx h0 => ?_, fun j x hx h0 h1 h2 => ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hG 0, ← hσG] at hz
      obtain ⟨⟨q', rfl⟩, hh⟩ := hz
      exact ⟨q'.1.1, ⟨q'.2.1, hh⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
      refine ⟨z, ?_, hzx⟩
      rw [hG 0, ← hσG]
      exact ⟨hz, show 0 ≤ z.1.1.1 0 by rw [hzx]; exact hx0⟩
  · obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    obtain ⟨_, ⟨q', rfl⟩, hpt, hne⟩ := htr0.1 z hz (by rw [hzx]; exact h0)
    exact ⟨q'.1.2, Total.toInf_injective (hpt.trans hzx) ▸ q'.2.2, hne⟩
  · obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    have hI' : σ.I = p.1.1 := hσI.trans hI
    obtain ⟨_, ⟨q', rfl⟩, hpt, hne, hbox⟩ := htr0.2 0 j z hz (by rw [hzx]; exact h0)
      (by rw [hzx, ← hI']; exact h1) (by rw [hzx, ← hI']; exact h2)
    exact ⟨q'.1.2, Total.toInf_injective (hpt.trans hzx) ▸ q'.2.2, hne, hbox 0 le_rfl⟩

/-- A family of curves with coloured boundary satisfies the hypotheses of the topological
argument. -/
theorem isProductLike_pts : IsProductLike (ptsParam p) (innerPts p) (midPts p) := by
  obtain ⟨r, σ, hI, hP, hwall, hcutwall⟩ := exists_family p
  let back : Pts p → Total r 1 l := fun y => (fun q : Fin r => y.1.1 q, y.1.2)
  have hback : Continuous back := by fun_prop
  have hinf : Continuous (Total.toInf : Total r 1 l → TotalInf 1 l) :=
    ((continuous_extendZero r).comp continuous_fst).prodMk continuous_snd
  have hof : ∀ x : Total r 1 l, x ∈ σ.M → 0 ≤ extendZero r x.1 0 → x.toInf ∈ Pts p :=
    fun x hx h0 => hP ▸ mem_image_of_mem _ ⟨hx, h0⟩
  have hto : ∀ y : Pts p, back y ∈ σ.M ∧ (back y).toInf = y.1 ∧ 0 ≤ y.1.1 0 := by
    intro y
    obtain ⟨x, ⟨hx, hx0⟩, hxy⟩ : y.1 ∈ Total.toInf '' {x ∈ σ.M | 0 ≤ extendZero r x.1 0} :=
      hP.subset y.2
    have e : back y = x := by
      simp only [back, ← hxy]
      exact Prod.ext (funext fun q => by simp [Total.toInf, extendZero]) rfl
    exact ⟨e ▸ hx, e ▸ hxy, hxy ▸ hx0⟩
  -- no point of the boundary lies over an interval
  have hnw : ∀ (j : Fin (k 0 + 1)) (y : Pts p), (p.1.1 0).a j y.1.2.2 ≤ y.1.2.1 0 →
      y.1.2.1 0 ≤ (p.1.1 0).b j y.1.2.2 →
        y.1.1 0 ≠ 0 ∧ ∃ w ∈ verticalSpace σ.M (back y), w.2 0 ≠ 0 := by
    intro j y h1 h2
    obtain ⟨hx, hxy, -⟩ := hto y
    rw [← hI] at h1 h2
    have hcut := σ.cut_submersive 0 j (back y) hx h1 h2
    obtain ⟨-, c, G, -, hG, -, hT⟩ := hcut
    obtain ⟨e, he, hpe⟩ := hT (fun _ => 1, 0) ⟨trivial, Submodule.zero_mem _⟩
    have he2 : e.2.2 = 0 := congrArg Prod.snd hpe
    have he1 : e.2.1 0 = 1 := congrFun (congrArg Prod.fst hpe) ⟨0, le_rfl⟩
    have hw : ((e.1, e.2.1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace σ.M (back y) := by
      show ((e.1, e.2.1, 0) : Ambient r 1 l) ∈ tangentSpace _ _
      rw [tangentSpace_eq_ker hG ⟨_, hx, rfl⟩, ← he2]
      exact he
    refine ⟨fun h0 => ?_, _, hw, show e.2.1 0 ≠ 0 by rw [he1]; exact one_ne_zero⟩
    obtain ⟨v, hv, hv0, hvt⟩ := hcutwall j (back y) hx
      ((congrArg (fun z : TotalInf 1 l => z.1 0) hxy).trans h0) h1 h2
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : verticalSpace σ.M (back y))
      fun h => hv0 (by rw [show v = 0 from congrArg Subtype.val h]; simp [extendZero])).1
        (σ.finrank_verticalSpace hx) ⟨_, hw⟩
    have := congrFun (congrArg (fun z => z.1.2) ha) 0
    simp [hvt, he1] at this
  -- the coordinate along a curve, with the values it takes on the part over the half-space
  have chart : ∀ (y : Pts p) (ℓ : Ambient r 1 l →L[ℝ] ℝ) (v : (Fin r → ℝ) × (Fin 1 → ℝ))
      (A : Set ℝ) (P : Set (Ambient r 1 l)), v ∈ verticalSpace σ.M (back y) →
      ℓ (v.1, v.2, 0) ≠ 0 → P ∈ 𝓝 (back y).toAmbient →
      (∀ x : Total r 1 l, x.toAmbient ∈ P → (0 ≤ extendZero r x.1 0 ↔ ℓ x.toAmbient ∈ A)) →
      ∃ ε > 0, ∃ S ∈ 𝓝 y.1.2.2, ∃ W ∈ 𝓝 y, ∃ γ : ℝ → ExtSimplex l → Pts p,
        ContinuousOn (fun q : ℝ × ExtSimplex l => γ q.1 q.2)
          ((Metric.ball (ℓ (back y).toAmbient) ε ∩ A) ×ˢ S) ∧
        (∀ a ∈ Metric.ball (ℓ (back y).toAmbient) ε ∩ A, ∀ s ∈ S,
          γ a s ∈ W ∧ ptsParam p (γ a s) = s ∧ ℓ (back (γ a s)).toAmbient = a) ∧
        ∀ z ∈ W, ℓ (back z).toAmbient ∈ Metric.ball (ℓ (back y).toAmbient) ε ∩ A ∧
          ptsParam p z ∈ S ∧ γ (ℓ (back z).toAmbient) (ptsParam p z) = z := by
    classical
    intro y ℓ v A P hv hℓ hPn hA
    obtain ⟨ε, hε, S, hS, W, hWP, hW, γ, hγ, hγ', hγc⟩ :=
      exists_curveChart σ (hto y).1 ℓ hv hℓ hPn
    let δ : ℝ → ExtSimplex l → Pts p := fun a s =>
      if h : (γ a s).toInf ∈ Pts p then ⟨_, h⟩ else y
    have hval : ∀ a ∈ Metric.ball (ℓ (back y).toAmbient) ε ∩ A, ∀ s ∈ S,
        (δ a s).1 = (γ a s).toInf ∧ back (δ a s) = γ a s := by
      intro a ha s hs
      obtain ⟨hM, hWa, hla, -⟩ := hγ a s (by simpa [Real.dist_eq] using ha.1) hs
      have h0 : 0 ≤ extendZero r (γ a s).1 0 := (hA _ (hWP hWa)).2 (hla.symm ▸ ha.2)
      have e : (δ a s).1 = (γ a s).toInf := by
        show (dite _ _ _ : Pts p).1 = _
        rw [dif_pos (hof _ hM h0)]
      exact ⟨e, Total.toInf_injective ((hto _).2.1.trans e)⟩
    refine ⟨ε, hε, S, hS, back ⁻¹' (Total.toAmbient ⁻¹' W),
      (Total.continuous_toAmbient.comp hback).continuousAt.preimage_mem_nhds hW, δ, ?_,
      fun a ha s hs => ?_, fun z hz => ?_⟩
    · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      refine (hinf.comp_continuousOn (hγc.mono (prod_mono inter_subset_left subset_rfl))).congr ?_
      exact fun q hq => (hval _ hq.1 _ hq.2).1
    · obtain ⟨hM, hWa, hla, hs'⟩ := hγ a s (by simpa [Real.dist_eq] using ha.1) hs
      obtain ⟨e1, e2⟩ := hval a ha s hs
      refine ⟨?_, ?_, ?_⟩
      · show (back (δ a s)).toAmbient ∈ W
        rwa [e2]
      · show (δ a s).1.2.2 = s
        rw [e1]
        exact hs'
      · rwa [e2]
    · obtain ⟨hM, hz1, hz0⟩ := hto z
      obtain ⟨hlt, hs, hγz⟩ := hγ' _ hM hz
      have ha : ℓ (back z).toAmbient ∈ Metric.ball (ℓ (back y).toAmbient) ε ∩ A :=
        ⟨by simpa [Real.dist_eq] using hlt, (hA _ (hWP hz)).1 (by
          rw [← hz1] at hz0
          exact hz0)⟩
      refine ⟨ha, hs, Subtype.ext ((hval _ ha _ hs).1.trans ?_)⟩
      exact (congrArg Total.toInf hγz).trans hz1
  -- at every point some coordinate serves
  have pick : ∀ y : Pts p, ∃ (ℓ : Ambient r 1 l →L[ℝ] ℝ) (v : (Fin r → ℝ) × (Fin 1 → ℝ))
      (A : Set ℝ) (P : Set (Ambient r 1 l)), v ∈ verticalSpace σ.M (back y) ∧
      ℓ (v.1, v.2, 0) ≠ 0 ∧ P ∈ 𝓝 (back y).toAmbient ∧ A.OrdConnected ∧
      (∀ x : Total r 1 l, x.toAmbient ∈ P → (0 ≤ extendZero r x.1 0 ↔ ℓ x.toAmbient ∈ A)) ∧
      (y.1.1 0 = 0 → ∀ x : Total r 1 l, ℓ x.toAmbient = extendZero r x.1 0) := by
    intro y
    obtain ⟨hx, hxy, hy0⟩ := hto y
    have hzero : ∀ x : Total r 1 l, extendZero r x.1 0 =
        if h : 0 < r then x.1 ⟨0, h⟩ else 0 := fun x => rfl
    rcases hy0.eq_or_lt with h0 | h0
    · obtain ⟨v, hv, hvne⟩ := hwall _ hx
        ((congrArg (fun z : TotalInf 1 l => z.1 0) hxy).trans h0.symm)
      have hr : 0 < r := by
        by_contra hr
        simp [extendZero, hr] at hvne
      refine ⟨(ContinuousLinearMap.proj (⟨0, hr⟩ : Fin r)).comp (ContinuousLinearMap.fst ℝ _ _),
        v, Ici 0, univ, hv, ?_, univ_mem, ordConnected_Ici, fun x _ => ?_, fun _ x => ?_⟩
      · simpa [extendZero, hr] using hvne
      · simp [extendZero, hr, Total.toAmbient]
      · simp [extendZero, hr, Total.toAmbient]
    · have hr : 0 < r := by
        by_contra hr
        rw [← hxy] at h0
        simp [Total.toInf, extendZero, hr] at h0
      obtain ⟨v, hv, hvne⟩ := (verticalSpace σ.M (back y)).exists_mem_ne_zero_of_ne_bot fun h => by
        have := σ.finrank_verticalSpace hx
        rw [h, finrank_bot] at this
        exact absurd this zero_ne_one
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Ambient r 1 l →L[ℝ] ℝ, ℓ (v.1, v.2, 0) ≠ 0 := by
        by_contra hne
        simp only [not_exists, not_not] at hne
        refine hvne (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · simpa using hne ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
        · simpa using hne ((ContinuousLinearMap.proj i).comp
            ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      refine ⟨ℓ, v, univ, {e | 0 < e.1 ⟨0, hr⟩}, hv, hℓ,
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_, ordConnected_univ,
        fun x hP' => iff_of_true ?_ trivial, fun h => absurd h h0.ne'⟩
      · rw [← hxy] at h0
        simpa [Total.toInf, extendZero, hr, Total.toAmbient] using h0
      · rw [hzero, dif_pos hr]
        exact (show (0 : ℝ) < x.1 ⟨0, hr⟩ from hP').le
  refine ⟨by unfold ptsParam; fun_prop, fun y hy => hy.1, ?_, fun N hN => ?_, ?_,
    fun y hy U hU => ?_,
    fun y => ?_⟩
  · exact (isClosed_le (((p.1.1 0).continuous_b 0).comp (by fun_prop)) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (((p.1.1 0).continuous_a _).comp (by fun_prop)))
  · have hb := ((p.1.1 0).continuous_b 0)
    have ha := ((p.1.1 0).continuous_a (Fin.last (k 0)))
    obtain ⟨m, hm⟩ := (hN.image hb).bddBelow
    obtain ⟨M, hM⟩ := (hN.image ha).bddAbove
    let K : Set ((Fin 1 → ℝ) × ExtSimplex l) := {q | q.2 ∈ N ∧ (p.1.1 0).b 0 q.2 ≤ q.1 0 ∧
      q.1 0 ≤ (p.1.1 0).a (Fin.last (k 0)) q.2}
    have hK : IsCompact K := by
      refine ((isCompact_univ_pi fun _ : Fin 1 => isCompact_Icc (a := m) (b := M)).prod hN)
        |>.of_isClosed_subset ?_ fun q hq => ⟨fun i _ => ?_, hq.1⟩
      · exact (hN.isClosed.preimage continuous_snd).inter
          ((isClosed_le (hb.comp continuous_snd) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (ha.comp continuous_snd)))
      · rw [Fin.fin_one_eq_zero i]
        exact ⟨(hm (mem_image_of_mem _ hq.1)).trans hq.2.1,
          hq.2.2.trans (hM (mem_image_of_mem _ hq.1))⟩
    have hKbox : K ⊆ boxFamily σ.I := fun q hq i => by
      rw [Fin.fin_one_eq_zero i, hI]
      exact ⟨((p.1.1 0).a_mono 0 0 le_rfl q.2).trans_lt
          (((p.1.1 0).lt 0 q.2).trans_le hq.2.1),
        hq.2.2.trans_lt ((p.1.1 0).lt _ q.2)⟩
    have hc : IsCompact (σ.M ∩ Prod.snd ⁻¹' K ∩ {x | 0 ≤ extendZero r x.1 0}) :=
      (σ.proper K hKbox hK).inter_right (isClosed_le continuous_const
        ((continuous_apply 0).comp ((continuous_extendZero r).comp continuous_fst)))
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hc.image hinf using 1
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      obtain ⟨hM', hy1, hy0⟩ := hto y
      exact ⟨back y, ⟨⟨hM', hys, hy⟩, by rw [← hy1] at hy0; exact hy0⟩, hy1⟩
    · rintro ⟨x, ⟨⟨hx, hxs, hxt⟩, hx0⟩, rfl⟩
      exact ⟨⟨x.toInf, hof x hx hx0⟩, ⟨hxt, hxs⟩, rfl⟩
  · rw [isOpenMap_iff_nhds_le]
    intro y U hU
    obtain ⟨ℓ, v, A, P, hv, hℓ, hPn, -, hA, -⟩ := pick y
    obtain ⟨ε, hε, S, hS, W, hW, γ, hγc, hγ, hγ'⟩ := chart y ℓ v A P hv hℓ hPn hA
    obtain ⟨ha, hs, hy⟩ := hγ' y (mem_of_mem_nhds hW)
    have hcy : Tendsto (fun s => γ (ℓ (back y).toAmbient) s) (𝓝 y.1.2.2) (𝓝 y) := by
      have h := ((hγc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨ha, hs⟩).continuousAt hS).tendsto
      exact (congrArg 𝓝 hy) ▸ h
    filter_upwards [hS, hcy (show ptsParam p ⁻¹' U ∈ 𝓝 y from hU)] with s hs' hsU
    exact (hγ _ ha s hs').2.1 ▸ hsU
  · obtain ⟨hyM, hy1, hy0'⟩ := hto y
    by_cases h0 : y.1.1 0 = 0
    · obtain ⟨ℓ, v, A, P, hv, hℓ, hPn, -, hA, hℓ0⟩ := pick y
      obtain ⟨ε, hε, S, hS, W, hW, γ, hγc, hγ, hγ'⟩ := chart y ℓ v A P hv hℓ hPn hA
      obtain ⟨ha, hs, hy'⟩ := hγ' y (mem_of_mem_nhds hW)
      have hcy : Tendsto (fun s => γ (ℓ (back y).toAmbient) s) (𝓝 y.1.2.2) (𝓝 y) := by
        have h := ((hγc.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨ha, hs⟩).continuousAt hS).tendsto
        exact (congrArg 𝓝 hy') ▸ h
      filter_upwards [hS, hcy hU] with s hs' hsU
      refine ⟨_, ⟨hsU, fun hin => hin.2 ?_⟩, (hγ _ ha s hs').2.1⟩
      obtain ⟨-, h1, -⟩ := hto (γ (ℓ (back y).toAmbient) s)
      rw [← h1]
      show extendZero r _ 0 = 0
      rw [← hℓ0 h0, (hγ _ ha s hs').2.2, hℓ0 h0]
      exact (congrArg (fun z : TotalInf 1 l => z.1 0) hy1).trans h0
    · have hpos : 0 < y.1.1 0 := lt_of_le_of_ne hy0' (Ne.symm h0)
      have hr : 0 < r := by
        by_contra hr
        rw [← hy1] at hpos
        simp [Total.toInf, extendZero, hr] at hpos
      have hbox : y.1.2 ∈ boxFamily p.1.1 := by
        rw [← hI, ← hy1]
        exact σ.subset_box _ hyM
      have hend : y.1.2.1 0 ≤ (p.1.1 0).b 0 y.1.2.2 ∨
          (p.1.1 0).a (Fin.last (k 0)) y.1.2.2 ≤ y.1.2.1 0 := by
        by_contra hne
        simp only [not_or, not_le] at hne
        let O : Set (Pts p) := {z | ((p.1.1 0).b 0 z.1.2.2 < z.1.2.1 0 ∧
          z.1.2.1 0 < (p.1.1 0).a (Fin.last (k 0)) z.1.2.2) ∧ 0 < z.1.1 0}
        have hs : Continuous fun z : Pts p => z.1.2.2 := by fun_prop
        have ht : Continuous fun z : Pts p => z.1.2.1 0 := by fun_prop
        have hO : IsOpen O :=
          ((isOpen_lt (((p.1.1 0).continuous_b 0).comp hs) ht).inter
            (isOpen_lt ht (((p.1.1 0).continuous_a _).comp hs))).inter
            (isOpen_lt continuous_const
              (show Continuous fun z : Pts p => z.1.1 0 by fun_prop))
        have hsub : O ⊆ innerPts p := fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.ne'⟩
        exact hy (interior_maximal hsub hO ⟨hne, hpos⟩)
      let ℓ : Ambient r 1 l →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      have hP' : {e : Ambient r 1 l | 0 < e.1 ⟨0, hr⟩} ∈ 𝓝 (back y).toAmbient := by
        refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
        rw [← hy1] at hpos
        simpa [Total.toInf, extendZero, hr, Total.toAmbient] using hpos
      obtain ⟨w, hw, hwt⟩ : ∃ w ∈ verticalSpace σ.M (back y), w.2 0 ≠ 0 := by
        rcases hend with h | h
        · exact (hnw 0 y (hbox 0).1.le h).2
        · exact (hnw _ y h (hbox 0).2.le).2
      obtain ⟨ε, hε, S, hS, W, hW, γ, hγc, hγ, hγ'⟩ := chart y ℓ w univ _ hw hwt hP' fun x hx =>
        iff_of_true (by simpa [extendZero, hr] using (show (0 : ℝ) < x.1 ⟨0, hr⟩ from hx).le)
          trivial
      obtain ⟨ha, hs, hy'⟩ := hγ' y (mem_of_mem_nhds hW)
      have hc : ContinuousAt (fun q : ℝ × ExtSimplex l => γ q.1 q.2)
          (y.1.2.1 0, y.1.2.2) := by
        refine hγc.continuousAt (prod_mem_nhds ?_ hS)
        rw [inter_univ]
        exact Metric.ball_mem_nhds _ hε
      have hO := hc.preimage_mem_nhds (x := (y.1.2.1 0, y.1.2.2))
        ((congrArg 𝓝 (show γ (y.1.2.1 0) y.1.2.2 = y from hy')) ▸
          (interior_mem_nhds.2 hU))
      obtain ⟨B, hB, T, hT, hBT⟩ := mem_nhds_prod_iff.1 hO
      obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 (inter_mem hB (Metric.ball_mem_nhds _ hε))
      have hout : ∀ a ∈ Metric.ball (y.1.2.1 0) δ, ∀ᶠ s in 𝓝 y.1.2.2,
          (a < (p.1.1 0).b 0 s ∨ (p.1.1 0).a (Fin.last (k 0)) s < a) →
            s ∈ ptsParam p '' (U \ innerPts p) := fun a ha' => by
        filter_upwards [hS, hT] with s hs' hsT hsa
        obtain ⟨h1, h2, h3⟩ := hγ a ⟨(hδB ha').2, trivial⟩ s hs'
        refine ⟨_, ⟨interior_subset (hBT (mk_mem_prod (hδB ha').1 hsT)), fun hin => ?_⟩, h2⟩
        have hta : (γ a s).1.2.1 0 = a := h3
        rcases hsa with hs'' | hs''
        · have := hin.1.1
          rw [hta, show (γ a s).1.2.2 = s from h2] at this
          exact absurd this (not_le.2 hs'')
        · have := hin.1.2
          rw [hta, show (γ a s).1.2.2 = s from h2] at this
          exact absurd this (not_le.2 hs'')
      rcases hend with h | h
      · filter_upwards [hout (y.1.2.1 0 - δ / 2) (by
          rw [Metric.mem_ball, Real.dist_eq]
          rw [abs_lt]
          constructor <;> linarith),
          (isOpen_lt continuous_const ((p.1.1 0).continuous_b 0)).mem_nhds
            (show y.1.2.1 0 - δ / 2 < (p.1.1 0).b 0 y.1.2.2 by linarith)] with s h1 h2 using
              h1 (Or.inl h2)
      · filter_upwards [hout (y.1.2.1 0 + δ / 2) (by
          rw [Metric.mem_ball, Real.dist_eq]
          rw [abs_lt]
          constructor <;> linarith),
          (isOpen_lt ((p.1.1 0).continuous_a (Fin.last (k 0))) continuous_const).mem_nhds
            (show (p.1.1 0).a (Fin.last (k 0)) y.1.2.2 < y.1.2.1 0 + δ / 2 by linarith)] with s h1
              h2 using h1 (Or.inr h2)
  · obtain ⟨ℓ, v, A, P, hv, hℓ, hPn, hAc, hA, -⟩ := pick y
    obtain ⟨ε, hε, S, hS, W, hW, γ, hγc, hγ, hγ'⟩ := chart y ℓ v A P hv hℓ hPn hA
    refine ⟨W, hW, fun s => ?_⟩
    by_cases hs : s ∈ S
    · rw [show W ∩ ptsParam p ⁻¹' {s} =
        (fun a => γ a s) '' (Metric.ball (ℓ (back y).toAmbient) ε ∩ A) from ?_]
      · refine IsPreconnected.image ?_ _ ?_
        · rw [Real.ball_eq_Ioo]
          exact (ordConnected_Ioo.inter hAc).isPreconnected
        · exact hγc.comp (continuous_id.prodMk continuous_const).continuousOn fun a ha => ⟨ha, hs⟩
      · ext z
        constructor
        · rintro ⟨hz, rfl⟩
          exact ⟨_, (hγ' z hz).1, (hγ' z hz).2.2⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨(hγ a ha s hs).1, (hγ a ha s hs).2.1⟩
    · rw [eq_empty_iff_forall_notMem.2 fun z (hz : z ∈ W ∩ ptsParam p ⁻¹' {s}) =>
        hs (show s ∈ S from hz.2 ▸ (hγ' z hz.1).2.1)]
      exact isPreconnected_empty

/-- Having a closed part between the intervals and off the boundary is read in the member over a
vertex. -/
theorem hasClosedPart_spatial (f : Fin 1 → Fin (l + 1)) :
    HasClosedPart (ptsParam (p.spatial f)) (innerPts (p.spatial f)) (ExtSimplex.vertex 0) ↔
      HasClosedPart (ptsParam p) (innerPts p) (ExtSimplex.map f (ExtSimplex.vertex 0)) := by
  let q := p.spatial f
  let s₁ := ExtSimplex.map f (ExtSimplex.vertex 0)
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun s => Subsingleton.elim _ _
  let g : Pts q → Pts p := fun y => ⟨(y.1.1, y.1.2.1, ExtSimplex.map f y.1.2.2), by
    obtain ⟨z, hz, hzy⟩ := y.2
    refine ⟨GraphInf.map f z, hz, ?_⟩
    rw [← hzy]
    rfl⟩
  let h : Pts p → TotalInf 1 0 := fun y => (y.1.1, y.1.2.1, ExtSimplex.vertex 0)
  have hg : Continuous g := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      ((ExtSimplex.continuous_map f).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _
  have hh : Continuous h := by fun_prop
  have hmem : ∀ y : Pts p, ptsParam p y = s₁ → h y ∈ Pts q := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := y.2
    refine ⟨(((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0), z.1.2), z.2), ?_, ?_⟩
    · show GraphInf.map f _ ∈ p.1.2 0
      rw [show GraphInf.map f (((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0), z.1.2), z.2) = z from
        Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl
          (hy.symm.trans (congrArg (fun u : TotalInf 1 l => u.2.2) hzy.symm)))) rfl) rfl]
      exact hz
    · show ((z.1.1.1, z.1.1.2.1, ExtSimplex.vertex 0) : TotalInf 1 0) = h y
      simp only [h, ← hzy]
  have hgs : ∀ y : Pts q, ptsParam p (g y) = s₁ := fun y =>
    congrArg (ExtSimplex.map f) (hs _)
  have hgh : ∀ (y : Pts p) (hy : ptsParam p y = s₁), g ⟨h y, hmem y hy⟩ = y := fun y hy =>
    Subtype.ext (Prod.ext rfl (Prod.ext rfl hy.symm))
  have hgI : ∀ y : Pts q, g y ∈ innerPts p ↔ y ∈ innerPts q := fun y => Iff.rfl
  constructor
  · rintro ⟨U, V, hU, hV, ⟨x, -, hxU⟩, hG, hcov, hd⟩
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    refine ⟨h ⁻¹' U', h ⁻¹' V', hU'.preimage hh, hV'.preimage hh, ⟨g x, hgs x, ?_⟩, ?_, ?_, ?_⟩
    · show h (g x) ∈ U'
      rw [show h (g x) = x.1 from Prod.ext rfl (Prod.ext rfl (hs _).symm)]
      exact hxU
    · rintro y ⟨hy, hyU⟩
      rw [← hgh y hy, hgI]
      exact hG ⟨hs _, hyU⟩
    · exact fun y hy => hcov (show (⟨h y, hmem y hy⟩ : Pts q) ∈ _ from hs _)
    · exact eq_empty_iff_forall_notMem.2 fun y hy =>
        eq_empty_iff_forall_notMem.1 hd ⟨h y, hmem y hy.1⟩ ⟨hs _, hy.2⟩
  · rintro ⟨U, V, hU, hV, ⟨x, hxs, hxU⟩, hG, hcov, hd⟩
    refine ⟨g ⁻¹' U, g ⁻¹' V, hU.preimage hg, hV.preimage hg, ⟨⟨h x, hmem x hxs⟩, hs _, ?_⟩,
      fun y hy => (hgI y).1 (hG ⟨hgs y, hy.2⟩), fun y _ => hcov (hgs y),
      eq_empty_iff_forall_notMem.2 fun y hy =>
        eq_empty_iff_forall_notMem.1 hd (g y) ⟨hgs y, hy.2⟩⟩
    show g _ ∈ U
    rwa [hgh x hxs]

/-- Having a closed part is the same at two vertices of a family. -/
theorem hasClosedPart_spatial_iff (f f' : Fin 1 → Fin (l + 1)) :
    HasClosedPart (ptsParam (p.spatial f)) (innerPts (p.spatial f)) (ExtSimplex.vertex 0) ↔
      HasClosedPart (ptsParam (p.spatial f')) (innerPts (p.spatial f'))
        (ExtSimplex.vertex 0) := by
  rw [hasClosedPart_spatial, hasClosedPart_spatial]
  have := ExtSimplex.preconnectedSpace l
  have : LocallyCompactSpace (ExtSimplex l) := (isClosed_eq
    (show Continuous fun x : Fin (l + 1) → ℝ => ∑ i, x i by fun_prop)
      continuous_const).locallyCompactSpace
  rcases isClopen_iff.1 (isProductLike_pts p).isClopen with h | h <;>
    exact iff_of_eq (by
      have h' := fun s => Set.ext_iff.1 h s
      simp only [mem_ofPred_eq, mem_univ, mem_empty_iff_false, iff_false, iff_true] at h'
      simp [h'])

end Pts

end CobordismSingularities.Test
