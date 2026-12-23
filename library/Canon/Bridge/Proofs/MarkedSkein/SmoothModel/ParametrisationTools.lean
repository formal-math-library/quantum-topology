/-
Curves which run along straight lines in charts, for the smooth models of marked surfaces.
-/
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Canon.Lemmas.Manifold.BoundaryLevelSet

/-!
# Curves along straight lines in charts

A curve which, in some chart of a marked surface, runs along a straight line with a smooth regular
coordinate is smooth and regular; two such descriptions of a curve near an interior point differ
by a smooth change of coordinate.

## Main results

* `Canon.MarkedSurface.regular_of_chart`: the regularity.
* `Canon.MarkedSurface.exists_transition`: the change of coordinate.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.MarkedSurface

variable {T : Canon.MarkedSurface}

/-- The derivative at a point of the change from a chart to the preferred chart at the point. -/
def coordDiff (c : OpenPartialHomeomorph T.carrier (EuclideanHalfSpace 2)) (q : T.carrier) :
    (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  fderivWithin ℝ ((𝓡∂ 2).extendCoordChange c (chartAt (EuclideanHalfSpace 2) q)) (range (𝓡∂ 2))
    (c.extend (𝓡∂ 2) q)

variable {c c' : OpenPartialHomeomorph T.carrier (EuclideanHalfSpace 2)} {q : T.carrier}

/-- A change of charts within the half-plane: differentiability and invertible derivative. -/
lemma hasFDerivWithinAt_coordChange (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier)
    (hc' : c' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier) (hq : q ∈ c.source)
    (hq' : q ∈ c'.source) :
    HasFDerivWithinAt ((𝓡∂ 2).extendCoordChange c c')
        (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange c c') (range (𝓡∂ 2)) (c.extend (𝓡∂ 2) q))
        (range (𝓡∂ 2)) (c.extend (𝓡∂ 2) q) ∧
      Function.Bijective
        (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange c c') (range (𝓡∂ 2)) (c.extend (𝓡∂ 2) q)) := by
  have hz : c.extend (𝓡∂ 2) q ∈ ((𝓡∂ 2).extendCoordChange c c').source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hq, hq'⟩
  have hd := ((𝓡∂ 2).contDiffWithinAt_extendCoordChange hc hc' hz).differentiableWithinAt (by simp)
  refine ⟨hd.hasFDerivWithinAt, ?_⟩
  have hnb := (𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin hz
  have h := ((𝓡∂ 2).isInvertible_fderivWithin_extendCoordChange (by simp) hc hc' hz).bijective
  have hsub : ((𝓡∂ 2).extendCoordChange c c').source ⊆ range (𝓡∂ 2) := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact image_subset_iff.2 fun y _ => ⟨c y, rfl⟩
  rwa [← fderivWithin_of_mem_nhdsWithin hnb ((𝓡∂ 2).uniqueDiffOn _ ⟨_, rfl⟩) (hd.mono hsub)] at h

/-- If a point is on the boundary line in one chart it is in every chart, and the changes of
charts keep the directions of that line. -/
lemma coordChange_boundary (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier)
    (hc' : c' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier) (hq : q ∈ c.source)
    (hq' : q ∈ c'.source) (h0 : c'.extend (𝓡∂ 2) q 0 = 0) :
    c.extend (𝓡∂ 2) q 0 = 0 ∧ ∀ d : (EuclideanSpace ℝ (Fin 2)),
      (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange c c') (range (𝓡∂ 2)) (c.extend (𝓡∂ 2) q) d 0 = 0 ↔
        d 0 = 0) := by
  set φ := (𝓡∂ 2).extendCoordChange c c'
  set z := c.extend (𝓡∂ 2) q
  set A := fderivWithin ℝ φ (range (𝓡∂ 2)) z
  obtain ⟨hd, hA⟩ := hasFDerivWithinAt_coordChange hc hc' hq hq'
  have hzr : 0 ≤ z 0 := by
    have h : z ∈ range (𝓡∂ 2) := ⟨c q, rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hφz : φ z = c'.extend (𝓡∂ 2) q := congrArg (c'.extend (𝓡∂ 2))
    ((c.extend (𝓡∂ 2)).left_inv (by rwa [c.extend_source]))
  have hkill : ∀ d : (EuclideanSpace ℝ (Fin 2)), (∀ᶠ x : ℝ in 𝓝 0, z + x • d ∈ range (𝓡∂ 2)) → A d 0
      = 0 := by
    intro d hdr
    have hline : HasDerivAt (fun x : ℝ => z + x • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have h1 : HasDerivAt (fun x : ℝ => φ (z + x • d)) (A d) 0 :=
      ((hd.comp_hasDerivWithinAt_of_eq 0
        (s := {x : ℝ | z + x • d ∈ range (𝓡∂ 2)}) hline.hasDerivWithinAt (fun x hx => hx)
          (by simp [z])).hasDerivAt hdr)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 h1
    refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun x => ?_) h2
    show φ (z + (0 : ℝ) • d) 0 ≤ φ (z + x • d) 0
    simp only [zero_smul, add_zero, hφz, h0]
    have h3 : φ (z + x • d) ∈ range (𝓡∂ 2) := ⟨_, rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at h3
    exact h3
  have hne : ¬ ∀ d : (EuclideanSpace ℝ (Fin 2)), A d 0 = 0 := fun h => by
    obtain ⟨d, hd⟩ := hA.2 (EuclideanSpace.single 0 1)
    have h1 := h d
    rw [hd] at h1
    simp at h1
  have hz0 : z 0 = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => hne fun d => hkill d ?_) hzr
    have hc0 : Continuous fun x : ℝ => (z + x • d) 0 := by fun_prop
    filter_upwards [(hc0.tendsto 0).eventually
      (Ioi_mem_nhds (show 0 < (z + (0 : ℝ) • d) 0 by simpa using hpos))] with x hx
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt hx
  refine ⟨hz0, fun d => ⟨fun hAd => ?_, fun hd0 => hkill d (Eventually.of_forall fun x => ?_)⟩⟩
  · by_contra hd0
    refine hne fun d' => ?_
    have h1 : A (d' - (d' 0 / d 0) • d) 0 = 0 := hkill _ (Eventually.of_forall fun x => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (z + x • (d' - (d' 0 / d 0) • d)) 0
      simp [hz0, div_mul_cancel₀ _ hd0])
    rw [map_sub, map_smul] at h1
    simpa [hAd] using h1
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (z + x • d) 0
    simp [hz0, hd0]

/-- A point is on the boundary exactly if some chart of the maximal atlas puts it on the boundary
line. -/
lemma extend_apply_zero_eq_zero_iff (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier)
    (hq : q ∈ c.source) : c.extend (𝓡∂ 2) q 0 = 0 ↔ (𝓡∂ 2).IsBoundaryPoint q := by
  have hch : chartAt (EuclideanHalfSpace 2) q ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier :=
    IsManifold.chart_mem_maximalAtlas q
  rw [Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := q)
    (mem_chart_source _ q)]
  exact ⟨fun h => (coordChange_boundary hch hc (mem_chart_source _ q) hq h).1,
    fun h => (coordChange_boundary hc hch hq (mem_chart_source _ q) h).1⟩

/-- **A curve along a straight line in a chart with a regular coordinate is smooth and regular.** -/
lemma regular_of_chart (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier) {b : Bool}
    {γ : ℝ → T.carrier} {x : ℝ} (hx : x ∈ paramDomain b) {p w : (EuclideanSpace ℝ (Fin 2))} {ψ : ℝ →
        ℝ}
    (hψ : ContDiffAt ℝ ∞ ψ x) (hψ' : deriv ψ x ≠ 0) (hw : w ≠ 0)
    (hev : ∀ᶠ y in 𝓝[paramDomain b] x,
      γ y ∈ c.source ∧ c.extend (𝓡∂ 2) (γ y) = p + ψ y • w) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (paramDomain b) x ∧
      curveVelocityWithin T b γ x = deriv ψ x • coordDiff c (γ x) w ∧
      curveVelocityWithin T b γ x ≠ 0 ∧
      ((𝓡∂ 2).IsBoundaryPoint (γ x) → w 0 ≠ 0 → curveVelocityWithin T b γ x 0 ≠ 0) := by
  obtain ⟨hxs, hxe⟩ := hev.self_of_nhdsWithin hx
  set ℓ : ℝ → (EuclideanSpace ℝ (Fin 2)) := fun y => p + ψ y • w with hℓ
  have hℓs : ContDiffAt ℝ ∞ ℓ x := contDiffAt_const.add (hψ.smul contDiffAt_const)
  have hγ : ∀ᶠ y in 𝓝[paramDomain b] x, γ y = (c.extend (𝓡∂ 2)).symm (ℓ y) :=
    hev.mono fun y hy => by
      show γ y = (c.extend (𝓡∂ 2)).symm (p + ψ y • w)
      rw [← hy.2, (c.extend (𝓡∂ 2)).left_inv (by rw [c.extend_source]; exact hy.1)]
  have hmaps : ∀ᶠ y in 𝓝[paramDomain b] x, ℓ y ∈ (𝓡∂ 2) '' c.target :=
    hev.mono fun y hy => by
      show p + ψ y • w ∈ (𝓡∂ 2) '' c.target
      rw [← hy.2]
      exact ⟨c (γ y), c.map_source hy.1, rfl⟩
  have hsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (paramDomain b) x := by
    exact ((((contMDiffOn_extend_symm hc (ℓ x) (hmaps.self_of_nhdsWithin hx)).comp' x
      hℓs.contMDiffAt.contMDiffWithinAt).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hmaps))).congr_of_eventuallyEq hγ
          (hγ.self_of_nhdsWithin hx)
  set q := γ x with hq
  set c₀ := chartAt (EuclideanHalfSpace 2) q
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier := IsManifold.chart_mem_maximalAtlas q
  obtain ⟨hd, hA⟩ := hasFDerivWithinAt_coordChange hc hc₀ hxs (mem_chart_source _ q)
  have hℓd : HasDerivWithinAt ℓ (deriv ψ x • w) (paramDomain b) x :=
    (((hψ.differentiableAt (by simp)).hasDerivAt.smul_const w).const_add p).hasDerivWithinAt
  have hvel : curveVelocityWithin T b γ x = deriv ψ x • coordDiff c q w := by
    rw [coordDiff, ← map_smul]
    refine curveVelocityWithin_eq hx hsm.continuousWithinAt ?_
    set V := {y | ℓ y ∈ range (𝓡∂ 2)}
    have hV : V ∈ 𝓝[paramDomain b] x :=
      hmaps.mono fun y hy => image_subset_range _ _ hy
    have h := hd.comp_hasDerivWithinAt_of_eq x
      (hℓd.mono (inter_subset_left : paramDomain b ∩ V ⊆ _)) (fun y hy => hy.2) hxe
    rw [hasDerivWithinAt_inter' hV] at h
    refine h.congr_of_eventuallyEq (hev.mono fun y hy => ?_) ?_
    · show extChartAt (𝓡∂ 2) q (γ y) = c₀.extend (𝓡∂ 2) ((c.extend (𝓡∂ 2)).symm (ℓ y))
      simp only [hℓ]
      rw [← hy.2, (c.extend (𝓡∂ 2)).left_inv (by rw [c.extend_source]; exact hy.1)]
      rfl
    · show extChartAt (𝓡∂ 2) q (γ x) = c₀.extend (𝓡∂ 2) ((c.extend (𝓡∂ 2)).symm (ℓ x))
      simp only [hℓ]
      rw [← hxe, (c.extend (𝓡∂ 2)).left_inv (by rw [c.extend_source]; exact hxs)]
      rfl
  refine ⟨hsm, hvel, fun h => ?_, fun hb hw0 h => ?_⟩
  · rw [hvel, smul_eq_zero] at h
    exact hw (hA.1 ((h.resolve_left hψ').trans (map_zero _).symm))
  · have h0 : c₀.extend (𝓡∂ 2) q 0 = 0 :=
      (extend_apply_zero_eq_zero_iff hc₀ (mem_chart_source _ q)).2 hb
    rw [hvel, PiLp.smul_apply, smul_eq_mul, mul_eq_zero] at h
    exact hw0 (((coordChange_boundary hc hc₀ hxs (mem_chart_source _ q) h0).2 w).1
      (h.resolve_left hψ'))

/-- **Two straight coordinates of a curve near an interior point differ smoothly.** -/
lemma exists_transition (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier)
    (hc' : c' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier) {γ : ℝ → T.carrier} {s : ℝ}
    (hint : (𝓡∂ 2).IsInteriorPoint (γ s)) {p p' w w' : (EuclideanSpace ℝ (Fin 2))} {r r' : ℝ → ℝ}
        (hw' : w' ≠ 0)
    (hev : ∀ᶠ u in 𝓝 s, γ u ∈ c.source ∧ c.extend (𝓡∂ 2) (γ u) = p + r u • w)
    (hev' : ∀ᶠ u in 𝓝 s, γ u ∈ c'.source ∧ c'.extend (𝓡∂ 2) (γ u) = p' + r' u • w') :
    ∃ φ : ℝ → ℝ, ContDiffAt ℝ ∞ φ (r s) ∧ ∀ᶠ u in 𝓝 s, r' u = φ (r u) := by
  set ch := (𝓡∂ 2).extendCoordChange c c'
  refine ⟨fun x => ⟪ch (p + x • w) - p', w'⟫ / ⟪w', w'⟫, ?_, ?_⟩
  · obtain ⟨hs, hse⟩ := hev.self_of_nhds
    have hpos : 0 < (p + r s • w) 0 := by
      rw [← hse]
      have hnn : c.extend (𝓡∂ 2) (γ s) ∈ range (𝓡∂ 2) := ⟨c (γ s), rfl⟩
      rw [range_modelWithCornersEuclideanHalfSpace] at hnn
      exact lt_of_le_of_ne hnn fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
        ((extend_apply_zero_eq_zero_iff hc hs).1 h.symm)
    have hrange : range (𝓡∂ 2) ∈ 𝓝 (p + r s • w) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact mem_of_superset ((isOpen_lt continuous_const (f := fun _ => (0 : ℝ))
        (g := fun y : (EuclideanSpace ℝ (Fin 2)) => y 0) (by fun_prop)).mem_nhds hpos)
        fun y (hy : 0 < y 0) => hy.le
    have hch : ContDiffAt ℝ ∞ ch (p + r s • w) := by
      refine ((𝓡∂ 2).contDiffWithinAt_extendCoordChange hc hc' ?_).contDiffAt hrange
      rw [← OpenPartialHomeomorph.extend_image_source_inter, ← hse]
      exact mem_image_of_mem _ ⟨hs, hev'.self_of_nhds.1⟩
    exact ((((hch.comp (r s) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).sub
      contDiffAt_const).inner ℝ contDiffAt_const).div_const _)
  · filter_upwards [hev, hev'] with u hu hu'
    have h1 : ch (p + r u • w) = c'.extend (𝓡∂ 2) (γ u) := by
      rw [← hu.2]
      exact congrArg (c'.extend (𝓡∂ 2))
        ((c.extend (𝓡∂ 2)).left_inv (by rw [c.extend_source]; exact hu.1))
    simp only [h1, hu'.2, add_sub_cancel_left, real_inner_smul_left]
    rw [mul_div_assoc, div_self (inner_self_ne_zero.2 hw'), mul_one]

end Canon.MarkedSurface
