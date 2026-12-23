/-
Bordisms from the empty manifold realised as regions of an oriented manifold.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# Regions of a manifold as bordisms with outgoing end

A bordism `W` from the empty manifold to `L` realises a compact region `P` of an oriented manifold
`X` along a map `j : W → X` when `j` is an embedding with image `P`, an orientation-preserving
local diffeomorphism off the boundary, and near every boundary point the collar of `L` followed by
`j` is the restriction of a local diffeomorphism of `ℝ × L`.  So `j` is the inclusion of a
codimension zero submanifold with boundary, and it detects smoothness.

## Main definitions and results

* `BordismB.IsOutgoingRegion o P W j`: the predicate above.
* `BordismB.IsOutgoingRegion.contMDiff`, `BordismB.IsOutgoingRegion.contMDiffAt_of_comp`: the
  inclusion is smooth, and a map into `W` is smooth where its composite with the inclusion is.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- The bordism `W` from the empty manifold to `L` realises the region `P` of the oriented
manifold `(X, o)` along `j`: `j` is continuous and injective with image `P`, an
orientation-preserving local diffeomorphism off the outgoing boundary, and at each boundary
point its composite with the collar is near that point the restriction of a local
diffeomorphism of `ℝ × L`. -/
structure IsOutgoingRegion (o : Manifold.Orientation (𝓡∂ (m + 1)) X) (P : Set X)
    {L : ClosedOrientedManifold m} (W : BordismB (ClosedOrientedManifold.empty m) L)
    (j : W.carrier → X) : Prop where
  /-- The inclusion is continuous. -/
  continuous : Continuous j
  /-- The inclusion is injective. -/
  injective : Injective j
  /-- The image is the region. -/
  range_eq : range j = P
  /-- Off the boundary the inclusion is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w
  /-- Off the boundary the inclusion preserves orientation. -/
  preservesAt : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
    W.orientation.PreservesAt o j w
  /-- At the boundary the collar continues to a local diffeomorphism of `ℝ × L`. -/
  exists_bicollar : ∀ y : L.carrier, ∃ β : ℝ × L.carrier → X,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β (0, y) ∧
      ∀ᶠ p in 𝓝 ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier),
        j (W.outCollar p) = β (Manifold.halfLineCoord p.1, p.2)

namespace IsOutgoingRegion

variable {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X} {L : ClosedOrientedManifold m}
  {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}

/-- The smooth map `(t, y) ↦ (t, y)` from `[0, ∞) × L` to `ℝ × L`. -/
theorem contMDiff_coordMap :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun p : EuclideanHalfSpace 1 × L.carrier => (Manifold.halfLineCoord p.1, p.2)) :=
  (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd

/-- A point of the boundary of `W` is the foot of the collar over some point of `L`. -/
theorem exists_eq_outCollar_zero {w : W.carrier} (hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}) :
    ∃ y, w = W.outCollar (Manifold.halfLineMk 0, y) :=
  (Manifold.mem_image_halfLine_zero_iff W.outCollar w).1 hw

/-- The inclusion of a region is smooth. -/
theorem contMDiff (h : IsOutgoingRegion o P W j) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j := by
  intro w
  by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := exists_eq_outCollar_zero hw
    obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
    have hc := W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, y)
    have hβ' : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β
        (Manifold.halfLineCoord (Manifold.halfLineMk 0), y) := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hβ.contMDiffAt
    have h1 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (j ∘ W.outCollar)
        (Manifold.halfLineMk 0, y) :=
      (hβ'.comp (x := ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier))
        contMDiff_coordMap.contMDiffAt).congr_of_eventuallyEq hev
    have hinv : hc.localInverse (W.outCollar (Manifold.halfLineMk 0, y)) =
        (Manifold.halfLineMk 0, y) :=
      hc.localInverse_left_inv hc.localInverse_mem_target
    refine (ContMDiffAt.comp (g := j ∘ W.outCollar) _ (by rw [hinv]; exact h1)
      hc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hc.localInverse_eventuallyEq_right] with z hz
    exact congrArg j hz.symm
  · exact (h.isLocalDiffeomorphAt w hw).contMDiffAt

/-- The inclusion of a region is a closed embedding. -/
theorem isClosedEmbedding [T2Space X] (h : IsOutgoingRegion o P W j) :
    Topology.IsClosedEmbedding j :=
  h.continuous.isClosedEmbedding h.injective

/-- **The inclusion of a region detects smoothness.** -/
theorem contMDiffAt_of_comp [T2Space X] (h : IsOutgoingRegion o P W j) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
    {f : Y → W.carrier} {y : Y} (hf : ContMDiffAt J (𝓡∂ (m + 1)) ∞ (j ∘ f) y) :
    ContMDiffAt J (𝓡∂ (m + 1)) ∞ f y := by
  have hcont : ContinuousAt f y :=
    h.isClosedEmbedding.isInducing.continuousAt_iff.2 hf.continuousAt
  by_cases hw : f y ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨z, hz⟩ := exists_eq_outCollar_zero hw
    obtain ⟨β, hβ, hev⟩ := h.exists_bicollar z
    have hc := W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, z)
    have hinv : hc.localInverse (W.outCollar (Manifold.halfLineMk 0, z)) =
        (Manifold.halfLineMk 0, z) :=
      hc.localInverse_left_inv hc.localInverse_mem_target
    let q : Y → EuclideanHalfSpace 1 × L.carrier := fun w => hc.localInverse (f w)
    have hq0 : q y = (Manifold.halfLineMk 0, z) := by
      change hc.localInverse (f y) = _
      rw [hz, hinv]
    have hqc : ContinuousAt q y := by
      refine ContinuousAt.comp ?_ hcont
      rw [hz]
      exact hc.localInverse_contMDiffAt.continuousAt
    have hfq : ∀ᶠ w in 𝓝 y, W.outCollar (q w) = f w := by
      have h1 : ∀ᶠ v in 𝓝 (f y), W.outCollar (hc.localInverse v) = v := by
        rw [hz]
        exact hc.localInverse_eventuallyEq_right
      exact hcont.eventually h1
    have hjq : ∀ᶠ w in 𝓝 y, j (f w) = β (Manifold.halfLineCoord (q w).1, (q w).2) := by
      have h1 : ∀ᶠ w in 𝓝 y, j (W.outCollar (q w)) =
          β (Manifold.halfLineCoord (q w).1, (q w).2) := by
        refine hqc.eventually (p := fun p => j (W.outCollar p) =
          β (Manifold.halfLineCoord p.1, p.2)) ?_
        rw [hq0]
        exact hev
      filter_upwards [h1, hfq] with w h2 h3
      rw [← h2, h3]
    let r : Y → ℝ × L.carrier := fun w => (Manifold.halfLineCoord (q w).1, (q w).2)
    have hr0 : r y = (0, z) := by
      change (Manifold.halfLineCoord (q y).1, (q y).2) = _
      rw [hq0, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    have hrc : ContinuousAt r y :=
      contMDiff_coordMap.continuous.continuousAt.comp hqc
    have hr : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ r y := by
      have hjy : j (f y) = β (0, z) := by
        have h1 : j (f y) = β (r y) := hjq.self_of_nhds
        rw [h1, hr0]
      have h2 : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (hβ.localInverse ∘ (j ∘ f)) y :=
        ContMDiffAt.comp y (by rw [comp_apply, hjy]; exact hβ.localInverse_contMDiffAt) hf
      refine h2.congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ v in 𝓝 (r y), hβ.localInverse (β v) = v := by
        rw [hr0]
        exact hβ.localInverse_eventuallyEq_left
      filter_upwards [hjq, hrc.eventually h3] with w h4 h5
      change r w = hβ.localInverse (j (f w))
      rw [h4]
      exact h5.symm
    have hr1 : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun w => (r w).1) y := contMDiffAt_fst.comp y hr
    have hr2 : ContMDiffAt J (𝓡 m) ∞ (fun w => (r w).2) y := contMDiffAt_snd.comp y hr
    have hq : ContMDiffAt J ((𝓡∂ 1).prod (𝓡 m)) ∞ q y :=
      ContMDiffAt.prodMk (Manifold.contMDiffAt_iff_halfLineCoord_comp.2 hr1) hr2
    refine ((W.isLocalDiffeomorph_outCollar.contMDiff _).comp y hq).congr_of_eventuallyEq ?_
    filter_upwards [hfq] with w h6
    exact h6.symm
  · have hl := h.isLocalDiffeomorphAt _ hw
    refine (ContMDiffAt.comp y hl.localInverse_contMDiffAt hf).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually hl.localInverse_eventuallyEq_left] with w hw'
    exact hw'.symm

end IsOutgoingRegion

end BordismB
