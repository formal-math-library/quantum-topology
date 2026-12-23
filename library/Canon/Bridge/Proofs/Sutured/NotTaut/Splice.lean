/-
Changing the boundary values of a straight height, and the Euler characteristics that follow.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Blend
import Canon.Bridge.Proofs.Sutured.NotTaut.Deformations
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ChiMinus
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# Splicing a straight height to new boundary values

When a straight height with boundary values `u` is blended into the values `w`, the new zero
level is the old one with a copy of the region `u * w ≤ 0` of the boundary attached along the old
boundary circles.  So the Euler characteristic of each clopen part of the new level is that of a
clopen part of the old one plus that of a clopen part of the region.

## Main results

* `Sutured.NotTaut.IsRegularHeight.hasEulerChar_boundary_part`: boundary parts are circles.
* `Sutured.NotTaut.IsCollar.exists_splice`: the splice.
-/

open Set Filter Function Manifold HandleCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- A part closed and open in a closed set, in the form of the Euler bounds. -/
theorem exists_isOpen_of_isClopen {X : Type*} [TopologicalSpace X] {S U : Set X}
    (hS : IsClosed S) (hUS : U ⊆ S) (hU : IsClopen (Subtype.val ⁻¹' U : Set S)) :
    IsClosed U ∧ ∃ W, IsOpen W ∧ U = S ∩ W := by
  refine ⟨?_, ?_⟩
  · have h := hS.isClosedEmbedding_subtypeVal.isClosedMap _ hU.isClosed
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hUS] at h
  · obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU.isOpen
    exact ⟨W, hW, Set.ext fun x => ⟨fun hx => ⟨hUS hx, (Set.ext_iff.1 hWU ⟨x, hUS hx⟩).2 hx⟩,
      fun hx => (Set.ext_iff.1 hWU ⟨x, hx.1⟩).1 hx.2⟩⟩

/-- A graph in a product has the Euler characteristic of the set below it. -/
theorem hasEulerChar_graph_iff {B : Type} [TopologicalSpace B] {V : Set B} {r : B → ℝ}
    (hr : ContinuousOn r V) {a : ℤ} :
    Canon.HasEulerChar ↥{p : EuclideanHalfSpace 1 × B | p.2 ∈ V ∧ p.1 = halfLineMk (r p.2)} a ↔
      Canon.HasEulerChar V a := by
  let e : ↥{p : EuclideanHalfSpace 1 × B | p.2 ∈ V ∧ p.1 = halfLineMk (r p.2)} ≃ₜ V :=
    { toFun := fun p => ⟨p.1.2, p.2.1⟩
      invFun := fun y => ⟨(halfLineMk (r y), y), y.2, rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.2.2.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_halfLineMk.comp (continuousOn_iff_continuous_domRestrict.1
        hr)).prodMk continuous_subtype_val).subtype_mk _ }
  exact ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {G : M → ℝ}
  {u w : (𝓡∂ 3).boundary M → ℝ}

/-- The boundary zeros of a regular height have arcs. -/
theorem IsRegularHeight.hasArcs_boundary (hG : IsRegularHeight G) :
    Canon.HasArcs {y : (𝓡∂ 3).boundary M | G y = 0} := by
  refine (hG.isSmoothTwoSidedSurface.isProperlyEmbeddedSurface.hasArcs_preimage_boundary
    ).of_homeomorph ?_
  have hb : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  exact
    { toFun := fun y => ⟨⟨y.1.1, hb.subset y.1.2⟩, y.2⟩
      invFun := fun y => ⟨⟨y.1.1, hb.superset y.1.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

/-- A clopen part of the boundary of the zero level is made of circles. -/
theorem IsRegularHeight.hasEulerChar_boundary_part (hG : IsRegularHeight G)
    {K : Set ((𝓡∂ 3).boundary M)} (hK : K ⊆ {y | G y = 0})
    (hKc : IsClopen (Subtype.val ⁻¹' K : Set {y : (𝓡∂ 3).boundary M | G y = 0})) :
    Canon.HasEulerChar K 0 := by
  have := compactSpace_boundary (M := M)
  have hclosed : IsClosed {y : (𝓡∂ 3).boundary M | G y = 0} :=
    isClosed_eq (hG.contMDiff.continuous.comp continuous_subtype_val) continuous_const
  have := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  have := isCompact_iff_compactSpace.1 hKc.isClosed.isCompact
  refine (Canon.HasArcs.hasEulerChar (hG.hasArcs_boundary.of_isOpen hKc.isOpen)).of_homeomorph ?_
  exact (Canon.interSubtypeHomeomorph _ K).trans (Homeomorph.setCongr (inter_eq_right.2 hK))

/-- A set deforms to its part of depth at least `a` if it holds the collar segments up to `a`. -/
theorem IsCollar.deformsTo_deep (hc : IsCollar c) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) {S : Set M}
    (hseg : ∀ q, c q ∈ S → ∀ t ∈ Icc (halfLineCoord q.1) a, c (halfLineMk t, q.2) ∈ S) :
    DeformsTo S {x ∈ S | a ≤ depth c x} := by
  have h := hc.deformsTo_collarTwist (S := S) (ψ := fun t => max t a)
    (continuous_id.max continuous_const) (fun t ht => max_eq_left ht)
    (fun t ht => ht.trans (le_max_left _ _)) (fun t _ => max_eq_left (le_max_right _ _))
    fun q hq t ht => by
      rw [uIcc_of_le (le_max_left _ _)] at ht
      rcases le_or_gt (halfLineCoord q.1) a with h | h
      · exact hseg q hq t ⟨ht.1, ht.2.trans_eq (max_eq_right h)⟩
      · rw [max_eq_left h.le] at ht
        rwa [show t = halfLineCoord q.1 from le_antisymm ht.2 ht.1, halfLineMk_coord]
  have hinj := hc.isOpenEmbedding.injective
  have hfix : ∀ x, collarTwist c (fun t => max t a) x = x ↔ a ≤ depth c x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨z, y⟩, rfl⟩ := hx
      rw [collarTwist_apply hinj, hinj.eq_iff, Prod.mk.injEq, and_iff_left rfl]
      refine ⟨fun he => ?_, fun hd => halfLineMap_eq_self (max_eq_left ?_)⟩
      · have hza := congrArg halfLineCoord he
        rw [halfLineCoord_map (ha0.trans (le_max_right _ _))] at hza
        rcases le_or_gt (depth c (c (z, y))) 1 with h1 | h1
        · obtain ⟨q, hq, hqd⟩ := hc.exists_eq_of_depth_le h1
          obtain rfl := hinj hq
          exact (le_max_right _ _).trans (hza.le.trans hqd.le)
        · linarith
      · rcases le_or_gt (halfLineCoord z) 1 with h1 | h1
        · rwa [hc.depth_apply h1] at hd
        · linarith
    · refine iff_of_true (collarTwist_of_notMem_range hx _) ?_
      by_contra! hlt
      obtain ⟨q, rfl, -⟩ := hc.exists_eq_of_depth_le (hlt.le.trans ha)
      exact hx ⟨q, rfl⟩
  simpa only [hfix] using h

/-- **Splice.**  A straight regular height gets the boundary values `w`; each clopen part of its
zero level then has the Euler characteristic of a part of the old level plus that of a part of
`u * w ≤ 0`, the two containing the same old boundary points and the second containing the new
boundary points of the part. -/
theorem IsCollar.exists_splice (hc : IsCollar c) (o : Manifold.Orientation (𝓡∂ 3) M)
    (hG : IsRegularHeight G) (hGu : IsStraight c G u) (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w)
    (hreg : ∀ y, w y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) w y ≠ 0)
    (hcommon : ∀ y, u y = 0 → w y = 0 → w =ᶠ[𝓝 y] u) :
    ∃ H : M → ℝ, IsRegularHeight H ∧ IsStraight c H w ∧
      ∀ U ⊆ H ⁻¹' {0}, IsClopen (Subtype.val ⁻¹' U : Set ↥(H ⁻¹' {0})) →
        ∃ (U' : Set M) (V : Set ((𝓡∂ 3).boundary M)) (χ₁ χ₂ : ℤ),
          U' ⊆ G ⁻¹' {0} ∧ IsClopen (Subtype.val ⁻¹' U' : Set ↥(G ⁻¹' {0})) ∧
          V ⊆ {y | u y * w y ≤ 0} ∧
          IsClopen (Subtype.val ⁻¹' V : Set {y | u y * w y ≤ 0}) ∧
          (∀ y, w y = 0 → (y ∈ V ↔ (y : M) ∈ U)) ∧ (∀ y, u y = 0 → (y ∈ V ↔ (y : M) ∈ U')) ∧
          Canon.HasEulerChar U' χ₁ ∧ Canon.HasEulerChar V χ₂ ∧
          Canon.HasEulerChar U (χ₁ + χ₂) := by
  obtain ⟨a, b, δ, H, ha, hab, hbδ, hδ1, hH, hu, hHc, hHG⟩ :=
    hc.exists_blend hG hGu hw hreg hcommon
  obtain ⟨d, hbd, hdδ⟩ := exists_between hbδ
  obtain ⟨m, hbm, hmd⟩ := exists_between hbd
  have hinj := hc.isOpenEmbedding.injective
  have hGc := hG.contMDiff.continuous
  have hHcont := hH.contMDiff.continuous
  have hd0 : 0 ≤ d := by linarith
  -- points of the collar
  have hdep : ∀ q, halfLineCoord q.1 < δ → depth c (c q) = halfLineCoord q.1 := fun q hq =>
    hc.depth_apply (hq.le.trans hδ1)
  have hHb : ∀ q, b ≤ halfLineCoord q.1 → halfLineCoord q.1 < δ → H (c q) = u q.2 :=
    fun q hb hq => by rw [hHG _ (by rwa [hdep q hq]), hu q hq]
  have hzero : ∀ (y : (𝓡∂ 3).boundary M) t, 0 ≤ t → t < δ →
      (c (halfLineMk t, y) ∈ H ⁻¹' {0} ↔
        (1 - cutoff a b t) * u y + cutoff a b t * w y = 0) := fun y t h0 ht => by
    have h := hHc (halfLineMk t, y) (by rwa [halfLineCoord_mk_of_nonneg h0])
    simp only [halfLineCoord_mk_of_nonneg h0] at h
    rw [mem_preimage, h, mem_singleton_iff]
  refine ⟨H, hH, ⟨a, ha, fun q hq => ?_⟩, fun U hU hUc => ?_⟩
  · rw [hHc q (by linarith), cutoff_of_le hab hq.le]
    ring
  -- segments of zeros stay in a part
  have hUseg : ∀ (y : (𝓡∂ 3).boundary M) s t, (∀ τ ∈ uIcc s t, c (halfLineMk τ, y) ∈ H ⁻¹' {0}) →
      (c (halfLineMk s, y) ∈ U ↔ c (halfLineMk t, y) ∈ U) := fun y s t hst => by
    have hpre : IsPreconnected (range fun τ : uIcc s t =>
        (⟨c (halfLineMk τ, y), hst τ τ.2⟩ : ↥(H ⁻¹' {0}))) := by
      have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_uIcc (a := s) (b := t))
      exact isPreconnected_range ((hc.isOpenEmbedding.continuous.comp
        ((continuous_halfLineMk.comp continuous_subtype_val).prodMk continuous_const)).subtype_mk _)
    exact ⟨fun h => hpre.subset_isClopen hUc ⟨_, mem_range_self (⟨s, left_mem_uIcc⟩ : uIcc s t), h⟩
        (mem_range_self (⟨t, right_mem_uIcc⟩ : uIcc s t)),
      fun h => hpre.subset_isClopen hUc ⟨_, mem_range_self (⟨t, right_mem_uIcc⟩ : uIcc s t), h⟩
        (mem_range_self (⟨s, left_mem_uIcc⟩ : uIcc s t))⟩
  -- the section over the region
  obtain ⟨e, he, he'⟩ := exists_cutoff_inverse hab
  let r : (𝓡∂ 3).boundary M → ℝ := fun y => e (projIcc 0 1 zero_le_one (u y / (u y - w y)))
  have hr : ∀ y, r y ∈ Icc a b := fun y => (he' _).1
  have huw : ∀ y ∈ {y | u y * w y ≤ 0}, ¬ (u y = 0 ∧ w y = 0) → u y - w y ≠ 0 :=
      fun y hy hne h => by
    have hy' : u y * u y ≤ 0 := by
      have := (show u y * w y ≤ 0 from hy)
      rwa [← sub_eq_zero.1 h] at this
    have := mul_self_eq_zero.1 (le_antisymm hy' (mul_self_nonneg _))
    exact hne ⟨this, by linarith⟩
  have hus : Continuous u := by
    rw [show u = fun y : (𝓡∂ 3).boundary M => G y from
      funext fun y => (hGu.apply_boundary hc y).symm]
    exact hGc.comp continuous_subtype_val
  have hrc : ContinuousOn r {y | u y * w y ≤ 0} := fun y hy => by
    refine (he.comp continuous_projIcc).continuousAt.comp_continuousWithinAt ?_
    by_cases hcom : u y = 0 ∧ w y = 0
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [hcommon y hcom.1 hcom.2] with z hz
      rw [hz, sub_self, div_zero]
    · exact (hus.continuousAt.div (hus.continuousAt.sub hw.continuous.continuousAt)
        (huw y hy hcom)).continuousWithinAt
  -- the zeros of the shallow part
  have hsol : ∀ y t, u y - w y ≠ 0 → (1 - cutoff a b t) * u y + cutoff a b t * w y = 0 →
      cutoff a b t = u y / (u y - w y) := fun y t hne h => by
    rw [eq_div_iff hne]
    linarith
  have hrs : ∀ y ∈ {y | u y * w y ≤ 0}, ¬ (u y = 0 ∧ w y = 0) →
      cutoff a b (r y) = u y / (u y - w y) := fun y hy hne => by
    have hy' : u y * w y ≤ 0 := hy
    have hmem : u y / (u y - w y) ∈ Icc (0 : ℝ) 1 := by
      have hd := huw y hy hne
      rcases lt_or_gt_of_ne hd with h | h
      · refine ⟨div_nonneg_of_nonpos (by nlinarith) h.le, (div_le_one_of_neg h).2 (by nlinarith)⟩
      · exact ⟨div_nonneg (by nlinarith) h.le, (div_le_one h).2 (by nlinarith)⟩
    rw [(he' _).2.1, projIcc_of_mem _ hmem]
  have hW : ∀ y t, 0 ≤ t → t < δ → c (halfLineMk t, y) ∈ H ⁻¹' {0} →
      u y * w y ≤ 0 ∧ ∀ τ ∈ uIcc t (r y), c (halfLineMk τ, y) ∈ H ⁻¹' {0} := by
    intro y t ht0 ht hz
    have heq := (hzero y t ht0 ht).1 hz
    obtain ⟨hθ0, hθ1⟩ := cutoff_mem (a := a) (b := b) t
    have hy : u y * w y ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (mul_self_nonneg (u y)),
        mul_nonneg hθ0 (mul_self_nonneg (w y)), congrArg (· * u y) heq, congrArg (· * w y) heq]
    refine ⟨hy, fun τ hτ => ?_⟩
    have hτ0 : 0 ≤ τ := le_trans (le_min ht0 (ha.le.trans (hr y).1)) hτ.1
    have hτ1 : τ < δ := lt_of_le_of_lt hτ.2 (max_lt ht (lt_of_le_of_lt (hr y).2 hbδ))
    rw [hzero y τ hτ0 hτ1]
    by_cases hne : u y = 0 ∧ w y = 0
    · simp [hne.1, hne.2]
    · have h1 := hsol y t (huw y hy hne) heq
      have hτ' : cutoff a b τ ∈ uIcc (cutoff a b t) (cutoff a b (r y)) :=
        (antitone_cutoff hab).image_uIcc_subset (mem_image_of_mem _ hτ)
      rw [h1, hrs y hy hne, uIcc_self, mem_singleton_iff] at hτ'
      rw [hτ']
      field_simp [huw y hy hne]
      ring
  -- the parts
  let V : Set ((𝓡∂ 3).boundary M) := {y | u y * w y ≤ 0 ∧ c (halfLineMk (r y), y) ∈ U}
  let ψ : ℝ → ℝ := fun t => max t d
  let U' : Set M := {x | G x = 0 ∧ collarTwist c ψ x ∈ U}
  have hψc : Continuous (collarTwist c ψ) := by
    have := compactSpace_boundary (M := M)
    exact (continuous_collarTwist_family (T := Unit) (φ := fun _ => ψ) hc.isOpenEmbedding
      ((continuous_id.max continuous_const).comp continuous_snd)
      (R := d) fun _ t ht => max_eq_left ht).comp (continuous_const (y := ()).prodMk continuous_id)
  have hGseg : ∀ q, c q ∈ G ⁻¹' {0} → ∀ t ∈ Icc (halfLineCoord q.1) d,
      c (halfLineMk t, q.2) ∈ G ⁻¹' {0} := fun q hq t ht => by
    have h0 : 0 ≤ t := (halfLineCoord_nonneg _).trans ht.1
    rw [mem_preimage, hu _ (by rw [halfLineCoord_mk_of_nonneg h0]; linarith [ht.2]),
      mem_singleton_iff]
    rw [mem_preimage, hu _ (by linarith [ht.1, ht.2])] at hq
    exact hq
  have hmapψ : ∀ x, G x = 0 → collarTwist c ψ x ∈ H ⁻¹' {0} := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [collarTwist_apply hinj]
      have hcm : halfLineCoord (halfLineMap ψ q.1) = max (halfLineCoord q.1) d :=
        halfLineCoord_map (hd0.trans (le_max_right _ _))
      rcases le_or_gt d (halfLineCoord q.1) with h | h
      · rw [halfLineMap_eq_self (φ := ψ) (max_eq_left h)]
        refine mem_preimage.2 ((hHG _ ?_).trans hx)
        rcases le_or_gt (halfLineCoord q.1) 1 with h1 | h1
        · rw [hc.depth_apply h1]; linarith
        · by_contra! hlt
          obtain ⟨q', hq', hd'⟩ := hc.exists_eq_of_depth_le (x := c q) (by linarith)
          rw [hinj hq'] at hd'
          linarith
      · have hlt : halfLineCoord (halfLineMap ψ q.1) < δ := by
          rw [hcm, max_eq_right h.le]; exact hdδ
        have hG0 : u q.2 = 0 := (hu q (h.trans hdδ)).symm.trans hx
        exact (hHb _ (by rw [hcm]; exact hbd.le.trans (le_max_right _ _)) hlt).trans hG0
    · rw [collarTwist_of_notMem_range h]
      refine mem_preimage.2 ((hHG _ ?_).trans hx)
      by_contra! hlt
      obtain ⟨q, hq, -⟩ := hc.exists_eq_of_depth_le (x := x) (by linarith)
      exact h ⟨q, hq⟩
  have hU'c : IsClopen (Subtype.val ⁻¹' U' : Set ↥(G ⁻¹' {0})) := by
    have hf : Continuous fun x : ↥(G ⁻¹' {0}) =>
        (⟨collarTwist c ψ x, hmapψ x x.2⟩ : ↥(H ⁻¹' {0})) :=
      (hψc.comp continuous_subtype_val).subtype_mk _
    convert hUc.preimage hf using 1
    exact Set.ext fun x => and_iff_right x.2
  have hrmem : ∀ y ∈ {y | u y * w y ≤ 0}, c (halfLineMk (r y), y) ∈ H ⁻¹' {0} := fun y hy => by
    rw [hzero y _ (ha.le.trans (hr y).1) (lt_of_le_of_lt (hr y).2 hbδ)]
    by_cases hne : u y = 0 ∧ w y = 0
    · simp [hne.1, hne.2]
    · rw [hrs y hy hne]
      field_simp [huw y hy hne]
      ring
  have hVc : IsClopen (Subtype.val ⁻¹' V : Set {y | u y * w y ≤ 0}) := by
    have hf : Continuous fun y : {y | u y * w y ≤ 0} =>
        (⟨c (halfLineMk (r y), y), hrmem y y.2⟩ : ↥(H ⁻¹' {0})) :=
      (hc.isOpenEmbedding.continuous.comp ((continuous_halfLineMk.comp
        (continuousOn_iff_continuous_domRestrict.1 hrc)).prodMk
          continuous_subtype_val)).subtype_mk _
    convert hUc.preimage hf using 1
    exact Set.ext fun y => and_iff_right y.2
  refine ⟨U', V, ?_⟩
  -- the intersection of the two parts of the new level
  let K : Set ((𝓡∂ 3).boundary M) := {y | G y = 0 ∧ c (halfLineMk m, y) ∈ U}
  have hm0 : 0 ≤ m := by linarith
  have hmz : ∀ y, u y = 0 → ∀ t ∈ Icc b d, c (halfLineMk t, y) ∈ H ⁻¹' {0} := fun y hy t ht => by
    rw [mem_preimage, hHb _ ?_ ?_, mem_singleton_iff]
    · exact hy
    all_goals rw [halfLineCoord_mk_of_nonneg (by linarith [ht.1])]
    exacts [ht.1, by linarith [ht.2]]
  have hK : Canon.HasEulerChar K 0 := by
    refine hG.hasEulerChar_boundary_part (fun y hy => hy.1) ?_
    have hf : Continuous fun y : {y : (𝓡∂ 3).boundary M | G y = 0} =>
        (⟨c (halfLineMk m, y), hmz y ((hGu.apply_boundary hc y).symm.trans y.2) m
          ⟨hbm.le, hmd.le⟩⟩ : ↥(H ⁻¹' {0})) :=
      (hc.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    convert hUc.preimage hf using 1
    exact Set.ext fun y => and_iff_right y.2
  let SI : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
    {p | b < halfLineCoord p.1 ∧ halfLineCoord p.1 < d ∧ c p ∈ U}
  let SS : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
    {p | halfLineCoord p.1 < d ∧ c p ∈ U}
  have hmk : ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M,
      c p = c (halfLineMk (halfLineCoord p.1), p.2) := fun p => by rw [halfLineMk_coord]
  have hSIu : ∀ p ∈ SI, u p.2 = 0 := fun p hp =>
    (hHb p hp.1.le (hp.2.1.trans hdδ)).symm.trans (hU hp.2.2)
  have hI : Canon.HasEulerChar SI 0 := by
    have hd := deformsTo_graph (S := SI) (W := univ) (r := fun _ => m) continuousOn_const
      (fun _ _ => mem_univ _) (fun _ _ => hm0) fun p hp t ht => by
        have hsub : uIcc (halfLineCoord p.1) m ⊆ Ioo b d :=
          Set.ordConnected_Ioo.uIcc_subset ⟨hp.1, hp.2.1⟩ ⟨hbm, hmd⟩
        have ht' := hsub ht
        have hcoord := halfLineCoord_mk_of_nonneg (t := t) (by linarith [ht'.1])
        refine ⟨by rw [hcoord]; exact ht'.1, by rw [hcoord]; exact ht'.2, ?_⟩
        refine (hUseg p.2 _ t fun τ hτ => hmz _ (hSIu p hp) τ ?_).1 (hmk p ▸ hp.2.2)
        exact Ioo_subset_Icc_self
          (Set.ordConnected_Ioo.uIcc_subset ⟨hp.1, hp.2.1⟩ ht' hτ)
    rw [hasEulerChar_iff_of_deformsTo hd]
    refine ((hasEulerChar_graph_iff (r := fun _ => m) continuousOn_const).2 hK).of_homeomorph
      (Homeomorph.setCongr ?_)
    ext p
    constructor
    · obtain ⟨z, y⟩ := p
      rintro ⟨⟨hG0, hpU⟩, hp⟩
      obtain rfl : z = halfLineMk m := hp
      exact ⟨⟨by rw [halfLineCoord_mk_of_nonneg hm0]; exact hbm,
        by rw [halfLineCoord_mk_of_nonneg hm0]; exact hmd, hpU⟩, halfLineCoord_mk_of_nonneg hm0⟩
    · rintro ⟨hp, hpm⟩
      refine ⟨⟨(hGu.apply_boundary hc p.2).trans (hSIu p hp), ?_⟩, ?_⟩
      · rw [← hpm, halfLineMk_coord]; exact hp.2.2
      · rw [← hpm, halfLineMk_coord]
  have hS : ∀ χ, Canon.HasEulerChar SS χ ↔ Canon.HasEulerChar V χ := fun χ => by
    have hd := deformsTo_graph (S := SS) (r := r) hrc
      (fun p hp => (hW p.2 _ (halfLineCoord_nonneg _) (hp.1.trans hdδ) (hmk p ▸ hU hp.2)).1)
      (fun y _ => ha.le.trans (hr y).1) fun p hp t ht => by
        have h := hW p.2 _ (halfLineCoord_nonneg _) (hp.1.trans hdδ) (hmk p ▸ hU hp.2)
        have ht0 : 0 ≤ t := le_trans (le_min (halfLineCoord_nonneg _) (ha.le.trans (hr _).1)) ht.1
        refine ⟨?_, (hUseg p.2 _ t fun τ hτ => h.2 τ ?_).1 (hmk p ▸ hp.2)⟩
        · rw [halfLineCoord_mk_of_nonneg ht0]
          exact lt_of_le_of_lt ht.2 (max_lt hp.1 (lt_of_le_of_lt (hr _).2 hbd))
        · exact uIcc_subset_uIcc left_mem_uIcc ht hτ
    rw [hasEulerChar_iff_of_deformsTo hd,
      ← hasEulerChar_graph_iff (hrc.mono fun y (hy : y ∈ V) => hy.1)]
    refine iff_of_eq (congrArg (fun X : Set _ => Canon.HasEulerChar X χ) (Set.ext fun p => ?_))
    constructor
    · rintro ⟨hp, hpr⟩
      refine ⟨⟨(hW p.2 _ (halfLineCoord_nonneg _) (hp.1.trans hdδ) (hmk p ▸ hU hp.2)).1, ?_⟩, ?_⟩
      · rw [← hpr, halfLineMk_coord]; exact hp.2
      · rw [← hpr, halfLineMk_coord]
    · obtain ⟨z, y⟩ := p
      rintro ⟨⟨-, hV⟩, hp⟩
      obtain rfl : z = halfLineMk (r y) := hp
      have hco := halfLineCoord_mk_of_nonneg (ha.le.trans (hr y).1)
      exact ⟨⟨by rw [hco]; exact lt_of_le_of_lt (hr _).2 hbd, hV⟩, hco⟩
  -- the deep parts
  have hdeepset : ∀ x, d ≤ depth c x → (G x = H x ∧ collarTwist c ψ x = x) := fun x hx => by
    refine ⟨(hHG x (hbd.le.trans hx)).symm, ?_⟩
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      refine collarTwist_apply_of_eq hinj (max_eq_left ?_)
      rcases le_or_gt (halfLineCoord q.1) 1 with h1 | h1
      · rwa [hc.depth_apply h1] at hx
      · linarith
    · exact collarTwist_of_notMem_range h _
  have hU'deep : DeformsTo U' {x ∈ U | d ≤ depth c x} := by
    have h := deformsTo_inter (hc.deformsTo_deep hd0 (by linarith) hGseg)
      (fun x hx => hx.1) hU'c
    convert h using 1
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hdeepset x hx.2
      have hG0 : G x = 0 := h1.trans (hU hx.1)
      exact ⟨⟨hG0, h2.symm ▸ hx.1⟩, hG0, hx.2⟩
    · obtain ⟨-, h2⟩ := hdeepset x hx.2.2
      exact ⟨h2 ▸ hx.1.2, hx.2.2⟩
  have hUdeep : DeformsTo (U ∩ {x | b < depth c x}) {x ∈ U | d ≤ depth c x} := by
    have h := hc.deformsTo_deep hd0 (by linarith : d ≤ 1) (S := U ∩ {x | b < depth c x})
      fun q hq t ht => by
        have hlt : halfLineCoord q.1 < δ := lt_of_le_of_lt (ht.1.trans ht.2) hdδ
        have ht0 : 0 ≤ t := (halfLineCoord_nonneg _).trans ht.1
        have hbq : b < halfLineCoord q.1 := hdep q hlt ▸ hq.2
        refine ⟨(hUseg q.2 _ t fun τ hτ => ?_).1 (hmk q ▸ hq.1), ?_⟩
        · rw [uIcc_of_le ht.1] at hτ
          refine hmz _ ((hHb q hbq.le hlt).symm.trans (hU hq.1)) τ ⟨?_, hτ.2.trans ht.2⟩
          linarith [hτ.1]
        · show b < depth c _
          rw [hdep _ (by rw [halfLineCoord_mk_of_nonneg ht0]; linarith [ht.2]),
            halfLineCoord_mk_of_nonneg ht0]
          linarith [ht.1]
    convert h using 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, hbd.trans_le hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  -- the numbers
  have hbound : ∀ {F : M → ℝ}, IsRegularHeight F → ∀ X ⊆ F ⁻¹' {0},
      IsClopen (Subtype.val ⁻¹' X : Set ↥(F ⁻¹' {0})) → ∃ χ, Canon.HasEulerChar X χ := by
    intro F hF X hX hXc
    obtain ⟨n, hn⟩ := hF.exists_hasChiMinus o
    obtain ⟨hXcl, hXo⟩ :=
      exists_isOpen_of_isClopen (isClosed_singleton.preimage hF.contMDiff.continuous) hX hXc
    obtain ⟨χ, hχ, -⟩ := Manifold3.DoubleSum.EulerBound.of_hasChiMinus hn X hXcl hXo
    exact ⟨χ, hχ⟩
  obtain ⟨χ₁, hχ₁⟩ := hbound hG U' (fun x hx => hx.1) hU'c
  obtain ⟨χ, hχ⟩ := hbound hH U hU hUc
  have hdeep : Canon.HasEulerChar ↥(U ∩ {x | b < depth c x}) χ₁ :=
    (hasEulerChar_iff_of_deformsTo hUdeep).2 ((hasEulerChar_iff_of_deformsTo hU'deep).1 hχ₁)
  have himage : ∀ (S : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M)) (X : Set M) (k : ℤ),
      c '' S = X → (Canon.HasEulerChar S k ↔ Canon.HasEulerChar X k) := fun S X k he => by
    subst he
    exact ⟨fun h => h.of_homeomorph (hc.isOpenEmbedding.isEmbedding.homeomorphImage S),
      fun h => h.of_homeomorph (hc.isOpenEmbedding.isEmbedding.homeomorphImage S).symm⟩
  have hshimg : c '' SS = U ∩ {x | depth c x < d} := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.2, show depth c (c p) < d from (hdep p (hp.1.trans hdδ)).trans_lt hp.1⟩
    · obtain ⟨q, rfl, hq⟩ := (hc.depth_lt_iff (by linarith) x).1 hx.2
      exact ⟨q, ⟨hq, hx.1⟩, rfl⟩
  have hintimg : c '' SI = U ∩ ({x | b < depth c x} ∩ {x | depth c x < d}) := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have := hdep p (hp.2.1.trans hdδ)
      exact ⟨hp.2.2, show b < depth c (c p) from this ▸ hp.1,
        show depth c (c p) < d from this ▸ hp.2.1⟩
    · obtain ⟨q, rfl, hq⟩ := (hc.depth_lt_iff (by linarith) x).1 hx.2.2
      exact ⟨q, ⟨hdep q (hq.trans hdδ) ▸ hx.2.1, hq, hx.1⟩, rfl⟩
  have hdc := hc.contMDiff_depth.continuous
  have hint := (himage SI _ 0 hintimg).1 hI
  have hcov : U ⊆ {x | b < depth c x} ∪ {x | depth c x < d} := fun x _ =>
    (lt_or_ge b (depth c x)).imp id fun h => lt_of_le_of_lt h hbd
  obtain ⟨χ₂, hχ₂⟩ : ∃ k, Canon.HasEulerChar ↥(U ∩ {x | depth c x < d}) k := by
    obtain ⟨k, hk⟩ := hχ.exists_of_cover
      ((isOpen_lt hdc continuous_const).preimage continuous_subtype_val)
      ((isOpen_lt continuous_const hdc).preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => (hcov x.2).symm)
      ((hint.of_homeomorph (Homeomorph.setCongr
        (by rw [inter_comm {x | b < depth c x}]))).of_homeomorph
          (Canon.interSubtypeHomeomorph U _).symm)
    exact ⟨k, hk.of_homeomorph (Canon.interSubtypeHomeomorph U _)⟩
  have hV : Canon.HasEulerChar V χ₂ := (hS χ₂).1 ((himage SS _ χ₂ hshimg).2 hχ₂)
  refine ⟨χ₁, χ₂, fun x hx => hx.1, hU'c, fun y hy => hy.1, hVc, fun y hy => ?_, fun y hy => ?_,
    hχ₁, hV, ?_⟩
  · have hy' : u y * w y ≤ 0 := by rw [hy, mul_zero]
    have h := (hW y 0 le_rfl (by linarith) ((hzero y 0 le_rfl (by linarith)).2
      (by rw [cutoff_of_le hab ha.le, hy]; ring))).2
    show (u y * w y ≤ 0 ∧ _) ↔ _
    rw [and_iff_right hy', ← hUseg y 0 (r y) h, hc.apply_zero]
  · have hy' : u y * w y ≤ 0 := by rw [hy, zero_mul]
    have hG0 : G y = 0 := (hGu.apply_boundary hc y).trans hy
    have h := (hW y d hd0 hdδ (hmz y hy d ⟨hbd.le, le_rfl⟩)).2
    show (u y * w y ≤ 0 ∧ _) ↔ (G y = 0 ∧ _)
    rw [and_iff_right hy', and_iff_right hG0, ← hUseg y d (r y) h]
    have hψy : collarTwist c ψ (y : M) = c (halfLineMk d, y) := by
      conv_lhs => rw [← hc.apply_zero y, collarTwist_apply hinj]
      simp [halfLineMap, ψ, max_eq_right hd0]
    rw [hψy]
  · have h := Canon.HasEulerChar.of_split (isOpen_lt continuous_const hdc)
      (isOpen_lt hdc continuous_const) hcov hdeep hχ₂ hint
    rwa [sub_zero] at h

end Sutured.NotTaut
