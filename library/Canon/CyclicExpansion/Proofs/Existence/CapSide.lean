import Canon.CyclicExpansion.Proofs.Existence.SideBand
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion

/-!
# A region seen from one of its curves, that side capped by a disc

The surface is cut along a parallel of a curve of a region on the far side of the region and
capped. There the curve is the unit circle of a disc, and the region with the disc is an open
connected set, closed when the region has no other curve.

## Main definitions

* `Canon.CurveSystem.CapSide`: the capped side.

## Main results

* `Canon.CurveSystem.nonempty_capSide`: it exists.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The surface cut and capped beside the curve `i` of the region `P`, with bands `e`. -/
structure CapSide (C : CurveSystem X) (P : Set X) (e : Fin C.numCurves → ℝ × ℝ → X)
    (i : Fin C.numCurves) where
  /-- The capped surface. -/
  surface : ClosedOrientedManifold 2
  /-- The disc. -/
  disc : EuclideanSpace ℝ (Fin 2) → surface.carrier
  isLocalDiffeomorph_disc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ disc
  injective_disc : Injective disc
  /-- The region with the disc. -/
  side : Set surface.carrier
  isOpen_side : IsOpen side
  isPreconnected_side : IsPreconnected side
  range_disc_subset : range disc ⊆ side
  /-- The points that come from the surface. -/
  dom : Set surface.carrier
  isOpen_dom : IsOpen dom
  centre_notMem : disc 0 ∉ dom
  side_subset_dom : side \ {disc 0} ⊆ dom
  /-- The map back to the surface. -/
  toX : surface.carrier → X
  isLocalDiffeomorphAt_toX : ∀ y ∈ dom, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ toX y
  injOn_toX : InjOn toX dom
  /-- The map to the capped surface. -/
  fromX : X → surface.carrier
  continuousOn_fromX : ContinuousOn fromX (toX '' dom)
  fromX_mem : ∀ x ∈ toX '' dom, fromX x ∈ dom ∧ toX (fromX x) = x
  range_band_subset : ∀ j ≠ i, range (e j) ⊆ toX '' dom
  mem_region_iff : ∀ y ∈ side, y ≠ disc 0 → (toX y ∈ P ↔ y ∉ disc '' closedBall 0 1)
  mem_support_iff : ∀ y ∈ side, y ≠ disc 0 → (toX y ∈ C.support ↔ y ∈ disc '' sphere 0 1)
  image_sphere : toX '' (disc '' sphere 0 1) = (C.curve i).range
  region_subset : P ⊆ toX '' (side \ {disc 0})
  image_ball_subset : toX '' (disc '' ball 0 1 \ {disc 0}) ⊆ range (e i)
  isClosed_side : (∀ j ≠ i, Disjoint (C.curve j).range (closure P)) → IsClosed side

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]

/-- A curve of a region with its upper side in the region has a capped side. -/
theorem nonempty_capSide (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) {P : Set X}
    (hP : P ∈ C.regions) {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) {i : Fin C.numCurves}
    (hup : e i '' (univ ×ˢ Ioi 0) ⊆ P) (hlow : Disjoint P (e i '' (univ ×ˢ Iio 0))) :
    Nonempty (CapSide C P e i) := by
  let S : ClosedOrientedManifold 2 := { carrier := X, orientation := o }
  have hei := (he i).1
  -- the parallel and its band
  set b : ℝ × ℝ → X := fun q => e i (q.1, q.2 - 1) with hbdef
  have hb : IsAnnularBand (𝓡 2) b :=
    hei.comp_height (φ := fun s : ℝ => s - 1) (contDiff_id.sub contDiff_const) sub_left_injective
      fun s => by rw [deriv_sub_const, deriv_id'']; exact one_ne_zero
  let δ : SimpleClosedCurve (𝓡 2) S.carrier :=
    { toFun := fun t => b (t, 0)
      contMDiff_toFun := hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
      periodic := fun t => hb.periodic t 0
      injective_mod := fun s t h => (hb.injective_mod _ _ h).2
      immersion := fun t h => by
        have hd' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, (0 : ℝ))) t
            ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt
        have hc := (((hb.contMDiff (t, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
          hd').mfderiv
        rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => b (t, 0)) t = _ from hc] at h
        have := (hb.bijective_mfderiv (t, 0)).1 (h.trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst this : (1 : ℝ) = 0) }
  obtain ⟨c, hcb⟩ := δ.exists_cutAndCap_band (S := S) hb fun t => rfl
  have hdom : IsOpen ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ := (toFinite _).isClosed.isOpen_compl
  have hδr : δ.range = e i '' (univ ×ˢ {(-1 : ℝ)}) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t, -1), ⟨trivial, rfl⟩, by simp [δ, hbdef]⟩
    · rintro ⟨⟨t, s⟩, ⟨-, rfl : s = -1⟩, rfl⟩
      exact ⟨t, by simp [δ, hbdef]⟩
  have hPδ : P ⊆ δ.rangeᶜ := fun x hx h => by
    rw [hδr] at h
    exact disjoint_left.1 hlow hx
      (image_mono (prod_mono subset_rfl (by simp)) h)
  have hCδ : C.support ⊆ δ.rangeᶜ := fun x hx h => by
    rw [hδr] at h
    obtain ⟨q, ⟨-, hq : q.2 = -1⟩, rfl⟩ := h
    rw [band_mem_support_iff he hd, hq] at hx
    norm_num at hx
  have himage : c.invFun '' ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ = δ.rangeᶜ :=
    Subset.antisymm c.mapsTo_invFun.image_subset fun x hx =>
      ⟨_, c.mapsTo_toFun hx, c.leftInvOn hx⟩
  -- the disc in the surface
  have hdisc : ∀ v ≠ 0, ∃ t, c.disc₁ v = c.toFun (e i (t, ‖v‖ - 1)) ∧
      e i (t, ‖v‖ - 1) ∈ δ.rangeᶜ := fun v hv => by
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine ⟨(Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), ?_, fun h => ?_⟩
    · have := c.toFun_band_pos ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi),
        ‖v‖) hn
      rw [turnPolar_arg, hcb] at this
      exact this.symm
    · rw [hδr, hei.apply_mem_image_prod_iff, mem_singleton_iff] at h
      linarith
  have hdiscX : ∀ v ≠ 0, ∃ t, c.invFun (c.disc₁ v) = e i (t, ‖v‖ - 1) := fun v hv => by
    obtain ⟨t, ht, hmem⟩ := hdisc v hv
    exact ⟨t, by rw [ht, c.leftInvOn hmem]⟩
  have hlow' : ∀ t s, s ≤ 0 → e i (t, s) ∉ P := fun t s hs hP' => hs.lt_or_eq.elim
    (fun hlt => disjoint_left.1 hlow hP' ⟨(t, s), ⟨trivial, hlt⟩, rfl⟩)
    fun h0 => (isConnected_region hP).2 hP' ((band_mem_support_iff he hd).2 h0)
  -- where a point of the side comes from
  set side : Set c.surface.carrier := c.toFun '' P ∪ range c.disc₁ with hside
  have hmem : ∀ y ∈ side, y ≠ c.disc₁ 0 → (∃ v ≠ 0, c.disc₁ v = y) ∨
      (c.invFun y ∈ P ∧ y ∉ c.disc₁ '' closedBall 0 1) := by
    rintro y (⟨x, hx, rfl⟩ | ⟨v, rfl⟩) hy
    · refine .inr ⟨by rwa [c.leftInvOn (hPδ hx)], fun ⟨v, hv, hvx⟩ => ?_⟩
      obtain ⟨t, ht⟩ := hdiscX v fun h => hy (by rw [← hvx, h])
      rw [hvx, c.leftInvOn (hPδ hx)] at ht
      exact hlow' t _ (sub_nonpos.2 (mem_closedBall_zero_iff.1 hv)) (ht ▸ hx)
    · exact .inl ⟨v, fun h => hy (by rw [h]), rfl⟩
  have hsub : side \ {c.disc₁ 0} ⊆ ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ := by
    rintro y ⟨hy | ⟨v, rfl⟩, hne⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      exact c.mapsTo_toFun (hPδ hx)
    · obtain ⟨t, ht, hmem'⟩ := hdisc v fun h => hne (by rw [h]; rfl)
      exact ht ▸ c.mapsTo_toFun hmem'
  have hregion : ∀ y ∈ side, y ≠ c.disc₁ 0 →
      (c.invFun y ∈ P ↔ y ∉ c.disc₁ '' closedBall 0 1) := fun y hy hne => by
    rcases hmem y hy hne with ⟨v, hv, rfl⟩ | h
    · obtain ⟨t, ht⟩ := hdiscX v hv
      rw [ht, c.injective_disc₁.mem_set_image, mem_closedBall_zero_iff]
      refine ⟨fun hP' hle => hlow' t _ (sub_nonpos.2 hle) hP', fun hlt => ?_⟩
      exact hup ⟨(t, ‖v‖ - 1), ⟨trivial, sub_pos.2 (not_le.1 hlt)⟩, rfl⟩
    · exact iff_of_true h.1 h.2
  have hsupp : ∀ y ∈ side, y ≠ c.disc₁ 0 →
      (c.invFun y ∈ C.support ↔ y ∈ c.disc₁ '' sphere 0 1) := fun y hy hne => by
    rcases hmem y hy hne with ⟨v, hv, rfl⟩ | h
    · obtain ⟨t, ht⟩ := hdiscX v hv
      rw [ht, c.injective_disc₁.mem_set_image, band_mem_support_iff he hd, sub_eq_zero,
        mem_sphere_zero_iff_norm]
    · exact iff_of_false ((isConnected_region hP).2 h.1) fun hs =>
        h.2 (image_mono sphere_subset_closedBall hs)
  have hcurve : ∀ t, c.toFun (C.curve i t) ∈ c.disc₁ '' sphere 0 1 := fun t => by
    have h1 := c.toFun_band_pos (t, 1) one_pos
    rw [hcb] at h1
    refine ⟨turnPolar (t, 1), by simp [norm_turnPolar], ?_⟩
    rw [← h1, hbdef]
    simp [(he i).2]
  refine ⟨{
    surface := c.surface
    disc := c.disc₁
    isLocalDiffeomorph_disc := c.isLocalDiffeomorph_disc₁
    injective_disc := c.injective_disc₁
    side := side
    isOpen_side := (c.isOpen_image_toFun (isOpen_region hP) hPδ).union
      c.isLocalDiffeomorph_disc₁.isOpen_range
    isPreconnected_side := ?_
    range_disc_subset := subset_union_right
    dom := ({c.disc₁ 0, c.disc₂ 0} : Set _)ᶜ
    isOpen_dom := hdom
    centre_notMem := fun h => h (.inl rfl)
    side_subset_dom := hsub
    toX := c.invFun
    isLocalDiffeomorphAt_toX := fun y hy => c.isLocalDiffeomorphAt_invFun hy
    injOn_toX := c.rightInvOn.injOn
    fromX := c.toFun
    continuousOn_fromX := himage.symm ▸ c.contMDiffOn_toFun.continuousOn
    fromX_mem := fun x hx => by
      rw [himage] at hx
      exact ⟨c.mapsTo_toFun hx, c.leftInvOn hx⟩
    range_band_subset := fun j hj => ?_
    mem_region_iff := hregion
    mem_support_iff := hsupp
    image_sphere := ?_
    region_subset := fun x hx => ⟨c.toFun x, ⟨.inl ⟨x, hx, rfl⟩, fun h =>
      c.mapsTo_toFun (hPδ hx) (.inl h)⟩, c.leftInvOn (hPδ hx)⟩
    image_ball_subset := ?_
    isClosed_side := fun hone => ?_ }⟩
  · refine ((isConnected_region hP).1.isPreconnected.image _
      (c.contMDiffOn_toFun.continuousOn.mono hPδ)).union' ?_
      (isPreconnected_range c.isLocalDiffeomorph_disc₁.contMDiff.continuous)
    have h2 := c.toFun_band_pos (0, 2) two_pos
    rw [hcb] at h2
    exact ⟨c.toFun (b (0, 2)), ⟨_, hup ⟨(0, 2 - 1), ⟨trivial, by norm_num⟩, rfl⟩, rfl⟩,
      _, h2.symm⟩
  · rw [himage]
    intro x hx h
    rw [hδr] at h
    exact disjoint_left.1 (hd hj) hx (image_subset_range _ _ h)
  · refine Subset.antisymm ?_ fun x ⟨t, ht⟩ => ⟨_, hcurve t, ?_⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨t, ht'⟩ := hdiscX v fun h => by simp [h] at hv
      exact ⟨t, by rw [ht', hv, sub_self, (he i).2]⟩
    · rw [← ht]
      exact c.leftInvOn (hCδ (mem_iUnion.2 ⟨i, t, rfl⟩))
  · rintro _ ⟨_, ⟨⟨v, -, rfl⟩, hne⟩, rfl⟩
    obtain ⟨t, ht⟩ := hdiscX v fun h => hne (by rw [h]; rfl)
    exact ⟨_, ht.symm⟩
  · have hclos : closure P ⊆ δ.rangeᶜ := fun x hx =>
      (closure_region_subset hP hx).elim (fun h => hPδ h) fun h => hCδ h
    have heq : side = c.disc₁ '' closedBall 0 1 ∪ c.toFun '' closure P := by
      refine Subset.antisymm (fun y hy => ?_) (union_subset ((image_subset_range _ _).trans
        subset_union_right) ?_)
      · by_cases hyc : y ∈ c.disc₁ '' closedBall 0 1
        · exact .inl hyc
        · have hne : y ≠ c.disc₁ 0 := fun h => hyc ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
          exact .inr ⟨_, subset_closure ((hregion y hy hne).2 hyc),
            c.rightInvOn (hsub ⟨hy, hne⟩)⟩
      · rintro _ ⟨x, hx, rfl⟩
        rcases closure_region_subset hP hx with h | h
        · exact .inl ⟨x, h, rfl⟩
        · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
          obtain rfl : j = i := by_contra fun hj => disjoint_left.1 (hone j hj) ⟨t, rfl⟩ hx
          exact .inr (image_subset_range _ _ (hcurve t))
    rw [heq]
    exact (((isCompact_closedBall _ _).image
      c.isLocalDiffeomorph_disc₁.contMDiff.continuous).union
      (isClosed_closure.isCompact.image_of_continuousOn
        (c.contMDiffOn_toFun.continuousOn.mono hclos))).isClosed

end Canon.CurveSystem

end
