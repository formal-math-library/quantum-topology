/-
A net with the inside of a disc replaced by its circle and one radius.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Core

/-!
# Stems

The inside of a disc off the boundary which a net cuts cleanly is replaced by the circle of the disc
and a radius which ends off the net.  The result is again a net.

## Main definitions

* `DefectTQFT.Net.Disc.spoke`, `DefectTQFT.Net.Disc.stem`.

## Main results

* `DefectTQFT.Net.isNet_stem`: the stem is a net.
* `DefectTQFT.Net.Disc.isStar_stem`: inside the disc it is the radius.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace Disc

variable (U : Disc X)

/-- The closed radius of the disc in the direction `u`. -/
def spoke (u : ℝ) : Set X :=
  U.coord.symm '' ((fun s => polar U.centre s u) '' Icc 0 U.radius)

/-- The set with the inside of the disc replaced by the circle and the radius. -/
def stem (u : ℝ) (G : Set X) : Set X := G \ U.openPart ∪ U.rim ∪ U.spoke u

variable {U} {u : ℝ} {G : Set X}

/-- The points of the radius. -/
theorem mem_spoke_iff (hoff : U.radius < U.centre 0) {x : X} :
    x ∈ U.spoke u ↔ x ∈ U.carrier ∧ ∃ s ∈ Icc 0 U.radius, U.coord x = polar U.centre s u := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hb : polar U.centre s u ∈ closedBall U.centre U.radius := by
      rw [mem_closedBall, dist_polar, abs_of_nonneg hs.1]
      exact hs.2
    obtain ⟨h1, h2⟩ := U.symm_mem hoff hb
    exact ⟨⟨h1, show U.coord (U.coord.symm _) ∈ closedBall U.centre U.radius by rwa [h2]⟩, s, hs, h2⟩
  · rintro ⟨hx, s, hs, he⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    show U.coord.symm (polar U.centre s u) = x
    rw [← he]
    exact U.coord.left_inv (by rw [U.coord_source]; exact hx.1)

/-- The radius is connected. -/
theorem isPreconnected_spoke (hoff : U.radius < U.centre 0) : IsPreconnected (U.spoke u) := by
  rw [spoke, image_image]
  exact isPreconnected_Icc.image _ (U.continuousOn_symm_polar hoff continuous_id continuous_const
    fun s hs => (abs_of_nonneg hs.1).trans_le hs.2)

/-- The radius is closed. -/
theorem isClosed_spoke [T2Space X] (hoff : U.radius < U.centre 0) : IsClosed (U.spoke u) := by
  rw [spoke, image_image]
  exact (isCompact_Icc.image_of_continuousOn (U.continuousOn_symm_polar hoff continuous_id
    continuous_const fun s hs => (abs_of_nonneg hs.1).trans_le hs.2)).isClosed

/-- The centre is on the radius. -/
theorem centrePt_mem_spoke : U.centrePt ∈ U.spoke u :=
  ⟨_, ⟨0, left_mem_Icc.2 U.radius_pos.le, polar_zero _ _⟩, rfl⟩

/-- The end of the radius is on the circle. -/
theorem polar_mem_spoke_inter_rim (hoff : U.radius < U.centre 0) :
    U.coord.symm (polar U.centre U.radius u) ∈ U.spoke u ∩ U.rim := by
  have hd : dist (polar U.centre U.radius u) U.centre = U.radius := by
    rw [dist_polar, abs_of_pos U.radius_pos]
  obtain ⟨h1, h2⟩ := U.symm_mem hoff (mem_closedBall.2 hd.le)
  exact ⟨⟨_, ⟨U.radius, right_mem_Icc.2 U.radius_pos.le, rfl⟩, rfl⟩,
    ⟨h1, show dist (U.coord (U.coord.symm _)) U.centre = U.radius by rw [h2, hd]⟩⟩

/-- The radius meets the circle at its end only. -/
theorem eq_of_mem_spoke_rim (hoff : U.radius < U.centre 0) {x : X} (hx : x ∈ U.spoke u)
    (hr : x ∈ U.rim) : x = U.coord.symm (polar U.centre U.radius u) := by
  obtain ⟨hxc, s, hs, he⟩ := (mem_spoke_iff hoff).1 hx
  have hd := mem_sphere.1 hr.2
  rw [he, dist_polar, abs_of_nonneg hs.1] at hd
  subst hd
  rw [← he, U.coord.left_inv (by rw [U.coord_source]; exact hxc.1)]

/-- Outside the disc the stem is the old set. -/
theorem stem_sdiff (hoff : U.radius < U.centre 0) :
    U.stem u G \ U.carrier = G \ U.carrier := by
  refine Subset.antisymm ?_ fun x hx =>
    ⟨Or.inl (Or.inl ⟨hx.1, fun h => hx.2 (U.openPart_subset_carrier h)⟩), hx.2⟩
  rintro x ⟨(⟨hx, -⟩ | hx) | hx, hxc⟩
  exacts [⟨hx, hxc⟩, absurd (U.rim_subset_carrier hx) hxc,
    absurd ((mem_spoke_iff hoff).1 hx).1 hxc]

/-- Inside the disc the stem is the radius. -/
theorem stem_inter_openPart :
    U.stem u G ∩ U.openPart = U.spoke u ∩ U.openPart := by
  refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx.1, hx.2⟩
  rintro x ⟨(hx | hx) | hx, hxo⟩
  exacts [absurd hxo hx.2, absurd (mem_sphere.1 hx.2) (mem_ball.1 hxo.2).ne, ⟨hx, hxo⟩]

/-- In a smaller concentric disc the stem is a star of one straight ray. -/
theorem isStar_stem (hoff : U.radius < U.centre 0) {r : ℝ} (hr : 0 < r) (hlt : r < U.radius) :
    IsStar (U.stem u G) (U.shrink r hr hlt.le) fun _ : Fin 1 => fun _ => u := by
  refine ⟨one_pos, fun _ => continuous_const, fun _ => contDiffOn_const,
    fun ρ _ i j _ => Subsingleton.elim i j, ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hxs, hx⟩, rfl⟩
    have hxo : x ∈ U.openPart := ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hlt)⟩
    obtain ⟨-, s, hs, he⟩ := (mem_spoke_iff hoff).1 (stem_inter_openPart.le ⟨hxs, hxo⟩).1
    refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, s, ⟨hs.1, ?_⟩, he.symm⟩)
    have := mem_closedBall.1 hx.2
    rwa [show (U.shrink r hr hlt.le).coord x = U.coord x from rfl, he,
      show (U.shrink r hr hlt.le).centre = U.centre from rfl, dist_polar, abs_of_nonneg hs.1] at this
  · intro hz
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc 0 r, polar U.centre s u = z := by
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact ⟨0, left_mem_Icc.2 hr.le, polar_zero _ _⟩
      · obtain ⟨_, s, hs, h⟩ := mem_iUnion.1 hz
        exact ⟨s, hs, h⟩
    have hb : polar U.centre s u ∈ closedBall U.centre U.radius := by
      rw [mem_closedBall, dist_polar, abs_of_nonneg hs.1]
      exact hs.2.trans hlt.le
    obtain ⟨h1, h2⟩ := U.symm_mem hoff hb
    refine ⟨U.coord.symm (polar U.centre s u),
      ⟨Or.inr ⟨_, ⟨s, ⟨hs.1, hs.2.trans hlt.le⟩, rfl⟩, rfl⟩, h1, ?_⟩, h2⟩
    show dist (U.coord (U.coord.symm _)) U.centre ≤ r
    rw [h2, dist_polar, abs_of_nonneg hs.1]
    exact hs.2

/-- The circle has no isolated point. -/
theorem frequently_mem_rim (hoff : U.radius < U.centre 0) {x : X} (hx : x ∈ U.rim) :
    ∃ᶠ y in 𝓝[≠] x, y ∈ U.rim := by
  obtain ⟨a, ha⟩ := exists_polar_eq U.centre (U.coord x)
  rw [mem_sphere.1 hx.2] at ha
  set c : ℝ → X := fun t => U.coord.symm (polar U.centre U.radius (a + t)) with hc
  have hc0 : c 0 = x := by
    rw [hc]
    show U.coord.symm (polar U.centre U.radius (a + 0)) = x
    rw [add_zero, ha, U.coord.left_inv (by rw [U.coord_source]; exact hx.1)]
  have hd : ∀ t, dist (polar U.centre U.radius (a + t)) U.centre = U.radius := fun t => by
    rw [dist_polar, abs_of_pos U.radius_pos]
  have hcont : Continuous c := continuousOn_univ.1 (U.continuousOn_symm_polar hoff
    continuous_const (continuous_const.add continuous_id) fun _ _ => (abs_of_pos U.radius_pos).le)
  refine (hc0 ▸ hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 π)) :
    Tendsto c (𝓝[Ioo 0 π] 0) (𝓝 x)) |> fun h => ?_
  have h' : Tendsto c (𝓝[Ioo 0 π] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h, eventually_mem_nhdsWithin.mono fun t ht e => ?_⟩
    have e1 := congrArg U.coord (e.trans hc0.symm)
    rw [hc] at e1
    simp only at e1
    rw [(U.symm_mem hoff (mem_closedBall.2 (hd t).le)).2,
      (U.symm_mem hoff (mem_closedBall.2 (hd 0).le)).2] at e1
    obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 (smul_right_injective _ U.radius_pos.ne'
      (add_left_cancel e1))
    have hk' : t = -(k * (2 * π)) := by linarith
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      nlinarith [ht.2, Real.pi_pos]
    · simp at hk'
      linarith [ht.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [ht.1, Real.pi_pos]
  have : (𝓝[Ioo 0 π] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot Real.pi_pos
  refine h'.frequently (Eventually.frequently (Eventually.of_forall fun t => ?_))
  exact ⟨(U.symm_mem hoff (mem_closedBall.2 (hd t).le)).1,
    show dist (U.coord (c t)) U.centre = U.radius by
      rw [hc, (U.symm_mem hoff (mem_closedBall.2 (hd t).le)).2, hd]⟩

/-- The circle with the radius is connected. -/
theorem isPreconnected_rim_union_spoke (hoff : U.radius < U.centre 0) :
    IsPreconnected (U.rim ∪ U.spoke u) :=
  U.isPreconnected_rim.union _ (polar_mem_spoke_inter_rim hoff).2
    (polar_mem_spoke_inter_rim hoff).1 (U.isPreconnected_spoke hoff)

end Disc

/-- At the end of the radius the circle and the radius form a star. -/
theorem hasStar_rim_union_spoke {U : Disc X} (hoff : U.radius < U.centre 0) (u : ℝ) :
    HasStar (U.rim ∪ U.spoke u) (U.coord.symm (polar U.centre U.radius u)) := by
  obtain ⟨hjs, hjr⟩ := Disc.polar_mem_spoke_inter_rim (u := u) hoff
  obtain ⟨E, hEc, hEcen, hEp⟩ := Disc.exists_centred U.chart_mem hjr.1
  have hco : E.coord = U.coord := by rw [Disc.coord, Disc.coord, hEc]
  have hd : dist (polar U.centre U.radius u) U.centre = U.radius := by
    rw [dist_polar, abs_of_pos U.radius_pos]
  obtain ⟨-, hj⟩ := U.symm_mem hoff (mem_closedBall.2 hd.le)
  have hc : E.centre = polar U.centre U.radius u := by
    rw [← E.coord_centrePt, hEp, hco, hj]
  obtain ⟨m, η, r₁, hr₁, hr₁E, -, hperp, hη⟩ := exists_star_rim U E hEc (hEp ▸ hjr)
  set r := min r₁ (U.radius / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (half_pos U.radius_pos)
  have hrE : r ≤ E.radius := (min_le_left _ _).trans hr₁E
  have hrR : r < U.radius := (min_le_right _ _).trans_lt (half_lt_self U.radius_pos)
  have hpol : ∀ s, polar E.centre s (u + π) = polar U.centre (U.radius - s) u := fun s => by
    rw [hc]
    ext i
    fin_cases i <;> simp [polar, dir, Real.cos_add_pi, Real.sin_add_pi] <;> ring
  have hray : IsStar (U.spoke u) (E.shrink r hr0 hrE) fun _ : Fin 1 => fun _ => u + π := by
    refine ⟨one_pos, fun _ => continuous_const, fun _ => contDiffOn_const,
      fun ρ _ i j _ => Subsingleton.elim i j, ?_⟩
    show E.coord '' (U.spoke u ∩ (E.shrink r hr0 hrE).carrier) = rays E.centre _ r
    ext z
    constructor
    · rintro ⟨x, ⟨hxs, hx⟩, rfl⟩
      obtain ⟨-, s, hs, he⟩ := (Disc.mem_spoke_iff hoff).1 hxs
      have hxd : dist (E.coord x) E.centre ≤ r := mem_closedBall.1 hx.2
      refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, U.radius - s, ⟨by linarith [hs.2], ?_⟩, ?_⟩)
      · rw [hco, he, show s = U.radius - (U.radius - s) by ring, ← hpol, dist_polar,
          abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ U.radius - s)] at hxd
        exact hxd
      · show polar E.centre (U.radius - s) (u + π) = E.coord x
        rw [hpol, hco, he, sub_sub_cancel]
    · intro hz
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc 0 r, polar E.centre s (u + π) = z := by
        rcases mem_insert_iff.1 hz with rfl | hz
        · exact ⟨0, left_mem_Icc.2 hr0.le, polar_zero _ _⟩
        · obtain ⟨_, s, hs, h⟩ := mem_iUnion.1 hz
          exact ⟨s, hs, h⟩
      have hs' : U.radius - s ∈ Icc 0 U.radius := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [hpol]
      have hb : polar U.centre (U.radius - s) u ∈ closedBall U.centre U.radius := by
        rw [mem_closedBall, dist_polar, abs_of_nonneg hs'.1]
        exact hs'.2
      obtain ⟨h1, h2⟩ := U.symm_mem hoff hb
      refine ⟨U.coord.symm (polar U.centre (U.radius - s) u),
        ⟨⟨_, ⟨_, hs', rfl⟩, rfl⟩, (hEc.symm ▸ h1 : _ ∈ E.chart.source), ?_⟩, hco.symm ▸ h2⟩
      show dist (E.coord _) E.centre ≤ r
      rw [hco, h2, ← hpol, dist_polar, abs_of_nonneg hs.1]
      exact hs.2
  obtain ⟨r₂, hr₂, hr₂E, hu⟩ := hray.exists_union (hη r hr0 hrE (min_le_left _ _))
    fun i j he => by
      have h0 := hperp j
      rw [← he, hEp, hj, polar, add_sub_cancel_left, real_inner_smul_right] at h0
      have h1 : ⟪dir (u + π), dir u⟫ = -1 := by
        simp [dir, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_add_pi, Real.sin_add_pi]
        nlinarith [Real.sin_sq_add_cos_sq u]
      rw [h1] at h0
      linarith [U.radius_pos]
  rw [union_comm]
  exact ⟨(E.shrink r hr0 hrE).shrink r₂ hr₂ hr₂E, _, _, hEp, hu r₂ hr₂ hr₂E le_rfl⟩

/-- **The stem of a net is a net.** -/
theorem isNet_stem [T2Space X] {G : Set X} {U : Disc X} {u : ℝ} (hG : IsNet G)
    (hoff : U.radius < U.centre 0) (hcut : CutsCleanly ∅ G U)
    (hu : U.coord.symm (polar U.centre U.radius u) ∉ G) : IsNet (U.stem u G) := by
  set j := U.coord.symm (polar U.centre U.radius u)
  have hG₁ : IsClosed (G \ U.openPart ∪ U.rim) :=
    (hG.isClosed.sdiff U.isOpen_openPart).union U.isClosed_rim
  refine ⟨hG₁.union (U.isClosed_spoke hoff), fun x hx => Or.inl (Or.inl ⟨hG.boundary_subset hx,
    fun h => U.not_isBoundaryPoint hoff (U.openPart_subset_carrier h) hx⟩), fun x hx => ?_⟩
  by_cases hxo : x ∈ U.openPart
  · have hd : dist (U.coord x) U.centre < U.radius := mem_ball.1 hxo.2
    set r := (dist (U.coord x) U.centre + U.radius) / 2 with hr
    have hr0 : 0 < r := by linarith [dist_nonneg (x := U.coord x) (y := U.centre), U.radius_pos]
    have hlt : r < U.radius := by linarith
    exact (Disc.isStar_stem (u := u) (G := G) hoff hr0 hlt).hasStar_of_mem_openPart
      ⟨hx, hxo.1, mem_ball.2 (show dist (U.coord x) U.centre < r by linarith)⟩
  by_cases hxr : x ∈ U.rim
  swap
  · have hxc : x ∉ U.carrier := fun h => (U.openPart_union_rim.symm ▸ h).elim hxo hxr
    have hxG : x ∈ G := ((Disc.stem_sdiff hoff).le ⟨hx, hxc⟩).1
    exact (hG.hasStar x hxG).congr (U.isClosed_carrier.isOpen_compl.mem_nhds hxc)
      (by rw [← Set.sdiff_eq, ← Set.sdiff_eq, Disc.stem_sdiff hoff])
  rcases eq_or_ne x j with rfl | hne
  · refine (hasStar_rim_union_spoke hoff u).congr (hG.isClosed.isOpen_compl.mem_nhds hu) ?_
    refine Subset.antisymm (fun y hy => ⟨hy.1.elim (fun h => Or.inl (Or.inr h)) Or.inr, hy.2⟩) ?_
    rintro y ⟨(hy | hy) | hy, hyG⟩
    exacts [absurd hy.1 hyG, ⟨Or.inl hy, hyG⟩, ⟨Or.inr hy, hyG⟩]
  have hxs : x ∉ U.spoke u := fun h => hne (Disc.eq_of_mem_spoke_rim hoff h hxr)
  refine HasStar.congr (G := G \ U.openPart ∪ U.rim) ?_
    ((U.isClosed_spoke hoff (u := u)).isOpen_compl.mem_nhds hxs)
    (Subset.antisymm (fun y hy => ⟨Or.inl hy.1, hy.2⟩)
      fun y hy => ⟨hy.1.resolve_right hy.2, hy.2⟩)
  refine (hcut.hasStar_union_rim hG.isClosed hxr).of_subset
    (union_subset_union_left _ sdiff_subset) hG₁ (Or.inr hxr)
    ((Disc.frequently_mem_rim hoff hxr).mono fun y hy => Or.inr hy) ?_
  have hW : ((G ∩ U.rim) \ {x})ᶜ ∈ 𝓝 x :=
    (hcut.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with y hyW hyx hy
  by_cases hyr : y ∈ U.rim
  · have hyG : y ∉ G := fun h => hyW ⟨⟨h, hyr⟩, hyx⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Gᶜ, hG.isClosed.isOpen_compl.mem_nhds hyG,
      fun z hz => Or.inr (hz.2.resolve_left hz.1)⟩
  · have hyc : y ∉ U.carrier := fun h =>
      (U.openPart_union_rim.symm ▸ h).elim (hy.resolve_right hyr).2 hyr
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨U.carrierᶜ,
      U.isClosed_carrier.isOpen_compl.mem_nhds hyc, ?_⟩
    rintro z ⟨hzc, hz | hz⟩
    exacts [Or.inl ⟨hz, fun h => hzc (U.openPart_subset_carrier h)⟩, Or.inr hz]

end

end DefectTQFT.Net
