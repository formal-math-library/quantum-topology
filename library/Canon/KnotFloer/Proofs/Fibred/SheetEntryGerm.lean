/-
The germ of a sheet flow at the part of the rim where it enters.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetEntry
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm

/-!
# The entry germ of a sheet flow

The points of an open sheet whose backward orbit leaves the side are those on no arc out of a
saddle.  They are moved along their orbits into the germ of those that leave within a given time,
so this germ is an equivalence of fundamental groupoids into them.  The germs are as small as the
germs `0 < h < η`, `s < η` of the rim where `s ≤ 0`.

## Main definitions

* `FarFloer.FibredDetection.openSheet`, `entryGerm`, `entryBasin`, `entryTime`

## Main results

* `FarFloer.FibredDetection.mem_entryBasin_iff`
* `FarFloer.FibredDetection.isGroupoidEquiv_entryGerm`
* `FarFloer.FibredDetection.exists_entryGerm_subset`, `exists_sideGerm_subset_entryGerm`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The sheet in the open side. -/
def openSheet (P : Piece N) (φ : N → ℂ) : Set N := {x | 0 < P.height x ∧ φ x = 1}

/-- The points of the open sheet that are outside the side within time `ε` backwards. -/
def entryGerm (P : Piece N) (φ : N → ℂ) (θ : ℝ → N → N) (ε : ℝ) : Set N :=
  {x ∈ openSheet P φ | ∃ t ∈ Ioo (-ε) 0, P.height (θ t x) < 0}

/-- The points of the open sheet that are outside the side at some earlier time. -/
def entryBasin (P : Piece N) (φ : N → ℂ) (θ : ℝ → N → N) : Set N :=
  {x ∈ openSheet P φ | ∃ t < 0, P.height (θ t x) < 0}

/-- The last time up to now at which the orbit of a point is outside the open side. -/
def entryTime (P : Piece N) (θ : ℝ → N → N) (x : N) : ℝ :=
  sSup {t | t ≤ 0 ∧ P.height (θ t x) ≤ 0}

/-- The germ is in the basin. -/
theorem entryGerm_subset_entryBasin (P : Piece N) (φ : N → ℂ) (θ : ℝ → N → N) (ε : ℝ) :
    entryGerm P φ θ ε ⊆ entryBasin P φ θ :=
  fun _ hx => ⟨hx.1, hx.2.imp fun _ h => ⟨h.1.2, h.2⟩⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ} {φ : N → ℂ} {θ : ℝ → N → N}
  {G : SheetFlow o P.height s φ} (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
  (hθ : IsFlowOf θ G.field)

include hθ

omit [T2Space N] [CompactSpace N] in
/-- Just before a point of the rim where `s < 0` the orbit is outside. -/
theorem eventually_neg_before {q : N} (hq : q ∈ P.rim φ) (hsq : s q < 0) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), P.height (θ t q) < 0 := by
  obtain ⟨c, -, hr⟩ := G.rate_rim
  have hR : 0 < rateAlong G.field P.height q := by
    rw [(hr q hq.1 hq.2).2]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (hr q hq.1 hq.2).1 hsq)
  have hd := hθ.hasDerivAt_comp (P.isCompactSide.contMDiff.mdifferentiable (by simp)) q 0
  rw [hθ.map_zero] at hd
  filter_upwards [hd.tendsto_slope_zero_left.eventually (eventually_gt_nhds hR),
    self_mem_nhdsWithin] with t ht (ht0 : t < 0)
  simp only [zero_add, hθ.map_zero, hq.1, sub_zero, smul_eq_mul] at ht
  exact neg_of_mul_pos_right ht (inv_lt_zero.2 ht0).le

include hφ hs

/-- The basin is the open sheet off the arcs out of the saddles. -/
theorem mem_entryBasin_iff {x : N} : x ∈ entryBasin P φ θ ↔
    x ∈ openSheet P φ ∧ ∀ z, x ∉ unstableIn P.height G.field (G.saddle z) := by
  refine ⟨fun ⟨hx, t, ht, hneg⟩ => ⟨hx, fun z hz => ?_⟩, fun ⟨hx, hno⟩ => ⟨hx, ?_⟩⟩
  · exact hneg.not_gt (((mem_unstableIn_iff G.contMDiff_field hθ).1 hz).1 t ht.le)
  · obtain ⟨T, hT, h0, h1, hsT, -⟩ := G.exists_rim_backward hφ hs hθ hx.1 hx.2 hno
    obtain ⟨t, ht, ht0⟩ :=
      ((eventually_neg_before hθ (q := θ T x) ⟨h0, h1⟩ hsT).and self_mem_nhdsWithin).exists
    exact ⟨t + T, by linarith [show t < 0 from ht0], by rwa [hθ.map_add]⟩

/-- The backward orbit of a point of the basin meets the rim first at its entry time, where
`s < 0`. -/
theorem entryTime_spec {x : N} (hx : x ∈ entryBasin P φ θ) :
    entryTime P θ x < 0 ∧ θ (entryTime P θ x) x ∈ P.rim φ ∧ s (θ (entryTime P θ x) x) < 0 ∧
      ∀ u ∈ Ioc (entryTime P θ x) 0, 0 < P.height (θ u x) := by
  obtain ⟨hx', hno⟩ := (mem_entryBasin_iff hφ hs hθ).1 hx
  obtain ⟨T, hT, h0, h1, hsT, hin⟩ := G.exists_rim_backward hφ hs hθ hx'.1 hx'.2 hno
  have hE : entryTime P θ x = T := by
    refine IsGreatest.csSup_eq ⟨⟨hT.le, h0.le⟩, fun t ht => ?_⟩
    by_contra! htT
    exact (hin t ⟨htT, ht.1⟩).not_ge ht.2
  rw [hE]
  exact ⟨hT, ⟨h0, h1⟩, hsT, hin⟩

/-- A point of the basin is outside just before its entry time. -/
theorem exists_neg_before_entryTime {x : N} (hx : x ∈ entryBasin P φ θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (entryTime P θ x - δ) (entryTime P θ x), P.height (θ t x) < 0 := by
  obtain ⟨-, hrim, hsT, -⟩ := entryTime_spec hφ hs hθ hx
  obtain ⟨t, ht, ht'⟩ :=
    ((eventually_neg_before hθ hrim hsT).and (Ioo_mem_nhdsLT (neg_lt_zero.2 hδ))).exists
  exact ⟨t + entryTime P θ x, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, by rwa [hθ.map_add]⟩

/-- The entry time is continuous on the basin. -/
theorem continuousOn_entryTime : ContinuousOn (entryTime P θ) (entryBasin P φ θ) := by
  intro x hx
  obtain ⟨hT, -, -, hin⟩ := entryTime_spec hφ hs hθ hx
  set T := entryTime P θ x
  have hc : Continuous fun p : N × ℝ => P.height (θ p.2 p.1) :=
    P.isCompactSide.contMDiff.continuous.comp
      (hθ.continuous.comp (continuous_snd.prodMk continuous_fst))
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = min ε (-T) / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ ∧ δ < ε ∧ δ < -T := hδe ▸
    ⟨half_pos (lt_min hε (neg_pos.2 hT)), by
      linarith [min_le_left ε (-T), lt_min hε (neg_pos.2 hT)], by
      linarith [min_le_right ε (-T), lt_min hε (neg_pos.2 hT)]⟩
  obtain ⟨t₀, ht₀, hneg⟩ := exists_neg_before_entryTime hφ hs hθ hx hδ.1
  have h1 : ∀ᶠ y in 𝓝 x, P.height (θ t₀ y) < 0 :=
    (hc.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (eventually_lt_nhds hneg)
  have h2 : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc (T + δ) 0, 0 < P.height (θ u y) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      hc.continuousAt.eventually
        (eventually_gt_nhds (hin u ⟨by linarith [hu.1, hδ.1], hu.2⟩))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with y hy hy2
  have hle : entryTime P θ y ≤ T + δ :=
    csSup_le ⟨t₀, by linarith [ht₀.2], hy.le⟩ fun u hu => by
      by_contra! h
      exact (hy2 u ⟨h.le, hu.1⟩).not_ge hu.2
  have hge : t₀ ≤ entryTime P θ y :=
    le_csSup ⟨0, fun u hu => hu.1⟩ ⟨by linarith [ht₀.2], hy.le⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht₀.1, hδ.2.1]

/-- Along the backward orbit of a point of the basin, until it enters, it stays in the basin, and
in each germ that holds the point. -/
theorem flow_mem_entryBasin {x : N} (hx : x ∈ entryBasin P φ θ) {r : ℝ}
    (hr : r ∈ Ioc (entryTime P θ x) 0) : θ r x ∈ entryBasin P φ θ ∧
      ∀ ε, entryTime P θ x - r ∈ Ioo (-ε) 0 → θ r x ∈ entryGerm P φ θ ε := by
  obtain ⟨hT, -, -, hin⟩ := entryTime_spec hφ hs hθ hx
  set T := entryTime P θ x
  have hsheet : θ r x ∈ openSheet P φ := ⟨hin r hr, G.flow_mem_sheet hφ hθ hx.1.2 fun u hu => by
    rw [uIcc_of_ge hr.2] at hu
    exact hin u ⟨hr.1.trans_le hu.1, hu.2⟩⟩
  have key : ∀ δ > 0, ∃ t ∈ Ioo (T - r - δ) (T - r), P.height (θ t (θ r x)) < 0 := fun δ hδ => by
    obtain ⟨t, ht, hneg⟩ := exists_neg_before_entryTime hφ hs hθ hx hδ
    exact ⟨t - r, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rwa [← hθ.map_add, sub_add_cancel]⟩
  refine ⟨⟨hsheet, ?_⟩, fun ε hε => ⟨hsheet, ?_⟩⟩
  · obtain ⟨t, ht, hneg⟩ := key 1 one_pos
    exact ⟨t, by linarith [ht.2, hr.1], hneg⟩
  · obtain ⟨t, ht, hneg⟩ := key (T - r + ε) (by linarith [hε.1])
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2, hr.1]⟩, hneg⟩

/-- **The germ is an equivalence into the basin**: the points are moved back along their orbits. -/
theorem isGroupoidEquiv_entryGerm {ε : ℝ} (hε : 0 < ε) :
    IsGroupoidEquiv (Subtype.val ⁻¹' entryGerm P φ θ ε : Set (openSheet P φ))
      (Subtype.val ⁻¹' entryBasin P φ θ) := by
  classical
  let r : I × N → ℝ := fun p => (p.1 : ℝ) * min 0 (entryTime P θ p.2 + ε / 2)
  have hr : ∀ u, ∀ x ∈ entryBasin P φ θ, r (u, x) ∈ Ioc (entryTime P θ x) 0 := fun u x hx => by
    obtain ⟨hT, -⟩ := entryTime_spec hφ hs hθ hx
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos u.2.1 (min_le_left _ _)⟩
    show entryTime P θ x < (u : ℝ) * min 0 (entryTime P θ x + ε / 2)
    rcases le_total 0 (entryTime P θ x + ε / 2) with h | h
    · rw [min_eq_left h, mul_zero]; exact hT
    · rw [min_eq_right h]; nlinarith [u.2.1, u.2.2]
  let step : I × openSheet P φ → openSheet P φ := fun p =>
    if hp : (p.2 : N) ∈ entryBasin P φ θ then
      ⟨θ (r (p.1, p.2)) p.2, (flow_mem_entryBasin hφ hs hθ hp (hr p.1 _ hp)).1.1⟩
    else p.2
  have hstep : ∀ u (x : openSheet P φ), (x : N) ∈ entryBasin P φ θ →
      (step (u, x) : N) = θ (r (u, x)) x := fun u x hx => by simp only [step, dif_pos hx]
  refine IsGroupoidEquiv.of_push (fun x hx => entryGerm_subset_entryBasin P φ θ ε hx) step
    ?_ (fun x hx => Subtype.ext ?_) (fun u x hx => ?_) (fun u x hx => ?_) fun x hx => ?_
  · refine (IsInducing.subtypeVal.continuousOn_iff).2 (ContinuousOn.congr ?_ fun p hp =>
      hstep p.1 p.2 hp.2)
    have hE : ContinuousOn (fun p : I × openSheet P φ => entryTime P θ p.2)
        (univ ×ˢ (Subtype.val ⁻¹' entryBasin P φ θ)) :=
      (continuousOn_entryTime hφ hs hθ).comp
        (continuous_subtype_val.comp continuous_snd).continuousOn fun p hp => hp.2
    exact hθ.continuous.comp_continuousOn
      ((((continuous_subtype_val.comp continuous_fst).continuousOn).mul
        (continuousOn_const.inf (hE.add continuousOn_const))).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousOn)
  · rw [hstep 0 x hx]
    simp [r, hθ.map_zero]
  · show (step (u, x) : N) ∈ entryBasin P φ θ
    rw [hstep u x hx]
    exact (flow_mem_entryBasin hφ hs hθ hx (hr u _ hx)).1
  · have hxB := entryGerm_subset_entryBasin P φ θ ε hx
    show (step (u, x) : N) ∈ entryGerm P φ θ ε
    rw [hstep u x hxB]
    refine (flow_mem_entryBasin hφ hs hθ hxB (hr u _ hxB)).2 ε ⟨?_, by linarith [(hr u _ hxB).1]⟩
    obtain ⟨-, t, ht, hneg⟩ := hx
    have := le_csSup ⟨0, fun u hu => hu.1⟩
      (show t ∈ {t | t ≤ 0 ∧ P.height (θ t x) ≤ 0} from ⟨ht.2.le, hneg.le⟩)
    linarith [ht.1, (hr u _ hxB).2, show t ≤ entryTime P θ x from this]
  · show (step (1, x) : N) ∈ entryGerm P φ θ ε
    rw [hstep 1 x hx]
    refine (flow_mem_entryBasin hφ hs hθ hx (hr 1 _ hx)).2 ε ⟨?_, by linarith [(hr 1 _ hx).1]⟩
    simp only [r, Icc.coe_one, one_mul]
    linarith [min_le_right (0 : ℝ) (entryTime P θ x + ε / 2)]

/-- The germs are inside the low germs. -/
theorem exists_entryGerm_subset {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, entryGerm P φ θ ε ⊆ openSheet P φ ∩ sideGerm P.height s η := by
  have hhc := P.isCompactSide.contMDiff.continuous
  set K : Set N := {q | P.height q = 0 ∧ φ q = 1 ∧ s q ≤ 0}
  have hK : IsCompact K := ((isClosed_eq hhc continuous_const).inter
    ((isClosed_eq hφ.contMDiff.continuous continuous_const).inter
      (isClosed_le hs.continuous continuous_const))).isCompact
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ q ∈ K, P.height (θ u q) < η ∧ s (θ u q) < η := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    refine Filter.Eventually.and ?_ ?_
    · exact (hhc.comp hθ.continuous).continuousAt.eventually
        (eventually_lt_nhds (by simpa [hθ.map_zero, hq.1] using hη))
    · exact (hs.continuous.comp hθ.continuous).continuousAt.eventually
        (eventually_lt_nhds (by simpa [hθ.map_zero] using hq.2.2.trans_lt hη))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun ε' hε' x hx => ⟨hx.1, hx.1.1, ?_⟩⟩
  have hxB := entryGerm_subset_entryBasin P φ θ ε' hx
  obtain ⟨hT, hrim, hsT, -⟩ := entryTime_spec hφ hs hθ hxB
  obtain ⟨-, t, ht, hneg⟩ := hx
  have hle : t ≤ entryTime P θ x := le_csSup ⟨0, fun u hu => hu.1⟩ ⟨ht.2.le, hneg.le⟩
  have h := hball (y := -entryTime P θ x) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_neg hT]; linarith [ht.1])
    (θ (entryTime P θ x) x) ⟨hrim.1, hrim.2, hsT.le⟩
  rwa [← hθ.map_add, neg_add_cancel, hθ.map_zero] at h

omit [T2Space N] in
/-- The low germs are inside the germs. -/
theorem exists_sideGerm_subset_entryGerm {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η ≤ η₀, openSheet P φ ∩ sideGerm P.height s η ⊆ entryGerm P φ θ ε := by
  have hhc := P.isCompactSide.contMDiff.continuous
  set W : Set N := ⋃ t ∈ Ioo (-ε) 0, {x | P.height (θ t x) < 0}
  have hW : IsOpen W := isOpen_biUnion fun t _ => isOpen_lt
    (hhc.comp (hθ.continuous.comp (continuous_const.prodMk continuous_id))) continuous_const
  have hKW : ∀ q ∈ P.rim φ, s q ≤ 0 → q ∈ W := fun q hq hsq => by
    have h : ∀ᶠ t in 𝓝[<] (0 : ℝ), P.height (θ t q) < 0 := by
      rcases hsq.lt_or_eq with hlt | heq
      · exact eventually_neg_before hθ hq hlt
      · exact (G.eventually_neg hφ hs hθ hq.1 hq.2 heq).filter_mono
          (nhdsWithin_mono _ fun t (ht : t < 0) => ne_of_lt ht)
    obtain ⟨t, ht, ht'⟩ := (h.and (Ioo_mem_nhdsLT (neg_lt_zero.2 hε))).exists
    exact mem_biUnion ht' ht
  have hC : IsCompact (P.sheet φ \ W) :=
    (((isClosed_le continuous_const hhc).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)).sdiff hW).isCompact
  have hpos : ∀ x ∈ P.sheet φ \ W, 0 < max (P.height x) (s x) := fun x hx => by
    by_contra! h
    exact hx.2 (hKW x ⟨le_antisymm ((le_max_left _ _).trans h) hx.1.1, hx.1.2⟩
      ((le_max_right _ _).trans h))
  obtain ⟨η₀, hη₀, hmin⟩ : ∃ η₀ > 0, ∀ x ∈ P.sheet φ \ W, η₀ ≤ max (P.height x) (s x) := by
    rcases (P.sheet φ \ W).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn h (hhc.max hs.continuous).continuousOn
      exact ⟨_, hpos x hx, hmin⟩
  refine ⟨η₀, hη₀, fun η hη x hx => ⟨hx.1, ?_⟩⟩
  have hxW : x ∈ W := by_contra fun h =>
    (hmin x ⟨⟨hx.1.1.le, hx.1.2⟩, h⟩).not_gt ((max_lt hx.2.2.1 hx.2.2.2).trans_le hη)
  simpa [W] using hxW

end FarFloer.FibredDetection

end
