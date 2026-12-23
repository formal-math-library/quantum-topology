import Canon.CobordismLow.DimensionOne.Proofs.Circles.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection

/-!
# Critical times and compact pieces

The time has no extremum on a member at a point where the tangent line projects onto the times.
Hence the critical points of a family, and with them all compact pieces of its members,
lie strictly between the first and the last interval, over a compact part of the box.  A point of
a member has a neighbourhood in which the members are connected, so a compact piece containing
one point of it there contains all.

## Main definitions

* `CobordismLow.DimensionOne.criticalPoints`: the points where the time is critical.

## Main results

* `CobordismLow.DimensionOne.exists_gt_and_lt_of_surjects`: no extremum at a regular point.
* `CobordismLow.DimensionOne.time_mem_Ioo_of_isCompact_piece`: where compact pieces lie.
* `CobordismLow.DimensionOne.isCompact_criticalPoints`.
* `CobordismLow.DimensionOne.exists_nhds_joined`: connected neighbourhoods in the members.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- The points of a family at which the tangent line does not project onto the times. -/
def criticalPoints (σ : BordismFamily 1 m k a.len) : Set (Point 1 a.len) :=
  {p | p ∈ σ.total ∧ ¬ SurjectsOntoTimesFrom (verticalTangent σ.total p) 0}

variable (σ : BordismFamily 1 m k a.len)

/-- A time is regular at a parameter exactly when no critical point there has this time. -/
theorem isRegularTime_iff {s : Canon.TopologicalSimplex a.len} {t : ℝ} :
    IsRegularTime σ s t ↔ ∀ p ∈ criticalPoints σ, p.2 = s → p.1.2 0 ≠ t := by
  refine ⟨fun h p hp hs ht => ?_, fun h e he ht => by_contra fun hn => h (e, s) ⟨he, hn⟩ rfl ht⟩
  subst hs
  exact hp.2 (h p.1 hp.1 ht)

/-- At a critical point the time lies in none of the intervals. -/
theorem notMem_Icc_of_mem_criticalPoints {p : Point 1 a.len} (hp : p ∈ criticalPoints σ)
    (j : Fin (k 0 + 1)) :
    p.1.2 0 ∉ Icc ((σ.intervals 0).lo j p.2) ((σ.intervals 0).hi j p.2) :=
  fun h => hp.2 (σ.isBordismFamily_total.submersive p hp.1 0 j h)

/-- A critical time lies strictly between the first and the last interval. -/
theorem time_mem_Ioo_of_mem_criticalPoints {p : Point 1 a.len} (hp : p ∈ criticalPoints σ) :
    p.1.2 0 ∈ Ioo ((σ.intervals 0).hi 0 p.2) ((σ.intervals 0).lo (Fin.last _) p.2) := by
  obtain ⟨h₁, h₂⟩ : p.1.2 0 ∈ Ioo _ _ := σ.isBordismFamily_total.mem_box p hp.1 0
  exact ⟨lt_of_not_ge fun h => notMem_Icc_of_mem_criticalPoints σ hp 0 ⟨h₁.le, h⟩,
    lt_of_not_ge fun h => notMem_Icc_of_mem_criticalPoints σ hp _ ⟨h, h₂.le⟩⟩

/-- Near a point with surjective tangent line the member takes every nearby time. -/
theorem eventually_exists_time {p : Point 1 a.len} (hp : p ∈ σ.total)
    (hs : SurjectsOntoTimesFrom (verticalTangent σ.total p) 0) {W : Set (Point 1 a.len)}
    (hW : W ∈ 𝓝 p) :
    ∀ᶠ x in 𝓝 (p.1.2 0, p.2), ∃ q ∈ W, q ∈ σ.total ∧ q.1.2 0 = x.1 ∧ q.2 = x.2 := by
  have h : ∀ w : Fin 1 → ℝ, ∃ v ∈ verticalTangent σ.total p, v.2 = w := fun w =>
    let ⟨v, hv, hvw⟩ := hs w
    ⟨v, hv, funext fun i => by rw [Subsingleton.elim i 0, hvw 0 le_rfl]⟩
  have hc : Continuous fun x : ℝ × Canon.TopologicalSimplex a.len =>
      ((fun _ => x.1 : Fin 1 → ℝ), x.2) :=
    (continuous_pi fun _ => continuous_fst).prodMk continuous_snd
  have he : timeParam p = ((fun _ => p.1.2 0 : Fin 1 → ℝ), p.2) :=
    Prod.ext (funext fun i => congrArg p.1.2 (Subsingleton.elim i 0)) rfl
  have := hc.tendsto (p.1.2 0, p.2)
  rw [← he] at this
  filter_upwards [this (σ.isBordismFamily_total.image_timeParam_mem_nhds hp h hW)] with x hx
  obtain ⟨q, ⟨hqW, hq⟩, hqx⟩ := hx
  exact ⟨q, hqW, hq, congrFun (congrArg Prod.fst hqx) 0, congrArg Prod.snd hqx⟩

/-- In every neighbourhood of a point with surjective tangent line the member has points of
larger and of smaller time. -/
theorem exists_gt_and_lt_of_surjects {s : Canon.TopologicalSimplex a.len}
    {e : Canon.Bordism.Ambient 1} (he : e ∈ memberAt σ s)
    (hs : SurjectsOntoTimesFrom (verticalTangent σ.total (e, s)) 0)
    {U : Set (Canon.Bordism.Ambient 1)} (hU : U ∈ 𝓝 e) :
    (∃ x ∈ U ∩ memberAt σ s, e.2 0 < x.2 0) ∧ ∃ x ∈ U ∩ memberAt σ s, x.2 0 < e.2 0 := by
  have hW : Prod.fst ⁻¹' U ∈ 𝓝 ((e, s) : Point 1 a.len) := continuousAt_fst.preimage_mem_nhds hU
  have h := ((continuous_id.prodMk continuous_const).tendsto (e.2 0)).eventually
    (eventually_exists_time σ he hs hW)
  obtain ⟨t, ht, ⟨q, hqU, hq, hqt, hqs⟩⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (e.2 0))).and (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t', ht', ⟨q', hqU', hq', hqt', hqs'⟩⟩ :=
    ((eventually_mem_nhdsWithin (s := Iio (e.2 0))).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨q.1, ⟨hqU, show (q.1, s) ∈ σ.total by rw [← show q.2 = s from hqs]; exact hq⟩,
    hqt.symm ▸ ht⟩, ⟨q'.1,
    ⟨hqU', show (q'.1, s) ∈ σ.total by rw [← show q'.2 = s from hqs']; exact hq'⟩,
    hqt'.symm ▸ ht'⟩⟩

/-- Where the time is greatest or least on a compact piece it is critical. -/
theorem mem_criticalPoints_of_isMinMax {s : Canon.TopologicalSimplex a.len}
    {U : Set (Canon.Bordism.Ambient 1)} (hU : IsOpen U) {e : Canon.Bordism.Ambient 1}
    (he : e ∈ U ∩ memberAt σ s)
    (h : (∀ x ∈ U ∩ memberAt σ s, x.2 0 ≤ e.2 0) ∨ ∀ x ∈ U ∩ memberAt σ s, e.2 0 ≤ x.2 0) :
    (e, s) ∈ criticalPoints σ := by
  refine ⟨he.2, fun hs => ?_⟩
  obtain ⟨⟨x, hx, hlt⟩, ⟨y, hy, hgt⟩⟩ :=
    exists_gt_and_lt_of_surjects σ he.2 hs (hU.mem_nhds he.1)
  rcases h with h | h
  exacts [hlt.not_ge (h x hx), hgt.not_ge (h y hy)]

/-- The time is continuous on the ambient space. -/
theorem continuous_time : Continuous fun e : Canon.Bordism.Ambient 1 => e.2 0 :=
  (continuous_apply 0).comp continuous_snd

/-- A compact piece of a member lies strictly between the first and the last interval. -/
theorem time_mem_Ioo_of_isCompact_piece {s : Canon.TopologicalSimplex a.len}
    {U : Set (Canon.Bordism.Ambient 1)} (hU : IsOpen U) (hc : IsCompact (U ∩ memberAt σ s))
    {e : Canon.Bordism.Ambient 1} (he : e ∈ U ∩ memberAt σ s) :
    e.2 0 ∈ Ioo ((σ.intervals 0).hi 0 s) ((σ.intervals 0).lo (Fin.last _) s) := by
  obtain ⟨x, hx, hxm⟩ := hc.exists_isMaxOn ⟨e, he⟩ continuous_time.continuousOn
  obtain ⟨y, hy, hym⟩ := hc.exists_isMinOn ⟨e, he⟩ continuous_time.continuousOn
  have h₁ := time_mem_Ioo_of_mem_criticalPoints σ
    (mem_criticalPoints_of_isMinMax σ hU hx (Or.inl hxm))
  have h₂ := time_mem_Ioo_of_mem_criticalPoints σ
    (mem_criticalPoints_of_isMinMax σ hU hy (Or.inr hym))
  exact ⟨h₂.1.trans_le (hym he), (hxm he).trans_lt h₁.2⟩

/-- The points of a family with time between the first and the last interval. -/
def window : Set (Point 1 a.len) :=
  {p | p ∈ σ.total ∧
    p.1.2 0 ∈ Icc ((σ.intervals 0).hi 0 p.2) ((σ.intervals 0).lo (Fin.last _) p.2)}

/-- A time between the first and the last interval is an average of their centres. -/
theorem mem_range_of_mem_window {p : Point 1 a.len} (hp : p ∈ window σ) :
    timeParam p ∈ range fun x : unitInterval × Canon.TopologicalSimplex a.len =>
      (((fun _ => (1 - (x.1 : ℝ)) * (((σ.intervals 0).lo 0 x.2 + (σ.intervals 0).hi 0 x.2) / 2) +
        x.1 * (((σ.intervals 0).lo (Fin.last _) x.2 + (σ.intervals 0).hi (Fin.last _) x.2) / 2)) :
          Fin 1 → ℝ), x.2) := by
  obtain ⟨-, h₁, h₂⟩ := hp
  have h₃ := (σ.intervals 0).lo_lt_hi 0 p.2
  have h₄ := (σ.intervals 0).lo_lt_hi (Fin.last _) p.2
  set A := ((σ.intervals 0).lo 0 p.2 + (σ.intervals 0).hi 0 p.2) / 2 with hA
  set B := ((σ.intervals 0).lo (Fin.last _) p.2 + (σ.intervals 0).hi (Fin.last _) p.2) / 2 with hB
  have hAB : 0 < B - A := by linarith
  refine ⟨(⟨(p.1.2 0 - A) / (B - A), div_nonneg (by linarith) hAB.le,
    (div_le_one hAB).2 (by linarith)⟩, p.2), Prod.ext (funext fun i => ?_) rfl⟩
  rw [Subsingleton.elim i 0]
  change (1 - (p.1.2 0 - A) / (B - A)) * A + (p.1.2 0 - A) / (B - A) * B = p.1.2 0
  field_simp
  ring

/-- The part of a family between the first and the last interval is compact. -/
theorem isCompact_window : IsCompact (window σ) := by
  let I := σ.intervals 0
  have hc : ∀ j s, (I.lo j s + I.hi j s) / 2 ∈ Ioo (I.lo 0 s) (I.hi (Fin.last _) s) :=
    fun j s => ⟨by linarith [I.lo_lt_hi j s, I.monotone_lo s (Fin.zero_le j)],
      by linarith [I.lo_lt_hi j s, I.monotone_hi s (Fin.le_last j)]⟩
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  let g : unitInterval × Canon.TopologicalSimplex a.len →
      (Fin 1 → ℝ) × Canon.TopologicalSimplex a.len := fun x =>
    (fun _ => (1 - (x.1 : ℝ)) * ((I.lo 0 x.2 + I.hi 0 x.2) / 2) +
      x.1 * ((I.lo (Fin.last _) x.2 + I.hi (Fin.last _) x.2) / 2), x.2)
  have hg : Continuous g := by
    have := I.continuous_lo 0
    have := I.continuous_hi 0
    have := I.continuous_lo (Fin.last _)
    have := I.continuous_hi (Fin.last _)
    fun_prop
  have hmem : range g ⊆ σ.intervals.box := by
    rintro _ ⟨⟨u, s⟩, rfl⟩ i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (convex_Ioo (𝕜 := ℝ) _ _) (hc 0 s) (hc (Fin.last _) s) (sub_nonneg.2 u.2.2) u.2.1
      (sub_add_cancel 1 _)
  have hK := σ.isBordismFamily_total.proper _ (isCompact_range hg) hmem
  refine hK.of_isClosed_subset ?_ fun p hp => ⟨hp.1, ?_⟩
  · have : window σ = (σ.total ∩ timeParam ⁻¹' range g) ∩ {p | I.hi 0 p.2 ≤ p.1.2 0} ∩
        {p | p.1.2 0 ≤ I.lo (Fin.last _) p.2} :=
      Set.ext fun p => ⟨fun hp => ⟨⟨⟨hp.1, mem_range_of_mem_window σ hp⟩, hp.2.1⟩, hp.2.2⟩,
        fun hp => ⟨hp.1.1.1, hp.1.2, hp.2⟩⟩
    rw [this]
    exact (hK.isClosed.inter (isClosed_le ((I.continuous_hi 0).comp continuous_snd)
      (continuous_time.comp continuous_fst))).inter
      (isClosed_le (continuous_time.comp continuous_fst)
        ((I.continuous_lo _).comp continuous_snd))
  · exact mem_range_of_mem_window σ hp

/-- At a point of a framed family the tangent line projects onto the times exactly when the time
of the framing vector is not zero. -/
theorem surjectsOntoTimesFrom_iff_vec {a : SimplexCategory} {T : Set (Point 1 a.len)}
    (φ : Framing T) (p : T) :
    SurjectsOntoTimesFrom (verticalTangent T p.1) 0 ↔ (φ.vec p 0).2 0 ≠ 0 := by
  rw [← φ.span_eq, show range (φ.vec p) = {φ.vec p 0} from
    ext fun v => ⟨fun ⟨i, hi⟩ => (congrArg (φ.vec p) (Subsingleton.elim 0 i)).trans hi |>.symm,
      fun h => ⟨0, h.symm⟩⟩]
  refine ⟨fun h h0 => ?_, fun h w => ?_⟩
  · obtain ⟨v, hv, hv1⟩ := h fun _ => 1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have := hv1 0 le_rfl
    simp [h0] at this
  · refine ⟨(w 0 / (φ.vec p 0).2 0) • φ.vec p 0,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun j _ => ?_⟩
    rw [Subsingleton.elim j 0]
    simp [div_mul_cancel₀ _ h]

/-- The tangent lines which project onto the times are those of an open part of a family: the
members are near such a point the values of a section of the time. -/
theorem eventually_surjectsOntoTimesFrom {p : Point 1 a.len} (hp : p ∈ σ.total)
    (hs : SurjectsOntoTimesFrom (verticalTangent σ.total p) 0) :
    ∀ᶠ q in 𝓝 p, q ∈ σ.total → SurjectsOntoTimesFrom (verticalTangent σ.total q) 0 := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  obtain ⟨q₀, rfl⟩ := exists_inclPoint (hN p hp)
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  have hne : ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {v | (v, q₀.2) ∈ inclPoint N ⁻¹' σ.total}
      q₀.1), τ v ≠ 0 := by
    obtain ⟨v, hv, hv1⟩ := hs fun _ => 1
    rw [verticalTangent_inclPoint hN] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, hw, fun h => one_ne_zero ((hv1 0 le_rfl).symm.trans h)⟩
  obtain ⟨T, π, O, W, sec, hT, hπ, hπτ, hO, hW, hqW, hsec, hval, huniq⟩ :=
    hfam.exists_graph_preserving (p := q₀) hp τ hne
  -- the time is not constant on the model line
  obtain ⟨x, hx⟩ : ∃ x : T, τ (x : (Fin N → ℝ) × (Fin 1 → ℝ)) ≠ 0 := by
    obtain ⟨v, -, hv⟩ := hne
    exact ⟨π v, by rwa [hπτ]⟩
  let pr : Point 1 a.len → ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun y => (projLinear 1 N y.1, y.2)
  have hpr : Continuous pr :=
    ((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd
  have hpq : pr (inclPoint N q₀) = q₀ := by
    change (projLinear 1 N (inclPoint N q₀).1, (inclPoint N q₀).2) = q₀
    rw [inclPoint_eq, projLinear_inclLinear]
  filter_upwards [(hW.preimage hpr).mem_nhds (show pr (inclPoint N q₀) ∈ W by rwa [hpq])]
    with q hqW' hq
  have hincl : inclPoint N (pr q) = q := inclPoint_projLinear (hN q hq)
  have hqT : pr q ∈ inclPoint N ⁻¹' σ.total := by rwa [mem_preimage, hincl]
  obtain ⟨hqO, -⟩ := huniq _ hqW' hqT
  rw [← hincl, verticalTangent_inclPoint hN,
    span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hqW' hqT]
  have hd := hsec.hasFDerivAt hqO
  have hkey : τ (fibreDeriv sec (π (pr q).1, (pr q).2) x) =
      τ (x : (Fin N → ℝ) × (Fin 1 → ℝ)) := by
    have h₁ : HasFDerivAt (fun t : T => τ (sec (t, (pr q).2)))
        (τ.comp (fibreDeriv sec (π (pr q).1, (pr q).2))) (π (pr q).1) :=
      τ.hasFDerivAt.comp _ hd
    have h₂ : HasFDerivAt (fun t : T => τ (sec (t, (pr q).2))) (τ.comp T.subtypeL)
        (π (pr q).1) := by
      refine (τ.comp T.subtypeL).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_left _).continuousAt.eventually_mem (hO.mem_nhds hqO)]
        with t ht
      rw [← hπτ, (hval _ ht).2]
      rfl
    exact congrArg (fun L : T →L[ℝ] ℝ => L x) (h₁.unique h₂)
  intro w
  refine ⟨(w 0 / τ (x : (Fin N → ℝ) × (Fin 1 → ℝ))) •
    inclLinear 1 N (fibreDeriv sec (π (pr q).1, (pr q).2) x), Submodule.smul_mem _ _
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)), fun j _ => ?_⟩
  rw [Subsingleton.elim j 0]
  change _ * τ (fibreDeriv sec (π (pr q).1, (pr q).2) x) = _
  rw [hkey, div_mul_cancel₀ _ hx]

/-- The critical points of a family form a compact set. -/
theorem isCompact_criticalPoints : IsCompact (criticalPoints σ) := by
  let G : Set (Point 1 a.len) :=
    interior {q | q ∈ σ.total → SurjectsOntoTimesFrom (verticalTangent σ.total q) 0}
  have : criticalPoints σ = window σ ∩ Gᶜ := by
    refine Subset.antisymm (fun p hp => ⟨⟨hp.1, Ioo_subset_Icc_self
      (time_mem_Ioo_of_mem_criticalPoints σ hp)⟩, fun h => hp.2 (interior_subset h hp.1)⟩)
      fun p hp => ⟨hp.1.1, fun h => hp.2 (mem_interior_iff_mem_nhds.2
        (eventually_surjectsOntoTimesFrom σ hp.1.1 h))⟩
  rw [this]
  exact (isCompact_window σ).inter_right isOpen_interior.isClosed_compl

/-- Each point of a family has an open neighbourhood in which any two points over one parameter lie
in one connected part of the member. -/
theorem exists_nhds_joined {p : Point 1 a.len} (hp : p ∈ σ.total) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, q ∈ σ.total → ∀ q' ∈ W, q' ∈ σ.total → q'.2 = q.2 →
      ∃ C, _root_.IsPreconnected C ∧ C ⊆ memberAt σ q.2 ∧ q.1 ∈ C ∧ q'.1 ∈ C := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  let pr : Point 1 a.len → ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun x => (projLinear 1 N x.1, x.2)
  have hpr : Continuous pr := ((projLinear 1 N).continuous.comp continuous_fst).prodMk
      continuous_snd
  have hincl : ∀ x ∈ σ.total, inclPoint N (pr x) = x := fun x hx => inclPoint_projLinear (hN x hx)
  obtain ⟨Φ, L, hpΦ, -, hsnd, -, -, hmem⟩ := hfam (pr p) (show inclPoint N _ ∈ σ.total by
    rwa [hincl p hp])
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (Φ.open_target.mem_nhds (Φ.map_source hpΦ))
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨v', hv'v, hv', hpv'⟩ := mem_nhds_iff.1 hv
  refine ⟨pr ⁻¹' (Φ.source ∩ Φ ⁻¹' (Metric.ball (Φ (pr p)).1 r ×ˢ v')),
    (Φ.isOpen_inter_preimage (Metric.isOpen_ball.prod hv')).preimage hpr,
    ⟨hpΦ, Metric.mem_ball_self hr, hpv'⟩, fun q hq hqT q' hq' hqT' hqq' => ?_⟩
  let D : Set ((Fin N → ℝ) × (Fin 1 → ℝ)) := Metric.ball (Φ (pr p)).1 r ∩ L
  let c : (Fin N → ℝ) × (Fin 1 → ℝ) → Canon.Bordism.Ambient 1 := fun x =>
    (inclPoint N (Φ.symm (x, q.2))).1
  have hsq : (Φ (pr q)).2 = q.2 := hsnd _ hq.1
  have htgt : ∀ x ∈ D, (x, q.2) ∈ Φ.target := fun x hx =>
    huv ⟨hru hx.1, hv'v (hsq ▸ hq.2.2)⟩
  have hfix : ∀ x ∈ Φ.source ∩ Φ ⁻¹' (Metric.ball (Φ (pr p)).1 r ×ˢ v'), x.2 = q.2 →
      inclPoint N x ∈ σ.total → (Φ x).1 ∈ D ∧ c (Φ x).1 = (inclPoint N x).1 :=
    fun x hx hx2 hxT => ⟨⟨hx.2.1, (hmem x hx.1).1 hxT⟩, congrArg (fun y => (inclPoint N y).1) (by
      rw [show ((Φ x).1, q.2) = Φ x from Prod.ext rfl ((hsnd x hx.1).trans hx2).symm,
        Φ.left_inv hx.1])⟩
  obtain ⟨h₁, e₁⟩ := hfix (pr q) hq rfl (by rwa [hincl q hqT])
  obtain ⟨h₂, e₂⟩ := hfix (pr q') hq' hqq' (by rwa [hincl q' hqT'])
  rw [hincl q hqT] at e₁
  rw [hincl q' hqT'] at e₂
  refine ⟨c '' D, ?_, ?_, ⟨_, h₁, e₁⟩, ⟨_, h₂, e₂⟩⟩
  · refine (((convex_ball _ r).inter L.convex).isPreconnected).image c ?_
    exact (continuous_fst.comp (continuous_inclPoint N)).comp_continuousOn
      (Φ.symm.continuousOn.comp (Continuous.prodMk_left q.2).continuousOn htgt)
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := htgt x hx
    have h2 : (Φ.symm (x, q.2)).2 = q.2 := by rw [← hsnd _ (Φ.map_target hx'), Φ.right_inv hx']
    change ((inclPoint N (Φ.symm (x, q.2))).1, q.2) ∈ σ.total
    rw [show ((inclPoint N (Φ.symm (x, q.2))).1, q.2) = inclPoint N (Φ.symm (x, q.2)) from
      Prod.ext rfl h2.symm]
    exact (hmem _ (Φ.map_target hx')).2 (by rw [Φ.right_inv hx']; exact hx.2)

/-- A connected part of a member meeting a compact piece lies in it. -/
theorem subset_piece {s : Canon.TopologicalSimplex a.len} {U : Set (Canon.Bordism.Ambient 1)}
    (hU : IsOpen U) (hc : IsCompact (U ∩ memberAt σ s)) {C : Set (Canon.Bordism.Ambient 1)}
    (hC : _root_.IsPreconnected C) (hCM : C ⊆ memberAt σ s) (hne : (C ∩ U).Nonempty) :
    C ⊆ U ∩ memberAt σ s := fun x hx => by
  by_contra hxP
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, hzU, hzc⟩ := hC U (U ∩ memberAt σ s)ᶜ hU hc.isClosed.isOpen_compl
    (fun z _ => (em (z ∈ U)).imp id fun h h' => h h'.1) ⟨y, hy⟩ ⟨x, hx, hxP⟩
  exact hzc ⟨hzU, hCM hz⟩

end CobordismLow.DimensionOne
