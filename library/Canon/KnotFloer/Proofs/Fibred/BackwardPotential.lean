/-
The potential of a cocycle carried backwards to the entering part of the edge.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Exits
import Canon.KnotFloer.Proofs.Fibred.CoverBox

/-!
# The backward potential

An orbit that leaves the open side backwards enters there a given neighbourhood `U` of the
entering part of the edge.  If a cocycle modulo two on the cover is trivial on the paths over `U`,
its values on the lifts of the orbit segments back to an entering time give a potential on the
points over those orbits, zero over the entering points themselves.

## Main results

* `FarFloer.FibredDetection.exists_isEntryTime`
* `FarFloer.FibredDetection.exists_backwardPotential`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured unitInterval
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : ℝ → N → N}
  {ψ : N → ℂ} {U : Set N}

/-- The orbit of `x` stays in the open side back to the time `t`, and from some earlier time, at
which it is outside, it stays in `U` up to `t`. -/
def IsEntryTime (h : N → ℝ) (φ : ℝ → N → N) (U : Set N) (x : N) (t : ℝ) : Prop :=
  t ≤ 0 ∧ (∀ u ∈ Icc t 0, 0 < h (φ u x)) ∧ ∃ a < t, h (φ a x) < 0 ∧ ∀ u ∈ Icc a t, φ u x ∈ U

/-- The points of the cover over points with an entering time. -/
def entrySet (h : N → ℝ) (ψ : N → ℂ) (φ : ℝ → N → N) (U : Set N) : Set (N × ℝ) :=
  {q ∈ sideCover h ψ | ∃ t, IsEntryTime h φ U q.1 t}

/-- Nearby points have the same entering time. -/
theorem eventually_isEntryTime {X : N → EuclideanSpace ℝ (Fin 3)} (hφ : IsFlowOf φ X)
    (hh : Continuous h) (hU : IsOpen U) {x : N} {t : ℝ} (ht : IsEntryTime h φ U x t) :
    ∀ᶠ y in 𝓝 x, IsEntryTime h φ U y t := by
  obtain ⟨ht0, hin, a, ha, hneg, hUa⟩ := ht
  have hc : Continuous fun p : N × ℝ => φ p.2 p.1 :=
    hφ.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
  have h1 : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc t 0, 0 < h (φ u y) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (hh.comp hc).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hin u hu))
  have h2 : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc a t, φ u y ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hUa u hu))
  have h3 : ∀ᶠ y in 𝓝 x, h (φ a y) < 0 :=
    (hh.comp (hφ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
      |>.eventually (eventually_lt_nhds hneg)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact ⟨ht0, hy1, a, ha, hy3, hy2⟩

variable [T2Space N] [CompactSpace N] (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field)

include hh hs hφ in
/-- A point of the open side on no disc out of a zero has an entering time. -/
theorem exists_isEntryTime (hU : IsOpen U) (hedge : ∀ y, h y = 0 → s y < 0 → y ∈ U) {x : N}
    (hx : 0 < h x) (hlow : ∀ k, x ∉ unstableIn h F.field (F.low k))
    (hhigh : ∀ j, x ∉ unstableIn h F.field (F.high j)) : ∃ t, IsEntryTime h φ U x t := by
  obtain ⟨b, hb, hneg⟩ := F.exists_neg_backward hh hs hφ hx hlow hhigh
  have hE := F.isEdgeFlow hh hs hφ
  have hc : Continuous fun u => h (φ u x) := hh.contMDiff.continuous.comp (hE.continuous_orbit x)
  set Z := {u ∈ Icc b 0 | h (φ u x) ≤ 0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨T, hT, hmax⟩ :=
    hZ.exists_isMaxOn ⟨b, ⟨⟨le_rfl, hb.le⟩, hneg.le⟩⟩ continuous_id.continuousOn
  have hpos : ∀ u ∈ Ioc T 0, 0 < h (φ u x) := fun u hu => not_le.1 fun hle =>
    (hmax (a := u) ⟨⟨hT.1.1.trans hu.1.le, hu.2⟩, hle⟩).not_gt hu.1
  have hT0 : T < 0 := hT.1.2.lt_of_ne fun e => by
    have := hT.2
    rw [e, hφ.map_zero] at this
    linarith
  have hTz : h (φ T x) = 0 := by
    refine le_antisymm hT.2 (isClosed_Ici.mem_of_tendsto
      (hc.continuousWithinAt (s := Ioi T) (x := T)) ?_)
    filter_upwards [Ioo_mem_nhdsGT hT0] with u hu using (hpos u ⟨hu.1, hu.2.le⟩).le
  have hsT : s (φ T x) < 0 := not_le.1 fun hle => by
    obtain ⟨w, hw, hwm⟩ := ((hE.eventually_neg_after hTz hle).and
      (Ioo_mem_nhdsGT (neg_pos.2 hT0))).exists
    rw [← hφ.map_add] at hw
    exact hw.not_gt (hpos _ ⟨by linarith [hwm.1], by linarith [hwm.2]⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hE.continuous_orbit x).continuousAt.preimage_mem_nhds (hU.mem_nhds (hedge _ hTz hsT)))
  obtain ⟨w, hw, hwm⟩ := ((hE.eventually_neg_before hTz hsT.le).and
    (Ioo_mem_nhdsLT (show -ε / 2 < 0 by linarith))).exists
  set τ := min (ε / 2) (-T)
  have hτ : 0 < τ := lt_min (half_pos hε) (neg_pos.2 hT0)
  refine ⟨T + τ, by linarith [min_le_right (ε / 2) (-T)], fun u hu =>
    hpos u ⟨by linarith [hu.1], hu.2⟩, w + T, by linarith [hwm.2], ?_, fun u hu => hball ?_⟩
  · rwa [hφ.map_add]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hwm.1, min_le_left (ε / 2) (-T)]

/-- The value of the cocycle on a lifted orbit segment from an entering time to `q`. -/
def EntryValue (Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)) (h : N → ℝ) (ψ : N → ℂ)
    (φ : ℝ → N → N) (U : Set N) (q : N × ℝ) (c : ZMod 2) : Prop :=
  ∃ t, IsEntryTime h φ U q.1 t ∧ ∃ g : C(ℝ, N × ℝ), (∀ u, g u ∈ sideCover h ψ) ∧
    (∀ u ∈ Icc t 0, (g u).1 = φ u q.1) ∧ g 0 = q ∧
      Multiplicative.toAdd (Φ _ _ ((Path.segment t 0).map g.continuous)) = c

variable {Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)}
  (hΦ : IsCocycleOn (sideCover h ψ) Φ)
  (hΦU : ∀ (a b : N × ℝ) (p : Path a b), (∀ u, p u ∈ sideCover h ψ ∧ (p u).1 ∈ U) → Φ a b p = 1)

include hΦ hΦU in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡 3) ∞ N] in
/-- The value does not depend on the entering time or on the lift. -/
theorem EntryValue.eq {q : N × ℝ} {c c' : ZMod 2} (h1 : EntryValue Φ h ψ φ U q c)
    (h2 : EntryValue Φ h ψ φ U q c') : c = c' := by
  obtain ⟨t, ht, g, hg, hgf, hg0, rfl⟩ := h1
  obtain ⟨t', ht', g', hg', hgf', hg0', rfl⟩ := h2
  wlog htt : t ≤ t' generalizing t t' g g'
  · exact (this t' ht' g' hg' hgf' hg0' t ht g hg hgf hg0 (le_of_not_ge htt)).symm
  obtain ⟨ht0, hin, -⟩ := ht
  obtain ⟨ht0', -, a, ha, hneg, hUa⟩ := ht'
  have hat : a < t := not_le.1 fun hle => (hin a ⟨hle, by linarith⟩).not_gt hneg
  have hEq : EqOn g g' (Icc t' 0) :=
    eq_of_sideCover_lift isPreconnected_Icc g.continuous.continuousOn g'.continuous.continuousOn
      (fun u _ => hg u) (fun u _ => hg' u)
      (fun u hu => (hgf u ⟨htt.trans hu.1, hu.2⟩).trans (hgf' u hu).symm)
      (show (0 : ℝ) ∈ Icc t' 0 from ⟨ht0', le_rfl⟩) (hg0.trans hg0'.symm)
  have hseg : ∀ {x y : ℝ}, x ≤ y → ∀ u, Path.segment x y u ∈ Icc x y := fun {x y} hxy u => by
    rw [← segment_eq_Icc hxy, ← Path.range_segment]
    exact mem_range_self u
  have hsplit := hΦ.map_eq g hg (Path.segment t 0)
    ((Path.segment t t').trans (Path.segment t' 0))
  rw [hΦ.map_trans g hg, hΦU _ _ ((Path.segment t t').map g.continuous) fun u => ⟨hg _, by
    show (g (Path.segment t t' u)).1 ∈ U
    have hu := hseg htt u
    rw [hgf _ ⟨hu.1, hu.2.trans ht0'⟩]
    exact hUa _ ⟨hat.le.trans hu.1, hu.2⟩⟩, one_mul] at hsplit
  rw [hsplit, VanKampen.congr_of_forall_eq Φ ((Path.segment t' 0).map g.continuous)
    ((Path.segment t' 0).map g'.continuous) fun u => hEq (hseg ht0' u)]

include hh hφ hΦ hΦU in
omit [CompactSpace N] [T2Space N] in
/-- **The backward potential.** A cocycle trivial over `U` has a potential on the points with an
entering time, zero where that time is zero, and these points are joined to points over `U`. -/
theorem exists_backwardPotential (hψ : ContinuousOn ψ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) (hU : IsOpen U) :
    (∀ q ∈ entrySet h ψ φ U, entrySet h ψ φ U ∈ 𝓝[sideCover h ψ] q ∧
      ∃ q', q'.1 ∈ U ∧ JoinedIn (sideCover h ψ) q q') ∧
    ∃ G, IsPotentialOn Φ (entrySet h ψ φ U) G ∧
      ∀ q ∈ sideCover h ψ, IsEntryTime h φ U q.1 0 → G q = 0 := by
  classical
  have hc : Continuous fun p : ℝ × N => φ p.1 p.2 := hφ.contMDiff.continuous
  have hex : ∀ q ∈ entrySet h ψ φ U, ∃ c, EntryValue Φ h ψ φ U q c := by
    rintro ⟨x, τ⟩ ⟨hq, t, ht⟩
    have hk : ∀ u, max t (min u 0) ∈ Icc t 0 := fun u =>
      ⟨le_max_left _ _, max_le ht.1 (min_le_right _ _)⟩
    obtain ⟨g, hg0, hg⟩ := exists_sideCover_lift hψ hn
      (⟨fun u => φ (max t (min u 0)) x, hc.comp
        ((continuous_const.max (continuous_id.min continuous_const)).prodMk continuous_const)⟩ :
        C(ℝ, N)) (fun u => ht.2.1 _ (hk u)) 0 (t₀ := τ)
      (by simpa [hφ.map_zero, max_eq_right ht.1] using hq)
    refine ⟨_, t, ht, g, fun u => (hg u).1, fun u hu => ?_, ?_, rfl⟩
    · rw [(hg u).2]
      simp [min_eq_left hu.2, max_eq_right hu.1]
    · simpa [hφ.map_zero, max_eq_right ht.1] using hg0
  refine ⟨fun q hq => ⟨?_, ?_⟩, fun q => if hq : q ∈ entrySet h ψ φ U then (hex q hq).choose else 0,
    ?_, fun q hq h0 => ?_⟩
  · obtain ⟨-, t, ht⟩ := hq
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually
      (eventually_isEntryTime hφ hh.contMDiff.continuous hU ht)), self_mem_nhdsWithin]
      with y hy hys
    exact ⟨hys, t, hy⟩
  · obtain ⟨c, t, ht, g, hg, hgf, hg0, -⟩ := hex q hq
    refine ⟨g t, ?_, ⟨((Path.segment t 0).map g.continuous).symm.cast hg0.symm rfl, fun u => hg _⟩⟩
    rw [hgf t ⟨le_rfl, ht.1⟩]
    obtain ⟨-, -, a, ha, -, hUa⟩ := ht
    exact hUa t ⟨ha.le, le_rfl⟩
  swap
  · have hq' : q ∈ entrySet h ψ φ U := ⟨hq, 0, h0⟩
    simp only [dif_pos hq']
    refine EntryValue.eq hΦ hΦU (hex q hq').choose_spec
      ⟨0, h0, ContinuousMap.const ℝ q, fun _ => hq, fun u hu => ?_, rfl, ?_⟩
    · rw [le_antisymm hu.2 hu.1, hφ.map_zero]
      rfl
    · rw [hΦ.of_forall_eq_const hq _ fun _ => rfl, toAdd_one]
  refine isPotentialOn_of_local hΦ (fun q hq => hq.1) ?_
  rintro ⟨x, τ⟩ ⟨hq, t, ht⟩
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (show e.target ∩ e.symm ⁻¹'
      {y | IsEntryTime h φ U y t} ∈ 𝓝 (e x) from
    inter_mem (e.open_target.mem_nhds (e.map_source hxs))
    ((e.continuousAt_symm (e.map_source hxs)).preimage_mem_nhds (by
      rw [e.left_inv hxs]; exact eventually_isEntryTime hφ hh.contMDiff.continuous hU ht)))
  set C := Metric.ball (e x) ε
  have hposC : ∀ z ∈ C, 0 < h (e.symm z) := fun z hz => by
    simpa [hφ.map_zero] using (hsub hz).2.2.1 0 ⟨ht.1, le_rfl⟩
  obtain ⟨f, hfc, hf0, hf, -, hnb⟩ := exists_coverBox hψ hn (e := e) (convex_ball (e x) ε)
    Metric.isOpen_ball (fun z hz => (hsub hz).1) hposC (Metric.mem_ball_self hε) (t₀ := τ)
    (by rw [e.left_inv hxs]; exact hq)
  rw [e.left_inv hxs] at hf0
  have : ContractibleSpace C := (convex_ball _ _).contractibleSpace ⟨_, Metric.mem_ball_self hε⟩
  have : LocallyPathConnectedSpace C := (convex_ball _ _).locallyPathConnectedSpace
  have hk : ∀ u, max t (min u 0) ∈ Icc t 0 := fun u =>
    ⟨le_max_left _ _, max_le ht.1 (min_le_right _ _)⟩
  let b : C(C × ℝ, N) := ⟨fun p => φ (max t (min p.2 0)) (e.symm p.1), hc.comp
    ((continuous_const.max (continuous_snd.min continuous_const)).prodMk
      (e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_fst)
        fun p => (hsub p.1.2).1))⟩
  have hb0 : ∀ z : C, b (z, 0) = e.symm z := fun z => by
    simp [b, max_eq_right ht.1, hφ.map_zero]
  obtain ⟨g, hg0, hg⟩ := exists_sideCover_lift hψ hn b
    (fun p => (hsub p.1.2).2.2.1 _ (hk p.2)) (⟨e x, Metric.mem_ball_self hε⟩, 0) (t₀ := τ)
    (by rw [hb0, e.left_inv hxs]; exact hq)
  rw [hb0, e.left_inv hxs] at hg0
  have hgf : ∀ z : C, g (z, 0) = f z := by
    have := eq_of_sideCover_lift (Z := C) (h := h) (ψ := ψ) isPreconnected_univ
      (f := fun z : C => g (z, 0)) (g := fun z : C => f z)
      (by fun_prop) (hfc.comp_continuous continuous_subtype_val fun z => z.2).continuousOn
      (fun z _ => (hg _).1) (fun z _ => (hf z z.2).1)
      (fun z _ => by rw [(hg _).2, hb0, (hf z z.2).2]) (mem_univ ⟨e x, Metric.mem_ball_self hε⟩)
      (hg0.trans hf0.symm)
    exact fun z => this (mem_univ z)
  have hval : ∀ z : C, EntryValue Φ h ψ φ U (f z)
      (Multiplicative.toAdd
        (Φ _ _ (((Path.refl z).prod (Path.segment t 0)).map g.continuous))) := by
    intro z
    have hz1 : (f z).1 = e.symm z := (hf z z.2).2
    refine ⟨t, by rw [hz1]; exact (hsub z.2).2,
      ⟨fun u => g (z, u), g.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun u => (hg _).1, fun u hu => ?_, hgf z, ?_⟩
    · show (g (z, u)).1 = _
      rw [(hg _).2, hz1]
      simp [b, min_eq_left hu.2, max_eq_right hu.1]
    · exact congrArg _ (VanKampen.congr_of_forall_eq Φ _ _ fun _ => rfl)
  refine ⟨f '' C, nhdsWithin_mono _ (fun y hy => hy.1)
    (by simpa only [hf0] using hnb C subset_rfl Metric.isOpen_ball _ (Metric.mem_ball_self hε)),
    fun a b' p hp => ?_⟩
  have hpz : ∀ u, (p u).1 ∈ e.source ∧ e (p u).1 ∈ C ∧ f (e (p u).1) = p u := fun u => by
    obtain ⟨z, hz, hzp⟩ := hp u
    rw [← hzp, (hf z hz).2, e.right_inv (hsub hz).1]
    exact ⟨e.map_target (hsub hz).1, hz, rfl⟩
  set za : C := ⟨e (p 0).1, (hpz 0).2.1⟩
  set zb : C := ⟨e (p 1).1, (hpz 1).2.1⟩
  let zp : Path za zb :=
    { toFun := fun u => ⟨e (p u).1, (hpz u).2.1⟩
      continuous_toFun := (e.continuousOn.comp_continuous (continuous_fst.comp p.continuous)
        fun u => (hpz u).1).subtype_mk _
      source' := rfl
      target' := rfl }
  have hfa : f za = a := ((hpz 0).2.2).trans p.source
  have hfb : f zb = b' := ((hpz 1).2.2).trans p.target
  have hG : ∀ (z : C) (y : N × ℝ), f z = y → (if hq : y ∈ entrySet h ψ φ U then (hex y hq).choose
      else 0) =
      Multiplicative.toAdd (Φ _ _ (((Path.refl z).prod (Path.segment t 0)).map g.continuous)) := by
    rintro z _ rfl
    have hmem : f z ∈ entrySet h ψ φ U :=
      ⟨(hf z z.2).1, t, by rw [(hf z z.2).2]; exact (hsub z.2).2⟩
    rw [dif_pos hmem]
    exact EntryValue.eq hΦ hΦU (hex _ hmem).choose_spec (hval z)
  simp only [hG za a hfa, hG zb b' hfb]
  have key := hΦ.map_eq g (fun p => (hg p).1)
    (((Path.refl za).prod (Path.segment t 0)).trans (zp.prod (Path.refl (0 : ℝ))))
    ((zp.prod (Path.refl t)).trans ((Path.refl zb).prod (Path.segment t 0)))
  rw [hΦ.map_trans g (fun p => (hg p).1), hΦ.map_trans g (fun p => (hg p).1),
    hΦU _ _ ((zp.prod (Path.refl t)).map g.continuous) fun u => ⟨(hg _).1, by
      show (g (zp u, t)).1 ∈ U
      rw [(hg _).2]
      obtain ⟨-, -, a', ha', -, hUa⟩ := (hsub (zp u).2).2
      show φ (max t (min t 0)) (e.symm (zp u : EuclideanSpace ℝ (Fin 3))) ∈ U
      rw [min_eq_left ht.1, max_self]
      exact hUa t ⟨ha'.le, le_rfl⟩⟩, one_mul,
    VanKampen.congr_of_forall_eq Φ ((zp.prod (Path.refl (0 : ℝ))).map g.continuous) p fun u => by
      show g (zp u, 0) = p u
      rw [hgf]
      exact (hpz u).2.2] at key
  rw [← key, toAdd_mul, add_sub_cancel_left]

end FarFloer.FibredDetection
