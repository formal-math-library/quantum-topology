/-
A notched sheet flow is subdivided.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Notched
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetEntry
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# The triples of a notched sheet flow

In a strip the changed flow is linear within a quarter of the width of each of its three centres,
so the feet of its saddles are the ends of the three lines `u = -ε, 0, ε` on the two graphs.  A
regular point next to a saddle comes backwards from the part of a graph next to such an end, and
points that enter along an interval free of feet with `s < 0` are in one component of the regular
set, whose closure has the ends of the interval.  So the three saddles of a strip form a triple.

## Main results

* `Canon.Sutured.SheetFlow.StripFamily.IsNotched.isFoot_iff_eq_entry`
* `Canon.Sutured.SheetFlow.StripFamily.IsNotched.eventually_entered`
* `Canon.Sutured.SheetFlow.StripFamily.IsNotched.isSubdivided`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s s' : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N}

/-- Where a value on a graph is not negative next to a notch from `α` to `β`, the point is in
it. -/
private theorem mem_Icc_of_nonneg {f u α β : ℝ} (hαβ : α < β)
    (h : (0 < f ↔ u ∈ Ioo α β) ∧ (f = 0 ↔ u = α ∨ u = β)) (hf : 0 ≤ f) : u ∈ Icc α β := by
  rcases hf.lt_or_eq with hp | hp
  · exact Ioo_subset_Icc_self (h.1.1 hp)
  · rcases h.2.1 hp.symm with rfl | rfl
    exacts [left_mem_Icc.2 hαβ.le, right_mem_Icc.2 hαβ.le]

/-- The points that the orbit of `q` passes before it leaves the open side. -/
def entered (P : Piece N) (θ : ℝ → N → N) (q : N) : Set N :=
  {x | ∃ t > 0, (∀ u ∈ Ioc 0 t, 0 < P.height (θ u q)) ∧ θ t q = x}

variable (G : SheetFlow o P.height s φ)

/-- A point of the rim where `s < 0` enters. -/
theorem entered_nonempty (hθ : IsFlowOf θ G.field) {q : N} (hq : q ∈ P.rim φ) (hsq : s q < 0) :
    (entered P θ q).Nonempty := by
  obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ hq hsq
  exact ⟨θ δ q, δ, hδ, hev.self_of_nhds hq.1.ge, rfl⟩

/-- A point of the rim is in the closure of the points that its orbit passes on entering. -/
theorem mem_closure_entered (hθ : IsFlowOf θ G.field) {q : N} (hq : q ∈ P.rim φ) (hsq : s q < 0) :
    q ∈ closure (entered P θ q) := by
  obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ hq hsq
  refine mem_closure_of_tendsto (f := fun t => θ t q) (b := 𝓝[>] (0 : ℝ))
    (((hθ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 q
      (hθ.map_zero q)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact ⟨t, ht.1, fun u hu => hev.self_of_nhds hq.1.ge u ⟨hu.1, hu.2.trans ht.2.le⟩, rfl⟩

variable [T2Space N]

/-- **Entering along an interval free of feet** stays in one component of the regular set. -/
theorem mem_connectedComponentIn_of_entered (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field)
    {p : ℝ → N} {I : Set ℝ} (hI : IsPreconnected I) (hp : ContinuousOn p I)
    (hgood : ∀ u ∈ I, p u ∈ P.rim φ ∧ s (p u) < 0 ∧ ∀ z, ¬ G.IsFoot θ z (p u)) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) {x y : N} (hx : x ∈ entered P θ (p u))
    (hy : y ∈ entered P θ (p v)) :
    x ∈ G.regular ∧ y ∈ connectedComponentIn G.regular x := by
  set C := connectedComponentIn G.regular
  have hreg : ∀ u ∈ I, ∀ x ∈ entered P θ (p u), x ∈ G.regular := by
    rintro u hu _ ⟨t, ht, hin, rfl⟩
    exact G.flow_mem_regular hφ hθ (hgood u hu).1 (hgood u hu).2.1 (hgood u hu).2.2 ht hin
  have hone : ∀ u ∈ I, ∀ x ∈ entered P θ (p u), ∀ y ∈ entered P θ (p u), C x = C y := by
    rintro u hu _ ⟨t, ht, hin, rfl⟩ _ ⟨t', ht', hin', rfl⟩
    refine connectedComponentIn_eq (((isPreconnected_uIcc (a := t) (b := t')).image
      (fun r => θ r (p u)) (hθ.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
          ⟨t, left_mem_uIcc, rfl⟩ ?_ ⟨t', right_mem_uIcc, rfl⟩)
    rintro _ ⟨r, hr, rfl⟩
    refine hreg u hu _ ⟨r, (lt_min ht ht').trans_le hr.1, fun w hw => ?_, rfl⟩
    rcases le_max_iff.1 (hw.2.trans hr.2) with h | h
    exacts [hin w ⟨hw.1, h⟩, hin' w ⟨hw.1, h⟩]
  refine ⟨hreg u hu x hx, ?_⟩
  suffices h : ∀ x ∈ entered P θ (p u), ∀ y ∈ entered P θ (p v), C x = C y by
    rw [h x hx y hy]
    exact mem_connectedComponentIn (hreg v hv y hy)
  refine hI.induction₂ (fun u v => ∀ x ∈ entered P θ (p u), ∀ y ∈ entered P θ (p v), C x = C y)
    (fun w hw => ?_)
    (fun a b c _ hb _ hab hbc x hx y hy => ?_)
    (fun a b _ _ hab x hx y hy => (hab y hy x hx).symm) hu hv
  swap
  · obtain ⟨m, hm⟩ := G.entered_nonempty hθ (hgood b hb).1 (hgood b hb).2.1
    exact (hab x hx m hm).trans (hbc m hm y hy)
  obtain ⟨δ, hδ, hev⟩ := G.eventually_enter hθ (hgood w hw).1 (hgood w hw).2.1
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hp w hw).eventually hev)
  set J := I ∩ Metric.ball w η
  have hin : ∀ r ∈ J, θ δ (p r) ∈ entered P θ (p r) := fun r hr =>
    ⟨δ, hδ, hball ⟨hr.2, hr.1⟩ (hgood r hr.1).1.1.ge, rfl⟩
  have hJ : IsPreconnected J :=
    (hI.ordConnected.inter (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo)).isPreconnected
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hη)] with r hr hr' x hx y hy
  have hwJ : w ∈ J := ⟨hw, Metric.mem_ball_self hη⟩
  refine (hone w hw x hx _ (hin w hwJ)).trans (Eq.trans ?_ (hone r hr _ (hin r ⟨hr, hr'⟩) y hy))
  exact connectedComponentIn_eq ((hJ.image (fun r => θ δ (p r))
    ((hθ.continuous.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      (hp.mono inter_subset_left))).subset_connectedComponentIn ⟨w, hwJ, rfl⟩
        (by rintro _ ⟨q, hq, rfl⟩; exact hreg q hq.1 _ (hin q hq)) ⟨r, ⟨hr, hr'⟩, rfl⟩)

/-- If the interval runs up to a zero of `s` its component reaches it. -/
theorem mem_reachesSuture_of_entered (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {p : ℝ → N}
    {I : Set ℝ} (hI : IsPreconnected I) (hp : ContinuousOn p I)
    (hgood : ∀ u ∈ I, p u ∈ P.rim φ ∧ s (p u) < 0 ∧ ∀ z, ¬ G.IsFoot θ z (p u)) {w : ℝ}
    (hw : w ∈ closure I) (hpw : ContinuousWithinAt p I w) (hq : p w ∈ P.rim φ)
    (hsw : s (p w) = 0) {u : ℝ} (hu : u ∈ I) {x : N} (hx : x ∈ entered P θ (p u)) :
    x ∈ G.reachesSuture := by
  refine ⟨(G.mem_connectedComponentIn_of_entered hφ hθ hI hp hgood hu hu hx hx).1, p w, hq.1, hq.2,
    hsw, ?_⟩
  refine closure_minimal ?_ isClosed_closure (hpw.mem_closure_image hw)
  rintro _ ⟨v, hv, rfl⟩
  exact closure_mono (fun y hy =>
    (G.mem_connectedComponentIn_of_entered hφ hθ hI hp hgood hu hv hx hy).2)
      (G.mem_closure_entered hθ (hgood v hv).1 (hgood v hv).2.1)

variable {G}

namespace StripFamily

/-- The graph over one of the ends of a strip, the first for `true`. -/
def graph (F : StripFamily G) (z : Fin G.size) (b : Bool) : ℝ → ℝ :=
  if b then (F.strip z).top else (F.strip z).bot

/-- The point of the rim over `u` at one of the ends of a strip. -/
def entry (F : StripFamily G) (z : Fin G.size) (b : Bool) (u : ℝ) : N :=
  (F.strip z).chart (point u (F.graph z b u) 0)

variable (F : StripFamily G) {z z' : Fin G.size} {b b' : Bool} {u u' ε : ℝ}

omit [T2Space N] in
/-- The bounds of the graphs. -/
theorem graph_bounds (z : Fin G.size) (b : Bool) (hu : |u| ≤ (F.strip z).width) :
    (F.strip z).bot u < 0 ∧ 0 < (F.strip z).top u ∧
      F.graph z b u ∈ Ioo ((F.strip z).second - (F.strip z).margin)
        ((F.strip z).first + (F.strip z).margin) := by
  have S := F.isStrip z
  obtain ⟨-, -, ht, hb⟩ := S.graph u hu
  rw [abs_lt] at ht hb
  have h0 : (F.strip z).bot u < 0 := by linarith [S.margin.1, S.margin.2.2]
  have h1 : 0 < (F.strip z).top u := by linarith [S.margin.1, S.margin.2.1]
  refine ⟨h0, h1, ?_⟩
  cases b <;> simp only [graph, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith [S.pos, S.neg]

omit [T2Space N] in
/-- The graphs are continuous. -/
theorem continuousAt_graph (z : Fin G.size) (b : Bool) (hu : |u| ≤ (F.strip z).width) :
    ContinuousAt (F.graph z b) u := by
  obtain ⟨h1, h2, -⟩ := (F.isStrip z).graph u hu
  cases b
  exacts [h2.continuousAt, h1.continuousAt]

omit [T2Space N] in
/-- The entry points are in the chart. -/
theorem point_graph_mem (z : Fin G.size) (b : Bool) (hu : |u| ≤ (F.strip z).width) :
    point u (F.graph z b u) 0 ∈ (F.strip z).chart.source :=
  (F.isStrip z).mem_box hu (F.graph_bounds z b hu).2.2.1.le (F.graph_bounds z b hu).2.2.2.le
    (by simp [(F.isStrip z).width_pos.le])

omit [T2Space N] in
/-- The entry points depend continuously on `u`. -/
theorem continuousAt_entry (z : Fin G.size) (b : Bool) (hu : |u| ≤ (F.strip z).width) :
    ContinuousAt (F.entry z b) u := by
  have hc : Continuous fun q : ℝ × ℝ => point q.1 q.2 0 :=
    (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
  exact ((F.strip z).chart.continuousAt (F.point_graph_mem z b hu)).comp
    (f := fun u => point u (F.graph z b u) 0)
    (hc.continuousAt.comp (continuousAt_id.prodMk (F.continuousAt_graph z b hu)))

omit [T2Space N] in
/-- The entry points are on the rim. -/
theorem entry_mem_rim (z : Fin G.size) (b : Bool) (hu : |u| ≤ (F.strip z).width) :
    F.entry z b u ∈ P.rim φ := by
  obtain ⟨h1, h2, -⟩ := (F.isStrip z).graph_rim u hu (F.graph z b u) (by cases b <;> simp [graph])
  exact ⟨h1, h2⟩

omit [T2Space N] in
/-- An entry point has one strip and one `u`. -/
theorem entry_inj (hu : |u| ≤ (F.strip z).width) (hu' : |u'| ≤ (F.strip z').width)
    (h : F.entry z b u = F.entry z' b' u') : z = z' ∧ u = u' := by
  have hmem : ∀ {w : Fin G.size} {c : Bool} {t : ℝ}, |t| ≤ (F.strip w).width →
      F.entry w c t ∈ (F.strip w).region := fun {w c t} ht => by
    refine ⟨_, ?_, rfl⟩
    exact stripBox_mono (by linarith [(F.isStrip w).width_pos])
      (by linarith [(F.isStrip w).margin.1])
      (show point t (F.graph w c t) 0 ∈ stripBox (F.strip w).first (F.strip w).second
        (F.strip w).width (F.strip w).margin from
        ⟨ht, (F.graph_bounds w c ht).2.2.1.le, (F.graph_bounds w c ht).2.2.2.le,
          by simp [(F.isStrip w).width_pos.le]⟩)
  obtain rfl : z = z' := by
    by_contra hne
    exact Set.disjoint_left.1 (F.disjoint hne) (hmem hu) (h ▸ hmem hu')
  exact ⟨rfl, congrArg (fun p : E3 => p 0)
    ((F.strip z).chart.injOn (F.point_graph_mem z b hu) (F.point_graph_mem z b' hu') h)⟩

omit [T2Space N] in
/-- Within a quarter of the width of a centre the model is linear. -/
theorem model_eq (hε : 0 < ε) (z : Fin G.size) (k : Fin 3) {x : ℝ} (v : ℝ)
    (hx : |x| ≤ ε / 4) : F.model z ε (ε * centre k + x) v = point x (-v) 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hd : (ε * centre k + x) / ε = centre k + x / ε := by field_simp
  have hξ : |x / ε| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    linarith
  obtain ⟨h3, h4⟩ := abs_le.1 hξ
  have key : ∀ (M : ℝ), StripModel.speed (centre k + x / ε) = x / ε ∧
      StripModel.lift M (centre k + x / ε) = 0 := fun M => by
    fin_cases k <;> norm_num [centre]
    · refine ⟨?_, StripModel.lift_eq_zero M (le_abs.2 (Or.inl ?_))⟩
      · rw [show -1 + x / ε = -(1 - x / ε) by ring, StripModel.speed_neg,
          StripModel.speed_eq_sub (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
      · rw [abs_of_nonpos (by linarith)]
        linarith
    · refine ⟨StripModel.speed_eq_self (hξ.trans (by norm_num)),
        StripModel.lift_eq_zero M (le_abs.2 (Or.inr ?_))⟩
      linarith
    · refine ⟨?_, StripModel.lift_eq_zero M (le_abs.2 (Or.inl ?_))⟩
      · rw [StripModel.speed_eq_sub (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
      · rw [abs_of_nonneg (by linarith)]
        linarith
  rw [model, hd, (key 0).1, (key _).2, zero_sub, mul_div_cancel₀ _ hε.ne']

variable {F}

omit [T2Space N] in
/-- The centres are within the width. -/
theorem Fits.abs_le_width (h : F.Fits ε) (z : Fin G.size) {u : ℝ} (hu : |u| ≤ 2 * ε) :
    |u| ≤ (F.strip z).width := by
  linarith [h.1, h.2 z]

omit [T2Space N] in
/-- A point within a quarter of a centre is within two widths. -/
theorem abs_centre_add (hε : 0 < ε) (k : Fin 3) {x : ℝ} (hx : |x| ≤ ε / 4) :
    |ε * centre k + x| ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [abs_le]
  fin_cases k <;> norm_num [centre] <;> constructor <;> linarith

omit [T2Space N] in
/-- The centres are within two widths. -/
theorem abs_centre_le (hε : 0 < ε) (k : Fin 3) : |ε * centre k| ≤ 2 * ε := by
  have h := abs_centre_add hε k (x := 0) (by rw [abs_zero]; linarith)
  rwa [add_zero] at h

/-- Within a quarter of the width of a centre the orbits are linear. -/
theorem Fits.flow_eq (hF : F.Fits ε) (hθ : IsFlowOf θ (F.field ε)) (z : Fin G.size) (k : Fin 3)
    {x y r : ℝ}
    (hx : |x| < ε / 4) (hxr : |x * Real.exp r| < ε / 4)
    (hy : y ∈ Ioo ((F.strip z).second - (F.strip z).margin)
      ((F.strip z).first + (F.strip z).margin))
    (hyr : y * Real.exp (-r) ∈ Ioo ((F.strip z).second - (F.strip z).margin)
      ((F.strip z).first + (F.strip z).margin)) :
    θ r ((F.strip z).chart (point (ε * centre k + x) y 0)) =
      (F.strip z).chart (point (ε * centre k + x * Real.exp r) (y * Real.exp (-r)) 0) := by
  set S := F.strip z
  have hS := F.isStrip z
  have hε := hF.1
  let L : ℝ → E3 := fun w => point (ε * centre k + x * Real.exp w) (y * Real.exp (-w)) 0
  set J : Set ℝ := {w | |x * Real.exp w| < ε / 4 ∧
    y * Real.exp (-w) ∈ Ioo (S.second - S.margin) (S.first + S.margin)}
  have hJo : IsOpen J := (isOpen_lt (f := fun w => |x * Real.exp w|) (by fun_prop)
    continuous_const).inter (isOpen_Ioo.preimage (f := fun w => y * Real.exp (-w)) (by fun_prop))
  have h0 : (0 : ℝ) ∈ J := by simpa [J] using And.intro hx hy
  have hr : r ∈ J := ⟨hxr, hyr⟩
  obtain ⟨η, hη, hη0⟩ := Metric.isOpen_iff.1 hJo 0 h0
  obtain ⟨η', hη', hηr⟩ := Metric.isOpen_iff.1 hJo r hr
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, d < η ∧ d < η' :=
    ⟨min η η' / 2, half_pos (lt_min hη hη'), (half_lt_self (lt_min hη hη')).trans_le
      (min_le_left _ _), (half_lt_self (lt_min hη hη')).trans_le (min_le_right _ _)⟩
  have hend : ∀ {c : ℝ}, c = min 0 r - d ∨ c = max 0 r + d → c ∈ J := fun {c} hc => by
    rcases le_total 0 r with h | h
    · rw [min_eq_left h, max_eq_right h] at hc
      rcases hc with rfl | rfl
      · exact hη0 (by simp [abs_of_pos hd, hd1])
      · exact hηr (by simp [abs_of_pos hd, hd2])
    · rw [min_eq_right h, max_eq_left h] at hc
      rcases hc with rfl | rfl
      · exact hηr (by simp [abs_of_pos hd, hd2])
      · exact hη0 (by simp [abs_of_pos hd, hd1])
  have hJ : Ioo (min 0 r - d) (max 0 r + d) ⊆ J := fun w hw => by
    obtain ⟨-, h3⟩ := hend (Or.inl rfl)
    obtain ⟨h2, h4⟩ := hend (Or.inr rfl)
    refine ⟨lt_of_le_of_lt ?_ h2, ?_⟩
    · rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hw.2.le) (abs_nonneg x)
    · have e1 := Real.exp_le_exp.2 (neg_le_neg hw.1.le)
      have e2 := Real.exp_le_exp.2 (neg_le_neg hw.2.le)
      rcases le_total 0 y with h | h
      · exact ⟨h4.1.trans_le (mul_le_mul_of_nonneg_left e2 h),
          (mul_le_mul_of_nonneg_left e1 h).trans_lt h3.2⟩
      · exact ⟨h3.1.trans_le (mul_le_mul_of_nonpos_left e1 h),
          (mul_le_mul_of_nonpos_left e2 h).trans_lt h4.2⟩
  have hcurve : IsMIntegralCurveOn (I := 𝓡 3) (fun w => S.chart (L w)) (fun p => F.field ε p)
      (Ioo (min 0 r - d) (max 0 r + d)) := fun w hw => by
    obtain ⟨hxw, hyw⟩ := hJ hw
    have hu := hF.abs_le_width z (abs_centre_add hε k hxw.le)
    have hsrc : L w ∈ S.chart.source := hS.mem_box hu hyw.1.le hyw.2.le (by simp [hS.width_pos.le])
    have hd : HasDerivAt L (point (x * Real.exp w) (-(y * Real.exp (-w))) 0) w := by
      have hpi : HasDerivAt (fun t => ![ε * centre k + x * Real.exp t, y * Real.exp (-t), 0])
          ![x * Real.exp w, -(y * Real.exp (-w)), 0] w := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact ((Real.hasDerivAt_exp w).const_mul x).const_add _
        · exact ((hasDerivAt_neg w).exp.const_mul y).congr_deriv (by simp)
        · exact hasDerivAt_const w (0 : ℝ)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt w hpi
    refine HasMFDerivAt.hasMFDerivWithinAt ((((hS.toIsBranchChart.contMDiffOn.contMDiffAt
      (S.chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
        hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun t : ℝ => ?_))
    show mfderiv (𝓡 3) (𝓡 3) S.chart (L w)
      (t • point (x * Real.exp w) (-(y * Real.exp (-w))) 0) = t • F.field ε (S.chart (L w))
    rw [F.field_eq_model hF z (hu.trans (by linarith [hS.width_pos])) hyw.1.le
      hyw.2.le, F.model_eq hε z k _ hxw.le]
    exact map_smul _ t _
  have hmem : ∀ {c : ℝ}, c = 0 ∨ c = r → c ∈ Ioo (min 0 r - d) (max 0 r + d) := fun {c} hc => by
    rcases hc with h | h <;> rw [h] <;> constructor <;>
      linarith [min_le_left (0 : ℝ) r, min_le_right (0 : ℝ) r, le_max_left (0 : ℝ) r,
        le_max_right (0 : ℝ) r]
  simpa [L] using (eq_flow_Ioo (F.contMDiff_field hF) hθ hcurve (hmem (Or.inl rfl))
    (hmem (Or.inr rfl))).symm

namespace IsNotched

variable {G' : SheetFlow o P.height s' φ} {e : Fin G.size × Fin 3 ≃ Fin G'.size}
  (hG : F.IsNotched ε G' e)
include hG

/-- Within a quarter of the width of a centre the orbits are linear. -/
theorem flow_eq (hθ : IsFlowOf θ G'.field) (z : Fin G.size) (k : Fin 3) {x y r : ℝ}
    (hx : |x| < ε / 4) (hxr : |x * Real.exp r| < ε / 4)
    (hy : y ∈ Ioo ((F.strip z).second - (F.strip z).margin)
      ((F.strip z).first + (F.strip z).margin))
    (hyr : y * Real.exp (-r) ∈ Ioo ((F.strip z).second - (F.strip z).margin)
      ((F.strip z).first + (F.strip z).margin)) :
    θ r ((F.strip z).chart (point (ε * centre k + x) y 0)) =
      (F.strip z).chart (point (ε * centre k + x * Real.exp r) (y * Real.exp (-r)) 0) :=
  hG.fits.flow_eq (hG.field_eq ▸ hθ) z k hx hxr hy hyr

omit [T2Space N] in
/-- A point near a saddle on the sheet has the coordinates of its strip. -/
theorem eq_chart_point (z : Fin G.size) (k : Fin 3) {q : N}
    (hq : q ∈ (G'.chart (e (z, k))).source) (hq1 : φ q = 1) :
    q = (F.strip z).chart
      (point (ε * centre k + G'.chart (e (z, k)) q 0) (G'.chart (e (z, k)) q 1) 0) := by
  obtain ⟨hT, heq⟩ := hG.chart_eq z k q hq
  have h2 := ((G'.chart_sheet _ q hq).2.1).1 hq1
  have hp : point (ε * centre k + G'.chart (e (z, k)) q 0) (G'.chart (e (z, k)) q 1) 0 =
      (F.strip z).chart.symm q := by
    rw [heq] at h2 ⊢
    ext i
    fin_cases i
    · simp
    · simp
    · simpa using h2.symm
  rw [hp, (F.strip z).chart.right_inv hT]

/-- The end of the line through a centre is a foot of its saddle. -/
theorem isFootAt_entry (hθ : IsFlowOf θ G'.field) (z : Fin G.size) (k : Fin 3) (b : Bool)
    (hs : s' (F.entry z b (ε * centre k)) < 0) :
    G'.IsFootAt θ (e (z, k)) b (F.entry z b (ε * centre k)) := by
  have hε := hG.fits.1
  set c := ε * centre k
  set g := F.graph z b c
  have hc : |c| ≤ (F.strip z).width :=
    hG.fits.abs_le_width z (abs_centre_le hε k)
  obtain ⟨hbot, htop, hg⟩ := F.graph_bounds z b hc
  have hS := F.isStrip z
  have hgb : g = (F.strip z).top c ∧ b = true ∨ g = (F.strip z).bot c ∧ b = false := by
    cases b <;> simp [g, graph]
  have hv : ∀ t > 0, g * Real.exp (-t) ∈ Ioo ((F.strip z).bot c) ((F.strip z).top c) :=
    fun t ht => by
    have h1 := Real.exp_pos (-t)
    have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos ht)
    rcases hgb with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> nlinarith
  have hgg : ∀ t ≥ (0 : ℝ), g * Real.exp (-t) ∈
      Ioo ((F.strip z).second - (F.strip z).margin) ((F.strip z).first + (F.strip z).margin) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · obtain ⟨-, -, ht', hb'⟩ := hS.graph c hc
      exact ⟨by linarith [(hv t h).1, (abs_lt.1 hb').1], by linarith [(hv t h).2, (abs_lt.1 ht').2]⟩
    · simpa [← h] using hg
  have horb : ∀ t ≥ (0 : ℝ), θ t (F.entry z b c) =
      (F.strip z).chart (point c (g * Real.exp (-t)) 0) := fun t ht => by
    simpa [entry, g, c] using hG.flow_eq hθ z k (x := 0) (y := g) (r := t) (by simp; linarith)
      (by simp; linarith) (by simpa using hgg 0 le_rfl) (hgg t ht)
  have hsrc : ∀ t ≥ (0 : ℝ), point c (g * Real.exp (-t)) 0 ∈ (F.strip z).chart.source :=
    fun t ht => hS.mem_box hc (hgg t ht).1.le (hgg t ht).2.le (by simp [hS.width_pos.le])
  have hlim : Tendsto (fun t => θ t (F.entry z b c)) atTop (𝓝 (G'.saddle (e (z, k)))) := by
    rw [hG.saddle_eq]
    have h1 : point c 0 0 ∈ (F.strip z).chart.source := hS.mem_box hc
      (by linarith [hS.neg, hS.margin.1]) (by linarith [hS.pos, hS.margin.1])
      (by simp [hS.width_pos.le])
    have h2 : Continuous fun v : ℝ => point c v 0 :=
      (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
    refine (((F.strip z).chart.continuousAt h1).tendsto.comp ((h2.tendsto 0).comp
      (show Tendsto (fun t : ℝ => g * Real.exp (-t)) atTop (𝓝 0) by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul g))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (horb t ht).symm
  refine ⟨⟨F.entry_mem_rim z b hc, hs, fun t ht => ?_, hlim⟩, ?_⟩
  · rw [horb t ht.le]
    exact ((hS.height_iff c _ hc (by linarith [(hgg t ht.le).1, hS.margin.1])
      (by linarith [(hgg t ht.le).2, hS.margin.1])).1).2 (hv t ht)
  filter_upwards [hlim.eventually_mem ((G'.chart (e (z, k))).open_source.mem_nhds
    (G'.chart_mem _).2.1), eventually_ge_atTop (0 : ℝ)] with t hsr ht
  refine ⟨hsr, ?_⟩
  rw [(hG.chart_eq z k _ hsr).2, horb t ht, (F.strip z).chart.left_inv (hsrc t ht)]
  have h1 := Real.exp_pos (-t)
  refine ⟨by simp [c], ?_⟩
  rcases hgb with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have : 0 < g * Real.exp (-t) := mul_pos (h ▸ htop) h1
    simp [this.ne', this]
  · have : g * Real.exp (-t) < 0 := mul_neg_of_neg_of_pos (h ▸ hbot) h1
    simp [this.ne, this.le]

omit [T2Space N] in
/-- At the centres `s < 0` on both graphs. -/
theorem neg_entry_centre (z : Fin G.size) (k : Fin 3) (b : Bool) :
    s' (F.entry z b (ε * centre k)) < 0 := by
  have hε := hG.fits.1
  have hu := abs_centre_le hε k
  by_contra! h
  obtain ⟨α, β, h1, h2, h3, hT⟩ := hG.top_notch z
  obtain ⟨α', β', h1', h2', h3', hB⟩ := hG.bot_notch z
  cases b
  · obtain ⟨m, m'⟩ := mem_Icc_of_nonneg h2' (hB _ hu) h
    fin_cases k <;> norm_num [centre] at m m' <;> linarith
  · obtain ⟨m, m'⟩ := mem_Icc_of_nonneg h2 (hT _ hu) h
    fin_cases k <;> norm_num [centre] at m m' <;> linarith

/-- **The feet are the ends of the lines through the centres.** -/
theorem isFoot_iff_eq_entry (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G'.field) (z : Fin G.size)
    (k : Fin 3) {q : N} :
    G'.IsFoot θ (e (z, k)) q ↔ ∃ b, q = F.entry z b (ε * centre k) := by
  have hat : ∀ b, G'.IsFootAt θ (e (z, k)) b (F.entry z b (ε * centre k)) := fun b =>
    hG.isFootAt_entry hθ z k b (hG.neg_entry_centre z k b)
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => hb ▸ (hat b).1⟩
  obtain ⟨σ, hσ⟩ := h.exists_side G' hφ hθ
  exact ⟨σ, hσ.eq G' hφ hθ (hat σ)⟩

/-- An entry point off the centres is no foot. -/
theorem not_isFoot_entry (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G'.field) {u : ℝ}
    (hu : |u| ≤ 2 * ε) (hne : ∀ k, u ≠ ε * centre k) (w : Fin G'.size) :
    ¬ G'.IsFoot θ w (F.entry z b u) := fun h => by
  obtain ⟨⟨z', k⟩, rfl⟩ := e.surjective w
  obtain ⟨c, hc⟩ := (hG.isFoot_iff_eq_entry hφ hθ z' k).1 h
  exact hne k (F.entry_inj (hG.fits.abs_le_width z hu) (hG.fits.abs_le_width z'
    (abs_centre_le hG.fits.1 k)) hc).2

/-- **A regular point next to a saddle enters on the graph next to the end of its line.** -/
theorem eventually_entered [CompactSpace N] (hφ : P.IsSheet φ)
    (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s') (hθ : IsFlowOf θ G'.field) (z : Fin G.size) (k : Fin 3)
    (a b : Bool) :
    ∀ᶠ q in G'.quadrant (e (z, k)) a b, ∃ x, |x| < ε / 4 ∧ x ≠ 0 ∧ decide (0 < x) = a ∧
      s' (F.entry z b (ε * centre k + x)) < 0 ∧
      q ∈ entered P θ (F.entry z b (ε * centre k + x)) := by
  set c := G'.chart (e (z, k))
  set S := F.strip z
  have hS := F.isStrip z
  have hε := hG.fits.1
  have hsmall : ∀ᶠ q in 𝓝 (G'.saddle (e (z, k))), q ∈ c.source ∧ |c q 0| < ε / 4 ∧
      |c q 1| < S.first - S.margin ∧ |c q 1| < -S.second - S.margin := by
    obtain ⟨-, hsrc, h0⟩ := G'.chart_mem (e (z, k))
    have hl : ∀ (l : Fin 3) (η : ℝ), 0 < η → ∀ᶠ q in 𝓝 (G'.saddle (e (z, k))), |c q l| < η :=
      fun l η hη => (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) l).abs.continuousAt).comp
        (c.continuousAt hsrc)).preimage_mem_nhds (Iio_mem_nhds (by simp [c, h0, hη]))
    exact Filter.Eventually.and (c.open_source.mem_nhds hsrc) (Filter.Eventually.and
      (hl 0 _ (by linarith)) (Filter.Eventually.and
        (hl 1 _ (by linarith [hS.margin.1, hS.margin.2.1]))
        (hl 1 _ (by linarith [hS.margin.1, hS.margin.2.2]))))
  filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin]
    with q ⟨hqs, hx, hy1, hy2⟩ ⟨hreg, ⟨hx0, hxa⟩, hy0, hyb⟩
  set x := c q 0
  set y := c q 1
  obtain ⟨⟨hqh, hq1⟩, hqno⟩ := hreg
  simp only [mem_iUnion, not_exists, mem_union, not_or] at hqno
  have hq := hG.eq_chart_point z k hqs hq1
  obtain ⟨T, hT, hT0, hT1, hTs, hafter⟩ :=
    G'.exists_rim_backward hφ hs' hθ hqh hq1 fun w => (hqno w).1
  -- the time at which the linear orbit leaves the box of the strip
  set V : ℝ := if b then S.first + S.margin else S.second - S.margin
  have hbV : (b = true ∧ 0 < y ∧ y < V) ∨ (b = false ∧ y < 0 ∧ V < y) := by
    have hb1 := (abs_lt.1 hy1)
    have hb2 := (abs_lt.1 hy2)
    cases b
    · refine Or.inr ⟨rfl, lt_of_le_of_ne (not_lt.1 (of_decide_eq_false hyb)) hy0, ?_⟩
      simp only [V, Bool.false_eq_true, if_false]
      linarith [hb2.1, hS.margin.1]
    · refine Or.inl ⟨rfl, of_decide_eq_true hyb, ?_⟩
      simp only [V, if_true]
      linarith [hb1.2, hS.margin.1]
  set t₁ := -Real.log (V / y)
  have hVy : 1 < V / y := by
    rcases hbV with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact (one_lt_div h1).2 h2
    · exact (one_lt_div_of_neg h1).2 h2
  have ht₁ : t₁ < 0 := neg_neg_of_pos (Real.log_pos hVy)
  have hyV : y * Real.exp (-t₁) = V := by
    rw [neg_neg, Real.exp_log (zero_lt_one.trans hVy), mul_div_cancel₀ _ hy0]
  have hxr : ∀ r ≤ (0 : ℝ), |x * Real.exp r| < ε / 4 := fun r hr => by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_right (abs_nonneg x) (Real.exp_le_one_iff.2 hr)).trans_lt hx
  have hyr : ∀ r ∈ Ioc t₁ 0,
      y * Real.exp (-r) ∈ Ioo (S.second - S.margin) (S.first + S.margin) := fun r hr => by
    have e1 := Real.exp_lt_exp.2 (neg_lt_neg hr.1)
    have e2 := Real.one_le_exp (neg_nonneg.2 hr.2)
    rcases hbV with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
    · simp only [V, if_true] at hyV
      constructor <;> nlinarith [hS.neg, hS.margin.1]
    · simp only [V, Bool.false_eq_true, if_false] at hyV
      constructor <;> nlinarith [hS.pos, hS.margin.1]
  have horb : ∀ r ∈ Ioc t₁ 0, θ r q =
      S.chart (point (ε * centre k + x * Real.exp r) (y * Real.exp (-r)) 0) := fun r hr => by
    rw [hq]
    exact hG.flow_eq hθ z k hx (hxr r hr.2) (by simpa using hyr 0 ⟨ht₁, le_rfl⟩) (hyr r hr)
  have hw : ∀ r ≤ (0 : ℝ), |ε * centre k + x * Real.exp r| ≤ S.width := fun r hr =>
    hG.fits.abs_le_width z (abs_centre_add hε k (hxr r hr).le)
  have hTt : t₁ < T := by
    -- just above that time the orbit is outside
    set u₁ := ε * centre k + x * Real.exp t₁
    obtain ⟨-, -, ht', hb'⟩ := hS.graph u₁ (hw t₁ ht₁.le)
    rw [abs_lt] at ht' hb'
    have hout : P.height (S.chart (point u₁ V 0)) < 0 := by
      have hV : b = true ∧ V = S.first + S.margin ∨ b = false ∧ V = S.second - S.margin := by
        cases b <;> simp [V]
      refine not_le.1 fun h0 => ?_
      have h := ((hS.height_iff u₁ V (hw t₁ ht₁.le) ?_ ?_).2).1 h0
      · rcases hV with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h <;> linarith [h.1, h.2]
      all_goals rcases hV with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
        linarith [hS.margin.1, hS.pos, hS.neg]
    have hVI : V ∈ Icc (S.second - S.margin) (S.first + S.margin) := by
      cases b <;> simp only [V, Bool.false_eq_true, if_false, if_true] <;>
        constructor <;> linarith [hS.pos, hS.neg, hS.margin.1]
    have hsrc : point u₁ V 0 ∈ S.chart.source :=
      hS.mem_box (hw t₁ ht₁.le) hVI.1 hVI.2 (by simp [hS.width_pos.le])
    have hc : Continuous fun r : ℝ => point (ε * centre k + x * Real.exp r) (y * Real.exp (-r)) 0 :=
      (contDiff_point (n := ∞) (by fun_prop) (by fun_prop) contDiff_const).continuous
    have hev : ∀ᶠ r in 𝓝[>] t₁, P.height (S.chart
        (point (ε * centre k + x * Real.exp r) (y * Real.exp (-r)) 0)) < 0 := by
      have hneg : ∀ᶠ p in 𝓝 (point u₁ V 0), P.height (S.chart p) < 0 :=
        (P.isCompactSide.contMDiff.continuous.continuousAt.comp
          (S.chart.continuousAt hsrc)).preimage_mem_nhds (Iio_mem_nhds hout)
      exact eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto' t₁ (point u₁ V 0)
        (by rw [hyV])).eventually hneg)
    obtain ⟨r, hr, hr'⟩ := (hev.and (Ioo_mem_nhdsGT ht₁)).exists
    rw [← horb r ⟨hr'.1, hr'.2.le⟩] at hr
    by_contra! hle
    exact (hafter r ⟨hle.trans_lt hr'.1, hr'.2.le⟩).not_gt hr
  set u := ε * centre k + x * Real.exp T
  set v := y * Real.exp (-T)
  have hTq : θ T q = S.chart (point u v 0) := horb T ⟨hTt, hT.le⟩
  have hvg : v = F.graph z b u := by
    have hvI := hyr T ⟨hTt, hT.le⟩
    obtain ⟨hi, hc⟩ := hS.height_iff u v (hw T hT.le) (by linarith [hvI.1, hS.margin.1])
      (by linarith [hvI.2, hS.margin.1])
    rw [hTq] at hT0
    have h1 := hc.1 hT0.ge
    have h2 : ¬ v ∈ Ioo (S.bot u) (S.top u) := fun h => (hi.2 h).ne' hT0
    obtain ⟨hbot, htop, -⟩ := F.graph_bounds z b (hw T hT.le)
    rcases hbV with ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
    · have hv : 0 < v := mul_pos h (Real.exp_pos _)
      exact le_antisymm h1.2 (not_lt.1 fun hlt => h2 ⟨by linarith, hlt⟩)
    · have hv : v < 0 := mul_neg_of_neg_of_pos h (Real.exp_pos _)
      exact le_antisymm (not_lt.1 fun hlt => h2 ⟨hlt, by linarith⟩) h1.1
  have hent : θ T q = F.entry z b (ε * centre k + x * Real.exp T) := by rw [hTq, hvg]; rfl
  refine ⟨x * Real.exp T, hxr T hT.le, mul_ne_zero hx0 (Real.exp_pos _).ne', ?_, hent ▸ hTs, ?_⟩
  · rw [← hxa]
    exact decide_eq_decide.2 (mul_pos_iff_of_pos_right (Real.exp_pos _))
  rw [← hent]
  refine ⟨-T, neg_pos.2 hT, fun r hr => ?_, ?_⟩
  · rw [← hθ.map_add]
    exact hafter _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [← hθ.map_add, neg_add_cancel, hθ.map_zero]

/-- **A notched sheet flow is subdivided.** -/
theorem isSubdivided [CompactSpace N] (hφ : P.IsSheet φ) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s') :
    G'.IsSubdivided := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G'.contMDiff_field
  have hε := hG.fits.1
  intro w
  obtain ⟨⟨z, k⟩, rfl⟩ := e.surjective w
  suffices h : G'.IsTriple (e (z, 0)) (e (z, 1)) (e (z, 2)) from
    ⟨_, _, _, h, by fin_cases k <;> simp⟩
  obtain ⟨α, β, hα, hαβ, hβ, ht⟩ := hG.top_notch z
  obtain ⟨α', β', hα', hαβ', hβ', hb⟩ := hG.bot_notch z
  -- an interval without centres and notches
  have hgood : ∀ (b : Bool) (l r : ℝ), ((-ε ≤ l ∧ r ≤ 0) ∨ (0 ≤ l ∧ r ≤ ε)) →
      (∀ u ∈ Ioo l r, |u| ≤ 2 * ε → ¬ 0 ≤ s' (F.entry z b u)) →
      ContinuousOn (F.entry z b) (Ioo l r) ∧ ∀ u ∈ Ioo l r,
        F.entry z b u ∈ P.rim φ ∧ s' (F.entry z b u) < 0 ∧
          ∀ w, ¬ G'.IsFoot θ w (F.entry z b u) := by
    intro b l r hlr hneg
    have hu : ∀ u ∈ Ioo l r, |u| ≤ 2 * ε ∧ ∀ k, u ≠ ε * centre k := fun u hu => by
      refine ⟨abs_le.2 (by rcases hlr with h | h <;> constructor <;> linarith [hu.1, hu.2]),
        fun k h => ?_⟩
      fin_cases k <;> norm_num [centre] at h <;>
        rcases hlr with h' | h' <;> linarith [hu.1, hu.2]
    exact ⟨fun u h => (F.continuousAt_entry z b
        (hG.fits.abs_le_width z (hu u h).1)).continuousWithinAt,
      fun u h => ⟨F.entry_mem_rim z b (hG.fits.abs_le_width z (hu u h).1),
        not_le.1 (hneg u h (hu u h).1), hG.not_isFoot_entry hφ hθ (hu u h).1 (hu u h).2⟩⟩
  -- a quadrant next to such an interval that runs up to the end of a notch
  have hreach : ∀ (k : Fin 3) (a b : Bool) (l r w : ℝ),
      ((-ε ≤ l ∧ r ≤ 0) ∨ (0 ≤ l ∧ r ≤ ε)) →
      (∀ u ∈ Ioo l r, |u| ≤ 2 * ε → ¬ 0 ≤ s' (F.entry z b u)) →
      (∀ x, |x| < ε / 4 → x ≠ 0 → decide (0 < x) = a → ε * centre k + x ∈ Ioo l r) →
      l < r → (w = l ∨ w = r) → s' (F.entry z b w) = 0 →
      ∀ᶠ q in G'.quadrant (e (z, k)) a b, q ∈ G'.reachesSuture := by
    intro k a b l r w hlr hneg hin hlt hw hsw
    obtain ⟨hp, hg⟩ := hgood b l r hlr hneg
    have hwI : |w| ≤ (F.strip z).width := hG.fits.abs_le_width z (abs_le.2 (by
      rcases hw with rfl | rfl <;> rcases hlr with h | h <;> constructor <;> linarith [h.1, h.2]))
    filter_upwards [hG.eventually_entered hφ hs' hθ z k a b] with q ⟨x, hx, hx0, hxa, _, hq⟩
    refine G'.mem_reachesSuture_of_entered hφ hθ isPreconnected_Ioo hp hg ?_
      (F.continuousAt_entry z b hwI).continuousWithinAt (F.entry_mem_rim z b hwI) hsw
      (hin x hx hx0 hxa) hq
    rw [closure_Ioo hlt.ne]
    rcases hw with rfl | rfl
    exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
  -- two quadrants next to one interval
  have hjoin : ∀ (k k' : Fin 3) (a a' b : Bool) (l r : ℝ),
      ((-ε ≤ l ∧ r ≤ 0) ∨ (0 ≤ l ∧ r ≤ ε)) →
      (∀ u ∈ Ioo l r, |u| ≤ 2 * ε → ¬ 0 ≤ s' (F.entry z b u)) →
      (∀ x, |x| < ε / 4 → x ≠ 0 → decide (0 < x) = a → ε * centre k + x ∈ Ioo l r) →
      (∀ x, |x| < ε / 4 → x ≠ 0 → decide (0 < x) = a' → ε * centre k' + x ∈ Ioo l r) →
      ∀ᶠ q in G'.quadrant (e (z, k)) a b,
        ∀ᶠ p in G'.quadrant (e (z, k')) a' b, p ∈ connectedComponentIn G'.regular q := by
    intro k k' a a' b l r hlr hneg hin hin'
    obtain ⟨hp, hg⟩ := hgood b l r hlr hneg
    filter_upwards [hG.eventually_entered hφ hs' hθ z k a b] with q ⟨x, hx, hx0, hxa, _, hq⟩
    filter_upwards [hG.eventually_entered hφ hs' hθ z k' a' b]
      with q' ⟨x', hx', hx0', hxa', _, hq'⟩
    exact (G'.mem_connectedComponentIn_of_entered hφ hθ isPreconnected_Ioo hp hg
      (hin x hx hx0 hxa) (hin' x' hx' hx0' hxa') hq hq').2
  -- the signs on the two graphs
  have hT : ∀ u, |u| ≤ 2 * ε → 0 ≤ s' (F.entry z true u) → u ∈ Icc α β := fun u hu h =>
    mem_Icc_of_nonneg hαβ (ht u hu) h
  have hB : ∀ u, |u| ≤ 2 * ε → 0 ≤ s' (F.entry z false u) → u ∈ Icc α' β' := fun u hu h =>
    mem_Icc_of_nonneg hαβ' (hb u hu) h
  have hpos : ∀ {x : ℝ}, |x| < ε / 4 → decide (0 < x) = true → 0 < x ∧ x < ε / 4 :=
    fun hx h => ⟨of_decide_eq_true h, (abs_lt.1 hx).2⟩
  have hneg : ∀ {x : ℝ}, |x| < ε / 4 → x ≠ 0 → decide (0 < x) = false → x < 0 ∧ -(ε / 4) < x :=
    fun hx h0 h => ⟨lt_of_le_of_ne (not_lt.1 (of_decide_eq_false h)) h0, (abs_lt.1 hx).1⟩
  refine ⟨hreach 1 false true β 0 β (Or.inl ⟨by linarith, le_rfl⟩) ?_ ?_ (by linarith)
      (Or.inl rfl) ((ht β ?_).2.2 (Or.inr rfl)),
    hreach 1 true false 0 α' α' (Or.inr ⟨le_rfl, by linarith⟩) ?_ ?_ (by linarith)
      (Or.inr rfl) ((hb α' ?_).2.2 (Or.inl rfl)),
    hreach 0 true true (-ε) α α (Or.inl ⟨le_rfl, by linarith⟩) ?_ ?_ (by linarith)
      (Or.inr rfl) ((ht α ?_).2.2 (Or.inl rfl)),
    hreach 2 false false β' ε β' (Or.inr ⟨by linarith, le_rfl⟩) ?_ ?_ (by linarith)
      (Or.inl rfl) ((hb β' ?_).2.2 (Or.inr rfl)),
    hjoin 1 0 false true false (-ε) 0 (Or.inl ⟨le_rfl, le_rfl⟩) ?_ ?_ ?_,
    hjoin 1 2 true false true 0 ε (Or.inr ⟨le_rfl, le_rfl⟩) ?_ ?_ ?_⟩
  all_goals first
    | exact abs_le.2 ⟨by linarith, by linarith⟩
    | (intro u hu hu2 h
       first
        | linarith [(hT u hu2 h).1, (hT u hu2 h).2, hu.1, hu.2]
        | linarith [(hB u hu2 h).1, (hB u hu2 h).2, hu.1, hu.2])
    | (intro x hx hx0 hxa
       first
        | (obtain ⟨h1, h2⟩ := hpos hx hxa
           constructor <;> norm_num [centre] <;> linarith)
        | (obtain ⟨h1, h2⟩ := hneg hx hx0 hxa
           constructor <;> norm_num [centre] <;> linarith))

end IsNotched

end StripFamily

end Canon.Sutured.SheetFlow

end
