/-
Strips about topological curves on a surface, straightened at marked crossings.
-/
import Canon.Bridge.Proofs.Kuperberg.PlaneGerm
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Perturb
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip

/-!
# Strips about curves with given charts at marked points

A simple closed curve of a surface, with no tameness assumed, is the core of a strip.  When charts
are given at finitely many points of the curve in which the curve is the real axis, traversed to
the right, the strip can be moved by a homeomorphism of the surface that keeps the curve so that
near the marked parameters it is a coordinate rectangle of the charts.

## Main definitions

* `CurveStrip`: a strip about a closed curve, injective up to translation by one.
* `AxisMark`: a parameter of a curve with a chart in which the curve is the real axis.

## Main results

* `CurveStrip.exists_straight`: the straightened strip.
-/

open Set Metric Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A strip about a closed curve: a map of the plane which is periodic up to a sign of the
transverse coordinate and injective, up to that, for transverse coordinate at most one. -/
structure CurveStrip (X : Type*) [TopologicalSpace X] where
  /-- The map. -/
  toFun : ℝ × ℝ → X
  /-- The sign by which the transverse coordinate returns. -/
  twist : ℝ
  twist_eq : twist = 1 ∨ twist = -1
  continuous_toFun : Continuous toFun
  map_add_one : ∀ x y, toFun (x + 1, y) = toFun (x, twist * y)
  injective_mod : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → toFun p = toFun q →
    ∃ n : ℤ, q = (p.1 + n, twist ^ n * p.2)

namespace CurveStrip

variable (Θ : CurveStrip X)

/-- The curve along the middle of a strip. -/
def core (x : ℝ) : X := Θ.toFun (x, 0)

/-- The core of a strip is continuous. -/
theorem continuous_core : Continuous Θ.core :=
  Θ.continuous_toFun.comp (Continuous.prodMk_left 0)

/-- The core of a strip has period one. -/
theorem periodic_core : Function.Periodic Θ.core 1 := fun x => by
  simp [core, Θ.map_add_one]

/-- The core of a strip is injective up to the period. -/
theorem core_injective_mod (s t : ℝ) (h : Θ.core s = Θ.core t) : ∃ n : ℤ, t = s + n := by
  obtain ⟨n, hn⟩ := Θ.injective_mod (s, 0) (t, 0) (by simp) (by simp) h
  exact ⟨n, congrArg Prod.fst hn⟩

/-- A point of a strip off the middle is not on the curve. -/
theorem notMem_range_core {p : ℝ × ℝ} (hp : |p.2| ≤ 1) (h : p.2 ≠ 0) :
    Θ.toFun p ∉ range Θ.core := by
  rintro ⟨t, ht⟩
  obtain ⟨n, hn⟩ := Θ.injective_mod p (t, 0) hp (by simp) ht.symm
  have h0 : Θ.twist ^ n ≠ 0 := zpow_ne_zero _ (by rcases Θ.twist_eq with e | e <;> simp [e])
  exact (mul_ne_zero h0 h) (congrArg Prod.snd hn).symm

/-- Whole periods change a strip by the sign. -/
theorem map_add_int (n : ℤ) (x y : ℝ) : Θ.toFun (x + n, y) = Θ.toFun (x, Θ.twist ^ n * y) := by
  have hne : Θ.twist ≠ 0 := by rcases Θ.twist_eq with e | e <;> simp [e]
  induction n using Int.induction_on generalizing y with
  | zero => simp
  | succ n ih =>
    rw [show x + ((n : ℤ) + 1 : ℤ) = x + (n : ℤ) + 1 by push_cast; ring, Θ.map_add_one, ih,
      zpow_add_one₀ hne, mul_assoc]
  | pred n ih =>
    have h := Θ.map_add_one (x + ((-(n : ℤ) - 1 : ℤ) : ℝ)) (Θ.twist * y)
    have hsq : Θ.twist * Θ.twist = 1 := by rcases Θ.twist_eq with e | e <;> simp [e]
    rw [← mul_assoc, hsq, one_mul,
      show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (-(n : ℤ) : ℤ) by push_cast; ring, ih] at h
    rw [← h, zpow_sub_one₀ hne, ← eq_inv_of_mul_eq_one_left hsq]
    congr 2
    ring

/-- A strip moved by a homeomorphism of the surface. -/
def map {Y : Type*} [TopologicalSpace Y] (Φ : X ≃ₜ Y) : CurveStrip Y where
  toFun := Φ ∘ Θ.toFun
  twist := Θ.twist
  twist_eq := Θ.twist_eq
  continuous_toFun := Φ.continuous.comp Θ.continuous_toFun
  map_add_one x y := congrArg Φ (Θ.map_add_one x y)
  injective_mod p q hp hq h := Θ.injective_mod p q hp hq (Φ.injective h)

end CurveStrip

/-- A parameter of a curve with a chart centred at its point in which the curve is the real axis
and runs to the right. -/
structure AxisMark (γ : ℝ → X) where
  /-- The parameter. -/
  time : ℝ
  /-- The chart. -/
  chart : OpenPartialHomeomorph X ℂ
  mem_source : γ time ∈ chart.source
  map_time : chart (γ time) = 0
  im_eq_zero_iff : ∀ z ∈ chart.source, (chart z).im = 0 ↔ z ∈ range γ
  eventually_re_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (chart (γ (time + u))).re

namespace AxisMark

variable {γ : ℝ → X}

/-- Near a marked parameter the curve runs along the axis increasingly. -/
theorem exists_strictMonoOn (m : AxisMark γ) (hγ : Continuous γ)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    ∃ r > 0, (∀ u : ℝ, |u| ≤ r → γ (m.time + u) ∈ m.chart.source) ∧
      StrictMonoOn (fun u => (m.chart (γ (m.time + u))).re) (Icc (-r) r) := by
  have hc : Continuous fun u : ℝ => γ (m.time + u) := hγ.comp (continuous_const.add continuous_id)
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hc.continuousAt.preimage_mem_nhds (x := 0)
      (m.chart.open_source.mem_nhds (by simpa using m.mem_source)))
  obtain ⟨r, hr, hrr₀, hr4⟩ : ∃ r, 0 < r ∧ r ≤ r₀ ∧ r ≤ 1 / 4 :=
    ⟨min r₀ (1 / 4), lt_min hr₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hmem : ∀ u : ℝ, |u| ≤ r → γ (m.time + u) ∈ m.chart.source := fun u hu =>
    hsub (by simpa using hu.trans hrr₀)
  set f : ℝ → ℝ := fun u => (m.chart (γ (m.time + u))).re
  have hf : ContinuousOn f (Icc (-r) r) := Complex.continuous_re.comp_continuousOn
    (m.chart.continuousOn.comp hc.continuousOn fun u hu => hmem u (abs_le.2 hu))
  have hfi : InjOn f (Icc (-r) r) := fun u hu v hv huv => by
    have him : ∀ w, |w| ≤ r → (m.chart (γ (m.time + w))).im = 0 := fun w hw =>
      (m.im_eq_zero_iff _ (hmem w hw)).2 (mem_range_self _)
    have := m.chart.injOn (hmem u (abs_le.2 hu)) (hmem v (abs_le.2 hv))
      (Complex.ext huv (by rw [him u (abs_le.2 hu), him v (abs_le.2 hv)]))
    obtain ⟨n, hn⟩ := hinj _ _ this
    have hlt : |(n : ℝ)| < 1 := by
      rw [show (n : ℝ) = v - u by linarith]
      exact abs_lt.2 ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simp [this] at hn
    linarith
  refine ⟨r, hr, hmem, (hf.strictMonoOn_of_injOn_Icc' (by linarith) hfi).resolve_right fun h => ?_⟩
  obtain ⟨u, hpos, hu⟩ := (m.eventually_re_pos.and (Ioo_mem_nhdsGT hr)).exists
  have h0 : f 0 = 0 := by simp [f, m.map_time]
  have := h (a := 0) ⟨by linarith, hr.le⟩ (b := u) ⟨by linarith [hu.1], hu.2.le⟩ hu.1
  simp only [h0] at this
  exact absurd hpos (not_lt.2 this.le)

variable [T2Space X]

/-- A strip about a marked curve can be moved inside a given disc of the chart of the mark so that
near the marked parameter it is a rectangle of the chart. -/
theorem exists_homeomorph_straight (m : AxisMark γ) {Θ : CurveStrip X} (hγ : Θ.core = γ) {R : ℝ}
    (hR : 0 < R) (hRt : closedBall 0 R ⊆ m.chart.target) :
    ∃ (Φ : X ≃ₜ X) (ρ σ : ℝ), 0 < ρ ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ x, x ∉ m.chart.symm '' closedBall 0 R → Φ x = x) ∧
      (∀ x, Φ x ∈ range γ ↔ x ∈ range γ) ∧
      ∀ u v : ℝ, |u| < ρ → |v| < ρ → (⟨u, σ * v⟩ : ℂ) ∈ m.chart.target ∧
        Φ (Θ.toFun (m.time + u, v)) = m.chart.symm ⟨u, σ * v⟩ := by
  subst hγ
  obtain ⟨r₀, hr₀, -, hmono⟩ := m.exists_strictMonoOn Θ.continuous_core Θ.core_injective_mod
  -- the strip near the mark, read in the chart
  let F : ℂ → X := fun z => Θ.toFun (m.time + z.re, z.im)
  have hF : Continuous F := Θ.continuous_toFun.comp (by fun_prop)
  have hF0 : F 0 = Θ.core m.time := by simp [F, CurveStrip.core]
  have hFt : ∀ t : ℝ, F t = Θ.core (m.time + t) := fun t => by simp [F, CurveStrip.core]
  obtain ⟨r₁, hr₁, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hF.continuousAt.preimage_mem_nhds (x := 0)
      (m.chart.open_source.mem_nhds (hF0 ▸ m.mem_source)))
  obtain ⟨r, hr, hrr₀, hrr₁, hr4⟩ : ∃ r, 0 < r ∧ r ≤ r₀ ∧ r ≤ r₁ ∧ r ≤ 1 / 4 :=
    ⟨min r₀ (min r₁ (1 / 4)), lt_min hr₀ (lt_min hr₁ (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmem : ∀ z ∈ closedBall (0 : ℂ) r, F z ∈ m.chart.source := fun z hz =>
    hsub (closedBall_subset_closedBall hrr₁ hz)
  set g₀ : ℂ → ℂ := fun z => m.chart (F z) with hg₀
  have hc : ContinuousOn g₀ (closedBall 0 r) :=
    m.chart.continuousOn.comp hF.continuousOn hmem
  have hre : ∀ z ∈ closedBall (0 : ℂ) r, |z.re| ≤ r ∧ |z.im| ≤ r := fun z hz =>
    ⟨(Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz),
      (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)⟩
  have hi : InjOn g₀ (closedBall 0 r) := fun z hz w hw h => by
    obtain ⟨n, hn⟩ := Θ.injective_mod _ _ (le_trans (hre z hz).2 (by linarith))
      (le_trans (hre w hw).2 (by linarith)) (m.chart.injOn (hmem z hz) (hmem w hw) h)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    have hlt : |(n : ℝ)| < 1 := by
      rw [show (n : ℝ) = w.re - z.re by linarith [show m.time + w.re = m.time + z.re + n from h1]]
      exact abs_lt.2 ⟨by linarith [abs_le.1 (hre w hw).1, abs_le.1 (hre z hz).1],
        by linarith [abs_le.1 (hre w hw).1, abs_le.1 (hre z hz).1]⟩
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst this
    exact Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)
  have him : ∀ z ∈ closedBall (0 : ℂ) r, (g₀ z).im = 0 ↔ z.im = 0 := fun z hz => by
    rw [hg₀, m.im_eq_zero_iff _ (hmem z hz)]
    refine ⟨fun h => by_contra fun hne =>
      Θ.notMem_range_core (le_trans (hre z hz).2 (by linarith)) hne h, fun h => ?_⟩
    exact ⟨m.time + z.re, by simp [F, CurveStrip.core, h]⟩
  have h00 : g₀ 0 = 0 := by
    show m.chart (F 0) = 0
    rw [hF0, m.map_time]
  -- the sides
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 →
      (∀ z ∈ ball (0 : ℂ) r, 0 < s * z.im → 0 < (g₀ z).im) ∨
      ∀ z ∈ ball (0 : ℂ) r, 0 < s * z.im → (g₀ z).im < 0 := by
    intro s hs
    have hlin : IsLinearMap ℝ fun z : ℂ => s * z.im :=
      ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩
    have hS : Convex ℝ (ball (0 : ℂ) r ∩ {z | 0 < s * z.im}) :=
      (convex_ball _ _).inter (convex_halfSpace_gt hlin 0)
    have himg : IsPreconnected ((fun z => (g₀ z).im) '' (ball (0 : ℂ) r ∩ {z | 0 < s * z.im})) :=
      hS.isPreconnected.image _ (Complex.continuous_im.comp_continuousOn
        (hc.mono (inter_subset_left.trans ball_subset_closedBall)))
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨z, hz, hzs, hzg⟩, w, hw, hws, hwg⟩ := hcon
    obtain ⟨y, hy, hy0⟩ := himg.Icc_subset (mem_image_of_mem _ ⟨hz, hzs⟩)
      (mem_image_of_mem _ ⟨hw, hws⟩) ⟨hzg, hwg⟩
    have := (him y (ball_subset_closedBall hy.1)).1 hy0
    have hy2 : 0 < s * y.im := hy.2
    rw [this] at hy2
    simp at hy2
  have hopen : g₀ '' ball 0 r ∈ 𝓝 0 :=
    ((isOpen_image_of_continuousOn_injOn isOpen_ball (hc.mono ball_subset_closedBall)
      (hi.mono ball_subset_closedBall))).mem_nhds ⟨0, mem_ball_self hr, h00⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hopen
  obtain ⟨σ, hσ, hup, hdown⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ z ∈ ball (0 : ℂ) r, 0 < σ * z.im → 0 < (g₀ z).im) ∧
      ∀ z ∈ ball (0 : ℂ) r, σ * z.im < 0 → (g₀ z).im < 0 := by
    have hpick : ∀ η : ℝ, |η| < δ → η ≠ 0 → ∃ z ∈ ball (0 : ℂ) r, (g₀ z).im = η ∧ z.im ≠ 0 :=
      fun η hη hne => by
        obtain ⟨z, hz, hzg⟩ := hδsub (show (⟨0, η⟩ : ℂ) ∈ ball 0 δ by
          rw [mem_ball_zero_iff, show (⟨0, η⟩ : ℂ) = (η : ℂ) * Complex.I by
            apply Complex.ext <;> simp]
          simpa using hη)
        exact ⟨z, hz, by rw [hzg], fun h => hne (by
          have := (him z (ball_subset_closedBall hz)).2 h
          rwa [hzg] at this)⟩
    obtain ⟨zp, hzp, hzpg, hzp0⟩ := hpick (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
      (half_pos hδ).ne'
    obtain ⟨zn, hzn, hzng, hzn0⟩ := hpick (-(δ / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith) (neg_ne_zero.2 (half_pos hδ).ne')
    rcases hside 1 (.inl rfl) with h1 | h1 <;> rcases hside (-1) (.inr rfl) with h2 | h2
    · exfalso
      rcases lt_or_gt_of_ne hzn0 with h | h
      · linarith [h2 zn hzn (by linarith)]
      · linarith [h1 zn hzn (by linarith)]
    · exact ⟨1, .inl rfl, h1, fun z hz h => h2 z hz (by linarith)⟩
    · exact ⟨-1, .inr rfl, h2, fun z hz h => h1 z hz (by linarith)⟩
    · exfalso
      rcases lt_or_gt_of_ne hzp0 with h | h
      · linarith [h2 zp hzp (by linarith)]
      · linarith [h1 zp hzp (by linarith)]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let flip : ℂ → ℂ := fun z => ⟨z.re, σ * z.im⟩
  have hflip2 : ∀ z, flip (flip z) = z := fun z =>
    Complex.ext rfl (by simp [flip, ← mul_assoc, hσσ])
  have hflipn : ∀ z, ‖flip z‖ = ‖z‖ := fun z => by
    rcases hσ with rfl | rfl <;> simp [flip, Complex.norm_eq_sqrt_sq_add_sq]
  have hflipc : Continuous flip := Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun z : ℂ => (z.re, σ * z.im) by fun_prop)
  have hflipm : MapsTo flip (closedBall 0 (r / 2)) (closedBall 0 r) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [hflipn]; linarith
  have hball : ∀ z ∈ closedBall (0 : ℂ) (r / 2), flip z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, hflipn]; linarith
  have hreal : ∀ t : ℝ, flip t = t := fun t => Complex.ext rfl (by simp [flip])
  obtain ⟨Φp, ρ, hρ, hρr, hΦg, hΦid, hΦim⟩ := PlaneGerm.exists_homeomorph_germ_of_axis
    (g := g₀ ∘ flip) (half_pos hr) hR
    (hc.comp hflipc.continuousOn hflipm)
    (fun a ha b hb h => by
      have := congrArg flip (hi (hflipm ha) (hflipm hb) h)
      rwa [hflip2, hflip2] at this)
    (by simp [show flip 0 = 0 from Complex.ext rfl (by simp [flip]), h00])
    (fun t ht => by
      simp only [Function.comp_apply, hreal]
      exact (him t (by simpa using ht.trans (by linarith))).2 (Complex.ofReal_im t))
    (by
      refine (hmono.mono (Icc_subset_Icc (by linarith) (by linarith))).congr fun t ht => ?_
      simp [hreal, hg₀, hFt])
    (fun z hz h => hup _ (hball z hz) (by simpa [flip, ← mul_assoc, hσσ] using h))
    (fun z hz h => hdown _ (hball z hz) (by simpa [flip, ← mul_assoc, hσσ] using h))
  obtain ⟨Φ, hΦin, hΦout⟩ := exists_homeomorph_extend_chart m.chart
    (isCompact_closedBall (0 : ℂ) R) hRt Φp.symm fun z hz => by
      rw [Φp.symm_apply_eq, hΦid z (le_of_lt (by simpa using hz))]
  refine ⟨Φ, ρ / 2, σ, half_pos hρ, hσ, hΦout, fun x => ?_, fun u v hu hv => ?_⟩
  · by_cases hx : x ∈ m.chart.source
    · obtain ⟨h1, h2⟩ := hΦin x hx
      rw [← m.im_eq_zero_iff _ h1, ← m.im_eq_zero_iff _ hx, h2, ← hΦim (Φp.symm (m.chart x)),
        Φp.apply_symm_apply]
    · rw [hΦout x fun ⟨a, ha, hax⟩ => hx (hax ▸ m.chart.map_target (hRt ha))]
  · have hn : ‖(⟨u, v⟩ : ℂ)‖ ≤ ρ := (Complex.norm_le_abs_re_add_abs_im _).trans
      (by show |u| + |v| ≤ ρ; linarith)
    have hz : (⟨u, v⟩ : ℂ) ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]; linarith
    obtain ⟨h1, h2⟩ := hΦin _ (hmem _ hz)
    have hval : m.chart (Φ (F ⟨u, v⟩)) = ⟨u, σ * v⟩ := by
      rw [h2]
      show Φp.symm (g₀ ⟨u, v⟩) = flip ⟨u, v⟩
      rw [Φp.symm_apply_eq, hΦg _ (by rw [hflipn]; exact hn), Function.comp_apply, hflip2]
    refine ⟨hval ▸ m.chart.map_source h1, ?_⟩
    rw [← hval, m.chart.left_inv h1]

end AxisMark

/-- A strip about a marked curve can be moved, keeping the curve, so that near each of finitely
many marks with disjoint discs it is a rectangle of the chart of the mark. -/
theorem CurveStrip.exists_straight [T2Space X] {κ : Type*} [Finite κ] (Θ : CurveStrip X)
    (m : κ → AxisMark Θ.core) {R : κ → ℝ} (hR : ∀ k, 0 < R k)
    (hRt : ∀ k, closedBall 0 (R k) ⊆ (m k).chart.target)
    (hd : Pairwise fun k l =>
      Disjoint ((m k).chart.symm '' closedBall 0 (R k)) ((m l).chart.symm '' closedBall 0 (R l))) :
    ∃ Θ' : CurveStrip X, range Θ'.core = range Θ.core ∧
      (∀ k, Θ'.core (m k).time = Θ.core (m k).time) ∧
      ∀ k, ∃ ρ σ : ℝ, 0 < ρ ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ u v : ℝ, |u| < ρ → |v| < ρ → (⟨u, σ * v⟩ : ℂ) ∈ (m k).chart.target ∧
          Θ'.toFun ((m k).time + u, v) = (m k).chart.symm ⟨u, σ * v⟩ := by
  classical
  have := Fintype.ofFinite κ
  choose Φ ρ σ hρ hσ hout hrange hloc using fun k =>
    (m k).exists_homeomorph_straight rfl (hR k) (hRt k)
  set T : κ → Set X := fun k => (m k).chart.symm '' closedBall 0 (R k)
  have hmaps : ∀ k, ∀ x ∈ T k, Φ k x ∈ T k := fun k x hx => by
    by_contra h
    have := (Φ k).injective (hout k _ h)
    exact h (this.symm ▸ hx)
  have key : ∀ s : Finset κ, ∃ Ψ : X ≃ₜ X,
      (∀ k ∈ s, EqOn Ψ (Φ k) (T k)) ∧ (∀ x, (∀ k ∈ s, x ∉ T k) → Ψ x = x) ∧
        ∀ x, Ψ x ∈ range Θ.core ↔ x ∈ range Θ.core := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl, fun _ => Iff.rfl⟩
    | insert a s ha ih =>
      obtain ⟨Ψ, h1, h2, h3⟩ := ih
      refine ⟨Ψ.trans (Φ a), fun k hk x hx => ?_, fun x hx => ?_,
        fun x => (hrange a _).trans (h3 x)⟩
      · show Φ a (Ψ x) = Φ k x
        rcases Finset.mem_insert.1 hk with rfl | hk
        · rw [h2 x fun l hl => Set.disjoint_left.1
            (hd (show k ≠ l from fun h => ha (h.symm ▸ hl))) hx]
        · rw [h1 k hk hx, hout a _
            (Set.disjoint_left.1 (hd (show k ≠ a from fun h => ha (h ▸ hk))) (hmaps k x hx))]
      · show Φ a (Ψ x) = x
        rw [h2 x fun l hl => hx l (Finset.mem_insert_of_mem hl),
          hout a x (hx a (Finset.mem_insert_self _ _))]
  obtain ⟨Ψ, hΨin, hΨout, hΨr⟩ := key Finset.univ
  have hfix : ∀ k, Ψ (Θ.core (m k).time) = Θ.core (m k).time := fun k => by
    have h := hloc k 0 0 (by simpa using hρ k) (by simpa using hρ k)
    have h0 : (⟨0, σ k * 0⟩ : ℂ) = 0 := Complex.ext rfl (by simp)
    rw [h0] at h
    have hx : Θ.core (m k).time ∈ T k :=
      ⟨0, mem_closedBall_self (hR k).le, by
        rw [← (m k).map_time, (m k).chart.left_inv (m k).mem_source]⟩
    rw [hΨin k (Finset.mem_univ k) hx]
    calc Φ k (Θ.core (m k).time) = Φ k (Θ.toFun ((m k).time + 0, 0)) := by
          rw [add_zero]; rfl
      _ = (m k).chart.symm 0 := h.2
      _ = Θ.core (m k).time := by
          rw [← (m k).map_time, (m k).chart.left_inv (m k).mem_source]
  refine ⟨Θ.map Ψ, ?_, hfix, fun k => ?_⟩
  · ext x
    refine ⟨?_, fun ⟨t, ht⟩ => ?_⟩
    · rintro ⟨t, rfl⟩
      exact (hΨr _).2 (mem_range_self t)
    · obtain ⟨s, hs⟩ := (hΨr (Ψ.symm x)).1 (by rw [Ψ.apply_symm_apply]; exact ⟨t, ht⟩)
      exact ⟨s, show Ψ (Θ.core s) = x by rw [hs, Ψ.apply_symm_apply]⟩
  -- near the mark the strip lies in the disc of the mark
  have hnhds : T k ∈ 𝓝 (Θ.core (m k).time) := by
    have hop : IsOpen ((m k).chart.symm '' ball 0 (R k)) :=
      (m k).chart.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hRt k))
    refine mem_of_superset (hop.mem_nhds ⟨0, mem_ball_self (hR k), ?_⟩)
      (image_mono ball_subset_closedBall)
    rw [← (m k).map_time, (m k).chart.left_inv (m k).mem_source]
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 (Θ.continuous_toFun.continuousAt.preimage_mem_nhds
    (x := ((m k).time, 0)) hnhds)
  refine ⟨min (ρ k) δ, σ k, lt_min (hρ k) hδ, hσ k, fun u v hu hv => ?_⟩
  obtain ⟨h1, h2⟩ := hloc k u v (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
  refine ⟨h1, ?_⟩
  show Ψ (Θ.toFun _) = _
  rw [hΨin k (Finset.mem_univ k) (hδT ?_), h2]
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by simpa using hu.trans_le (min_le_right _ _),
    by simpa using hv.trans_le (min_le_right _ _)⟩

end Canon
