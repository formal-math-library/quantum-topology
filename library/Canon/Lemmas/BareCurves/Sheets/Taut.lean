/-
Taut functions between two obstacles on a Riemann surface: existence.
-/
import Canon.Lemmas.BareCurves.Sheets.Submean

/-!
# Taut functions

Between two continuous functions `f ≤ Φ` on a compact Riemann surface that agree on its boundary
there is a taut function: it is subharmonic where it does not touch `f`, and superharmonic where it
does not touch `Φ`.  It is the largest function between `f` and `Φ` that is subharmonic where it is
greater than `f`.

## Main definitions

* `BareCurves.Sheets.IsTaut f Φ V`: the function `V` is taut between `f` and `Φ`.
* `BareCurves.Sheets.taut f Φ`: the taut function.

## Main result

* `BareCurves.Sheets.isTaut_taut`: it exists.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Real Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The function `s` lies between `f` and `Φ`, and is subharmonic where it does not touch `f`. -/
structure IsUnder (f Φ s : S → ℝ) : Prop where
  continuous : Continuous s
  left_le : ∀ p, f p ≤ s p
  le_right : ∀ p, s p ≤ Φ p
  isSubmean : ∀ p, f p < s p → IsSubmean s p

/-- The function `V` is **taut** between the obstacles `f` and `Φ`: it is subharmonic where it does
not touch `f`, and superharmonic where it does not touch `Φ`. -/
structure IsTaut (f Φ V : S → ℝ) : Prop extends IsUnder f Φ V where
  isSubmean_neg : ∀ p, V p < Φ p → IsSubmean (-V) p

/-- The largest function between `f` and `Φ` that is subharmonic where it does not touch `f`. -/
def taut (f Φ : S → ℝ) (p : S) : ℝ :=
  ⨆ s : {s : S → ℝ // IsUnder f Φ s}, s.1 p

/-- The map `γ` is a coordinate at each point of the closed disc of radius `r`. -/
def IsDiscOn (γ : ℂ → S) (r : ℝ) : Prop :=
  InjOn γ (closedBall 0 r) ∧
    ∀ z ∈ closedBall (0 : ℂ) r, IsDisc (fun y => γ (z + y)) ∧ map γ (𝓝 z) = 𝓝 (γ z)

theorem IsDisc.eventually_isDiscOn {γ : ℂ → S} (hγ : IsDisc γ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsDiscOn γ r := by
  obtain ⟨U, hU, hinj⟩ := hγ.1
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hγ.eventually.and (hU : ∀ᶠ z in 𝓝 0, z ∈ U))
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have h1 : closedBall (0 : ℂ) r ⊆ ball 0 ε := closedBall_subset_ball hr.2
  exact ⟨hinj.mono fun z hz => (h z (h1 hz)).2, fun z hz => (h z (h1 hz)).1⟩

theorem IsDisc.exists_isDiscOn {γ : ℂ → S} (hγ : IsDisc γ) {N : Set S} (hN : N ∈ 𝓝 (γ 0)) :
    ∃ r > 0, IsDiscOn γ (4 * r) ∧ ∀ z ∈ closedBall (0 : ℂ) (4 * r), γ z ∈ N := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hγ.continuousAt.self_of_nhds.eventually_mem hN)
  obtain ⟨R, hR, hR0, hRε⟩ := (hγ.eventually_isDiscOn.and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨R / 4, by positivity, ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num)]
  exact ⟨hR, fun z hz => h z (closedBall_subset_ball hRε hz)⟩

namespace IsDiscOn

variable {γ : ℂ → S} {r : ℝ} (hγ : IsDiscOn γ r)

include hγ

theorem mono {t : ℝ} (ht : t ≤ r) : IsDiscOn γ t :=
  ⟨hγ.1.mono (closedBall_subset_closedBall ht), fun z hz =>
    hγ.2 z (closedBall_subset_closedBall ht hz)⟩

theorem continuousAt {z : ℂ} (hz : z ∈ closedBall 0 r) : ContinuousAt γ z := (hγ.2 z hz).2.le

theorem continuousOn : ContinuousOn γ (closedBall 0 r) := fun _ hz =>
  (hγ.continuousAt hz).continuousWithinAt

theorem continuousOn_comp {s : S → ℝ} (hs : Continuous s) :
    ContinuousOn (s ∘ γ) (closedBall 0 r) := hs.comp_continuousOn hγ.continuousOn

theorem isClosed_image [T2Space S] {t : ℝ} (ht : t ≤ r) : IsClosed (γ '' closedBall 0 t) :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (hγ.continuousOn.mono (closedBall_subset_closedBall ht))).isClosed

theorem isOpen_image {t : ℝ} (ht : t ≤ r) : IsOpen (γ '' ball 0 t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [← (hγ.2 z (closedBall_subset_closedBall ht (ball_subset_closedBall hz))).2]
  exact image_mem_map (isOpen_ball.mem_nhds hz)

theorem isSubmeanAt {s : S → ℝ} {z : ℂ} (hz : z ∈ closedBall 0 r) (h : IsSubmean s (γ z)) :
    IsSubmeanAt (s ∘ γ) z := by
  have h1 := h _ (hγ.2 z hz).1 (by simp)
  filter_upwards [h1] with ρ hρ
  rw [← circleAverage_map_add_const]
  simpa [Function.comp_def, add_comm] using hρ

end IsDiscOn

variable {f Φ s : S → ℝ}

section Modification

variable [BorderedRiemannSurface S] {γ : ℂ → S} {r : ℝ} {φ : ℂ → ℝ}

open Classical in
/-- The function `s`, raised in a disc to the harmonic function with the boundary values `φ`. -/
private def raise (s : S → ℝ) (γ : ℂ → S) (φ : ℂ → ℝ) (r : ℝ) (q : S) : ℝ :=
  if q ∈ γ '' ball 0 r then max (s q) (poisson φ r (Function.invFunOn γ (closedBall 0 r) q))
  else s q

/-- **Poisson modification.** -/
theorem IsUnder.exists_ge (hs : IsUnder f Φ s) (hγ : IsDiscOn γ r)
    (hφ : ContinuousOn φ (sphere 0 r)) (h1 : ∀ z ∈ sphere 0 r, φ z ≤ s (γ z))
    (h2 : ∀ z ∈ ball 0 r, poisson φ r z ≤ Φ (γ z)) :
    ∃ t, IsUnder f Φ t ∧ ∀ z ∈ closedBall 0 r, poisson φ r z ≤ t (γ z) := by
  classical
  have hinv {z : ℂ} (hz : z ∈ closedBall 0 r) :
      Function.invFunOn γ (closedBall 0 r) (γ z) = z := hγ.1.leftInvOn_invFunOn hz
  have hnot {z : ℂ} (hz : z ∈ sphere 0 r) : γ z ∉ γ '' ball 0 r := by
    rintro ⟨y, hy, hyz⟩
    rw [hγ.1 (ball_subset_closedBall hy) (sphere_subset_closedBall hz) hyz] at hy
    exact absurd (mem_sphere.1 hz) (mem_ball.1 hy).ne
  -- the value in the disc
  have hval {z : ℂ} (hz : z ∈ closedBall 0 r) :
      raise s γ φ r (γ z) = max (s (γ z)) (poisson φ r z) := by
    rcases (mem_closedBall.1 hz).lt_or_eq with h | h
    · rw [raise, if_pos (mem_image_of_mem γ (show z ∈ ball 0 r from h)), hinv hz]
    · rw [raise, if_neg (hnot h), poisson_of_mem_sphere h, max_eq_left (h1 z h)]
  have hout {q : S} (hq : q ∉ γ '' ball 0 r) : raise s γ φ r q = s q := if_neg hq
  have hle (q : S) : s q ≤ raise s γ φ r q := by
    rw [raise]
    split_ifs
    exacts [le_max_left _ _, le_rfl]
  have hopen := hγ.isOpen_image le_rfl
  have hcomp : IsCompact (γ '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn hγ.continuousOn
  have hc1 : ContinuousOn (raise s γ φ r) (γ '' closedBall 0 r) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    have h3 : ContinuousOn (fun z => max (s (γ z)) (poisson φ r z)) (closedBall 0 r) :=
      (hγ.continuousOn_comp hs.continuous).sup (continuousOn_poisson hφ)
    obtain ⟨D, hD, hDC⟩ := continuousOn_iff_isClosed.1 h3 C hC
    refine ⟨γ '' (D ∩ closedBall 0 r), (((isCompact_closedBall 0 r).inter_left
      hD).image_of_continuousOn (hγ.continuousOn.mono inter_subset_right)).isClosed, ?_⟩
    rw [← hDC]
    ext q
    constructor
    · rintro ⟨hq, z, hz, rfl⟩
      exact ⟨⟨z, ⟨by rw [mem_preimage, ← hval hz]; exact hq, hz⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, hz'⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hval hz']; exact hz, z, hz', rfl⟩
  have hc2 : ContinuousOn (raise s γ φ r) (γ '' ball 0 r)ᶜ :=
    hs.continuous.continuousOn.congr fun q hq => hout hq
  have hc : Continuous (raise s γ φ r) := by
    rw [← continuousOn_univ]
    have h3 : (univ : Set S) = γ '' closedBall 0 r ∪ (γ '' ball 0 r)ᶜ := by
      refine (eq_univ_of_forall fun q => ?_).symm
      by_cases hq : q ∈ γ '' ball 0 r
      · exact Or.inl (image_mono ball_subset_closedBall hq)
      · exact Or.inr hq
    rw [h3]
    exact hc1.union_of_isClosed hc2 hcomp.isClosed hopen.isClosed_compl
  have hsub (p : S) (hp : f p < raise s γ φ r p) (h : raise s γ φ r p = s p) :
      IsSubmean (raise s γ φ r) p :=
    (hs.isSubmean p (h ▸ hp)).of_le (Eventually.of_forall fun q => hs.continuous.continuousAt)
      (Eventually.of_forall fun q => hc.continuousAt) (Eventually.of_forall hle) h.le
  refine ⟨raise s γ φ r, ⟨hc, fun q => (hs.left_le q).trans (hle q), fun q => ?_, fun p hp => ?_⟩,
    fun z hz => ?_⟩
  · by_cases hq : q ∈ γ '' ball 0 r
    · obtain ⟨z, hz, rfl⟩ := hq
      rw [hval (ball_subset_closedBall hz)]
      exact max_le (hs.le_right _) (h2 z hz)
    · rw [hout hq]
      exact hs.le_right q
  · by_cases h : raise s γ φ r p = s p
    · exact hsub p hp h
    have hp' : p ∈ γ '' ball 0 r := not_not.1 fun h' => h (hout h')
    obtain ⟨z, hz, rfl⟩ := hp'
    have hz' := ball_subset_closedBall hz
    rw [hval hz'] at h
    have h3 : s (γ z) < poisson φ r z := not_le.1 fun h' => h (max_eq_left h')
    -- near the point the function is harmonic
    obtain ⟨F, hF, hF'⟩ := exists_analyticOnNhd_poisson hφ
    have hadd : Tendsto (fun y : ℂ => z + y) (𝓝 0) (𝓝 z) := by
      have : Continuous fun y : ℂ => z + y := by fun_prop
      simpa using this.tendsto 0
    have hev : ∀ᶠ y in 𝓝 z, raise s γ φ r (γ y) = (F y).re := by
      have h4 : ∀ᶠ y in 𝓝 z, s (γ y) < poisson φ r y := by
        refine ContinuousAt.eventually_lt ?_ ?_ h3
        · exact hs.continuous.continuousAt.comp (hγ.continuousAt hz')
        · exact (continuousOn_poisson hφ).continuousAt
            (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
      filter_upwards [h4, isOpen_ball.mem_nhds hz] with y h5 h6
      rw [hval (ball_subset_closedBall h6), max_eq_right h5.le, hF' y h6]
    have h5 : AnalyticAt ℂ (fun y : ℂ => F (z + y)) 0 := by
      have h6 : AnalyticAt ℂ (fun y : ℂ => z + y) 0 := by fun_prop
      exact AnalyticAt.comp (g := F) (by simpa using hF z hz) h6
    simpa using isSubmean_of_re (hγ.2 z hz').1 h5 (hadd.eventually hev)
  · rw [hval hz]
    exact le_max_right _ _

end Modification

theorem bddAbove_under (p : S) :
    BddAbove (range fun s : {s : S → ℝ // IsUnder f Φ s} => s.1 p) :=
  ⟨Φ p, by rintro _ ⟨s, rfl⟩; exact s.2.le_right p⟩

theorem IsUnder.le_taut (hs : IsUnder f Φ s) (p : S) : s p ≤ taut f Φ p :=
  le_ciSup (bddAbove_under p) ⟨s, hs⟩

variable (hf : Continuous f) (hΦ : Continuous Φ) (hle : ∀ p, f p ≤ Φ p)

include hf hle

theorem isUnder_self : IsUnder f Φ f :=
  ⟨hf, fun _ => le_rfl, hle, fun _ h => absurd h (lt_irrefl _)⟩

theorem taut_le {p : S} {a : ℝ} (h : ∀ s, IsUnder f Φ s → s p ≤ a) : taut f Φ p ≤ a :=
  have : Nonempty {s : S → ℝ // IsUnder f Φ s} := ⟨⟨f, isUnder_self hf hle⟩⟩
  ciSup_le fun s => h s.1 s.2

theorem exists_lt_of_lt_taut {p : S} {a : ℝ} (h : a < taut f Φ p) :
    ∃ s, IsUnder f Φ s ∧ a < s p := by
  by_contra! h'
  exact absurd h (taut_le hf hle h').not_gt

variable [BorderedRiemannSurface S]

include hΦ

theorem continuousAt_taut {p : S} (hp : p ∈ (𝓡∂ 2).interior S) : ContinuousAt (taut f Φ) p := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isDisc hp
  rw [Metric.continuousAt_iff']
  intro ε' hε'
  set ε := ε' / 8 with hε
  have hε0 : 0 < ε := by positivity
  -- a disc in which the obstacles are almost constant
  have hfγ : ∀ᶠ z in 𝓝 (0 : ℂ), |f (γ z) - f (γ 0)| < ε ∧ |Φ (γ z) - Φ (γ 0)| < ε := by
    have h1 := hγ.continuousAt.self_of_nhds
    exact ((Metric.continuousAt_iff'.1 (hf.continuousAt.comp h1) ε hε0).and
      (Metric.continuousAt_iff'.1 (hΦ.continuousAt.comp h1) ε hε0)).mono fun z hz => hz
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 hfγ
  obtain ⟨r, hr, hr0, hrρ⟩ := (hγ.eventually_isDiscOn.and (Ioo_mem_nhdsGT hρ)).exists
  have hball {z : ℂ} (hz : z ∈ closedBall 0 r) := hρ' z (closedBall_subset_ball hrρ hz)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr0.le
  set M := |f (γ 0)| + |Φ (γ 0)| + ε
  have hM {s : S → ℝ} (hs : IsUnder f Φ s) {z : ℂ} (hz : z ∈ closedBall 0 r) : |s (γ z)| ≤ M := by
    have h1 := abs_lt.1 (hball hz).1
    have h2 := abs_lt.1 (hball hz).2
    have h3 := hs.left_le (γ z)
    have h4 := hs.le_right (γ z)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (f (γ 0)), le_abs_self (Φ (γ 0)), abs_nonneg (f (γ 0)),
      abs_nonneg (Φ (γ 0))]
  -- below
  have hlow : ∀ᶠ q in 𝓝 (γ 0), taut f Φ (γ 0) - ε' < taut f Φ q := by
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_taut hf hle (sub_lt_self (taut f Φ (γ 0)) hε')
    filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds hs')] with q hq
    exact hq.trans_le (hs.le_taut q)
  -- above
  have hup : ∀ᶠ z in 𝓝 (0 : ℂ), taut f Φ (γ z) ≤ taut f Φ (γ 0) + 5 * ε := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 * ‖z‖ / (r - ‖z‖) * M < ε := by
      have : ContinuousAt (fun z : ℂ => 2 * ‖z‖ / (r - ‖z‖) * M) 0 := by
        refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) continuousAt_const
        simpa using hr0.ne'
      exact this.eventually_lt continuousAt_const (by simpa using hε0)
    filter_upwards [h1, ball_mem_nhds (0 : ℂ) hr0] with z hz hzr
    refine taut_le hf hle fun s hs => ?_
    have hsγ := hr.continuousOn_comp hs.continuous
    have hsγ' : ContinuousOn (s ∘ γ) (sphere 0 r) := hsγ.mono sphere_subset_closedBall
    have hz' := ball_subset_closedBall hzr
    have hadd (a : ℝ) (y : ℂ) : poisson (fun z => s (γ z) + a) r y = poisson (s ∘ γ) r y + a := by
      have := poisson_add (z := y) hsγ' (continuousOn_const (c := a))
      rwa [poisson_const] at this
    -- the modified function
    obtain ⟨t, ht, ht'⟩ := hs.exists_ge (φ := fun z => s (γ z) + -(2 * ε)) hr
      (hsγ'.add continuousOn_const) (fun y _ => by linarith) fun y hy => by
        have h2 := poisson_mono (φ := fun z => s (γ z) + -(2 * ε)) (φ' := fun _ => Φ (γ 0) - ε)
          (hsγ'.add continuousOn_const) continuousOn_const (fun ζ hζ => by
            have h3 := hs.le_right (γ ζ)
            have h4 := abs_lt.1 (hball (sphere_subset_closedBall hζ)).2
            linarith) (ball_subset_closedBall hy)
        rw [poisson_const] at h2
        have h4 := abs_lt.1 (hball (ball_subset_closedBall hy)).2
        linarith
    have h2 := (ht' 0 h0).trans (ht.le_taut (γ 0))
    rw [hadd] at h2
    -- the function is below a harmonic one
    have hmax : ContinuousOn (fun z => max (s (γ z)) (f (γ 0) + ε)) (sphere 0 r) :=
      hsγ'.sup continuousOn_const
    have h3 : s (γ z) ≤ poisson (fun z => max (s (γ z)) (f (γ 0) + ε)) r z := by
      refine le_poisson hmax hsγ (fun y _ => le_max_left _ _) (fun y hy hy' => ?_) hz'
      have h4 := poisson_mono (continuousOn_const (c := f (γ 0) + ε)) hmax
        (fun ζ _ => le_max_right _ _) (ball_subset_closedBall hy)
      rw [poisson_const] at h4
      have h5 := abs_lt.1 (hball (ball_subset_closedBall hy)).1
      exact hr.isSubmeanAt (ball_subset_closedBall hy) (hs.isSubmean _ (by
        have : (s ∘ γ) y = s (γ y) := rfl
        linarith))
    have h4 := poisson_mono hmax (hsγ'.add (continuousOn_const (c := 2 * ε))) (fun ζ hζ => by
      have h5 := abs_lt.1 (hball (sphere_subset_closedBall hζ)).1
      have h6 := hs.left_le (γ ζ)
      exact max_le (by simp; positivity) (by simp; linarith)) hz'
    have h5 := poisson_add (z := z) hsγ' (continuousOn_const (c := 2 * ε))
    rw [poisson_const] at h5
    have h5' : poisson ((s ∘ γ) + fun _ => 2 * ε) r z =
      poisson (fun x => (s ∘ γ) x + 2 * ε) r z := rfl
    have h6 := (abs_le.1 (abs_poisson_sub_le hsγ' (fun ζ hζ => hM hs (sphere_subset_closedBall hζ))
      hzr)).2
    linarith
  have hup' : ∀ᶠ q in 𝓝 (γ 0), taut f Φ q ≤ taut f Φ (γ 0) + 5 * ε := by
    rwa [← hγ.eventually.self_of_nhds.2, eventually_map]
  filter_upwards [hlow, hup'] with q h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The taut function** exists. -/
theorem isTaut_taut (hb : ∀ p ∈ (𝓡∂ 2).boundary S, f p = Φ p) : IsTaut f Φ (taut f Φ) := by
  have hl (p : S) : f p ≤ taut f Φ p := (isUnder_self hf hle).le_taut p
  have hr (p : S) : taut f Φ p ≤ Φ p := taut_le hf hle fun s hs => hs.le_right p
  have hc : Continuous (taut f Φ) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ (𝓡∂ 2).interior S
    · exact continuousAt_taut hf hΦ hle hp
    · have hp' : f p = Φ p := hb p (by rwa [← ModelWithCorners.compl_interior])
      have h1 : taut f Φ p = f p := le_antisymm (hp' ▸ hr p) (hl p)
      rw [ContinuousAt, h1]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hf.continuousAt ?_ hl hr
      rw [hp']
      exact hΦ.continuousAt
  -- it is itself a competitor
  have hu : IsUnder f Φ (taut f Φ) := by
    refine ⟨hc, hl, hr, ?_⟩
    rintro _ hp γ hγ rfl
    obtain ⟨c, hc1, hc2⟩ := exists_between hp
    have h1 : ∀ᶠ q in 𝓝 (γ 0), f q < c ∧ c < taut f Φ q :=
      (hf.continuousAt.eventually (gt_mem_nhds hc1)).and (hc.continuousAt.eventually
        (lt_mem_nhds hc2))
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1
      (hγ.continuousAt.self_of_nhds.eventually h1)
    filter_upwards [hγ.eventually_isDiscOn, Ioo_mem_nhdsGT hρ] with r hr ⟨hr0, hrρ⟩
    have hball {z : ℂ} (hz : z ∈ closedBall 0 r) := hρ' z (closedBall_subset_ball hrρ hz)
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr0.le
    have hV : ContinuousOn (taut f Φ ∘ γ) (sphere 0 r) :=
      (hr.continuousOn_comp hc).mono sphere_subset_closedBall
    rw [← poisson_zero hr0]
    refine taut_le hf hle fun s hs => ?_
    refine le_poisson (w := s ∘ γ) hV (hr.continuousOn_comp hs.continuous)
      (fun y _ => hs.le_taut _) (fun y hy hy' => ?_) h0
    have h4 := poisson_mono (continuousOn_const (c := c)) hV
      (fun ζ hζ => (hball (sphere_subset_closedBall hζ)).2.le) (ball_subset_closedBall hy)
    rw [poisson_const] at h4
    have h5 := hball (ball_subset_closedBall hy)
    exact hr.isSubmeanAt (ball_subset_closedBall hy) (hs.isSubmean _ (by
      have : (s ∘ γ) y = s (γ y) := rfl
      linarith))
  refine ⟨hu, ?_⟩
  rintro _ hp γ hγ rfl
  obtain ⟨c, hc1, hc2⟩ := exists_between hp
  have h1 : ∀ᶠ q in 𝓝 (γ 0), taut f Φ q < c ∧ c < Φ q :=
    (hc.continuousAt.eventually (gt_mem_nhds hc1)).and (hΦ.continuousAt.eventually
      (lt_mem_nhds hc2))
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1
    (hγ.continuousAt.self_of_nhds.eventually h1)
  filter_upwards [hγ.eventually_isDiscOn, Ioo_mem_nhdsGT hρ] with r hr ⟨hr0, hrρ⟩
  have hball {z : ℂ} (hz : z ∈ closedBall 0 r) := hρ' z (closedBall_subset_ball hrρ hz)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr0.le
  have hV : ContinuousOn (taut f Φ ∘ γ) (sphere 0 r) :=
    (hr.continuousOn_comp hc).mono sphere_subset_closedBall
  obtain ⟨t, ht, ht'⟩ := hu.exists_ge hr hV (fun y _ => le_rfl) fun y hy => by
    have h4 := poisson_mono hV (continuousOn_const (c := c))
      (fun ζ hζ => (hball (sphere_subset_closedBall hζ)).1.le) (ball_subset_closedBall hy)
    rw [poisson_const] at h4
    exact h4.trans (hball (ball_subset_closedBall hy)).2.le
  have h2 := (ht' 0 h0).trans (ht.le_taut (γ 0))
  rw [poisson_zero hr0] at h2
  have h3 : circleAverage ((-taut f Φ) ∘ γ) 0 r = -circleAverage (taut f Φ ∘ γ) 0 r := by
    have := circleAverage_smul (a := (-1 : ℝ)) (f := taut f Φ ∘ γ) (c := 0) (R := r)
    have h4 : (-1 : ℝ) • (taut f Φ ∘ γ) = (-taut f Φ) ∘ γ := by
      ext
      simp
    rw [h4] at this
    rw [this]
    simp
  rw [h3]
  exact neg_le_neg h2

end BareCurves.Sheets
