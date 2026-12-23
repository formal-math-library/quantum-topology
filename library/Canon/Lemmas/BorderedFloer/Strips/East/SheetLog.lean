/-
The exact form of a simple curve on a sheet near the puncture.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets
import Canon.Lemmas.RiemannSurface.SectorLogarithm

/-!
# The logarithm on a sheet near the puncture

A sheet that lies in the chart at the puncture, where the structure is split, meets east infinity
in finitely many points of the axis, and the surface projection there is `exp` of
`i θ + ∑ a log (ζ - q) + g`, with `π a` the angle of the chord at `q` and `g` holomorphic on the
disc and real on the axis.  The chord at `q` ends at the angle `θ + π ∑ a` over the later
punctures, so successive chords on a sheet are composable, the lower ending where the upper
begins, and the angles of the chords of a sheet sum to less than a turn.

## Main results

* `BorderedFloer.Strips.East.IsSheet.exists_log`: the normal form.
* `BorderedFloer.Strips.East.IsSheet.exists_log_at`: the form at a single puncture.
* `BorderedFloer.Strips.East.IsSheetLog.composable`: successive chords.
* `BorderedFloer.Strips.East.IsSheetLog.sum_exponent_lt`: less than a turn.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer DiscBranchedCover EuclideanHalfSpace SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- The exponent of a chord: its angle over `π`. -/
def exponent (H : AnalyticBorderedDiagram Z) (c : Fin (4 * k) × Fin (4 * k)) : ℝ :=
  (H.angle c.1 - H.angle c.2) / π

variable (H) in
/-- The exponential of `i θ + ∑ a log (ζ - q) + g` with the exponents of the chords `c q`. -/
def IsSheetLog (u : X → H.Surface) (σ : ℂ → X) (R θ : ℝ) (Q : Finset ℝ)
    (c : ℝ → Fin (4 * k) × Fin (4 * k)) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 R) ∧
    (∀ ζ ∈ ball (0 : ℂ) R, g (starRingEnd ℂ ζ) = starRingEnd ℂ (g ζ)) ∧
    (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, (∀ q ∈ Q, ζ ≠ q) →
      H.endChart (u (σ ζ)) = Complex.exp ((θ : ℂ) * Complex.I +
        (∑ q ∈ Q, (exponent H (c q) : ℂ) * upperLog (ζ - q)) + g ζ)) ∧
    ∀ q ∈ Q, |q| < R ∧ (c q).1 < (c q).2 ∧
      Complex.exp ((H.angle (c q).2 : ℂ) * Complex.I) = Complex.exp
        (((θ + π * ∑ q' ∈ Q.filter (q < ·), exponent H (c q') : ℝ) : ℂ) * Complex.I)

namespace IsSheet

variable {t R : ℝ} {σ : ℂ → X}

/-- **The normal form on a sheet.** -/
theorem exists_log (hσ : IsSheet Pm Pp v t R σ) (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hR : R ≤ 1) {V : Set H.Surface}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    (hnear : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, u (σ ζ) ∈ V ∩ H.endChart.source)
    {c : ℝ → Fin (4 * k) × Fin (4 * k)}
    (hc : ∀ s : ℝ, |s| < R → σ s ∈ E → H.HasChord u (σ s) (c s)) :
    ∃ (Q : Finset ℝ) (θ : ℝ) (g : ℂ → ℂ), (∀ s : ℝ, s ∈ Q ↔ |s| < R ∧ σ s ∈ E) ∧
      IsSheetLog H u σ R θ Q c g := by
  have := h.source.1
  have := h.source.2
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  obtain ⟨hsrc₀, hctr, htgt, -, -⟩ := H.endChart_spec
  have hinj : InjOn σ D := fun a ha b hb hab => eastPoint_injective t <| by
    rw [← (hσ.lifts a ha).2, ← (hσ.lifts b hb).2, hab]
  have hreal : ∀ s : ℝ, |s| < R → (s : ℂ) ∈ D := fun s hs =>
    ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
  have hQfin : {s : ℝ | |s| < R ∧ σ s ∈ E}.Finite :=
    Finite.of_finite_image ((h.punctures.1.subset subset_union_right).subset
      (image_subset_iff.2 fun s hs => hs.2))
      fun a ha b hb hab => Complex.ofReal_injective (hinj (hreal a ha.1) (hreal b hb.1) hab)
  set Q := hQfin.toFinset with hQ
  have hQmem : ∀ s : ℝ, s ∈ Q ↔ |s| < R ∧ σ s ∈ E := fun s => by simp [hQ]
  have hzero : ∀ ζ ∈ D, H.endChart (u (σ ζ)) = 0 ↔ σ ζ ∈ E := fun ζ hζ => by
    rw [← h.eq_puncture_iff, ← hctr]
    exact ⟨fun e => H.endChart.injOn (hnear ζ hζ).2 hsrc₀ e, fun e => by rw [e]⟩
  have haxis : ∀ ζ ∈ D, σ ζ ∈ E → (∃ q ∈ Q, ζ = q) := fun ζ hζ hE => by
    have hi := (hσ.mem_boundary_iff h hR hζ).1 (h.punctures.2.1 (Or.inr hE))
    have hre : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [hi])
    refine ⟨ζ.re, (hQmem _).2 ⟨?_, hre ▸ hE⟩, hre⟩
    exact (Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ.1)
  set f := fun ζ => H.endChart (u (σ ζ))
  have hfc : ContinuousOn f D :=
    H.endChart.continuousOn.comp (h.continuous.1.comp_continuousOn hσ.continuousOn)
      fun ζ hζ => (hnear ζ hζ).2
  have hfd : DifferentiableOn ℂ f (ball (0 : ℂ) R ∩ {ζ | 0 < ζ.im}) := fun ζ hζ => by
    obtain ⟨hV, hsrc⟩ := hnear ζ ⟨hζ.1, show (0 : ℝ) ≤ ζ.im from le_of_lt hζ.2⟩
    exact (hσ.differentiableAt_endChart h hR hJ hζ.1 hζ.2 hV hsrc).differentiableWithinAt
  have hray : ∀ s : ℝ, |s| < R → s ∉ Q →
      ∃ a ∈ range H.angle, f s = (‖f s‖ : ℂ) * Complex.exp ((a : ℂ) * Complex.I) :=
        fun s hs hsQ => by
    have hE : σ s ∉ E := fun e => hsQ ((hQmem s).2 ⟨hs, e⟩)
    have hb := (hσ.mem_boundary_iff h hR (hreal s hs)).2 (by simp)
    obtain ⟨hP, -⟩ := hσ.lifts _ (hreal s hs)
    obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves (hnear _ (hreal s hs)).2
      (fun e => hE ((h.eq_puncture_iff _).1 e))
      ((h.boundary _ ⟨hb, fun h' => h'.elim hP hE⟩).imp And.right And.right)
    exact ⟨_, mem_range_self p, hp⟩
  have hzeros : ∀ q ∈ Q, IsSectorZero f q (H.angle (c q).2) (exponent H (c q)) := by
    intro q hq
    obtain ⟨hqR, hqE⟩ := (hQmem q).1 hq
    obtain ⟨hlt, U, hU, θ, hθc, hθ, hends⟩ := hc q hqR hqE
    have hqD := hreal q hqR
    have hev : ∀ᶠ ζ in 𝓝[D] (q : ℂ), σ ζ ∈ U ∧ ∀ q' ∈ Q.erase q, ζ ≠ q' :=
      ((hσ.continuousOn _ hqD).eventually_mem hU).and <| nhdsWithin_le_nhds <|
        (Q.erase q).eventually_all.2 fun q' hq' => eventually_ne_nhds fun e =>
          Finset.ne_of_mem_erase hq' (Complex.ofReal_injective e).symm
    obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set r := min r₀ (R - |q|)
    have hr : 0 < r := lt_min hr₀ (by linarith)
    have hsubR : ball (q : ℂ) r ⊆ ball (0 : ℂ) R := ball_subset_ball' (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [min_le_right r₀ (R - |q|)])
    have hin : ∀ ζ ∈ ball (q : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ∈ D ∧ σ ζ ∈ U ∧
        (ζ ≠ q → σ ζ ≠ σ q ∧ σ ζ ∉ E) := fun ζ hζ => by
      have hζD : ζ ∈ D := ⟨hsubR hζ.1, hζ.2⟩
      obtain ⟨h1, h2⟩ := hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζD⟩
      refine ⟨hζD, h1, fun hne => ⟨fun e => hne (hinj hζD hqD e), fun hE => ?_⟩⟩
      obtain ⟨q', hq', rfl⟩ := haxis ζ hζD hE
      exact h2 q' (Finset.mem_erase.2 ⟨fun e => hne (by rw [e]), hq'⟩) rfl
    have hab : H.angle (c q).2 < H.angle (c q).1 := H.angle_spec.1 hlt
    have hpt : ∀ ζ ∈ ball (q : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ≠ q →
        σ ζ ∈ U \ {σ q} := fun ζ hζ hne => ⟨(hin ζ hζ).2.1, ((hin ζ hζ).2.2 hne).1⟩
    refine isSectorZero_of_argument (θ := fun ζ => θ (σ ζ)) (Φ := range H.angle) hr
      (hfc.mono fun ζ hζ => (hin ζ hζ).1)
      (hfd.mono fun ζ hζ => ⟨hsubR hζ.1, hζ.2⟩) ((hzero _ hqD).2 hqE)
      (fun ζ hζ hne e => ((hin ζ hζ).2.2 hne).2 ((hzero ζ (hin ζ hζ).1).1 e))
      (hθc.comp (hσ.continuousOn.mono fun ζ hζ => (hin ζ hζ.1).1) fun ζ hζ => hpt ζ hζ.1 hζ.2)
      (fun ζ hζ hne => (hθ _ (hpt ζ hζ hne)).2) (finite_range _)
      (fun ζ hζ hi hne => ?_) hab fun ε hε d hd => ?_
    · have hζ' : ζ ∈ ball (q : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im} := ⟨hζ, show (0 : ℝ) ≤ ζ.im from hi.ge⟩
      obtain ⟨hs, hpol, hI⟩ := hθ _ (hpt ζ hζ' hne)
      have hre : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [hi])
      obtain ⟨-, hnE⟩ := (hin ζ hζ').2.2 hne
      obtain ⟨a, ⟨p, rfl⟩, hp⟩ := hray ζ.re
        ((Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 (hin ζ hζ').1.1))
        (fun hQ' => hnE (hre ▸ ((hQmem _).1 hQ').2))
      rw [← hre] at hp
      refine ⟨p, (EastInfinity.eq_angle_of_exp_eq ⟨?_, ?_⟩
        (mul_left_cancel₀ ?_ (hpol.symm.trans hp))).symm⟩
      · linarith [hI.1, (H.angle_spec.2 (c q).2).1]
      · linarith [hI.2, (H.angle_spec.2 (c q).1).2]
      · simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
        exact fun e => hnE ((hzero ζ (hin ζ hζ').1).1 e)
    · obtain ⟨_, ⟨⟨⟨⟨ζ, hζ, rfl⟩, -⟩, hpb⟩, hpq⟩, hθp⟩ := hends
        (σ '' (ball (q : ℂ) (min ε r) ∩ D))
        (hσ.image_mem_nhds h hqD (ball_mem_nhds _ (lt_min hε hr)))
        (if d = H.angle (c q).2 then (c q).2 else (c q).1) (by split_ifs <;> simp)
      refine ⟨ζ, ball_subset_ball (min_le_left _ _) hζ.1, (hσ.mem_boundary_iff h hR hζ.2).1 hpb,
        fun e => hpq (by simp [e]), ?_⟩
      show θ (σ ζ) = d
      rw [hθp]
      rcases hd with rfl | rfl
      · rw [if_pos rfl]
      · rw [if_neg hab.ne']
  obtain ⟨θ, g, hgd, hgs, hge⟩ := exists_eq_exp_sum (f := f) (countable_range H.angle) hfc hfd
    (fun ζ hζ hQ' e => by
      obtain ⟨q, hq, hζq⟩ := haxis ζ hζ ((hzero ζ hζ).1 e)
      exact hQ' q hq hζq) hzeros hray
  exact ⟨Q, θ, g, hQmem, hgd, hgs, hge, fun q hq => ⟨((hQmem q).1 hq).1,
    (hc q ((hQmem q).1 hq).1 ((hQmem q).1 hq).2).1,
    exp_argument_eq hq ((hQmem q).1 hq).1 hgs hge (hzeros q hq)⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A sheet over a smaller half disc is a sheet. -/
theorem mono (hσ : IsSheet Pm Pp v t R σ) {r : ℝ} (hr : r ≤ R) : IsSheet Pm Pp v t r σ where
  continuousOn := hσ.continuousOn.mono (inter_subset_inter_left _ (ball_subset_ball hr))
  lifts ζ hζ := hσ.lifts ζ ⟨ball_subset_ball hr hζ.1, hζ.2⟩
  isolated ζ hζ := (hσ.isolated ζ ⟨ball_subset_ball hr hζ.1, hζ.2⟩).mono
    fun _ hq ζ' hζ' => hq ζ' ⟨ball_subset_ball hr hζ'.1, hζ'.2⟩

/-- **The form at one puncture.**  A sheet that starts at a puncture with the chord `c` is
`exp (i θ + a upperLog ζ + g)` nearby, with `θ` the angle of the final point of `c` and `a` its
exponent. -/
theorem exists_log_at (hσ : IsSheet Pm Pp v t R σ) (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hR0 : 0 < R) (hR : R ≤ 1) {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    (hq : σ 0 ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u (σ 0) c) :
    ∃ r > 0, r ≤ R ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g z).im = 0) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, u (σ z) ∈ H.endChart.source ∧ (z ≠ 0 →
        H.endChart (u (σ z)) = Complex.exp ((H.angle c.2 : ℂ) * Complex.I +
          (exponent H c : ℂ) * upperLog z + g z)) := by
  have := h.source.2
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} with hD
  have h0D : (0 : ℂ) ∈ D := ⟨mem_ball_self hR0, le_refl (0 : ℝ)⟩
  have hp : u (σ 0) = H.puncture := (h.eq_puncture_iff _).2 hq
  have hfin : (E \ {σ 0}).Finite := h.punctures.1.subset (sdiff_subset.trans subset_union_right)
  have hev : ∀ᶠ q in 𝓝 (σ 0), u q ∈ V ∩ H.endChart.source ∧ (q ∈ E → q = σ 0) := by
    refine (h.continuous.1.continuousAt.eventually_mem
      (by rw [hp]; exact inter_mem hV (H.endChart.open_source.mem_nhds H.endChart_spec.1))).and ?_
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun hh : σ 0 ∈ _ \ _ => hh.2 rfl]
      with q hq' hqE
    by_contra hne
    exact hq' ⟨hqE, hne⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hσ.continuousOn 0 h0D).eventually hev)
  set r := min r₀ R with hr
  have hr0 : 0 < r := lt_min hr₀ hR0
  have hin : ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ∈ D ∧ u (σ ζ) ∈ V ∩ H.endChart.source ∧
      (σ ζ ∈ E → σ ζ = σ 0) := fun ζ hζ =>
    have hζD : ζ ∈ D := ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩
    ⟨hζD, hball ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζD⟩⟩
  have h0s : ∀ s : ℝ, |s| < r → σ s ∈ E → s = 0 := fun s hs hE => by
    obtain ⟨hsD, -, he⟩ := hin s ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    have := eastPoint_injective t
      (((hσ.lifts _ hsD).2.symm.trans (congrArg v (he hE))).trans (hσ.lifts 0 h0D).2)
    exact_mod_cast this
  obtain ⟨Q, θ, g, hQ, hgd, hgs, hge, hgc⟩ := (hσ.mono (min_le_right r₀ R)).exists_log h
    ((min_le_right _ _).trans hR) hJ (fun ζ hζ => (hin ζ hζ).2.1) (c := fun _ => c)
    fun s hs hE => by rw [h0s s hs hE, Complex.ofReal_zero]; exact hc
  have hQ0 : Q = {0} := Finset.ext fun s => by
    rw [hQ, Finset.mem_singleton]
    exact ⟨fun hs => h0s s hs.1 hs.2, fun hs => hs ▸ ⟨abs_zero.trans_lt hr0, by simpa using hq⟩⟩
  subst hQ0
  refine ⟨r, hr0, min_le_right _ _, g, hgd, fun z hz hi => ?_,
    fun z hz => ⟨(hin z hz).2.1.2, fun hz0 => ?_⟩⟩
  · have h1 := congrArg Complex.im (hgs z hz)
    rw [Complex.conj_eq_iff_im.2 hi, Complex.conj_im] at h1
    linarith
  · have he := (hgc 0 (Finset.mem_singleton_self 0)).2.2
    simp only [Finset.filter_singleton, lt_self_iff_false, if_false, Finset.sum_empty, mul_zero,
      add_zero] at he
    rw [hge z hz (by simpa using hz0), Finset.sum_singleton, Complex.ofReal_zero, sub_zero,
      Complex.exp_add, Complex.exp_add, ← he, ← Complex.exp_add, ← Complex.exp_add]

end IsSheet

variable {u : X → H.Surface} {σ : ℂ → X} {R θ : ℝ} {Q : Finset ℝ}
  {c : ℝ → Fin (4 * k) × Fin (4 * k)} {g : ℂ → ℂ}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **Successive chords on a sheet are composable**: the lower one ends where the upper one
begins. -/
theorem IsSheetLog.composable (h : IsSheetLog H u σ R θ Q c g) {q q' : ℝ}
    (hq : q ∈ Q) (hq' : q' ∈ Q)
    (hlt : q < q') (hnext : ∀ r ∈ Q, q < r → q' ≤ r) : (c q).2 = (c q').1 := by
  have hsplit : Q.filter (q < ·) = insert q' (Q.filter (q' < ·)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hr, hr'⟩ => (hnext r hr hr').eq_or_lt.imp Eq.symm fun e => ⟨hr, e⟩,
      fun h => h.elim (fun e => e ▸ ⟨hq', hlt⟩) fun ⟨hr, hr'⟩ => ⟨hr, hlt.trans hr'⟩⟩
  have h1 := (h.2.2.2 q hq).2.2
  have h2 := (h.2.2.2 q' hq').2.2
  rw [hsplit, Finset.sum_insert (by simp)] at h1
  have hexp : π * exponent H (c q') = H.angle (c q').1 - H.angle (c q').2 := by
    rw [exponent, mul_div_cancel₀ _ Real.pi_pos.ne']
  have he : Complex.exp ((H.angle (c q).2 : ℂ) * Complex.I) =
      Complex.exp ((H.angle (c q').1 : ℂ) * Complex.I) := by
    rw [h1, show θ + π * (exponent H (c q') + ∑ r ∈ Q.filter (q' < ·), exponent H (c r)) =
      (θ + π * ∑ r ∈ Q.filter (q' < ·), exponent H (c r)) +
        (H.angle (c q').1 - H.angle (c q').2) by rw [← hexp]; ring]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← h2, ← Complex.exp_add]
    push_cast
    ring_nf
  exact H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq
    ⟨(H.angle_spec.2 _).1, (H.angle_spec.2 _).2.le⟩ he)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **The chords of a sheet make less than a turn.** -/
theorem IsSheetLog.sum_exponent_lt (h : IsSheetLog H u σ R θ Q c g) :
    ∑ q ∈ Q, exponent H (c q) < 2 := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  have key : ∀ q ∈ Q, π * ∑ r ∈ Q.filter (q ≤ ·), exponent H (c r) =
      H.angle (c q).1 - H.angle (c (Q.max' hne)).2 := by
    intro q
    induction hn : (Q.filter (q < ·)).card using Nat.strong_induction_on generalizing q with
    | _ n ih =>
      intro hq
      have hins : Q.filter (q ≤ ·) = insert q (Q.filter (q < ·)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hr, hr'⟩ => hr'.eq_or_lt.imp Eq.symm fun e => ⟨hr, e⟩,
          fun h => h.elim (fun e => ⟨e ▸ hq, e.ge⟩) fun ⟨hr, hr'⟩ => ⟨hr, hr'.le⟩⟩
      have hexp : π * exponent H (c q) = H.angle (c q).1 - H.angle (c q).2 := by
        rw [exponent, mul_div_cancel₀ _ Real.pi_pos.ne']
      rw [hins, Finset.sum_insert (by simp), mul_add, hexp]
      rcases (Q.filter (q < ·)).eq_empty_or_nonempty with he | he
      · have hqmax : Q.max' hne = q := le_antisymm (Q.max'_le hne q fun r hr => not_lt.1 fun e => by
          exact Finset.notMem_empty r (he ▸ Finset.mem_filter.2 ⟨hr, e⟩)) (Q.le_max' q hq)
        rw [he, Finset.sum_empty, hqmax]
        ring
      · set q' := (Q.filter (q < ·)).min' he
        obtain ⟨hq', hqq'⟩ := Finset.mem_filter.1 ((Q.filter (q < ·)).min'_mem he)
        have hnext : ∀ r ∈ Q, q < r → q' ≤ r := fun r hr e =>
          Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hr, e⟩)
        have hfil : Q.filter (q < ·) = Q.filter (q' ≤ ·) := Finset.filter_congr fun r hr =>
          ⟨fun e => hnext r hr e, fun e => hqq'.trans_le e⟩
        have hlt : (Q.filter (q' < ·)).card < n := hn ▸ Finset.card_lt_card
          ⟨fun r hr => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1,
            hqq'.trans (Finset.mem_filter.1 hr).2⟩,
            fun hss => lt_irrefl q' (Finset.mem_filter.1
              (hss (Finset.mem_filter.2 ⟨hq', hqq'⟩))).2⟩
        rw [hfil, ih _ hlt q' rfl hq', h.composable hq hq' hqq' hnext]
        ring
  have hmin := key (Q.min' hne) (Q.min'_mem hne)
  rw [Finset.filter_true_of_mem fun r hr => Q.min'_le r hr] at hmin
  have h1 := (H.angle_spec.2 (c (Q.min' hne)).1).2
  have h2 := (H.angle_spec.2 (c (Q.max' hne)).2).1
  by_contra hge
  have := mul_le_mul_of_nonneg_left (not_lt.1 hge) Real.pi_pos.le
  linarith

end BorderedFloer.Strips.East
