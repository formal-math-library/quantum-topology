/-
The chords of a limit at a height into which one simple branch value runs.
-/
import Canon.BorderedFloer.CurveEnds
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Cells
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelLimits
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitDisc
import Canon.Lemmas.BorderedFloer.Strips.East.BranchedSheets
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNear
import Canon.Lemmas.BorderedFloer.Strips.East.MatchedSheets
import Canon.Lemmas.BorderedFloer.Strips.East.SheetChords
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate

/-!
# Chords where a branch value runs into a height

Let late curves have their punctures near `1 + i t` at one height tending to `t` and one simple
branch value tending to that point.  The double sheet lies near the puncture, its two branches
tend to two sheets of the limit and the other sheets to the others, which keep their chords.  So
the chords of the limit at `t` are those of the late curves, or one of these has split, or two
nested ones have become interleaved.

## Main results

* `BorderedFloer.Strips.East.chord_of_form`: a normal form gives the chord of a sheet.
* `BorderedFloer.Strips.IsLimitMap.translate_of_tendsto`: vanishing translations keep the limit.
* `BorderedFloer.Strips.East.exists_branched_chords`: the chords of the limit.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer SectorPuncture FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **Vanishing translations keep the limit.** -/
theorem IsLimitMap.translate_of_tendsto (h : IsLimitMap H J M w W B) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    IsLimitMap H J M (fun n => FloerAnalysis.translate (δ n) (w n)) W B where
  curves n := by
    obtain ⟨x, y, ρs, hc⟩ := h.curves n
    exact ⟨x, y, ρs, hc.translate _⟩
  continuousOn := h.continuousOn
  tendsto p hp := by
    have hmap : Tendsto (fun a : ℕ × (ℝ × ℝ) => (a.1, (a.2.1, a.2.2 + δ a.1)))
        (atTop ×ˢ 𝓝[closedStrip] p) (atTop ×ˢ 𝓝[closedStrip] p) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Tendsto (fun a : ℕ × (ℝ × ℝ) => a.2) (atTop ×ˢ 𝓝[closedStrip] p) (𝓝 p) :=
          tendsto_nhdsWithin_iff.1 tendsto_snd |>.1
        have := ((continuous_fst.tendsto p).comp h2).prodMk_nhds
          (((continuous_snd.tendsto p).comp h2).add (hδ.comp tendsto_fst))
        simpa using this
      · filter_upwards [tendsto_snd.eventually
          (eventually_mem_nhdsWithin (s := closedStrip) (a := p))] with a ha
        exact ⟨ha.1, mem_univ _⟩
    refine ((h.tendsto p hp).comp hmap).congr' ?_
    filter_upwards [tendsto_snd.eventually
      (eventually_mem_nhdsWithin (s := closedStrip) (a := p))] with a ha
    exact (stripForm_translate_apply (δ a.1) (w a.1) ha).symm
  finite := h.finite
  eventually_nodup z hz hzB := by
    obtain ⟨U, hU, hev⟩ := h.eventually_nodup z hz hzB
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ball z (ε / 2), ball_mem_nhds _ (half_pos hε), ?_⟩
    filter_upwards [hev, Metric.tendsto_nhds.1 hδ (ε / 2) (half_pos hε)] with n hn hd z' hz' hre
    have h1 := hn (z' + δ n * Complex.I) (hεU ?_) (by simpa using hre)
    · rw [atPoint, stripForm_translate_apply _ _ ⟨Ioo_subset_Icc_self hre, mem_univ _⟩]
      simpa [atPoint] using h1
    · rw [mem_ball] at hz' ⊢
      rw [Real.dist_eq, sub_zero] at hd
      calc dist (z' + δ n * Complex.I) z ≤ dist (z' + δ n * Complex.I) z' + dist z' z :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hd) hz'
        _ = ε := add_halves ε
  eventually_ne_puncture τ hτ := by
    obtain ⟨η, hη, hev⟩ := h.eventually_ne_puncture τ hτ
    refine ⟨η / 2, half_pos hη, ?_⟩
    filter_upwards [hev, Metric.tendsto_nhds.1 hδ (η / 2) (half_pos hη)] with n hn hd s hs
    rw [stripForm_translate_apply _ _ ⟨by simp, mem_univ _⟩]
    refine hn _ ?_
    rw [Real.dist_eq, sub_zero] at hd
    calc |s + δ n - τ| ≤ |s - τ| + |δ n| := by
          rw [show s + δ n - τ = s - τ + δ n by ring]; exact abs_add_le _ _
      _ < η := by linarith

namespace East

/-- Arguments equal up to turns stay so when moved. -/
theorem exp_add_eq_of_exp_eq {a b : ℝ} (T : ℝ)
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    Complex.exp (((a + T : ℝ) : ℂ) * Complex.I) = Complex.exp (((b + T : ℝ) : ℂ) * Complex.I) := by
  push_cast [add_mul, Complex.exp_add]
  rw [h]

variable {X₀ : Type} [TopologicalSpace X₀] [ChartedSpace (EuclideanHalfSpace 2) X₀]
  {x₀ y₀ : H.Generator} {ρs₀ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm₀ Pp₀ E₀ : Set X₀}
  {u₀ : X₀ → H.Surface} {v₀ : X₀ → ℂ} {t : ℝ}

/-- **The chord of a normal form.**  A sheet read as `exp (i θ + κ upperLog + g)` misses the
puncture at the centre if `κ = 0`, and has the chord from `a` to `b` if `θ` is the angle of `b`
and `κ` the exponent of that chord. -/
theorem chord_of_form (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {σ₀ : ℂ → X₀} (hσ₀ : IsSheet Pm₀ Pp₀ v₀ t r σ₀) {V C : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) (hC : IsClosed C)
    (hCs : C ⊆ H.endChart.source) {θ κ : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 r))
    (hgre : ∀ s : ℝ, |s| < r → (g s).im = 0)
    (hform : ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 → u₀ (σ₀ z) ∈ C ∧
      H.endChart (u₀ (σ₀ z)) = Complex.exp ((θ : ℂ) * Complex.I + (κ : ℂ) * upperLog z + g z)) :
    (κ = 0 → σ₀ 0 ∉ E₀) ∧ ∀ a b, a < b → κ = exponent H (a, b) →
      Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((H.angle b : ℂ) * Complex.I) →
      σ₀ 0 ∈ E₀ ∧ H.HasChord u₀ (σ₀ 0) (a, b) := by
  obtain ⟨hsrc₀, hctr, -, -, -⟩ := H.endChart_spec
  have hmem : ∀ᶠ s : ℝ in 𝓝[>] 0, (s : ℂ) ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ∧ (s : ℂ) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact ⟨⟨by simpa [abs_of_pos hs.1] using hs.2, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩,
      Complex.ofReal_ne_zero.2 hs.1.ne'⟩
  have hs0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hval : Tendsto (fun s : ℝ => u₀ (σ₀ s)) (𝓝[>] 0) (𝓝 (u₀ (σ₀ 0))) :=
    (h₀.continuous.1.tendsto _).comp ((hσ₀.continuousOn 0 ⟨mem_ball_self hr, le_refl (0 : ℝ)⟩
      ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hs0, hmem.mono fun s hs => hs.1⟩))
  have key : ∀ L, Tendsto (fun s : ℝ => Complex.exp ((θ : ℂ) * Complex.I + (κ : ℂ) * upperLog s +
      g s)) (𝓝[>] 0) (𝓝 L) → L ∈ H.endChart.target ∧ u₀ (σ₀ 0) = H.endChart.symm L := by
    intro L hL
    obtain ⟨hLt, -, hx⟩ := tendsto_symm_of_tendsto hC.isCompact hCs
      (hmem.mono fun s hs => (hform _ hs.1 hs.2).1)
      (hL.congr' (hmem.mono fun s hs => (hform _ hs.1 hs.2).2.symm))
    exact ⟨hLt, tendsto_nhds_unique hval hx⟩
  have hg0 : Tendsto (fun s : ℝ => g s) (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg.differentiableAt (ball_mem_nhds _ hr)).continuousAt.tendsto.comp hs0
  refine ⟨fun hκ hE => ?_, fun a b hab hκ hθ => ?_⟩
  · subst hκ
    obtain ⟨hLt, he⟩ := key (Complex.exp ((θ : ℂ) * Complex.I + g 0)) (by
      simpa [Function.comp_def] using ((Complex.continuous_exp.tendsto _).comp
        (hg0.const_add ((θ : ℂ) * Complex.I))))
    rw [(h₀.eq_puncture_iff _).2 hE] at he
    have := congrArg H.endChart he
    rw [hctr, H.endChart.right_inv hLt] at this
    exact Complex.exp_ne_zero _ this.symm
  have hκ0 : 0 < κ := by
    rw [hκ, exponent]
    exact div_pos (sub_pos.2 (H.angle_spec.1 hab)) Real.pi_pos
  obtain ⟨-, he⟩ := key 0 (by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hlog : Tendsto (fun s : ℝ => κ * Real.log s + (g s).re) (𝓝[>] 0) atBot :=
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hκ0).atBot_add
        ((Complex.continuous_re.tendsto _).comp hg0)
    refine (Real.tendsto_exp_atBot.comp hlog).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    simp [Complex.norm_exp, upperLog_re, abs_of_pos hs,
      upperLog_im_of_pos (z := (s : ℂ)) (by simp) (by simpa using hs)])
  rw [show H.endChart.symm 0 = H.puncture by rw [← hctr]; exact H.endChart.left_inv hsrc₀] at he
  have hE := (h₀.eq_puncture_iff _).1 he
  obtain ⟨t', lab, -, -, hlab⟩ := h₀.chords
  obtain ⟨r', hr', -, g', -, hg're, hlog⟩ :=
    hσ₀.exists_log_at h₀.toIsCurveData hr hr1 hV hJ hE (hlab ⟨_, hE⟩).2
  refine ⟨hE, ?_⟩
  have hd := chord_eq_of_forms (H := H) (c := (lab ⟨_, hE⟩).2) (a := a) (b := b) (g := g') (g₀ := g)
    (lt_min hr hr') (fun s hs => ⟨hg're _ (by simpa using hs.trans_le (min_le_right _ _))
      (by simp), hgre s (hs.trans_le (min_le_left _ _))⟩) fun s hs hs0 => ?_
  · rw [← hd]
    exact (hlab ⟨_, hE⟩).2
  · rw [← (hlog _ ⟨by simpa using hs.trans_le (min_le_right _ _),
        show (0 : ℝ) ≤ (s : ℂ).im by simp⟩).2 (by simpa using hs0),
      (hform _ ⟨by simpa using hs.trans_le (min_le_left _ _),
        show (0 : ℝ) ≤ (s : ℂ).im by simp⟩ (by simpa using hs0)).2, hκ]
    simp only [Complex.exp_add, hθ, exponent]

/-- One chord replaced by two composable ones is a weak splitting. -/
theorem isWeakSplitting_of_mem {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    {D D₀ A : Finset (Fin n × Fin n)} (hD : ∀ d, d ∈ D ↔ d = (a, c) ∨ d ∈ A)
    (hD₀ : ∀ d, d ∈ D₀ ↔ d = (a, b) ∨ d = (b, c) ∨ d ∈ A)
    (h1 : (a, c) ∉ A) (h2 : (a, b) ∉ A) (h3 : (b, c) ∉ A) : IsWeakSplitting D D₀ := by
  refine ⟨a, b, c, hab, hbc, (hD _).2 (.inl rfl), fun h => ?_, fun h => ?_, ?_⟩
  · exact ((hD _).1 h).elim (fun e => hbc.ne (Prod.ext_iff.1 e).2) h2
  · exact ((hD _).1 h).elim (fun e => hab.ne' (Prod.ext_iff.1 e).1) h3
  · ext d
    simp only [hD₀, Finset.mem_insert, Finset.mem_erase, hD]
    grind

/-- A nested pair replaced by the interleaved one is a weak shuffle. -/
theorem isWeakShuffle_of_mem {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {D D₀ A : Finset (Fin n × Fin n)} (hD : ∀ e, e ∈ D ↔ e = (a, d) ∨ e = (b, c) ∨ e ∈ A)
    (hD₀ : ∀ e, e ∈ D₀ ↔ e = (a, c) ∨ e = (b, d) ∨ e ∈ A) (h1 : (a, d) ∉ A) (h1' : (b, c) ∉ A)
    (h2 : (a, c) ∉ A) (h3 : (b, d) ∉ A) : IsWeakShuffle D D₀ := by
  refine ⟨a, b, c, d, hab, hbc, hcd, (hD _).2 (.inl rfl), (hD _).2 (.inr (.inl rfl)), fun h => ?_,
    fun h => ?_, ?_⟩
  · rcases (hD _).1 h with e | e | e
    exacts [hcd.ne (Prod.ext_iff.1 e).2, hab.ne (Prod.ext_iff.1 e).1, h2 e]
  · rcases (hD _).1 h with e | e | e
    exacts [hab.ne' (Prod.ext_iff.1 e).1, hcd.ne' (Prod.ext_iff.1 e).2, h3 e]
  · ext e
    simp only [hD₀, Finset.mem_insert, Finset.mem_erase, hD]
    grind

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {x y : ℕ → H.Generator}
  {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : ∀ n, Set (X n)}
  {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {V : Set H.Surface}

/-- **The chords of two limit branches.**  Two branches at one point, with exponents and
arguments linked to the chords `o₁`, `o₂` of the late roots as for a limit of double sheets, keep
these chords, split one of them or interleave them. -/
theorem weakMove_of_branches {o₁ o₂ : Option (Fin (4 * k) × Fin (4 * k))} {θ₀ γ : ℝ}
    {c₁ c₂ : Fin (4 * k)} (hup₁ : ∀ e ∈ o₁, e.1 < e.2) (hup₂ : ∀ e ∈ o₂, e.1 < e.2)
    (hθ₁ : ∀ e ∈ o₁, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
      Complex.exp ((θ₀ : ℂ) * Complex.I))
    (hθ₂ : ∀ e ∈ o₂, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
      Complex.exp (((θ₀ + π * (optExponent H o₁ - γ) : ℝ) : ℂ) * Complex.I))
    (hc₁ : Complex.exp ((θ₀ : ℂ) * Complex.I) = Complex.exp ((H.angle c₁ : ℂ) * Complex.I))
    (hc₂ : Complex.exp (((θ₀ + π * (optExponent H o₁ + optExponent H o₂ - γ) : ℝ) : ℂ) *
      Complex.I) = Complex.exp ((H.angle c₂ : ℂ) * Complex.I))
    (hsign : (optExponent H o₁ - γ) * (optExponent H o₂ - γ) < 0 ∨
      optExponent H o₁ - γ = 0 ∧ optExponent H o₂ - γ = 0)
    {D D₀ A : Finset (Fin (4 * k) × Fin (4 * k))}
    (hDiff : ∀ d, d ∈ D ↔ d ∈ o₁ ∨ d ∈ o₂ ∨ d ∈ A) (hd₁ : ∀ d ∈ o₁, d ∉ A ∧ d ∉ o₂)
    (hd₂ : ∀ d ∈ o₂, d ∉ A) {P₁ P₂ : Fin (4 * k) × Fin (4 * k) → Prop}
    (hP₁ : ∀ d, P₁ d → d ∉ A ∧ ∀ d', P₁ d' → d' = d)
    (hP₂ : ∀ d, P₂ d → d ∉ A ∧ ∀ d', P₂ d' → d' = d)
    (hD₀iff : ∀ d, d ∈ D₀ ↔ P₁ d ∨ P₂ d ∨ d ∈ A)
    (hout0 : optExponent H o₁ + optExponent H o₂ - γ = 0 → ∀ d, ¬P₁ d)
    (hout : ∀ a b, a < b → optExponent H o₁ + optExponent H o₂ - γ = exponent H (a, b) →
      Complex.exp ((θ₀ : ℂ) * Complex.I) = Complex.exp ((H.angle b : ℂ) * Complex.I) →
        P₁ (a, b))
    (hin0 : γ = 0 → ∀ d, ¬P₂ d)
    (hin : ∀ a b, a < b → γ = exponent H (a, b) →
      Complex.exp (((θ₀ + (optExponent H o₁ - γ) * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((H.angle b : ℂ) * Complex.I) → P₂ (a, b)) :
    D₀ = D ∨ IsWeakSplitting D D₀ ∨ IsWeakShuffle D D₀ := by
  have htwo : ∀ {a b a' b' : Fin (4 * k)}, P₁ (a, b) → P₂ (a', b') →
      (∀ d, d ∈ D₀ ↔ d = (a, b) ∨ d = (a', b') ∨ d ∈ A) ∧ (a, b) ∉ A ∧ (a', b') ∉ A :=
    fun {a b a' b'} h1 h2 => ⟨fun d => (hD₀iff d).trans (or_congr
      ⟨fun hh => (hP₁ _ h1).2 d hh, fun e => e ▸ h1⟩ (or_congr
      ⟨fun hh => (hP₂ _ h2).2 d hh, fun e => e ▸ h2⟩ Iff.rfl)), (hP₁ _ h1).1, (hP₂ _ h2).1⟩
  rcases hsign with hs | ⟨he₁, he₂⟩
  · rcases split_or_nested hup₁ hup₂ hθ₁ hθ₂ hc₁ hc₂ hs with
      ⟨i, j, l, hij, hjl, ⟨ho₁, ho₂, hγ⟩ | ⟨ho₁, ho₂, hγ⟩⟩ |
      ⟨i₁, l₁, i₂, l₂, ho₁, ho₂, hord, hγ', hγ⟩
    · -- the chord at the first puncture splits
      subst ho₁ ho₂
      have hdiff := (signs_of_split (H := H) hij hjl).1
      simp only [optExponent, Option.elim_none, Option.elim_some] at hout hin
      have e1 := hθ₁ _ rfl
      obtain ⟨hD0, hA1, hA2⟩ := htwo
        (hout j l hjl (by linarith) e1.symm)
        (hin i j hij hγ.symm (by
          rw [exp_add_eq_of_exp_eq _ e1.symm, ← hγ,
            show H.angle l + (exponent H (i, l) - exponent H (i, j)) * π = H.angle j by
              rw [hdiff, mul_comm, pi_mul_exponent]; ring]))
      refine .inr (.inl (isWeakSplitting_of_mem hij hjl (A := A) (fun d => ?_)
        (fun d => (hD0 d).trans or_left_comm) (hd₁ _ rfl).1 hA2 hA1))
      rw [hDiff]
      simp [eq_comm]
    · -- the chord at the second puncture splits
      subst ho₁ ho₂
      have hdiff := (signs_of_split (H := H) hij hjl).1
      simp only [optExponent, Option.elim_none, Option.elim_some] at hout hin hθ₂
      have e2 := hθ₂ _ rfl
      obtain ⟨hD0, hA1, hA2⟩ := htwo
        (hout i j hij (by linarith) (by
          have := exp_add_eq_of_exp_eq (π * γ) e2.symm
          rw [show θ₀ + π * (0 - γ) + π * γ = θ₀ by ring] at this
          rw [this, ← hγ, pi_mul_exponent]
          ring_nf))
        (hin j l hjl hγ.symm (by rw [mul_comm _ π]; exact e2.symm))
      refine .inr (.inl (isWeakSplitting_of_mem hij hjl (A := A) (fun d => ?_)
        (fun d => by rw [hD0]) (hd₂ _ rfl) hA1 hA2))
      rw [hDiff]
      simp [eq_comm]
    · -- two nested chords interleave
      subst ho₁ ho₂
      have h1 : i₁ < l₁ := hup₁ _ rfl
      have h2 : i₂ < l₂ := hup₂ _ rfl
      simp only [optExponent, Option.elim_some] at hout hin hθ₂
      have e1 := hθ₁ _ rfl
      have e2 := hθ₂ _ rfl
      obtain ⟨hD0, hA1, hA2⟩ := htwo
        (hout i₂ l₁ (by omega) hγ'.symm e1.symm)
        (hin i₁ l₂ (by omega) hγ.symm (by rw [mul_comm _ π]; exact e2.symm))
      obtain ⟨hA3, -⟩ := hd₁ _ rfl
      have hA4 := hd₂ _ rfl
      refine .inr (.inr ?_)
      rcases hord with ⟨hi, hl⟩ | ⟨hi, hl⟩
      · refine isWeakShuffle_of_mem hi h2 hl (A := A) (fun d => ?_) (fun d => ?_) hA3 hA4 hA2 hA1
        · rw [hDiff]; simp [eq_comm]
        · exact (hD0 d).trans or_left_comm
      · refine isWeakShuffle_of_mem hi h1 hl (A := A) (fun d => ?_) (fun d => ?_) hA4 hA3 hA1 hA2
        · rw [hDiff]; simp [eq_comm, or_left_comm]
        · exact hD0 d
  · -- equal exponents: neither branch meets the puncture
    have hpos : ∀ {d : Fin (4 * k) × Fin (4 * k)}, d.1 < d.2 → 0 < exponent H d := fun hd => by
      rw [exponent]
      exact div_pos (sub_pos.2 (H.angle_spec.1 hd)) Real.pi_pos
    rcases o₁ with _ | ⟨i₁, l₁⟩ <;> rcases o₂ with _ | ⟨i₂, l₂⟩ <;>
      simp only [optExponent, Option.elim_none, Option.elim_some] at he₁ he₂ hout0 hθ₂
    · have hn1 := hout0 (by linarith)
      have hn2 := hin0 (by linarith)
      refine .inl (Finset.ext fun d => ?_)
      simp [hD₀iff, hDiff, hn1, hn2]
    · exact absurd (hpos (hup₂ _ rfl)) (by linarith)
    · exact absurd (hpos (hup₁ _ rfl)) (by linarith)
    · exfalso
      have e2 := hθ₂ _ rfl
      rw [he₁, mul_zero, add_zero] at e2
      have hl : l₁ = l₂ := H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq
        ⟨(H.angle_spec.2 l₁).1, (H.angle_spec.2 l₁).2.le⟩ ((hθ₁ _ rfl).trans e2.symm))
      subst hl
      have hee : exponent H (i₁, l₁) = exponent H (i₂, l₁) := by linarith
      rw [exponent, exponent, div_left_inj' Real.pi_pos.ne', sub_left_inj] at hee
      obtain rfl : i₁ = i₂ := H.angle_spec.1.injective hee
      exact (hd₁ _ rfl).2 rfl

/-- **The chords, all late punctures nearby at height `t`.** -/
theorem exists_branched_chords_at_height (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H (Pm n) (Pp n) (u n) (v n) (w n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀)
    (hwW : IsTautological H Pm₀ Pp₀ u₀ v₀ wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1) {b : ℕ → ℂ} (hbim : ∀ n, 0 < (b n).im)
    (hb : Tendsto b atTop (𝓝 0))
    (hfib : ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ≠ b n →
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus)
    (hb1 : ∀ n, {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t (b n)}.ncard + 1 = H.genus)
    (hnear : ∀ᶠ n in atTop, ∀ q ∈ E n, |(v n q).im - t| < R → (v n q).im = t)
    {D D₀ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD : ∀ n d, d ∈ D ↔ ∃ q ∈ E n, v n q = 1 + t * Complex.I ∧ H.HasChord (u n) q d)
    (hD₀ : ∀ d, d ∈ D₀ ↔ ∃ q ∈ E₀, v₀ q = 1 + t * Complex.I ∧ H.HasChord u₀ q d) :
    D₀ = D ∨ IsWeakSplitting D D₀ ∨ IsWeakShuffle D D₀ := by
  classical
  obtain ⟨hsrc₀, hctr, -, -, -⟩ := H.endChart_spec
  have hJ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ e : ℂ, (J s a e : ℂ) = Complex.I * e :=
    fun s hs a ha e => (hJ.2 s hs).2 a ha e
  -- the neighbourhoods and the radius
  obtain ⟨R₁, hR₁0, hR₁R, hrad⟩ := exists_limit_radius h₀ h.finite t hR0 hR
  obtain ⟨C, hCn, hC, hCV⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (hV.mem_nhds hpV) (H.endChart.open_source.mem_nhds hsrc₀))
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (W (1, t))
  obtain ⟨U, hU, hUd⟩ := ((finite_range P).insert H.puncture).t2_separation
  set O := interior C ∩ U H.puncture
  set Nb : Fin H.genus → Set H.Surface := fun i => if P i = H.puncture then O else U (P i)
  have hNo : ∀ i, IsOpen (Nb i) := fun i => by
    simp only [Nb]; split_ifs
    exacts [isOpen_interior.inter (hU _).2, (hU _).2]
  have hNn : ∀ i, Nb i ∈ 𝓝 (P i) := fun i => by
    simp only [Nb]; split_ifs with hi
    · rw [hi]
      exact inter_mem (interior_mem_nhds.2 hCn) ((hU _).2.mem_nhds (hU _).1)
    · exact (hU _).2.mem_nhds (hU _).1
  have hO : ∀ i, Nb i ⊆ O ∨ ∀ j, j ≠ i → Disjoint (Nb i) (Nb j) := fun i => by
    by_cases hi : P i = H.puncture
    · exact .inl (by simp [Nb, hi])
    refine .inr fun j hj => ?_
    have hsubj : Nb j ⊆ U (P j) := by
      simp only [Nb]; split_ifs with hj'
      · rw [hj']; exact inter_subset_right
      · exact subset_rfl
    have hne : P i ≠ P j := fun e => hi (h.eq_puncture_of_eq t hP hj.symm e)
    simp only [Nb, if_neg hi] at hsubj ⊢
    exact (hUd (.inr ⟨i, rfl⟩) (.inr ⟨j, rfl⟩) hne).mono_right hsubj
  obtain ⟨R₂, hR₂0, -, htup⟩ := h.eventually_tuple_mem t hP hNn
  set R₃ := min R₁ R₂
  have hR₃0 : 0 < R₃ := lt_min hR₁0 hR₂0
  have hR₃R : R₃ ≤ R := (min_le_left _ _).trans hR₁R
  set r := R₃ / 8 with hr_def
  have hr : 0 < r := by positivity
  have hrR : 6 * r ≤ R₃ := by linarith [hr_def]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hfib.and (hnear.and htup)).and
    (tendsto_zero_iff_norm_tendsto_zero.1 hb |>.eventually (gt_mem_nhds hr)))
  set N : ℕ → ℕ := fun n => n₀ + n
  have hN : StrictMono N := fun a a' haa => Nat.add_lt_add_left haa n₀
  have hgood := fun n => hn₀ (N n) (Nat.le_add_right _ _)
  have hsubR : ball (0 : ℂ) R₃ ⊆ ball 0 R := ball_subset_ball hR₃R
  choose p q τ σ hbpq hτ hσ hinj hsep hall using fun n =>
    exists_double_sheet (hc (N n)) (hR₃R.trans hR)
      (mem_ball_zero_iff.2 ((hgood n).2.trans_le (by linarith))) (hbim (N n))
      (fun ζ hζ hne => (hgood n).1.1 ζ ⟨hsubR hζ.1, hζ.2⟩ hne) (hb1 (N n))
  -- the roots tend to zero
  have hsum : ∀ n, p n + q n = ‖b (N n)‖ := fun n => by
    obtain ⟨hp, hq⟩ := (hτ n).pos
    rw [hbpq, Complex.norm_def, Complex.normSq_mk,
      show (q n - p n) * (q n - p n) + 2 * √(p n * q n) * (2 * √(p n * q n)) =
        (p n + q n) * (p n + q n) by
        linear_combination 4 * Real.mul_self_sqrt (mul_pos hp hq).le,
      Real.sqrt_mul_self (add_pos hp hq).le]
  have hpq : ∀ n, p n < r ∧ q n < r := fun n =>
    ⟨by linarith [hsum n, (hgood n).2, (hτ n).pos.2],
      by linarith [hsum n, (hgood n).2, (hτ n).pos.1]⟩
  have hb0 := (tendsto_zero_iff_norm_tendsto_zero.1 hb).comp hN.tendsto_atTop
  have hp : Tendsto p atTop (𝓝 0) := squeeze_zero (fun n => (hτ n).pos.1.le)
    (fun n => show p n ≤ ‖b (N n)‖ by linarith [hsum n, (hτ n).pos.2]) hb0
  have hq : Tendsto q atTop (𝓝 0) := squeeze_zero (fun n => (hτ n).pos.2.le)
    (fun n => show q n ≤ ‖b (N n)‖ by linarith [hsum n, (hτ n).pos.1]) hb0
  have hheight : ∀ n, ∀ z ∈ doubleDomain (p n) (q n) R₃, τ n z ∈ E (N n) →
      (doubleCover (p n) (q n) z).re = 0 := fun n z hz hE => by
    have hv := congrArg Complex.im ((hτ n).lifts z hz).2
    rw [eastPoint_im] at hv
    have := (hgood n).1.2.1 _ hE (by
      rw [hv, add_sub_cancel_left]
      exact (Complex.abs_re_le_norm _).trans_lt ((mem_ball_zero_iff.1 hz.2.2).trans_le hR₃R))
    linarith
  have hrr : ∀ n, 2 * (2 * r) + |q n - p n| ≤ R₃ := fun n => by
    have := abs_sub_lt_iff.2 (show q n - p n < r ∧ p n - q n < r from
      ⟨by linarith [(hτ n).pos.1, (hpq n).2], by linarith [(hτ n).pos.2, (hpq n).1]⟩)
    linarith
  have hroot : ∀ n, (p n : ℂ) ∈ doubleDomain (p n) (q n) R₃ ∧
      ((-q n : ℝ) : ℂ) ∈ doubleDomain (p n) (q n) R₃ ∧ doubleCover (p n) (q n) (p n) = 0 ∧
      doubleCover (p n) (q n) ((-q n : ℝ) : ℂ) = 0 := fun n => by
    obtain ⟨hp, hq⟩ := (hτ n).pos
    have e1 : doubleCover (p n) (q n) (p n) = 0 :=
      (doubleCover_eq_zero_iff (Complex.ofReal_ne_zero.2 hp.ne')).2 (.inl rfl)
    have e2 : doubleCover (p n) (q n) ((-q n : ℝ) : ℂ) = 0 :=
      (doubleCover_eq_zero_iff (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hq.ne'))).2
        (.inr (by push_cast; rfl))
    exact ⟨⟨Complex.ofReal_ne_zero.2 hp.ne', by simp, by rw [e1]; exact mem_ball_self hR₃0⟩,
      ⟨Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hq.ne'), by simp,
        by rw [e2]; exact mem_ball_self hR₃0⟩, e1, e2⟩
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R₃ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨mem_ball_self hR₃0, le_refl (0 : ℝ)⟩
  have hne12 : ∀ n, τ n (p n) ≠ τ n ((-q n : ℝ) : ℂ) := fun n e => by
    have := Complex.ofReal_injective ((hτ n).injOn (hroot n).1 (hroot n).2.1 e)
    linarith [(hτ n).pos.1, (hτ n).pos.2]
  have hg : 2 ≤ H.genus := by
    obtain ⟨hle, -, -⟩ := (hc (N 0)).fibre_bounds
    obtain ⟨hfin, hcard⟩ := hle (eastPoint t 0) (by simp)
    refine le_trans ?_ hcard
    rw [← ncard_pair (hne12 0)]
    refine ncard_le_ncard ?_ hfin
    rintro _ (rfl | rfl)
    · exact ⟨((hτ 0).lifts _ (hroot 0).1).1,
        by rw [((hτ 0).lifts _ (hroot 0).1).2, (hroot 0).2.2.1]⟩
    · exact ⟨((hτ 0).lifts _ (hroot 0).2.1).1,
        by rw [((hτ 0).lifts _ (hroot 0).2.1).2, (hroot 0).2.2.2]⟩
  have hnearC : ∀ n, ∀ z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im},
      u (N n) (τ n z) ∈ V ∩ C := fun n z hz => by
    have hmem := (hτ n).mem_of_tuple (hc (N n)) (hT (N n)) hR₃0 (hR₃R.trans hR) hNo hO
      (fun ζ hζ => (hgood n).1.2.2 ζ ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩)
      (by linarith [(hpq n).1]) (by linarith [(hpq n).2]) (hrr n) z hz
    exact ⟨(hCV (interior_subset hmem.1)).1, interior_subset hmem.1⟩
  -- the limit near the centre
  have hR₁sub : ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im},
      ζ ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun ζ hζ =>
    ⟨ball_subset_ball (by linarith [min_le_left R₁ R₂]) hζ.1, hζ.2⟩
  obtain ⟨wW', hwW', hptsW, -⟩ := h₀.exists_isTautological
  obtain rfl := hwW.unique hwW'
  obtain ⟨ψ, o₁, o₂, θ₀, γ, K, g₁, g₂, c₁, c₂, hψ, hchords, hθ₁, hθ₂, hc₁, hc₂, hsign, -, hg₁,
      hg₂, hgs, hlim⟩ :=
    exists_limit_double_sheet (X := fun n => X (N n)) (u := fun n => u (N n))
      (v := fun n => v (N n)) (w := fun n => w (N n)) (h.comp hN) (fun n => hc (N n))
      (fun n => hT (N n)) hg hr (hR₃R.trans hR) hrR hpq hp hq hτ hσ hinj hsep hall
      (hV.mem_nhds hpV) hJ' hC (fun a ha => (hCV ha).2) hnearC
      (fun n s hs1 hs2 hE => by
        have hsD := annulus_subset_doubleDomain (hτ n).pos.1 (hτ n).pos.2 (by linarith) (hrr n)
          (show (s : ℂ) ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im} from
            ⟨by simpa [annulus] using ⟨hs1, hs2⟩, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩)
        have him : (doubleCover (p n) (q n) (s : ℂ)).im = 0 :=
          (doubleCover_im_eq_zero_iff (hτ n).pos.1.le (hτ n).pos.2.le).2 (by simp)
        have h0 : doubleCover (p n) (q n) (s : ℂ) = 0 :=
          Complex.ext (hheight n _ hsD hE) him
        rcases (doubleCover_eq_zero_iff hsD.1).1 h0 with e | e
        · exact .inl (Complex.ofReal_injective e)
        · exact .inr (Complex.ofReal_injective (by rw [e]; push_cast; rfl)))
      (fun z hz hp' => by
        have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
        have hzR : z ∈ ball (0 : ℂ) R₁ ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
          ⟨mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz.1).trans_lt
            (by linarith [min_le_left R₁ R₂])), hz.2⟩
        have hre := eastPoint_mem_strip t (by linarith [mem_ball_zero_iff.1 hzR.1]) hz.2
        rw [← hW _ ⟨hre, mem_univ _⟩, hptsW _ hre _, Complex.re_add_im] at hp'
        obtain ⟨a, -, hav, hau⟩ := hp'
        exact ((hrad z hzR).2 hz0).2 a ((h₀.eq_puncture_iff a).1 hau) hav)
  -- the entries of the limit
  set e : Fin (H.genus - 2) ⊕ Fin 2 ≃ Fin H.genus := finSumFinEquiv.trans (finCongr (by omega))
  set κ₁ := optExponent H o₁ + optExponent H o₂ - γ with hκ₁
  set θ₂ := θ₀ + (optExponent H o₁ - γ) * π with hθ₂def
  set F₁ : ℂ → ℂ := fun z =>
    Complex.exp ((θ₀ : ℂ) * Complex.I + (κ₁ : ℂ) * upperLog z + g₁ z)
  set F₂ : ℂ → ℂ := fun z =>
    Complex.exp ((θ₂ : ℂ) * Complex.I + (γ : ℂ) * upperLog z + ((K : ℂ) + g₂ z))
  set Dr : Set ℂ := ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hDr
  set D' : Set ℂ := annulus 0 r ∩ {z | 0 ≤ z.im}
  have hD'D : ∀ z ∈ D', z ∈ Dr ∧ z ≠ 0 := fun z hz =>
    ⟨⟨mem_ball_zero_iff.2 hz.1.2, hz.2⟩, norm_pos_iff.1 hz.1.1⟩
  have hDD' : ∀ z ∈ Dr, z ≠ 0 → z ∈ D' := fun z hz hz0 =>
    ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz.1⟩, hz.2⟩
  have hFc : ∀ (θ κ : ℝ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 r) → ContinuousOn
      (fun z => Complex.exp ((θ : ℂ) * Complex.I + (κ : ℂ) * upperLog z + g z)) D' := by
    intro θ κ g hg
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.add
      (continuousOn_const.add (continuousOn_const.mul fun z hz => ?_))
      (hg.continuousOn.mono fun z hz => (hD'D z hz).1.1))
    exact (differentiableAt_upperLog hz.2 (hD'D z hz).2).continuousAt.continuousWithinAt
  have hg₂K : DifferentiableOn ℂ (fun z => (K : ℂ) + g₂ z) (ball 0 r) := hg₂.const_add _
  obtain ⟨φ, T, U₁, U₂, hφ, hTc, hTlim, hU₁, hU₂, hUW⟩ :=
    exists_branched_entries (X := fun n => X (N (ψ n))) (u := fun n => u (N (ψ n)))
      (v := fun n => v (N (ψ n))) (w := fun n => w (N (ψ n))) (τ := fun n => τ (ψ n))
      (σ := fun n => σ (ψ n)) (p := fun n => p (ψ n)) (q := fun n => q (ψ n))
      (h.comp (hN.comp hψ)) (fun n => hc _) (fun n => hT _) (hR₃R.trans hR) hr hrR
      (fun n => hpq _) (hp.comp hψ.tendsto_atTop) (hq.comp hψ.tendsto_atTop) (fun n => hτ _)
      (fun n => hσ _) (fun n => hinj _) (fun n => hsep _) (fun n => hall _) hC
      (fun a ha => (hCV ha).2) (fun n z hz => (hnearC _ z hz).2) e
      (F₁ := F₁) (F₂ := F₂) (hFc _ _ _ hg₁) (hFc _ _ _ hg₂K) fun z hz => by
        obtain ⟨l1, l2⟩ := hlim z (hD'D z hz).1 (hD'D z hz).2
        refine ⟨l1, ?_⟩
        convert l2 using 2
        simp only [F₂, θ₂]
        congr 1
        push_cast
        ring
  obtain ⟨S₁, hS₁, hinj₁, hall₁, hmk₁⟩ := exists_tuple_sheets h₀ hwW hr
    (by linarith : r ≤ 1) fun ζ hζ => (hrad ζ (hR₁sub ζ hζ)).1
  set Um : ℂ → Fin H.genus → H.Surface :=
    fun z i => Sum.elim (T z) ![U₁ z, U₂ z] (e.symm i)
  have hUc : ContinuousOn Um D' := continuousOn_pi.2 fun i => by
    simp only [Um]
    rcases e.symm i with j | l
    · exact ((continuous_apply j).comp_continuousOn hTc).mono fun z hz => (hD'D z hz).1
    · fin_cases l
      exacts [hU₁, hU₂]
  have hS₁c : ContinuousOn (fun ζ i => u₀ (S₁ i ζ)) Dr := continuousOn_pi.2 fun i =>
    h₀.continuous.1.comp_continuousOn (hS₁ i).continuousOn
  have hre : ∀ ζ ∈ Dr, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t (by linarith [mem_ball_zero_iff.1 hζ.1]) hζ.2
  obtain ⟨π₀, hπ⟩ := SymmetricProductSpace.exists_perm_of_ordering
    (isPreconnected_half_annulus le_rfl) (T := Um) (T' := fun ζ i => u₀ (S₁ i ζ)) hUc
    (hS₁c.mono fun z hz => (hD'D z hz).1)
    (fun z hz => by
      obtain ⟨hzD, hz0⟩ := hD'D z hz
      refine SymmetricProductSpace.nodup_points_mk.1 ?_
      rw [(hUW z hz).2.2]
      exact h.nodup_closedStrip hJ hV hpV (hre z hzD) ((hrad z (hR₁sub z hzD)).2 hz0).1)
    fun z hz => by
      rw [hmk₁ z (hD'D z hz).1, (hUW z hz).2.2, atPoint, hW _ ⟨hre z (hD'D z hz).1, mem_univ _⟩]
  set S' : Fin (H.genus - 2) ⊕ Fin 2 → ℂ → X₀ := fun i => S₁ (π₀.symm (e i)) with hS'def
  have hent : ∀ z ∈ D', ∀ i, u₀ (S' i z) = Sum.elim (T z) ![U₁ z, U₂ z] i := fun z hz i => by
    have := congrFun (hπ z hz) (π₀.symm (e i))
    simpa [Um, hS'def] using this
  have h0D : (0 : ℂ) ∈ Dr := ⟨mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hT0 : ∀ ζ ∈ Dr, ∀ j, T ζ j = u₀ (S' (.inl j) ζ) := fun ζ hζ j => by
    rcases eq_or_ne ζ 0 with rfl | hne
    · have hs0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, (s : ℂ) ∈ D' := by
        filter_upwards [Ioo_mem_nhdsGT hr] with s hs
        exact ⟨by simp [annulus, abs_of_pos hs.1, hs.1.ne', hs.2],
          show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
      have hin : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝[Dr] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hs0, hev.mono fun s hs => (hD'D _ hs).1⟩
      refine tendsto_nhds_unique ((((continuous_apply j).comp_continuousOn hTc) 0 h0D).tendsto.comp
        hin) (Tendsto.congr' ?_ ((((continuous_apply _).comp_continuousOn hS₁c) 0 h0D).tendsto.comp
        hin))
      filter_upwards [hev] with s hs using hent _ hs (.inl j)
    · exact (hent ζ (hDD' ζ hζ hne) (.inl j)).symm
  have hne₀ : ∀ i, ∀ ζ ∈ Dr, S' i ζ ∈ E₀ → ζ = 0 := fun i ζ hζ hE => by
    by_contra hne
    exact ((hrad ζ (hR₁sub ζ hζ)).2 hne).2 _ hE ((hS₁ _).lifts ζ hζ).2
  -- constant chords on the other sheets
  have hopt : ∀ n (j : Fin (H.genus - 2)), ∃ o : Option (Fin (4 * k) × Fin (4 * k)),
      (σ n j 0 ∈ E (N n) ↔ o.isSome) ∧ ∀ d ∈ o, H.HasChord (u (N n)) (σ n j 0) d := fun n j => by
    obtain ⟨t', lab, -, -, hlab⟩ := (hc (N n)).chords
    by_cases hE : σ n j 0 ∈ E (N n)
    · exact ⟨some (lab ⟨_, hE⟩).2, by simp [hE], fun d hd => by
        obtain rfl := Option.some.inj hd; exact (hlab ⟨_, hE⟩).2⟩
    · exact ⟨none, by simp [hE], fun d hd => by simp at hd⟩
  choose oσ hoσ hoσc using hopt
  obtain ⟨os, hos⟩ := Finite.exists_infinite_fiber fun n => oσ (ψ (φ n))
  rw [Set.infinite_coe_iff] at hos
  obtain ⟨χ, hχ, hχo⟩ := extraction_of_frequently_atTop
    ((Nat.frequently_atTop_iff_infinite (p := fun n => oσ (ψ (φ n)) = os)).2 hos)
  set I : ℕ → ℕ := fun n => ψ (φ (χ n))
  have hsσ : ∀ j, (S' (.inl j) 0 ∈ E₀ ↔ (os j).isSome) ∧
      ∀ d ∈ os j, H.HasChord u₀ (S' (.inl j) 0) d := by
    intro j
    have hlate : ∀ n, (σ (I n) j 0 ∈ E (N (I n)) ↔ (os j).isSome) ∧
        ∀ d ∈ os j, H.HasChord (u (N (I n))) (σ (I n) j 0) d := fun n => by
      rw [← congrFun (hχo n) j]
      exact ⟨hoσ _ j, hoσc _ j⟩
    have hdr : r ≤ R₃ := by linarith
    have honly : ∀ n (s : ℝ), |s| < r → σ (I n) j s ∈ E (N (I n)) → s = 0 := fun n s hs hE => by
      have hv := congrArg Complex.im (((hσ (I n) j).lifts s
        ⟨by simpa using hs.trans_le hdr, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩).2)
      rw [eastPoint_im, Complex.ofReal_re] at hv
      have := (hgood (I n)).1.2.1 _ hE (by
        rw [hv, add_sub_cancel_left]; exact hs.trans_le (hdr.trans hR₃R))
      linarith
    obtain ⟨ψ', r', m, c, qq, hψ', hr', hr'r, hqq, -, hiff, hch, -⟩ :=
      exists_sheet_chords (X := fun n => X (N (I n))) (σ := fun n => σ (I n) j)
        (u := fun n => u (N (I n))) (v := fun n => v (N (I n)))
        (fun n => hc _) h₀ hr (by linarith : r ≤ 1) (fun n => (hσ _ j).mono hdr)
        (hS₁ (π₀.symm (e (.inl j)))) (hne₀ (.inl j))
        (fun ζ hζ => by
          rw [← hT0 ζ hζ j]
          exact (hTlim j ζ hζ).comp (f := fun a : ℕ × ℂ => (χ a.1, a.2))
            ((hχ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
        (fun ε hε => Eventually.of_forall fun n s hs hE => by
          rw [honly n s hs hE]; simpa using hε)
        (hV.mem_nhds hpV) hJ'
    obtain ⟨-, hqc, hqiff⟩ := hqq 0
    have hz : ∀ i, qq 0 i = 0 := fun i => honly (ψ' 0) _ ((hqc i).1.trans_le hr'r)
      ((hqiff _ (hqc i).1).2 ⟨i, rfl⟩)
    have hm1 : m ≤ 1 := by
      by_contra hm
      have := (hqq 0).1 (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ from
        Fin.mk_lt_mk.2 zero_lt_one)
      rw [hz, hz] at this
      exact lt_irrefl _ this
    have hm0 : 0 < m ↔ (os j).isSome := by
      rw [← (hlate (ψ' 0)).1]
      refine ⟨fun hm => ?_, fun hE => ?_⟩
      · have := (hqiff _ (hqc ⟨0, hm⟩).1).2 ⟨⟨0, hm⟩, rfl⟩
        rwa [hz, Complex.ofReal_zero] at this
      · have h0 : |(0 : ℝ)| < r' := by simpa using hr'
        obtain ⟨i, -⟩ := (hqiff 0 h0).1 (by simpa using hE)
        exact (Nat.zero_le _).trans_lt i.2
    refine ⟨hiff.trans hm0, fun d hd => ?_⟩
    have hm : 0 < m := hm0.2 (by rw [Option.mem_def.1 hd]; rfl)
    have hcd : c ⟨0, hm⟩ = d := by
      refine (hc _).eq_of_hasChord (hqc ⟨0, hm⟩).2 ?_
      rw [hz, Complex.ofReal_zero]
      exact (hlate (ψ' 0)).2 d hd
    have := hch hm
    rwa [show (⟨m - 1, by omega⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext (by simp; omega), hcd] at this
  -- the two sets of chords
  set A := Finset.univ.filter fun d => ∃ j, os j = some d with hA
  have hI0 := (hχo 0)
  obtain ⟨hch1, hch2⟩ := hchords (φ (χ 0))
  have hlate : ∀ j, (σ (I 0) j 0 ∈ E (N (I 0)) ↔ (os j).isSome) ∧
      ∀ d ∈ os j, H.HasChord (u (N (I 0))) (σ (I 0) j 0) d := fun j => by
    rw [← congrFun hI0 j]
    exact ⟨hoσ _ j, hoσc _ j⟩
  set n₁ := I 0 with hn₁
  have hv1 : ∀ z ∈ doubleDomain (p n₁) (q n₁) R₃, doubleCover (p n₁) (q n₁) z = 0 →
      v (N n₁) (τ n₁ z) = 1 + t * Complex.I := fun z hz h0 => by
    rw [((hτ n₁).lifts z hz).2, h0]; simp [eastPoint]
  have hvσ : ∀ j, v (N n₁) (σ n₁ j 0) = 1 + t * Complex.I := fun j => by
    rw [((hσ n₁ j).lifts 0 h0R).2]; simp [eastPoint]
  obtain ⟨-, -, -, -, huniq⟩ := (hc (N n₁)).exists_chords_iff
  obtain ⟨-, -, -, -, huniq₀⟩ := h₀.exists_chords_iff
  have hDiff : ∀ d, d ∈ D ↔ d ∈ o₁ ∨ d ∈ o₂ ∨ d ∈ A := by
    intro d
    rw [hD (N n₁)]
    constructor
    · rintro ⟨a, ha, hav, had⟩
      rcases hall n₁ 0 h0R a (fun hh => disjoint_left.1 (hc _).punctures.2.2.2 hh ha)
        (hav.trans (by simp [eastPoint])) with ⟨z, hz, hz0, rfl⟩ | ⟨j, rfl⟩
      · rcases (doubleCover_eq_zero_iff hz.1).1 hz0 with rfl | rfl
        · obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 (hch1.1.1 ha)
          exact .inl ((hc _).eq_of_hasChord had (hch1.2 d' hd') ▸ hd')
        · rw [show (-(q n₁ : ℂ)) = ((-q n₁ : ℝ) : ℂ) by push_cast; rfl] at ha had
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 (hch2.1.1 ha)
          exact .inr (.inl ((hc _).eq_of_hasChord had (hch2.2 d' hd') ▸ hd'))
      · obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 ((hlate j).1.1 ha)
        exact .inr (.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, j,
          (hc _).eq_of_hasChord had ((hlate j).2 d' hd') ▸ hd'⟩))
    · rintro (hd | hd | hd)
      · exact ⟨_, hch1.1.2 (Option.isSome_iff_exists.2 ⟨d, hd⟩),
          hv1 _ (hroot n₁).1 (hroot n₁).2.2.1, hch1.2 d hd⟩
      · exact ⟨_, hch2.1.2 (Option.isSome_iff_exists.2 ⟨d, hd⟩),
          hv1 _ (hroot n₁).2.1 (hroot n₁).2.2.2, hch2.2 d hd⟩
      · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hd).2
        exact ⟨_, (hlate j).1.2 (by rw [hj]; rfl), hvσ j, (hlate j).2 d hj⟩
  have hd₁ : ∀ d ∈ o₁, d ∉ A ∧ d ∉ o₂ := fun d hd => by
    have hE := hch1.1.2 (Option.isSome_iff_exists.2 ⟨d, hd⟩)
    refine ⟨fun hA' => ?_, fun hd' => ?_⟩
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hA').2
      exact hsep n₁ 0 h0R _ (hroot n₁).1 j (huniq _ ((hlate j).1.2 (by rw [hj]; rfl)) _ hE
        ((hvσ j).trans (hv1 _ (hroot n₁).1 (hroot n₁).2.2.1).symm) d ((hlate j).2 d hj)
        (hch1.2 d hd))
    · exact hne12 n₁ (huniq _ hE _ (hch2.1.2 (Option.isSome_iff_exists.2 ⟨d, hd'⟩))
        ((hv1 _ (hroot n₁).1 (hroot n₁).2.2.1).trans
          (hv1 _ (hroot n₁).2.1 (hroot n₁).2.2.2).symm) d (hch1.2 d hd) (hch2.2 d hd'))
  have hd₂ : ∀ d ∈ o₂, d ∉ A := fun d hd hA' => by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hA').2
    exact hsep n₁ 0 h0R _ (hroot n₁).2.1 j (huniq _ ((hlate j).1.2 (by rw [hj]; rfl)) _
      (hch2.1.2 (Option.isSome_iff_exists.2 ⟨d, hd⟩))
      ((hvσ j).trans (hv1 _ (hroot n₁).2.1 (hroot n₁).2.2.2).symm) d ((hlate j).2 d hj)
      (hch2.2 d hd))
  have hv0 : ∀ i, S' i 0 ∉ Pm₀ ∪ Pp₀ ∧ v₀ (S' i 0) = 1 + t * Complex.I := fun i => by
    obtain ⟨h1, h2⟩ := (hS₁ (π₀.symm (e i))).lifts 0 h0D
    exact ⟨h1, h2.trans (by simp [eastPoint])⟩
  have hS'inj : ∀ i i', S' i 0 = S' i' 0 → i = i' := fun i i' hii =>
    e.injective (π₀.symm.injective (hinj₁ 0 h0D hii))
  have hD₀iff : ∀ d, d ∈ D₀ ↔ (∃ l, S' (.inr l) 0 ∈ E₀ ∧ H.HasChord u₀ (S' (.inr l) 0) d) ∨
      d ∈ A := by
    intro d
    rw [hD₀]
    constructor
    · rintro ⟨a, ha, hav, had⟩
      obtain ⟨i, hi⟩ := hall₁ 0 h0D a (fun hh => disjoint_left.1 h₀.punctures.2.2.2 hh ha)
        (hav.trans (by simp [eastPoint]))
      obtain rfl : S' (e.symm (π₀ i)) 0 = a := by simpa [hS'def] using hi
      rcases hei : e.symm (π₀ i) with j | l
      · rw [hei] at ha had
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 ((hsσ j).1.1 ha)
        exact .inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, j,
          h₀.eq_of_hasChord had ((hsσ j).2 d' hd') ▸ hd'⟩)
      · rw [hei] at ha had
        exact .inl ⟨l, ha, had⟩
    · rintro (⟨l, hl, hld⟩ | hd)
      · exact ⟨_, hl, (hv0 _).2, hld⟩
      · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hd).2
        exact ⟨_, (hsσ j).1.2 (by rw [hj]; rfl), (hv0 _).2, (hsσ j).2 d hj⟩
  have hnotA : ∀ l d, S' (.inr l) 0 ∈ E₀ → H.HasChord u₀ (S' (.inr l) 0) d → d ∉ A :=
    fun l d hl hld hA' => by
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hA').2
      exact absurd (hS'inj _ _ (huniq₀ _ hl _ ((hsσ j).1.2 (by rw [hj]; rfl))
        ((hv0 _).2.trans (hv0 _).2.symm) d hld ((hsσ j).2 d hj))) (by simp)
  -- the chords of the two branches
  have hgim : ∀ s : ℝ, |s| < r → (g₁ s).im = 0 ∧ ((K : ℂ) + g₂ s).im = 0 := fun s hs => by
    obtain ⟨h1, h2⟩ := hgs (s : ℂ) (by simpa using hs)
    rw [Complex.conj_ofReal, eq_comm, Complex.conj_eq_iff_im] at h1 h2
    exact ⟨h1, by simp [h2]⟩
  obtain ⟨hout0, hout⟩ := chord_of_form h₀ hr (by linarith : r ≤ 1)
    (hS₁ (π₀.symm (e (.inr 0)))) (hV.mem_nhds hpV) hJ' hC (fun a ha => (hCV ha).2) hg₁
    (fun s hs => (hgim s hs).1) fun z hz hz0 => by
      have := hent z (hDD' z hz hz0) (.inr 0)
      simp only [hS'def] at this
      rw [this]
      exact (hUW z (hDD' z hz hz0)).1
  obtain ⟨hin0, hin⟩ := chord_of_form h₀ hr (by linarith : r ≤ 1)
    (hS₁ (π₀.symm (e (.inr 1)))) (hV.mem_nhds hpV) hJ' hC (fun a ha => (hCV ha).2) hg₂K
    (fun s hs => (hgim s hs).2) fun z hz hz0 => by
      have := hent z (hDD' z hz hz0) (.inr 1)
      simp only [hS'def] at this
      rw [this]
      exact (hUW z (hDD' z hz hz0)).2.1
  exact weakMove_of_branches (fun e he => (hch1.2 e he).1) (fun e he => (hch2.2 e he).1) hθ₁ hθ₂
    hc₁ hc₂ hsign hDiff hd₁ hd₂
    (P₁ := fun d => S' (.inr 0) 0 ∈ E₀ ∧ H.HasChord u₀ (S' (.inr 0) 0) d)
    (P₂ := fun d => S' (.inr 1) 0 ∈ E₀ ∧ H.HasChord u₀ (S' (.inr 1) 0) d)
    (fun d hd => ⟨hnotA 0 d hd.1 hd.2, fun d' hd' => h₀.eq_of_hasChord hd'.2 hd.2⟩)
    (fun d hd => ⟨hnotA 1 d hd.1 hd.2, fun d' hd' => h₀.eq_of_hasChord hd'.2 hd.2⟩)
    (fun d => by rw [hD₀iff, Fin.exists_fin_two, or_assoc])
    (fun e d hd => hout0 e hd.1) hout (fun e d hd => hin0 e hd.1) hin

/-- **The chords of a limit where a branch value runs into a height.**  If late curves have one
simple branch value near `1 + i t`, tending to it, and their punctures nearby are at one height,
tending to `t`, the chords of the limit at `t` are theirs or a weak splitting or shuffle of
them. -/
theorem exists_branched_chords (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H (Pm n) (Pp n) (u n) (v n) (w n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀)
    (hwW : IsTautological H Pm₀ Pp₀ u₀ v₀ wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1) {b : ℕ → ℂ} (hbim : ∀ n, 0 < (b n).im)
    (hb : Tendsto b atTop (𝓝 0))
    (hfib : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ζ ≠ b n →
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus)
    (hb1 : ∀ n, {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t (b n)}.ncard + 1 = H.genus)
    {s : ℕ → ℝ} (hst : Tendsto s atTop (𝓝 t))
    (hnear : ∀ n, ∀ q ∈ E n, |(v n q).im - t| < R → (v n q).im = s n)
    {D D₀ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD : ∀ n d, d ∈ D ↔ ∃ q ∈ E n, v n q = 1 + s n * Complex.I ∧ H.HasChord (u n) q d)
    (hD₀ : ∀ d, d ∈ D₀ ↔ ∃ q ∈ E₀, v₀ q = 1 + t * Complex.I ∧ H.HasChord u₀ q d) :
    D₀ = D ∨ IsWeakSplitting D D₀ ∨ IsWeakShuffle D D₀ := by
  set δ : ℕ → ℝ := fun n => s n - t
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hst.sub_const t
  have hshift : ∀ n q ζ, v n q + ((-δ n : ℝ) : ℂ) * Complex.I = eastPoint t ζ ↔
      v n q = eastPoint t (ζ + δ n) := fun n q ζ => by
    constructor <;> intro e <;> simp only [eastPoint] at e ⊢ <;> push_cast at e ⊢ <;>
      linear_combination e
  have hsmall := Metric.tendsto_nhds.1 hδ (R / 2) (half_pos hR0)
  refine exists_branched_chords_at_height (v := fun n q => v n q + ((-δ n : ℝ) : ℂ) * Complex.I)
    (b := fun n => b n - δ n) (h.translate_of_tendsto hδ) hJ hV hpV
    (fun n => (hc n).translate _) (fun n => (hT n).translate _) h₀ hwW hW (half_pos hR0)
    (by linarith) (fun n => by simpa using hbim n)
    (by simpa using hb.sub ((Complex.continuous_ofReal.tendsto 0).comp hδ)) ?_ (fun n => ?_) ?_
    (fun n d => ?_) hD₀
  · filter_upwards [hsmall] with n hn ζ hζ hne
    rw [Real.dist_eq, sub_zero] at hn
    simp only [hshift]
    refine hfib n _ ⟨mem_ball_zero_iff.2 ?_, show (0 : ℝ) ≤ (ζ + δ n).im by simpa using hζ.2⟩
      fun e => hne (by rw [← e]; simp)
    calc ‖ζ + δ n‖ ≤ ‖ζ‖ + ‖(δ n : ℂ)‖ := norm_add_le _ _
      _ < R := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [mem_ball_zero_iff.1 hζ.1]
  · simp only [hshift, sub_add_cancel]
    exact hb1 n
  · filter_upwards [hsmall] with n hn q hq hq'
    rw [Real.dist_eq, sub_zero] at hn
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] at hq' ⊢
    have h2 : |(v n q).im - t| < R := by
      calc |(v n q).im - t| = |((v n q).im + -δ n - t) + δ n| := by ring_nf
        _ ≤ |(v n q).im + -δ n - t| + |δ n| := abs_add_le _ _
        _ < R := by linarith
    rw [hnear n q hq h2]
    simp [δ]
  · rw [hD n]
    refine exists_congr fun q => and_congr_right' (and_congr_left' ?_)
    constructor <;> intro e <;> simp only [δ] at e ⊢ <;> push_cast at e ⊢ <;>
      linear_combination e

end East

end BorderedFloer.Strips
