import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.ImplantFibres
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StripLowering
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement

/-!
# Lifting the loop of a slide off the line of the circle slid

The loop of a slide runs along the line `y = 0` of the circle slid.  A diffeomorphism of the
domain of the site which keeps every vertical line, is the identity near `y = 3` and moves points
only over a compact part of the annuli and of the bridge lifts it to a loop between the lines
`y = 1 / 2` and `y = 5 / 2`.

## Main result

* `Export.exists_slideLift`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Canon.Floer.Heegaard Canon.Floer.Heegaard.Slide

/-- A displacement of the line with compact support which contracts `[0, c]` towards `c` by the
factor `1 - l` and nowhere contracts more. -/
theorem exists_contraction {c d l : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ y ∈ Icc 0 c, u y = l * (c - y)) ∧
      (∀ y, y ≤ -1 ∨ d ≤ y → u y = 0) ∧ ∀ y, -l ≤ deriv u y := by
  set σ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσd : ∀ y, HasDerivAt σ (deriv σ y) y := fun y =>
    (hσs.differentiable (by simp) y).hasDerivAt
  have hσ0 : ∀ y, 0 ≤ deriv σ y := fun y => Real.smoothTransition.monotone.deriv_nonneg
  have hσ1 : ∀ y, 1 < y → deriv σ y = 0 := fun y hy => by
    have h : σ =ᶠ[nhds y] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hy] with z hz using Real.smoothTransition.one_of_one_le hz.le
    rw [h.deriv_eq, deriv_const]
  have hd : 0 < d - c := sub_pos.2 hcd
  refine ⟨fun y => l * (c - y) * (σ (y + 1) * σ ((d - y) / (d - c))), by fun_prop, fun y hy => ?_,
    fun y hy => ?_, fun y => ?_⟩
  · have h1 : σ (y + 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hy.1])
    have h2 : σ ((d - y) / (d - c)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith [hy.2]))
    simp only [h1, h2, mul_one]
  · rcases hy with hy | hy
    · have h1 : σ (y + 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [h1, zero_mul, mul_zero]
    · have h2 : σ ((d - y) / (d - c)) = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      simp only [h2, mul_zero]
  · have h1 : HasDerivAt (fun y => σ (y + 1)) (deriv σ (y + 1)) y := (hσd _).comp_add_const y 1
    have h2 : HasDerivAt (fun y => σ ((d - y) / (d - c)))
        (deriv σ ((d - y) / (d - c)) * (-1 / (d - c))) y :=
      (hσd _).comp y (((hasDerivAt_id y).const_sub d).div_const _)
    have h3 := (((hasDerivAt_id y).const_sub c).const_mul l).mul (h1.mul h2)
    have hu : deriv (fun y => l * (c - y) * (σ (y + 1) * σ ((d - y) / (d - c)))) y = _ := h3.deriv
    have b1 : σ (y + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have b2 : σ ((d - y) / (d - c)) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have p1 : 0 ≤ (c - y) * deriv σ (y + 1) := by
      rcases le_or_gt y c with h | h
      · exact mul_nonneg (by linarith) (hσ0 _)
      · rw [hσ1 _ (by linarith), mul_zero]
    have p2 : (c - y) * deriv σ ((d - y) / (d - c)) ≤ 0 := by
      rcases lt_or_ge y c with h | h
      · rw [hσ1 _ ((one_lt_div hd).2 (by linarith)), mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hσ0 _)
    have e1 : σ (y + 1) * σ ((d - y) / (d - c)) ≤ 1 := mul_le_one₀ b1.2 b2.1 b2.2
    have e2 := mul_nonneg p1 b2.1
    have e3 := mul_nonneg (mul_nonneg b1.1 (neg_nonneg.2 p2)) (inv_pos.2 hd).le
    rw [hu]
    simp only [id_eq, Pi.mul_apply, neg_div, one_div]
    linarith [mul_le_mul_of_nonneg_left e1 hl, mul_nonneg hl e2, mul_nonneg hl e3]

/-- **The lift.**  A diffeomorphism of the plane of period one keeps every vertical line, moves
points only near the line `y = 0` and over the bridges, and takes the loop between the lines
`y = 0` and `y = 5 / 2` to the one between the lines `y = 1 / 2` and `y = 5 / 2`. -/
theorem exists_slideLift {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    ∃ φ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ), (∀ q, (φ q).1 = q.1) ∧
      (∀ q, φ (q + (1, 0)) = φ q + (1, 0)) ∧ (∀ x, StrictMono fun y => (φ (x, y)).2) ∧
      (∀ q, φ q ≠ q → q.2 ∈ Icc (-1 : ℝ) (3 / 4) ∨
        q.2 ∈ Icc (-1 : ℝ) (11 / 4) ∧ ∃ n : ℤ, |q.1 - n| ≤ 3 * r / 4) ∧
      ∀ s, φ (loop r s) = (loopX r s, 1 / 2 + 4 / 5 * loopY r s) := by
  obtain ⟨χ, hχ, hχp, hχI, hχ1, hχ0⟩ := Canon.Necklace.exists_periodic_cutoff (c := 0)
    (r₁ := r / 2) (r₂ := 3 * r / 4) (by positivity) (by linarith) (by linarith)
  obtain ⟨u, hu, hu1, hu0, hud⟩ := exists_contraction (c := 5 / 8) (d := 3 / 4) (l := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨v, hv, hv1, hv0, hvd⟩ := exists_contraction (c := 5 / 2) (d := 11 / 4) (l := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hbd : ∀ {f : ℝ → ℝ} {d : ℝ}, ContDiff ℝ ∞ f → (∀ y, y ≤ -1 ∨ d ≤ y → f y = 0) →
      ∃ B, ∀ y, |f y| ≤ B := fun {f d} hf h0 => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous.continuousOn (s := Icc (-1) d))
    refine ⟨|C|, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-1) d
    · exact (hC y hy).trans (le_abs_self C)
    · rw [h0 y (by rw [mem_Icc, not_and_or, not_le, not_le] at hy; exact hy.imp le_of_lt le_of_lt),
        abs_zero]
      exact abs_nonneg C
  obtain ⟨A, hA⟩ := hbd hu hu0
  obtain ⟨B, hB⟩ := hbd hv hv0
  set w : ℝ × ℝ → ℝ := fun q => χ q.1 * v q.2 + (1 - χ q.1) * u q.2 with hw
  have hws : ContDiff ℝ ∞ w := by fun_prop
  have hline : ∀ x y, HasDerivAt (fun y => w (x, y)) (χ x * deriv v y + (1 - χ x) * deriv u y) y :=
    fun x y => ((hv.differentiable (by simp) y).hasDerivAt.const_mul (χ x)).fun_add
      ((hu.differentiable (by simp) y).hasDerivAt.const_mul (1 - χ x))
  have hpos : ∀ x y, 0 < 1 + (χ x * deriv v y + (1 - χ x) * deriv u y) := fun x y => by
    obtain ⟨h0, h1⟩ := hχI x
    nlinarith [hud y, hvd y]
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ := Canon.exists_isotopy_along hws (B := A + B)
    (fun q => by
      obtain ⟨h0, h1⟩ := hχI q.1
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
      nlinarith [hA q.2, hB q.2, abs_nonneg (u q.2), abs_nonneg (v q.2)]) (0, 1) fun q => by
      have h1 : HasDerivAt (fun y => w (q.1, y)) (fderiv ℝ w q (0, 1)) q.2 :=
        HasFDerivAt.comp_hasDerivAt (f := fun y => (q.1, y)) q.2
          (hws.differentiable (by simp) q).hasFDerivAt
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
      rw [h1.unique (hline q.1 q.2)]
      exact hpos _ _
  let φ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    ⟨⟨T 1, U 1, hUT 1, hTU 1⟩, (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  have hφ : ∀ q, φ q = (q.1, q.2 + w q) := fun q => (hT1 q).trans (by ext <;> simp)
  have hoff : ∀ {f : ℝ → ℝ} {d y : ℝ}, (∀ y, y ≤ -1 ∨ d ≤ y → f y = 0) → f y ≠ 0 →
      y ∈ Icc (-1) d := fun h0 hy => by
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact hy (h0 _ (h.imp le_of_lt le_of_lt))
  refine ⟨φ, fun q => by rw [hφ], fun q => ?_, fun x => ?_, fun q hq => ?_,
    fun s => (hφ _).trans (Prod.ext rfl ?_)⟩
  · rw [hφ, hφ]
    have h1 : χ (q.1 + 1) = χ q.1 := hχp q.1
    ext <;> simp [hw, h1]
  · refine strictMono_of_hasDerivAt_pos (fun y => ?_) (hpos x)
    exact ((hasDerivAt_id y).fun_add (hline x y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => congrArg Prod.snd (hφ (x, y)))
  · by_contra! h
    have h1 : u q.2 = 0 := by_contra fun h1 => h.1 (hoff hu0 h1)
    have h2 : χ q.1 * v q.2 = 0 := by
      by_contra h2
      obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
      obtain ⟨n, hn⟩ := hχ0 q.1 (subset_tsupport χ h3)
      exact absurd (h.2 (hoff hv0 h4) n) (not_lt.2 (by simpa using hn))
    refine hq ((hφ q).trans (Prod.ext rfl ?_))
    simp only [hw, h1, h2, mul_zero, add_zero]
  · show loopY r s + w (loopX r s, loopY r s) = 1 / 2 + 4 / 5 * loopY r s
    by_cases h0 : loopY r s = 0
    · simp only [hw, h0, hu1 0 (by norm_num), hv1 0 (by norm_num)]
      ring
    by_cases h1 : loopY r s = 5 / 2
    · simp only [hw, h1, hu0 (5 / 2) (by norm_num), hv1 (5 / 2) (by norm_num)]
      ring
    obtain ⟨n, hn⟩ := exists_abs_loopX_sub_lt hr hr' h0 h1
    have h2 : χ (loopX r s) = 1 := by
      have h3 := hχp.sub_int_mul_eq n (x := loopX r s)
      rw [← h3]
      exact hχ1 _ (by simpa using hn.le)
    simp only [hw, h2, hv1 _ (loopY_mem_Icc r s)]
    ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Manifold.Orientation (𝓡 2) S}

/-- **The lift on the surface.**  A diffeomorphism keeps the orientation, the base points, the
alpha circles and all beta circles but the one slid, and takes the slid circle of a site to the
loop between the lines `y = 1 / 2` and `y = 5 / 2`. -/
theorem exists_diffeomorph_slideLift (site : H.SlideSite o.toOther)
    (hα : ∀ i, IsClosed (H.alpha i)) (hαd : Pairwise (Disjoint on H.alpha))
    (hβd : Pairwise (Disjoint on H.beta)) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, o.Preserves o Φ ∧ (∀ i, Φ (H.base i) = H.base i) ∧
      (∀ i, Φ '' H.alpha i = H.alpha i) ∧ (∀ i, i ≠ site.src → Φ '' H.beta i = H.beta i) ∧
      Φ '' site.slidCircle =
        range fun s => site.map (loopX site.width s, 1 / 2 + 4 / 5 * loopY site.width s) := by
  have hr := site.width_pos
  have hr' := site.width_le
  set r := site.width
  set W := bridgeDomain r
  obtain ⟨φ, hφ1, hφp, hφm, hφne, hφl⟩ := exists_slideLift hr hr'
  have hφn : ∀ (n : ℤ) q, φ (q + ((n : ℝ), 0)) = φ q + ((n : ℝ), 0) :=
    Canon.apply_add_int_prod hφp
  set C : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-1) (3 / 4) ∪
    Icc (-(3 * r / 4)) (3 * r / 4) ×ˢ Icc (-1) (11 / 4) with hC
  have hCc : IsCompact C := (isCompact_Icc.prod isCompact_Icc).union
    (isCompact_Icc.prod isCompact_Icc)
  set D : Set (ℝ × ℝ) := univ ×ˢ Iio 1 ∪ Ioo (-r) r ×ˢ univ
  have hCD : C ⊆ D := by
    rintro p (hp | hp)
    · exact Or.inl ⟨trivial, show p.2 < 1 by linarith [hp.2.2]⟩
    · exact Or.inr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
  have hDW : D ⊆ W := by
    rintro p (hp | hp)
    · exact Or.inl hp.2
    · exact Or.inr (Or.inr ⟨0, by simpa [abs_lt] using hp.1⟩)
  have hK : IsClosed (site.map '' C) :=
    (hCc.image_of_continuousOn (site.continuousOn_map.mono (hCD.trans hDW))).isClosed
  have hadd : ∀ (q : ℝ × ℝ) (n : ℤ), site.map (q + ((n : ℝ), 0)) = site.map q := fun q n => by
    rw [show q + ((n : ℝ), 0) = (q.1 + n, q.2) by ext <;> simp]
    exact site.map_add_int q.1 q.2 n
  have hmod : ∀ p ∈ W, ∀ q ∈ W, site.map p = site.map q → ∃ n : ℤ, q = p + ((n : ℝ), 0) :=
    fun p hp q hq h => by
      obtain ⟨h2, n, h1⟩ := site.injective_mod p hp q hq h
      exact ⟨n, by ext <;> simp [h1, h2]⟩
  -- off the bridge the two half planes are kept
  have hside : ∀ x y : ℝ, (∀ n : ℤ, r ≤ |x - n|) → ((φ (x, y)).2 < 1 ↔ y < 1) ∧
      (2 < (φ (x, y)).2 ↔ 2 < y) := fun x y hx => by
    have hfix : ∀ y : ℝ, 1 ≤ y → φ (x, y) = (x, y) := fun y hy => by
      by_contra h
      rcases hφne _ h with h | ⟨-, n, hn⟩
      · linarith [h.2]
      · linarith [hx n]
    constructor
    · conv_lhs => rw [← show (φ (x, 1)).2 = 1 by rw [hfix 1 le_rfl]]
      exact (hφm x).lt_iff_lt
    · conv_lhs => rw [← show (φ (x, 2)).2 = 2 by rw [hfix 2 one_le_two]]
      exact (hφm x).lt_iff_lt
  have hmaps : ∀ q, φ q ∈ W ↔ q ∈ W := fun q => by
    by_cases hx : ∃ n : ℤ, |q.1 - n| < r
    · exact iff_of_true (Or.inr (Or.inr (by rwa [hφ1]))) (Or.inr (Or.inr hx))
    · have h := hside q.1 q.2 (by simpa using hx)
      exact or_congr h.1 (or_congr h.2 (by rw [hφ1]))
  have hfib : ∀ p ∈ W, ∀ q ∈ W, site.map (φ p) = site.map (φ q) ↔ site.map p = site.map q := by
    refine fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := hmod _ ((hmaps p).2 hp) _ ((hmaps q).2 hq) h
      rw [← hφn] at hn
      rw [φ.injective hn, hadd]
    · obtain ⟨n, rfl⟩ := hmod p hp q hq h
      rw [hφn, hadd]
  have hid : ∀ q ∈ W, site.map q ∉ site.map '' C → φ q = q := fun q _ hqC => by
    by_contra h
    have hn : ∀ n : ℤ, q + (((-n : ℤ) : ℝ), 0) ∉ C := fun n hn => hqC ⟨_, hn, hadd q _⟩
    rcases hφne q h with h | ⟨h, n, hn'⟩
    · refine hn (round q.1) (Or.inl ⟨?_, by simpa using h⟩)
      have := abs_le.1 (abs_sub_round q.1)
      constructor <;> simp <;> linarith
    · refine hn n (Or.inr ⟨?_, by simpa using h⟩)
      have := abs_le.1 hn'
      constructor <;> simp <;> linarith
  obtain ⟨Φ, hΦ, hΦK⟩ := Manifold.exists_diffeomorph_of_fibres (isOpen_bridgeDomain r)
    (fun q hq => site.isLocalDiffeomorphAt hq) hK (image_mono (hCD.trans hDW)) φ hmaps hfib hid
  -- an alpha circle runs along whole lines of a half plane
  have hkeep : ∀ x i, Φ x ∈ H.alpha i ↔ x ∈ H.alpha i := fun x i => by
    by_cases hxC : x ∈ site.map '' C
    swap
    · rw [hΦK x hxC]
    obtain ⟨q, hqC, rfl⟩ := hxC
    have hq := hDW (hCD hqC)
    rw [hΦ q hq]
    by_cases hqφ : φ q = q
    · rw [hqφ]
    by_cases hx : ∃ n : ℤ, |q.1 - n| < r
    · have hoff : ∀ p ∈ W, p.1 = q.1 → site.map p ∉ H.alpha i := fun p hp hpq hmem => by
        obtain ⟨n, hn⟩ := hx
        have h0 := site.alpha_notMem (q.1 - n) hn
        have h1 : ∀ y, site.map (q.1 - n, y) = site.map (q.1, y) := fun y => by
          simpa [sub_eq_add_neg] using site.map_add_int q.1 y (-n)
        rw [h1, h1, ← hpq] at h0
        rcases (site.alpha_iff p hp).1 (mem_iUnion.2 ⟨i, hmem⟩) with h | h
        exacts [h0.1 h.2, h0.2 h.2]
      exact iff_of_false (hoff _ ((hmaps q).2 hq) (hφ1 q)) (hoff q hq rfl)
    have hx' : ∀ n : ℤ, r ≤ |q.1 - n| := by simpa using hx
    have hq1 : q.2 < 1 := by
      rcases hφne q hqφ with h | ⟨-, n, hn⟩
      · linarith [h.2]
      · linarith [hx' n]
    have hφq1 : (φ q).2 < 1 := (hside q.1 q.2 hx').1.2 hq1
    set R := (fun t => site.map (q.1, t)) '' Iio 1
    have hR : IsPreconnected R :=
      isPreconnected_Iio.image _ (site.continuousOn_map.comp (by fun_prop) fun t ht => Or.inl ht)
    have hqR : site.map (φ q) ∈ R ∧ site.map q ∈ R := ⟨⟨_, hφq1, by simp [← hφ1 q]⟩, _, hq1, rfl⟩
    by_cases h0 : site.map (q.1, 0) ∈ H.alphaUnion
    · have hsub : R ⊆ H.alpha i ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin m)), H.alpha j := by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 ((site.alpha_iff (q.1, t) (Or.inl ht)).2 (Or.inl ⟨ht, h0⟩))
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin m)) from hji) hj)
      have hdis : Disjoint (H.alpha i) (⋃ j ∈ ({i}ᶜ : Set (Fin m)), H.alpha j) :=
        disjoint_iUnion₂_right.2 fun j hj => hαd (Ne.symm hj)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hR _ _ (hα i)
        ((toFinite _).isClosed_biUnion fun j _ => hα j) hsub
          (by rw [hdis.inter_eq, inter_empty]) with h | h
      · exact iff_of_true (h hqR.1) (h hqR.2)
      · exact iff_of_false (Set.disjoint_right.1 hdis (h hqR.1))
          (Set.disjoint_right.1 hdis (h hqR.2))
    · have hoff : ∀ p : ℝ × ℝ, p.1 = q.1 → p.2 < 1 → site.map p ∉ H.alpha i := fun p h1 h2 hp => by
        rcases (site.alpha_iff p (Or.inl h2)).1 (mem_iUnion.2 ⟨i, hp⟩) with h | h
        · exact h0 (h1 ▸ h.2)
        · linarith [h.1]
      exact iff_of_false (hoff _ (hφ1 q) hφq1) (hoff q rfl hq1)
  refine ⟨Φ, ?_, fun i => hΦK _ fun h => ?_, fun i => ?_, fun i hi => ?_, ?_⟩
  · refine o.preserves_diffeomorph_of_eq_off (by simp) Φ (D := site.map '' D) ?_ hK
      (image_mono hCD) hΦK (x₀ := site.map (0, -2)) ⟨_, Or.inl ⟨trivial, by norm_num⟩, rfl⟩ ?_
    · exact (IsPreconnected.union (s := univ ×ˢ Iio 1) (t := Ioo (-r) r ×ˢ univ) (0, 0)
        ⟨trivial, one_pos⟩ ⟨⟨neg_neg_of_pos hr, hr⟩, trivial⟩
        (isPreconnected_univ.prod isPreconnected_Iio)
        (isPreconnected_Ioo.prod isPreconnected_univ)).image _ (site.continuousOn_map.mono hDW)
    · rintro ⟨q, hq, h⟩
      have h2 := (site.injective_mod q (hDW (hCD hq)) _ (Or.inl (by norm_num)) h).1
      rcases hq with hq | hq <;> linarith [hq.2.1]
  · exact site.base_notMem i (image_mono (hCD.trans hDW) h)
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => (hkeep x i).2 hx) fun x hx => ?_
    exact ⟨Φ.symm x, (hkeep _ i).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply x⟩
  · refine (image_congr fun x hx => hΦK x ?_).trans (image_id _)
    rintro ⟨q, hq, rfl⟩
    rcases (site.beta_iff q (hDW (hCD hq))).1 (mem_iUnion.2 ⟨i, hx⟩) with h | h
    · refine Set.disjoint_left.1 (hβd hi) hx ?_
      rw [← site.range_src]
      exact ⟨q.1, congrArg site.map (Prod.ext rfl h.symm)⟩
    · rcases hq with hq | hq <;> linarith [hq.2.2]
  · rw [CurveSystem.SlideSite.slidCircle, ← range_comp]
    have h : ∀ s, Φ (site.map (loop r s)) =
        site.map (loopX r s, 1 / 2 + 4 / 5 * loopY r s) := fun s => by
      rw [hΦ _ (site.loop_mem s), hφl]
    simp only [← h]
    exact (Surjective.range_comp (f := fun u : ℝ => 2 * Real.pi * u)
      (fun s => ⟨s / (2 * Real.pi), mul_div_cancel₀ s Real.two_pi_pos.ne'⟩)
      fun s => Φ (site.map (loop r s)))

end Export
