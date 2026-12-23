/-
The shapes of the regions between the circles of two families on the pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundCircle
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Crescents and the annulus of the pants

Turned inside out about a point of the axis a crescent between two round circles becomes the
intersection of two discs, so it is contractible; and a crescent with two overlapping discs
removed becomes a convex set less two such discs round a common point, an annulus along the rays
from that point.

## Main results

* `FloerAnalysis.HS.euler_crescent`: a crescent has Euler characteristic one.
* `FloerAnalysis.HS.euler_crescent_sdiff`: less two overlapping discs, zero.
-/

open Set Metric Complex AlgebraicTopology
open scoped Topology

noncomputable section

namespace FloerAnalysis.HS

/-- The inside of a round circle is an open disc. -/
theorem setOf_roundForm_neg (a b : ℝ) :
    {z : ℂ | roundForm a b z < 0} = ball (((a + b) / 2 : ℝ) : ℂ) (|b - a| / 2) := by
  ext z
  rw [mem_ball_iff_norm, mem_ofPred_eq, roundForm_eq_norm, sub_neg]
  have hnn : (0 : ℝ) ≤ |b - a| / 2 := by positivity
  rw [show ((b - a) / 2) ^ 2 = (|b - a| / 2) ^ 2 by rw [div_pow, div_pow, sq_abs]]
  exact sq_lt_sq₀ (norm_nonneg _) hnn

/-- A disc nested by its diameter is nested. -/
theorem roundForm_neg_of_nested {a b p q : ℝ} (hp : p < a) (hab : a ≤ b) (hq : b < q) {z : ℂ}
    (hz : roundForm a b z ≤ 0) : roundForm p q z < 0 := by
  rw [roundForm_eq] at hz ⊢
  have h1 : a ≤ z.re ∧ z.re ≤ b := by
    constructor <;> nlinarith [mul_self_nonneg z.im]
  nlinarith [mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 hq.le),
    mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 hp.le), mul_pos (sub_pos.2 hp) (sub_pos.2 hq)]

/-- A disc right of another is outside it. -/
theorem roundForm_pos_of_lt {a b p q : ℝ} (hpq : p ≤ q) (hq : q < a) (hab : a ≤ b) {z : ℂ}
    (hz : roundForm a b z ≤ 0) : 0 < roundForm p q z := by
  rw [roundForm_eq] at hz ⊢
  have h1 : a ≤ z.re := by nlinarith [mul_self_nonneg z.im]
  nlinarith [mul_pos (show (0 : ℝ) < z.re - p by linarith) (show (0 : ℝ) < z.re - q by linarith)]

/-! ### Turning inside out -/

/-- The signs of a round form inverted about a point off its diameter are kept, and about a point
inside exchanged. -/
theorem roundForm_inversion_sign {a b c : ℝ} {u : ℂ} (hu : u ≠ 0) :
    (0 < (a - c) * (b - c) →
      (roundForm a b (c + 1 / u) < 0 ↔ roundForm (1 / (a - c)) (1 / (b - c)) u < 0) ∧
        (0 < roundForm a b (c + 1 / u) ↔ 0 < roundForm (1 / (a - c)) (1 / (b - c)) u) ∧
          (roundForm a b (c + 1 / u) ≤ 0 ↔ roundForm (1 / (a - c)) (1 / (b - c)) u ≤ 0)) ∧
    ((a - c) * (b - c) < 0 →
      (0 < roundForm a b (c + 1 / u) ↔ roundForm (1 / (a - c)) (1 / (b - c)) u < 0)) := by
  have hn : 0 < normSq u := normSq_pos.2 hu
  have key : (a - c) * (b - c) ≠ 0 → roundForm a b (c + 1 / u) * normSq u =
      (a - c) * (b - c) * roundForm (1 / (a - c)) (1 / (b - c)) u := fun h => by
    have e := roundForm_inversion 1 c a b (sub_ne_zero.1 (left_ne_zero_of_mul h))
      (sub_ne_zero.1 (right_ne_zero_of_mul h)) hu
    rwa [ofReal_one] at e
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := key h.ne'
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h' <;> nlinarith
  · have e := key h.ne
    constructor <;> intro h' <;> nlinarith

/-- Two sets that correspond under the inversion about a real point are homeomorphic. -/
theorem nonempty_homeomorph_inversion {R V : Set ℂ} {c : ℝ} (hc : (c : ℂ) ∉ R)
    (h0 : (0 : ℂ) ∉ V) (h : ∀ u : ℂ, u ≠ 0 → ((c : ℂ) + 1 / u ∈ R ↔ u ∈ V)) :
    Nonempty (R ≃ₜ V) := by
  have hz : ∀ z ∈ R, z - c ≠ 0 := fun z hz e => hc (sub_eq_zero.1 e ▸ hz)
  have hu : ∀ u ∈ V, u ≠ 0 := fun u hu e => h0 (e ▸ hu)
  exact ⟨
    { toFun := fun z => ⟨1 / ((z : ℂ) - c), (h _ (one_div_ne_zero (hz _ z.2))).1 (by
        rw [one_div_one_div, add_sub_cancel]; exact z.2)⟩
      invFun := fun u => ⟨c + 1 / (u : ℂ), (h _ (hu _ u.2)).2 u.2⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.div (by fun_prop) fun z => hz _ z.2) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_const.add (continuous_const.div (by fun_prop) fun u => hu _ u.2)) _ }⟩

/-- A space homeomorphic to one that is preconnected is preconnected, for sets. -/
theorem isPreconnected_of_homeomorph {R V : Set ℂ} (e : R ≃ₜ V) (hV : IsPreconnected V) :
    IsPreconnected R := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hV
  exact isPreconnected_iff_preconnectedSpace.2
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)

/-- **A crescent.**  Inside a circle and outside another that surrounds a point `c` of the axis
off the first: a connected set of Euler characteristic one. -/
theorem euler_crescent {a b p q c x₀ : ℝ} (hc : 0 < (a - c) * (b - c))
    (hc' : (p - c) * (q - c) < 0) (hx₀ : roundForm a b x₀ < 0 ∧ 0 < roundForm p q x₀) :
    IsPreconnected {z : ℂ | roundForm a b z < 0 ∧ 0 < roundForm p q z} ∧
      eulerCharacteristic {z : ℂ | roundForm a b z < 0 ∧ 0 < roundForm p q z} = 1 := by
  set R := {z : ℂ | roundForm a b z < 0 ∧ 0 < roundForm p q z} with hR
  set V := {u : ℂ | roundForm (1 / (a - c)) (1 / (b - c)) u < 0 ∧
    roundForm (1 / (p - c)) (1 / (q - c)) u < 0} with hV
  have hcR : (c : ℂ) ∉ R := fun h => by
    have h1 := h.1
    rw [roundForm_eq] at h1
    simp only [ofReal_re, ofReal_im] at h1
    nlinarith
  have h0 : (0 : ℂ) ∉ V := fun h => by
    have h1 := h.1
    simp only [roundForm, map_zero, zero_re, mul_zero, sub_zero, zero_add,
      div_mul_div_comm, one_mul] at h1
    linarith [div_pos one_pos hc]
  obtain ⟨e⟩ := nonempty_homeomorph_inversion hcR h0 fun u hu => by
    obtain ⟨h1, -⟩ := roundForm_inversion_sign (a := a) (b := b) (c := c) hu
    obtain ⟨-, h2⟩ := roundForm_inversion_sign (a := p) (b := q) (c := c) hu
    exact and_congr (h1 hc).1 (h2 hc')
  have hconv : Convex ℝ V := by
    rw [hV, ofPred_and, setOf_roundForm_neg, setOf_roundForm_neg]
    exact (convex_ball _ _).inter (convex_ball _ _)
  have hne : V.Nonempty := ⟨_, (e ⟨(x₀ : ℂ), hx₀⟩).2⟩
  have : ContractibleSpace V := hconv.contractibleSpace hne
  exact ⟨isPreconnected_of_homeomorph e hconv.isPreconnected,
    (eulerCharacteristic_eq_of_homeomorph e).trans (MorseCount.euler_contractible V).2⟩

/-! ### Rays from a point inside -/

/-- How far the ray from `x₀` in the direction `v` runs inside the circle with diameter
`[a, b]`. -/
def rayLength (a b x₀ : ℝ) (v : ℂ) : ℝ :=
  -((x₀ - (a + b) / 2) * v.re) +
    Real.sqrt (((x₀ - (a + b) / 2) * v.re) ^ 2 - (x₀ - a) * (x₀ - b))

/-- The sign of a round form along a ray from a point inside. -/
theorem rayLength_spec {a b x₀ : ℝ} (h : (x₀ - a) * (x₀ - b) < 0) {v : ℂ} (hv : ‖v‖ = 1) :
    0 < rayLength a b x₀ v ∧ ∀ t : ℝ, 0 ≤ t →
      (roundForm a b (x₀ + t * v) < 0 ↔ t < rayLength a b x₀ v) ∧
      (0 < roundForm a b (x₀ + t * v) ↔ rayLength a b x₀ v < t) ∧
      (roundForm a b (x₀ + t * v) ≤ 0 ↔ t ≤ rayLength a b x₀ v) := by
  set β := (x₀ - (a + b) / 2) * v.re with hβ
  set s := Real.sqrt (β ^ 2 - (x₀ - a) * (x₀ - b)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = β ^ 2 - (x₀ - a) * (x₀ - b) := Real.sq_sqrt (by nlinarith [sq_nonneg β])
  have hlt : |β| < s := by
    refine abs_lt_of_sq_lt_sq ?_ hs0
    linarith
  have hlt' := abs_lt.1 hlt
  have hval : rayLength a b x₀ v = -β + s := rfl
  refine ⟨by rw [hval]; linarith, fun t ht => ?_⟩
  have hv2 : v.re * v.re + v.im * v.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hv, one_pow]
  have hform : roundForm a b (x₀ + t * v) = (t - (-β + s)) * (t + β + s) := by
    rw [roundForm_eq]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, zero_mul, sub_zero,
      add_zero, zero_add]
    linear_combination (t ^ 2) * hv2 + hss
  have hpos : 0 < t + β + s := by linarith
  rw [hval, hform]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h' <;> nlinarith

/-- The length of the inside of a ray depends continuously on the direction. -/
theorem continuous_rayLength (a b x₀ : ℝ) : Continuous (rayLength a b x₀) := by
  unfold rayLength
  fun_prop

/-- A point is its distance times its direction. -/
theorem norm_mul_direction {d : ℂ} (hd : d ≠ 0) :
    ‖d / (‖d‖ : ℂ)‖ = 1 ∧ (‖d‖ : ℂ) * (d / (‖d‖ : ℂ)) = d := by
  have h : (‖d‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd)
  exact ⟨by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd)],
    mul_div_cancel₀ d h⟩

/-- **An annulus.**  Two discs that share the point `x₀` removed from the intersection of two
discs round their closures: connected, of Euler characteristic zero. -/
theorem euler_two_discs_sdiff {p p' q q' a a' b b' x₀ : ℝ} (hp : (x₀ - p) * (x₀ - p') < 0)
    (hq : (x₀ - q) * (x₀ - q') < 0) (ha : (x₀ - a) * (x₀ - a') < 0)
    (hb : (x₀ - b) * (x₀ - b') < 0)
    (hin : ∀ z : ℂ, roundForm a a' z ≤ 0 ∨ roundForm b b' z ≤ 0 →
      roundForm p p' z < 0 ∧ roundForm q q' z < 0) :
    IsPreconnected {z : ℂ | roundForm p p' z < 0 ∧ roundForm q q' z < 0 ∧
        0 < roundForm a a' z ∧ 0 < roundForm b b' z} ∧
      eulerCharacteristic {z : ℂ | roundForm p p' z < 0 ∧ roundForm q q' z < 0 ∧
        0 < roundForm a a' z ∧ 0 < roundForm b b' z} = 0 := by
  set R := {z : ℂ | roundForm p p' z < 0 ∧ roundForm q q' z < 0 ∧
    0 < roundForm a a' z ∧ 0 < roundForm b b' z} with hR
  set T := {w : ℂ | ‖w‖ ∈ Ioo (1 : ℝ) 2} with hT
  set lo : ℂ → ℝ := fun v => max (rayLength a a' x₀ v) (rayLength b b' x₀ v) with hlo
  set hi : ℂ → ℝ := fun v => min (rayLength p p' x₀ v) (rayLength q q' x₀ v) with hhi
  have hlohi : ∀ v : ℂ, ‖v‖ = 1 → 0 < lo v ∧ lo v < hi v := by
    intro v hv
    obtain ⟨ha0, hav⟩ := rayLength_spec ha hv
    obtain ⟨hb0, hbv⟩ := rayLength_spec hb hv
    have h0 : 0 < lo v := lt_max_of_lt_left ha0
    have hmem : roundForm a a' (x₀ + lo v * v) ≤ 0 ∨ roundForm b b' (x₀ + lo v * v) ≤ 0 := by
      rcases max_choice (rayLength a a' x₀ v) (rayLength b b' x₀ v) with h | h
      · exact Or.inl ((hav _ h0.le).2.2.2 h.le)
      · exact Or.inr ((hbv _ h0.le).2.2.2 h.le)
    obtain ⟨h1, h2⟩ := hin _ hmem
    exact ⟨h0, lt_min (((rayLength_spec hp hv).2 _ h0.le).1.1 h1)
      (((rayLength_spec hq hv).2 _ h0.le).1.1 h2)⟩
  have hiff : ∀ (v : ℂ) (t : ℝ), ‖v‖ = 1 → 0 ≤ t →
      ((x₀ : ℂ) + t * v ∈ R ↔ lo v < t ∧ t < hi v) := by
    intro v t hv ht
    simp only [hR, mem_ofPred_eq, ((rayLength_spec hp hv).2 t ht).1,
      ((rayLength_spec hq hv).2 t ht).1, ((rayLength_spec ha hv).2 t ht).2.1,
      ((rayLength_spec hb hv).2 t ht).2.1, hlo, hhi, max_lt_iff, lt_min_iff]
    tauto
  have hR0 : ∀ z ∈ R, z - (x₀ : ℂ) ≠ 0 := by
    rintro z ⟨-, -, h, -⟩ e
    rw [sub_eq_zero.1 e, roundForm_eq] at h
    simp only [ofReal_re, ofReal_im] at h
    nlinarith
  have hRmem : ∀ z ∈ R, lo ((z - x₀) / (‖z - x₀‖ : ℂ)) < ‖z - x₀‖ ∧
      ‖z - x₀‖ < hi ((z - x₀) / (‖z - x₀‖ : ℂ)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := norm_mul_direction (hR0 z hz)
    refine (hiff _ _ h1 (norm_nonneg _)).1 ?_
    rw [h2, add_sub_cancel]
    exact hz
  have hT0 : ∀ w ∈ T, w ≠ 0 := fun w hw e => by
    have h := hw.1
    rw [e, norm_zero] at h
    linarith
  let F : ℂ → ℂ := fun z =>
    ((1 + (‖z - x₀‖ - lo ((z - x₀) / (‖z - x₀‖ : ℂ))) /
      (hi ((z - x₀) / (‖z - x₀‖ : ℂ)) - lo ((z - x₀) / (‖z - x₀‖ : ℂ))) : ℝ) : ℂ) *
        ((z - x₀) / (‖z - x₀‖ : ℂ))
  let G : ℂ → ℂ := fun w =>
    x₀ + ((lo (w / (‖w‖ : ℂ)) +
      (‖w‖ - 1) * (hi (w / (‖w‖ : ℂ)) - lo (w / (‖w‖ : ℂ))) : ℝ) : ℂ) * (w / (‖w‖ : ℂ))
  have hscale : ∀ (v : ℂ) (t : ℝ), ‖v‖ = 1 → 0 < t → ‖(t : ℂ) * v‖ = t := by
    intro v t hv ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le, hv, mul_one]
  have hF : ∀ z ∈ R, F z ∈ T ∧ G (F z) = z := by
    intro z hz
    obtain ⟨hv, hvz⟩ := norm_mul_direction (hR0 z hz)
    obtain ⟨h1, h2⟩ := hRmem z hz
    set v := (z - x₀) / (‖z - x₀‖ : ℂ) with hvdef
    have hd : 0 < hi v - lo v := sub_pos.2 (hlohi v hv).2
    set s := (‖z - x₀‖ - lo v) / (hi v - lo v) with hs
    have hs0 : 0 < s ∧ s < 1 := ⟨div_pos (sub_pos.2 h1) hd, (div_lt_one hd).2 (by linarith)⟩
    have e1 := hscale v (1 + s) hv (by linarith)
    refine ⟨?_, ?_⟩
    · show ‖((1 + s : ℝ) : ℂ) * v‖ ∈ Ioo (1 : ℝ) 2
      rw [e1]
      exact ⟨by linarith, by linarith⟩
    · show G (((1 + s : ℝ) : ℂ) * v) = z
      simp only [G, e1,
        mul_div_cancel_left₀ v (ofReal_ne_zero.2 (show (1 + s : ℝ) ≠ 0 by linarith))]
      rw [add_sub_cancel_left, hs, div_mul_cancel₀ _ hd.ne', add_sub_cancel, hvz, add_sub_cancel]
  have hG : ∀ w ∈ T, G w ∈ R ∧ F (G w) = w := by
    intro w hw
    obtain ⟨hv, hvw⟩ := norm_mul_direction (hT0 w hw)
    set v := w / (‖w‖ : ℂ) with hvdef
    obtain ⟨hl0, hlh⟩ := hlohi v hv
    set t := lo v + (‖w‖ - 1) * (hi v - lo v) with ht
    have ht1 : lo v < t ∧ t < hi v := by
      constructor <;> nlinarith [hw.1, hw.2, sub_pos.2 hlh]
    have e1 := hscale v t hv (hl0.trans ht1.1)
    refine ⟨(hiff v t hv (hl0.trans ht1.1).le).2 ht1, ?_⟩
    show F ((x₀ : ℂ) + t * v) = w
    simp only [F, add_sub_cancel_left, e1,
      mul_div_cancel_left₀ v (ofReal_ne_zero.2 (hl0.trans ht1.1).ne')]
    rw [ht, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hlh).ne', add_sub_cancel, hvw]
  have hloc : Continuous lo ∧ Continuous hi :=
    ⟨(continuous_rayLength _ _ _).max (continuous_rayLength _ _ _),
      (continuous_rayLength _ _ _).min (continuous_rayLength _ _ _)⟩
  have hdir : Continuous fun z : R => ((z : ℂ) - x₀) / (‖(z : ℂ) - x₀‖ : ℂ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun z =>
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hR0 _ z.2))
  have hdir' : Continuous fun w : T => (w : ℂ) / (‖(w : ℂ)‖ : ℂ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun w =>
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hT0 _ w.2))
  have hFc : Continuous fun z : R => F z := by
    refine (continuous_ofReal.comp (continuous_const.add (Continuous.div ?_ ?_ fun z => ?_))).mul
      hdir
    · exact (show Continuous fun z : R => ‖(z : ℂ) - x₀‖ by fun_prop).sub (hloc.1.comp hdir)
    · exact (hloc.2.comp hdir).sub (hloc.1.comp hdir)
    · exact (sub_pos.2 (hlohi _ (norm_mul_direction (hR0 _ z.2)).1).2).ne'
  have hGc : Continuous fun w : T => G w := by
    refine continuous_const.add ((continuous_ofReal.comp ((hloc.1.comp hdir').add ?_)).mul hdir')
    exact (show Continuous fun w : T => ‖(w : ℂ)‖ - 1 by fun_prop).mul
      ((hloc.2.comp hdir').sub (hloc.1.comp hdir'))
  let e : R ≃ₜ T :=
    { toFun := fun z => ⟨F z, (hF _ z.2).1⟩
      invFun := fun w => ⟨G w, (hG _ w.2).1⟩
      left_inv := fun z => Subtype.ext (hF _ z.2).2
      right_inv := fun w => Subtype.ext (hG _ w.2).2
      continuous_toFun := hFc.subtype_mk _
      continuous_invFun := hGc.subtype_mk _ }
  have hTc : IsPreconnected T := by
    have he : T = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * I)) ''
        (Ioo (1 : ℝ) 2 ×ˢ univ) := by
      ext w
      constructor
      · intro hw
        exact ⟨(‖w‖, arg w), ⟨hw, mem_univ _⟩, norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
        show ‖(r : ℂ) * Complex.exp (t * I)‖ ∈ Ioo (1 : ℝ) 2
        rw [norm_mul, norm_exp_ofReal_mul_I, norm_real,
          Real.norm_of_nonneg (zero_le_one.trans hr.1.le), mul_one]
        exact hr
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  refine ⟨isPreconnected_of_homeomorph e hTc, (eulerCharacteristic_eq_of_homeomorph e).trans ?_⟩
  exact (MorseCount.euler_annulus isOpen_Ioo ordConnected_Ioo
    (fun x hx => lt_trans one_pos hx.1) (x₁ := 3 / 2) ⟨by norm_num, by norm_num⟩).2

/-- **The annulus of the pants.**  The crescent inside `[l, r]` outside `[p, q]`, less the discs
with diameters `[a, a']` and `[b, b']` in it, which share a point: connected, of Euler
characteristic zero. -/
theorem euler_crescent_sdiff {p q l r a a' b b' x₀ : ℝ} (hpl : p < l) (hlq : l < q)
    (hqa : q < a) (hqb : q < b) (har : a' < r) (hbr : b' < r) (hxa : a < x₀ ∧ x₀ < a')
    (hxb : b < x₀ ∧ x₀ < b') :
    IsPreconnected {z : ℂ | roundForm l r z < 0 ∧ 0 < roundForm p q z ∧
        0 < roundForm a a' z ∧ 0 < roundForm b b' z} ∧
      eulerCharacteristic {z : ℂ | roundForm l r z < 0 ∧ 0 < roundForm p q z ∧
        0 < roundForm a a' z ∧ 0 < roundForm b b' z} = 0 := by
  set c := (p + l) / 2 with hcdef
  have hc : p < c ∧ c < l := ⟨by rw [hcdef]; linarith, by rw [hcdef]; linarith⟩
  obtain ⟨hpc, hcl⟩ := hc
  set R := {z : ℂ | roundForm l r z < 0 ∧ 0 < roundForm p q z ∧
    0 < roundForm a a' z ∧ 0 < roundForm b b' z}
  set V := {u : ℂ | roundForm (1 / (l - c)) (1 / (r - c)) u < 0 ∧
    roundForm (1 / (p - c)) (1 / (q - c)) u < 0 ∧
    0 < roundForm (1 / (a - c)) (1 / (a' - c)) u ∧ 0 < roundForm (1 / (b - c)) (1 / (b' - c)) u}
  have hl : 0 < (l - c) * (r - c) := mul_pos (by linarith) (by linarith)
  have hp : (p - c) * (q - c) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have ha : 0 < (a - c) * (a' - c) := mul_pos (by linarith) (by linarith)
  have hb : 0 < (b - c) * (b' - c) := mul_pos (by linarith) (by linarith)
  have hzero : ∀ {s t : ℝ}, 0 < (s - c) * (t - c) →
      0 < roundForm (1 / (s - c)) (1 / (t - c)) 0 := fun {s t} h => by
    simp only [roundForm, map_zero, zero_re, mul_zero, sub_zero, zero_add, div_mul_div_comm,
      one_mul]
    exact div_pos one_pos h
  have hcR : (c : ℂ) ∉ R := fun h => by
    have h1 := h.1
    rw [roundForm_eq] at h1
    simp only [ofReal_re, ofReal_im] at h1
    nlinarith
  have h0 : (0 : ℂ) ∉ V := fun h => absurd h.1 (not_lt.2 (hzero hl).le)
  obtain ⟨e⟩ := nonempty_homeomorph_inversion hcR h0 fun u hu => by
    obtain ⟨h1, -⟩ := roundForm_inversion_sign (a := l) (b := r) (c := c) hu
    obtain ⟨-, h2⟩ := roundForm_inversion_sign (a := p) (b := q) (c := c) hu
    obtain ⟨h3, -⟩ := roundForm_inversion_sign (a := a) (b := a') (c := c) hu
    obtain ⟨h4, -⟩ := roundForm_inversion_sign (a := b) (b := b') (c := c) hu
    exact and_congr (h1 hl).1 (and_congr (h2 hp) (and_congr (h3 ha).2.1 (h4 hb).2.1))
  have hin : ∀ {s t : ℝ}, q < s → t < r → s < t → ∀ u : ℂ,
      roundForm (1 / (s - c)) (1 / (t - c)) u ≤ 0 →
      roundForm (1 / (l - c)) (1 / (r - c)) u < 0 ∧
        roundForm (1 / (p - c)) (1 / (q - c)) u < 0 := by
    intro s t hs ht hst u h
    have hpos : 0 < (s - c) * (t - c) := mul_pos (by linarith) (by linarith)
    have hu : u ≠ 0 := by
      rintro rfl
      exact absurd h (not_le.2 (hzero hpos))
    have hz := ((roundForm_inversion_sign (a := s) (b := t) (c := c) hu).1 hpos).2.2.2 h
    exact ⟨((roundForm_inversion_sign hu).1 hl).1.1
        (roundForm_neg_of_nested (by linarith) hst.le ht hz),
      ((roundForm_inversion_sign hu).2 hp).1
        (roundForm_pos_of_lt (by linarith) hs hst.le hz)⟩
  have hx : (x₀ : ℝ) - c ≠ 0 := by linarith
  have hform : ∀ {s t : ℝ}, s - c ≠ 0 → t - c ≠ 0 →
      (1 / (x₀ - c) - 1 / (s - c)) * (1 / (x₀ - c) - 1 / (t - c)) =
        (s - x₀) * (t - x₀) / ((x₀ - c) ^ 2 * ((s - c) * (t - c))) := by
    intro s t hs ht
    field_simp
    ring
  have hsign : ∀ {s t : ℝ}, 0 < (s - c) * (t - c) → s < x₀ → x₀ < t →
      (1 / (x₀ - c) - 1 / (s - c)) * (1 / (x₀ - c) - 1 / (t - c)) < 0 := by
    intro s t h h1 h2
    rw [hform (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (mul_pos (pow_two_pos_of_ne_zero hx) h)
  have hsignp : (1 / (x₀ - c) - 1 / (p - c)) * (1 / (x₀ - c) - 1 / (q - c)) < 0 := by
    rw [hform (left_ne_zero_of_mul hp.ne) (right_ne_zero_of_mul hp.ne)]
    exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hx) hp)
  obtain ⟨h1, h2⟩ := euler_two_discs_sdiff (p := 1 / (l - c)) (p' := 1 / (r - c))
    (q := 1 / (p - c)) (q' := 1 / (q - c)) (a := 1 / (a - c)) (a' := 1 / (a' - c))
    (b := 1 / (b - c)) (b' := 1 / (b' - c)) (x₀ := 1 / (x₀ - c))
    (hsign hl (by linarith) (by linarith)) hsignp (hsign ha hxa.1 hxa.2) (hsign hb hxb.1 hxb.2)
    fun u hu => hu.elim (hin hqa har (hxa.1.trans hxa.2) u) (hin hqb hbr (hxb.1.trans hxb.2) u)
  exact ⟨isPreconnected_of_homeomorph e h1, (eulerCharacteristic_eq_of_homeomorph e).trans h2⟩

end FloerAnalysis.HS

end
