/-
The normal form of a saddle, mirrored and retimed, is a saddle step.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleEvent
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Region

/-!
# Saddle windows are saddle steps

The curves `w(a + c) θ = a - c + ε` of the normal form are graphs `a = A c` over the square inscribed
in the disc, so that a window in normal form, read through the reflection of the heights and at other
times, is a saddle over that square.

## Main results

* `KhRTwo.exists_isSaddleStep_of_isSaddleSlab`
-/

open Knot Set
open FloerLinks.MorseFlat
open FurtherTheorems.TangleCobordism (exists_tracksStatic)
open scoped Manifold

noncomputable section

namespace KhRTwo

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t ε r : ℝ} {w θ : ℝ → ℝ}

/-- The curves of the normal form are graphs. -/
theorem exists_graph (h : IsSaddleSlab T t ε r w θ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (2 * ε)) (c : ℝ) :
    ∃ a, (∀ b, w (b + c) * v = b - c + ε ↔ b = a) ∧ (a < 0 ↔ c + w c * v < ε) ∧
      (a = 0 ↔ c + w c * v = ε) ∧ (0 ≤ c → c ≤ r ^ 2 / 2 → a < r ^ 2 / 2) := by
  obtain ⟨L, hL, hεL, hw⟩ := h.weight_lipschitz
  have hmono : StrictMono fun b => b - w (b + c) * v := fun a b hab => by
    have h₁ := (abs_le.1 (hw (b + c) (a + c))).2
    rw [add_sub_add_right_eq_sub, abs_of_pos (sub_pos.2 hab)] at h₁
    have h₂ : (w (b + c) - w (a + c)) * v ≤ L * (b - a) * v := mul_le_mul_of_nonneg_right h₁ hv.1
    have h₃ : L * (b - a) * v ≤ L * (b - a) * (2 * ε) :=
      mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hL (sub_pos.2 hab).le)
    have h₄ : 2 * ε * L * (b - a) < 1 * (b - a) := mul_lt_mul_of_pos_right hεL (sub_pos.2 hab)
    show a - w (a + c) * v < b - w (b + c) * v
    linarith
  have hwc : Continuous w := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) hw).continuous
  have hcont : Continuous fun b => b - w (b + c) * v := by fun_prop
  have hε := h.eps_pos
  have hlow : c - ε - w (c - ε + c) * v ≤ c - ε := by
    linarith [mul_nonneg (h.weight_mem (c - ε + c)).1 hv.1]
  have hhigh : c - ε ≤ c + ε - w (c + ε + c) * v := by
    linarith [mul_le_mul (h.weight_mem (c + ε + c)).2 hv.2 hv.1 zero_le_one]
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc (a := c - ε) (b := c + ε) (by linarith)
    hcont.continuousOn ⟨hlow, hhigh⟩
  replace ha : a - w (a + c) * v = c - ε := ha
  refine ⟨a, fun b => ⟨fun hb => hmono.injective ?_, ?_⟩, ?_, ?_, fun hc hcr => ?_⟩
  · show b - w (b + c) * v = a - w (a + c) * v
    linarith
  · rintro rfl
    linarith
  · rw [← hmono.lt_iff_lt]
    show a - w (a + c) * v < 0 - w (0 + c) * v ↔ _
    rw [ha, zero_add]
    constructor <;> intro h <;> linarith
  · rw [← hmono.injective.eq_iff]
    show a - w (a + c) * v = 0 - w (0 + c) * v ↔ _
    rw [ha, zero_add]
    constructor <;> intro h <;> linarith
  · rw [← hmono.lt_iff_lt]
    show a - w (a + c) * v < r ^ 2 / 2 - w (r ^ 2 / 2 + c) * v
    rw [ha, h.weight_zero _ (by linarith)]
    linarith

/-- **The window of a saddle, mirrored and retimed, is a saddle step** over the square inscribed in
the disc. -/
theorem exists_isSaddleStep_of_isSaddleSlab {n₀ n₁ : ℕ}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀} {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {P : LinkCobordism K₀ K₁} (h : IsSaddleSlab P.toSlab t ε r w θ) {ρ : ℝ → ℝ} (hρ : StrictMono ρ)
    (hρ₀ : ρ 0 = 0) (hρ₁ : ρ 1 = 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hat : ρ a = t)
    {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (hF : ∀ x, x ∈ F.link.carrier ↔ mirrorMap x ∈ K₀.carrier)
    (hE : ∀ x z, (x, z) ∈ E.carrier ↔ (mirrorMap x, ρ z) ∈ P.carrier) :
    ∃ s, s.kind = .saddle ∧ IsSaddleStep F G E s := by
  obtain ⟨s, hk, hs⟩ := exists_tracksStatic .saddle F G
  have hr := h.radius_pos
  have hρ01 : ∀ z ∈ Icc (0 : ℝ) 1, ρ z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨hρ₀ ▸ hρ.monotone hz.1, hρ₁ ▸ hρ.monotone hz.2⟩
  set l := r / √2 with hl
  have hl0 : 0 < l := by positivity
  have hl2 : l ^ 2 = r ^ 2 / 2 := by rw [hl, div_pow, Real.sq_sqrt zero_le_two]
  have hex : ∀ q z, ∃ a : ℝ, z ∈ Icc (0 : ℝ) 1 →
      (∀ b, w (b + (l * q) ^ 2) * θ (ρ z) = b - (l * q) ^ 2 + ε ↔ b = a) ∧
      (a < 0 ↔ (l * q) ^ 2 + w ((l * q) ^ 2) * θ (ρ z) < ε) ∧
      (a = 0 ↔ (l * q) ^ 2 + w ((l * q) ^ 2) * θ (ρ z) = ε) ∧
      ((l * q) ^ 2 ≤ r ^ 2 / 2 → a < r ^ 2 / 2) := fun q z => by
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · obtain ⟨a, h₁, h₂, h₃, h₄⟩ := exists_graph h (h.level_mem _ (hρ01 z hz)).1 ((l * q) ^ 2)
      exact ⟨a, fun _ => ⟨h₁, h₂, h₃, h₄ (sq_nonneg _)⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose A hA using hex
  let e := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) l hl0.ne').toAffineEquiv
  have he : ∀ z i, e z i = l * z i := fun z i => rfl
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ e '' unitSquare ↔ |y 0| ≤ l ∧ |y 1| ≤ l := by
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image, he, he, abs_mul, abs_mul, abs_of_pos hl0]
    exact (and_congr (mul_le_iff_le_one_right hl0) (mul_le_iff_le_one_right hl0)).symm
  have hlev : ∀ x z, z ∈ Icc (0 : ℝ) 1 →
      ((x, z) ∈ E.carrier ↔ (mirrorMap x, ρ z) ∈ P.toSlab.carrier) := fun x z hz => by
    rw [hE, mem_carrier_toSlab_iff P (hρ01 z hz)]
  have hsq : ∀ q ∈ Icc (-1 : ℝ) 1, (l * q) ^ 2 ≤ r ^ 2 / 2 := fun q hq => by
    rw [mul_pow, hl2]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [hq.1, hq.2])
  have hw : ∀ {c : ℝ}, 0 ≤ c → w c = 1 ∨ ε < c := fun {c} hc =>
    (le_or_gt c (r ^ 2 / 4)).imp (h.weight_one c hc) fun hlt => by linarith [h.eps_le, h.eps_pos]
  refine ⟨s, hk, e, 0, a, fun q z => A q z / l ^ 2, ha.1, ha.2, fun z hz x hx => ?_,
    fun z hz x hx => ?_, fun z hz q hq => ?_, .inr fun z hz => ⟨fun hza => ?_, fun hza => ?_⟩, hs⟩
  · have hx' : r ^ 2 / 2 ≤ mirrorMap x 0 ^ 2 + mirrorMap x 1 ^ 2 := by
      have h₁ : ¬(|x 0| ≤ l ∧ |x 1| ≤ l) := fun h => hx ((hmem _).2 h)
      show _ ≤ x 0 ^ 2 + x 1 ^ 2
      rw [not_and_or, not_le, not_le] at h₁
      rw [← hl2]
      rcases h₁ with h₁ | h₁
      · linarith [sq_lt_sq' (by linarith [abs_nonneg (x 0)]) h₁, sq_abs (x 0), sq_nonneg (x 1)]
      · linarith [sq_lt_sq' (by linarith [abs_nonneg (x 1)]) h₁, sq_abs (x 1), sq_nonneg (x 0)]
    rw [hlev x z hz, h.rest _ (hρ01 z hz) _ hx', hF, ← Link.image_toPeriodOne,
      ← P.toSlab.slice_zero.1]
    rfl
  · obtain ⟨h₀, h₁⟩ := (hmem _).1 hx
    have hx' : mirrorMap x 0 ^ 2 + mirrorMap x 1 ^ 2 ≤ r ^ 2 := by
      show x 0 ^ 2 + x 1 ^ 2 ≤ _
      have e₀ : x 0 ^ 2 ≤ l ^ 2 := sq_le_sq' (neg_le_of_abs_le h₀) (le_of_abs_le h₀)
      have e₁ : x 1 ^ 2 ≤ l ^ 2 := sq_le_sq' (neg_le_of_abs_le h₁) (le_of_abs_le h₁)
      linarith
    rw [hlev x z hz, h.shape _ (hρ01 z hz) _ hx']
    show -x 2 = 0 ∧ w (x 0 ^ 2 + x 1 ^ 2) * θ (ρ z) = x 0 ^ 2 - x 1 ^ 2 + ε ↔ _
    obtain ⟨y, hy⟩ := e.surjective (Diagram.vertProj x)
    have hy₀ : x 0 = l * y 0 := (congrArg (· 0) hy).symm
    have hy₁ : x 1 = l * y 1 := (congrArg (· 1) hy).symm
    rw [neg_eq_zero, hy₁, (hA (y 1) z hz).1]
    refine and_congr_right fun _ => ⟨fun h => ⟨y, hy, ?_⟩, ?_⟩
    · rw [eq_div_iff (by positivity), ← h, hy₀]
      ring
    · rintro ⟨y', hy', h⟩
      obtain rfl := e.injective (hy'.trans hy.symm)
      rw [eq_div_iff (by positivity)] at h
      rw [← h, hy₀]
      ring
  · rw [div_lt_one (by positivity), hl2]
    exact (hA q z hz).2.2.2 (hsq q hq)
  · obtain ⟨⟨hv, -⟩, hlt, -⟩ := h.level_mem _ (hρ01 z hz)
    have hv' := hlt (hat ▸ hρ hza)
    set σ := √(ε - θ (ρ z)) with hσ
    have hσ2 : σ ^ 2 = ε - θ (ρ z) := Real.sq_sqrt (by linarith)
    have hσl : σ < l := (Real.sqrt_lt' hl0).2 (by linarith [h.eps_le])
    have hσ0 : 0 < σ := Real.sqrt_pos.2 (by linarith)
    refine ⟨-σ / l, σ / l, ?_, ?_, (div_lt_one hl0).2 hσl, fun q _ => ⟨?_, ?_⟩⟩
    · rw [lt_div_iff₀ hl0]
      linarith
    · exact div_lt_div_of_pos_right (by linarith) hl0
    · rw [div_lt_iff₀ (by positivity), zero_mul, (hA q z hz).2.1, div_lt_iff₀ hl0, lt_div_iff₀ hl0,
        mul_comm q, hσ, ← Real.sq_lt]
      rcases hw (sq_nonneg (l * q)) with h₂ | h₂
      · rw [h₂, one_mul, lt_sub_iff_add_lt]
      · have := mul_nonneg (h.weight_mem ((l * q) ^ 2)).1 hv
        constructor <;> intro h <;> linarith
    · rw [div_eq_zero_iff, or_iff_left (by positivity), (hA q z hz).2.2.1, eq_div_iff hl0.ne',
        eq_div_iff hl0.ne', mul_comm q, or_comm, ← sq_eq_sq_iff_eq_or_eq_neg, hσ2]
      rcases hw (sq_nonneg (l * q)) with h₂ | h₂
      · rw [h₂, one_mul, eq_sub_iff_add_eq]
      · have := mul_nonneg (h.weight_mem ((l * q) ^ 2)).1 hv
        constructor <;> intro h <;> linarith
  · obtain ⟨⟨hv, -⟩, -, hgt⟩ := h.level_mem _ (hρ01 z hz)
    have hv' := hgt (hat ▸ hρ hza)
    intro q _
    refine div_pos (lt_of_not_ge fun h₀ => ?_) (by positivity)
    have h₁ := h₀.lt_or_eq
    rw [(hA q z hz).2.1, (hA q z hz).2.2.1] at h₁
    rcases hw (sq_nonneg (l * q)) with h₂ | h₂
    · rw [h₂] at h₁
      rcases h₁ with h₁ | h₁ <;> linarith [sq_nonneg (l * q)]
    · have := mul_nonneg (h.weight_mem ((l * q) ^ 2)).1 hv
      rcases h₁ with h₁ | h₁ <;> linarith

end KhRTwo

end
