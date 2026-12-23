/-
The Conley–Zehnder index of a path of plane linear maps in another frame.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers

/-!
# The Conley–Zehnder index in another frame

The linearised flow along a closed orbit is a path of plane linear maps.  Its Conley–Zehnder index
does not depend on the point where the orbit starts, and it falls by twice the number of turns of a
new frame in the old one.

## Main result

* `EmbeddedContact.conleyZehnderIndex_eq_sub`
-/

open Complex EmbeddedContact.Ends Manifold3 Set
open scoped Pointwise

noncomputable section

namespace EmbeddedContact

section IntegralParts

variable {s s' : Set ℝ} {m : ℤ}

/-- The integral part of an infimum depends only on the integral parts of the members. -/
theorem floor_sInf_eq_sub (hs : s.Nonempty) (hb : BddBelow s)
    (h : ∀ x ∈ s, ∃ y ∈ s', ⌊y⌋ = ⌊x⌋ - m) (h' : ∀ y ∈ s', ∃ x ∈ s, ⌊y⌋ = ⌊x⌋ - m) :
    ⌊sInf s'⌋ = ⌊sInf s⌋ - m := by
  have hs' : s'.Nonempty := let ⟨x, hx⟩ := hs; let ⟨y, hy, _⟩ := h x hx; ⟨y, hy⟩
  have h₁ : ∀ y ∈ s', ((⌊sInf s⌋ - m : ℤ) : ℝ) ≤ y := fun y hy => by
    obtain ⟨x, hx, e⟩ := h' y hy
    rw [← Int.le_floor, e]
    exact sub_le_sub_right (Int.floor_le_floor (csInf_le hb hx)) m
  refine Int.floor_eq_iff.2 ⟨le_csInf hs' h₁, lt_of_not_ge fun h₂ => ?_⟩
  have h₃ := le_csInf hs (a := ((⌊sInf s⌋ + 1 : ℤ) : ℝ)) fun x hx => by
    obtain ⟨y, hy, e⟩ := h x hx
    have h₄ := h₂.trans (csInf_le ⟨_, h₁⟩ hy)
    rw [← Int.cast_one, ← Int.cast_add, ← Int.le_floor, e] at h₄
    exact Int.le_floor.1 (by lia)
  push_cast at h₃
  linarith [Int.lt_floor_add_one (sInf s)]

theorem ceil_sSup_eq_sub (hs : s.Nonempty) (hb : BddAbove s)
    (h : ∀ x ∈ s, ∃ y ∈ s', ⌈y⌉ = ⌈x⌉ - m) (h' : ∀ y ∈ s', ∃ x ∈ s, ⌈y⌉ = ⌈x⌉ - m) :
    ⌈sSup s'⌉ = ⌈sSup s⌉ - m := by
  have h₁ := floor_sInf_eq_sub (s := -s) (s' := -s') (m := -m) hs.neg hb.neg
    (fun x hx => by
      obtain ⟨y, hy, e⟩ := h _ hx
      refine ⟨-y, neg_mem_neg.2 hy, ?_⟩
      rw [Int.floor_neg, e, Int.ceil_neg]
      ring)
    fun y hy => by
      obtain ⟨x, hx, e⟩ := h' _ hy
      refine ⟨-x, neg_mem_neg.2 hx, ?_⟩
      rw [Int.ceil_neg] at e
      rw [Int.floor_neg]
      lia
  rw [Real.sInf_def, Real.sInf_def, neg_neg, neg_neg, Int.floor_neg, Int.floor_neg] at h₁
  lia

end IntegralParts

variable {Φ Φ' : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {v w : ℂ} {θ η : ℝ → ℝ}

/-- The arguments of the images of two vectors keep their order. -/
theorem argument_le_argument (hi : ∀ t, Function.Injective (Φ t)) (hθ : Continuous θ)
    (hη : Continuous η) (hv : ∀ t, ∃ r : ℝ, 0 < r ∧ Φ t v = r * exp (θ t * I))
    (hw : ∀ t, ∃ r : ℝ, 0 < r ∧ Φ t w = r * exp (η t * I)) {a b : ℝ} (h : θ a ≤ η a) :
    θ b ≤ η b := by
  by_contra! hb
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (f := fun t => η t - θ t) (a := a) (b := b)
    (by fun_prop) (mem_uIcc.2 (.inr ⟨(sub_neg.2 hb).le, sub_nonneg.2 h⟩))
  simp only [sub_eq_zero] at ht
  obtain ⟨r, hr, hr'⟩ := hv t
  obtain ⟨s, hs, hs'⟩ := hw t
  have h₁ : w = (s / r) • v := hi t (by
    rw [map_smul, hs', hr', ht, real_smul, ofReal_div]
    have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    field_simp)
  have h₂ := FloerAnalysis.CR.sub_eq_sub_of_real_mul hη hθ (fun t => ?_) b t
  · linarith
  · obtain ⟨r', hr₁, hr₂⟩ := hv t
    obtain ⟨s', hs₁, hs₂⟩ := hw t
    refine ⟨s / r * r' / s', mul_left_cancel₀ (ofReal_ne_zero.2 hs₁.ne') ?_⟩
    rw [← hs₂, h₁, map_smul, hr₂, real_smul]
    have : (s' : ℂ) ≠ 0 := ofReal_ne_zero.2 hs₁.ne'
    push_cast
    field_simp

/-- The integral parts of the turns over a period do not depend on the start. -/
theorem floor_turns_eq (hi : ∀ t, Function.Injective (Φ t)) (hT : ∀ t v, Φ (t + T) v = Φ t (Φ T v))
    (hθ : Continuous θ) (hv : ∀ t, ∃ r : ℝ, 0 < r ∧ Φ t v = r * exp (θ t * I)) (a b : ℝ) :
    ⌊(θ (a + T) - θ a) / (2 * Real.pi)⌋ = ⌊(θ (b + T) - θ b) / (2 * Real.pi)⌋ ∧
      ⌈(θ (a + T) - θ a) / (2 * Real.pi)⌉ = ⌈(θ (b + T) - θ b) / (2 * Real.pi)⌉ := by
  have h₁ (n : ℤ) (t : ℝ) : ∃ r : ℝ, 0 < r ∧
      Φ t v = r * exp ((θ t + 2 * Real.pi * n : ℝ) * I) := by
    obtain ⟨r, hr, e⟩ := hv t
    have h : ((θ t + 2 * Real.pi * n : ℝ) : ℂ) * I = θ t * I + n * (2 * Real.pi * I) := by
      push_cast
      ring
    exact ⟨r, hr, by rw [e, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]⟩
  have h₂ (t : ℝ) : ∃ r : ℝ, 0 < r ∧ Φ t (Φ T v) = r * exp (θ (t + T) * I) := hT t v ▸ hv _
  have h₃ (a b : ℝ) :
      ⌊(θ (a + T) - θ a) / (2 * Real.pi)⌋ ≤ ⌊(θ (b + T) - θ b) / (2 * Real.pi)⌋ := by
    have h := Int.floor_le ((θ (a + T) - θ a) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at h
    rw [Int.le_floor, le_div_iff₀ Real.two_pi_pos]
    linarith [argument_le_argument hi (b := b) (by fun_prop) (by fun_prop) (h₁ _) h₂
      (show θ a + 2 * Real.pi * ⌊(θ (a + T) - θ a) / (2 * Real.pi)⌋ ≤ θ (a + T) by linarith)]
  have h₄ (a b : ℝ) :
      ⌈(θ (a + T) - θ a) / (2 * Real.pi)⌉ ≤ ⌈(θ (b + T) - θ b) / (2 * Real.pi)⌉ := by
    have h := Int.le_ceil ((θ (b + T) - θ b) / (2 * Real.pi))
    rw [div_le_iff₀ Real.two_pi_pos] at h
    rw [Int.ceil_le, div_le_iff₀ Real.two_pi_pos]
    linarith [argument_le_argument hi (b := a) (by fun_prop) (by fun_prop) h₂ (h₁ _)
      (show θ (b + T) ≤ θ b + 2 * Real.pi * ⌈(θ (b + T) - θ b) / (2 * Real.pi)⌉ by linarith)]
  exact ⟨(h₃ a b).antisymm (h₃ b a), (h₄ a b).antisymm (h₄ b a)⟩

/-- **The Conley–Zehnder index in another frame.**  The path `Φ'` is `Φ` from the time `s` on, in a
frame that turns `m` times in the old one. -/
theorem conleyZehnderIndex_eq_sub (hc : Continuous Φ) (hi : ∀ t, Function.Injective (Φ t))
    (hT : 0 ≤ T) (hTΦ : ∀ t v, Φ (t + T) v = Φ t (Φ T v)) {q : ℝ → ℂ} {m : ℤ}
    (hq : HasWinding q T m) {s : ℝ} {P : ℂ →L[ℝ] ℂ}
    (h : ∀ t v, q t * Φ' t (P v) = Φ (t + s) v) :
    conleyZehnderIndex Φ' T = conleyZehnderIndex Φ T - 2 * m := by
  obtain ⟨hq0, φ, hφ, hq, hm⟩ := hq
  have hP0 {v : ℂ} (hv : v ≠ 0) : P v ≠ 0 := fun h₀ => hv (hi (0 + s) (by
    rw [← h, h₀, map_zero, map_zero, mul_zero]))
  have hP : Function.Surjective P := LinearMap.surjective_of_injective
    (f := P.toLinearMap) ((injective_iff_map_eq_zero _).2 fun v hv => not_not.1 fun h => hP0 h hv)
  have key {v : ℂ} (hv : v ≠ 0) {c c' : ℝ} (hc₀ : 0 < c) (hc₀' : 0 < c') :
      ⌊turns Φ' T (c' • P v)⌋ = ⌊turns Φ T (c • v)⌋ - m ∧
        ⌈turns Φ' T (c' • P v)⌉ = ⌈turns Φ T (c • v)⌉ - m := by
    have h0 (t : ℝ) : Φ t v ≠ 0 := fun h => hv (hi t (h.trans (map_zero _).symm))
    obtain ⟨θ, hθ, hθv⟩ := FloerAnalysis.CR.exists_argument (hc.clm_apply continuous_const) h0
    have hθv (t : ℝ) : ∃ r : ℝ, 0 < r ∧ Φ t v = r * exp (θ t * I) :=
      ⟨_, norm_pos_iff.2 (h0 t), hθv t⟩
    have h₁ : turns Φ T (c • v) = (θ T - θ 0) / (2 * Real.pi) :=
      turns_eq hT hθ.continuousOn fun t _ => by
        obtain ⟨r, hr, e⟩ := hθv t
        exact ⟨c * r, mul_pos hc₀ hr, by rw [map_smul, e, real_smul]; push_cast; ring⟩
    have h₂ : turns Φ' T (c' • P v) = (θ (s + T) - θ s) / (2 * Real.pi) - m := by
      rw [turns_eq (φ := fun t => θ (t + s) - 2 * Real.pi * φ t) hT (by fun_prop) fun t _ => ?_]
      · rw [← hm, zero_add, add_comm T s]
        field_simp
        ring
      obtain ⟨r, hr, e⟩ := hθv (t + s)
      have hqn : 0 < ‖q t‖ := norm_pos_iff.2 (hq0 t)
      refine ⟨c' * (r / ‖q t‖), by positivity, mul_left_cancel₀ (hq0 t) ?_⟩
      have h₃ : exp ((θ (t + s) - 2 * Real.pi * φ t : ℝ) * I) * exp (2 * Real.pi * φ t * I) =
          exp (θ (t + s) * I) := by
        rw [← exp_add]
        push_cast
        ring_nf
      have h₄ : exp (2 * Real.pi * φ t * I) = q t / ‖q t‖ := by
        rw [eq_div_iff (ofReal_ne_zero.2 hqn.ne'), mul_comm]
        exact (hq t).symm
      rw [map_smul, real_smul, mul_left_comm, h, e, ← h₃, h₄]
      push_cast
      ring
    have h₃ := floor_turns_eq hi hTΦ hθ hθv s 0
    rw [zero_add] at h₃
    rw [h₁, h₂, Int.floor_sub_intCast, Int.ceil_sub_intCast, h₃.1, h₃.2]
    exact ⟨rfl, rfl⟩
  have hne : (turns Φ T '' Metric.sphere 0 1).Nonempty :=
    ⟨_, mem_image_of_mem _ (by simp : (1 : ℂ) ∈ _)⟩
  have hnear (x : ℝ) (hx : x ∈ turns Φ T '' Metric.sphere 0 1) : |x - turns Φ T 1| < 1 / 2 := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact abs_turns_sub_turns_lt hT hc.continuousOn (fun t _ => hi t)
      (Metric.ne_of_mem_sphere hv one_ne_zero) one_ne_zero
  have hS (v : ℂ) (hv : v ∈ Metric.sphere (0 : ℂ) 1) :
      ∃ w ∈ Metric.sphere (0 : ℂ) 1, ⌊turns Φ' T w⌋ = ⌊turns Φ T v⌋ - m ∧
        ⌈turns Φ' T w⌉ = ⌈turns Φ T v⌉ - m := by
    have hv0 := Metric.ne_of_mem_sphere hv one_ne_zero
    refine ⟨(‖P v‖⁻¹ : ℝ) • P v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hP0 hv0)), ?_⟩
    simpa using key hv0 one_pos (inv_pos.2 (norm_pos_iff.2 (hP0 hv0)))
  have hS' (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
      ∃ v ∈ Metric.sphere (0 : ℂ) 1, ⌊turns Φ' T w⌋ = ⌊turns Φ T v⌋ - m ∧
        ⌈turns Φ' T w⌉ = ⌈turns Φ T v⌉ - m := by
    obtain ⟨v, rfl⟩ := hP w
    have hv0 : v ≠ 0 := fun h => Metric.ne_of_mem_sphere hw one_ne_zero (by rw [h, map_zero])
    refine ⟨(‖v‖⁻¹ : ℝ) • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv0), ?_⟩
    simpa using key hv0 (inv_pos.2 (norm_pos_iff.2 hv0)) one_pos
  rw [conleyZehnderIndex, conleyZehnderIndex,
    floor_sInf_eq_sub hne ⟨turns Φ T 1 - 1 / 2, fun x hx => by linarith [(abs_lt.1 (hnear x hx)).1]⟩
      (forall_mem_image.2 fun v hv => let ⟨w, hw, e, _⟩ := hS v hv; ⟨_, mem_image_of_mem _ hw, e⟩)
      (forall_mem_image.2 fun w hw => let ⟨v, hv, e, _⟩ := hS' w hw; ⟨_, mem_image_of_mem _ hv, e⟩),
    ceil_sSup_eq_sub hne ⟨turns Φ T 1 + 1 / 2, fun x hx => by linarith [(abs_lt.1 (hnear x hx)).2]⟩
      (forall_mem_image.2 fun v hv => let ⟨w, hw, _, e⟩ := hS v hv; ⟨_, mem_image_of_mem _ hw, e⟩)
      (forall_mem_image.2 fun w hw => let ⟨v, hv, _, e⟩ := hS' w hw; ⟨_, mem_image_of_mem _ hv, e⟩)]
  ring

end EmbeddedContact
