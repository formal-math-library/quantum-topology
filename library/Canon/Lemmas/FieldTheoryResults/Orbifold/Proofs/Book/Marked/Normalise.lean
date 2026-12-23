/-
Moving the points at the first page to slots, with a block of slots at rest.
-/
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The configuration at the first page

The points of a loop of configurations at the angle `0` may be moved along segments by a homotopy
supported near that angle.  So, if some of them are the centres of a rectangle with holes and the
others lie outside the rectangle, they are moved to consecutive slots with the rectangle at rest:
the points over or under the rectangle are first pulled towards the axis, then all go down to the
height `0`.

## Main results

* `FieldTheoryResults.Orbifold.exists_restHomotopic_start`: moving the points at the angle `0`.
* `FieldTheoryResults.Orbifold.exists_restHomotopic_slots`: moving them to slots.
-/

open Set Function
open Braid
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {A : Type*} {S : Set (ℝ × ℝ)} {π : Equiv.Perm A} {r z : A → ℝ → ℝ}

/-- The points at the angle `0` are moved along segments on which their order pattern persists
and which miss `S`, to any points at positive distance from the axis. -/
theorem exists_restHomotopic_start (hc : IsConfLoop π r z) (x y : A → ℝ) (hx : ∀ a, 0 < x a)
    (hp : ∀ a b, a ≠ b → 0 < (r a 0 - r b 0) * (x a - x b) ∨
      0 < (z a 0 - z b 0) * (y a - y b))
    (hS : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ((1 - u) * r a 0 + u * x a, (1 - u) * z a 0 + u * y a) ∉ S) :
    ∃ r' z' : A → ℝ → ℝ, RestHomotopic S π r z r' z' ∧ ∀ a, r' a 0 = x a ∧ z' a 0 = y a := by
  have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  -- first rest near the angle `0`
  have hφs : ContDiff ℝ ∞ fun θ : ℝ => 2 * Real.pi * step 2 4 θ :=
    contDiff_const.mul (contDiff_step 2 4)
  have hφ0 : ∀ θ : ℝ, θ ≤ 2 → 2 * Real.pi * step 2 4 θ = 0 := fun θ hθ => by
    rw [step_of_le (by norm_num) hθ, mul_zero]
  have hφ1 : ∀ θ : ℝ, 4 ≤ θ → 2 * Real.pi * step 2 4 θ = 2 * Real.pi := fun θ hθ => by
    rw [step_of_ge (by norm_num) hθ, mul_one]
  obtain ⟨Φ, hΦ, hΦp, hΦe⟩ := exists_reparam_extension hφs (fun θ hθ => hφ0 θ (by linarith))
    (fun θ hθ => hφ1 θ (by linarith))
  have hΦ0 : Φ 0 = 0 := by rw [hΦe 0 ⟨le_rfl, by positivity⟩, hφ0 0 (by norm_num)]
  let g : (A → ℝ → ℝ) → (A → ℝ) → A → ℝ → ℝ := fun f d a θ =>
    f a (2 * Real.pi * step 2 4 θ) + (1 - step 0 1 θ) * (d a - f a 0) +
      step 5 6 θ * (d (π a) - f (π a) 0)
  have hg : ∀ (f : A → ℝ → ℝ) (d : A → ℝ), (∀ a, ContDiff ℝ ∞ (f a)) →
      (∀ a θ, f a (θ + 2 * Real.pi) = f (π a) θ) →
      (∀ a, ContDiff ℝ ∞ (monodromyExtend π (g f d) a)) ∧
        ∀ a, monodromyExtend π (g f d) a 0 = d a := fun f d hf hsh => by
    have h0 : ∀ a, ∀ θ ≤ 0, g f d a θ = d a := fun a θ hθ => by
      simp only [g]
      rw [hφ0 θ (by linarith), step_of_le one_pos hθ, step_of_le (by norm_num) (by linarith)]
      ring
    refine ⟨contDiff_monodromyExtend (fun a => (((hf a).comp hφs).add
      ((contDiff_const.sub (contDiff_step 0 1)).mul contDiff_const)).add
        ((contDiff_step 5 6).mul contDiff_const)) d h0 (fun a θ hθ => ?_), fun a => ?_⟩
    · simp only [g]
      rw [hφ1 θ (by linarith), step_of_ge one_pos (by linarith),
        step_of_ge (by norm_num) (by linarith), ← hsh a 0, zero_add]
      ring
    · rw [monodromyExtend_of_mem_Ico _ _ _ ⟨le_rfl, by positivity⟩, h0 a 0 le_rfl]
  obtain ⟨hr', hr0⟩ := hg r x hc.contDiff_r hc.shift_r
  obtain ⟨hz', hz0⟩ := hg z y hc.contDiff_z hc.shift_z
  have hc₀ : IsConfLoop π (fun a θ => r a (Φ θ)) (fun a θ => z a (Φ θ)) :=
    hc.comp_reparam hΦ hΦp
  have hpos : ∀ a θ, 0 < monodromyExtend π (g r x) a θ := fun a θ => by
    refine forall_of_forall_Ico_single (π := π) (P := fun a θ => 0 < monodromyExtend π (g r x) a θ)
      (fun a θ => by simp only [monodromyExtend_add_two_pi]) (fun θ hθ a => ?_) θ a
    rw [monodromyExtend_of_mem_Ico _ _ _ hθ]
    simp only [g]
    rcases le_or_gt θ 2 with h2 | h2
    · rw [hφ0 θ h2, step_of_le (by norm_num) (show θ ≤ 5 by linarith)]
      rcases eq_or_lt_of_le (step_le_one 0 1 θ) with h | h
      · rw [h]; nlinarith [hc.pos a 0]
      · nlinarith [mul_pos (sub_pos.2 h) (hx a), mul_nonneg (step_nonneg 0 1 θ) (hc.pos a 0).le]
    · rw [step_of_ge one_pos (show 1 ≤ θ by linarith)]
      rcases le_or_gt θ 5 with h5 | h5
      · rw [step_of_le (by norm_num) h5]
        nlinarith [hc.pos a (2 * Real.pi * step 2 4 θ)]
      · rw [hφ1 θ (by linarith), ← zero_add (2 * Real.pi), hc.shift_r]
        rcases eq_or_lt_of_le (step_le_one 5 6 θ) with h | h
        · rw [h]; nlinarith [hx (π a)]
        · nlinarith [mul_pos (sub_pos.2 h) (hc.pos (π a) 0),
            mul_nonneg (step_nonneg 5 6 θ) (hx (π a)).le]
  have hpat : ∀ θ a b, a ≠ b →
      0 < (r a (Φ θ) - r b (Φ θ)) *
          (monodromyExtend π (g r x) a θ - monodromyExtend π (g r x) b θ) ∨
        0 < (z a (Φ θ) - z b (Φ θ)) *
          (monodromyExtend π (g z y) a θ - monodromyExtend π (g z y) b θ) := by
    intro θ a b hab
    refine forall_of_forall_Ico (π := π) (P := fun a b θ =>
      0 < (r a (Φ θ) - r b (Φ θ)) *
          (monodromyExtend π (g r x) a θ - monodromyExtend π (g r x) b θ) ∨
        0 < (z a (Φ θ) - z b (Φ θ)) *
          (monodromyExtend π (g z y) a θ - monodromyExtend π (g z y) b θ))
      (fun a b θ => by simp only [monodromyExtend_add_two_pi, hΦp, hc.shift_r, hc.shift_z])
      (fun θ hθ a b hab => ?_) θ a b hab
    simp only [monodromyExtend_of_mem_Ico _ _ _ hθ, hΦe θ hθ, g]
    have key : ∀ {X Y t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < X * Y → 0 < X * ((1 - t) * X + t * Y) :=
      fun {X Y t} h0 h1 hXY => by
        rcases eq_or_lt_of_le h0 with rfl | h0'
        · simpa using mul_self_pos.2 (left_ne_zero_of_mul hXY.ne')
        · nlinarith [mul_pos h0' hXY, mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg X)]
    rcases le_or_gt θ 2 with h2 | h2
    · rw [hφ0 θ h2, step_of_le (by norm_num) (show θ ≤ 5 by linarith)]
      have ht := sub_nonneg.2 (step_le_one 0 1 θ)
      have ht' : 1 - step 0 1 θ ≤ 1 := by linarith [step_nonneg 0 1 θ]
      rcases hp a b hab with h | h
      · exact Or.inl ((key ht ht' h).trans_eq (by ring))
      · exact Or.inr ((key ht ht' h).trans_eq (by ring))
    · rw [step_of_ge one_pos (show 1 ≤ θ by linarith)]
      rcases le_or_gt θ 5 with h5 | h5
      · rw [step_of_le (by norm_num) h5]
        rcases hc.ne_or_ne (2 * Real.pi * step 2 4 θ) hab with h | h
        · exact Or.inl ((mul_self_pos.2 (sub_ne_zero.2 h)).trans_eq (by ring))
        · exact Or.inr ((mul_self_pos.2 (sub_ne_zero.2 h)).trans_eq (by ring))
      · rw [hφ1 θ (by linarith), ← zero_add (2 * Real.pi)]
        simp only [hc.shift_r, hc.shift_z]
        rcases hp (π a) (π b) (π.injective.ne hab) with h | h
        · exact Or.inl ((key (step_nonneg 5 6 θ) (step_le_one 5 6 θ) h).trans_eq (by ring))
        · exact Or.inr ((key (step_nonneg 5 6 θ) (step_le_one 5 6 θ) h).trans_eq (by ring))
  have hc₁ : IsConfLoop π (monodromyExtend π (g r x)) (monodromyExtend π (g z y)) :=
    IsConfLoop.of_pattern hc₀ hr' hz' hpos (monodromyExtend_add_two_pi π _)
      (monodromyExtend_add_two_pi π _) hpat
  have hS0 : ∀ a, (r a 0, z a 0) ∉ S := fun a => by
    simpa using hS a 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨_, _, (RestHomotopic.comp_reparam hc hS0 hΦ hΦp hΦ0).trans
    (RestHomotopic.of_pattern hc₀ hc₁ hpat fun a u hu => ?_), fun a => ⟨hr0 a, hz0 a⟩⟩
  simpa only [hΦ0, hr0, hz0] using hS a u hu

/-- **The points at the angle `0` to slots.**  Let the strands `σ i` be at the centres of the unit
intervals of `[hi - g, hi]` at the height `0`, the others out of the closed rectangle over this
interval of height `1`, and let `S` lie in this rectangle and miss the centres.  A homotopy out
of `S` puts the strands into slots of consecutive radii, moved by a translation `T ≥ 0`, with the
`σ i` in the slots `a, …, a + g - 1`; there is at least one such strand. -/
theorem exists_restHomotopic_slots [Finite A] {N g : ℕ} (ι : A ≃ Fin N) (hc : IsConfLoop π r z)
    (σ : Fin g → A) (hg : 0 < g) {hi : ℝ} (hgN : (N : ℝ) + g ≤ hi)
    (hσ : ∀ i : Fin g, r (σ i) 0 = hi - 1 / 2 - i.val ∧ z (σ i) 0 = 0)
    (hout : ∀ a, a ∉ range σ → (r a 0, z a 0) ∉ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hS : S ⊆ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hσS : ∀ i : Fin g, (hi - 1 / 2 - i.val, (0 : ℝ)) ∉ S) :
    ∃ (e : A ≃ Fin N) (a : ℕ) (T : ℝ) (r' z' : A → ℝ → ℝ),
      0 ≤ T ∧ a + g ≤ N ∧ hi = T + N - a + 1 / 2 ∧
        (∀ i, (e (σ i) : ℕ) = a + i) ∧ RestHomotopic S π r z r' z' ∧
          ∀ b, r' b 0 = T + N - (e b : ℕ) ∧ z' b 0 = 0 := by
  classical
  have hσinj : Injective σ := fun i j h => by
    have := (hσ i).1
    rw [h, (hσ j).1] at this
    exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = j.val))
  obtain ⟨δ, hδ, hsep⟩ := hc.exists_separation
  -- (1) distinct radii off the rectangle, by a small move
  let c : A → ℝ := fun a => if a ∈ range σ then 0 else (ι a : ℕ) + 1
  have hcN : ∀ a, 0 ≤ c a ∧ c a ≤ N := fun a => by
    simp only [c]
    split_ifs
    · exact ⟨le_rfl, Nat.cast_nonneg N⟩
    · exact ⟨by positivity, by exact_mod_cast (ι a).isLt⟩
  have hfar : ∀ a, a ∉ range σ → ∃ d > 0, ∀ x, |x - r a 0| < d →
      (x, z a 0) ∉ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := fun a ha => by
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1
      ((isClosed_Icc (a := hi - (g : ℝ)) (b := hi)).prod
        (isClosed_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).isOpen_compl _ (hout a ha)
    exact ⟨d, hd, fun x hx => hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt hx hd)⟩
  choose d hd hdout using hfar
  obtain ⟨d₀, hd₀, hd₀le⟩ := exists_pos_le_of_finite
    (fun a => if ha : a ∈ range σ then 1 else d a ha) fun a => by
      split_ifs with ha
      exacts [one_pos, hd a ha]
  obtain ⟨m, hm, hmle⟩ := hc.exists_pos_le
  set B : Set ℝ := range fun p : A × A => (r p.1 0 - r p.2 0) / (c p.2 - c p.1) with hBdef
  obtain ⟨τ, hτ, hτB⟩ := ((Ioo_infinite (div_pos (lt_min (half_pos hδ) (lt_min hd₀ (half_pos hm)))
    (Nat.cast_add_one_pos N : (0 : ℝ) < N + 1))).sdiff (finite_range _ : B.Finite)).nonempty
  have hτc : ∀ a, |τ * c a| < min (δ / 2) (min d₀ (m / 2)) := fun a => by
    rw [abs_mul, abs_of_pos hτ.1, abs_of_nonneg (hcN a).1]
    calc τ * c a ≤ τ * (N + 1) := mul_le_mul_of_nonneg_left (by linarith [(hcN a).2]) hτ.1.le
      _ < _ := (lt_div_iff₀ (Nat.cast_add_one_pos N)).1 hτ.2
  simp only [lt_min_iff] at hτc
  let x₁ : A → ℝ := fun a => r a 0 + τ * c a
  have hx₁ : ∀ a, m / 2 < x₁ a := fun a => by
    linarith [hmle a 0, (abs_lt.1 (hτc a).2.2).1]
  have hx₁σ : ∀ i, x₁ (σ i) = hi - 1 / 2 - i.val := fun i => by simp [x₁, c, hσ i]
  have hx₁out : ∀ a, a ∉ range σ → ∀ u ∈ Icc (0 : ℝ) 1,
      ((1 - u) * r a 0 + u * x₁ a, z a 0) ∉ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro a ha u hu
    refine hdout a ha _ (lt_of_le_of_lt ?_ ((hτc a).2.1.trans_le
      ((hd₀le a).trans (by rw [dif_neg ha]))))
    rw [show (1 - u) * r a 0 + u * x₁ a - r a 0 = u * (τ * c a) by ring, abs_mul,
      abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  obtain ⟨r₁, z₁, H₁, h₁⟩ := exists_restHomotopic_start (S := S) hc x₁ (fun a => z a 0)
    (fun a => (half_pos hm).trans (hx₁ a))
    (fun a b hab => by
      rcases hsep 0 a b hab with h | h
      · refine Or.inl ?_
        simp only [x₁]
        have ha := abs_lt.1 (hτc a).1
        have hb := abs_lt.1 (hτc b).1
        rcases abs_cases (r a 0 - r b 0) with ⟨e, -⟩ | ⟨e, h'⟩
        · exact mul_pos (by linarith) (by linarith)
        · exact mul_pos_of_neg_of_neg h' (by linarith)
      · exact Or.inr (mul_self_pos.2 fun e => by rw [e, abs_zero] at h; linarith))
    fun a u hu => by
      rw [show (1 - u) * z a 0 + u * z a 0 = z a 0 by ring]
      by_cases ha : a ∈ range σ
      · obtain ⟨i, rfl⟩ := ha
        rw [hx₁σ, (hσ i).1, (hσ i).2, show (1 - u) * (hi - 1 / 2 - (i.val : ℝ)) +
          u * (hi - 1 / 2 - i.val) = hi - 1 / 2 - i.val by ring]
        exact hσS i
      · exact fun h => hx₁out a ha u hu (hS h)
  have hx₁inj : Injective x₁ := fun a b hab => by
    by_contra hne
    simp only [x₁] at hab
    rcases eq_or_ne (c a) (c b) with h | h
    · simp only [c] at h
      split_ifs at h with h1 h2 h2
      · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.intro h1 h2
        refine hne (congrArg σ (Fin.ext ?_))
        have := hab
        rw [(hσ i).1, (hσ j).1] at this
        simp only [c, mem_range_self, if_true, mul_zero, add_zero] at this
        exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
      · linarith
      · linarith
      · exact hne (ι.injective (Fin.ext (by exact_mod_cast (by linarith : ((ι a : ℕ) : ℝ) = ι b))))
    · refine hτB ⟨(a, b), ?_⟩
      simp only
      rw [div_eq_iff (sub_ne_zero.2 h.symm)]
      linarith
  -- (2) the points over and under the rectangle towards the axis
  obtain ⟨M, hM⟩ := Finite.bddAbove_range x₁
  have hMle : ∀ a, x₁ a ≤ M := fun a => hM ⟨a, rfl⟩
  obtain ⟨κ, hκ0, hκm, hκlo⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * M < m / 2 ∧ κ * M < hi - g := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos (ι (σ ⟨0, hg⟩))
    have hL : 0 < min (m / 2) (hi - g) := lt_min (half_pos hm) (by linarith)
    refine ⟨min (m / 2) (hi - g) / (|M| + 1), div_pos hL (by positivity), ?_, ?_⟩
    all_goals
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [le_abs_self M, abs_nonneg M, min_le_left (m / 2) (hi - g),
        min_le_right (m / 2) (hi - g)]
  let x₂ : A → ℝ := fun a => if 1 / 2 < |z a 0| then κ * x₁ a else x₁ a
  obtain ⟨r₂, z₂, H₂, h₂⟩ := exists_restHomotopic_start (S := S) H₁.right.1 x₂ (fun a => z a 0)
    (fun a => by
      simp only [x₂]
      split_ifs <;> nlinarith [hx₁ a])
    (fun a b hab => by
      rw [(h₁ a).1, (h₁ b).1, (h₁ a).2, (h₁ b).2]
      have hne := sub_ne_zero.2 (hx₁inj.ne hab)
      by_cases ha : 1 / 2 < |z a 0| <;> by_cases hb : 1 / 2 < |z b 0|
      · exact Or.inl (by simp only [x₂, if_pos ha, if_pos hb]; nlinarith [mul_self_pos.2 hne])
      · exact Or.inr (mul_self_pos.2 fun e => hb (by rwa [sub_eq_zero.1 e] at ha))
      · exact Or.inr (mul_self_pos.2 fun e => ha (by rwa [← sub_eq_zero.1 e] at hb))
      · exact Or.inl (by simp only [x₂, if_neg ha, if_neg hb]; exact mul_self_pos.2 hne))
    fun a u hu => by
      rw [(h₁ a).1, (h₁ a).2, show (1 - u) * z a 0 + u * z a 0 = z a 0 by ring]
      intro h
      obtain ⟨hr, hz⟩ := hS h
      have hzle : ¬ 1 / 2 < |z a 0| := not_lt.2 (abs_le.2 hz)
      rw [show (1 - u) * x₁ a + u * x₂ a = x₁ a by simp only [x₂, if_neg hzle]; ring] at h hr
      by_cases ha : a ∈ range σ
      · obtain ⟨i, rfl⟩ := ha
        rw [hx₁σ, (hσ i).2] at h
        exact hσS i h
      · exact hx₁out a ha 1 ⟨zero_le_one, le_rfl⟩
          (by rw [sub_self, zero_mul, one_mul, zero_add]; exact ⟨hr, hz⟩)
  have hx₂σ : ∀ i, x₂ (σ i) = hi - 1 / 2 - i.val := fun i => by
    simp only [x₂, hx₁σ, (hσ i).2, abs_zero]
    norm_num
  have hx₂out : ∀ a, a ∉ range σ → x₂ a < hi - g ∨ hi < x₂ a := fun a ha => by
    simp only [x₂]
    split_ifs with h
    · exact Or.inl (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hMle a) hκ0.le) hκlo)
    · by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hx₁out a ha 1 ⟨zero_le_one, le_rfl⟩
        (by rw [sub_self, zero_mul, one_mul, zero_add]; exact ⟨hcon, abs_le.1 (not_lt.1 h)⟩)
  have hx₂inj : Injective x₂ := fun a b hab => by
    simp only [x₂] at hab
    split_ifs at hab
    · exact hx₁inj (mul_left_cancel₀ hκ0.ne' hab)
    · linarith [mul_le_mul_of_nonneg_left (hMle a) hκ0.le, hx₁ b]
    · linarith [mul_le_mul_of_nonneg_left (hMle b) hκ0.le, hx₁ a]
    · exact hx₁inj hab
  -- (3) the slots
  obtain ⟨e, he⟩ := exists_slots_of_injective ι hx₂inj
  have he' : ∀ a b, x₂ b < x₂ a → e a < e b := fun a b h => by
    rcases lt_trichotomy (e a) (e b) with h' | h' | h'
    · exact h'
    · exact absurd (congrArg x₂ (e.injective h')) h.ne'
    · exact absurd (he b a h') (not_lt.2 h.le)
  obtain ⟨a, haN, haσ⟩ : ∃ a : ℕ, a + g ≤ N ∧ ∀ i, (e (σ i) : ℕ) = a + i := by
    have hsucc : ∀ (i : ℕ) (h : i + 1 < g),
        (e (σ ⟨i + 1, h⟩) : ℕ) = e (σ ⟨i, by omega⟩) + 1 := by
      intro i h
      have hlt : (e (σ ⟨i, by omega⟩) : ℕ) < e (σ ⟨i + 1, h⟩) :=
        he' _ _ (by rw [hx₂σ, hx₂σ]; push_cast; linarith)
      by_contra hne
      let b := e.symm ⟨e (σ ⟨i, by omega⟩) + 1, by have := (e (σ ⟨i + 1, h⟩)).isLt; omega⟩
      have hb₁ := he (σ ⟨i, by omega⟩) b (by simp [b, Fin.lt_def])
      have hb₂ := he b (σ ⟨i + 1, h⟩) (by simp [b, Fin.lt_def]; omega)
      rw [hx₂σ] at hb₁ hb₂
      push_cast at hb₁ hb₂
      have hig : (i : ℝ) + 2 ≤ g := by exact_mod_cast h
      by_cases hb : b ∈ range σ
      · obtain ⟨j, hj⟩ := hb
        rw [← hj, hx₂σ] at hb₁ hb₂
        have : i < j.val := by exact_mod_cast (by linarith : (i : ℝ) < j.val)
        have : j.val < i + 1 := by exact_mod_cast (by linarith : (j.val : ℝ) < (i + 1 : ℝ))
        omega
      · rcases hx₂out b hb with h' | h' <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    refine ⟨e (σ ⟨0, hg⟩), ?_, fun i => ?_⟩ <;>
      have hall : ∀ (i : ℕ) (h : i < g), (e (σ ⟨i, h⟩) : ℕ) = e (σ ⟨0, hg⟩) + i := by
        intro i
        induction i with
        | zero => exact fun h => rfl
        | succ i ih => exact fun h => by rw [hsucc i h, ih (by omega)]; ring
    · have := hall (g - 1) (by omega)
      have := (e (σ ⟨g - 1, by omega⟩)).isLt
      omega
    · exact hall i i.isLt
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ hi = T + N - a + 1 / 2 := by
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    exact ⟨hi - 1 / 2 - N + a, by linarith [Nat.cast_nonneg (α := ℝ) a], by ring⟩
  have heN : ∀ b, ((e b : ℕ) : ℝ) + 1 ≤ N := fun b => by exact_mod_cast (e b).isLt
  obtain ⟨r₃, z₃, H₃, h₃⟩ := exists_restHomotopic_start (S := S) H₂.right.1
    (fun b => T + N - (e b : ℕ)) (fun _ => 0) (fun b => by linarith [heN b])
    (fun b b' hne => by
      rw [(h₂ b).1, (h₂ b').1]
      rcases lt_trichotomy (e b) (e b') with h | h | h
      · have : ((e b : ℕ) : ℝ) < (e b' : ℕ) := by exact_mod_cast h
        exact Or.inl (mul_pos (sub_pos.2 (he b b' h)) (by linarith))
      · exact absurd (e.injective h) hne
      · have : ((e b' : ℕ) : ℝ) < (e b : ℕ) := by exact_mod_cast h
        exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 (he b' b h)) (by linarith)))
    fun b u hu h => by
      rw [(h₂ b).1, (h₂ b).2] at h
      obtain ⟨hr, -⟩ := hS h
      by_cases hb : b ∈ range σ
      · obtain ⟨i, rfl⟩ := hb
        refine hσS i ?_
        convert h using 2
        · rw [hx₂σ, hT, haσ]
          push_cast
          ring
        · rw [(hσ i).2]
          ring
      · have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
        have hT' := hT
        rcases hx₂out b hb with hlt | hlt
        · have h1 := he' (σ ⟨g - 1, by omega⟩) b (by
            rw [hx₂σ, Nat.cast_sub hg]; push_cast; linarith)
          have h2 : (a : ℝ) + g ≤ (e b : ℕ) := by
            have : a + g ≤ (e b : ℕ) := by
              have := haσ ⟨g - 1, by omega⟩
              rw [Fin.lt_def, this] at h1
              simp only at h1
              omega
            exact_mod_cast this
          exact absurd hr.1 (not_le.2 ((convex_Iio (hi - (g : ℝ))).segment_subset
            (show x₂ b ∈ Iio (hi - (g : ℝ)) from hlt)
            (show T + N - (e b : ℕ) ∈ Iio (hi - (g : ℝ)) by rw [mem_Iio]; linarith)
            ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, rfl⟩))
        · have h1 := he' b (σ ⟨0, hg⟩) (by rw [hx₂σ]; push_cast; linarith)
          have h2 : ((e b : ℕ) : ℝ) + 1 ≤ a := by
            have : (e b : ℕ) + 1 ≤ a := by
              have := haσ ⟨0, hg⟩
              rw [Fin.lt_def, this] at h1
              simp only at h1
              omega
            exact_mod_cast this
          exact absurd hr.2 (not_le.2 ((convex_Ioi hi).segment_subset
            (show x₂ b ∈ Ioi hi from hlt)
            (show T + N - (e b : ℕ) ∈ Ioi hi by rw [mem_Ioi]; linarith)
            ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, rfl⟩))
  exact ⟨e, a, T, r₃, z₃, hT0, haN, hT, haσ, (H₁.trans H₂).trans H₃, h₃⟩

end FieldTheoryResults.Orbifold

end
