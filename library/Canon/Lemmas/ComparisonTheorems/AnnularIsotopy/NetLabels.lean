/-
Winding numbers for polygonal pictures.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.NetDiagram

/-!
# Winding numbers for polygonal pictures

The halves of the edges of every polygonal picture have directions and winding numbers that fit
together: since they may change freely in the middle of an edge that is not vertical, they can be
chosen at each vertex separately, once the vertical edges run upwards with winding number zero.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Net.IsDrawn.exists_diagram`: every polygonal picture is a diagram.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Autonomous

/-! ### Directions -/

/-- A vector and its opposite do not both run forward. -/
theorem not_forward_neg {v : ℝ × ℝ} (h : Forward v) : ¬ Forward (-v) := by
  rcases h with h | ⟨h, h'⟩
  · rintro (k | ⟨k, -⟩)
    · have : 0 < -v.1 := k
      linarith
    · have : -v.1 = 0 := k
      linarith
  · rintro (k | ⟨-, k⟩)
    · have : 0 < -v.1 := k
      linarith
    · have : 0 < -v.2 := k
      linarith

/-- The opposite of a vector runs forward exactly when the vector does not. -/
theorem forward_neg_iff {v : ℝ × ℝ} (hv : v ≠ 0) : Forward (-v) ↔ ¬ Forward v := by
  refine ⟨fun h h' => not_forward_neg h' h, fun h => ?_⟩
  rcases lt_trichotomy v.1 0 with h₁ | h₁ | h₁
  · exact Or.inl (neg_pos.2 h₁)
  · rcases lt_trichotomy v.2 0 with h₂ | h₂ | h₂
    · exact Or.inr ⟨neg_eq_zero.2 h₁, neg_pos.2 h₂⟩
    · exact absurd (Prod.ext h₁ h₂) hv
    · exact absurd (Or.inr ⟨h₁, h₂⟩) h
  · exact absurd (Or.inl h₁) h

/-- The winding number is even exactly when the vector runs forward. -/
theorem runs_iff {v : ℝ × ℝ} (hv : v ≠ 0) {n : ℤ} : Runs v n ↔ (Even n ↔ Forward v) := by
  rw [Runs, forward_neg_iff hv, ← Int.not_even_iff_odd]
  by_cases h : Even n <;> simp [h]

/-- The cross product with an opposite vector. -/
theorem cross_neg_left (u v : ℝ × ℝ) : cross (-u) v = -cross u v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring

/-- The cross product changes its sign when the vectors are exchanged. -/
theorem cross_swap (u v : ℝ × ℝ) : cross v u = -cross u v := by
  simp only [cross]; ring

/-- The next winding number, when the two directions do not lie on opposite rays. -/
theorem exists_turn {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : cross a b = 0 → (Forward a ↔ Forward b)) {n : ℤ} (hn : Runs a n) :
    ∃ m, Runs b m ∧ Turn a n b m := by
  rw [runs_iff ha] at hn
  by_cases hf : Forward a ↔ Forward b
  · exact ⟨n, (runs_iff hb).2 (hn.trans hf), Or.inl rfl⟩
  · rcases lt_trichotomy (cross a b) 0 with hc | hc | hc
    · refine ⟨n - 1, (runs_iff hb).2 ?_, Or.inr (Or.inr ⟨rfl, hc⟩)⟩
      rw [Int.even_sub_one, hn, not_iff.1 hf]
    · exact absurd (h hc) hf
    · refine ⟨n + 1, (runs_iff hb).2 ?_, Or.inr (Or.inl ⟨rfl, hc⟩)⟩
      rw [Int.even_add_one, hn, not_iff.1 hf]

/-- The previous winding number, when the two directions do not lie on opposite rays. -/
theorem exists_turn' {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : cross a b = 0 → (Forward a ↔ Forward b)) {m : ℤ} (hm : Runs b m) :
    ∃ n, Runs a n ∧ Turn a n b m := by
  rw [runs_iff hb] at hm
  by_cases hf : Forward a ↔ Forward b
  · exact ⟨m, (runs_iff ha).2 (hm.trans hf.symm), Or.inl rfl⟩
  · rcases lt_trichotomy (cross a b) 0 with hc | hc | hc
    · refine ⟨m + 1, (runs_iff ha).2 ?_, Or.inr (Or.inr ⟨by ring, hc⟩)⟩
      rw [Int.even_add_one, hm, not_iff_comm.1 (not_iff.1 hf)]
    · exact absurd (h hc) hf
    · refine ⟨m - 1, (runs_iff ha).2 ?_, Or.inr (Or.inl ⟨by ring, hc⟩)⟩
      rw [Int.even_sub_one, hm, not_iff_comm.1 (not_iff.1 hf)]

/-- Two edges with the directions `u` and `w` away from their common vertex have directions `o`,
`o'` (away from the vertex or not) and winding numbers `n`, `n'` that fit together. -/
def Fits (u : ℝ × ℝ) (o : Bool) (n : ℤ) (w : ℝ × ℝ) (o' : Bool) (n' : ℤ) : Prop :=
  o' = !o ∧ Runs (bif o then u else -u) n ∧ Runs (bif o' then w else -w) n' ∧
    (o = false → Turn (-u) n w n') ∧ (o' = false → Turn (-w) n' u n)

/-- Fitting together is symmetric in the two edges. -/
theorem Fits.symm {u w : ℝ × ℝ} {o o' : Bool} {n n' : ℤ} (h : Fits u o n w o' n') :
    Fits w o' n' u o n :=
  ⟨by rw [h.1, Bool.not_not], h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

open Classical in
/-- With its forward direction an edge has winding number zero. -/
theorem runs_zero {u : ℝ × ℝ} (hu : u ≠ 0) :
    Runs (bif decide (Forward u) then u else -u) 0 := by
  by_cases h : Forward u
  · simp [h, Runs]
  · simp [h, Runs, (forward_neg_iff hu).2 h]

open Classical in
/-- Given the first edge with its forward direction and winding number zero, the second edge has a
direction and a winding number that fit. -/
theorem exists_fits_aux {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cross u w = 0 → (Forward u ↔ ¬ Forward w)) (h' : w.1 = 0 → u.1 = 0) :
    ∃ o' n', Fits u (decide (Forward u)) 0 w o' n' ∧
      (w.1 = 0 → o' = decide (Forward w) ∧ n' = 0) := by
  have h₀ := runs_zero hu
  by_cases hf : Forward u
  · rw [decide_eq_true hf] at h₀ ⊢
    obtain ⟨n', h₁, h₂⟩ := exists_turn' (neg_ne_zero.2 hw) hu (fun hc => by
      rw [forward_neg_iff hw, h (by rw [cross_neg_left, cross_swap] at hc; linarith)]) h₀
    refine ⟨false, n', ⟨rfl, h₀, h₁, by simp, fun _ => h₂⟩, fun hw₁ => ?_⟩
    have hc : cross u w = 0 := by simp [cross, hw₁, h' hw₁]
    refine ⟨by simp [(h hc).1 hf], ?_⟩
    have hc' : cross (-w) u = 0 := by rw [cross_neg_left, cross_swap, hc]; simp
    rcases h₂ with h₂ | ⟨-, h₂⟩ | ⟨-, h₂⟩
    · exact h₂.symm
    · exact absurd hc' h₂.ne'
    · exact absurd hc' h₂.ne
  · rw [decide_eq_false hf] at h₀ ⊢
    obtain ⟨n', h₁, h₂⟩ := exists_turn (neg_ne_zero.2 hu) hw (fun hc => by
      rw [forward_neg_iff hu, h (by rw [cross_neg_left] at hc; linarith), not_not]) h₀
    refine ⟨true, n', ⟨rfl, h₀, h₁, fun _ => h₂, by simp⟩, fun hw₁ => ?_⟩
    have hc : cross u w = 0 := by simp [cross, hw₁, h' hw₁]
    refine ⟨by simpa using fun hw' => hf ((h hc).2 hw'), ?_⟩
    have hc' : cross (-u) w = 0 := by rw [cross_neg_left, hc]; simp
    rcases h₂ with h₂ | ⟨-, h₂⟩ | ⟨-, h₂⟩
    · exact h₂
    · exact absurd hc' h₂.ne'
    · exact absurd hc' h₂.ne

open Classical in
/-- Two edges at a common vertex that do not lie on one ray have directions and winding numbers that
fit together, where vertical edges run upwards with winding number zero. -/
theorem exists_fits {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cross u w = 0 → (Forward u ↔ ¬ Forward w)) :
    ∃ o n o' n', Fits u o n w o' n' ∧ (u.1 = 0 → o = decide (Forward u) ∧ n = 0) ∧
      (w.1 = 0 → o' = decide (Forward w) ∧ n' = 0) := by
  by_cases h' : w.1 = 0 → u.1 = 0
  · obtain ⟨o', n', h₁, h₂⟩ := exists_fits_aux hu hw h h'
    exact ⟨_, _, o', n', h₁, fun _ => ⟨rfl, rfl⟩, h₂⟩
  · push Not at h'
    obtain ⟨o, n, h₁, h₂⟩ := exists_fits_aux hw hu (fun hc => by
      rw [h (by rw [cross_swap]; linarith), not_not]) fun hu₁ => absurd hu₁ h'.2
    exact ⟨o, n, _, _, h₁.symm, h₂, fun _ => ⟨rfl, rfl⟩⟩

/-- Two parallel directions which run the same way lie on one ray. -/
theorem exists_pos_smul {u w : ℝ × ℝ} (hu : u ≠ 0) (hw : w ≠ 0) (hc : cross u w = 0)
    (hf : Forward u ↔ Forward w) : ∃ c : ℝ, 0 < c ∧ w = c • u := by
  obtain ⟨c, hc₀, rfl⟩ : ∃ c : ℝ, c ≠ 0 ∧ w = c • u := by
    simp only [cross] at hc
    by_cases h₁ : u.1 = 0
    · have h₂ : u.2 ≠ 0 := fun h₂ => hu (Prod.ext h₁ h₂)
      have h₃ : w.1 = 0 := by
        rw [h₁, zero_mul, zero_sub, neg_eq_zero] at hc
        exact (mul_eq_zero.1 hc).resolve_left h₂
      refine ⟨w.2 / u.2, div_ne_zero (fun h₄ => hw (Prod.ext h₃ h₄)) h₂, Prod.ext ?_ ?_⟩
      · simp [h₁, h₃]
      · simp [h₂]
    · have h₂ : w.2 = w.1 / u.1 * u.2 := by
        field_simp
        linarith
      refine ⟨w.1 / u.1, div_ne_zero (fun h₄ => hw (Prod.ext h₄ ?_)) h₁, Prod.ext ?_ h₂⟩
      · rw [h₂, h₄]; simp
      · simp [h₁]
  refine ⟨c, lt_of_not_ge fun hneg => ?_, rfl⟩
  have h₁ : Forward ((-c) • u) ↔ Forward u := by
    have hpos : 0 < -c := neg_pos.2 (lt_of_le_of_ne hneg hc₀)
    refine ⟨fun h => ?_, forward_smul hpos⟩
    have := forward_smul (inv_pos.2 hpos) h
    rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
  rw [neg_smul, forward_neg_iff hw, ← hf] at h₁
  tauto

namespace Net

variable {V E : Type} {N : Net V E}

namespace IsDrawn

variable {j : ℕ} {l r : ℝ} {q : V → ℝ × ℝ} (h : N.IsDrawn j l r q)
include h

/-- At a vertex no edge lies on another one. -/
theorem not_smul {d d' : E × Bool} (hv : N.vert d' = N.vert d) (hd : d' ≠ d) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1) : q (N.far d') - q (N.vert d) ≠ c • (q (N.far d) - q (N.vert d)) := by
  intro he
  have h₁ : N.mid q d'.1 ∈ N.seg q d.1 := by
    rw [seg_eq, segment_eq_image']
    refine ⟨2⁻¹ * c, ⟨by positivity, by linarith⟩, ?_⟩
    have := N.mid_sub q d'
    rw [hv, he, smul_smul] at this
    simp only [← this]
    abel
  obtain rfl := eq_flip (h.eq_of_mid_mem h₁) hd.symm
  exact h.ne d hv.symm

/-- Two edges at a vertex do not lie on one ray. -/
theorem forward_iff {d d' : E × Bool} (hv : N.vert d' = N.vert d) (hd : d' ≠ d)
    (hc : cross (q (N.far d) - q (N.vert d)) (q (N.far d') - q (N.vert d)) = 0) :
    Forward (q (N.far d) - q (N.vert d)) ↔ ¬ Forward (q (N.far d') - q (N.vert d)) := by
  by_contra hf
  have hu : q (N.far d) - q (N.vert d) ≠ 0 := sub_ne_zero.2 (h.q_ne d).symm
  have hw : q (N.far d') - q (N.vert d) ≠ 0 := by
    rw [← hv]
    exact sub_ne_zero.2 (h.q_ne d').symm
  obtain ⟨c, hc₀, he⟩ := exists_pos_smul hu hw hc (not_iff_not.1 (not_iff.1 hf))
  rcases le_total c 1 with hc₁ | hc₁
  · exact h.not_smul hv hd hc₀ hc₁ he
  · refine h.not_smul hv.symm hd.symm (inv_pos.2 hc₀) (inv_le_one_of_one_le₀ hc₁) ?_
    rw [hv, he, smul_smul, inv_mul_cancel₀ hc₀.ne', one_smul]

open Classical in
/-- Directions and winding numbers at one vertex. -/
theorem exists_label (v : V) : ∃ f : E × Bool → Bool × ℤ, ∀ d, N.vert d = v →
    Runs (bif (f d).1 then q (N.far d) - q v else -(q (N.far d) - q v)) (f d).2 ∧
    ((q (N.far d) - q v).1 = 0 → (f d).1 = decide (Forward (q (N.far d) - q v)) ∧ (f d).2 = 0) ∧
    ∀ d', N.vert d' = v → d' ≠ d → v ≠ N.hole → (f d').1 = !(f d).1 ∧ ((f d).1 = false →
      Turn (-(q (N.far d) - q v)) (f d).2 (q (N.far d') - q v) (f d').2) := by
  have hne : ∀ d, N.vert d = v → q (N.far d) - q v ≠ 0 := by
    rintro d rfl
    exact sub_ne_zero.2 (h.q_ne d).symm
  by_cases hv : v ≠ N.hole ∧ ∃ d d', N.vert d = v ∧ N.vert d' = v ∧ d' ≠ d
  · obtain ⟨hv, d, d', hd, hd', hdd⟩ := hv
    obtain ⟨o, n, o', n', h₁, h₂, h₃⟩ := exists_fits (hne d hd) (hne d' hd') (fun hc => by
      subst hd
      exact h.forward_iff hd' hdd hc)
    have hall : ∀ x, N.vert x = v → x = d ∨ x = d' := fun x hx => by
      by_contra hcon
      push Not at hcon
      exact hcon.2 (h.joint_unique d x d' (hx.trans hd.symm) (hd'.trans hd.symm) (hd ▸ hv)
        hcon.1 hdd)
    let f : E × Bool → Bool × ℤ := fun x => if x = d then (o, n) else (o', n')
    have f₁ : f d = (o, n) := if_pos rfl
    have f₂ : f d' = (o', n') := if_neg hdd
    refine ⟨f, fun x hx => ?_⟩
    rcases hall x hx with rfl | rfl
    · rw [f₁]
      refine ⟨h₁.2.1, h₂, fun y hy hyx _ => ?_⟩
      obtain rfl := (hall y hy).resolve_left hyx
      rw [f₂]
      exact ⟨h₁.1, h₁.2.2.2.1⟩
    · rw [f₂]
      refine ⟨h₁.2.2.1, h₃, fun y hy hyx _ => ?_⟩
      obtain rfl := (hall y hy).resolve_right hyx
      rw [f₁]
      exact ⟨h₁.symm.1, h₁.2.2.2.2⟩
  · refine ⟨fun d => (decide (Forward (q (N.far d) - q v)), 0), fun d hd => ⟨?_, ?_, ?_⟩⟩
    · exact runs_zero (hne d hd)
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun d' hd' hdd hv' => absurd ⟨hv', d, d', hd, hd', hdd⟩ hv

/-- The halves of the edges have directions and winding numbers that fit together. -/
theorem exists_isLabelled : ∃ o num, N.IsLabelled q o num := by
  classical
  choose f hf using fun v => h.exists_label v
  refine ⟨fun d => (f (N.vert d) d).1, fun d => (f (N.vert d) d).2, fun d => ?_, fun d hd => ?_,
    fun d d' hv hd hh => ?_, fun d d' hv hd hh ho => ?_⟩
  · have := (hf _ d rfl).1
    rwa [neg_sub] at this
  · have e₁ : (q (N.far d) - q (N.vert d)).1 = 0 := by
      show (q (N.far d)).1 - (q (N.vert d)).1 = 0
      rw [hd, sub_self]
    have e₂ : (q (N.far (flip d)) - q (N.vert (flip d))).1 = 0 := by
      rw [far_flip]
      show (q (N.vert d)).1 - (q (N.far d)).1 = 0
      rw [hd, sub_self]
    obtain ⟨h₁, h₂⟩ := (hf _ d rfl).2.1 e₁
    obtain ⟨h₃, h₄⟩ := (hf _ (flip d) rfl).2.1 e₂
    refine ⟨?_, h₄.trans h₂.symm⟩
    simp only [h₁, h₃]
    rw [far_flip]
    change decide (Forward (q (N.vert d) - q (N.far d))) = _
    rw [← neg_sub, ← decide_not, decide_eq_decide, forward_neg_iff]
    exact sub_ne_zero.2 (h.q_ne d).symm
  · have := ((hf _ d rfl).2.2 d' hv hd hh).1
    simp only [hv]
    exact this
  · have := ((hf _ d rfl).2.2 d' hv hd hh).2 ho
    simp only [hv]
    rwa [neg_sub] at this

end IsDrawn

end Net

end ComparisonTheorems.AnnularIsotopy
