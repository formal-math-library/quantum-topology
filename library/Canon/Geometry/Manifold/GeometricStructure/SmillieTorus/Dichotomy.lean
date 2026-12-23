import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Plane

namespace SmillieAffine

open Set

/-- A point `u` with `(s + t) u = s a + t b`, for `s, t ≥ 0` not both zero, lies on `[a, b]`. -/
theorem mem_segment_of_combo {a b u : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t)
    (h : ((s + t : ℝ) : ℂ) * u = s * a + t * b) : u ∈ segment ℝ a b := by
  refine ⟨s / (s + t), t / (s + t), div_nonneg hs hst.le, div_nonneg ht hst.le, ?_, ?_⟩
  · rw [← add_div, div_self hst.ne']
  · have hne : ((s + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hst.ne'
    rw [Complex.real_smul, Complex.real_smul]
    apply mul_left_cancel₀ hne
    rw [h]
    push_cast
    have hne' : (s : ℂ) + t ≠ 0 := by exact_mod_cast hst.ne'
    field_simp

/-- Two disjoint segments carry no common weighted point: the weights vanish. -/
theorem weights_zero_of_disjoint {a b c d : ℂ} {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hs : α + β = γ + δ)
    (h : (α : ℂ) * a + β * b = γ * c + δ * d)
    (hd : Disjoint (segment ℝ a b) (segment ℝ c d)) : α + β = 0 := by
  by_contra hne
  have hpos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hne)
  have hne' : ((α + β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set u : ℂ := ((α + β : ℝ) : ℂ)⁻¹ * (α * a + β * b) with hu_def
  have hu : ((α + β : ℝ) : ℂ) * u = α * a + β * b := by
    rw [hu_def, mul_inv_cancel_left₀ hne']
  have hu' : ((γ + δ : ℝ) : ℂ) * u = γ * c + δ * d := by rw [← hs, hu, h]
  exact disjoint_left.1 hd (mem_segment_of_combo hα hβ hpos hu)
    (mem_segment_of_combo hγ hδ (hs ▸ hpos) hu')

/-- A product of two reals that is not positive has factors of weakly opposite signs. -/
theorem sign_split {a b : ℝ} (h : a * b ≤ 0) : (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) := by
  rcases le_total 0 a with ha | ha
  · rcases le_total b 0 with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · rcases mul_eq_zero.1 (le_antisymm h (mul_nonneg ha hb)) with e | e
      · exact Or.inr ⟨e.le, hb⟩
      · exact Or.inl ⟨ha, e.le⟩
  · rcases le_total 0 b with hb | hb
    · exact Or.inr ⟨ha, hb⟩
    · rcases mul_eq_zero.1 (le_antisymm h (by nlinarith)) with e | e
      · exact Or.inl ⟨e.ge, hb⟩
      · exact Or.inr ⟨ha, e.ge⟩

/-- Of three reals, one lies (weakly) between the other two. -/
theorem median_cases (A B C : ℝ) :
    0 ≤ (B - A) * (C - B) ∨ 0 ≤ (C - A) * (B - C) ∨ 0 ≤ (A - B) * (C - A) := by
  rcases le_total A B with h1 | h1 <;> rcases le_total B C with h2 | h2 <;>
    rcases le_total A C with h3 | h3 <;>
    first
      | exact Or.inl (by nlinarith)
      | exact Or.inr (Or.inl (by nlinarith))
      | exact Or.inr (Or.inr (by nlinarith))

/-- The coordinate of `p` along the direction `d` from the origin `o` (a dot product). -/
def along (o d p : ℂ) : ℝ := (p - o).re * d.re + (p - o).im * d.im

/-- Two points of the line through `o` in the direction `d ≠ 0` with one coordinate are equal. -/
theorem eq_of_along_eq {o d p q : ℂ} (hd : d ≠ 0) (hp : cross d (p - o) = 0)
    (hq : cross d (q - o) = 0) (h : along o d p = along o d q) : p = q := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    intro e
    apply hd
    apply Complex.ext <;> simp <;> nlinarith [mul_self_nonneg d.re, mul_self_nonneg d.im]
  simp only [cross, along, Complex.sub_re, Complex.sub_im] at hp hq h
  apply Complex.ext
  · apply mul_left_cancel₀ hn
    linear_combination d.re * h - d.im * hp + d.im * hq
  · apply mul_left_cancel₀ hn
    linear_combination d.im * h + d.re * hp - d.re * hq

/-- A point of the line whose coordinate lies between those of two other points of the line lies
on the segment between them. -/
theorem mem_segment_of_along {o d a b c : ℂ} (hd : d ≠ 0) (ha : cross d (a - o) = 0)
    (hb : cross d (b - o) = 0) (hc : cross d (c - o) = 0)
    (h : 0 ≤ (along o d b - along o d a) * (along o d c - along o d b)) : b ∈ segment ℝ a c := by
  by_cases hac : along o d a = along o d c
  · have e : along o d b = along o d a := by
      rw [← hac] at h; nlinarith [mul_self_nonneg (along o d b - along o d a)]
    rw [eq_of_along_eq hd hb ha e]
    exact left_mem_segment ℝ a c
  · have hD : along o d c - along o d a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
    set θ : ℝ := (along o d b - along o d a) / (along o d c - along o d a) with hθ
    have hθ1 : 0 ≤ θ * (1 - θ) := by
      have : θ * (1 - θ) = (along o d b - along o d a) * (along o d c - along o d b) /
          ((along o d c - along o d a) * (along o d c - along o d a)) := by
        rw [hθ]; field_simp; ring
      rw [this]; exact div_nonneg h (mul_self_nonneg _)
    have h0 : 0 ≤ θ := by nlinarith
    have h1 : θ ≤ 1 := by nlinarith
    set q : ℂ := a + θ • (c - a) with hq_def
    have hqre : q.re = a.re + θ * (c.re - a.re) := by simp [hq_def]
    have hqim : q.im = a.im + θ * (c.im - a.im) := by simp [hq_def]
    have hq : cross d (q - o) = 0 := by
      simp only [cross, Complex.sub_re, Complex.sub_im, hqre, hqim] at ha hc ⊢
      linear_combination (1 - θ) * ha + θ * hc
    have hfq : along o d q = along o d b := by
      have e : along o d q = along o d a + θ * (along o d c - along o d a) := by
        simp only [along, Complex.sub_re, Complex.sub_im, hqre, hqim]; ring
      rw [e, hθ]; field_simp; ring
    rw [← eq_of_along_eq hd hq hb hfq, segment_eq_image']
    exact ⟨θ, ⟨h0, h1⟩, rfl⟩

/-- On a line, a vertex of a simple path whose two edges meet only in it lies strictly between
its two neighbours. -/
theorem between_strict {o d a b c : ℂ} (hd : d ≠ 0) (ha : cross d (a - o) = 0)
    (hb : cross d (b - o) = 0) (hc : cross d (c - o) = 0) (hab : a ≠ b) (hbc : b ≠ c)
    (hadj : segment ℝ a b ∩ segment ℝ b c = {b}) :
    0 < (along o d b - along o d a) * (along o d c - along o d b) := by
  rcases median_cases (along o d a) (along o d b) (along o d c) with h | h | h
  · rcases h.lt_or_eq with h | h
    · exact h
    · rcases mul_eq_zero.1 h.symm with e | e
      · exact absurd (eq_of_along_eq hd hb ha (sub_eq_zero.1 e)) hab.symm
      · exact absurd (eq_of_along_eq hd hc hb (sub_eq_zero.1 e)) hbc.symm
  · have hm : c ∈ segment ℝ a b := mem_segment_of_along hd ha hc hb h
    have : c ∈ segment ℝ a b ∩ segment ℝ b c := ⟨hm, right_mem_segment ℝ b c⟩
    rw [hadj] at this
    exact absurd this.symm hbc
  · have hm : a ∈ segment ℝ b c := mem_segment_of_along hd hb ha hc (by linarith)
    have : a ∈ segment ℝ a b ∩ segment ℝ b c := ⟨left_mem_segment ℝ a b, hm⟩
    rw [hadj] at this
    exact absurd this hab

variable {v : Fin 4 → ℂ}

/-- The four vertices of a simple quadrilateral are not all on one line. -/
theorem not_collinear (hv : IsSimpleQuadrilateral v) (hx : orient (v 0) (v 1) (v 2) = 0)
    (hw : orient (v 3) (v 0) (v 1) = 0) : False := by
  set d := v 1 - v 0 with hd_def
  have hd : d ≠ 0 := sub_ne_zero.2 (vertex_ne hv (by decide))
  have l0 : cross d (v 0 - v 0) = 0 := by simp [cross]
  have l1 : cross d (v 1 - v 0) = 0 := by simp only [cross, ← hd_def]; ring
  have l2 : cross d (v 2 - v 0) = 0 := hx
  have l3 : cross d (v 3 - v 0) = 0 := by
    rw [← hw]; simp only [orient, cross, hd_def, Complex.sub_re, Complex.sub_im]; ring
  have a0 : segment ℝ (v 0) (v 1) ∩ segment ℝ (v 1) (v 2) = {v 1} := hv.2.1 0
  have a1 : segment ℝ (v 1) (v 2) ∩ segment ℝ (v 2) (v 3) = {v 2} := hv.2.1 1
  have a2 : segment ℝ (v 2) (v 3) ∩ segment ℝ (v 3) (v 0) = {v 3} := hv.2.1 2
  have a3 : segment ℝ (v 3) (v 0) ∩ segment ℝ (v 0) (v 1) = {v 0} := hv.2.1 3
  have b0 := between_strict hd l0 l1 l2 (vertex_ne hv (by decide)) (vertex_ne hv (by decide)) a0
  have b1 := between_strict hd l1 l2 l3 (vertex_ne hv (by decide)) (vertex_ne hv (by decide)) a1
  have b2 := between_strict hd l2 l3 l0 (vertex_ne hv (by decide)) (vertex_ne hv (by decide)) a2
  have b3 := between_strict hd l3 l0 l1 (vertex_ne hv (by decide)) (vertex_ne hv (by decide)) a3
  set t0 := along (v 0) d (v 0)
  set t1 := along (v 0) d (v 1)
  set t2 := along (v 0) d (v 2)
  set t3 := along (v 0) d (v 3)
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (fun e => (ne_of_gt b0) (by rw [e]; ring)) :
      t1 - t0 ≠ 0) with h | h
  · have h1 : t2 - t1 < 0 := (neg_iff_neg_of_mul_pos b0).1 h
    have h2 : t3 - t2 < 0 := (neg_iff_neg_of_mul_pos b1).1 h1
    have h3 : t0 - t3 < 0 := (neg_iff_neg_of_mul_pos b2).1 h2
    linarith
  · have h1 : 0 < t2 - t1 := (pos_iff_pos_of_mul_pos b0).1 h
    have h2 : 0 < t3 - t2 := (pos_iff_pos_of_mul_pos b1).1 h1
    have h3 : 0 < t0 - t3 := (pos_iff_pos_of_mul_pos b2).1 h2
    linarith

/-- The diagonal `[v 1, v 3]` separates exactly when the triangles `v 1 v 2 v 3` and
`v 3 v 0 v 1` have the same strict orientation. -/
theorem diagSep_one_iff :
    DiagSep v 1 ↔ 0 < orient (v 1) (v 2) (v 3) * orient (v 3) (v 0) (v 1) := by
  have e₁ : cross (v 3 - v 1) (v 2 - v 1) = -orient (v 1) (v 2) (v 3) := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  have e₃ : cross (v 3 - v 1) (v 0 - v 1) = orient (v 3) (v 0) (v 1) := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  show cross (v 3 - v 1) (v 2 - v 1) * cross (v 3 - v 1) (v 0 - v 1) < 0 ↔ _
  rw [e₁, e₃, neg_mul, neg_lt_zero]

/-- (G1) On a simple quadrilateral one of the two diagonals strictly separates the other two
vertices. -/
theorem dichotomy (hv : IsSimpleQuadrilateral v) : Dichotomy v := by
  by_contra hn
  simp only [Dichotomy, not_or, diagSep_zero_iff, diagSep_one_iff, not_lt] at hn
  obtain ⟨hxz, hyw⟩ := hn
  have hdep := orient_dependence (v 0) (v 1) (v 2) (v 3)
  have hsum := orient_sum (v 0) (v 1) (v 2) (v 3)
  set x := orient (v 0) (v 1) (v 2)
  set y := orient (v 1) (v 2) (v 3)
  set z := orient (v 2) (v 3) (v 0)
  set w := orient (v 3) (v 0) (v 1)
  have d01 : Disjoint (segment ℝ (v 0) (v 1)) (segment ℝ (v 2) (v 3)) := hv.2.2 0
  have d12 : Disjoint (segment ℝ (v 1) (v 2)) (segment ℝ (v 3) (v 0)) := hv.2.2 1
  have hzero : x = 0 ∧ w = 0 := by
    rcases sign_split hyw with ⟨hy, hw⟩ | ⟨hy, hw⟩ <;>
      rcases sign_split hxz with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · have e := weights_zero_of_disjoint (α := y) (β := -z) (γ := -w) (δ := x) hy (by linarith)
        (by linarith) hx (by linarith) (by push_cast; linear_combination hdep) d01
      constructor <;> linarith
    · have e := weights_zero_of_disjoint (α := z) (β := -w) (γ := -x) (δ := y) hz (by linarith)
        (by linarith) hy (by linarith) (by push_cast; linear_combination -hdep) d12
      constructor <;> linarith
    · have e := weights_zero_of_disjoint (α := -z) (β := w) (γ := x) (δ := -y) (by linarith) hw
        hx (by linarith) (by linarith) (by push_cast; linear_combination hdep) d12
      constructor <;> linarith
    · have e := weights_zero_of_disjoint (α := -y) (β := z) (γ := w) (δ := -x) (by linarith) hz
        hw (by linarith) (by linarith) (by push_cast; linear_combination -hdep) d01
      constructor <;> linarith
  exact not_collinear hv hzero.1 hzero.2

end SmillieAffine
