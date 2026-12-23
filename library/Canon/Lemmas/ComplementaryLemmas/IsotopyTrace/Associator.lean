import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.Bend
import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.Swept

/-!
# The surfaces of the associator and the unitors

Three flat tangles can be composed in two ways, which differ by a change of the heights that is
linear on three intervals. Near the ends of these intervals the tangles are vertical, so the change
of the heights can be made smooth, and it is the end of a smooth motion of the heights, which sweeps
out a cobordism between the two composites. In the same way a flat tangle is joined to its
composites with vertical segments.

## Main results

* `ComplementaryLemmas.IsotopyTrace.exists_cobordism_of_image`: the cobordism of a change of the heights.
* `ComplementaryLemmas.IsotopyTrace.exists_cobordism_assoc`, `exists_cobordism_assoc_symm`: the two ways to
  compose three flat tangles.
* `ComplementaryLemmas.IsotopyTrace.exists_cobordism_vert_comp`, `exists_cobordism_comp_vert`: the
  composites with vertical segments.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.IsotopyTrace

open FlatTangle

variable {k l m n : ℕ}

/-- An increasing change of the heights that fixes `0` and `1` is the end of a motion of the heights
that rests near its beginning and its end. -/
theorem exists_isHeightMotion {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ y, 0 < deriv ψ y)
    (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) :
    ∃ φ, IsHeightMotion φ ∧ (∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ y, φ s y = y) ∧
      ∀ s ∈ Icc (1 - 1 / 3 : ℝ) 1, ∀ y, φ s y = ψ y := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ₀ {s : ℝ} (hs : s ≤ 1 / 3) : χ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ₁ {s : ℝ} (hs : 1 - 1 / 3 ≤ s) : χ s = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun s y => y + χ s * (ψ y - y), ⟨?_, fun s y => ?_, fun s => ?_, fun y => ?_⟩,
    fun s hs y => ?_, fun s hs y => ?_⟩
  · exact contDiff_snd.add ((hχ.comp contDiff_fst).mul ((hψ.comp contDiff_snd).sub contDiff_snd))
  · have h := (hasDerivAt_id y).add ((((hψ.differentiable (by simp) y).hasDerivAt).sub
      (hasDerivAt_id y)).const_mul (χ s))
    have h' : deriv (fun y => y + χ s * (ψ y - y)) y = 1 + χ s * (deriv ψ y - 1) := h.deriv
    rw [h']
    have h₂ : 0 ≤ χ s := Real.smoothTransition.nonneg _
    have h₃ : χ s ≤ 1 := Real.smoothTransition.le_one _
    rcases h₃.eq_or_lt with h₄ | h₄
    · rw [h₄]
      linarith [hψ' y]
    · have h₅ := mul_nonneg h₂ (hψ' y).le
      linarith
  · simp [h₀, h₁]
  · simp [hχ₀ (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  · simp [hχ₀ hs.2]
  · simp [hχ₁ hs.1]

/-- **The cobordism of a change of the heights.** If an increasing change of the heights carries a
flat tangle to another one, then the second is joined to the first by the surface that a motion of
the heights sweeps out. -/
theorem exists_cobordism_of_image {a b : FlatTangle m n} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ y, 0 < deriv ψ y) (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1)
    (hab : (fun x => (x.1, ψ x.2)) '' a.carrier = b.carrier) :
    ∃ φ, IsHeightMotion φ ∧ ∃ S : Cobordism a b, S.carrier = swept φ a.carrier := by
  obtain ⟨φ, hφ, h₂, h₃⟩ := exists_isHeightMotion hψ hψ' h₀ h₁
  refine ⟨φ, hφ, exists_cobordism_swept hφ (ε := 1 / 3) (by norm_num) (fun s hs => ?_)
    fun s hs => ?_⟩
  · simp only [h₂ s hs, Prod.mk.eta, image_id']
  · simp only [h₃ s hs, hab]

/-- The set `a` of the strip between the heights `0` and `1`, put between the heights `p` and
`q`. -/
def piece (p q : ℝ) (a : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun x => (x.1, p + (q - p) * x.2)) '' a

/-- The points of a set that is put between two heights. -/
theorem mem_piece_iff {p q : ℝ} (hpq : p < q) {a : Set (ℝ × ℝ)} {x y : ℝ} :
    (x, y) ∈ piece p q a ↔ (x, (y - p) / (q - p)) ∈ a := by
  have h : q - p ≠ 0 := (sub_pos.2 hpq).ne'
  constructor
  · rintro ⟨⟨x', y'⟩, hy, h'⟩
    cases h'
    simpa [h] using hy
  · exact fun hy => ⟨_, hy, Prod.ext rfl (by field_simp; ring)⟩

/-- A flat tangle that is put between two heights lies between them. -/
theorem snd_mem_of_mem_piece {p q : ℝ} (hpq : p < q) {a : FlatTangle m n} {x y : ℝ}
    (h : (x, y) ∈ piece p q a.carrier) : y ∈ Icc p q := by
  have h' := (isCompact_carrier a).2 _ ((mem_piece_iff hpq).1 h)
  have h₁ : 0 < q - p := sub_pos.2 hpq
  have h₂ := (le_div_iff₀ h₁).1 h'.1
  have h₃ := (div_le_iff₀ h₁).1 h'.2
  exact ⟨by linarith, by linarith⟩

/-- A map that is linear between two heights moves what is put there to what is put between the two
values. -/
theorem image_piece {p q p' q' : ℝ} {f : ℝ → ℝ} {a : FlatTangle m n}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f (p + (q - p) * t) = p' + (q' - p') * t) :
    (fun x => (x.1, f x.2)) '' piece p q a.carrier = piece p' q' a.carrier := by
  rw [piece, piece, image_image]
  exact image_congr fun x hx => Prod.ext rfl (hf _ ((isCompact_carrier a).2 x hx))

/-- **The junction.** Two composable flat tangles, one put below the other, are vertical near the
height at which they meet. -/
theorem exists_junction (a : FlatTangle m n) (b : FlatTangle k m) {p q r : ℝ} (hpq : p < q)
    (hqr : q < r) : ∃ δ > (0 : ℝ), ∀ x, ∀ y ∈ Icc (q - δ) (q + δ),
      ((x, y) ∈ piece p q a.carrier ∪ piece q r b.carrier ↔ ∃ j : ℕ, j < 2 * m ∧ x = j + 1) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_mem_carrier_iff a
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_forall_mem_carrier_iff b
  have hp : 0 < q - p := sub_pos.2 hpq
  have hr : 0 < r - q := sub_pos.2 hqr
  refine ⟨min (δ₁ * (q - p)) (δ₂ * (r - q)), lt_min (mul_pos hδ₁ hp) (mul_pos hδ₂ hr),
    fun x y hy => ?_⟩
  have h₃ : y ≤ q → ((x, y) ∈ piece p q a.carrier ↔ ∃ j : ℕ, j < 2 * m ∧ x = j + 1) := fun h => by
    refine (mem_piece_iff hpq).trans ((h₁ _ _).2 ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hp]
      linarith [hy.1, min_le_left (δ₁ * (q - p)) (δ₂ * (r - q))]
    · rw [div_le_iff₀ hp]
      linarith
  have h₄ : q ≤ y → ((x, y) ∈ piece q r b.carrier ↔ ∃ j : ℕ, j < 2 * m ∧ x = j + 1) := fun h => by
    refine (mem_piece_iff hqr).trans ((h₂ _ _).1 ⟨?_, ?_⟩)
    · exact div_nonneg (sub_nonneg.2 h) hr.le
    · rw [div_le_iff₀ hr]
      linarith [hy.2, min_le_right (δ₁ * (q - p)) (δ₂ * (r - q))]
  constructor
  · rintro (h | h)
    · exact (h₃ (snd_mem_of_mem_piece hpq h).2).1 h
    · exact (h₄ (snd_mem_of_mem_piece hqr h).1).1 h
  · intro h
    rcases le_total y q with h' | h'
    · exact Or.inl ((h₃ h').2 h)
    · exact Or.inr ((h₄ h').2 h)

/-- Three sets of the strip put on one another, from the height `0` to the heights `r₁`, `r₂` and
`r₃`. -/
def pile (r₁ r₂ r₃ : ℝ) (a b c : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  piece 0 r₁ a ∪ piece r₁ r₂ b ∪ piece r₂ r₃ c

section Pile

variable (a : FlatTangle m n) (b : FlatTangle k m) (c : FlatTangle l k) {r₁ r₂ r₃ : ℝ}
  (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (h₃ : r₂ < r₃)
include h₁ h₂ h₃

/-- A pile of three composable flat tangles is vertical near the two heights at which they meet. -/
theorem exists_vertical_pile : ∃ δ > (0 : ℝ), δ ≤ r₁ ∧ δ ≤ r₃ - r₂ ∧ ∀ r, r = r₁ ∨ r = r₂ →
    ∀ x, ∀ y ∈ Icc (r - δ) (r + δ), ∀ y' ∈ Icc (r - δ) (r + δ),
      (x, y) ∈ pile r₁ r₂ r₃ a.carrier b.carrier c.carrier →
        (x, y') ∈ pile r₁ r₂ r₃ a.carrier b.carrier c.carrier := by
  obtain ⟨δ₁, hδ₁, h₄⟩ := exists_junction a b h₁ h₂
  obtain ⟨δ₂, hδ₂, h₅⟩ := exists_junction b c h₂ h₃
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂)
    (lt_min h₁ (lt_min (sub_pos.2 h₂) (sub_pos.2 h₃))))
  obtain ⟨⟨h₆, h₇⟩, h₈, h₉, h₁₀⟩ : (δ < δ₁ ∧ δ < δ₂) ∧ δ < r₁ ∧ δ < r₂ - r₁ ∧ δ < r₃ - r₂ := by
    simpa only [lt_min_iff] using hδ'
  refine ⟨δ, hδ, h₈.le, h₁₀.le, fun r hr x y hy y' hy' h => ?_⟩
  rcases hr with rfl | rfl
  · have key (z : ℝ) (hz : z ∈ Icc (r - δ) (r + δ)) :
        (x, z) ∈ pile r r₂ r₃ a.carrier b.carrier c.carrier ↔ ∃ j : ℕ, j < 2 * m ∧ x = j + 1 := by
      rw [← h₄ x z ⟨by linarith [hz.1], by linarith [hz.2]⟩]
      refine ⟨fun h => h.resolve_right fun h => ?_, Or.inl⟩
      linarith [(snd_mem_of_mem_piece h₃ h).1, hz.2]
    exact (key y' hy').2 ((key y hy).1 h)
  · have key (z : ℝ) (hz : z ∈ Icc (r - δ) (r + δ)) :
        (x, z) ∈ pile r₁ r r₃ a.carrier b.carrier c.carrier ↔ ∃ j : ℕ, j < 2 * k ∧ x = j + 1 := by
      rw [← h₅ x z ⟨by linarith [hz.1], by linarith [hz.2]⟩, pile, union_assoc]
      refine ⟨fun h => h.resolve_left fun h => ?_, Or.inr⟩
      linarith [(snd_mem_of_mem_piece h₁ h).2, hz.1]
    exact (key y' hy').2 ((key y hy).1 h)

/-- The lower bend of a pile. -/
theorem image_bend_pile_lower {s₁ s₂ : ℝ} :
    (fun x => (x.1, bend (s₁ / r₁) ((s₂ - s₁) / (r₂ - r₁)) r₁ s₁ x.2)) ''
        pile r₁ r₂ r₃ a.carrier b.carrier c.carrier =
      pile s₁ s₂ (s₂ + (s₂ - s₁) / (r₂ - r₁) * (r₃ - r₂)) a.carrier b.carrier c.carrier := by
  have h₄ : r₂ - r₁ ≠ 0 := (sub_pos.2 h₂).ne'
  rw [pile, pile, image_union, image_union, image_piece (p' := 0) (q' := s₁),
    image_piece (p' := s₁) (q' := s₂), image_piece]
  · intro t ht
    have h₅ := mul_nonneg (sub_pos.2 h₃).le ht.1
    rw [bend_of_ge (by linarith)]
    field_simp
    ring
  · intro t ht
    have h₅ := mul_nonneg (sub_pos.2 h₂).le ht.1
    rw [bend_of_ge (by linarith)]
    field_simp
    ring
  · intro t ht
    have h₅ := mul_le_mul_of_nonneg_left ht.2 h₁.le
    rw [bend_of_le (by linarith)]
    field_simp
    ring

/-- The upper bend of a pile. -/
theorem image_bend_pile_upper {s₃ : ℝ} :
    (fun x => (x.1, bend 1 ((s₃ - r₂) / (r₃ - r₂)) r₂ r₂ x.2)) ''
        pile r₁ r₂ r₃ a.carrier b.carrier c.carrier =
      pile r₁ r₂ s₃ a.carrier b.carrier c.carrier := by
  have h₄ : r₃ - r₂ ≠ 0 := (sub_pos.2 h₃).ne'
  rw [pile, pile, image_union, image_union, image_piece (p' := 0) (q' := r₁),
    image_piece (p' := r₁) (q' := r₂), image_piece]
  · intro t ht
    have h₅ := mul_nonneg (sub_pos.2 h₃).le ht.1
    rw [bend_of_ge (by linarith)]
    field_simp
    ring
  · intro t ht
    have h₅ := mul_le_mul_of_nonneg_left ht.2 (sub_pos.2 h₂).le
    rw [bend_of_le (by linarith)]
    ring
  · intro t ht
    have h₅ := mul_le_mul_of_nonneg_left ht.2 h₁.le
    rw [bend_of_le (by linarith)]
    ring

end Pile

/-- Two piles of the same three flat tangles differ by an increasing change of the heights. -/
theorem exists_image_pile (a : FlatTangle m n) (b : FlatTangle k m) (c : FlatTangle l k)
    {r₁ r₂ s₁ s₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (h₃ : r₂ < 1) (h₄ : 0 < s₁) (h₅ : s₁ < s₂)
    (h₆ : s₂ < 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, 0 < deriv ψ y) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      (fun x => (x.1, ψ x.2)) '' pile r₁ r₂ 1 a.carrier b.carrier c.carrier =
        pile s₁ s₂ 1 a.carrier b.carrier c.carrier := by
  have hβ : 0 < (s₂ - s₁) / (r₂ - r₁) := div_pos (sub_pos.2 h₅) (sub_pos.2 h₂)
  obtain ⟨δ, hδ, hδ₁, hδ₂, hv⟩ := exists_vertical_pile a b c h₁ h₂ h₃
  obtain ⟨ψ₁, hs₁, hd₁, he₁, hi₁⟩ := exists_image_eq_bend (div_pos h₄ h₁) hβ hδ
    (hv r₁ (Or.inl rfl)) s₁
  rw [image_bend_pile_lower a b c h₁ h₂ h₃] at hi₁
  set s₃ := s₂ + (s₂ - s₁) / (r₂ - r₁) * (1 - r₂) with hs₃
  have h₇ : s₂ < s₃ := lt_add_of_pos_right _ (mul_pos hβ (sub_pos.2 h₃))
  obtain ⟨δ', hδ', hδ₃, hδ₄, hv'⟩ := exists_vertical_pile a b c h₄ h₅ h₇
  obtain ⟨ψ₂, hs₂, hd₂, he₂, hi₂⟩ := exists_image_eq_bend one_pos
    (div_pos (sub_pos.2 h₆) (sub_pos.2 h₇)) hδ' (hv' s₂ (Or.inr rfl)) s₂
  rw [image_bend_pile_upper a b c h₄ h₅ h₇] at hi₂
  have e₁ : ψ₁ 0 = 0 := by
    rw [he₁ 0 fun h => by linarith [h.1], bend_of_le h₁.le]
    field_simp
    ring
  have e₂ : ψ₁ 1 = s₃ := by
    have h : r₂ - r₁ ≠ 0 := (sub_pos.2 h₂).ne'
    rw [he₁ 1 fun h => by linarith [h.2], bend_of_ge (by linarith), hs₃]
    field_simp
    ring
  have e₃ : ψ₂ 0 = 0 := by
    rw [he₂ 0 fun h => by linarith [h.1], bend_of_le (by linarith)]
    ring
  have e₄ : ψ₂ s₃ = 1 := by
    have h : s₃ - s₂ ≠ 0 := (sub_pos.2 h₇).ne'
    rw [he₂ s₃ fun h => by linarith [h.2], bend_of_ge h₇.le]
    field_simp
    ring
  refine ⟨ψ₂ ∘ ψ₁, hs₂.comp hs₁, fun y => ?_, ?_, ?_, ?_⟩
  · rw [deriv_comp y (hs₂.differentiable (by simp) _) (hs₁.differentiable (by simp) _)]
    exact mul_pos (hd₂ _) (hd₁ _)
  · rw [Function.comp_apply, e₁, e₃]
  · rw [Function.comp_apply, e₂, e₄]
  · rw [← hi₂, ← hi₁, image_image]
    rfl

/-- The composite of three flat tangles, the lower two composed first, is a pile. -/
theorem comp_comp_eq_pile (a b c : Set (ℝ × ℝ)) :
    comp c (comp b a) = pile (1 / 4) (1 / 2) 1 a b c := by
  simp only [comp, pile, piece, image_union, image_image]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine image_congr fun x _ => Prod.ext rfl ?_ <;>
    simp only <;> ring

/-- The composite of three flat tangles, the upper two composed first, is a pile. -/
theorem comp_comp_eq_pile' (a b c : Set (ℝ × ℝ)) :
    comp (comp c b) a = pile (1 / 2) (3 / 4) 1 a b c := by
  simp only [comp, pile, piece, image_union, image_image, ← union_assoc]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine image_congr fun x _ => Prod.ext rfl ?_ <;>
    simp only <;> ring

section Assoc

variable (a : FlatTangle m n) (b : FlatTangle k m) (c : FlatTangle l k) {P Q : FlatTangle l n}
  (hP : P.carrier = comp c.carrier (comp b.carrier a.carrier))
  (hQ : Q.carrier = comp (comp c.carrier b.carrier) a.carrier)
include hP hQ

/-- **The surface of the associator.** A motion of the heights sweeps out a cobordism between the
two composites of three flat tangles. -/
theorem exists_cobordism_assoc :
    ∃ φ, IsHeightMotion φ ∧ ∃ S : Cobordism P Q, S.carrier = swept φ P.carrier := by
  rw [comp_comp_eq_pile] at hP
  rw [comp_comp_eq_pile'] at hQ
  obtain ⟨ψ, hs, hd, h₀, h₁, h⟩ := exists_image_pile a b c (r₁ := 1 / 4) (r₂ := 1 / 2)
    (s₁ := 1 / 2) (s₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact exists_cobordism_of_image hs hd h₀ h₁ (by rw [hP, hQ, h])

/-- The surface of the inverse of the associator. -/
theorem exists_cobordism_assoc_symm :
    ∃ φ, IsHeightMotion φ ∧ ∃ S : Cobordism Q P, S.carrier = swept φ Q.carrier := by
  rw [comp_comp_eq_pile] at hP
  rw [comp_comp_eq_pile'] at hQ
  obtain ⟨ψ, hs, hd, h₀, h₁, h⟩ := exists_image_pile a b c (r₁ := 1 / 2) (r₂ := 3 / 4)
    (s₁ := 1 / 4) (s₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact exists_cobordism_of_image hs hd h₀ h₁ (by rw [hP, hQ, h])

end Assoc

/-- The points of a composite. -/
theorem mem_comp_iff {a b : Set (ℝ × ℝ)} {x y : ℝ} :
    (x, y) ∈ comp b a ↔ (x, 2 * y) ∈ a ∨ (x, 2 * y - 1) ∈ b := by
  refine or_congr ⟨?_, fun h => ⟨_, h, Prod.ext rfl (by simp)⟩⟩
    ⟨?_, fun h => ⟨_, h, Prod.ext rfl (by simp)⟩⟩
  · rintro ⟨⟨x', y'⟩, h, h'⟩
    cases h'
    rwa [mul_div_cancel₀ _ two_ne_zero]
  · rintro ⟨⟨x', y'⟩, h, h'⟩
    cases h'
    rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

/-- The points of the vertical segments. -/
theorem mem_vert_iff {x y : ℝ} :
    (x, y) ∈ vert n ↔ y ∈ Icc (0 : ℝ) 1 ∧ ∃ j : ℕ, j < 2 * n ∧ x = j + 1 := by
  simp only [vert, mem_iUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j, s, hs, rfl, rfl⟩
    exact ⟨hs, j, j.2, rfl⟩
  · rintro ⟨hy, j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, y, hy, rfl, rfl⟩

/-- **The surface of the left unitor.** A motion of the heights sweeps out a cobordism from the
composite of vertical segments and a flat tangle above them to the flat tangle. -/
theorem exists_cobordism_comp_vert (a : FlatTangle m n) {P : FlatTangle m n}
    (hP : P.carrier = comp a.carrier (vert n)) :
    ∃ φ, IsHeightMotion φ ∧ ∃ S : Cobordism P a, S.carrier = swept φ P.carrier := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_carrier_iff a
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (show 0 < δ / 4 by linarith)
    (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hη'
  have hmem {x y : ℝ} : (x, y) ∈ P.carrier ↔
      (2 * y ∈ Icc (0 : ℝ) 1 ∧ ∃ j : ℕ, j < 2 * n ∧ x = j + 1) ∨ (x, 2 * y - 1) ∈ a.carrier := by
    rw [hP, mem_comp_iff, mem_vert_iff]
  have hlow {x y : ℝ} (hy : y ∈ Icc 0 (1 / 2 + 2 * η)) :
      (x, y) ∈ P.carrier ↔ ∃ j : ℕ, j < 2 * n ∧ x = j + 1 := by
    refine hmem.trans ⟨fun h' => h'.elim And.right fun h' => ?_, fun h' => ?_⟩
    · exact ((h x _).1 ⟨((isCompact_carrier a).2 _ h').1, by linarith [hy.2]⟩).1 h'
    · rcases le_total (2 * y) 1 with h₃ | h₃
      · exact Or.inl ⟨⟨by linarith [hy.1], h₃⟩, h'⟩
      · exact Or.inr (((h x _).1 ⟨by linarith, by linarith [hy.2]⟩).2 h')
  have hα : 0 < 2 * η / (1 / 2 + η) := by positivity
  obtain ⟨ψ, hs, hd, he, hi⟩ := exists_image_eq_bend (α := 2 * η / (1 / 2 + η)) (β := 2)
    (b := 1 / 2 + η) (T := P.carrier) hα two_pos hη (fun x y hy y' hy' h' =>
      (hlow ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).2
        ((hlow ⟨by linarith [hy.1], by linarith [hy.2]⟩).1 h')) (2 * η)
  have hα' (y : ℝ) : 2 * η + 2 * η / (1 / 2 + η) * (y - (1 / 2 + η)) =
      2 * η / (1 / 2 + η) * y := by
    field_simp
    ring
  refine exists_cobordism_of_image hs hd ?_ ?_ (hi.trans ?_)
  · rw [he 0 fun h => by linarith [h.1], bend_of_le (by linarith), hα', mul_zero]
  · rw [he 1 fun h => by linarith [h.2], bend_of_ge (by linarith)]
    ring
  · ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y⟩, hy, h'⟩
      cases h'
      have hy₀ : 0 ≤ y := by
        rcases hmem.1 hy with h₃ | h₃
        · linarith [h₃.1.1]
        · linarith [((isCompact_carrier a).2 _ h₃).1]
      rcases le_total y (1 / 2 + η) with h₃ | h₃
      · have h₄ : 2 * η / (1 / 2 + η) * y ≤ 2 * η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          exact mul_le_mul_of_nonneg_left h₃ (by linarith)
        simp only
        rw [bend_of_le h₃, hα']
        exact ((h x' _).1 ⟨by positivity, by linarith⟩).2 ((hlow ⟨hy₀, by linarith⟩).1 hy)
      · have h₄ : 2 * η + 2 * (y - (1 / 2 + η)) = 2 * y - 1 := by ring
        simp only
        rw [bend_of_ge h₃, h₄]
        exact (hmem.1 hy).resolve_left fun h₅ => by linarith [h₅.1.2]
    · intro hz
      have hz' := (isCompact_carrier a).2 _ hz
      rcases le_total z (2 * η) with h₃ | h₃
      · have h₄ : z / (2 * η / (1 / 2 + η)) ≤ 1 / 2 + η := by
          rw [div_le_iff₀ hα, mul_div_cancel₀ _ (by positivity)]
          exact h₃
        refine ⟨(x, z / (2 * η / (1 / 2 + η))), (hlow ⟨div_nonneg hz'.1 hα.le, by linarith⟩).2
          (((h x _).1 ⟨hz'.1, by linarith⟩).1 hz), Prod.ext rfl ?_⟩
        simp only
        rw [bend_of_le h₄, hα', mul_div_cancel₀ _ hα.ne']
      · refine ⟨(x, (z + 1) / 2), hmem.2 (Or.inr ?_), Prod.ext rfl ?_⟩
        · rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
        · simp only
          rw [bend_of_ge (by linarith)]
          ring

/-- **The surface of the right unitor.** A motion of the heights sweeps out a cobordism from the
composite of a flat tangle and vertical segments above it to the flat tangle. -/
theorem exists_cobordism_vert_comp (a : FlatTangle m n) {P : FlatTangle m n}
    (hP : P.carrier = comp (vert m) a.carrier) :
    ∃ φ, IsHeightMotion φ ∧ ∃ S : Cobordism P a, S.carrier = swept φ P.carrier := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_mem_carrier_iff a
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (show 0 < δ / 4 by linarith)
    (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hη'
  have hmem {x y : ℝ} : (x, y) ∈ P.carrier ↔
      (x, 2 * y) ∈ a.carrier ∨ 2 * y - 1 ∈ Icc (0 : ℝ) 1 ∧ ∃ j : ℕ, j < 2 * m ∧ x = j + 1 := by
    rw [hP, mem_comp_iff, mem_vert_iff]
  have hhigh {x y : ℝ} (hy : y ∈ Icc (1 / 2 - 2 * η) 1) :
      (x, y) ∈ P.carrier ↔ ∃ j : ℕ, j < 2 * m ∧ x = j + 1 := by
    refine hmem.trans ⟨fun h' => h'.elim (fun h' => ?_) And.right, fun h' => ?_⟩
    · exact ((h x _).2 ⟨by linarith [hy.1], ((isCompact_carrier a).2 _ h').2⟩).1 h'
    · rcases le_total (2 * y) 1 with h₃ | h₃
      · exact Or.inl (((h x _).2 ⟨by linarith [hy.1], h₃⟩).2 h')
      · exact Or.inr ⟨⟨by linarith, by linarith [hy.2]⟩, h'⟩
  have hβ : 0 < 2 * η / (1 / 2 + η) := by positivity
  obtain ⟨ψ, hs, hd, he, hi⟩ := exists_image_eq_bend (α := 2) (β := 2 * η / (1 / 2 + η))
    (b := 1 / 2 - η) (T := P.carrier) two_pos hβ hη (fun x y hy y' hy' h' =>
      (hhigh ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).2
        ((hhigh ⟨by linarith [hy.1], by linarith [hy.2]⟩).1 h')) (1 - 2 * η)
  have hβ' (y : ℝ) : 1 - 2 * η + 2 * η / (1 / 2 + η) * (y - (1 / 2 - η)) =
      1 - 2 * η / (1 / 2 + η) * (1 - y) := by
    field_simp
    ring
  refine exists_cobordism_of_image hs hd ?_ ?_ (hi.trans ?_)
  · rw [he 0 fun h => by linarith [h.1], bend_of_le (by linarith)]
    ring
  · rw [he 1 fun h => by linarith [h.2], bend_of_ge (by linarith), hβ', sub_self, mul_zero,
      sub_zero]
  · ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y⟩, hy, h'⟩
      cases h'
      have hy₁ : y ≤ 1 := by
        rcases hmem.1 hy with h₃ | h₃
        · linarith [((isCompact_carrier a).2 _ h₃).2]
        · linarith [h₃.1.2]
      rcases le_total y (1 / 2 - η) with h₃ | h₃
      · have h₄ : 1 - 2 * η + 2 * (y - (1 / 2 - η)) = 2 * y := by ring
        simp only
        rw [bend_of_le h₃, h₄]
        exact (hmem.1 hy).resolve_right fun h₅ => by linarith [h₅.1.1]
      · have h₄ : 2 * η / (1 / 2 + η) * (1 - y) ≤ 2 * η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h₅ : 0 ≤ 2 * η / (1 / 2 + η) * (1 - y) := mul_nonneg hβ.le (by linarith)
        simp only
        rw [bend_of_ge h₃, hβ']
        exact ((h x' _).2 ⟨by linarith, by linarith⟩).2 ((hhigh ⟨by linarith, hy₁⟩).1 hy)
    · intro hz
      have hz' := (isCompact_carrier a).2 _ hz
      rcases le_total (1 - 2 * η) z with h₃ | h₃
      · have h₄ : (1 - z) / (2 * η / (1 / 2 + η)) ≤ 1 / 2 + η := by
          rw [div_le_iff₀ hβ, mul_div_cancel₀ _ (by positivity)]
          linarith
        have h₅ : 0 ≤ (1 - z) / (2 * η / (1 / 2 + η)) :=
          div_nonneg (sub_nonneg.2 hz'.2) hβ.le
        refine ⟨(x, 1 - (1 - z) / (2 * η / (1 / 2 + η))), (hhigh ⟨by linarith, by linarith⟩).2
          (((h x _).2 ⟨by linarith, hz'.2⟩).1 hz), Prod.ext rfl ?_⟩
        simp only
        rw [bend_of_ge (by linarith), hβ', sub_sub_cancel, mul_div_cancel₀ _ hβ.ne',
          sub_sub_cancel]
      · refine ⟨(x, z / 2), hmem.2 (Or.inl ?_), Prod.ext rfl ?_⟩
        · rwa [mul_div_cancel₀ _ two_ne_zero]
        · simp only
          rw [bend_of_le (by linarith)]
          ring

end ComplementaryLemmas.IsotopyTrace
