/-
The loops of the longitudes of a string link, slid towards the string.
-/
import Canon.Lemmas.LinkHomotopy.Milnor.Exists

/-!
# Sliding the loop of a longitude towards its string

A longitude of a string link runs along an arc, up a parallel of the string, back along the arc and
down a vertical segment.  The parallel may be taken as near to the string as one likes.

## Main results

* `Checks.StringLinkClosure.exists_homotopic_slide`
-/

open Set DiscStringLink LinkHomotopy
open scoped unitInterval

noncomputable section

namespace Checks.StringLinkClosure

variable {n : ℕ} {p : Fin n → ℂ} {b : ℂ} {a : Fin n → C(I, ℂ)} {L : Fin n → ℝ → ℂ × ℝ}

/-- The loop of a longitude is homotopic to the one that follows the parallel at an earlier time of
the slide. -/
theorem exists_homotopic_slide (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1)
    (ha : IsArcSystem p b a) (hb : ‖b‖ = 1) {j : Fin n} {τ : I} (hτ : τ ≠ 1)
    {K : C(I × I, ℂ × ℝ)} (hK : IsParallel L a j τ K) {x : complement L} (l : Path x x)
    (hl : ∀ t : I, (l t : ℂ × ℝ) =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else (b, 4 * (1 - t))) {u v : I} (hu : u ≠ 0) (hv : (v : ℝ) = 1 - u * (1 - τ)) :
    ∃ l' : Path x x, l.Homotopic l' ∧ ∀ t : I, (l' t : ℂ × ℝ) =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * v)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (u, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * v)), 1)
      else (b, 4 * (1 - t)) := by
  have hτ1 : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun e => hτ (Subtype.ext e)
  have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun e => hu (Subtype.ext e.symm)
  have hr : ∀ r : I, 0 < 1 - (r : ℝ) * (1 - u) := fun r => by nlinarith [r.2.1, r.2.2, u.2.2]
  let ρ : C(I, I) := ⟨fun r => ⟨1 - (r : ℝ) * (1 - u), (hr r).le,
    by nlinarith [r.2.1, u.2.2]⟩, by fun_prop⟩
  have hρ0 : ∀ r, ρ r ≠ 0 := fun r e => (hr r).ne' (congrArg Subtype.val e)
  let ν : C(I, ℝ) := ⟨fun r => 1 - (ρ r : ℝ) * (1 - τ), by fun_prop⟩
  have hν : ∀ r, 0 ≤ ν r ∧ ν r < 1 := fun r =>
    ⟨by show 0 ≤ 1 - (ρ r : ℝ) * (1 - τ); nlinarith [(ρ r).2.1, (ρ r).2.2, τ.2.1, τ.2.2],
      sub_lt_self _ (mul_pos (hr r) (sub_pos.2 hτ1))⟩
  have hends : ∀ r, K (ρ r, 0) = (a j (projIcc 0 1 zero_le_one (ν r)), 0) ∧
      K (ρ r, 1) = (a j (projIcc 0 1 zero_le_one (ν r)), 1) := fun r => by
    obtain ⟨w, hw, h0, h1⟩ := hK.ends (ρ r)
    have e : projIcc 0 1 zero_le_one (ν r) = w := by
      rw [show ν r = (w : ℝ) from hw.symm, projIcc_val]
    rw [e]
    exact ⟨h0, h1⟩
  let G : I × I → ℂ × ℝ := fun z =>
    if (z.2 : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * z.2 * ν z.1)), 0)
    else if (z.2 : ℝ) ≤ 1 / 2 then K (ρ z.1, projIcc 0 1 zero_le_one (4 * z.2 - 1))
    else if (z.2 : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * z.2) * ν z.1)), 1)
    else (b, 4 * (1 - z.2))
  have hG : Continuous G := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun z hz => ?_) (by fun_prop)
        (by fun_prop) fun z hz => ?_) (by fun_prop) (by fun_prop) fun z hz => ?_
    · rw [hz]
      norm_num [(ha.2.1 j).1]
    · rw [if_pos (by rw [hz]; norm_num), hz]
      norm_num [(hends z.1).2]
    · rw [if_pos (by rw [hz]; norm_num), hz]
      norm_num [(hends z.1).1]
  have harc : ∀ {s : ℝ}, s < 1 → a j (projIcc 0 1 zero_le_one s) ∈ puncturedDisc p := fun h =>
    Plane.arc_mem_puncturedDisc ha j fun e => absurd (congrArg Subtype.val e) (by
      rw [coe_projIcc]
      exact (max_lt zero_lt_one (lt_of_le_of_lt (min_le_right _ _) h)).ne)
  have hm : ∀ z, G z ∈ complement L := fun z => by
    have h0 := z.2.2.1
    have h1 := z.2.2.2
    obtain ⟨n0, n1⟩ := hν z.1
    simp only [G]
    split_ifs with h2 h3 h4
    · exact face_mem_complement hL (harc (by nlinarith)) (Or.inl rfl)
    · exact hK.mem _ _ (hρ0 _)
    · exact face_mem_complement hL (harc (by nlinarith)) (Or.inr rfl)
    · exact wall_mem_complement hL hp hb ⟨by linarith, by linarith⟩
  have e0 : ρ 0 = 1 := Subtype.ext (by simp [ρ])
  have e1 : ρ 1 = u := Subtype.ext (by simp [ρ])
  have n0 : ν 0 = τ := by simp [ν, e0]
  have n1 : ν 1 = v := by simp [ν, e1, hv]
  have hx : (x : ℂ × ℝ) = (b, 0) := by
    rw [← l.source, hl, if_pos (by norm_num)]
    norm_num [(ha.2.1 j).1]
  have h0 : ∀ r, G (r, 0) = x := fun r => by
    rw [hx]
    simp only [G]
    rw [if_pos (by norm_num)]
    norm_num [(ha.2.1 j).1]
  have h1 : ∀ r, G (r, 1) = x := fun r => by
    rw [hx]
    simp only [G]
    norm_num
  let F : C(I × I, complement L) := ⟨fun z => ⟨G z, hm z⟩, hG.subtype_mk _⟩
  refine ⟨⟨⟨fun t => F (1, t), by fun_prop⟩, Subtype.ext (h0 1), Subtype.ext (h1 1)⟩,
    ⟨{  toContinuousMap := F
        map_zero_left := fun t => Subtype.ext ?_
        map_one_left := fun t => rfl
        prop' := fun r t ht => Subtype.ext ?_ }⟩, fun t => ?_⟩
  · show G (0, t) = l t
    rw [hl]
    simp only [G, e0, n0]
  · show G (r, t) = l t
    rcases ht with rfl | rfl
    · exact (h0 r).trans (congrArg Subtype.val l.source.symm)
    · exact (h1 r).trans (congrArg Subtype.val l.target.symm)
  · show G (1, t) = _
    simp only [G, e1, n1]

end Checks.StringLinkClosure
