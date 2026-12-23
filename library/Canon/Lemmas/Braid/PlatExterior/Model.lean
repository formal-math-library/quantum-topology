/-
The exterior of a plat in space.
-/
import Canon.Lemmas.Braid.PlatWalkPairs
import Canon.Lemmas.Braid.StraightenHomeo
import Canon.Lemmas.Braid.PageTwist

/-!
# The exterior of a plat

A plat on `m + 2 * r` places has `m` free ends at the bottom and at the top and `r` pairs at each
of them.  Its exterior is cut out of a box of `ℂ × ℝ`: below the level `0` it is the box without
round tubes about the vertical lines over `0, …, m - 1` and about `r` closed curves which join the
places `m + 2 i` and `m + 2 i + 1`; above the level `0` it is the image of the same set under the
map of the plane that follows the braid word.

## Main definitions

* `Braid.PlatExterior.slice`: a rectangle with round holes at `0, …, n - 1`.
* `Braid.PlatExterior.solid`: the product of the slice and the interval `[-2, 2]`, the exterior
  of the trivial plat.
* `Braid.PlatExterior.straight`: the exterior of the plat with the empty word.
* `Braid.PlatExterior.twistHomeo`: the map of the plane of a word.
* `Braid.PlatExterior.carrier`: the exterior.

## Main results

* `Braid.PlatExterior.twist_mem_slice_iff`: the map of a word preserves the slice and moves each
  hole rigidly, by a translation and a rotation by a multiple of a half turn.
-/

noncomputable section

open Set

namespace Braid

namespace PlatExterior

open Straighten

variable {n : ℕ}

/-- The rectangle `[-1, n - 1 / 8] × [-3, 3]`. -/
def box (n : ℕ) : Set ℂ :=
  {p | p.re ∈ Icc (-1 : ℝ) (n - 1 / 8) ∧ p.im ∈ Icc (-3 : ℝ) 3}

/-- The rectangle without the open discs of radius `1 / 8` about `0, …, n - 1`. -/
def slice (n : ℕ) : Set ℂ :=
  {p | p ∈ box n ∧ ∀ k : Fin n, 1 / 8 ≤ ‖p - (k.val : ℂ)‖}

/-- The product of the slice and the interval `[-2, 2]`. -/
def solid (n : ℕ) : Set (ℂ × ℝ) :=
  slice n ×ˢ Icc (-2 : ℝ) 2

/-- The point midway between the two places of the pair `i`. -/
def pairCentre (m i : ℕ) : ℝ :=
  m + 2 * i + 1 / 2

/-- The distance from the axis of the curve of the pair `i`, read in its plane. -/
def loopRadius (m i : ℕ) (q : ℂ × ℝ) : ℝ :=
  Real.sqrt ((q.1.re - pairCentre m i) ^ 2 + max 0 (|q.2| - 1) ^ 2)

/-- It is not negative outside the tube about the closed curve of the pair `i`, which consists
of the vertical segments over its two places between the levels `-1` and `1` and of two half
circles. -/
def loopFun (m i : ℕ) (q : ℂ × ℝ) : ℝ :=
  (loopRadius m i q - 1 / 2) ^ 2 + q.1.im ^ 2 - 1 / 64

/-- The exterior of the plat with the empty word. -/
def straight (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | q.1 ∈ box (m + 2 * r) ∧ q.2 ∈ Icc (-2 : ℝ) 2 ∧
    (∀ k : Fin m, 1 / 8 ≤ ‖q.1 - (k.val : ℂ)‖) ∧ ∀ i : Fin r, 0 ≤ loopFun m i q}

/-- The map of the plane of a word whose letters are read from the first at the bottom. -/
def twistHomeo (w : List (Fin (n - 1) × Bool)) : ℂ ≃ₜ ℂ where
  toFun := wordMap w.reverse w.reverse.length
  invFun := wordInv w.reverse w.reverse.length
  left_inv := wordInv_wordMap w.reverse _
  right_inv := wordMap_wordInv w.reverse _
  continuous_toFun := continuous_wordMap _ _
  continuous_invFun :=
    (continuous_wordInv_prod w.reverse).comp (continuous_const.prodMk continuous_id)

/-- The exterior of the plat of a word. -/
def carrier (m r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool)) : Set (ℂ × ℝ) :=
  {q | (q.2 ≤ 0 → q ∈ straight m r) ∧ (0 < q.2 → ((twistHomeo w).symm q.1, q.2) ∈ straight m r)}

/-- The homeomorphism of a word is the whole map of the reversed word. -/
theorem twistHomeo_apply (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    twistHomeo w p = wordMap w.reverse w.reverse.length p :=
  rfl

/-- The homeomorphism of the empty word is the identity. -/
theorem twistHomeo_nil (p : ℂ) : twistHomeo ([] : List (Fin (n - 1) × Bool)) p = p :=
  rfl

/-- The map of a word is the half twist of the last letter followed by the maps of the other
letters. -/
theorem twistHomeo_concat (w : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool) (p : ℂ) :
    twistHomeo (w ++ [a]) p = twistHomeo w (letterMap a 1 p) := by
  rw [twistHomeo_apply, List.reverse_append, List.reverse_singleton, List.singleton_append,
    wordMap_cons_length]
  rfl

/-- The half twist of a letter preserves the rectangle. -/
theorem letterMap_mem_box_iff (a : Fin (n - 1) × Bool) (p : ℂ) :
    letterMap a 1 p ∈ box n ↔ p ∈ box n := by
  by_cases h : 7 / 8 ≤ ‖p - centre a‖
  · rw [letterMap_one_of_le a h]
  have hin : ∀ q : ℂ, ‖q - centre a‖ < 7 / 8 → q ∈ box n := fun q hq => by
    have h1 := (Complex.abs_re_le_norm (q - centre a)).trans hq.le
    have h2 := (Complex.abs_im_le_norm (q - centre a)).trans hq.le
    rw [Complex.sub_re, centre_re, abs_le] at h1
    rw [Complex.sub_im, centre_im, abs_le] at h2
    have h3 := val_add_two_le a
    have h4 : (0 : ℝ) ≤ a.1.val := Nat.cast_nonneg _
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h' : ‖letterMap a 1 p - centre a‖ < 7 / 8 := by
    rw [letterMap, norm_twist_sub]
    exact not_le.1 h
  exact iff_of_true (hin _ h') (hin _ (not_le.1 h))

/-- Near a place the half twist of a letter is a translation, after a half turn at the two places
of the letter. -/
theorem letterMap_sub_eq (a : Fin (n - 1) × Bool) (k : Fin n) {p : ℂ}
    (hp : ‖p - (k.val : ℂ)‖ ≤ 1 / 8) :
    letterMap a 1 p - ((BraidGroup.adjSwap n a.1 k).val : ℂ) =
      (if k.val = a.1.val ∨ k.val = a.1.val + 1 then -1 else 1) * (p - (k.val : ℂ)) := by
  have hc : ‖(k.val : ℂ) - centre a‖ = |(k.val : ℝ) - a.1.val - 1 / 2| := by
    have : (k.val : ℂ) - centre a = (((k.val : ℝ) - a.1.val - 1 / 2 : ℝ) : ℂ) := by
      simp [centre]
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have himg : ((BraidGroup.adjSwap n a.1 k).val : ℂ) = letterMap a 1 (k.val : ℂ) := by
    rw [letterMap_natCast, halfTurn_of_one_le a k le_rfl]
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · have hk' : ‖(k.val : ℂ) - centre a‖ ≤ 1 / 2 := by
      rw [hc]
      rcases hk with h | h <;> rw [h] <;> push_cast <;> norm_num [abs_le]
    have hp' : ‖p - centre a‖ ≤ 5 / 8 := by
      have := norm_sub_le_norm_sub_add_norm_sub p (k.val : ℂ) (centre a)
      linarith
    have he : Complex.exp ((turnAngle a.2 1 : ℂ) * Complex.I) = -1 :=
      exp_turnAngle_of_one_le a.2 le_rfl
    rw [himg, if_pos hk, letterMap, letterMap, twist_of_ge _ hp',
      twist_of_ge _ (hk'.trans (by norm_num)), he]
    ring
  · rw [not_or] at hk
    have hk' : 3 / 2 ≤ ‖(k.val : ℂ) - centre a‖ := by
      rw [hc, le_abs]
      rcases Nat.lt_or_ge k.val a.1.val with h | h
      · exact Or.inr (by linarith [(by exact_mod_cast h : (k.val : ℝ) + 1 ≤ a.1.val)])
      · have h2 : a.1.val + 2 ≤ k.val := by omega
        have h3 : ((a.1.val + 2 : ℕ) : ℝ) ≤ k.val := Nat.cast_le.2 h2
        push_cast at h3
        exact Or.inl (by linarith)
    have hp' : 7 / 8 ≤ ‖p - centre a‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (k.val : ℂ) p (centre a)
      rw [norm_sub_rev (k.val : ℂ) p] at this
      linarith
    rw [himg, if_neg (by tauto), letterMap_one_of_le a hp',
      letterMap_one_of_le a (by linarith), one_mul]

/-- The half twist of a letter preserves the slice. -/
theorem letterMap_mem_slice_iff (a : Fin (n - 1) × Bool) (p : ℂ) :
    letterMap a 1 p ∈ slice n ↔ p ∈ slice n := by
  have key : ∀ (k : Fin n) (q : ℂ), ‖q - (k.val : ℂ)‖ ≤ 1 / 8 →
      ‖letterMap a 1 q - ((BraidGroup.adjSwap n a.1 k).val : ℂ)‖ = ‖q - (k.val : ℂ)‖ :=
    fun k q hq => by
      rw [letterMap_sub_eq a k hq, norm_mul]
      split_ifs <;> simp
  simp only [slice, mem_ofPred_eq, letterMap_mem_box_iff]
  refine and_congr_right fun _ => ⟨fun h k => ?_, fun h k => ?_⟩
  · by_contra hc
    rw [not_le] at hc
    exact absurd (h (BraidGroup.adjSwap n a.1 k)) (by rw [key k p hc.le]; exact not_le.2 hc)
  · by_contra hc
    rw [not_le] at hc
    obtain ⟨j, rfl⟩ := (BraidGroup.adjSwap n a.1).surjective k
    -- the inverse of the half twist is rigid near the hole
    let u : ℂ := (if j.val = a.1.val ∨ j.val = a.1.val + 1 then -1 else 1) *
      (letterMap a 1 p - ((BraidGroup.adjSwap n a.1 j).val : ℂ))
    have hu : ‖u‖ < 1 / 8 := by
      simp only [u, norm_mul]
      split_ifs <;> simpa using hc
    have h1 := letterMap_sub_eq a j (p := (j.val : ℂ) + u) (by simpa using hu.le)
    have h2 : letterMap a 1 ((j.val : ℂ) + u) = letterMap a 1 p := by
      have h3 : (if j.val = a.1.val ∨ j.val = a.1.val + 1 then (-1 : ℂ) else 1) * u =
          letterMap a 1 p - ((BraidGroup.adjSwap n a.1 j).val : ℂ) := by
        simp only [u, ← mul_assoc]
        split_ifs <;> simp
      rw [add_sub_cancel_left, h3] at h1
      linear_combination h1
    have h4 := congrArg (twist (centre a) (-turnAngle a.2 1)) h2
    simp only [letterMap, twist_neg_twist] at h4
    have h5 := h j
    rw [← h4, add_sub_cancel_left] at h5
    linarith

/-- The map of a word preserves the slice and moves each hole rigidly to the place from which
the word fills it. -/
theorem twist_mem_slice_iff (w : List (Fin (n - 1) × Bool)) :
    (∀ p, twistHomeo w p ∈ slice n ↔ p ∈ slice n) ∧
      ∀ k : Fin n, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ p : ℂ, ‖p - (k.val : ℂ)‖ ≤ 1 / 8 →
        twistHomeo w p = (hurwitzPerm (w.map fun a => (a.1.val, a.2)) k.val : ℂ) +
          ε * (p - (k.val : ℂ)) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun p => Iff.rfl, fun k => ⟨1, Or.inl rfl, fun p _ => by
      simp [twistHomeo_nil, hurwitzPerm]⟩⟩
  | append_singleton w a ih =>
    refine ⟨fun p => by rw [twistHomeo_concat, ih.1, letterMap_mem_slice_iff], fun k => ?_⟩
    obtain ⟨ε, hε, h⟩ := ih.2 (BraidGroup.adjSwap n a.1 k)
    refine ⟨ε * (if k.val = a.1.val ∨ k.val = a.1.val + 1 then -1 else 1),
      by rcases hε with rfl | rfl <;> split_ifs <;> simp, fun p hp => ?_⟩
    have h1 := letterMap_sub_eq a k hp
    have hperm : hurwitzPerm ((w ++ [a]).map fun a => (a.1.val, a.2)) k.val =
        hurwitzPerm (w.map fun a => (a.1.val, a.2)) (BraidGroup.adjSwap n a.1 k).val := by
      rw [List.map_append, hurwitzPerm, List.map_append, List.prod_append, Equiv.Perm.mul_apply]
      congr 1
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    rw [twistHomeo_concat, h _ (by
      rw [h1, norm_mul]
      split_ifs <;> simpa using hp), h1, hperm, mul_assoc]

/-- The map of a word preserves the rectangle. -/
theorem twistHomeo_mem_box_iff (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    twistHomeo w p ∈ box n ↔ p ∈ box n := by
  induction w using List.reverseRecOn generalizing p with
  | nil => exact Iff.rfl
  | append_singleton w a ih => rw [twistHomeo_concat, ih, letterMap_mem_box_iff]

/-- The base point lies in the slice. -/
theorem base_mem_slice (hn : 1 ≤ n) : base n ∈ slice n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨⟨?_, ?_⟩, by norm_num [base], by norm_num [base]⟩, fun k => ?_⟩
  · simp only [base]; linarith
  · simp only [base]; linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    norm_num [base, abs_le]

end PlatExterior

end Braid
