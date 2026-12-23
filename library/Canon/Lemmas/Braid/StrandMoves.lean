import Canon.Lemmas.Braid.StrandLayer

/-!
# The elementary moves of braid words, on geometric braids

The three elementary moves of braid words are realised on the geometric braids of the words: the
cancellation of a letter against its inverse, the exchange of two far generators, and the braid
relation between two neighbouring generators. In each case the two words are layered with
respect to a common ranking of the strands and have the same permutation, so that the strands of
`u ++ x` are carried to the strands of `u ++ y` in three steps along which the configurations at
every depth keep their order pattern (`Braid.sameOrderPattern_tail`).

## Main definitions

* `Braid.tailLayeredStrand u x ρ m`: the strands of `u ++ x`, separated below the depth
  `u.length` according to the ranking `ρ` of the end points of `u`.

## Main results

* `Braid.sameOrderPattern_tail`: the three steps for two layered tails `x`, `y` after a common
  beginning `u`.
* `Braid.strictLayered_cancel`, `Braid.strictLayered_far`, `Braid.strictLayered_braid`: the
  rankings for the three elementary moves.
-/

open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-- Relabelling the points of two configurations by an injective map keeps the order pattern. -/
theorem SameOrderPattern.comp_injective {ι κ : Type*} {p q : ι → ℂ} (h : SameOrderPattern p q)
    {f : κ → ι} (hf : Function.Injective f) :
    SameOrderPattern (fun k => p (f k)) (fun k => q (f k)) :=
  fun k k' hk => h (f k) (f k') fun e => hk (hf e)

/-- The strands of the word `u ++ x` with the part below the depth `u.length` separated: the
strand that starts at `k` is pushed back there by the rank of the end point of its part in `u`
times the separating bump of length `m`. -/
noncomputable def tailLayeredStrand (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) (t : ℝ) : ℂ :=
  ⟨(strand (u ++ x) k t).re,
    (strand (u ++ x) k t).im + ρ (strandPerm u k) * layerBump m (t - u.length)⟩

@[simp]
theorem tailLayeredStrand_re (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) (t : ℝ) : (tailLayeredStrand u x ρ m k t).re = (strand (u ++ x) k t).re :=
  rfl

@[simp]
theorem tailLayeredStrand_im (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) (t : ℝ) : (tailLayeredStrand u x ρ m k t).im =
      (strand (u ++ x) k t).im + ρ (strandPerm u k) * layerBump m (t - u.length) :=
  rfl

/-- Down to the depth `u.length` the separated strands of `u ++ x` are the strands of `u`. -/
theorem tailLayeredStrand_of_le (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) {t : ℝ} (ht : t ≤ u.length) : tailLayeredStrand u x ρ m k t = strand u k t := by
  apply Complex.ext
  · rw [tailLayeredStrand_re, strand_append_of_le u x k ht]
  · rw [tailLayeredStrand_im, strand_append_of_le u x k ht,
      layerBump_of_nonpos m (sub_nonpos.2 ht), mul_zero, add_zero]

/-- From the depth `u.length` on the separated strands of `u ++ x` are the separated strands of
`x`, moved down by `u.length`. -/
theorem tailLayeredStrand_of_ge (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) {t : ℝ} (ht : (u.length : ℝ) ≤ t) :
    tailLayeredStrand u x ρ m k t = layeredStrand x ρ m (strandPerm u k) (t - u.length) := by
  apply Complex.ext
  · rw [tailLayeredStrand_re, strand_append_of_ge u x k ht, layeredStrand_re]
  · rw [tailLayeredStrand_im, strand_append_of_ge u x k ht, layeredStrand_im]

/-- The separated strands are smooth curves. -/
theorem contDiff_tailLayeredStrand (u x : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) : ContDiff ℝ ∞ (tailLayeredStrand u x ρ m k) := by
  have h1 : ContDiff ℝ ∞ fun t => (strand (u ++ x) k t).re :=
    Complex.reCLM.contDiff.comp (contDiff_strand (u ++ x) k)
  have h2 : ContDiff ℝ ∞ fun t => (strand (u ++ x) k t).im :=
    Complex.imCLM.contDiff.comp (contDiff_strand (u ++ x) k)
  have h3 : ContDiff ℝ ∞ fun t : ℝ => layerBump m (t - u.length) :=
    (contDiff_layerBump m).comp (contDiff_id.sub contDiff_const)
  have h4 : ContDiff ℝ ∞ fun t : ℝ =>
      (strand (u ++ x) k t).im + ρ (strandPerm u k) * layerBump m (t - u.length) :=
    h2.add (contDiff_const.mul h3)
  have h5 : tailLayeredStrand u x ρ m k = fun t =>
      ((strand (u ++ x) k t).re : ℂ) +
        (((strand (u ++ x) k t).im + ρ (strandPerm u k) * layerBump m (t - u.length) : ℝ) : ℂ) *
          Complex.I := by
    funext t
    apply Complex.ext <;> simp
  rw [h5]
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h4).mul contDiff_const)

/-- **The three steps.** Let `x` and `y` be two words of at most `m` letters, `m ≥ 2`, that are
layered with respect to the same ranking `ρ` and have the same permutation, and let `u` be any
word. At every depth, the strands of `u ++ x` have the same order pattern as their separated
version, the separated strands of `u ++ x` have the same order pattern as those of `u ++ y`, and
these have the same order pattern as the strands of `u ++ y`. -/
theorem sameOrderPattern_tail (u : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) {m : ℕ} (hxm : x.length ≤ m) (hym : y.length ≤ m)
    (hm2 : 2 ≤ m) (t : ℝ) :
    SameOrderPattern (fun k => strand (u ++ x) k t) (fun k => tailLayeredStrand u x ρ m k t) ∧
    SameOrderPattern (fun k => tailLayeredStrand u x ρ m k t)
      (fun k => tailLayeredStrand u y ρ m k t) ∧
    SameOrderPattern (fun k => tailLayeredStrand u y ρ m k t) (fun k => strand (u ++ y) k t) := by
  rcases le_or_gt t u.length with ht | ht
  · have h1 : (fun k => strand (u ++ x) k t) = fun k => strand u k t :=
      funext fun k => strand_append_of_le u x k ht
    have h2 : (fun k => strand (u ++ y) k t) = fun k => strand u k t :=
      funext fun k => strand_append_of_le u y k ht
    have h3 : (fun k => tailLayeredStrand u x ρ m k t) = fun k => strand u k t :=
      funext fun k => tailLayeredStrand_of_le u x ρ m k ht
    have h4 : (fun k => tailLayeredStrand u y ρ m k t) = fun k => strand u k t :=
      funext fun k => tailLayeredStrand_of_le u y ρ m k ht
    rw [h1, h2, h3, h4]
    have h := sameOrderPattern_self (strand_injective u t)
    exact ⟨h, h, h⟩
  · have h1 : (fun k => strand (u ++ x) k t) =
        fun k => strand x (strandPerm u k) (t - u.length) :=
      funext fun k => strand_append_of_ge u x k ht.le
    have h2 : (fun k => strand (u ++ y) k t) =
        fun k => strand y (strandPerm u k) (t - u.length) :=
      funext fun k => strand_append_of_ge u y k ht.le
    have h3 : (fun k => tailLayeredStrand u x ρ m k t) =
        fun k => layeredStrand x ρ m (strandPerm u k) (t - u.length) :=
      funext fun k => tailLayeredStrand_of_ge u x ρ m k ht.le
    have h4 : (fun k => tailLayeredStrand u y ρ m k t) =
        fun k => layeredStrand y ρ m (strandPerm u k) (t - u.length) :=
      funext fun k => tailLayeredStrand_of_ge u y ρ m k ht.le
    rw [h1, h2, h3, h4]
    have hinj : Function.Injective (strandPerm u) := (strandPerm u).injective
    exact ⟨(sameOrderPattern_strand_layeredStrand hx m _).comp_injective hinj,
      (sameOrderPattern_layeredStrand hx hy hperm hxm hym hm2 _).comp_injective hinj,
      ((sameOrderPattern_strand_layeredStrand hy m _).symm).comp_injective hinj⟩

/-! ### The rankings of the three elementary moves -/

/-- The ranking for the cancellation of the letter `(i, b)` against its inverse: the strand that
passes behind at both crossings has rank `1`, all the others rank `0`. For a generator this is
the strand that starts at `i`, for the inverse of a generator the strand that starts at
`i + 1`. -/
def cancelRank (i : Fin (n - 1)) (b : Bool) (k : Fin n) : ℤ :=
  if k.val = (bif b then i.val else i.val + 1) then 1 else 0

/-- A letter followed by its inverse is layered with respect to `cancelRank`. -/
theorem strictLayered_cancel (i : Fin (n - 1)) (b : Bool) :
    StrictLayered [(i, b), (i, !b)] (cancelRank i b) := by
  cases b
  · refine ⟨fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, trivial⟩
    · show cancelRank i false k < cancelRank i false k'
      simp only at hk hk'
      rw [cancelRank, cancelRank, cond_false, if_neg (by omega), if_pos hk']
      norm_num
    · show cancelRank i false (BraidGroup.adjSwap n i k') <
        cancelRank i false (BraidGroup.adjSwap n i k)
      simp only at hk hk'
      have e1 : (BraidGroup.adjSwap n i k').val = i.val := adjSwap_val_right i hk'
      have e2 : (BraidGroup.adjSwap n i k).val = i.val + 1 := adjSwap_val_left i hk
      rw [cancelRank, cancelRank, cond_false, if_neg (by omega), if_pos e2]
      norm_num
  · refine ⟨fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, trivial⟩
    · show cancelRank i true k' < cancelRank i true k
      simp only at hk hk'
      rw [cancelRank, cancelRank, cond_true, if_neg (by omega), if_pos hk]
      norm_num
    · show cancelRank i true (BraidGroup.adjSwap n i k) <
        cancelRank i true (BraidGroup.adjSwap n i k')
      simp only at hk hk'
      have e1 : (BraidGroup.adjSwap n i k').val = i.val := adjSwap_val_right i hk'
      have e2 : (BraidGroup.adjSwap n i k).val = i.val + 1 := adjSwap_val_left i hk
      rw [cancelRank, cancelRank, cond_true, if_neg (by omega), if_pos e1]
      norm_num

/-- A letter followed by its inverse does not permute the strands. -/
theorem strandPerm_cancel (i : Fin (n - 1)) (b : Bool) :
    strandPerm [(i, b), (i, !b)] = strandPerm ([] : List (Fin (n - 1) × Bool)) := by
  ext k
  show ((1 * BraidGroup.adjSwap n i * BraidGroup.adjSwap n i : Equiv.Perm (Fin n)) k).val =
    ((1 : Equiv.Perm (Fin n)) k).val
  rw [one_mul, Equiv.Perm.mul_apply, adjSwap_adjSwap, Equiv.Perm.one_apply]

/-- The ranking for the exchange of the far generators `i` and `j`: the two strands that pass
behind have rank `1`, all the others rank `0`. -/
def farRank (i j : Fin (n - 1)) (k : Fin n) : ℤ :=
  if k.val = i.val ∨ k.val = j.val then 1 else 0

/-- The product of two far generators is layered with respect to `farRank`. -/
theorem strictLayered_far {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    StrictLayered [(i, true), (j, true)] (farRank i j) := by
  refine ⟨fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, trivial⟩
  · show farRank i j k' < farRank i j k
    simp only at hk hk'
    have e1 : ¬(k'.val = i.val ∨ k'.val = j.val) := by omega
    rw [farRank, farRank, if_neg e1, if_pos (Or.inl hk)]
    norm_num
  · show farRank i j (BraidGroup.adjSwap n i k') < farRank i j (BraidGroup.adjSwap n i k)
    simp only at hk hk'
    have e1 : (BraidGroup.adjSwap n i k').val = k'.val :=
      adjSwap_val_other i (by omega) (by omega)
    have e2 : (BraidGroup.adjSwap n i k).val = k.val :=
      adjSwap_val_other i (by omega) (by omega)
    have e3 : ¬(k'.val = i.val ∨ k'.val = j.val) := by omega
    rw [farRank, farRank, e1, e2, if_neg e3, if_pos (Or.inr hk)]
    norm_num

/-- The product of two far generators in the other order is layered with respect to the same
ranking. -/
theorem strictLayered_far' {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    StrictLayered [(j, true), (i, true)] (farRank i j) := by
  refine ⟨fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, trivial⟩
  · show farRank i j k' < farRank i j k
    simp only at hk hk'
    have e1 : ¬(k'.val = i.val ∨ k'.val = j.val) := by omega
    rw [farRank, farRank, if_neg e1, if_pos (Or.inr hk)]
    norm_num
  · show farRank i j (BraidGroup.adjSwap n j k') < farRank i j (BraidGroup.adjSwap n j k)
    simp only at hk hk'
    have e1 : (BraidGroup.adjSwap n j k').val = k'.val :=
      adjSwap_val_other j (by omega) (by omega)
    have e2 : (BraidGroup.adjSwap n j k).val = k.val :=
      adjSwap_val_other j (by omega) (by omega)
    have e3 : ¬(k'.val = i.val ∨ k'.val = j.val) := by omega
    rw [farRank, farRank, e1, e2, if_neg e3, if_pos (Or.inl hk)]
    norm_num

/-- The two products of two far generators have the same permutation. -/
theorem strandPerm_far {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    strandPerm [(i, true), (j, true)] = strandPerm [(j, true), (i, true)] := by
  show (1 * BraidGroup.adjSwap n j * BraidGroup.adjSwap n i : Equiv.Perm (Fin n)) =
    1 * BraidGroup.adjSwap n i * BraidGroup.adjSwap n j
  rw [one_mul, one_mul]
  exact (BraidGroup.adjSwap_comm n i j h).symm

/-- The ranking for the braid relation between the generators `i` and `i + 1`: the strand that
starts at `i` passes behind the two others and has rank `1`, the strand that starts at `i + 2`
passes in front of the two others and has rank `-1`, all the others have rank `0`. -/
def braidRank (i : Fin (n - 1)) (k : Fin n) : ℤ :=
  if k.val = i.val then 1 else if k.val = i.val + 2 then -1 else 0

theorem braidRank_of_eq {i : Fin (n - 1)} {k : Fin n} (h : k.val = i.val) : braidRank i k = 1 :=
  if_pos h

theorem braidRank_of_eq_add_one {i : Fin (n - 1)} {k : Fin n} (h : k.val = i.val + 1) :
    braidRank i k = 0 := by
  rw [braidRank, if_neg (by omega), if_neg (by omega)]

theorem braidRank_of_eq_add_two {i : Fin (n - 1)} {k : Fin n} (h : k.val = i.val + 2) :
    braidRank i k = -1 := by
  rw [braidRank, if_neg (by omega), if_pos h]

/-- The word `σ i σ j σ i`, `j = i + 1`, is layered with respect to `braidRank`. -/
theorem strictLayered_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    StrictLayered [(i, true), (j, true), (i, true)] (braidRank i) := by
  refine ⟨fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, trivial⟩
  · show braidRank i k' < braidRank i k
    simp only at hk hk'
    rw [braidRank_of_eq hk, braidRank_of_eq_add_one hk']
    norm_num
  · show braidRank i (BraidGroup.adjSwap n i k') < braidRank i (BraidGroup.adjSwap n i k)
    simp only at hk hk'
    have e1 : (BraidGroup.adjSwap n i k').val = i.val + 2 := by
      rw [adjSwap_val]; split_ifs <;> omega
    have e2 : (BraidGroup.adjSwap n i k).val = i.val := by
      rw [adjSwap_val]; split_ifs <;> omega
    rw [braidRank_of_eq e2, braidRank_of_eq_add_two e1]
    norm_num
  · show braidRank i (BraidGroup.adjSwap n i (BraidGroup.adjSwap n j k')) <
      braidRank i (BraidGroup.adjSwap n i (BraidGroup.adjSwap n j k))
    simp only at hk hk'
    have e1 : (BraidGroup.adjSwap n i (BraidGroup.adjSwap n j k')).val = i.val + 2 := by
      rw [adjSwap_val, adjSwap_val]; split_ifs <;> omega
    have e2 : (BraidGroup.adjSwap n i (BraidGroup.adjSwap n j k)).val = i.val + 1 := by
      rw [adjSwap_val, adjSwap_val]; split_ifs <;> omega
    rw [braidRank_of_eq_add_one e2, braidRank_of_eq_add_two e1]
    norm_num

/-- The word `σ j σ i σ j`, `j = i + 1`, is layered with respect to the same ranking. -/
theorem strictLayered_braid' {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    StrictLayered [(j, true), (i, true), (j, true)] (braidRank i) := by
  refine ⟨fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, trivial⟩
  · show braidRank i k' < braidRank i k
    simp only at hk hk'
    rw [braidRank_of_eq_add_one (k := k) (by omega), braidRank_of_eq_add_two (k := k') (by omega)]
    norm_num
  · show braidRank i (BraidGroup.adjSwap n j k') < braidRank i (BraidGroup.adjSwap n j k)
    simp only at hk hk'
    have e1 : (BraidGroup.adjSwap n j k').val = i.val + 2 := by
      rw [adjSwap_val]; split_ifs <;> omega
    have e2 : (BraidGroup.adjSwap n j k).val = i.val := by
      rw [adjSwap_val]; split_ifs <;> omega
    rw [braidRank_of_eq e2, braidRank_of_eq_add_two e1]
    norm_num
  · show braidRank i (BraidGroup.adjSwap n j (BraidGroup.adjSwap n i k')) <
      braidRank i (BraidGroup.adjSwap n j (BraidGroup.adjSwap n i k))
    simp only at hk hk'
    have e1 : (BraidGroup.adjSwap n j (BraidGroup.adjSwap n i k')).val = i.val + 1 := by
      rw [adjSwap_val, adjSwap_val]; split_ifs <;> omega
    have e2 : (BraidGroup.adjSwap n j (BraidGroup.adjSwap n i k)).val = i.val := by
      rw [adjSwap_val, adjSwap_val]; split_ifs <;> omega
    rw [braidRank_of_eq e2, braidRank_of_eq_add_one e1]
    norm_num

/-- The two sides of the braid relation have the same permutation. -/
theorem strandPerm_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    strandPerm [(i, true), (j, true), (i, true)] =
      strandPerm [(j, true), (i, true), (j, true)] := by
  show (1 * BraidGroup.adjSwap n i * BraidGroup.adjSwap n j * BraidGroup.adjSwap n i :
      Equiv.Perm (Fin n)) =
    1 * BraidGroup.adjSwap n j * BraidGroup.adjSwap n i * BraidGroup.adjSwap n j
  rw [one_mul, one_mul]
  exact BraidGroup.adjSwap_braid n i j h

end Braid
