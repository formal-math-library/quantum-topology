import Canon.Lemmas.DefectTQFT.AGS.BoundaryWord
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# The boundary of the standard rose with handles

In the standard rose of genus `g` the four directions of the `i`-th handle are at the consecutive
positions `4i+1, …, 4i+4`, and the word `∏ a b⁻¹ a⁻¹ b` runs along the only boundary circle.

## Main definitions

* `DefectTQFT.handlePosition g`: the positions of the letters.
* `DefectTQFT.handleBoundary g`: the boundary word as a list of letters.

## Main results

* `DefectTQFT.isBoundaryWord_handleBoundary`.
-/

open FreeGroup

namespace DefectTQFT

variable {g : ℕ}

/-- The position of a letter in the standard rose with `g` handles. -/
def handlePosition (g : ℕ) (x : Fin (2 * g) × Bool) : ℤ :=
  ((4 * ((x.1 : ℕ) / 2) + (x.1 : ℕ) % 2 + (if x.2 then 0 else 2) + 1 : ℕ) : ℤ)

/-- The letter at a place of the boundary word. -/
def handleLetter (g : ℕ) (j : Fin (4 * g)) : Fin (2 * g) × Bool :=
  (⟨2 * ((j : ℕ) / 4) + (j : ℕ) % 2, by have := j.isLt; omega⟩,
    decide ((j : ℕ) % 4 = 0 ∨ (j : ℕ) % 4 = 3))

/-- The letters of the loop around the base point of the standard rose. -/
def handleBoundary (g : ℕ) : List (Fin (2 * g) × Bool) := List.ofFn (handleLetter g)

/-- Different letters have different positions. -/
theorem handlePosition_injective : Function.Injective (handlePosition g) := by
  rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, t⟩ h
  cases s <;> cases t <;> simp [handlePosition] at h ⊢ <;> omega

/-- The position of a letter of the boundary word. -/
theorem handlePosition_handleLetter (j : Fin (4 * g)) :
    handlePosition g (handleLetter g j) =
      4 * ((j : ℕ) / 4) + if (j : ℕ) % 4 = 0 then 1 else 5 - ((j : ℕ) % 4 : ℕ) := by
  simp [handlePosition, handleLetter]
  split_ifs <;> omega

/-- The position of the opposite end of a letter of the boundary word. -/
theorem handlePosition_letterInv_handleLetter (j : Fin (4 * g)) :
    handlePosition g (letterInv (handleLetter g j)) =
      4 * ((j : ℕ) / 4) + if (j : ℕ) % 4 = 3 then 4 else 3 - ((j : ℕ) % 4 : ℕ) := by
  simp [handlePosition, handleLetter]
  split_ifs <;> omega

/-- The position after the end of a letter of the boundary is that of the next letter. -/
theorem handlePosition_next {j k : Fin (4 * g)} (h : (k : ℕ) = (j + 1) % (4 * g)) :
    handlePosition g (handleLetter g k) =
      handlePosition g (letterInv (handleLetter g j)) % (4 * g : ℤ) + 1 := by
  have hj := j.isLt
  rw [handlePosition_handleLetter, handlePosition_letterInv_handleLetter]
  rcases Nat.lt_or_ge ((j : ℕ) + 1) (4 * g) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    rw [h, Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)]
    split_ifs <;> omega
  · rw [show (j : ℕ) + 1 = 4 * g by omega, Nat.mod_self] at h
    rw [h, if_pos rfl, if_pos (by omega)]
    push_cast
    rw [show 4 * (((j : ℕ) : ℤ) / 4) + 4 = 4 * g by omega, Int.emod_self]
    rfl

/-- Every letter occurs in the boundary word. -/
theorem exists_handleLetter (x : Fin (2 * g) × Bool) : ∃ j, handleLetter g j = x := by
  obtain ⟨⟨m, hm⟩, s⟩ := x
  refine ⟨⟨4 * (m / 2) + (if m % 2 = 0 then (if s then 0 else 2) else (if s then 3 else 1)),
    by split_ifs <;> omega⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> cases s <;>
    simp [handleLetter, Prod.ext_iff, Fin.ext_iff, h] <;> omega

/-- **The boundary of the standard rose.** -/
theorem isBoundaryWord_handleBoundary (hg : 1 ≤ g) :
    IsBoundaryWord (handlePosition g) (handleBoundary g) 1 := by
  have hlen : (handleBoundary g).length = 4 * g := by simp [handleBoundary]
  have hget : ∀ (j : ℕ) (h : j < (handleBoundary g).length),
      (handleBoundary g)[j] = handleLetter g ⟨j, hlen ▸ h⟩ := fun j h => by simp [handleBoundary]
  have hget2 : ∀ (j : ℕ) (h : j < (handleBoundary g ++ handleBoundary g).length),
      (handleBoundary g ++ handleBoundary g)[j] =
        handleLetter g ⟨j % (4 * g), Nat.mod_lt _ (by omega)⟩ := fun j h => by
    rcases Nat.lt_or_ge j (4 * g) with hj | hj
    · rw [List.getElem_append_left (hlen ▸ hj), hget]
      exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hj).symm)
    · rw [List.length_append, hlen] at h
      rw [List.getElem_append_right (hlen ▸ hj), hget]
      refine congrArg _ (Fin.ext ?_)
      simp only [hlen]
      rw [Nat.mod_eq_sub_mod hj, Nat.mod_eq_of_lt (by omega)]
  have hbound : ∀ x, 0 < handlePosition g x ∧ handlePosition g x ≤ 4 * g := by
    rintro ⟨⟨a, ha⟩, s⟩
    cases s <;> simp [handlePosition] <;> omega
  have hne : ∀ {x y}, x ≠ y → handlePosition g x ≠ handlePosition g y :=
    fun h => handlePosition_injective.ne h
  have sgn : ∀ {a b : ℤ}, a < b → Int.sign (b - a) = 1 := fun h =>
    Int.sign_eq_one_iff_pos.2 (by omega)
  have sgn' : ∀ {a b : ℤ}, b < a → Int.sign (b - a) = -1 := fun h =>
    Int.sign_eq_neg_one_iff_neg.2 (by omega)
  refine ⟨fun x => (hbound x).1, ?_, ?_, fun A a b B hR => ?_, fun b hb x hx => ?_,
    fun a ha x hx => ?_, fun z x y hxy => ?_⟩
  · rw [← List.length_pos_iff, hlen]; omega
  · refine List.isChain_iff_getElem.2 fun j hj => ?_
    rw [hget2, hget2]
    intro h
    simp [handleLetter] at h
    exfalso
    rcases Nat.lt_or_ge (j % (4 * g) + 1) (4 * g) with h' | h'
    · rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt h'] at h
      omega
    · have := Nat.mod_lt j (show 4 * g > 0 by omega)
      rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega),
        show j % (4 * g) + 1 = 4 * g by omega, Nat.mod_self] at h
      omega
  · have hA : A.length + 1 < (handleBoundary g).length := by simp [hR]
    have ha : a = handleLetter g (⟨A.length, by omega⟩ : Fin (4 * g)) := by
      rw [← hget A.length (by omega)]; simp [hR]
    have hb : b = handleLetter g ⟨A.length + 1, by omega⟩ := by
      rw [← hget (A.length + 1) hA]; simp [hR, List.getElem_append_right]
    have e : handlePosition g b = handlePosition g (letterInv a) + 1 := by
      have h := handlePosition_next (j := (⟨A.length, by omega⟩ : Fin (4 * g)))
        (k := (⟨A.length + 1, by omega⟩ : Fin (4 * g))) (Nat.mod_eq_of_lt (by omega)).symm
      rw [← ha, ← hb] at h
      have hb' := hbound b
      have ha' := hbound (letterInv a)
      rcases lt_or_eq_of_le ha'.2 with hlt | heq
      · rwa [Int.emod_eq_of_lt (by omega) hlt] at h
      · rw [heq, Int.emod_self, hb, handlePosition_handleLetter] at h
        simp only at h
        split_ifs at h <;> omega
    have h0 := hbound (letterInv a)
    refine ⟨?_, fun x hxa hxb => ?_⟩
    · rw [orientationSign, sgn (by omega), sgn' (by omega), sub_zero,
        Int.sign_eq_one_iff_pos.2 h0.1]
      rfl
    · rcases lt_or_gt_of_ne (hne hxa) with h | h
      · rw [orientationSign, sgn (by omega), sgn' (by omega), sgn h]; rfl
      · have := hne hxb
        rw [orientationSign, sgn (by omega), sgn (by omega), sgn' h]; rfl
  · have e : handlePosition g b = 1 := by
      simp [handleBoundary, List.head?_eq_getElem?] at hb
      obtain ⟨_, rfl⟩ := hb
      rw [handlePosition_handleLetter]
      simp
    have := hne hx
    have h0 := hbound x
    rw [orientationSign, e, sgn zero_lt_one, sgn (by omega), sgn' h0.1]
    rfl
  · have e : handlePosition g (letterInv a) = 4 * g := by
      simp [handleBoundary, List.getLast?_eq_getElem?] at ha
      obtain ⟨_, rfl⟩ := ha
      rw [handlePosition_letterInv_handleLetter]
      simp only
      split_ifs <;> omega
    have := hne hx
    have h0 := hbound x
    rw [orientationSign, e, sgn' (by omega), sgn h0.1, sgn (by omega)]
    rfl
  · -- the letter at a position, counted modulo the number of letters
    have hdir : ∀ k : ℕ, ∃ u, handlePosition g u = (k % (4 * g) : ℕ) + 1 := fun k => by
      obtain ⟨m, hm, e⟩ : ∃ m, m < 4 * g ∧ m = k % (4 * g) :=
        ⟨_, Nat.mod_lt k (by omega), rfl⟩
      rw [← e]
      refine ⟨(⟨2 * (m / 4) + m % 2, by omega⟩, decide (m % 4 < 2)), ?_⟩
      clear * - hm
      simp [handlePosition]
      split_ifs <;> omega
    choose dir hdir using hdir
    have hdir_ne : ∀ k l, k % (4 * g) ≠ l % (4 * g) → dir k ≠ dir l := fun k l h e => h <| by
      have := congrArg (handlePosition g) e
      rw [hdir, hdir] at this
      exact_mod_cast (by linarith : ((k % (4 * g) : ℕ) : ℤ) = (l % (4 * g) : ℕ))
    have hsurj : ∀ u, ∃ k < 4 * g, dir k = u := fun u => by
      obtain ⟨h1, h2⟩ := hbound u
      refine ⟨((handlePosition g u).toNat - 1), by omega, handlePosition_injective ?_⟩
      rw [hdir, Nat.mod_eq_of_lt (by omega)]
      omega
    have hcorner : ∀ k, IsCorner (handleBoundary g) (dir k) (dir (k + 1)) := by
      intro k
      obtain ⟨⟨j, hj⟩, e⟩ := exists_handleLetter (letterInv (dir k))
      have h2 : j + 1 < (handleBoundary g ++ handleBoundary g).length := by simp [hlen]; omega
      refine ⟨(handleBoundary g ++ handleBoundary g).take j,
        (handleBoundary g ++ handleBoundary g).drop (j + 1 + 1), ?_⟩
      conv_lhs => rw [← List.take_append_drop j (handleBoundary g ++ handleBoundary g),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h2, hget2, hget2]
      congr 2
      · rw [← e]
        exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hj))
      · refine congrArg (· :: _) (handlePosition_injective ?_)
        rw [handlePosition_next (j := ⟨j, hj⟩) rfl, e, hdir]
        simp only [letterInv, Bool.not_not, Prod.mk.eta, hdir]
        rw [Nat.add_mod k 1, Nat.one_mod_eq_one.2 (show 4 * g ≠ 1 by omega)]
        push_cast
        rfl
    obtain ⟨p, n, hp, hn⟩ : ∃ p n, (∀ u, (∀ c ∈ z, u ≠ c) → ∃ k < n, dir (p + k) = u) ∧
        ∀ k < n, ∀ c ∈ z, dir (p + k) ≠ c := by
      rcases z with _ | c
      · exact ⟨0, 4 * g, fun u _ => by simpa using hsurj u, fun _ _ _ h => by simp at h⟩
      obtain ⟨m, hm, rfl⟩ := hsurj c
      refine ⟨m + 1, 4 * g - 1, fun u hu => ?_, fun k hk c hc => ?_⟩
      · obtain ⟨l, hl, rfl⟩ := hsurj u
        have hml : l ≠ m := fun e => hu _ rfl (e ▸ rfl)
        refine ⟨if m < l then l - m - 1 else l + 4 * g - m - 1, by split_ifs <;> omega,
          handlePosition_injective ?_⟩
        rw [hdir, hdir]
        split_ifs with h
        · rw [show m + 1 + (l - m - 1) = l by omega]
        · rw [show m + 1 + (l + 4 * g - m - 1) = l + 4 * g by omega, Nat.add_mod_right]
      · obtain rfl : dir m = c := by simpa using hc
        refine hdir_ne _ _ fun e => ?_
        rw [Nat.mod_eq_of_lt hm] at e
        rcases Nat.lt_or_ge (m + 1 + k) (4 * g) with h | h
        · rw [Nat.mod_eq_of_lt h] at e; omega
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at e; omega
    let Step := fun q r => (IsCorner (handleBoundary g) q r ∨ IsCorner (handleBoundary g) r q) ∧
      ∀ c ∈ z, q ≠ c ∧ r ≠ c
    have hstep : ∀ k, k + 1 < n → Step (dir (p + k)) (dir (p + (k + 1))) ∧
        Step (dir (p + (k + 1))) (dir (p + k)) := fun k hk =>
      ⟨⟨.inl (hcorner _), fun c hc => ⟨hn k (by omega) c hc, hn (k + 1) hk c hc⟩⟩,
        ⟨.inr (hcorner _), fun c hc => ⟨hn (k + 1) hk c hc, hn k (by omega) c hc⟩⟩⟩
    have hpath : ∀ k < n, Relation.ReflTransGen Step (dir (p + 0)) (dir (p + k)) ∧
        Relation.ReflTransGen Step (dir (p + k)) (dir (p + 0)) := by
      intro k hk
      induction k with
      | zero => exact ⟨.refl, .refl⟩
      | succ k ih =>
        obtain ⟨h₁, h₂⟩ := ih (by omega)
        exact ⟨h₁.tail (hstep k hk).1, h₂.head (hstep k hk).2⟩
    obtain ⟨k, hk, rfl⟩ := hp x fun c hc => (hxy c hc).1
    obtain ⟨l, hl, rfl⟩ := hp y fun c hc => (hxy c hc).2
    exact (hpath k hk).2.trans (hpath l hl).1

end DefectTQFT
