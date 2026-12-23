/-
Gains of two discs that exclude each other.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Profiles
import Canon.JonesUnknot.Proofs.Halves.Masks
import Canon.JonesUnknot.Proofs.Halves.ProfileSymmetry

/-!
# Opposed gains

If a strand gains something in one disc of a diagram with the least number of crossings, it loses as
much in the other disc.  So certain blocks of the profiles of two discs exclude each other, also
when one of the discs is replaced by one of its pictures.

* `RefinedNotions.JonesUnknot.Disc.IsGrown.hasGain_turn`: the gains of the pictures of a disc.
* `RefinedNotions.JonesUnknot.Draws.not_hasGain`: the blocks that exclude each other.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.shrinks_of_testBit_beside`: gains that exclude a disc.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

open Lanes

/-- The numbers that belong to a block. -/
theorem block_digits {a b c d u : ℕ} (hb : b < 4) (hc : c < 2) (hd : d < 8)
    (hu : 64 * a + 16 * b + 8 * c + d = u) :
    u / 8 % 2 = c ∧ u / 64 = a ∧ u / 16 % 4 = b ∧ u % 8 = d := by
  omega

/-- The region before the end `m - g`, counted from the other side. -/
theorem sub_mod_cases {g m : ℕ} (hg : g < m) :
    m - g = (m - g) % m ∨ m - g = (m - g) % m + m := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · exact Or.inr (by simp)
  · exact Or.inl (Nat.mod_eq_of_lt (by omega)).symm

namespace Disc

variable {A : Disc} {M s u : ℕ}

/-- The block of a disc with `m` arcs on its rim that belongs to the block `u` of its picture
`s`. -/
def turnedBlock (m s u : ℕ) : ℕ :=
  let e := (u / 64 + s / 4) % m
  let g := (u % 8 + s / 4) % m
  if s / 2 % 2 = 1 then
    64 * (m - 1 - e) + 16 * (u / 16 % 4) + 8 * ((u / 8 + s + 1) % 2) + (m - g) % m
  else 64 * e + 16 * (u / 16 % 4) + 8 * ((u / 8 + s) % 2) + g

/-- The block that a disc cannot have if the other disc of a diagram has the block `u` and there are
`m` arcs between them. -/
def opposed (m u : ℕ) : ℕ :=
  64 * (m - 1 - u / 64) + 16 * (3 - u / 16 % 4) + 8 * (u / 8 % 2) + (m - u % 8) % m

/-- **The gains of the pictures of a disc.** -/
theorem IsGrown.hasGain_turn (hA : A.IsGrown M) (h8 : A.rim.length ≤ 8)
    (hu : u < 64 * A.rim.length) (hu' : u % 8 < A.rim.length)
    (h : A.HasGain (turnedBlock A.rim.length s u)) : (A.turn s).HasGain u := by
  obtain ⟨e, he⟩ : ∃ e, (u / 64 + s / 4) % A.rim.length = e := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, (u % 8 + s / 4) % A.rim.length = g := ⟨_, rfl⟩
  have h0 : 0 < A.rim.length := by omega
  have he' : e < A.rim.length := he ▸ Nat.mod_lt _ h0
  have hg' : g < A.rim.length := hg ▸ Nat.mod_lt _ h0
  have ht := Nat.mod_lt (u / 16) four_pos
  have ho : ∀ n, n % 2 < 2 := fun n => Nat.mod_lt n two_pos
  have hnot : ∀ n, (n = 0 ∨ n = 1) → (!(1 - n == 1)) = (n == 1) := by
    rintro _ (rfl | rfl) <;> rfl
  have hn := hnot _ (Nat.mod_two_eq_zero_or_one (u / 8))
  have hs := Nat.mod_two_eq_zero_or_one s
  refine ⟨by rwa [length_rim_turn], by rwa [length_rim_turn], Gains.rotate ?_ ?_⟩
  · rw [← gains_mod, length_rim_picture, he, hg]
    obtain ⟨-, -, h⟩ := h
    simp only [turnedBlock, he, hg] at h
    split_ifs at h with hf
    · obtain ⟨h1, h2, h3, h4⟩ := block_digits ht (ho (u / 8 + s + 1))
        ((Nat.mod_lt (A.rim.length - g) h0).trans_le h8) rfl
      rw [h1, h2, h3, h4] at h
      have h5 := hA.gains_turnOver (h.of_eq (Or.inl rfl) ((sub_mod_cases hg').imp_right Or.inl))
        (by omega) (by omega) (by omega)
      rw [show A.rim.length - 1 - (A.rim.length - 1 - e) = e by omega,
        show A.rim.length - (A.rim.length - g) = g by omega] at h5
      rw [show (s / 2 % 2 == 1) = true from beq_iff_eq.2 hf]
      rcases hs with hs | hs <;> rw [hs]
      · rw [show (u / 8 + s + 1) % 2 = 1 - u / 8 % 2 by omega, hn] at h5
        exact h5
      · rw [show (u / 8 + s + 1) % 2 = u / 8 % 2 by omega] at h5
        exact Bool.not_not (u / 8 % 2 == 1) ▸ h5.mirror
    · obtain ⟨h1, h2, h3, h4⟩ := block_digits ht (ho (u / 8 + s)) (hg'.trans_le h8) rfl
      rw [h1, h2, h3, h4] at h
      rw [show (s / 2 % 2 == 1) = false from beq_eq_false_iff_ne.2 hf]
      rcases hs with hs | hs <;> rw [hs]
      · rwa [show (u / 8 + s) % 2 = u / 8 % 2 by omega] at h
      · rw [show (u / 8 + s) % 2 = 1 - u / 8 % 2 by omega] at h
        exact hn ▸ h.mirror
  · have h1 := hA.isWellFormed
    cases s / 2 % 2 == 1 <;> cases s % 2 == 1
    exacts [h1, h1.mirror, h1.turnOver, h1.mirror.turnOver]

end Disc

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}
  {M M' s u : ℕ}

/-- **The two discs of a diagram do not have opposed gains.** -/
theorem Draws.not_hasGain_opposed (h : Draws K A B) (hB : B.IsGrown M) (h8 : A.rim.length ≤ 8)
    (hu : A.HasGain u) : ¬ B.HasGain (Disc.opposed A.rim.length u) := fun ⟨_, _, hv⟩ => by
  obtain ⟨h1, h2, hu⟩ := hu
  have h3 := Nat.mod_lt (A.rim.length - u % 8) (Nat.zero_lt_of_lt h2)
  obtain ⟨e1, e2, e3, e4⟩ := block_digits (a := A.rim.length - 1 - u / 64)
    (b := 3 - u / 16 % 4) (by omega) (Nat.mod_lt (u / 8) two_pos) (h3.trans_le h8) rfl
  rw [Disc.opposed, e1, e2, e3, e4] at hv
  have h4 := hv.of_eq (g' := A.rim.length - u % 8) (Or.inl rfl) (by
    rw [h.length_rim]
    exact (sub_mod_cases h2).imp_right Or.inl)
  have h5 := h.add_nonpos hB (by omega) h2 hu h4
  omega

/-- **A disc and a picture of another one** that have opposed gains are not the two discs of a
diagram. -/
theorem Draws.not_hasGain (h : Draws K A (B.turn s)) (hA : A.IsGrown M) (hB : B.IsGrown M')
    (h8 : A.rim.length ≤ 8) (hu : u < 64 * A.rim.length) (hu' : u % 8 < A.rim.length)
    (h1 : A.HasGain (Disc.turnedBlock A.rim.length (Disc.facing A.rim.length s) u)) :
    ¬ B.HasGain (Disc.opposed A.rim.length u) := by
  have h2 := (draws_turn_iff.1 h).not_hasGain_opposed hB (by rwa [Disc.length_rim_turn])
    (hA.hasGain_turn h8 hu hu' h1)
  rwa [Disc.length_rim_turn] at h2

/-- The lanes in which a strand gains something at a region beside its own end, for discs with `m`
arcs on their rims. -/
def Profiles.beside (N m x : ℕ) : ℕ :=
  low N ((List.range (2 * m)).foldr (fun i y => (fun u => x >>> ((u + i / 2) * N) |||
    x >>> ((u + (i / 2 + 1) % m) * N) ||| y) (64 * (i / 2) + 32 + 8 * (i % 2))) 0)

/-- **These discs are no parts of diagrams with the least number of crossings.** -/
theorem Disc.IsGrown.shrinks_of_testBit_beside {N j x : ℕ} (hA : A.IsGrown M)
    (h8 : A.rim.length ≤ 8) (hx : ∀ u < 512, u ∈ blocks N j x → A.HasGain u)
    (h : (Profiles.beside N A.rim.length x).testBit j) : A.Shrinks := by
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < 2 * A.rim.length) → 0 ∈ blocks N j (l.foldr (fun i y =>
      (fun u => x >>> ((u + i / 2) * N) ||| x >>> ((u + (i / 2 + 1) % A.rim.length) * N) ||| y)
        (64 * (i / 2) + 32 + 8 * (i % 2))) 0) → ∃ u e g, u ∈ blocks N j x ∧ u < 512 ∧
          u / 16 % 4 = 2 ∧ u / 64 = e ∧ u % 8 = g ∧ (g = e ∨ g = (e + 1) % A.rim.length) := by
    intro l
    induction l with
    | nil => exact fun _ h => absurd h (by simp [mem_blocks])
    | cons i l ih =>
      intro hl h
      have he := hl i List.mem_cons_self
      have he' := Nat.mod_lt (i / 2 + 1) (show 0 < A.rim.length by omega)
      have h1 : ∀ g < 8, 64 * (i / 2) + 32 + 8 * (i % 2) + g < 512 ∧ _ := fun g hg =>
        ⟨by omega, block_digits (a := i / 2) (b := 2) (by norm_num) (Nat.mod_lt i two_pos) hg rfl⟩
      simp only [List.foldr_cons, mem_blocks_or, mem_blocks_shiftRight, zero_add] at h
      rcases h with (h | h) | h
      · obtain ⟨h0, -, h1, h2, h3⟩ := h1 (i / 2) (by omega)
        exact ⟨_, _, _, h, h0, h2, h1, h3, Or.inl rfl⟩
      · obtain ⟨h0, -, h1, h2, h3⟩ := h1 _ (he'.trans_le h8)
        exact ⟨_, _, _, h, h0, h2, h1, h3, Or.inr rfl⟩
      · exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) h
  rw [Profiles.beside, testBit_low, Bool.and_eq_true] at h
  obtain ⟨u, e, g, h1, h2, h3, rfl, rfl, h4⟩ := key _ (fun i hi => List.mem_range.1 hi)
    (by rw [mem_blocks, zero_mul, zero_add]; exact h.2)
  obtain ⟨h5, h6, h7⟩ := hx u h2 h1
  rw [h3] at h7
  rcases h4 with h4 | h4
  · exact hA.shrinks_of_gains h7 (by norm_num) (Or.inl h4)
  · refine hA.shrinks_of_gains (g := u / 64 + 1) (t := 1) (h7.of_eq (Or.inl rfl) ?_) one_pos
      (Or.inr rfl)
    rcases Nat.lt_or_ge (u / 64 + 1) A.rim.length with h9 | h9
    · rw [Nat.mod_eq_of_lt h9] at h4
      omega
    · rw [show u / 64 + 1 = A.rim.length by omega, Nat.mod_self] at h4
      omega

end RefinedNotions.JonesUnknot
