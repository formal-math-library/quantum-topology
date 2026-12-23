import Canon.Lemmas.Braid.ShuffleTwist

/-!
# The full twist of a run of strands

Let `s : ℕ → G` be a family in a group whose first `m` members satisfy Artin's braid relations
(`Garside.ArtinFamily s m`), `s i` being the crossing of the strands `i` and `i + 1`. The full
twist of the strands `a, …, a + j` is the square of the half twist of `s a, …, s (a + j - 1)`
(`Garside.fullTwist s a j`).

## Main results

* `Garside.ArtinFamily.fullTwist_succ`: `FT_{k+2} = (FT_{k+1} ⊔ 1) * y_{k+2}`, where `y_{k+2}` is
  the Young–Jucys–Murphy element of the new strand.
-/

namespace Garside

section Monoid

variable {M : Type*} [Monoid M]

/-- The full twist of the strands `a, …, a + j`: the square of the half twist of the `j` members
`s a, …, s (a + j - 1)`. -/
def fullTwist (s : ℕ → M) (a j : ℕ) : M :=
  halfTwist (fun i => s (i + a)) j ^ 2

@[simp]
theorem fullTwist_zero (s : ℕ → M) (a : ℕ) : fullTwist s a 0 = 1 := by
  simp [fullTwist, halfTwist_zero]

/-- The full twist of the strands `0, …, j` is the square of the half twist. -/
theorem fullTwist_zero_left (s : ℕ → M) (j : ℕ) : fullTwist s 0 j = halfTwist s j ^ 2 := rfl

/-- A run of the family shifted by `a` is the run from `a`. -/
theorem ascRun_shiftBy (s : ℕ → M) (a b k : ℕ) :
    ascRun (fun i => s (i + a)) b k = ascRun s (b + a) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ascRun_succ, ih, ascRun_succ, Nat.add_right_comm b k a]

/-- A run of the family shifted by `a` is the run from `a`. -/
theorem descRun_shiftBy (s : ℕ → M) (a b k : ℕ) :
    descRun (fun i => s (i + a)) b k = descRun s (b + a) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descRun_succ, ih, descRun_succ, Nat.add_right_comm b k a]

/-- The Young–Jucys–Murphy element of the family shifted by `a`. -/
theorem jucysMurphy_shiftBy (s : ℕ → M) (a b k : ℕ) :
    jucysMurphy (fun i => s (i + a)) b k = jucysMurphy s (b + a) k := by
  rw [jucysMurphy, descRun_shiftBy, ascRun_shiftBy, jucysMurphy]

end Monoid

section Group

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

namespace ArtinFamily

/-- **The full twist and the Young–Jucys–Murphy elements.** The full twist of the strands
`a, …, a + k + 1` is the full twist of the strands `a, …, a + k` times the element of the strand
`a + k + 1`: `FT_{k+2} = (FT_{k+1} ⊔ 1) * y_{k+2}`. -/
theorem fullTwist_succ (h : ArtinFamily s m) {a k : ℕ} (hk : a + k + 1 ≤ m) :
    fullTwist s a (k + 1) = fullTwist s a k * jucysMurphy s a (k + 1) := by
  have := (h.shiftBy a).halfTwist_succ_sq (k := k) (by omega)
  rwa [jucysMurphy_shiftBy, Nat.zero_add] at this

end ArtinFamily

end Group

end Garside
