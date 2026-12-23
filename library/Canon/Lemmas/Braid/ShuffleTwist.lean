/-
Runs of consecutive members of a family satisfying the braid relations, and the
Young–Jucys–Murphy elements.
-/
import Canon.Lemmas.Garside.ArtinDelta
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Commute.Defs

/-!
# Runs of crossings and Young–Jucys–Murphy elements

Let `s : ℕ → G` be a family of elements of a group whose first `m` members satisfy Artin's braid
relations; `s i` is thought of as the crossing of the strands `i` and `i + 1`.

* `Garside.ascRun s a k` and `Garside.descRun s a k` are the products of the `k` consecutive
  members from `s a` on, in ascending and in descending order: one strand crossing `k`
  neighbours.  The file gives their recursions at both ends, their behaviour under
  homomorphisms, shifts of the family and passage to the opposite monoid, and the rule
  `ArtinFamily.ascRun_mul` (`ArtinFamily.mul_descRun`) by which a crossing inside a run passes
  through it, its index raised (lowered) by one.
* `Garside.jucysMurphy s a k` is the Young–Jucys–Murphy element, in which the strand `a + k` runs
  around the `k` strands on its left.  It commutes with the crossings of those strands
  (`ArtinFamily.commute_jucysMurphy`), and the full twist on `k + 2` strands is the full twist on
  `k + 1` strands times this element (`ArtinFamily.halfTwist_succ_sq`).

Everything is stated for an arbitrary group, so that it applies to the braid groups through the
family `Braid.BraidGroup.σNat`, and to the family of the inverse generators as well.
-/

namespace Garside

section Monoid

variable {M : Type*} [Monoid M]

/-! ### Runs of consecutive members -/

/-- The ascending run `s a * s (a + 1) * ⋯ * s (a + k - 1)` of `k` consecutive members. -/
def ascRun (s : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => 1
  | k + 1 => ascRun s a k * s (a + k)

/-- The descending run `s (a + k - 1) * ⋯ * s (a + 1) * s a` of `k` consecutive members. -/
def descRun (s : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => 1
  | k + 1 => s (a + k) * descRun s a k

@[simp]
theorem ascRun_zero (s : ℕ → M) (a : ℕ) : ascRun s a 0 = 1 := rfl

theorem ascRun_succ (s : ℕ → M) (a k : ℕ) : ascRun s a (k + 1) = ascRun s a k * s (a + k) :=
  rfl

@[simp]
theorem descRun_zero (s : ℕ → M) (a : ℕ) : descRun s a 0 = 1 := rfl

theorem descRun_succ (s : ℕ → M) (a k : ℕ) :
    descRun s a (k + 1) = s (a + k) * descRun s a k :=
  rfl

/-- An ascending run begins with its first member. -/
theorem ascRun_succ' (s : ℕ → M) (a k : ℕ) :
    ascRun s a (k + 1) = s a * ascRun s (a + 1) k := by
  induction k with
  | zero => simp [ascRun]
  | succ k ih =>
    rw [ascRun_succ, ih, ascRun_succ, mul_assoc, Nat.add_right_comm a 1 k]
    rfl

/-- A descending run ends with its first member. -/
theorem descRun_succ' (s : ℕ → M) (a k : ℕ) :
    descRun s a (k + 1) = descRun s (a + 1) k * s a := by
  induction k with
  | zero => simp [descRun]
  | succ k ih =>
    rw [descRun_succ, ih, descRun_succ, mul_assoc, Nat.add_right_comm a 1 k]
    rfl

/-- An ascending run from `a` is the ascending product of the family shifted by `a`. -/
theorem ascRun_eq_ascProd (s : ℕ → M) (a k : ℕ) :
    ascRun s a k = ascProd (fun i => s (i + a)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ascRun_succ, ih, ascProd_succ, Nat.add_comm a k]

/-- A descending run from `a` is the descending product of the family shifted by `a`. -/
theorem descRun_eq_descProd (s : ℕ → M) (a k : ℕ) :
    descRun s a k = descProd (fun i => s (i + a)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descRun_succ, ih, descProd_succ, Nat.add_comm a k]

/-- A monoid homomorphism maps ascending runs to ascending runs. -/
theorem map_ascRun {N : Type*} [Monoid N] (φ : M →* N) (s : ℕ → M) (a k : ℕ) :
    φ (ascRun s a k) = ascRun (fun i => φ (s i)) a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascRun_succ, map_mul, ih, ascRun_succ]

/-- A monoid homomorphism maps descending runs to descending runs. -/
theorem map_descRun {N : Type*} [Monoid N] (φ : M →* N) (s : ℕ → M) (a k : ℕ) :
    φ (descRun s a k) = descRun (fun i => φ (s i)) a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [descRun_succ, map_mul, ih, descRun_succ]

/-- An ascending run depends only on the members it multiplies. -/
theorem ascRun_congr {s t : ℕ → M} {a k : ℕ} (h : ∀ i, a ≤ i → i < a + k → s i = t i) :
    ascRun s a k = ascRun t a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ascRun_succ, ascRun_succ, ih fun i hi hik => h i hi (by omega),
      h (a + k) (by omega) (by omega)]

/-- A descending run depends only on the members it multiplies. -/
theorem descRun_congr {s t : ℕ → M} {a k : ℕ} (h : ∀ i, a ≤ i → i < a + k → s i = t i) :
    descRun s a k = descRun t a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descRun_succ, descRun_succ, ih fun i hi hik => h i hi (by omega),
      h (a + k) (by omega) (by omega)]

/-- A run of the family shifted by one. -/
theorem ascRun_shift (s : ℕ → M) (a k : ℕ) :
    ascRun (fun i => s (i + 1)) a k = ascRun s (a + 1) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ascRun_succ, ih, ascRun_succ, Nat.add_right_comm a k 1]

/-- A run of the family shifted by one. -/
theorem descRun_shift (s : ℕ → M) (a k : ℕ) :
    descRun (fun i => s (i + 1)) a k = descRun s (a + 1) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descRun_succ, ih, descRun_succ, Nat.add_right_comm a k 1]

/-- The opposite of a descending run is the ascending run of the opposite family. -/
theorem op_descRun (s : ℕ → M) (a k : ℕ) :
    MulOpposite.op (descRun s a k) = ascRun (fun i => MulOpposite.op (s i)) a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descRun_succ, MulOpposite.op_mul, ih, ascRun_succ]

/-- An element that commutes with the members of an ascending run commutes with the run. -/
theorem commute_ascRun {x : M} {s : ℕ → M} {a k : ℕ}
    (h : ∀ i, a ≤ i → i < a + k → Commute x (s i)) : Commute x (ascRun s a k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    rw [ascRun_succ]
    exact (ih fun i hi hik => h i hi (by omega)).mul_right (h (a + k) (by omega) (by omega))

/-- An element that commutes with the members of a descending run commutes with the run. -/
theorem commute_descRun {x : M} {s : ℕ → M} {a k : ℕ}
    (h : ∀ i, a ≤ i → i < a + k → Commute x (s i)) : Commute x (descRun s a k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    rw [descRun_succ]
    exact (h (a + k) (by omega) (by omega)).mul_right (ih fun i hi hik => h i hi (by omega))

/-- An ascending run of `j + k` members splits into its first `j` and its last `k` members. -/
theorem ascRun_add (s : ℕ → M) (a j k : ℕ) :
    ascRun s a (j + k) = ascRun s a j * ascRun s (a + j) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, ascRun_succ, ih, ascRun_succ, mul_assoc, Nat.add_assoc]

/-- A descending run of `j + k` members splits into its last `k` and its first `j` members. -/
theorem descRun_add (s : ℕ → M) (a j k : ℕ) :
    descRun s a (j + k) = descRun s (a + j) k * descRun s a j := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, descRun_succ, ih, descRun_succ, mul_assoc, Nat.add_assoc]

/-! ### Young–Jucys–Murphy elements -/

/-- The Young–Jucys–Murphy element on the strands `a, …, a + k`: the strand `a + k` runs around
the `k` strands on its left, `(s (a + k - 1) * ⋯ * s a) * (s a * ⋯ * s (a + k - 1))`. -/
def jucysMurphy (s : ℕ → M) (a k : ℕ) : M :=
  descRun s a k * ascRun s a k

/-- An element that commutes with `s 0, …, s (k - 1)` commutes with their half twist. -/
theorem commute_halfTwist {x : M} {s : ℕ → M} {k : ℕ} (h : ∀ i, i < k → Commute x (s i)) :
    Commute x (halfTwist s k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    rw [halfTwist_succ]
    refine Commute.mul_right ?_ (ih fun i hi => h i (by omega))
    have h0 : ascProd s (k + 1) = ascRun s 0 (k + 1) := (ascRun_eq_ascProd s 0 (k + 1)).symm
    rw [h0]
    exact commute_ascRun fun i _ hi => h i (by omega)

end Monoid

section Group

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

namespace ArtinFamily

/-- The family shifted by `a` satisfies the braid relations below `m - a`. -/
theorem shiftBy (h : ArtinFamily s m) (a : ℕ) : ArtinFamily (fun i => s (i + a)) (m - a) :=
  ⟨fun i j hij hj => h.comm (i + a) (j + a) (by omega) (by omega),
   fun i hi => by
      have hb := h.braid (i + a) (by omega)
      rwa [Nat.add_right_comm i a 1] at hb⟩

/-- The opposite family satisfies the braid relations in the opposite group. -/
theorem op (h : ArtinFamily s m) : ArtinFamily (fun i => MulOpposite.op (s i)) m :=
  ⟨fun i j hij hj => by
      simp only [← MulOpposite.op_mul]
      rw [h.comm i j hij hj],
   fun i hi => by
      simp only [← MulOpposite.op_mul]
      rw [← mul_assoc, ← mul_assoc, h.braid i hi]⟩

/-- Conjugation by an ascending run raises the index of the members inside it:
`(s a * ⋯ * s (a + k - 1)) * s i = s (i + 1) * (s a * ⋯ * s (a + k - 1))`. -/
theorem ascRun_mul (h : ArtinFamily s m) {a k i : ℕ} (hi : a ≤ i) (hik : i + 1 < a + k)
    (hk : a + k ≤ m) : ascRun s a k * s i = s (i + 1) * ascRun s a k := by
  have h' : s (i - a + 1 + a) * ascProd (fun i => s (i + a)) k =
      ascProd (fun i => s (i + a)) k * s (i - a + a) :=
    (h.shiftBy a).mul_ascProd (i := i - a) (k := k) (by omega) (by omega)
  rw [show i - a + 1 + a = i + 1 by omega, show i - a + a = i by omega] at h'
  rw [ascRun_eq_ascProd]
  exact h'.symm

/-- Conjugation by a descending run lowers the index of the members inside it:
`s i * (s (a + k - 1) * ⋯ * s a) = (s (a + k - 1) * ⋯ * s a) * s (i + 1)`. -/
theorem mul_descRun (h : ArtinFamily s m) {a k i : ℕ} (hi : a ≤ i) (hik : i + 1 < a + k)
    (hk : a + k ≤ m) : s i * descRun s a k = descRun s a k * s (i + 1) := by
  have h' : descProd (fun i => s (i + a)) k * s (i - a + 1 + a) =
      s (i - a + a) * descProd (fun i => s (i + a)) k :=
    (h.shiftBy a).descProd_mul (i := i - a) (k := k) (by omega) (by omega)
  rw [show i - a + 1 + a = i + 1 by omega, show i - a + a = i by omega] at h'
  rw [descRun_eq_descProd]
  exact h'.symm

/-- The Young–Jucys–Murphy element on the strands `a, …, a + k` commutes with the crossings of
the strands `a, …, a + k - 1`. -/
theorem commute_jucysMurphy (h : ArtinFamily s m) {a k i : ℕ} (hi : a ≤ i) (hik : i + 1 < a + k)
    (hk : a + k ≤ m) : Commute (jucysMurphy s a k) (s i) := by
  rw [Commute, SemiconjBy, jucysMurphy, mul_assoc, h.ascRun_mul hi hik hk, ← mul_assoc,
    ← h.mul_descRun hi hik hk, mul_assoc]

/-- The full twist on `k + 2` strands is the full twist on `k + 1` strands times the
Young–Jucys–Murphy element of the last strand: `FT_{k+2} = FT_{k+1} * y_{k+2}`. -/
theorem halfTwist_succ_sq (h : ArtinFamily s m) {k : ℕ} (hk : k + 1 ≤ m) :
    halfTwist s (k + 1) ^ 2 = halfTwist s k ^ 2 * jucysMurphy s 0 (k + 1) := by
  have hJ : Commute (jucysMurphy s 0 (k + 1)) (halfTwist s k) :=
    commute_halfTwist fun i hi => h.commute_jucysMurphy (Nat.zero_le i) (by omega) (by omega)
  have h1 : descRun s 0 (k + 1) = descProd s (k + 1) := descRun_eq_descProd s 0 (k + 1)
  have h2 : ascRun s 0 (k + 1) = ascProd s (k + 1) := ascRun_eq_ascProd s 0 (k + 1)
  calc halfTwist s (k + 1) ^ 2
      = halfTwist s k * descProd s (k + 1) * (ascProd s (k + 1) * halfTwist s k) := by
        rw [pow_two]
        nth_rewrite 1 [h.halfTwist_succ_eq_mul_descProd hk]
        rw [halfTwist_succ]
    _ = halfTwist s k * (jucysMurphy s 0 (k + 1) * halfTwist s k) := by
        rw [jucysMurphy, h1, h2]
        simp only [mul_assoc]
    _ = halfTwist s k ^ 2 * jucysMurphy s 0 (k + 1) := by
        rw [hJ.eq, ← mul_assoc, pow_two]

end ArtinFamily

end Group

end Garside
