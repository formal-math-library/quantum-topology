/-
Straightening the geometric braid of a word by twists of the plane.
-/
import Canon.Braid.Closure
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Twists of the plane that straighten a geometric braid

At every depth the strands of the geometric braid of a word occupy `n` points of the plane. This
file defines a homeomorphism of the plane for every depth, depending continuously on the depth,
that carries the points `0, …, n - 1` to the points of the strands: during a letter it turns a
disc about the midpoint of the two strands of the letter rigidly, and is damped to the identity
in a ring around the disc. After the last letter the homeomorphism is a product of half twists,
one for each letter, and the complement of the closed braid of the word is obtained from the
product of the plane without the points `0, …, n - 1` and an interval by gluing the two ends
along this product of half twists.

## Main definitions

* `Braid.Straighten.twist c φ`: the turn by the angle `φ` about `c`, damped to the identity
  between the distances `5 / 8` and `7 / 8` from `c`.
* `Braid.Straighten.letterMap a s`: the twist that follows the two strands of the letter `a` up
  to the depth `s` of the letter.
* `Braid.Straighten.wordMap w s`: the composite of the twists of the letters of `w` up to the
  depth `s`; `Braid.Straighten.wordInv w s` is its inverse.
* `Braid.Straighten.page n`: the open half-plane of the points of real part less than `n`,
  without the points `0, …, n - 1`; `Braid.Straighten.base n` is its base point.
* `Braid.Straighten.pageCut n`, `Braid.Straighten.sheet n k`, `Braid.Straighten.side k`: the
  page cut along the rays that go up from the points `0, …, n - 1`, the strips around these rays
  and the value of a point with respect to a ray, which compute the class of a loop of the page
  from its crossings with the rays.
* `Braid.Straighten.pushLoop f hf hb l`: the image of a loop at a fixed point of `f`.
* `Braid.Straighten.cylMap n m`: the map that winds the product of the half-plane and the line
  around the vertical axis of space, `m` units of depth making a full turn.

The properties of these maps are proved in `Canon.Lemmas.Braid.StraightenHomeo`.
-/

namespace Braid

namespace Straighten

variable {n : ℕ}

/-- The damping factor of a twist at the distance `ρ` from its centre: `1` up to the distance
`5 / 8`, `0` from the distance `7 / 8` on, and affine in between. -/
noncomputable def cutoff (ρ : ℝ) : ℝ :=
  max 0 (min 1 (7 / 2 - 4 * ρ))

/-- The twist of the plane by the angle `φ` about the point `c`: the point `p` is turned about
`c` by the angle `φ` times the damping factor of its distance from `c`. The disc of radius
`5 / 8` about `c` is turned rigidly by `φ`, and the points at distance at least `7 / 8` from `c`
are fixed. -/
noncomputable def twist (c : ℂ) (φ : ℝ) (p : ℂ) : ℂ :=
  c + Complex.exp (((φ * cutoff ‖p - c‖ : ℝ) : ℂ) * Complex.I) * (p - c)

/-- The midpoint `i + 1 / 2` of the two points that the letter `(i, b)` exchanges. -/
noncomputable def centre (a : Fin (n - 1) × Bool) : ℂ :=
  (a.1.val : ℂ) + 1 / 2

/-- The twist of the plane that follows the half turn of the letter `a` up to the time `s`: the
twist about the midpoint of the two points of the letter by the angle `turnAngle a.2 s`. It is
the identity for `s ≤ 0` and the half twist of the letter for `1 ≤ s`. -/
noncomputable def letterMap (a : Fin (n - 1) × Bool) (s : ℝ) (p : ℂ) : ℂ :=
  twist (centre a) (turnAngle a.2 s) p

/-- The map of the plane that follows the geometric braid of the word `w` down to the depth `s`:
the twist of the first letter up to the depth `s`, followed by the map of the rest of the word
down to the depth `s - 1`. It carries the point `k` to the point `strand w k s` of the strand
that starts at `k`. -/
noncomputable def wordMap : List (Fin (n - 1) × Bool) → ℝ → ℂ → ℂ
  | [], _, p => p
  | a :: w, s, p => wordMap w (s - 1) (letterMap a s p)

/-- The map of the empty word is the identity. -/
theorem wordMap_nil (s : ℝ) (p : ℂ) : wordMap ([] : List (Fin (n - 1) × Bool)) s p = p := by
  rw [wordMap]

/-- The inverse of `wordMap w s`: the inverse of the map of the rest of the word, followed by
the twist of the first letter by the opposite angle. -/
noncomputable def wordInv : List (Fin (n - 1) × Bool) → ℝ → ℂ → ℂ
  | [], _, p => p
  | a :: w, s, p => twist (centre a) (-turnAngle a.2 s) (wordInv w (s - 1) p)

/-- The page of a closed braid on `n` strands, in the coordinates of the picture plane of the
braid: the points of real part less than `n` (the axis of the closed braid lies at real part
`n`) other than the points `0, …, n - 1`, where the strands sit between the letters. -/
def page (n : ℕ) : Set ℂ :=
  {p | p.re < n ∧ ∀ k : Fin n, p ≠ (k.val : ℂ)}

/-- The base point `n - 1 / 4 - 2 i` of the page: it lies near the axis, and all twists of
letters fix it. -/
noncomputable def base (n : ℕ) : ℂ :=
  ⟨n - 1 / 4, -2⟩

/-- The page cut along the vertical rays that go up from the points `0, …, n - 1`: the points
of real part less than `n` that do not lie on one of these closed rays. -/
def pageCut (n : ℕ) : Set ℂ :=
  {p | p.re < n ∧ ∀ k : Fin n, ¬(p.re = k.val ∧ 0 ≤ p.im)}

/-- The open strip of width `1 / 2` around the open vertical ray that goes up from the point
`k`. -/
def sheet (n : ℕ) (k : Fin n) : Set ℂ :=
  {p | |p.re - k.val| < 1 / 4 ∧ 0 < p.im}

/-- The value of a point with respect to the ray that goes up from the point `k`: the generator
`x_k` of the free group for a point on the left of the ray, and `1` otherwise. -/
noncomputable def side (k : Fin n) (p : ℂ) : FreeGroup (Fin n) :=
  if p.re < k.val then FreeGroup.of k else 1

/-- The map that winds the picture planes of a braid around the vertical axis of space: the
point `p` of the picture plane at depth `s` goes to the point at distance `n - re p` from the
axis, at height `-im p` and at the angle `2π s / m`. -/
noncomputable def cylMap (n : ℕ) (m : ℝ) (x : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ClosedBraid.cyl (ClosedBraid.pagePos n x.1) (2 * Real.pi * x.2 / m)

/-- The image of a loop at a point `b` under a continuous map that fixes `b`. -/
noncomputable def pushLoop (f : ℂ → ℂ) (hf : Continuous f) {b : ℂ} (hb : f b = b)
    (l : Path b b) : Path b b :=
  (l.map hf).cast hb.symm hb.symm

/-- The image of a loop under a map, pointwise. -/
@[simp]
theorem pushLoop_apply (f : ℂ → ℂ) (hf : Continuous f) {b : ℂ} (hb : f b = b) (l : Path b b)
    (t : unitInterval) : pushLoop f hf hb l t = f (l t) :=
  rfl

/-- The damping factor is continuous. -/
theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  fun_prop

/-- The damping factor vanishes from the distance `7 / 8` on. -/
theorem cutoff_of_le {ρ : ℝ} (h : 7 / 8 ≤ ρ) : cutoff ρ = 0 := by
  unfold cutoff
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- The damping factor is `1` up to the distance `5 / 8`. -/
theorem cutoff_of_ge {ρ : ℝ} (h : ρ ≤ 5 / 8) : cutoff ρ = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A twist is continuous in the angle and the point together. -/
theorem continuous_twist (c : ℂ) : Continuous fun x : ℝ × ℂ => twist c x.1 x.2 := by
  unfold twist
  have h := continuous_cutoff
  fun_prop

/-- A twist fixes the points at distance at least `7 / 8` from its centre. -/
theorem twist_of_le {c p : ℂ} (φ : ℝ) (h : 7 / 8 ≤ ‖p - c‖) : twist c φ p = p := by
  simp [twist, cutoff_of_le h]

/-- The twists of the letters are continuous in the point. -/
theorem continuous_letterMap (a : Fin (n - 1) × Bool) (s : ℝ) : Continuous (letterMap a s) :=
  (continuous_twist (centre a)).comp (Continuous.prodMk_right (turnAngle a.2 s))

/-- The maps of a word are continuous in the point. -/
theorem continuous_wordMap (w : List (Fin (n - 1) × Bool)) (s : ℝ) :
    Continuous (wordMap w s) := by
  induction w generalizing s with
  | nil => exact continuous_id
  | cons a w ih => exact (ih (s - 1)).comp (continuous_letterMap a s)

/-- The base point lies at distance at least `2` from the centre of every letter. -/
theorem two_le_norm_base_sub_centre (a : Fin (n - 1) × Bool) : 2 ≤ ‖base n - centre a‖ := by
  have h : (base n - centre a).im = -2 := by
    simp [base, centre]
  calc (2 : ℝ) = |(base n - centre a).im| := by rw [h]; norm_num
    _ ≤ ‖base n - centre a‖ := Complex.abs_im_le_norm _

/-- The twists of the letters fix the base point. -/
theorem letterMap_base (a : Fin (n - 1) × Bool) (s : ℝ) : letterMap a s (base n) = base n :=
  twist_of_le _ (by linarith [two_le_norm_base_sub_centre a])

/-- The maps of a word fix the base point. -/
theorem wordMap_base (w : List (Fin (n - 1) × Bool)) (s : ℝ) : wordMap w s (base n) = base n := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change wordMap w (s - 1) (letterMap a s (base n)) = base n
    rw [letterMap_base, ih]

/-- The base point lies in the page. -/
theorem base_mem_page (n : ℕ) : base n ∈ page n := by
  refine ⟨by simp [base], fun k h => ?_⟩
  have h2 := congrArg Complex.im h
  simp [base] at h2

end Straighten

end Braid
