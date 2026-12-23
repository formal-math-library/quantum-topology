/-
The binary digits of a disc of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Rings
import Canon.JonesUnknot.Proofs.Halves.Masks
import Canon.JonesUnknot.Proofs.Halves.Rows

/-!
# The digits of a disc

What is known about a disc with six ends is written in binary digits.  If two discs make up a
diagram with the Jones polynomial `1` and the least number of crossings, then their digits satisfy
some conditions.

* `RefinedNotions.JonesUnknot.Disc.HasDigits`: the digits of a disc.
* `RefinedNotions.JonesUnknot.AreJoined`: digits of two discs that make up such a diagram.
* `RefinedNotions.JonesUnknot.AreJoined.sum_codes_eq`: a condition in rings of characteristic two.
* `RefinedNotions.JonesUnknot.AreJoined.sum_values_eq`: a condition in rings of odd characteristic.
* `RefinedNotions.JonesUnknot.AreJoined.not_gives`: a condition on the letters of the discs.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

open Disc Lanes

/-- The number with the `w` binary digits `b`, the lowest one first. -/
def ofDigits (w : ℕ) (b : ℕ → Bool) : ℕ := ∑ s ∈ Finset.range w, 2 ^ s * (b s).toNat

/-- The binary digits `b` of a disc with six ends, where `u` gives the directions of the strands:
they tell its row in five rings, letters that the disc gives up and letters that it does not bear.
-/
structure Disc.HasDigits (A : Disc) (u b : ℕ → Bool) : Prop where
  even : ∀ n t, (n, t) ∈ [(7, 0), (5, 35), (8, 60)] → A.HasRow u (cyclicRoot n) fun κ =>
    ∑ k ∈ Finset.range n, if b (t + n * (matchingList 6).idxOf κ + k) then
      (cyclicRoot n : CyclicRing n) ^ k else 0
  odd : ∀ w t, (w, t) ∈ [(6, 100), (4, 160)] → A.HasRow u (gaussRoot (2 ^ w - 1)) fun κ =>
    ofDigits w (fun s => b (t + 2 * w * (matchingList 6).idxOf κ + s)) +
      gaussRoot (2 ^ w - 1) *
        ofDigits w fun s => b (t + 2 * w * (matchingList 6).idxOf κ + w + s)
  gives : ∀ l < 36, b (200 + l) → A.Gives l
  shrinks : ∀ l < 36, b (236 + l) → (A.act l).Shrinks

/-- The digits `a` and `b` belong to two discs that make up a diagram with the Jones polynomial `1`
and the least number of crossings. -/
def AreJoined (a b : ℕ → Bool) : Prop :=
  ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (A B : Disc)
    (u v : ℕ → Bool), Draws K A B ∧ A.HasDigits u a ∧ B.HasDigits v b ∧
      ∀ {R : Type} [CommRing R] {x : Rˣ} {w w' : List ℕ → R}, A.HasRow u x w → B.HasRow v x w' →
        ∑ κ ∈ matchings 6, ∑ κ' ∈ matchings 6,
          w κ * w' κ' * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ curves 6 κ κ' = 1

/-- The number of closed curves, but for one, that the matchings of six places with the numbers `i`
and `i'` make. -/
def curvesTable (i i' : ℕ) : ℕ :=
  curves 6 ((matchingList 6).getD i []) ((matchingList 6).getD i' [])

variable {a b : ℕ → Bool}

/-- The product of two rows, as a sum over the numbers of the matchings. -/
theorem sum_sum_matchings_six {R : Type*} [CommRing R] (f f' : ℕ → R) (y : R) :
    ∑ κ ∈ matchings 6, ∑ κ' ∈ matchings 6, f ((matchingList 6).idxOf κ) *
      f' ((matchingList 6).idxOf κ') * y ^ curves 6 κ κ' =
        ∑ i ∈ Finset.range 5, ∑ i' ∈ Finset.range 5, f i * f' i' * y ^ curvesTable i i' := by
  have key : ∀ f : ℕ → List ℕ → R, ∑ κ ∈ matchings 6, f ((matchingList 6).idxOf κ) κ =
      ∑ i ∈ Finset.range 5, f i ((matchingList 6).getD i []) := fun f => by
    rw [sum_matchings]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_assoc]
    exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (add_zero _))))
  rw [key fun i κ => ∑ κ' ∈ matchings 6, f i * f' ((matchingList 6).idxOf κ') * y ^ curves 6 κ κ']
  exact Finset.sum_congr rfl fun i _ => key fun i' κ' => f i * f' i' * y ^ curves 6 _ κ'

/-- **A condition on the digits of two discs** for a linear function on a ring of characteristic
two, where `F c e` is its value at the product of `x ^ e` and `(-x - x⁻¹) ^ c`.  If the function
satisfies a linear recursion, then only some sums of the first digits matter. -/
theorem AreJoined.sum_codes_eq (h : AreJoined a b) {n t d : ℕ}
    (hn : (n, t) ∈ [(7, 0), (5, 35), (8, 60)]) {F : ℕ → ℕ → ZMod 2}
    (hF : ∀ c e, F c (e % n) = F c e) (hF' : ∀ c < 2, ∀ e, F (c + 1) (e + 1) = F c (e + 2) + F c e)
    {g : ℕ → ℕ → ℕ} {l : ℕ → ℕ → ℕ → ZMod 2}
    (hl : ∀ c ≤ 2, ∀ i < 5, ∀ k < n, a (t + n * i + k) → ∀ e,
      F c (k + e) = ∑ s ∈ Finset.range d, l i s k * F c (g i s + e)) (m : ℕ) :
    ∑ i ∈ Finset.range 5, ∑ s ∈ Finset.range d,
      (∑ k ∈ Finset.range n, if a (t + n * i + k) then l i s k else 0) *
        ∑ i' ∈ Finset.range 5, ∑ k ∈ Finset.range n,
          (if b (t + n * i' + k) then F (curvesTable i i') (g i s + m + k) else 0) = F 0 m := by
  obtain ⟨K, A, B, u, v, -, hA, hB, hV⟩ := h
  have hn0 : NeZero n := ⟨by
    rintro rfl
    simp at hn⟩
  exact Lanes.sum_codes_eq hF hF' (C := curvesTable) (by decide +kernel)
    (a := fun i k => a (t + n * i + k)) (b := fun i k => b (t + n * i + k)) hl
      ((sum_sum_matchings_six _ _ _).symm.trans (hV (hA.even n t hn) (hB.even n t hn))) m

/-- **A condition on the digits of two discs** in a ring of odd characteristic with `x ^ 2 = -1`. -/
theorem AreJoined.sum_values_eq (h : AreJoined a b) {w t : ℕ} (hw : (w, t) ∈ [(6, 100), (4, 160)]) :
    ∑ i ∈ Finset.range 5, ((ofDigits w (fun s => a (t + 2 * w * i + s)) : ZMod (2 ^ w - 1)) *
      ∑ i' ∈ Finset.range 5, (if curvesTable i i' = 0 then
        (ofDigits w (fun s => b (t + 2 * w * i' + s)) : ZMod (2 ^ w - 1)) else 0) -
          ofDigits w (fun s => a (t + 2 * w * i + w + s)) *
            ∑ i' ∈ Finset.range 5, if curvesTable i i' = 0 then
              (ofDigits w fun s => b (t + 2 * w * i' + w + s) : ZMod (2 ^ w - 1)) else 0) = 1 := by
  obtain ⟨K, A, B, u, v, -, hA, hB, hV⟩ := h
  exact Lanes.sum_values_eq (C := curvesTable)
    (a := fun i => ofDigits w fun s => a (t + 2 * w * i + s))
    (a' := fun i => ofDigits w fun s => a (t + 2 * w * i + w + s))
    (b := fun i => ofDigits w fun s => b (t + 2 * w * i + s))
    (b' := fun i => ofDigits w fun s => b (t + 2 * w * i + w + s))
      ((sum_sum_matchings_six _ _ _).symm.trans (hV (hA.odd w t hw) (hB.odd w t hw)))

/-- A letter that one of the discs gives up is borne by the other one. -/
theorem AreJoined.not_gives (h : AreJoined a b) {l : ℕ} (hl : l < 36) :
    ¬ (a (200 + l) ∧ b (236 + l)) ∧ ¬ (a (236 + l) ∧ b (200 + l)) := by
  obtain ⟨K, A, B, u, v, hK, hA, hB, -⟩ := h
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨C, hC⟩ := hA.gives l hl h1 K B hK.symm
    exact hB.shrinks l hl h2 K C hC
  · obtain ⟨C, hC⟩ := hB.gives l hl h2 K A hK
    exact hA.shrinks l hl h1 K C hC

end RefinedNotions.JonesUnknot
