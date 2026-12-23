import Canon.KhovanovRozansky.Rasmussen
import Canon.KhovanovRozansky.LinkHomology.Sanity
import Canon.Homology.SpectralSequence.Sanity
import Canon.Braid.ClosureDiagram
import Canon.Soergel.Hochschild
import Canon.Soergel.Rouquier
import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Homology.FiniteFiltration
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Crossing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Rasmussen's filtered complex of a closed braid

* The Koszul pairs of an arc and of a crossing multiply to the potentials of Khovanov and
  Rozansky.
* For the one-letter braids on two strands, with integer values of the four marks: the rows of
  the cube of resolutions, the map between the two resolutions and its signs, and the relations
  between the three differentials, checked on a vector.
* The gradings of the resolutions of these braids.
* For every braid word: the three differentials square to zero and anticommute, the differential
  of the complex is the one endomorphism of `H⁺` induced by `d₋ + d_v`, squares to zero, raises
  the homological degree by one and preserves the quantum degree and the filtration, the
  filtration decreases and is bounded, the homology of the differentials of a page is the next
  page, and the second entries of the Koszul pairs act by zero on `H⁺`. For the unknot neither
  the zero map nor the negative of the differential is induced by `d₋ + d_v`.
* The complex of the unknot, the closed braid of the empty word on one strand: `H⁺` is the cube
  itself, with basis the monomials `x^d` at the empty set and `x^e` at the set of the mark; the
  differential sends `x^d` to `(n + 1) x^(d + n)`; the second page is `ℚ[x] ⊕ ℚ[x] θ` and the
  third page is `ℚ[x]/(xⁿ)`, in the quantum degrees `1 - n, 3 - n, …, n - 1`; the limit page and
  the homology of the complex are `ℚ[x]/(xⁿ)` as well.
* The second page of the unknot is the triply graded homology of the polynomial ring in one
  variable with its three degrees collapsed as in Rasmussen's theorem, and the collapse takes the
  same value on the generator on two strands and on its inverse, whose closed braids are unknots
  with one crossing.
* The homology of the complex of the unknot is isomorphic, in every bidegree, to the link
  homology of Khovanov and Rozansky of the diagram of the unknot without crossings.
* For every braid word, cycles with the same class in `H⁺` have coefficients with the same
  values at the points where the marks at each position are equal. For the closed braids of a
  generator and of its inverse on two strands: the oriented resolution joins the marks on the
  right and not the mark below on the right to the mark above on the left; the differential
  maps the generator of the wide edge to that of the oriented resolution for the generator, and
  the generator of the oriented resolution to `x₄ - x₂` times that of the wide edge for the
  inverse; the three degrees of these generators.
* The closed braid of a generator on two strands, an unknot with one crossing: the classes of
  `x^e (e₁ + e₂ + e₃) ∧ (e₂ + e₄)` at the oriented resolution are cycles of the differential;
  the class with `e = 0` has the three degrees of the class of `θ` of the unknot without
  crossings; for `e < n` they are not boundaries, so that the homology does not vanish in the
  bidegrees `(0, 2 e + 1 - n)`, in which the homology of the unknot without crossings is `ℚ`.
* At the wide edge of the closed braid of a generator on two strands, the class of
  `(x₄ - x₂) e₂ + e₄`, which has a term at the set of the second mark of the crossing: its three
  degrees, and its image under the differential, the class of `-(x₄ - x₂) (e₂ + e₄)` at the
  oriented resolution.
* The unlink of two components, the closed braid of the empty word on two strands: the
  differential takes the class of `e₁` to the class of `-(n + 1) x₂ⁿ e₁ ∧ e₂`, a value in exterior
  degree two, where the sign of the position of a mark in a set enters.
* The page zero of every braid word is the associated graded space of the filtration, and so
  are the pages of negative index.
* For every braid word the filtration jumps only at the indices of one parity, so that the pages
  `k - 1` and `k` are isomorphic for every even `k`; the filtration of a bidegree has finite
  length, so that the limit page is isomorphic to the homology of the complex and the pages
  from the index `2 (ℓ + 1) m + 1` on are isomorphic to the limit page. For the closed braid of
  a generator the limit page and the pages from the ninth on do not vanish in the bidegrees
  `(0, 2 e + 1 - n)`.
-/

namespace KhovanovRozansky
namespace Rasmussen
namespace Sanity

/-! ### Fixtures -/

/-- The braid word of the generator on two strands; its closed braid is an unknot with one
positive crossing. -/
def crossing : List (Fin (2 - 1) × Bool) :=
  [(0, true)]

/-- The braid word of the inverse of the generator on two strands. -/
def crossingInv : List (Fin (2 - 1) × Bool) :=
  [(0, false)]

/-- The braid word of a generator followed by its inverse on two strands. -/
def twoCrossings : List (Fin (2 - 1) × Bool) :=
  [(0, true), (0, false)]

/-- Integer values of the marks of a braid word on two strands: the mark at the level `k` and
the position `s` has the value `1 + 2 k + 5 s`. For a one-letter word the marks above the letter
are `1` (left) and `6` (right), and those below it are `3` (left) and `8` (right). -/
def marks (w : List (Fin (2 - 1) × Bool)) : Mark w → ℤ :=
  fun r => 1 + 2 * ((ofLex r).1 : ℕ) + 5 * ((ofLex r).2 : ℕ)

/-- A vector of the cube of resolutions of a braid word on two strands with integer
coefficients, with pairwise different coefficients at the resolutions and sets that occur in
the tests: the coefficient at `ε` and `I` is `1 + |I| + 3 (number of marks of I at position 1)`,
plus `10` for every wide edge of `ε`. -/
def vector (w : List (Fin (2 - 1) × Bool)) : CubeSpace w ℤ :=
  fun ε I => 1 + I.card + 3 * (I.filter fun r => (ofLex r).2 = 1).card +
    10 * (Finset.univ.filter fun j => ε j = true).card

/-! ### The Koszul pairs and the potentials -/

section Potential

variable {A : Type*} [CommRing A]

/-- The Koszul pair of an arc from `y` to `x` multiplies to `xⁿ⁺¹ - yⁿ⁺¹`. -/
theorem arcRow_fst_mul_snd (n : ℕ) (x y : A) :
    (arcRow n x y).1 * (arcRow n x y).2 = x ^ (n + 1) - y ^ (n + 1) :=
  arcPoly_mul_sub n x y

/-- The two Koszul pairs of a crossing, in either resolution, multiply to the potential
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` of the crossing. -/
theorem firstRow_add_secondRow (n : ℕ) (e : Bool) (x₁ x₂ x₃ x₄ : A) :
    (firstRow n x₁ x₂ x₃ x₄).1 * (firstRow n x₁ x₂ x₃ x₄).2 +
        (secondRow n e x₁ x₂ x₃ x₄).1 * (secondRow n e x₁ x₂ x₃ x₄).2 =
      x₁ ^ (n + 1) + x₂ ^ (n + 1) - x₃ ^ (n + 1) - x₄ ^ (n + 1) := by
  have h := wideEdge_potential n x₁ x₂ x₃ x₄
  cases e
  · simp only [firstRow, secondRow, Bool.false_eq_true, if_false]
    linear_combination h
  · simp only [firstRow, secondRow, if_true]
    linear_combination h

/-- The second entries of the two Koszul pairs of the oriented resolution are the differences
`x₁ - x₄` and `x₂ - x₃` of the two arcs, up to adding the second to the first. -/
theorem firstRow_snd_sub_secondRow_snd (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    (firstRow n x₁ x₂ x₃ x₄).2 - (secondRow n false x₁ x₂ x₃ x₄).2 = x₁ - x₄ := by
  simp only [firstRow, secondRow, Bool.false_eq_true, if_false]
  ring

/-- The second entries of the two Koszul pairs of the wide edge generate the same ideal as
`x₁ + x₂ - x₃ - x₄` and `x₁ x₂ - x₃ x₄`: the second one is `x₁ x₂ - x₃ x₄` minus a multiple
of the first. -/
theorem secondRow_snd_wide (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    (secondRow n true x₁ x₂ x₃ x₄).2 =
      x₁ * x₂ - x₃ * x₄ - x₂ * (firstRow n x₁ x₂ x₃ x₄).2 := by
  simp only [firstRow, secondRow, if_true]
  ring

end Potential

/-! ### The rows of a crossing -/

/-- Positions of the two strands of the letter `1` on three strands. -/
theorem leftPos_val : (leftPos (1 : Fin (3 - 1))).val = 1 := by
  decide

/-- Positions of the two strands of the letter `1` on three strands. -/
theorem rightPos_val : (rightPos (1 : Fin (3 - 1))).val = 2 := by
  decide

/-- The second mark of the crossing of the one-letter braid lies below it on the right. -/
theorem secondMark_crossing : secondMark crossing ⟨0, by decide⟩ = toLex (1, 1) := by
  decide

/-- The closing arc at the position `1` runs from the mark below the letter (value `8`) to the
mark above it (value `6`): its pair is `(π(6, 8); 6 - 8)`, with `π(6, 8) = 36 + 48 + 64`. -/
theorem rowPair_crossing_closing :
    rowPair 2 crossing (marks crossing) (fun _ => false) (toLex (0, 1)) = (148, -2) := by
  decide

/-- The second entry of the first pair of the crossing: `x₁ + x₂ - x₃ - x₄ = 3 + 8 - 6 - 1`. -/
theorem rowPair_crossing_first (e : Bool) :
    (rowPair 2 crossing (marks crossing) (fun _ => e) (toLex (1, 0))).2 = 4 := by
  revert e
  decide

/-- The second entry of the second pair of the crossing in the oriented resolution:
`x₂ - x₃ = 8 - 6`. -/
theorem rowPair_crossing_second_oriented :
    (rowPair 2 crossing (marks crossing) (fun _ => false) (toLex (1, 1))).2 = 2 := by
  decide

/-- The second entry of the second pair of the crossing at a wide edge:
`(x₄ - x₂) (x₂ - x₃) = (1 - 8) (8 - 6)`. -/
theorem rowPair_crossing_second_wide :
    (rowPair 2 crossing (marks crossing) (fun _ => true) (toLex (1, 1))).2 = -14 := by
  decide

/-- The factor of the maps between the two resolutions of the crossing: `x₄ - x₂ = 1 - 8`. -/
theorem chiFactor_crossing : chiFactor crossing (marks crossing) ⟨0, by decide⟩ = -7 := by
  decide

/-! ### The maps between the two resolutions -/

/-- At a generator the map goes from the wide edge to the oriented resolution. On a set that
contains the second mark it multiplies by `x₄ - x₂ = -7`, with the sign `-1` of a set with one
element: the coefficient `15` of the vector gives `105`. -/
theorem dVert_crossing_second :
    dVert crossing (marks crossing) (vector crossing) (fun _ => false) {toLex (1, 1)} = 105 := by
  decide

/-- At a generator, on a set that does not contain the second mark the map is the identity up
to the sign `-1` of a set with one element: the coefficient `12` gives `-12`. -/
theorem dVert_crossing_first :
    dVert crossing (marks crossing) (vector crossing) (fun _ => false) {toLex (1, 0)} = -12 := by
  decide

/-- At a generator, on the set of both marks below the crossing the sign is `1`: the
coefficient `16` gives `-7 * 16`. -/
theorem dVert_crossing_both :
    dVert crossing (marks crossing) (vector crossing) (fun _ => false)
      {toLex (1, 0), toLex (1, 1)} = -112 := by
  decide

/-- At a generator nothing maps to the wide edge. -/
theorem dVert_crossing_wide (I : Finset (Mark crossing)) :
    dVert crossing (marks crossing) (vector crossing) (fun _ => true) I = 0 := by
  revert I
  decide

/-- At the inverse of a generator the map goes from the oriented resolution to the wide edge.
On a set that contains the second mark it is the identity up to sign: the coefficient `5`
gives `-5`. -/
theorem dVert_crossingInv_second :
    dVert crossingInv (marks crossingInv) (vector crossingInv) (fun _ => true)
      {toLex (1, 1)} = -5 := by
  decide

/-- At the inverse of a generator, on a set that does not contain the second mark the map
multiplies by `x₄ - x₂ = -7`, with the sign `-1`: the coefficient `2` gives `14`. -/
theorem dVert_crossingInv_first :
    dVert crossingInv (marks crossingInv) (vector crossingInv) (fun _ => true)
      {toLex (1, 0)} = 14 := by
  decide

/-- At the inverse of a generator nothing maps to the oriented resolution. -/
theorem dVert_crossingInv_oriented (I : Finset (Mark crossingInv)) :
    dVert crossingInv (marks crossingInv) (vector crossingInv) (fun _ => false) I = 0 := by
  revert I
  decide

/-! ### Relations between the differentials, on the fixtures -/

/-- The vector of the cube of resolutions with coefficient `1` at the resolution `ε₀` and the
set `I₀` and `0` elsewhere. -/
def basisVector (w : List (Fin (2 - 1) × Bool)) (ε₀ : Fin w.length → Bool)
    (I₀ : Finset (Mark w)) : CubeSpace w ℤ :=
  fun ε I => if ε = ε₀ ∧ I = I₀ then 1 else 0

/-- `d₊` squares to zero on every basis vector of the cube of the one-letter braid. -/
theorem dPlus_dPlus_crossing (ε₀ ε : Fin crossing.length → Bool) (I₀ I : Finset (Mark crossing)) :
    dPlus 2 crossing (marks crossing)
      (dPlus 2 crossing (marks crossing) (basisVector crossing ε₀ I₀)) ε I = 0 := by
  revert ε₀ ε I₀ I
  decide

/-- `d_v` anticommutes with `d₊` on every basis vector of the cube of the generator. -/
theorem dVert_dPlus_crossing (ε₀ ε : Fin crossing.length → Bool) (I₀ I : Finset (Mark crossing)) :
    dVert crossing (marks crossing)
        (dPlus 2 crossing (marks crossing) (basisVector crossing ε₀ I₀)) ε I +
      dPlus 2 crossing (marks crossing)
        (dVert crossing (marks crossing) (basisVector crossing ε₀ I₀)) ε I = 0 := by
  revert ε₀ ε I₀ I
  decide

/-- `d_v` anticommutes with `d₊` on every basis vector of the cube of the inverse of the
generator. -/
theorem dVert_dPlus_crossingInv (ε₀ ε : Fin crossingInv.length → Bool)
    (I₀ I : Finset (Mark crossingInv)) :
    dVert crossingInv (marks crossingInv)
        (dPlus 2 crossingInv (marks crossingInv) (basisVector crossingInv ε₀ I₀)) ε I +
      dPlus 2 crossingInv (marks crossingInv)
        (dVert crossingInv (marks crossingInv) (basisVector crossingInv ε₀ I₀)) ε I = 0 := by
  revert ε₀ ε I₀ I
  decide

/-- `d_v` squares to zero on the vector of the cube of a generator followed by its inverse:
the maps of the two crossings anticommute. -/
theorem dVert_dVert_twoCrossings (ε : Fin twoCrossings.length → Bool)
    (I : Finset (Mark twoCrossings)) :
    dVert twoCrossings (marks twoCrossings)
      (dVert twoCrossings (marks twoCrossings) (vector twoCrossings)) ε I = 0 := by
  revert ε I
  decide

/-- `d_v` anticommutes with `d₊` on the vector of the cube of a generator followed by its
inverse. -/
theorem dVert_dPlus_twoCrossings (ε : Fin twoCrossings.length → Bool)
    (I : Finset (Mark twoCrossings)) :
    dVert twoCrossings (marks twoCrossings)
        (dPlus 2 twoCrossings (marks twoCrossings) (vector twoCrossings)) ε I +
      dPlus 2 twoCrossings (marks twoCrossings)
        (dVert twoCrossings (marks twoCrossings) (vector twoCrossings)) ε I = 0 := by
  revert ε I
  decide

/-! ### Gradings of the resolutions -/

/-- The writhe of a generator, of its inverse and of their product. -/
theorem writhe_fixtures :
    writhe crossing = 1 ∧ writhe crossingInv = -1 ∧ writhe twoCrossings = 0 := by
  decide

/-- The wide edge of a generator lies in homological degree `-1`, that of its inverse in
degree `1`, and the oriented resolutions in degree `0`. -/
theorem cubeDegree_fixtures :
    cubeDegree crossing (fun _ => true) = -1 ∧ cubeDegree crossingInv (fun _ => true) = 1 ∧
      cubeDegree crossing (fun _ => false) = 0 ∧ cubeDegree crossingInv (fun _ => false) = 0 := by
  decide

/-- The map between the resolutions of a generator preserves the `q`-exponent: the exponents of
the generators of the two resolutions at a set `I` differ by the degree `2` of the factor
`x₄ - x₂` when `I` contains the second mark, and agree otherwise. -/
theorem qShift_crossing (I : Finset (Mark crossing)) :
    qShift crossing (fun _ => true) I - qShift crossing (fun _ => false) I =
      if secondMark crossing ⟨0, by decide⟩ ∈ I then 2 else 0 := by
  revert I
  decide

/-- The map between the resolutions of the inverse of a generator preserves the `q`-exponent:
the exponents at a set `I` differ by the degree `2` of the factor `x₄ - x₂` when `I` does not
contain the second mark, and agree otherwise. -/
theorem qShift_crossingInv (I : Finset (Mark crossingInv)) :
    qShift crossingInv (fun _ => false) I - qShift crossingInv (fun _ => true) I =
      if secondMark crossingInv ⟨0, by decide⟩ ∈ I then 0 else 2 := by
  revert I
  decide

/-- The `q`-exponents of the generators of the oriented resolutions at the empty set: `1` for
the generator and `3` for its inverse, on two strands. -/
theorem qShift_oriented :
    qShift crossing (fun _ => false) ∅ = 1 ∧ qShift crossingInv (fun _ => false) ∅ = 3 := by
  decide

/-! ### Koszul identities on the exterior algebra, by coefficients -/

section KoszulIdentities

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

/-- The coefficients of a wedge product. -/
theorem wedge_apply (a : ι → A) (z : Finset ι → A) (I : Finset ι) :
    wedge a z I = ∑ r ∈ I, koszulSign r I * a r * z (I.erase r) := by
  simp [wedge]

/-- The coefficients of a contraction. -/
theorem contract_apply [Fintype ι] (b : ι → A) (z : Finset ι → A) (I : Finset ι) :
    contract b z I = ∑ r ∈ Iᶜ, koszulSign r I * b r * z (insert r I) := by
  simp [contract]

/-- A Koszul sign is a square root of `1`. -/
theorem koszulSign_mul_self (r : ι) (I : Finset ι) :
    (koszulSign r I : A) * koszulSign r I = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- Removing an element that precedes `r` changes the sign of `r`. -/
theorem koszulSign_erase_of_lt {r s : ι} {I : Finset ι} (hs : s ∈ I) (h : s < r) :
    (koszulSign r (I.erase s) : A) = -koszulSign r I := by
  unfold koszulSign
  have hmem : s ∈ I.filter (· < r) := Finset.mem_filter.2 ⟨hs, h⟩
  rw [Finset.filter_erase, ← Finset.card_erase_add_one hmem, pow_succ]
  ring

/-- Removing an element that does not precede `r` keeps the sign of `r`. -/
theorem koszulSign_erase_of_not_lt {r s : ι} {I : Finset ι} (h : ¬ s < r) :
    (koszulSign r (I.erase s) : A) = koszulSign r I := by
  unfold koszulSign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun hmem => h (Finset.mem_filter.1 hmem).2

/-- Adding a new element that precedes `r` changes the sign of `r`. -/
theorem koszulSign_insert_of_lt {r s : ι} {I : Finset ι} (hs : s ∉ I) (h : s < r) :
    (koszulSign r (insert s I) : A) = -koszulSign r I := by
  unfold koszulSign
  have hmem : s ∉ I.filter (· < r) := fun hm => hs (Finset.mem_filter.1 hm).1
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hmem, pow_succ]
  ring

/-- Adding an element that does not precede `r` keeps the sign of `r`. -/
theorem koszulSign_insert_of_not_lt {r s : ι} {I : Finset ι} (h : ¬ s < r) :
    (koszulSign r (insert s I) : A) = koszulSign r I := by
  unfold koszulSign
  rw [Finset.filter_insert, if_neg h]

/-- Two elements of a set can be removed in either order, with opposite signs. -/
theorem koszulSign_erase_erase {r s : ι} {I : Finset ι} (hr : r ∈ I) (hs : s ∈ I) (h : r ≠ s) :
    (koszulSign r I * koszulSign s (I.erase r) + koszulSign s I * koszulSign r (I.erase s) : A)
      = 0 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [koszulSign_erase_of_lt hr h', koszulSign_erase_of_not_lt (not_lt.2 h'.le)]
    ring
  · rw [koszulSign_erase_of_not_lt (not_lt.2 h'.le), koszulSign_erase_of_lt hs h']
    ring

/-- Two new elements can be added to a set in either order, with opposite signs. -/
theorem koszulSign_insert_insert {r s : ι} {I : Finset ι} (hr : r ∉ I) (hs : s ∉ I)
    (h : r ≠ s) :
    (koszulSign r I * koszulSign s (insert r I) + koszulSign s I * koszulSign r (insert s I) : A)
      = 0 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [koszulSign_insert_of_lt hr h', koszulSign_insert_of_not_lt (not_lt.2 h'.le)]
    ring
  · rw [koszulSign_insert_of_not_lt (not_lt.2 h'.le), koszulSign_insert_of_lt hs h']
    ring

/-- Adding a new element and removing an old one can be done in either order, with opposite
signs. -/
theorem koszulSign_insert_erase {r s : ι} {I : Finset ι} (hr : r ∉ I) (hs : s ∈ I) :
    (koszulSign r I * koszulSign s (insert r I) + koszulSign s I * koszulSign r (I.erase s) : A)
      = 0 := by
  have h : r ≠ s := fun h => hr (h ▸ hs)
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [koszulSign_insert_of_lt hr h', koszulSign_erase_of_not_lt (not_lt.2 h'.le)]
    ring
  · rw [koszulSign_insert_of_not_lt (not_lt.2 h'.le), koszulSign_erase_of_lt hs h']
    ring

/-- A double sum over the ordered pairs of distinct elements of a finite set vanishes when the
terms of the two orders of every pair cancel. -/
theorem sum_sum_erase_eq_zero (I : Finset ι) (T : ι → ι → A)
    (h : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → T r s + T s r = 0) :
    ∑ r ∈ I, ∑ s ∈ I.erase r, T r s = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact h r hx.1 s hx.2.2 (Ne.symm hx.2.1)
  · rintro ⟨r, s⟩ hx _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    exact hx.2.1 heq.1
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨r, s⟩ _
    rfl

/-- Exterior multiplications by two vectors anticommute. -/
theorem wedge_comp_wedge_add (a a' : ι → A) :
    wedge a ∘ₗ wedge a' + wedge a' ∘ₗ wedge a = 0 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, LinearMap.zero_apply,
    Pi.zero_apply, wedge_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_sum_erase_eq_zero I _ fun r hr s hs hrs => ?_
  have h1 := koszulSign_erase_erase (A := A) hr hs hrs
  rw [Finset.erase_right_comm (a := s) (b := r)]
  linear_combination (a r * a' s + a' r * a s) * z ((I.erase r).erase s) * h1

/-- Exterior multiplication by a vector squares to zero. -/
theorem wedge_comp_wedge (a : ι → A) : wedge a ∘ₗ wedge a = 0 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, wedge_apply,
    Finset.mul_sum]
  refine sum_sum_erase_eq_zero I _ fun r hr s hs hrs => ?_
  have h1 := koszulSign_erase_erase (A := A) hr hs hrs
  rw [Finset.erase_right_comm (a := s) (b := r)]
  linear_combination a r * a s * z ((I.erase r).erase s) * h1

/-- Contractions with two covectors anticommute. -/
theorem contract_comp_contract_add [Fintype ι] (b b' : ι → A) :
    contract b ∘ₗ contract b' + contract b' ∘ₗ contract b = 0 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, LinearMap.zero_apply,
    Pi.zero_apply, contract_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.compl_insert]
  refine sum_sum_erase_eq_zero Iᶜ _ fun r hr s hs hrs => ?_
  have h1 := koszulSign_insert_insert (A := A) (Finset.mem_compl.1 hr) (Finset.mem_compl.1 hs)
    hrs
  rw [Finset.insert_comm s r I]
  linear_combination (b r * b' s + b' r * b s) * z (insert r (insert s I)) * h1

/-- Contraction with a covector squares to zero. -/
theorem contract_comp_contract [Fintype ι] (b : ι → A) : contract b ∘ₗ contract b = 0 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, contract_apply,
    Finset.mul_sum, Finset.compl_insert]
  refine sum_sum_erase_eq_zero Iᶜ _ fun r hr s hs hrs => ?_
  have h1 := koszulSign_insert_insert (A := A) (Finset.mem_compl.1 hr) (Finset.mem_compl.1 hs)
    hrs
  rw [Finset.insert_comm s r I]
  linear_combination b r * b s * z (insert r (insert s I)) * h1

/-- Contraction with a covector is an antiderivation of the exterior product: its
anticommutator with exterior multiplication by a vector is multiplication by the pairing of the
covector with the vector. -/
theorem contract_comp_wedge_add [Fintype ι] (a b : ι → A) :
    contract b ∘ₗ wedge a + wedge a ∘ₗ contract b = (∑ r, a r * b r) • LinearMap.id := by
  refine LinearMap.ext fun z => funext fun I => ?_
  have key1 : ∀ r ∈ Iᶜ, wedge a z (insert r I) = koszulSign r I * a r * z I +
      ∑ s ∈ I, koszulSign s (insert r I) * a s * z (insert r (I.erase s)) := by
    intro r hr
    have hr' : r ∉ I := Finset.mem_compl.1 hr
    rw [wedge_apply, Finset.sum_insert hr', koszulSign_insert_of_not_lt (lt_irrefl r),
      Finset.erase_insert hr']
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact hr' hs)]
  have key2 : ∀ s ∈ I, contract b z (I.erase s) = koszulSign s I * b s * z I +
      ∑ r ∈ Iᶜ, koszulSign r (I.erase s) * b r * z (insert r (I.erase s)) := by
    intro s hs
    have hs' : s ∉ Iᶜ := fun h => Finset.mem_compl.1 h hs
    rw [contract_apply, Finset.compl_erase, Finset.sum_insert hs',
      koszulSign_erase_of_not_lt (lt_irrefl s), Finset.insert_erase hs]
  have hA : ∑ r ∈ Iᶜ, koszulSign r I * b r * (koszulSign r I * a r * z I) =
      (∑ r ∈ Iᶜ, a r * b r) * z I := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    linear_combination (a r * b r * z I) * koszulSign_mul_self (A := A) r I
  have hB : ∑ s ∈ I, koszulSign s I * a s * (koszulSign s I * b s * z I) =
      (∑ s ∈ I, a s * b s) * z I := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination (a s * b s * z I) * koszulSign_mul_self (A := A) s I
  have hC : ∑ r ∈ Iᶜ, koszulSign r I * b r *
        ∑ s ∈ I, koszulSign s (insert r I) * a s * z (insert r (I.erase s)) +
      ∑ s ∈ I, koszulSign s I * a s *
        ∑ r ∈ Iᶜ, koszulSign r (I.erase s) * b r * z (insert r (I.erase s)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := I) (t := Iᶜ), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h1 := koszulSign_insert_erase (A := A) (Finset.mem_compl.1 hr) hs
    linear_combination a s * b r * z (insert r (I.erase s)) * h1
  have hsum : (∑ r ∈ Iᶜ, a r * b r) + ∑ s ∈ I, a s * b s = ∑ r, a r * b r :=
    Finset.sum_compl_add_sum I fun r => a r * b r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : contract b (wedge a z) I = ∑ r ∈ Iᶜ, koszulSign r I * b r *
      (koszulSign r I * a r * z I +
        ∑ s ∈ I, koszulSign s (insert r I) * a s * z (insert r (I.erase s))) := by
    rw [contract_apply]
    exact Finset.sum_congr rfl fun r hr => by rw [key1 r hr]
  have e2 : wedge a (contract b z) I = ∑ s ∈ I, koszulSign s I * a s *
      (koszulSign s I * b s * z I +
        ∑ r ∈ Iᶜ, koszulSign r (I.erase s) * b r * z (insert r (I.erase s))) := by
    rw [wedge_apply]
    exact Finset.sum_congr rfl fun s hs => by rw [key2 s hs]
  rw [e1, e2]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hA, hB, ← hsum]
  linear_combination hC

end KoszulIdentities

/-! ### The potential of a closed braid vanishes: `d₊² = 0`, `d₋² = 0`, `d₊ d₋ + d₋ d₊ = 0` -/

section PotentialSum

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*} [CommRing A]
  (x : Mark w → A)

/-- Two families indexed by a finite type have the same sum as soon as they agree away from two
different indices and their values at these two indices have the same sum. -/
theorem sum_eq_sum_of_pair {α : Type*} [Fintype α] [DecidableEq α] {f g : α → A} {l r : α}
    (hlr : l ≠ r) (h : ∀ s, s ≠ l → s ≠ r → f s = g s) (h2 : f l + f r = g l + g r) :
    ∑ s, f s = ∑ s, g s := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ l),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ l),
    ← Finset.add_sum_erase (Finset.univ.erase l) f
      (Finset.mem_erase.2 ⟨hlr.symm, Finset.mem_univ r⟩),
    ← Finset.add_sum_erase (Finset.univ.erase l) g
      (Finset.mem_erase.2 ⟨hlr.symm, Finset.mem_univ r⟩), ← add_assoc, ← add_assoc, h2]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hs
  exact h s hs.2.1 hs.1

/-- At level `0` the Koszul pair is that of the closing arc, which runs from the mark at the
last level to the mark at level `0`. -/
theorem rowPair_zero (ε : Fin w.length → Bool) (s : Fin m) :
    rowPair n w x ε (toLex (0, s)) =
      arcRow n (x (toLex (0, s))) (x (toLex (Fin.last w.length, s))) :=
  rfl

/-- Below the `j`-th letter the Koszul pair is the first pair of the crossing at its left
position, the second pair at its right position, and the pair of an arc elsewhere. -/
theorem rowPair_succ (ε : Fin w.length → Bool) (j : Fin w.length) (s : Fin m) :
    rowPair n w x ε (toLex (j.succ, s)) =
      if s = leftPos (w.get j).1 then
        firstRow n (x (below w j (leftPos (w.get j).1))) (x (below w j (rightPos (w.get j).1)))
          (x (above w j (rightPos (w.get j).1))) (x (above w j (leftPos (w.get j).1)))
      else if s = rightPos (w.get j).1 then
        secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
          (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
          (x (above w j (leftPos (w.get j).1)))
      else arcRow n (x (below w j s)) (x (above w j s)) :=
  rfl

/-- The two strands that a letter crosses are at different positions. -/
theorem leftPos_ne_rightPos (i : Fin (m - 1)) : leftPos i ≠ rightPos i := fun h =>
  (Nat.lt_succ_self i.val).ne (congrArg Fin.val h)

/-- The Koszul pairs of the pieces that end just below the `j`-th letter multiply to the sum
over the positions of the potential at the mark below minus the potential at the mark above. -/
theorem sum_rowPair_succ (ε : Fin w.length → Bool) (j : Fin w.length) :
    ∑ s : Fin m, (rowPair n w x ε (toLex (j.succ, s))).1 *
        (rowPair n w x ε (toLex (j.succ, s))).2 =
      ∑ s : Fin m, x (toLex (j.succ, s)) ^ (n + 1) -
        ∑ s : Fin m, x (toLex (j.castSucc, s)) ^ (n + 1) := by
  rw [← Finset.sum_sub_distrib]
  refine sum_eq_sum_of_pair (leftPos_ne_rightPos (w.get j).1) (fun s hl hr => ?_) ?_
  · rw [rowPair_succ, if_neg hl, if_neg hr]
    exact arcRow_fst_mul_snd n _ _
  · rw [rowPair_succ, rowPair_succ, if_pos rfl, if_neg (leftPos_ne_rightPos (w.get j).1).symm,
      if_pos rfl, firstRow_add_secondRow]
    simp only [below, above]
    ring

/-- **The potential of a closed braid vanishes**: in every resolution, the products of the two
entries of the Koszul pairs of all the pieces of the closed braid add up to zero, because every
mark is the end of one piece and the beginning of one piece. -/
theorem sum_rowPair (ε : Fin w.length → Bool) :
    ∑ r : Mark w, (rowPair n w x ε r).1 * (rowPair n w x ε r).2 = 0 := by
  have h1 : ∑ r : Mark w, (rowPair n w x ε r).1 * (rowPair n w x ε r).2 =
      ∑ k : Fin (w.length + 1), ∑ s : Fin m,
        (rowPair n w x ε (toLex (k, s))).1 * (rowPair n w x ε (toLex (k, s))).2 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ofLex _ _ fun r => rfl
  have h0 : ∑ s : Fin m, (rowPair n w x ε (toLex (0, s))).1 *
      (rowPair n w x ε (toLex (0, s))).2 =
      ∑ s : Fin m, x (toLex (0, s)) ^ (n + 1) -
        ∑ s : Fin m, x (toLex (Fin.last w.length, s)) ^ (n + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => arcRow_fst_mul_snd n _ _
  have e1 := Fin.sum_univ_succ fun k : Fin (w.length + 1) =>
    ∑ s : Fin m, x (toLex (k, s)) ^ (n + 1)
  have e2 := Fin.sum_univ_castSucc fun k : Fin (w.length + 1) =>
    ∑ s : Fin m, x (toLex (k, s)) ^ (n + 1)
  rw [h1, Fin.sum_univ_succ, h0, Finset.sum_congr rfl fun j _ => sum_rowPair_succ n w x ε j,
    Finset.sum_sub_distrib]
  linear_combination e2 - e1

/-- The differential `d₊` of the cube of resolutions squares to zero. -/
theorem dPlus_comp_dPlus : dPlus n w x ∘ₗ dPlus n w x = 0 :=
  LinearMap.ext fun z => funext fun ε =>
    LinearMap.congr_fun (contract_comp_contract fun r => (rowPair n w x ε r).2) (z ε)

/-- The differential `d₋` of the cube of resolutions squares to zero. -/
theorem dMinus_comp_dMinus : dMinus n w x ∘ₗ dMinus n w x = 0 :=
  LinearMap.ext fun z => funext fun ε =>
    LinearMap.congr_fun (wedge_comp_wedge fun r => (rowPair n w x ε r).1) (z ε)

/-- The differentials `d₊` and `d₋` of the cube of resolutions anticommute: in every resolution
their anticommutator is the multiplication by the potential of the closed braid, which
vanishes. -/
theorem dPlus_comp_dMinus_add :
    dPlus n w x ∘ₗ dMinus n w x + dMinus n w x ∘ₗ dPlus n w x = 0 :=
  LinearMap.ext fun z => funext fun ε => by
    have h := LinearMap.congr_fun (contract_comp_wedge_add (fun r => (rowPair n w x ε r).1)
      fun r => (rowPair n w x ε r).2) (z ε)
    rw [sum_rowPair, zero_smul] at h
    exact h

end PotentialSum

/-! ### The maps between resolutions: `d_v² = 0` and `d_v` anticommutes with `d₊` and `d₋` -/

section Vertical

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*} [CommRing A]
  (x : Mark w → A)

/-- The number of wide edges of the resolution `ε` at the crossings before `j`. -/
def wideBefore (ε : Fin w.length → Bool) (j : Fin w.length) : ℕ :=
  (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card

/-- The factor of the map between the two resolutions of the crossing `j` at the set `I`. -/
def vertFactor (j : Fin w.length) (I : Finset (Mark w)) : A :=
  if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w x j else 1

/-- The coefficients of the vertical differential. -/
theorem dVert_apply (z : CubeSpace w A) (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    dVert w x z ε I = ∑ j : Fin w.length,
      if ε j = !(w.get j).2 then
        (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
          z (Function.update ε j (w.get j).2) I
      else 0 := by
  simp only [dVert, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ε j = !(w.get j).2
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- A double sum of terms that vanish on the diagonal and are antisymmetric off it is zero. -/
theorem sum_sum_eq_zero_of_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι → A)
    (h₀ : ∀ j, T j j = 0) (h : ∀ j k, j ≠ k → T j k + T k j = 0) :
    ∑ j, ∑ k, T j k = 0 := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ) (f := T)]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun p _ => Prod.swap_swap p)
  · rintro ⟨j, k⟩ -
    by_cases hjk : j = k
    · subst hjk
      simp [h₀]
    · exact h j k hjk
  · rintro ⟨j, k⟩ - hne hfix
    apply hne
    have hjk : k = j := congrArg Prod.fst hfix
    subst hjk
    exact h₀ k

variable {w} in
/-- Changing a resolution at a later crossing does not change the number of wide edges before
`j`. -/
theorem wideBefore_update_of_lt {ε : Fin w.length → Bool} {j k : Fin w.length} (hjk : j < k)
    (b : Bool) : wideBefore w (Function.update ε k b) j = wideBefore w ε j := by
  unfold wideBefore
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, by rwa [Function.update_of_ne (hl.trans hjk).ne] at h⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, by rwa [Function.update_of_ne (hl.trans hjk).ne]⟩

variable {w} in
/-- Changing the resolution of an earlier crossing `j` changes the parity of the number of wide
edges before `k`. -/
theorem neg_one_pow_wideBefore_update {ε : Fin w.length → Bool} {j k : Fin w.length}
    (hjk : j < k) (b : Bool) (hj : ε j = !b) :
    (-1 : A) ^ wideBefore w (Function.update ε j b) k = -(-1) ^ wideBefore w ε k := by
  unfold wideBefore
  cases b with
  | true =>
    have hset : (Finset.univ.filter fun l : Fin w.length =>
        l < k ∧ Function.update ε j true l = true) =
        insert j (Finset.univ.filter fun l : Fin w.length => l < k ∧ ε l = true) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = j
      · subst hl
        simp [hjk]
      · simp [hl]
    have hnot : j ∉ Finset.univ.filter fun l : Fin w.length => l < k ∧ ε l = true := by
      simp [hj]
    rw [hset, Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  | false =>
    have hset : (Finset.univ.filter fun l : Fin w.length => l < k ∧ ε l = true) =
        insert j (Finset.univ.filter fun l : Fin w.length =>
          l < k ∧ Function.update ε j false l = true) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = j
      · subst hl
        simp [hjk, hj]
      · simp [hl]
    have hnot : j ∉ Finset.univ.filter fun l : Fin w.length =>
        l < k ∧ Function.update ε j false l = true := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnot, pow_succ]
    ring

/-- The square of the vertical differential vanishes: the two orders of changing two crossings
have opposite signs. -/
theorem dVert_comp_dVert : dVert w x ∘ₗ dVert w x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  rw [LinearMap.comp_apply, dVert_apply]
  simp only [dVert_apply, LinearMap.zero_apply, Pi.zero_apply]
  have key : ∀ j : Fin w.length,
      (if ε j = !(w.get j).2 then
        (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
          ∑ k : Fin w.length,
            if Function.update ε j (w.get j).2 k = !(w.get k).2 then
              (-1) ^ (I.card + wideBefore w (Function.update ε j (w.get j).2) k) *
                vertFactor w x k I *
                z (Function.update (Function.update ε j (w.get j).2) k (w.get k).2) I
            else 0
      else 0) =
      ∑ k : Fin w.length,
        if ε j = !(w.get j).2 ∧ Function.update ε j (w.get j).2 k = !(w.get k).2 then
          (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
            ((-1) ^ (I.card + wideBefore w (Function.update ε j (w.get j).2) k) *
              vertFactor w x k I *
              z (Function.update (Function.update ε j (w.get j).2) k (w.get k).2) I)
        else 0 := by
    intro j
    by_cases hj : ε j = !(w.get j).2
    · rw [if_pos hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : Function.update ε j (w.get j).2 k = !(w.get k).2
      · rw [if_pos hk, if_pos ⟨hj, hk⟩]
      · rw [if_neg hk, if_neg fun h => hk h.2, mul_zero]
    · rw [if_neg hj]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [if_neg fun h => hj h.1]
  rw [Finset.sum_congr rfl fun j _ => key j]
  refine sum_sum_eq_zero_of_antisymm _ (fun j => ?_) ?_
  · rw [if_neg]
    rintro ⟨-, h⟩
    rw [Function.update_self] at h
    simp at h
  · have hlt : ∀ j k : Fin w.length, j < k →
        (if ε j = !(w.get j).2 ∧ Function.update ε j (w.get j).2 k = !(w.get k).2 then
          (-1) ^ (I.card + wideBefore w ε j) * vertFactor w x j I *
            ((-1) ^ (I.card + wideBefore w (Function.update ε j (w.get j).2) k) *
              vertFactor w x k I *
              z (Function.update (Function.update ε j (w.get j).2) k (w.get k).2) I)
        else 0) +
        (if ε k = !(w.get k).2 ∧ Function.update ε k (w.get k).2 j = !(w.get j).2 then
          (-1) ^ (I.card + wideBefore w ε k) * vertFactor w x k I *
            ((-1) ^ (I.card + wideBefore w (Function.update ε k (w.get k).2) j) *
              vertFactor w x j I *
              z (Function.update (Function.update ε k (w.get k).2) j (w.get j).2) I)
        else 0) = 0 := by
      intro j k hjk
      rw [Function.update_of_ne hjk.ne', Function.update_of_ne hjk.ne,
        Function.update_comm hjk.ne]
      by_cases h : ε j = !(w.get j).2 ∧ ε k = !(w.get k).2
      · rw [if_pos h, if_pos h.symm, wideBefore_update_of_lt hjk, pow_add, pow_add,
          neg_one_pow_wideBefore_update hjk _ h.1]
        ring
      · rw [if_neg h, if_neg fun h' => h h'.symm, add_zero]
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hlt j k h
    · rw [add_comm]
      exact hlt k j h

/-- The coefficients of the differential `d₊`. -/
theorem dPlus_apply (z : CubeSpace w A) (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    dPlus n w x z ε I =
      ∑ r ∈ Iᶜ, koszulSign r I * (rowPair n w x ε r).2 * z ε (insert r I) := by
  simp only [dPlus, contract, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The coefficients of the differential `d₋`. -/
theorem dMinus_apply (z : CubeSpace w A) (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    dMinus n w x z ε I =
      ∑ r ∈ I, koszulSign r I * (rowPair n w x ε r).1 * z ε (I.erase r) := by
  simp only [dMinus, wedge, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The Koszul pair at a mark below the crossing `j`. -/
theorem rowPair_below (ε : Fin w.length → Bool) (j : Fin w.length) (s : Fin m) :
    rowPair n w x ε (below w j s) =
      if s = leftPos (w.get j).1 then
        firstRow n (x (below w j (leftPos (w.get j).1))) (x (below w j (rightPos (w.get j).1)))
          (x (above w j (rightPos (w.get j).1))) (x (above w j (leftPos (w.get j).1)))
      else if s = rightPos (w.get j).1 then
        secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
          (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
          (x (above w j (leftPos (w.get j).1)))
      else arcRow n (x (below w j s)) (x (above w j s)) :=
  rfl

/-- The Koszul pair at a mark other than the second mark of the crossing `j` does not depend on
the resolution of `j`. -/
theorem rowPair_update_of_ne (ε : Fin w.length → Bool) (j : Fin w.length) (b : Bool)
    {r : Mark w} (hr : r ≠ secondMark w j) :
    rowPair n w x (Function.update ε j b) r = rowPair n w x ε r := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero => rfl
  | succ j' =>
    change rowPair n w x (Function.update ε j b) (below w j' s) = rowPair n w x ε (below w j' s)
    rw [rowPair_below, rowPair_below]
    by_cases hjj : j' = j
    · subst hjj
      have hs : s ≠ rightPos (w.get j').1 := by
        rintro rfl
        exact hr rfl
      rw [if_neg hs, if_neg hs]
    · rw [Function.update_of_ne hjj]

/-- The Koszul pair at the second mark of the crossing `j` is the second pair of the crossing,
in the resolution of `j`. -/
theorem rowPair_secondMark (ε : Fin w.length → Bool) (j : Fin w.length) :
    rowPair n w x ε (secondMark w j) =
      secondRow n (ε j) (x (below w j (leftPos (w.get j).1)))
        (x (below w j (rightPos (w.get j).1))) (x (above w j (rightPos (w.get j).1)))
        (x (above w j (leftPos (w.get j).1))) := by
  have hne : rightPos (w.get j).1 ≠ leftPos (w.get j).1 := by
    intro h
    have := congrArg Fin.val h
    simp [rightPos, leftPos] at this
  change rowPair n w x ε (below w j (rightPos (w.get j).1)) = _
  rw [rowPair_below, if_neg hne, if_pos rfl]

variable {w} in
/-- The second Koszul pairs of the two resolutions of a crossing differ by the factor of the
vertical map, on the second entries: for a mark `r` outside `I`. -/
theorem vertFactor_mul_rowPair_snd {ε : Fin w.length → Bool} {j : Fin w.length}
    (hj : ε j = !(w.get j).2) {I : Finset (Mark w)} {r : Mark w} (hr : r ∉ I) :
    vertFactor w x j I * (rowPair n w x (Function.update ε j (w.get j).2) r).2 =
      (rowPair n w x ε r).2 * vertFactor w x j (insert r I) := by
  by_cases hrs : r = secondMark w j
  · subst hrs
    rw [rowPair_secondMark, rowPair_secondMark, Function.update_self, hj]
    have h1 : decide (secondMark w j ∈ I) = false := decide_eq_false hr
    have h2 : decide (secondMark w j ∈ insert (secondMark w j) I) = true :=
      decide_eq_true (Finset.mem_insert_self _ _)
    unfold vertFactor
    rw [h1, h2]
    have hc : chiFactor w x j = x (above w j (leftPos (w.get j).1)) -
        x (below w j (rightPos (w.get j).1)) := rfl
    rw [hc]
    generalize (w.get j).2 = b
    cases b <;> simp [secondRow]
    ring
  · rw [rowPair_update_of_ne n w x ε j _ hrs]
    have h : decide (secondMark w j ∈ insert r I) = decide (secondMark w j ∈ I) := by
      congr 1
      simp [Finset.mem_insert, Ne.symm hrs]
    unfold vertFactor
    rw [h, mul_comm]

variable {w} in
/-- The second Koszul pairs of the two resolutions of a crossing differ by the factor of the
vertical map, on the first entries: for a mark `r` in `I`. -/
theorem vertFactor_mul_rowPair_fst {ε : Fin w.length → Bool} {j : Fin w.length}
    (hj : ε j = !(w.get j).2) {I : Finset (Mark w)} {r : Mark w} (hr : r ∈ I) :
    vertFactor w x j I * (rowPair n w x (Function.update ε j (w.get j).2) r).1 =
      (rowPair n w x ε r).1 * vertFactor w x j (I.erase r) := by
  by_cases hrs : r = secondMark w j
  · subst hrs
    rw [rowPair_secondMark, rowPair_secondMark, Function.update_self, hj]
    have h1 : decide (secondMark w j ∈ I) = true := decide_eq_true hr
    have h2 : decide (secondMark w j ∈ I.erase (secondMark w j)) = false :=
      decide_eq_false (Finset.notMem_erase _ _)
    unfold vertFactor
    rw [h1, h2]
    have hc : chiFactor w x j = x (above w j (leftPos (w.get j).1)) -
        x (below w j (rightPos (w.get j).1)) := rfl
    rw [hc]
    generalize (w.get j).2 = b
    cases b <;> simp [secondRow]
    ring
  · rw [rowPair_update_of_ne n w x ε j _ hrs]
    have h : decide (secondMark w j ∈ I.erase r) = decide (secondMark w j ∈ I) := by
      congr 1
      simp [Finset.mem_erase, Ne.symm hrs]
    unfold vertFactor
    rw [h, mul_comm]

/-- The vertical differential anticommutes with `d₊`. -/
theorem dVert_comp_dPlus_add :
    dVert w x ∘ₗ dPlus n w x + dPlus n w x ∘ₗ dVert w x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  change dVert w x (dPlus n w x z) ε I + dPlus n w x (dVert w x z) ε I = 0
  rw [dVert_apply, dPlus_apply]
  simp only [dPlus_apply, dVert_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ε j = !(w.get j).2
  · simp only [if_pos hj]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrI : r ∉ I := Finset.mem_compl.mp hr
    have hK := vertFactor_mul_rowPair_snd n x hj hrI
    rw [Finset.card_insert_of_notMem hrI]
    linear_combination ((-1) ^ (I.card + wideBefore w ε j) * koszulSign r I *
      z (Function.update ε j (w.get j).2) (insert r I)) * hK
  · simp only [if_neg hj, mul_zero, Finset.sum_const_zero, add_zero]

/-- The vertical differential anticommutes with `d₋`. -/
theorem dVert_comp_dMinus_add :
    dVert w x ∘ₗ dMinus n w x + dMinus n w x ∘ₗ dVert w x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  change dVert w x (dMinus n w x z) ε I + dMinus n w x (dVert w x z) ε I = 0
  rw [dVert_apply, dMinus_apply]
  simp only [dMinus_apply, dVert_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ε j = !(w.get j).2
  · simp only [if_pos hj]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hK := vertFactor_mul_rowPair_fst n x hj hr
    have hcard : I.card = (I.erase r).card + 1 := (Finset.card_erase_add_one hr).symm
    rw [hcard]
    linear_combination ((-1) ^ ((I.erase r).card + 1 + wideBefore w ε j) * koszulSign r I *
      z (Function.update ε j (w.get j).2) (I.erase r)) * hK
  · simp only [if_neg hj, mul_zero, Finset.sum_const_zero, add_zero]

end Vertical

/-! ### The three differentials are homogeneous for the gradings -/

section Gradings

open MatrixFactorization

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- Membership in a piece of the cube of resolutions, coefficient by coefficient: a coefficient
at a resolution and a set of the right homological and filtration degrees is homogeneous of the
degree that the quantum degree prescribes, and every other coefficient vanishes. -/
theorem mem_cubePiece_iff (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    z ∈ cubePiece n w i j p ↔ ∀ (ε : Fin w.length → Bool) (I : Finset (Mark w)),
      (cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m →
        HasDegree (z ε I) (j - n * (writhe w + m - 2 * (I.card : ℤ)) - qShift w ε I)) ∧
      (¬(cubeDegree w ε + I.card - m = i ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m) →
        z ε I = 0) := by
  simp only [cubePiece, Submodule.mem_iInf, Submodule.mem_comap]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  split_ifs with h
  · simp [h, MvPolynomial.mem_weightedHomogeneousSubmodule, HasDegree, coeff]
  · simp [h, coeff]

/-- The pieces of a fixed bidegree decrease as the filtration degree grows. -/
theorem cubePiece_antitone (i j : ℤ) : Antitone (cubePiece n w i j) := by
  intro p p' hpp' z hz
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h' : cubeDegree w ε + I.card - m = i ∧ p' ≤ 2 * (I.card : ℤ) - writhe w - m
    · exact (hz ε I).1 h'
    · rw [(hz ε I).2 h']
      exact HasDegree.zero _
  · exact (hz ε I).2 fun h' => h ⟨h'.1, hpp'.trans h'.2⟩

/-- The filtration of a bidegree stops: past the filtration degree of the full set of marks the
piece is zero. -/
theorem cubePiece_eq_bot_of_lt (i j p : ℤ)
    (hp : 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m < p) :
    cubePiece n w i j p = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_cubePiece_iff] at hz
  rw [Submodule.mem_bot]
  funext ε I
  refine (hz ε I).2 fun h => ?_
  have hcard : I.card ≤ (w.length + 1) * m := by
    have := Finset.card_le_univ I
    simpa [Mark] using this
  have : ((I.card : ℕ) : ℤ) ≤ (((w.length + 1) * m : ℕ) : ℤ) := by exact_mod_cast hcard
  omega

/-- The filtration of a bidegree is exhausted at the filtration degree of the empty set of
marks: below it the piece does not change. -/
theorem cubePiece_eq_of_le (i j p : ℤ) (hp : p ≤ -writhe w - m) :
    cubePiece n w i j p = cubePiece n w i j (-writhe w - m) := by
  ext z
  rw [mem_cubePiece_iff, mem_cubePiece_iff]
  refine forall_congr' fun ε => forall_congr' fun I => ?_
  have h1 : p ≤ 2 * (I.card : ℤ) - writhe w - m := by
    have : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
    omega
  have h2 : -writhe w - (m : ℤ) ≤ 2 * (I.card : ℤ) - writhe w - m := by
    have : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
    omega
  simp only [h1, h2, and_true]

/-- The second mark of a crossing is the mark `toLex (l, s)` exactly when `l` is the level below
the crossing and `s` is its right position. -/
theorem secondMark_eq_toLex_iff (j : Fin w.length) (l : Fin (w.length + 1)) (s : Fin m) :
    secondMark w j = toLex (l, s) ↔ l = j.succ ∧ s = rightPos (w.get j).1 := by
  simp only [secondMark, below, toLex_inj, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- Distinct crossings have distinct second marks. -/
theorem secondMark_injective : Function.Injective (secondMark w) := by
  intro j j' h
  have h' := (secondMark_eq_toLex_iff w j j'.succ (rightPos (w.get j').1)).mp h
  exact (Fin.succ_injective _ h'.1).symm

/-- The number `2` if the mark `r` is the second mark of a wide edge of the resolution `ε`, and
`0` otherwise: the amount by which the mark `r` shifts the `q`-exponent `qShift` of the sets
that contain it. -/
def wideShift (ε : Fin w.length → Bool) (r : Mark w) : ℤ :=
  if ∃ j, ε j = true ∧ secondMark w j = r then 2 else 0

/-- At the second mark of the `j`-th crossing the shift is `2` for a wide edge and `0` for the
oriented resolution. -/
theorem wideShift_secondMark (ε : Fin w.length → Bool) (j : Fin w.length) :
    wideShift w ε (secondMark w j) = if ε j = true then 2 else 0 := by
  unfold wideShift
  refine if_congr ⟨?_, fun h => ⟨j, h, rfl⟩⟩ rfl rfl
  rintro ⟨j', h, e⟩
  rwa [← secondMark_injective w e]

/-- At a mark that is not the second mark of a crossing the shift is `0`. -/
theorem wideShift_of_forall_ne (ε : Fin w.length → Bool) (r : Mark w)
    (h : ∀ j, secondMark w j ≠ r) : wideShift w ε r = 0 := by
  unfold wideShift
  exact if_neg fun ⟨j, _, e⟩ => h j e

/-- Adding a mark `r` to a set shifts the `q`-exponent by `wideShift w ε r`. -/
theorem qShift_insert (ε : Fin w.length → Bool) (I : Finset (Mark w)) (r : Mark w)
    (hr : r ∉ I) : qShift w ε (insert r I) = qShift w ε I + wideShift w ε r := by
  have key : ((Finset.univ.filter fun j : Fin w.length =>
      ε j = true ∧ secondMark w j ∈ insert r I).card : ℤ)
      = (Finset.univ.filter fun j : Fin w.length => ε j = true ∧ secondMark w j ∈ I).card
        + (if ∃ j, ε j = true ∧ secondMark w j = r then 1 else 0) := by
    by_cases h : ∃ j, ε j = true ∧ secondMark w j = r
    · obtain ⟨j₀, hε, rfl⟩ := h
      have hset : (Finset.univ.filter fun j : Fin w.length =>
          ε j = true ∧ secondMark w j ∈ insert (secondMark w j₀) I)
          = insert j₀ (Finset.univ.filter fun j : Fin w.length =>
            ε j = true ∧ secondMark w j ∈ I) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl (secondMark_injective w h2)
          · exact Or.inr ⟨h1, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hε, Or.inl rfl⟩
          · exact ⟨h1, Or.inr h2⟩
      rw [hset, Finset.card_insert_of_notMem (by simp [hr]), if_pos ⟨j₀, hε, rfl⟩]
      push_cast
      rfl
    · have hset : (Finset.univ.filter fun j : Fin w.length =>
          ε j = true ∧ secondMark w j ∈ insert r I)
          = Finset.univ.filter fun j : Fin w.length => ε j = true ∧ secondMark w j ∈ I := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact absurd ⟨j, h1, h2⟩ h
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, Or.inr h2⟩
      rw [hset, if_neg h, add_zero]
  unfold qShift wideShift
  rw [key]
  split_ifs <;> ring

/-- Removing a mark `r` from a set shifts the `q`-exponent by `-wideShift w ε r`. -/
theorem qShift_erase (ε : Fin w.length → Bool) (I : Finset (Mark w)) (r : Mark w)
    (hr : r ∈ I) : qShift w ε (I.erase r) = qShift w ε I - wideShift w ε r := by
  have h := qShift_insert w ε (I.erase r) r (Finset.notMem_erase r I)
  rw [Finset.insert_erase hr] at h
  rw [h]
  ring

/-- The sign of the position of a mark in a set is a constant: homogeneous of degree `0`. -/
theorem hasDegree_koszulSign (r : Mark w) (I : Finset (Mark w)) :
    HasDegree (koszulSign r I : MvPolynomial (Mark w) ℚ) 0 := by
  unfold koszulSign
  exact (HasDegree.one.neg.pow _).congr (mul_zero _)

/-- A mark at a level below a crossing, at a position other than the right position of the
crossing, is not the second mark of a crossing. -/
theorem secondMark_ne_of_ne_rightPos (j : Fin w.length) (s : Fin m)
    (hs : s ≠ rightPos (w.get j).1) (j' : Fin w.length) :
    secondMark w j' ≠ toLex (j.succ, s) := by
  intro h
  obtain ⟨e1, e2⟩ := (secondMark_eq_toLex_iff w j' j.succ s).mp h
  have := Fin.succ_injective _ e1
  subst this
  exact hs e2

/-- A mark at the level `0` is not the second mark of a crossing. -/
theorem secondMark_ne_zero (s : Fin m) (j' : Fin w.length) :
    secondMark w j' ≠ toLex (0, s) := fun h =>
  Fin.succ_ne_zero j' ((secondMark_eq_toLex_iff w j' 0 s).mp h).1.symm

/-- The second entry `b` of the Koszul pair at the mark `r`, the marks taking as values their
variables, is homogeneous of degree `2 + wideShift w ε r`: of degree `4` at the second mark of a
wide edge and of degree `2` at every other mark. -/
theorem hasDegree_rowPair_snd (ε : Fin w.length → Bool) (r : Mark w) :
    HasDegree (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε r).2
      (2 + wideShift w ε r) := by
  obtain ⟨l, s, rfl⟩ : ∃ l s, r = toLex (l, s) := ⟨(ofLex r).1, (ofLex r).2, rfl⟩
  induction l using Fin.cases with
  | zero =>
    rw [wideShift_of_forall_ne w ε _ (secondMark_ne_zero w s)]
    rw [rowPair_zero, arcRow]
    exact ((HasDegree.X _).sub (HasDegree.X _)).congr (by ring)
  | succ j =>
    rw [rowPair_succ]
    split_ifs with h1 h2
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s
        (h1 ▸ leftPos_ne_rightPos _))]
      simp only [firstRow]
      exact ((((HasDegree.X _).add (HasDegree.X _)).sub (HasDegree.X _)).sub
        (HasDegree.X _)).congr (by ring)
    · have hr : (toLex (j.succ, s) : Mark w) = secondMark w j := by rw [h2]; rfl
      rw [hr, wideShift_secondMark]
      simp only [secondRow]
      cases ε j
      · simpa using (HasDegree.X _).sub (HasDegree.X _)
      · simpa using ((HasDegree.X _).sub (HasDegree.X _)).mul
          ((HasDegree.X _).sub (HasDegree.X _))
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s h2)]
      simp only [arcRow]
      exact ((HasDegree.X _).sub (HasDegree.X _)).congr (by ring)

/-- The first entry `a` of the Koszul pair at the mark `r`, the marks taking as values their
variables, is homogeneous of degree `2 n - wideShift w ε r`: of degree `2 n - 2` at the second
mark of a wide edge and of degree `2 n` at every other mark. -/
theorem hasDegree_rowPair_fst (ε : Fin w.length → Bool) (r : Mark w) :
    HasDegree (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε r).1
      (2 * n - wideShift w ε r) := by
  obtain ⟨l, s, rfl⟩ : ∃ l s, r = toLex (l, s) := ⟨(ofLex r).1, (ofLex r).2, rfl⟩
  induction l using Fin.cases with
  | zero =>
    rw [wideShift_of_forall_ne w ε _ (secondMark_ne_zero w s)]
    rw [rowPair_zero, arcRow]
    exact (hasDegree_arcPoly n (HasDegree.X _) (HasDegree.X _)).congr (by ring)
  | succ j =>
    rw [rowPair_succ]
    split_ifs with h1 h2
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s
        (h1 ▸ leftPos_ne_rightPos _))]
      simp only [firstRow]
      exact ((hasDegree_wideEdgeU₁ n _ _ _ _).add (((HasDegree.X _).mul
        (hasDegree_wideEdgeU₂ n _ _ _ _)).congr (by ring))).congr (by ring)
    · have hr : (toLex (j.succ, s) : Mark w) = secondMark w j := by rw [h2]; rfl
      rw [hr, wideShift_secondMark]
      simp only [secondRow]
      cases ε j
      · simpa using ((hasDegree_wideEdgeU₂ n _ _ _ _).mul
          ((HasDegree.X _).sub (HasDegree.X _))).congr (by ring)
      · simpa using hasDegree_wideEdgeU₂ n _ _ _ _
    · rw [wideShift_of_forall_ne w ε _ (secondMark_ne_of_ne_rightPos w j s h2)]
      simp only [arcRow]
      exact (hasDegree_arcPoly n (HasDegree.X _) (HasDegree.X _)).congr (by ring)

/-- The differential `d₊` lowers the homological degree by one, raises the quantum degree by
`2 n + 2` and lowers the filtration degree by two: it is homogeneous of the triple degree
`(-1, 2 n + 2, -2)`. -/
theorem dPlusPoly_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dPlusPoly n w z ∈ cubePiece n w (i - 1) (j + 2 * n + 2) (p - 2) := by
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  rw [show dPlusPoly n w z ε I = _ from dPlus_apply n w MvPolynomial.X z ε I]
  have hcond : ∀ r ∈ Iᶜ,
      (cubeDegree w ε + (insert r I).card - m = i ∧
        p ≤ 2 * ((insert r I).card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i - 1 ∧ p - 2 ≤ 2 * (I.card : ℤ) - writhe w - m) := by
    intro r hr
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hr)]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun r hr => ?_
    have hr' := Finset.mem_compl.mp hr
    refine (((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_snd n w ε r)).mul
      ((hz ε (insert r I)).1 ((hcond r hr).mpr h))).congr ?_
    rw [qShift_insert w ε I r hr', Finset.card_insert_of_notMem hr']
    push_cast
    ring
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [(hz ε (insert r I)).2 fun h' => h ((hcond r hr).mp h'), mul_zero]

/-- The differential `d₋` raises the homological degree by one, preserves the quantum degree
and raises the filtration degree by two. -/
theorem dMinus_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dMinus n w MvPolynomial.X z ∈ cubePiece n w (i + 1) j (p + 2) := by
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  rw [dMinus_apply]
  have hcard : ∀ r ∈ I, ((I.erase r).card : ℤ) = I.card - 1 := by
    intro r hr
    rw [Finset.card_erase_of_mem hr, Nat.cast_sub (Finset.card_pos.mpr ⟨r, hr⟩)]
    rfl
  have hcond : ∀ r ∈ I,
      (cubeDegree w ε + (I.erase r).card - m = i ∧
        p ≤ 2 * ((I.erase r).card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i + 1 ∧ p + 2 ≤ 2 * (I.card : ℤ) - writhe w - m) := by
    intro r hr
    rw [hcard r hr]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun r hr => ?_
    refine (((hasDegree_koszulSign w r I).mul (hasDegree_rowPair_fst n w ε r)).mul
      ((hz ε (I.erase r)).1 ((hcond r hr).mpr h))).congr ?_
    rw [qShift_erase w ε I r hr, hcard r hr]
    ring
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [(hz ε (I.erase r)).2 fun h' => h ((hcond r hr).mp h'), mul_zero]

/-- Making the `j`-th crossing a wide edge adds `j` to the wide edges with a property `Q`, when
`j` has the property. -/
theorem card_filter_update_true (ε : Fin w.length → Bool) (j : Fin w.length) (hj : ε j = false)
    (Q : Fin w.length → Prop) [DecidablePred Q] :
    ((Finset.univ.filter fun l => Function.update ε j true l = true ∧ Q l).card : ℤ)
      = (Finset.univ.filter fun l => ε l = true ∧ Q l).card + if Q j then 1 else 0 := by
  by_cases hQ : Q j
  · have hset : (Finset.univ.filter fun l => Function.update ε j true l = true ∧ Q l)
        = insert j (Finset.univ.filter fun l => ε l = true ∧ Q l) := by
      ext l
      by_cases hl : l = j
      · subst hl
        simp [hQ]
      · simp [hl]
    rw [hset, Finset.card_insert_of_notMem (by simp [hj]), if_pos hQ]
    push_cast
    rfl
  · have hset : (Finset.univ.filter fun l => Function.update ε j true l = true ∧ Q l)
        = Finset.univ.filter fun l => ε l = true ∧ Q l := by
      ext l
      by_cases hl : l = j
      · subst hl
        simp [hQ, hj]
      · simp [Function.update_of_ne hl]
    rw [hset, if_neg hQ, add_zero]

/-- The map of the `j`-th crossing raises the homological degree of the resolution by one: the
resolution it starts from has homological degree one less than the resolution it arrives at. -/
theorem cubeDegree_update (ε : Fin w.length → Bool) (j : Fin w.length)
    (hj : ε j = !(w.get j).2) :
    cubeDegree w (Function.update ε j (w.get j).2) = cubeDegree w ε - 1 := by
  unfold cubeDegree
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (a := j) _ (fun l => if ε l = true then
      (if (w.get l).2 = true then (-1 : ℤ) else 1) else 0) (Finset.mem_univ j)]
  have hrest : ∑ l ∈ Finset.univ.erase j, (if Function.update ε j (w.get j).2 l = true then
        (if (w.get l).2 = true then (-1 : ℤ) else 1) else 0)
      = ∑ l ∈ Finset.univ.erase j, (if ε l = true then
        (if (w.get l).2 = true then (-1 : ℤ) else 1) else 0) :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, Function.update_self, hj]
  cases (w.get j).2
  · simp
  · simp
    ring

/-- The map of the `j`-th crossing shifts the `q`-exponent by the degree `2` of `chiFactor`
exactly at the sets where it multiplies by `chiFactor`. -/
theorem qShift_update (ε : Fin w.length → Bool) (I : Finset (Mark w)) (j : Fin w.length)
    (hj : ε j = !(w.get j).2) :
    qShift w (Function.update ε j (w.get j).2) I
      = qShift w ε I + if decide (secondMark w j ∈ I) = (w.get j).2 then 2 else 0 := by
  cases hb : (w.get j).2
  · have hj' : ε j = true := by rw [hj, hb]; rfl
    have hε : Function.update (Function.update ε j false) j true = ε := by
      rw [Function.update_idem, ← hj', Function.update_eq_self]
    have h1 := card_filter_update_true w (Function.update ε j false) j
      (Function.update_self ..) (fun l => secondMark w l ∈ I)
    have h2 := card_filter_update_true w (Function.update ε j false) j
      (Function.update_self ..) (fun l => (w.get l).2 = false)
    simp only [hε] at h1 h2
    unfold qShift
    rw [h1, h2, if_pos hb]
    by_cases hI : secondMark w j ∈ I <;> simp [hI] <;> ring
  · have hj' : ε j = false := by rw [hj, hb]; rfl
    have h1 := card_filter_update_true w ε j hj' (fun l => secondMark w l ∈ I)
    have h2 := card_filter_update_true w ε j hj' (fun l => (w.get l).2 = false)
    unfold qShift
    rw [h1, h2, if_neg (c := (w.get j).2 = false) (by rw [hb]; decide)]
    by_cases hI : secondMark w j ∈ I
    · simp [hI]
      ring
    · simp [hI]

/-- The differential `d_v` raises the homological degree by one and preserves the quantum
degree and the filtration degree. -/
theorem dVert_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dVert w MvPolynomial.X z ∈ cubePiece n w (i + 1) j p := by
  rw [mem_cubePiece_iff] at hz ⊢
  intro ε I
  rw [dVert_apply]
  have hcond : ∀ l : Fin w.length, ε l = !(w.get l).2 →
      ((cubeDegree w (Function.update ε l (w.get l).2) + I.card - m = i ∧
        p ≤ 2 * (I.card : ℤ) - writhe w - m) ↔
      (cubeDegree w ε + I.card - m = i + 1 ∧ p ≤ 2 * (I.card : ℤ) - writhe w - m)) := by
    intro l hl
    rw [cubeDegree_update w ε l hl]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasDegree.sum _ _ _ fun l _ => ?_
    by_cases hl : ε l = !(w.get l).2
    · rw [if_pos hl]
      have hsign : HasDegree ((-1 : MvPolynomial (Mark w) ℚ) ^ (I.card + wideBefore w ε l)) 0 :=
        (HasDegree.one.neg.pow _).congr (mul_zero _)
      have hfac : HasDegree
          (vertFactor w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) l I)
          (if decide (secondMark w l ∈ I) = (w.get l).2 then 2 else 0) := by
        unfold vertFactor
        split_ifs
        · exact (HasDegree.X _).sub (HasDegree.X _)
        · exact HasDegree.one
      refine ((hsign.mul hfac).mul ((hz _ I).1 ((hcond l hl).mpr h))).congr ?_
      rw [qShift_update w ε I l hl]
      ring
    · rw [if_neg hl]
      exact HasDegree.zero _
  · refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : ε l = !(w.get l).2
    · rw [if_pos hl, (hz _ I).2 fun h' => h ((hcond l hl).mp h'), mul_zero]
    · rw [if_neg hl]

/-- The sum `d₋ + d_v` raises the homological degree by one, preserves the quantum degree and
does not lower the filtration degree: it is a filtered map of degree one. -/
theorem dTotalPoly_mem_cubePiece (i j p : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ cubePiece n w i j p) :
    dTotalPoly n w z ∈ cubePiece n w (i + 1) j p := by
  have h : dTotalPoly n w z = dMinus n w MvPolynomial.X z + dVert w MvPolynomial.X z := rfl
  rw [h]
  exact add_mem (cubePiece_antitone n w (i + 1) j (by omega : p ≤ p + 2)
    (dMinus_mem_cubePiece n w i j p z hz)) (dVert_mem_cubePiece n w i j p z hz)

end Gradings

/-! ### The unknot: the cube of resolutions -/

/-- The empty braid word on one strand; its closed braid is the unknot without crossings. -/
def unknot : List (Fin (1 - 1) × Bool) :=
  []

/-- The closed braid of the empty word on one strand has a single mark. -/
theorem mark_unknot_eq (r r' : Mark unknot) : r = r' := by
  revert r r'
  decide

/-- The empty word has no crossing. -/
theorem isEmpty_fin_length_unknot : IsEmpty (Fin unknot.length) :=
  inferInstanceAs (IsEmpty (Fin 0))

section UnknotCube

variable {A : Type*} [CommRing A] (n : ℕ) (x : Mark unknot → A)

/-- The Koszul pair of the unknot: `(π(x, x); 0)`, the closing arc runs from the mark to
itself. -/
theorem rowPair_unknot (ε : Fin unknot.length → Bool) (r : Mark unknot) :
    rowPair n unknot x ε r = (arcPoly n (x r) (x r), 0) := by
  have h1 : (toLex ((0 : Fin (unknot.length + 1)), (ofLex r).2) : Mark unknot) = r :=
    mark_unknot_eq _ _
  have h2 : (toLex (Fin.last unknot.length, (ofLex r).2) : Mark unknot) = r := mark_unknot_eq _ _
  have h3 : ∀ r : Mark unknot, (ofLex r).1 = 0 := by decide
  unfold rowPair
  rw [h3 r, Fin.cases_zero, h1, h2, arcRow, sub_self]

/-- For the unknot `d₊` vanishes. -/
theorem dPlus_unknot : dPlus n unknot x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  simp [dPlus, contract, rowPair_unknot]

/-- For the unknot `d_v` vanishes: there is no crossing. -/
theorem dVert_unknot : dVert unknot x = 0 := by
  have := isEmpty_fin_length_unknot
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  simp [dVert]

/-- For the unknot `d₋` multiplies the coefficient at the empty set by `π(x, x)` and puts it at
the set of the one mark. -/
theorem dMinus_unknot_apply (z : CubeSpace unknot A) (ε : Fin unknot.length → Bool)
    (I : Finset (Mark unknot)) (r : Mark unknot) :
    dMinus n unknot x z ε I = if I = ∅ then 0 else arcPoly n (x r) (x r) * z ε ∅ := by
  have hI : I = ∅ ∨ I = {r} := by
    rcases Finset.eq_empty_or_nonempty I with h | ⟨s, hs⟩
    · exact Or.inl h
    · refine Or.inr (Finset.ext fun t => ?_)
      rw [Finset.mem_singleton]
      exact ⟨fun _ => mark_unknot_eq _ _, fun ht => by rw [ht, mark_unknot_eq r s]; exact hs⟩
  rcases hI with rfl | rfl
  · simp [dMinus, wedge]
  · simp [dMinus, wedge, rowPair_unknot, koszulSign, Finset.filter_singleton]

end UnknotCube

/-! ### Classes in `H⁺` -/

section Classes

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The class in `H⁺` of a cycle of `d₊`. -/
noncomputable def cycleClass : ↥(LinearMap.ker (dPlusPoly n w)) →ₗ[ℚ] homologyPlus n w :=
  Submodule.mkQ _

/-- Every element of `H⁺` is the class of a cycle. -/
theorem cycleClass_surjective : Function.Surjective (cycleClass n w) :=
  Submodule.mkQ_surjective _

/-- The class of a cycle vanishes exactly when the cycle is a boundary of `d₊`. -/
theorem cycleClass_eq_zero_iff (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    cycleClass n w z = 0 ↔
      (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈ LinearMap.range (dPlusPoly n w) :=
  Submodule.Quotient.mk_eq_zero _

/-- The filtration consists of the classes of the cycles in the pieces of the cube. -/
theorem mem_filtration_iff (i j p : ℤ) (y : homologyPlus n w) :
    y ∈ filtration n w i j p ↔ ∃ z : ↥(LinearMap.ker (dPlusPoly n w)),
      (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈ cubePiece n w i j p ∧ cycleClass n w z = y :=
  Iff.rfl

/-- When `d₋ + d_v` preserves the cycles and the boundaries of `d₊`, the differential sends the
class of a cycle `z` to the class of `(d₋ + d_v) z`. -/
theorem differential_cycleClass
    (h : (∀ z ∈ LinearMap.ker (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.ker (dPlusPoly n w)) ∧
      ∀ z ∈ LinearMap.range (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.range (dPlusPoly n w))
    (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    differential n w (cycleClass n w z) = cycleClass n w ⟨dTotalPoly n w z, h.1 z z.2⟩ := by
  have key : differential n w =
      (Submodule.mapQ _ _ ((dTotalPoly n w).restrict h.1) (fun z hz => h.2 z hz) :
        homologyPlus n w →ₗ[ℚ] homologyPlus n w) :=
    dif_pos h
  rw [key]
  rfl

end Classes

/-! ### The complex of a braid word is a filtered complex -/

section Complex

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The differential `d₊` squares to zero on the cube over the polynomial ring. -/
theorem dPlusPoly_dPlusPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dPlusPoly n w (dPlusPoly n w z) = 0 :=
  LinearMap.congr_fun (dPlus_comp_dPlus n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z

/-- The sum `d₋ + d_v` anticommutes with `d₊`. -/
theorem dTotalPoly_dPlusPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dTotalPoly n w (dPlusPoly n w z) = -dPlusPoly n w (dTotalPoly n w z) := by
  have h1 := LinearMap.congr_fun
    (dPlus_comp_dMinus_add n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h2 := LinearMap.congr_fun
    (dVert_comp_dPlus_add n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  simp only [dTotalPoly, dPlusPoly, LinearMap.restrictScalars_apply, LinearMap.add_apply, map_add]
  linear_combination h1 + h2

/-- The sum `d₋ + d_v` squares to zero on the cube over the polynomial ring. -/
theorem dTotalPoly_dTotalPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dTotalPoly n w (dTotalPoly n w z) = 0 := by
  have h1 := LinearMap.congr_fun
    (dMinus_comp_dMinus n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h2 := LinearMap.congr_fun
    (dVert_comp_dVert w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h3 := LinearMap.congr_fun
    (dVert_comp_dMinus_add n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3
  simp only [dTotalPoly, LinearMap.restrictScalars_apply, LinearMap.add_apply, map_add]
  linear_combination h1 + h2 + h3

/-- The sum `d₋ + d_v` preserves the cycles and the boundaries of `d₊`, for every braid word: the
condition under which the differential of the complex is the induced map. -/
theorem dTotalPoly_stable :
    (∀ z ∈ LinearMap.ker (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.ker (dPlusPoly n w)) ∧
      ∀ z ∈ LinearMap.range (dPlusPoly n w),
        dTotalPoly n w z ∈ LinearMap.range (dPlusPoly n w) := by
  constructor
  · intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have h := dTotalPoly_dPlusPoly n w z
    rw [hz, map_zero] at h
    exact neg_eq_zero.mp h.symm
  · rintro _ ⟨y, rfl⟩
    exact ⟨-dTotalPoly n w y, by rw [map_neg, dTotalPoly_dPlusPoly]⟩

/-- The differential of the complex sends the class of a cycle `z` of `d₊` to the class of
`(d₋ + d_v) z`, for every braid word. -/
theorem differential_cycleClass_eq (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    differential n w (cycleClass n w z) =
      cycleClass n w ⟨dTotalPoly n w z, (dTotalPoly_stable n w).1 z z.2⟩ :=
  differential_cycleClass n w (dTotalPoly_stable n w) z

/-- The differential of the complex is induced by `d₋ + d_v`, for every braid word. -/
theorem isInducedDifferential_differential : IsInducedDifferential n w (differential n w) :=
  fun z => ⟨(dTotalPoly_stable n w).1 z z.2, differential_cycleClass_eq n w z⟩

/-- An endomorphism of `H⁺` that is induced by `d₋ + d_v` is the differential of the complex. -/
theorem eq_differential_of_isInducedDifferential (f : homologyPlus n w →ₗ[ℚ] homologyPlus n w)
    (hf : IsInducedDifferential n w f) : f = differential n w := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective n w y
  obtain ⟨h, hz⟩ := hf z
  rw [differential_cycleClass_eq]
  exact hz

/-- Exactly one endomorphism of `H⁺` is induced by `d₋ + d_v`: the differential of the
complex. -/
theorem isInducedDifferential_iff (f : homologyPlus n w →ₗ[ℚ] homologyPlus n w) :
    IsInducedDifferential n w f ↔ f = differential n w :=
  ⟨eq_differential_of_isInducedDifferential n w f,
    fun h => h ▸ isInducedDifferential_differential n w⟩

/-- An endomorphism of `H⁺` can only be induced by a map that takes the boundaries of `d₊` to
boundaries: if `f` is induced by `d₋ + d_v` and `z` is a boundary of `d₊`, so is
`(d₋ + d_v) z`. -/
theorem dTotalPoly_mem_range_of_isInducedDifferential
    (f : homologyPlus n w →ₗ[ℚ] homologyPlus n w) (hf : IsInducedDifferential n w f)
    (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) (hz : z ∈ LinearMap.range (dPlusPoly n w)) :
    dTotalPoly n w z ∈ LinearMap.range (dPlusPoly n w) := by
  have hk : z ∈ LinearMap.ker (dPlusPoly n w) := by
    obtain ⟨y, rfl⟩ := hz
    exact dPlusPoly_dPlusPoly n w y
  obtain ⟨h, hfz⟩ := hf ⟨z, hk⟩
  have h0 : cycleClass n w ⟨z, hk⟩ = 0 := (cycleClass_eq_zero_iff n w _).2 hz
  have h1 : cycleClass n w ⟨dTotalPoly n w z, h⟩ = 0 := by
    have h2 : f (cycleClass n w ⟨z, hk⟩) = cycleClass n w ⟨dTotalPoly n w z, h⟩ := hfz
    rw [← h2, h0, map_zero]
  exact (cycleClass_eq_zero_iff n w _).1 h1

/-- The differential of the complex of a braid word squares to zero. -/
theorem differential_comp_differential : differential n w ∘ₗ differential n w = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective n w y
  rw [LinearMap.comp_apply, differential_cycleClass_eq, differential_cycleClass_eq,
    LinearMap.zero_apply]
  have : (⟨dTotalPoly n w (dTotalPoly n w z), (dTotalPoly_stable n w).1 _
      ((dTotalPoly_stable n w).1 z z.2)⟩ : ↥(LinearMap.ker (dPlusPoly n w))) = 0 :=
    Subtype.ext (dTotalPoly_dTotalPoly n w z)
  rw [show (⟨dTotalPoly n w (⟨dTotalPoly n w z, (dTotalPoly_stable n w).1 z z.2⟩ :
      ↥(LinearMap.ker (dPlusPoly n w))), (dTotalPoly_stable n w).1 _
      ((dTotalPoly_stable n w).1 z z.2)⟩ : ↥(LinearMap.ker (dPlusPoly n w))) = 0 from this,
    map_zero]

/-- The filtration of the complex of a braid word is decreasing. -/
theorem filtration_antitone (i j : ℤ) : Antitone (filtration n w i j) := by
  intro p q hpq y hy
  rw [mem_filtration_iff] at hy ⊢
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, cubePiece_antitone n w i j hpq hz, rfl⟩

/-- The differential of the complex of a braid word raises the homological degree by one and
preserves the quantum degree and the filtration. -/
theorem filtration_le_comap_differential (i j p : ℤ) :
    filtration n w i j p ≤ (filtration n w (i + 1) j p).comap (differential n w) := by
  intro y hy
  rw [mem_filtration_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [Submodule.mem_comap, differential_cycleClass_eq, mem_filtration_iff]
  exact ⟨_, dTotalPoly_mem_cubePiece n w i j p z hz, rfl⟩

/-- Below the index `-writhe w - m` the filtration of the complex of a braid word is constant. -/
theorem filtration_eq_of_le (i j p : ℤ) (hp : p ≤ -writhe w - m) :
    filtration n w i j p = filtration n w i j (-writhe w - m) := by
  unfold filtration
  rw [cubePiece_eq_of_le n w i j p hp]

/-- Above the index `2 (w.length + 1) m - writhe w - m` the filtration of the complex of a braid
word is zero. -/
theorem filtration_eq_bot_of_lt (i j p : ℤ)
    (hp : 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m < p) :
    filtration n w i j p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [mem_filtration_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [cubePiece_eq_bot_of_lt n w i j p hp] at hz
  have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp hz)
  rw [hz0, map_zero]

/-- The filtration of the complex of a braid word is bounded, uniformly in the two degrees. -/
theorem filtration_bounded : ∃ p₀ p₁ : ℤ, ∀ i j p : ℤ,
    (p ≤ p₀ → filtration n w i j p = filtration n w i j p₀) ∧
      (p₁ ≤ p → filtration n w i j p = ⊥) :=
  ⟨-writhe w - m, 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1, fun i j p =>
    ⟨filtration_eq_of_le n w i j p, fun hp => filtration_eq_bot_of_lt n w i j p (by omega)⟩⟩

/-- For every braid word the homology of the differentials `d_k` of the spectral sequence is the
next page, term by term: the kernel of the differential out of the term `E_k^(p+k)` of
homological degree `i` modulo the image of the differential into it is isomorphic to the term
`E_(k+1)^(p+k)`. -/
theorem page_succ_equiv_homology (k i j p : ℤ) :
    Nonempty ((↥(LinearMap.ker (FilteredComplex.pageDifferential
        (differential n w) (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j)
        (filtration n w (i + 1) j) (filtration n w (i + 2) j)
        (differential_comp_differential n w) (differential_comp_differential n w) k (p + k))) ⧸
      (LinearMap.range (FilteredComplex.pageDifferential
        (differential n w) (differential n w) (differential n w)
        (filtration n w (i - 2) j) (filtration n w (i - 1) j)
        (filtration n w i j) (filtration n w (i + 1) j)
        (differential_comp_differential n w) (differential_comp_differential n w)
        k p)).submoduleOf _) ≃ₗ[ℚ]
      FilteredComplex.page (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j)
        (filtration n w (i + 1) j) (k + 1) (p + k)) :=
  FilteredComplex.Sanity.page_succ_equiv_homology _ _ _ _ _ _ _ _ _ _ _ _
    (filtration_antitone n w (i - 1) j) (filtration_antitone n w i j)
    (filtration_antitone n w (i + 1) j) k p

end Complex

/-! ### The second entries of the Koszul pairs act by zero on `H⁺` -/

section Homotopy

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- Multiplication by the second entry `b` of a Koszul pair is homotopic to zero for `d₊`, the
homotopy being the exterior multiplication by the basis vector of the pair: the product of a
cycle of `d₊` by the entry `b` of the pair at a mark `r`, taken in every resolution, is a
boundary. -/
theorem rowPair_snd_mul_mem_range (r : Mark w) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ LinearMap.ker (dPlusPoly n w)) :
    (fun ε I => (rowPair n w MvPolynomial.X ε r).2 * z ε I) ∈ LinearMap.range (dPlusPoly n w) := by
  refine ⟨fun ε => wedge (Pi.single r 1) (z ε), ?_⟩
  funext ε I
  have h := LinearMap.congr_fun (contract_comp_wedge_add
    (Pi.single r (1 : MvPolynomial (Mark w) ℚ))
    (fun s => (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε s).2)) (z ε)
  have hz' : contract (fun s => (rowPair n w (MvPolynomial.X : Mark w →
      MvPolynomial (Mark w) ℚ) ε s).2) (z ε) = 0 := congrFun hz ε
  have hsum : (∑ s, (Pi.single r (1 : MvPolynomial (Mark w) ℚ) : Mark w → _) s *
      (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε s).2) =
      (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) ε r).2 := by
    simp [Pi.single_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hz', map_zero, add_zero,
    LinearMap.smul_apply, LinearMap.id_apply, hsum] at h
  exact congrFun h I

/-- The product of a cycle of `d₊` by the second entry of a Koszul pair is a cycle. -/
theorem rowPair_snd_mul_mem_ker (r : Mark w) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ LinearMap.ker (dPlusPoly n w)) :
    (fun ε I => (rowPair n w MvPolynomial.X ε r).2 * z ε I) ∈ LinearMap.ker (dPlusPoly n w) := by
  obtain ⟨y, hy⟩ := rowPair_snd_mul_mem_range n w r z hz
  rw [← hy]
  exact LinearMap.mem_ker.mpr (dPlusPoly_dPlusPoly n w y)

/-- The second entries of the Koszul pairs act by zero on `H⁺`: the class of the product of a
cycle by the entry `b` of the pair at a mark vanishes. For an arc this says that the variables
of its two end marks act on `H⁺` in the same way. -/
theorem cycleClass_rowPair_snd_mul (r : Mark w) (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    cycleClass n w ⟨_, rowPair_snd_mul_mem_ker n w r z z.2⟩ = 0 :=
  (cycleClass_eq_zero_iff n w _).mpr (rowPair_snd_mul_mem_range n w r z z.2)

end Homotopy

/-! ### Homogeneous polynomials in one variable of weight two -/

section OneVariable

open MvPolynomial

variable {σ : Type*} (r : σ) (hσ : ∀ s : σ, s = r)

include hσ

/-- With a single variable of weight two, the weight of a monomial is twice its exponent. -/
theorem weight_two_of_unique (d : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (2 : ℤ)) d = 2 * (d r : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single r]
  · simp [mul_comm]
  · intro b _ hb
    exact absurd (hσ b) hb
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

/-- With a single variable `x` of weight two, the polynomials homogeneous of weight `2 e` are the
multiples of `x ^ e`. -/
theorem mem_homogeneous_iff_of_unique (e : ℕ) (f : MvPolynomial σ ℚ) :
    f ∈ weightedHomogeneousSubmodule ℚ (fun _ : σ => (2 : ℤ)) (2 * e) ↔
      ∃ c : ℚ, f = c • (X r : MvPolynomial σ ℚ) ^ e := by
  rw [mem_weightedHomogeneousSubmodule]
  constructor
  · intro h
    classical
    refine ⟨MvPolynomial.coeff (Finsupp.single r e) f, ?_⟩
    ext d
    rw [coeff_smul, X_pow_eq_monomial, coeff_monomial]
    by_cases hd : Finsupp.single r e = d
    · rw [if_pos hd, hd]; simp
    · rw [if_neg hd, smul_zero]
      by_contra hne
      have := h hne
      rw [weight_two_of_unique r hσ] at this
      apply hd
      refine Finsupp.ext fun s => ?_
      rw [hσ s, Finsupp.single_eq_same]
      omega
  · rintro ⟨c, rfl⟩
    have h1 : IsWeightedHomogeneous (fun _ : σ => (2 : ℤ)) ((X r : MvPolynomial σ ℚ) ^ e)
        (e • (2 : ℤ)) := (isWeightedHomogeneous_X ℚ _ r).pow e
    have h2 : e • (2 : ℤ) = 2 * e := by simp [mul_comm]
    rw [h2] at h1
    exact (weightedHomogeneousSubmodule ℚ _ _).smul_mem c h1

/-- With a single variable of weight two, no nonzero polynomial is homogeneous of negative
weight. -/
theorem eq_zero_of_mem_homogeneous_of_neg (k : ℤ) (hk : k < 0) (f : MvPolynomial σ ℚ)
    (hf : f ∈ weightedHomogeneousSubmodule ℚ (fun _ : σ => (2 : ℤ)) k) : f = 0 := by
  rw [mem_weightedHomogeneousSubmodule] at hf
  ext d
  rw [coeff_zero]
  by_contra hne
  have := hf hne
  rw [weight_two_of_unique r hσ] at this
  omega

end OneVariable

/-! ### The complex of the unknot -/

section UnknotHomology

variable (n : ℕ)

/-- The mark of the unknot. -/
def unknotMark : Mark unknot :=
  toLex (0, 0)

/-- The resolution of the unknot: there is no crossing to resolve. -/
def unknotResolution : Fin unknot.length → Bool :=
  fun _ => false

/-- The unknot has one resolution. -/
theorem resolution_unknot_eq (ε : Fin unknot.length → Bool) : ε = unknotResolution :=
  funext fun j => (isEmpty_fin_length_unknot.false j).elim

/-- A set of marks of the unknot is empty or consists of the mark. -/
theorem finset_mark_unknot (I : Finset (Mark unknot)) : I = ∅ ∨ I = {unknotMark} := by
  rcases Finset.eq_empty_or_nonempty I with h | ⟨s, hs⟩
  · exact Or.inl h
  · refine Or.inr (Finset.ext fun t => ?_)
    rw [Finset.mem_singleton]
    exact ⟨fun _ => mark_unknot_eq _ _, fun ht => by rw [ht, mark_unknot_eq unknotMark s]; exact hs⟩

/-- For the unknot `d₊` vanishes on the cube over the polynomial ring. -/
theorem dPlusPoly_unknot : dPlusPoly n unknot = 0 := by
  unfold dPlusPoly
  rw [dPlus_unknot]
  rfl

/-- The class in `H⁺` of an element of the cube of the unknot: every element is a cycle, since
`d₊` vanishes. -/
noncomputable def unknotClass :
    CubeSpace unknot (MvPolynomial (Mark unknot) ℚ) →ₗ[ℚ] homologyPlus n unknot :=
  cycleClass n unknot ∘ₗ LinearMap.codRestrict (LinearMap.ker (dPlusPoly n unknot)) LinearMap.id
    (fun z => by rw [dPlusPoly_unknot]; exact LinearMap.mem_ker.mpr rfl)

/-- Every element of `H⁺` of the unknot is the class of an element of the cube. -/
theorem unknotClass_surjective : Function.Surjective (unknotClass n) := by
  intro y
  obtain ⟨z, rfl⟩ := cycleClass_surjective n unknot y
  exact ⟨z.1, rfl⟩

/-- Different elements of the cube of the unknot have different classes in `H⁺`. -/
theorem unknotClass_injective : Function.Injective (unknotClass n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h : z ∈ LinearMap.range (dPlusPoly n unknot) := (cycleClass_eq_zero_iff n unknot _).mp hz
  rw [dPlusPoly_unknot] at h
  obtain ⟨y, hy⟩ := h
  exact hy.symm

/-- The differential of the complex of the unknot is induced by `d₋ + d_v`. -/
theorem differential_unknotClass (z : CubeSpace unknot (MvPolynomial (Mark unknot) ℚ)) :
    differential n unknot (unknotClass n z) = unknotClass n (dTotalPoly n unknot z) := by
  have h : (∀ z ∈ LinearMap.ker (dPlusPoly n unknot),
        dTotalPoly n unknot z ∈ LinearMap.ker (dPlusPoly n unknot)) ∧
      ∀ z ∈ LinearMap.range (dPlusPoly n unknot),
        dTotalPoly n unknot z ∈ LinearMap.range (dPlusPoly n unknot) := by
    rw [dPlusPoly_unknot]
    refine ⟨fun z _ => LinearMap.mem_ker.mpr rfl, ?_⟩
    rintro z ⟨y, rfl⟩
    exact ⟨0, by simp⟩
  exact differential_cycleClass n unknot h _

/-- The filtration of the complex of the unknot consists of the classes of the pieces of the
cube. -/
theorem mem_filtration_unknot_iff (i j p : ℤ)
    (z : CubeSpace unknot (MvPolynomial (Mark unknot) ℚ)) :
    unknotClass n z ∈ filtration n unknot i j p ↔ z ∈ cubePiece n unknot i j p := by
  rw [mem_filtration_iff]
  constructor
  · rintro ⟨z', hz', h⟩
    have : unknotClass n z'.1 = unknotClass n z := h
    rw [← unknotClass_injective n this]
    exact hz'
  · intro hz
    exact ⟨⟨z, by rw [dPlusPoly_unknot]; exact LinearMap.mem_ker.mpr rfl⟩, hz, rfl⟩

end UnknotHomology

section UnknotGradings

variable (n : ℕ)

/-- The writhe of the empty word vanishes. -/
theorem writhe_unknot : writhe unknot = 0 := by
  decide

/-- The resolution of the unknot has homological degree zero. -/
theorem cubeDegree_unknot (ε : Fin unknot.length → Bool) : cubeDegree unknot ε = 0 := by
  have := isEmpty_fin_length_unknot
  simp [cubeDegree]

/-- The generators of the cube of the unknot have `q`-exponent one. -/
theorem qShift_unknot (ε : Fin unknot.length → Bool) (I : Finset (Mark unknot)) :
    qShift unknot ε I = 1 := by
  have := isEmpty_fin_length_unknot
  simp [qShift, writhe_unknot]

/-- The pieces of the cube of the unknot: the coefficient at the empty set lives in homological
degree `-1` and filtration degree `-1`, where its quantum degree is its weight plus `n + 1`;
the coefficient at the set of the mark lives in homological degree `0` and filtration degree
`1`, where its quantum degree is its weight plus `1 - n`. -/
theorem mem_cubePiece_unknot_iff (i j p : ℤ)
    (z : CubeSpace unknot (MvPolynomial (Mark unknot) ℚ)) :
    z ∈ cubePiece n unknot i j p ↔
      z unknotResolution ∅ ∈ (if i = -1 ∧ p ≤ -1 then
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Mark unknot => (2 : ℤ)) (j - n - 1)
        else ⊥) ∧
      z unknotResolution {unknotMark} ∈ (if i = 0 ∧ p ≤ 1 then
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Mark unknot => (2 : ℤ)) (j + n - 1)
        else ⊥) := by
  have c0 : (cubeDegree unknot unknotResolution + ((∅ : Finset (Mark unknot)).card : ℤ) -
      ((1 : ℕ) : ℤ) = i ∧ p ≤ 2 * (((∅ : Finset (Mark unknot)).card : ℕ) : ℤ) - writhe unknot -
      ((1 : ℕ) : ℤ)) ↔ (i = -1 ∧ p ≤ -1) := by
    rw [cubeDegree_unknot, writhe_unknot, Finset.card_empty]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> push_cast at * <;> omega
  have c1 : (cubeDegree unknot unknotResolution + (({unknotMark} : Finset (Mark unknot)).card : ℤ) -
      ((1 : ℕ) : ℤ) = i ∧ p ≤ 2 * ((({unknotMark} : Finset (Mark unknot)).card : ℕ) : ℤ) -
      writhe unknot - ((1 : ℕ) : ℤ)) ↔ (i = 0 ∧ p ≤ 1) := by
    rw [cubeDegree_unknot, writhe_unknot, Finset.card_singleton]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> push_cast at * <;> omega
  have e0 : j - n * (writhe unknot + ((1 : ℕ) : ℤ) -
      2 * (((∅ : Finset (Mark unknot)).card : ℕ) : ℤ))
      - qShift unknot unknotResolution ∅ = j - n - 1 := by
    rw [writhe_unknot, qShift_unknot, Finset.card_empty]
    push_cast
    ring
  have e1 : j - n * (writhe unknot + ((1 : ℕ) : ℤ) -
      2 * ((({unknotMark} : Finset (Mark unknot)).card : ℕ) : ℤ))
      - qShift unknot unknotResolution {unknotMark} = j + n - 1 := by
    rw [writhe_unknot, qShift_unknot, Finset.card_singleton]
    push_cast
    ring
  unfold cubePiece
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h
    have h0 := h unknotResolution ∅
    have h1 := h unknotResolution {unknotMark}
    rw [if_congr c0 rfl rfl, e0] at h0
    rw [if_congr c1 rfl rfl, e1] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ ε I
    rw [resolution_unknot_eq ε]
    rcases finset_mark_unknot I with rfl | rfl
    · rw [if_congr c0 rfl rfl, e0]
      exact h0
    · rw [if_congr c1 rfl rfl, e1]
      exact h1

end UnknotGradings

section UnknotClasses

variable (n : ℕ)

/-- The element of the cube of the unknot with the coefficient `f` at the empty set and `g` at
the set of the mark. -/
noncomputable def unknotVector (f g : MvPolynomial (Mark unknot) ℚ) :
    CubeSpace unknot (MvPolynomial (Mark unknot) ℚ) :=
  fun _ I => if I = ∅ then f else g

/-- Every element of the cube of the unknot is given by its two coefficients. -/
theorem eq_unknotVector (z : CubeSpace unknot (MvPolynomial (Mark unknot) ℚ)) :
    z = unknotVector (z unknotResolution ∅) (z unknotResolution {unknotMark}) := by
  funext ε I
  rw [resolution_unknot_eq ε]
  rcases finset_mark_unknot I with rfl | rfl
  · simp [unknotVector]
  · simp [unknotVector]

/-- The polynomial `π(x, x)` is `(n + 1) xⁿ`. -/
theorem arcPoly_self {A : Type*} [CommRing A] (x : A) : arcPoly n x x = (n + 1 : ℕ) * x ^ n := by
  unfold arcPoly
  rw [Finset.sum_congr rfl (g := fun _ => x ^ n)]
  · simp
  · intro k hk
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- On the cube of the unknot, `d₋ + d_v` sends the coefficient `f` at the empty set to the
coefficient `(n + 1) xⁿ f` at the set of the mark. -/
theorem dTotalPoly_unknotVector (f g : MvPolynomial (Mark unknot) ℚ) :
    dTotalPoly n unknot (unknotVector f g) =
      unknotVector 0 (((n : ℚ) + 1) • (MvPolynomial.X unknotMark ^ n * f)) := by
  funext ε I
  have h : dTotalPoly n unknot (unknotVector f g) ε I =
      dMinus n unknot MvPolynomial.X (unknotVector f g) ε I +
        dVert unknot MvPolynomial.X (unknotVector f g) ε I := rfl
  rw [h, dVert_unknot, dMinus_unknot_apply n _ _ ε I unknotMark, arcPoly_self]
  rcases finset_mark_unknot I with rfl | rfl
  · simp [unknotVector]
  · have hne : ({unknotMark} : Finset (Mark unknot)) ≠ ∅ := Finset.singleton_ne_empty _
    simp only [unknotVector, if_neg hne, if_true, LinearMap.zero_apply, Pi.zero_apply, add_zero]
    rw [MvPolynomial.smul_eq_C_mul]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring

/-- The class in `H⁺` of the unknot of the monomial `x^e` at the set of the mark. -/
noncomputable def upperClass (e : ℕ) : homologyPlus n unknot :=
  unknotClass n (unknotVector 0 (MvPolynomial.X unknotMark ^ e))

/-- The class in `H⁺` of the unknot of the monomial `x^d` at the empty set. -/
noncomputable def lowerClass (d : ℕ) : homologyPlus n unknot :=
  unknotClass n (unknotVector (MvPolynomial.X unknotMark ^ d) 0)

/-- The differential kills the classes at the set of the mark. -/
theorem differential_upperClass (e : ℕ) : differential n unknot (upperClass n e) = 0 := by
  unfold upperClass
  rw [differential_unknotClass, dTotalPoly_unknotVector]
  have : unknotVector (0 : MvPolynomial (Mark unknot) ℚ)
      (((n : ℚ) + 1) • (MvPolynomial.X unknotMark ^ n * 0)) = 0 := by
    funext ε I
    simp [unknotVector]
  rw [this, map_zero]

/-- The differential sends the class of `x^d` at the empty set to `n + 1` times the class of
`x^(d + n)` at the set of the mark. -/
theorem differential_lowerClass (d : ℕ) :
    differential n unknot (lowerClass n d) = ((n : ℚ) + 1) • upperClass n (d + n) := by
  unfold upperClass lowerClass
  rw [differential_unknotClass, dTotalPoly_unknotVector, ← map_smul]
  congr 1
  funext ε I
  rcases finset_mark_unknot I with rfl | rfl
  · simp [unknotVector]
  · have hne : ({unknotMark} : Finset (Mark unknot)) ≠ ∅ := Finset.singleton_ne_empty _
    simp only [unknotVector, if_neg hne, Pi.smul_apply]
    rw [← pow_add, Nat.add_comm n d]

/-- The classes at the set of the mark do not vanish. -/
theorem upperClass_ne_zero (e : ℕ) : upperClass n e ≠ 0 := by
  intro h
  have h0 : unknotVector (0 : MvPolynomial (Mark unknot) ℚ) (MvPolynomial.X unknotMark ^ e) = 0 :=
    unknotClass_injective n (by rw [map_zero]; exact h)
  have h1 := congrFun (congrFun h0 unknotResolution) {unknotMark}
  have hne : ({unknotMark} : Finset (Mark unknot)) ≠ ∅ := Finset.singleton_ne_empty _
  simp only [unknotVector, if_neg hne, Pi.zero_apply] at h1
  exact pow_ne_zero e (MvPolynomial.X_ne_zero _) h1

/-- The classes at the empty set do not vanish. -/
theorem lowerClass_ne_zero (d : ℕ) : lowerClass n d ≠ 0 := by
  intro h
  have h0 : unknotVector (MvPolynomial.X unknotMark ^ d) (0 : MvPolynomial (Mark unknot) ℚ) = 0 :=
    unknotClass_injective n (by rw [map_zero]; exact h)
  have h1 := congrFun (congrFun h0 unknotResolution) ∅
  simp only [unknotVector, if_true, Pi.zero_apply] at h1
  exact pow_ne_zero d (MvPolynomial.X_ne_zero _) h1

/-- For the unknot the zero map of `H⁺` is not induced by `d₋ + d_v`: the induced map sends the
class of `1` to `n + 1` times the class of `xⁿ θ`, which is not zero. -/
theorem not_isInducedDifferential_zero_unknot : ¬ IsInducedDifferential n unknot 0 := by
  intro h
  have h1 := differential_lowerClass n 0
  rw [← eq_differential_of_isInducedDifferential n unknot 0 h, LinearMap.zero_apply] at h1
  exact smul_ne_zero (by positivity) (upperClass_ne_zero n (0 + n)) h1.symm

/-- For the unknot the negative of the differential is not induced by `d₋ + d_v`: the sign of
the induced map is fixed. -/
theorem not_isInducedDifferential_neg_differential_unknot :
    ¬ IsInducedDifferential n unknot (-differential n unknot) := by
  intro h
  have h1 := LinearMap.congr_fun
    (eq_differential_of_isInducedDifferential n unknot _ h) (lowerClass n 0)
  rw [LinearMap.neg_apply, differential_lowerClass, neg_eq_iff_add_eq_zero, ← two_smul ℚ] at h1
  exact smul_ne_zero two_ne_zero
    (smul_ne_zero (by positivity) (upperClass_ne_zero n (0 + n))) h1

end UnknotClasses

section UnknotFiltration

variable (n : ℕ)

/-- The filtration of the complex of the unknot vanishes away from the bidegrees and filtration
degrees of the two coefficients: homological degree `-1` with filtration degree at most `-1`,
and homological degree `0` with filtration degree at most `1`. -/
theorem filtration_unknot_eq_bot (i j p : ℤ) (h : ¬ (i = -1 ∧ p ≤ -1)) (h' : ¬ (i = 0 ∧ p ≤ 1)) :
    filtration n unknot i j p = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨z, rfl⟩ := unknotClass_surjective n y
  rw [mem_filtration_unknot_iff, mem_cubePiece_unknot_iff, if_neg h, if_neg h'] at hy
  rw [Submodule.mem_bot]
  have hz : z = 0 := by
    rw [eq_unknotVector z, (Submodule.mem_bot _).mp hy.1, (Submodule.mem_bot _).mp hy.2]
    funext ε I
    simp [unknotVector]
  rw [hz, map_zero]

/-- In homological degree `0` and quantum degree `2 e + 1 - n` the filtration of the complex of
the unknot is, up to filtration degree `1`, the line of the class of `x^e` at the set of the
mark. -/
theorem mem_filtration_unknot_zero (e : ℕ) (p : ℤ) (hp : p ≤ 1) (y : homologyPlus n unknot) :
    y ∈ filtration n unknot 0 (2 * e + 1 - n) p ↔ ∃ c : ℚ, y = c • upperClass n e := by
  obtain ⟨z, rfl⟩ := unknotClass_surjective n y
  have hne : ({unknotMark} : Finset (Mark unknot)) ≠ ∅ := Finset.singleton_ne_empty _
  have e1 : (2 * (e : ℤ) + 1 - n) + n - 1 = 2 * e := by ring
  rw [mem_filtration_unknot_iff, mem_cubePiece_unknot_iff,
    if_neg (by omega : ¬ ((0 : ℤ) = -1 ∧ p ≤ -1)), if_pos ⟨rfl, hp⟩, e1,
    mem_homogeneous_iff_of_unique unknotMark (fun s => mark_unknot_eq s _), Submodule.mem_bot]
  constructor
  · rintro ⟨h0, c, hc⟩
    refine ⟨c, ?_⟩
    rw [upperClass, ← map_smul]
    congr 1
    rw [eq_unknotVector z, h0, hc]
    funext ε I
    rcases finset_mark_unknot I with rfl | rfl
    · simp [unknotVector]
    · simp [unknotVector, hne]
  · rintro ⟨c, hc⟩
    rw [upperClass, ← map_smul] at hc
    rw [unknotClass_injective n hc]
    exact ⟨by simp [unknotVector], c, by simp [unknotVector, hne]⟩

/-- In homological degree `-1` and quantum degree `2 d + 1 + n` the filtration of the complex of
the unknot is, up to filtration degree `-1`, the line of the class of `x^d` at the empty set. -/
theorem mem_filtration_unknot_neg_one (d : ℕ) (p : ℤ) (hp : p ≤ -1) (y : homologyPlus n unknot) :
    y ∈ filtration n unknot (-1) (2 * d + 1 + n) p ↔ ∃ c : ℚ, y = c • lowerClass n d := by
  obtain ⟨z, rfl⟩ := unknotClass_surjective n y
  have hne : ({unknotMark} : Finset (Mark unknot)) ≠ ∅ := Finset.singleton_ne_empty _
  have e1 : (2 * (d : ℤ) + 1 + n) - n - 1 = 2 * d := by ring
  rw [mem_filtration_unknot_iff, mem_cubePiece_unknot_iff,
    if_neg (by omega : ¬ ((-1 : ℤ) = 0 ∧ p ≤ 1)), if_pos ⟨rfl, hp⟩, e1,
    mem_homogeneous_iff_of_unique unknotMark (fun s => mark_unknot_eq s _), Submodule.mem_bot]
  constructor
  · rintro ⟨⟨c, hc⟩, h0⟩
    refine ⟨c, ?_⟩
    rw [lowerClass, ← map_smul]
    congr 1
    rw [eq_unknotVector z, h0, hc]
    funext ε I
    rcases finset_mark_unknot I with rfl | rfl
    · simp [unknotVector]
    · simp [unknotVector, hne]
  · rintro ⟨c, hc⟩
    rw [lowerClass, ← map_smul] at hc
    rw [unknotClass_injective n hc]
    exact ⟨⟨c, by simp [unknotVector]⟩, by simp [unknotVector, hne]⟩

/-- In homological degree `-1` the complex of the unknot has nothing in the quantum degrees
`2 e + 1 - n` with `e < n`: the polynomial at the empty set would have negative degree. -/
theorem filtration_unknot_neg_one_eq_bot (e : ℕ) (he : e < n) (p : ℤ) :
    filtration n unknot (-1) (2 * e + 1 - n) p = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨z, rfl⟩ := unknotClass_surjective n y
  rw [mem_filtration_unknot_iff, mem_cubePiece_unknot_iff,
    if_neg (by omega : ¬ ((-1 : ℤ) = 0 ∧ p ≤ 1))] at hy
  rw [Submodule.mem_bot]
  have h0 : z unknotResolution ∅ = 0 := by
    by_cases hp : (-1 : ℤ) = -1 ∧ p ≤ -1
    · have h1 := hy.1
      rw [if_pos hp] at h1
      exact eq_zero_of_mem_homogeneous_of_neg unknotMark (fun s => mark_unknot_eq s _) _
        (by omega) _ h1
    · have h1 := hy.1
      rw [if_neg hp] at h1
      exact (Submodule.mem_bot _).mp h1
  have hz : z = 0 := by
    rw [eq_unknotVector z, h0, (Submodule.mem_bot _).mp hy.2]
    funext ε I
    simp [unknotVector]
  rw [hz, map_zero]

end UnknotFiltration

section UnknotPages

variable (n : ℕ)

/-- In homological degree `0` only the filtration degree `1` contributes to a page of the
unknot. -/
theorem subsingleton_page_unknot_zero_of_ne (k : ℤ) (e : ℕ) (p : ℤ) (hp : p ≠ 1) :
    Subsingleton (FilteredComplex.page (differential n unknot) (differential n unknot)
      (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
      (filtration n unknot (0 + 1) (2 * e + 1 - n)) k p) := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine FilteredComplex.subsingleton_page_of_eq_succ _ _ _ _ _ _ _ ?_
    ext y
    rw [mem_filtration_unknot_zero n e p (by omega),
      mem_filtration_unknot_zero n e (p + 1) (by omega)]
  · exact FilteredComplex.subsingleton_page_of_eq_bot _ _ _ _ _ _ _
      (filtration_unknot_eq_bot n _ _ _ (by omega) (by omega))

/-- The pages of the unknot in homological degree `0` and quantum degree `2 e + 1 - n`: the
first two pages have the class of `x^e θ`, and so have all later pages when `e < n`. This is
`ℚ[x] θ` on the second page and `ℚ[x]/(xⁿ)` from the third page on. -/
theorem page_unknot_zero (k : ℤ) (e : ℕ) (h : k ≤ 2 ∨ e < n) :
    Nonempty (page n unknot k 0 (2 * e + 1 - n) ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e1⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB (R := ℚ)
    (fun p => FilteredComplex.page (differential n unknot) (differential n unknot)
      (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
      (filtration n unknot (0 + 1) (2 * e + 1 - n)) k p) 1
    (fun p hp => subsingleton_page_unknot_zero_of_ne n k e p hp)
  have hFB : filtration n unknot 0 (2 * e + 1 - n) (1 + 1) = ⊥ :=
    filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
  have hFA : filtration n unknot (0 - 1) (2 * e + 1 - n) (1 - k + 1) = ⊥ := by
    rw [show (0 : ℤ) - 1 = -1 by norm_num]
    rcases h with h | h
    · exact filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
    · exact filtration_unknot_neg_one_eq_bot n e h _
  obtain ⟨e2⟩ := Submodule.nonempty_quotient_submoduleOf_equiv_of_line (K := ℚ)
    (Z := FilteredComplex.cycles (differential n unknot) (filtration n unknot 0 (2 * e + 1 - n))
      (filtration n unknot (0 + 1) (2 * e + 1 - n)) k 1)
    (B := FilteredComplex.boundaries (differential n unknot) (differential n unknot)
      (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
      (filtration n unknot (0 + 1) (2 * e + 1 - n)) k 1)
    (upperClass n e)
    (FilteredComplex.mem_cycles.mpr
      ⟨(mem_filtration_unknot_zero n e 1 le_rfl _).mpr ⟨1, (one_smul _ _).symm⟩,
      by rw [differential_upperClass]; exact Submodule.zero_mem _⟩)
    (upperClass_ne_zero n e)
    (fun y hy =>
      (mem_filtration_unknot_zero n e 1 le_rfl y).mp (FilteredComplex.mem_cycles.mp hy).1)
    (fun y hy _ => by
      obtain ⟨a, b, ha, -, hb, -, rfl⟩ := FilteredComplex.mem_boundaries.mp hy
      rw [hFB, Submodule.mem_bot] at ha
      rw [hFA, Submodule.mem_bot] at hb
      rw [ha, hb, map_zero, add_zero])
  exact ⟨e1.trans e2⟩

/-- From the third page on, the pages of the unknot in homological degree `0` vanish in the
quantum degrees `2 e + 1 - n` with `e ≥ n`: the class of `x^e θ` is hit by the differential
`d₂`, which multiplies by `(n + 1) xⁿ`. -/
theorem subsingleton_page_unknot_zero (k : ℤ) (hk : 3 ≤ k) (e : ℕ) (he : n ≤ e) :
    Subsingleton (page n unknot k 0 (2 * e + 1 - n)) := by
  refine DirectSum.subsingleton_of_forall _ fun p => ?_
  by_cases hp : p = 1
  · subst hp
    refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
    obtain ⟨c, rfl⟩ :=
      (mem_filtration_unknot_zero n e 1 le_rfl y).mp (FilteredComplex.mem_cycles.mp hy).1
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hj : (2 * (e : ℤ) + 1 - n) = 2 * ((e - n : ℕ) : ℤ) + 1 + n := by
      rw [Nat.cast_sub he]
      ring
    have hd : differential n unknot (lowerClass n (e - n)) = ((n : ℚ) + 1) • upperClass n e := by
      rw [differential_lowerClass, Nat.sub_add_cancel he]
    refine FilteredComplex.mem_boundaries.mpr
      ⟨0, (c * ((n : ℚ) + 1)⁻¹) • lowerClass n (e - n), Submodule.zero_mem _, ?_, ?_, ?_, ?_⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [show (0 : ℤ) - 1 = -1 by norm_num, hj]
      exact Submodule.smul_mem _ _
        ((mem_filtration_unknot_neg_one n (e - n) _ (by omega) _).mpr ⟨1, (one_smul _ _).symm⟩)
    · rw [map_smul, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
      exact (mem_filtration_unknot_zero n e 1 le_rfl _).mpr ⟨c, rfl⟩
    · rw [map_smul, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one, zero_add]
  · exact subsingleton_page_unknot_zero_of_ne n k e p hp

end UnknotPages

section UnknotPagesLower

variable (n : ℕ)

/-- In homological degree `-1` only the filtration degree `-1` contributes to a page of the
unknot. -/
theorem subsingleton_page_unknot_neg_one_of_ne (k : ℤ) (d : ℕ) (p : ℤ) (hp : p ≠ -1) :
    Subsingleton (FilteredComplex.page (differential n unknot) (differential n unknot)
      (filtration n unknot (-1 - 1) (2 * d + 1 + n)) (filtration n unknot (-1) (2 * d + 1 + n))
      (filtration n unknot (-1 + 1) (2 * d + 1 + n)) k p) := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine FilteredComplex.subsingleton_page_of_eq_succ _ _ _ _ _ _ _ ?_
    ext y
    rw [mem_filtration_unknot_neg_one n d p (by omega),
      mem_filtration_unknot_neg_one n d (p + 1) (by omega)]
  · exact FilteredComplex.subsingleton_page_of_eq_bot _ _ _ _ _ _ _
      (filtration_unknot_eq_bot n _ _ _ (by omega) (by omega))

/-- The image of the class of `x^d` at the empty set lies in the filtration degree `1` of the
homological degree `0`, in the same quantum degree `2 d + 1 + n`. -/
theorem differential_lowerClass_mem (d : ℕ) (p : ℤ) (hp : p ≤ 1) (c : ℚ) :
    differential n unknot (c • lowerClass n d) ∈
      filtration n unknot (-1 + 1) (2 * d + 1 + n) p := by
  have hj : (2 * (d : ℤ) + 1 + n) = 2 * ((d + n : ℕ) : ℤ) + 1 - n := by
    push_cast
    ring
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, hj, map_smul, differential_lowerClass, smul_smul]
  exact (mem_filtration_unknot_zero n (d + n) p hp _).mpr ⟨_, rfl⟩

/-- The first two pages of the unknot in homological degree `-1` and quantum degree
`2 d + 1 + n` have the class of `x^d`: this is the summand `ℚ[x]` of the second page. -/
theorem page_unknot_neg_one (k : ℤ) (hk : k ≤ 2) (d : ℕ) :
    Nonempty (page n unknot k (-1) (2 * d + 1 + n) ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e1⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB (R := ℚ)
    (fun p => FilteredComplex.page (differential n unknot) (differential n unknot)
      (filtration n unknot (-1 - 1) (2 * d + 1 + n)) (filtration n unknot (-1) (2 * d + 1 + n))
      (filtration n unknot (-1 + 1) (2 * d + 1 + n)) k p) (-1)
    (fun p hp => subsingleton_page_unknot_neg_one_of_ne n k d p hp)
  have hFB : filtration n unknot (-1) (2 * d + 1 + n) (-1 + 1) = ⊥ :=
    filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
  have hFA : filtration n unknot (-1 - 1) (2 * d + 1 + n) (-1 - k + 1) = ⊥ :=
    filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
  obtain ⟨e2⟩ := Submodule.nonempty_quotient_submoduleOf_equiv_of_line (K := ℚ)
    (Z := FilteredComplex.cycles (differential n unknot) (filtration n unknot (-1) (2 * d + 1 + n))
      (filtration n unknot (-1 + 1) (2 * d + 1 + n)) k (-1))
    (B := FilteredComplex.boundaries (differential n unknot) (differential n unknot)
      (filtration n unknot (-1 - 1) (2 * d + 1 + n)) (filtration n unknot (-1) (2 * d + 1 + n))
      (filtration n unknot (-1 + 1) (2 * d + 1 + n)) k (-1))
    (lowerClass n d)
    (FilteredComplex.mem_cycles.mpr
      ⟨(mem_filtration_unknot_neg_one n d (-1) le_rfl _).mpr ⟨1, (one_smul _ _).symm⟩, by
        have := differential_lowerClass_mem n d (-1 + k) (by omega) 1
        rwa [one_smul] at this⟩)
    (lowerClass_ne_zero n d)
    (fun y hy =>
      (mem_filtration_unknot_neg_one n d (-1) le_rfl y).mp (FilteredComplex.mem_cycles.mp hy).1)
    (fun y hy _ => by
      obtain ⟨a, b, ha, -, hb, -, rfl⟩ := FilteredComplex.mem_boundaries.mp hy
      rw [hFB, Submodule.mem_bot] at ha
      rw [hFA, Submodule.mem_bot] at hb
      rw [ha, hb, map_zero, add_zero])
  exact ⟨e1.trans e2⟩

/-- From the third page on, the pages of the unknot vanish in homological degree `-1`: the
differential `d₂` is injective on the classes `x^d`. -/
theorem subsingleton_page_unknot_neg_one (k : ℤ) (hk : 3 ≤ k) (d : ℕ) :
    Subsingleton (page n unknot k (-1) (2 * d + 1 + n)) := by
  refine DirectSum.subsingleton_of_forall _ fun p => ?_
  by_cases hp : p = -1
  · subst hp
    refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := FilteredComplex.mem_cycles.mp hy
    obtain ⟨c, rfl⟩ := (mem_filtration_unknot_neg_one n d (-1) le_rfl y).mp hy1
    have hFC : filtration n unknot (-1 + 1) (2 * d + 1 + n) (-1 + k) = ⊥ :=
      filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
    rw [hFC, Submodule.mem_bot, map_smul, differential_lowerClass, smul_smul] at hy2
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hc : c = 0 := by
      rcases smul_eq_zero.mp hy2 with h | h
      · exact (mul_eq_zero.mp h).resolve_right hn
      · exact absurd h (upperClass_ne_zero n _)
    rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · exact subsingleton_page_unknot_neg_one_of_ne n k d p hp

end UnknotPagesLower

section UnknotLimit

variable (n : ℕ)

/-- In homological degree `0` only the filtration degree `1` contributes to the limit term of
the unknot. -/
theorem subsingleton_pageInfty_unknot_zero_of_ne (e : ℕ) (p : ℤ) (hp : p ≠ 1) :
    Subsingleton (FilteredComplex.pageInfty (differential n unknot) (differential n unknot)
      (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
      (filtration n unknot (0 + 1) (2 * e + 1 - n)) p) := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine FilteredComplex.subsingleton_pageInfty_of_eq_succ _ _ _ _ _ _ ?_
    ext y
    rw [mem_filtration_unknot_zero n e p (by omega),
      mem_filtration_unknot_zero n e (p + 1) (by omega)]
  · exact FilteredComplex.subsingleton_pageInfty_of_eq_bot _ _ _ _ _ _
      (filtration_unknot_eq_bot n _ _ _ (by omega) (by omega))

/-- The limit term of the unknot in homological degree `0` and quantum degree `2 e + 1 - n` with
`e < n` is one-dimensional, on the class of `x^e θ`: the limit page is `ℚ[x]/(xⁿ)`. -/
theorem pageInfty_unknot_zero (e : ℕ) (h : e < n) :
    Nonempty (pageInfty n unknot 0 (2 * e + 1 - n) ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e1⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB (R := ℚ)
    (fun p => FilteredComplex.pageInfty (differential n unknot) (differential n unknot)
      (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
      (filtration n unknot (0 + 1) (2 * e + 1 - n)) p) 1
    (fun p hp => subsingleton_pageInfty_unknot_zero_of_ne n e p hp)
  have hFB : filtration n unknot 0 (2 * e + 1 - n) (1 + 1) = ⊥ :=
    filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
  obtain ⟨e2⟩ := Submodule.nonempty_quotient_submoduleOf_equiv_of_line (K := ℚ)
    (Z := ⨅ r : ℕ, (FilteredComplex.cycles (differential n unknot)
        (filtration n unknot 0 (2 * e + 1 - n)) (filtration n unknot (0 + 1) (2 * e + 1 - n)) r 1 ⊔
      filtration n unknot 0 (2 * e + 1 - n) (1 + 1)))
    (B := (⨆ r : ℕ, (FilteredComplex.cycles (differential n unknot)
        (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
        (r - 1) (1 - r + 1)).map (differential n unknot)) ⊔
      filtration n unknot 0 (2 * e + 1 - n) (1 + 1))
    (upperClass n e)
    ((Submodule.mem_iInf _).mpr fun r => Submodule.mem_sup_left (FilteredComplex.mem_cycles.mpr
      ⟨(mem_filtration_unknot_zero n e 1 le_rfl _).mpr ⟨1, (one_smul _ _).symm⟩,
      by rw [differential_upperClass]; exact Submodule.zero_mem _⟩))
    (upperClass_ne_zero n e)
    (fun y hy => (mem_filtration_unknot_zero n e 1 le_rfl y).mp
      (sup_le inf_le_left (hFB.le.trans bot_le) ((Submodule.mem_iInf _).mp hy 0)))
    (fun y hy _ => by
      have hle : ((⨆ r : ℕ, (FilteredComplex.cycles (differential n unknot)
          (filtration n unknot (0 - 1) (2 * e + 1 - n)) (filtration n unknot 0 (2 * e + 1 - n))
          (r - 1) (1 - r + 1)).map (differential n unknot)) ⊔
        filtration n unknot 0 (2 * e + 1 - n) (1 + 1)) ≤ ⊥ := by
        refine sup_le (iSup_le fun r => ?_) hFB.le
        rintro _ ⟨b, hb, rfl⟩
        have hb' := (FilteredComplex.mem_cycles.mp hb).1
        rw [show (0 : ℤ) - 1 = -1 by norm_num, filtration_unknot_neg_one_eq_bot n e h,
          Submodule.mem_bot] at hb'
        rw [hb', map_zero]
        exact Submodule.zero_mem _
      exact (Submodule.mem_bot ℚ).mp (hle hy))
  exact ⟨e1.trans e2⟩

/-- The limit term of the unknot in homological degree `0` vanishes in the quantum degrees
`2 e + 1 - n` with `e ≥ n`: the class of `x^e θ` is a boundary. -/
theorem subsingleton_pageInfty_unknot_zero (e : ℕ) (he : n ≤ e) :
    Subsingleton (pageInfty n unknot 0 (2 * e + 1 - n)) := by
  refine DirectSum.subsingleton_of_forall _ fun p => ?_
  by_cases hp : p = 1
  · subst hp
    refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
    have hFB : filtration n unknot 0 (2 * e + 1 - n) (1 + 1) = ⊥ :=
      filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
    obtain ⟨c, rfl⟩ := (mem_filtration_unknot_zero n e 1 le_rfl y).mp
      (sup_le inf_le_left (hFB.le.trans bot_le) ((Submodule.mem_iInf _).mp hy 0))
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hj : (2 * (e : ℤ) + 1 - n) = 2 * ((e - n : ℕ) : ℤ) + 1 + n := by
      rw [Nat.cast_sub he]
      ring
    have hd : differential n unknot (lowerClass n (e - n)) = ((n : ℚ) + 1) • upperClass n e := by
      rw [differential_lowerClass, Nat.sub_add_cancel he]
    refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 3
      ⟨(c * ((n : ℚ) + 1)⁻¹) • lowerClass n (e - n), FilteredComplex.mem_cycles.mpr ⟨?_, ?_⟩, ?_⟩)
    · rw [show (0 : ℤ) - 1 = -1 by norm_num, hj]
      exact Submodule.smul_mem _ _
        ((mem_filtration_unknot_neg_one n (e - n) _ (by norm_num) _).mpr ⟨1, (one_smul _ _).symm⟩)
    · rw [map_smul, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
      exact (mem_filtration_unknot_zero n e _ (by norm_num) _).mpr ⟨c, rfl⟩
    · rw [map_smul, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  · exact subsingleton_pageInfty_unknot_zero_of_ne n e p hp

/-- The limit term of the unknot vanishes in homological degree `-1`: no class `x^d` is a cycle
of the differential. -/
theorem subsingleton_pageInfty_unknot_neg_one (d : ℕ) :
    Subsingleton (pageInfty n unknot (-1) (2 * d + 1 + n)) := by
  refine DirectSum.subsingleton_of_forall _ fun p => ?_
  by_cases hp : p = -1
  · subst hp
    refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
    have hFB : filtration n unknot (-1) (2 * d + 1 + n) (-1 + 1) = ⊥ :=
      filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)
    obtain ⟨hy1, hy2⟩ := FilteredComplex.mem_cycles.mp
      (sup_le le_rfl (hFB.le.trans bot_le) ((Submodule.mem_iInf _).mp hy 3))
    obtain ⟨c, rfl⟩ := (mem_filtration_unknot_neg_one n d (-1) le_rfl y).mp hy1
    have hFC : filtration n unknot (-1 + 1) (2 * d + 1 + n) (-1 + ((3 : ℕ) : ℤ)) = ⊥ :=
      filtration_unknot_eq_bot n _ _ _ (by omega) (by norm_num)
    rw [hFC, Submodule.mem_bot, map_smul, differential_lowerClass, smul_smul] at hy2
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hc : c = 0 := by
      rcases smul_eq_zero.mp hy2 with h | h
      · exact (mul_eq_zero.mp h).resolve_right hn
      · exact absurd h (upperClass_ne_zero n _)
    rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · rcases lt_or_gt_of_ne hp with h | h
    · refine FilteredComplex.subsingleton_pageInfty_of_eq_succ _ _ _ _ _ _ ?_
      ext y
      rw [mem_filtration_unknot_neg_one n d p (by omega),
        mem_filtration_unknot_neg_one n d (p + 1) (by omega)]
    · exact FilteredComplex.subsingleton_pageInfty_of_eq_bot _ _ _ _ _ _
        (filtration_unknot_eq_bot n _ _ _ (by omega) (by omega))

end UnknotLimit

section UnknotHomologyGroups

variable (n : ℕ)

/-- The piece of the complex of the unknot in homological degree `0` and quantum degree
`2 e + 1 - n`: the multiples of the class of `x^e θ`. -/
theorem mem_iSup_filtration_unknot_zero (e : ℕ) (y : homologyPlus n unknot) :
    y ∈ ⨆ p : ℤ, filtration n unknot 0 (2 * e + 1 - n) p ↔ ∃ c : ℚ, y = c • upperClass n e := by
  have h : ⨆ p : ℤ, filtration n unknot 0 (2 * e + 1 - n) p =
      filtration n unknot 0 (2 * e + 1 - n) 1 := by
    refine le_antisymm (iSup_le fun p => ?_) (le_iSup _ 1)
    rcases le_or_gt p 1 with hp | hp
    · intro y hy
      rw [mem_filtration_unknot_zero n e p hp] at hy
      exact (mem_filtration_unknot_zero n e 1 le_rfl y).mpr hy
    · rw [filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)]
      exact bot_le
  rw [h, mem_filtration_unknot_zero n e 1 le_rfl]

/-- The piece of the complex of the unknot in homological degree `-1` and quantum degree
`2 d + 1 + n`: the multiples of the class of `x^d`. -/
theorem mem_iSup_filtration_unknot_neg_one (d : ℕ) (y : homologyPlus n unknot) :
    y ∈ ⨆ p : ℤ, filtration n unknot (-1) (2 * d + 1 + n) p ↔ ∃ c : ℚ, y = c • lowerClass n d := by
  have h : ⨆ p : ℤ, filtration n unknot (-1) (2 * d + 1 + n) p =
      filtration n unknot (-1) (2 * d + 1 + n) (-1) := by
    refine le_antisymm (iSup_le fun p => ?_) (le_iSup _ (-1))
    rcases le_or_gt p (-1) with hp | hp
    · intro y hy
      rw [mem_filtration_unknot_neg_one n d p hp] at hy
      exact (mem_filtration_unknot_neg_one n d (-1) le_rfl y).mpr hy
    · rw [filtration_unknot_eq_bot n _ _ _ (by omega) (by omega)]
      exact bot_le
  rw [h, mem_filtration_unknot_neg_one n d (-1) le_rfl]

/-- The homology of the complex of the unknot in homological degree `0` and quantum degree
`2 e + 1 - n` with `e < n` is one-dimensional, on the class of `x^e θ`: the homology is
`ℚ[x]/(xⁿ)`, the `sl(n)` homology of the unknot, in the quantum degrees `1 - n, 3 - n, …, n - 1`. -/
theorem homology_unknot_zero (e : ℕ) (h : e < n) :
    Nonempty (homology n unknot 0 (2 * e + 1 - n) ≃ₗ[ℚ] ℚ) := by
  refine Submodule.nonempty_quotient_submoduleOf_equiv_of_line (K := ℚ)
    (Z := (⨆ p : ℤ, filtration n unknot 0 (2 * e + 1 - n) p) ⊓
      LinearMap.ker (differential n unknot))
    (B := (⨆ p : ℤ, filtration n unknot (0 - 1) (2 * e + 1 - n) p).map (differential n unknot))
    (upperClass n e)
    ⟨(mem_iSup_filtration_unknot_zero n e _).mpr ⟨1, (one_smul _ _).symm⟩,
      LinearMap.mem_ker.mpr (differential_upperClass n e)⟩
    (upperClass_ne_zero n e)
    (fun y hy => (mem_iSup_filtration_unknot_zero n e y).mp hy.1)
    (fun y hy _ => ?_)
  have hbot : ⨆ p : ℤ, filtration n unknot (0 - 1) (2 * e + 1 - n) p = ⊥ := by
    rw [show (0 : ℤ) - 1 = -1 by norm_num]
    exact le_antisymm (iSup_le fun p => (filtration_unknot_neg_one_eq_bot n e h p).le) bot_le
  rw [hbot, Submodule.map_bot, Submodule.mem_bot] at hy
  exact hy

/-- The homology of the complex of the unknot in homological degree `0` vanishes in the quantum
degrees `2 e + 1 - n` with `e ≥ n`: the class of `x^e θ` is the image of a multiple of the class
of `x^(e - n)`. -/
theorem subsingleton_homology_unknot_zero (e : ℕ) (he : n ≤ e) :
    Subsingleton (homology n unknot 0 (2 * e + 1 - n)) := by
  refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
  obtain ⟨c, rfl⟩ := (mem_iSup_filtration_unknot_zero n e y).mp hy.1
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hj : (2 * (e : ℤ) + 1 - n) = 2 * ((e - n : ℕ) : ℤ) + 1 + n := by
    rw [Nat.cast_sub he]
    ring
  have hd : differential n unknot (lowerClass n (e - n)) = ((n : ℚ) + 1) • upperClass n e := by
    rw [differential_lowerClass, Nat.sub_add_cancel he]
  refine ⟨(c * ((n : ℚ) + 1)⁻¹) • lowerClass n (e - n), ?_, ?_⟩
  · rw [show (0 : ℤ) - 1 = -1 by norm_num, hj]
    exact (mem_iSup_filtration_unknot_neg_one n (e - n) _).mpr ⟨_, rfl⟩
  · rw [map_smul, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]

/-- The homology of the complex of the unknot vanishes in homological degree `-1`: the
differential is injective on the classes `x^d`. -/
theorem subsingleton_homology_unknot_neg_one (d : ℕ) :
    Subsingleton (homology n unknot (-1) (2 * d + 1 + n)) := by
  refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
  obtain ⟨c, rfl⟩ := (mem_iSup_filtration_unknot_neg_one n d y).mp hy.1
  have hy2 := LinearMap.mem_ker.mp hy.2
  rw [map_smul, differential_lowerClass, smul_smul] at hy2
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hc : c = 0 := by
    rcases smul_eq_zero.mp hy2 with h | h
    · exact (mul_eq_zero.mp h).resolve_right hn
    · exact absurd h (upperClass_ne_zero n _)
  rw [hc, zero_smul]
  exact Submodule.zero_mem _

end UnknotHomologyGroups

section UnknotLink

variable (n : ℕ)

/-- For the unknot the limit page is isomorphic to the homology of the complex, in homological
degree `0` and every quantum degree `2 e + 1 - n`. -/
theorem pageInfty_unknot_zero_equiv_homology (e : ℕ) :
    Nonempty (pageInfty n unknot 0 (2 * e + 1 - n) ≃ₗ[ℚ] homology n unknot 0 (2 * e + 1 - n)) := by
  rcases lt_or_ge e n with h | h
  · obtain ⟨e1⟩ := pageInfty_unknot_zero n e h
    obtain ⟨e2⟩ := homology_unknot_zero n e h
    exact ⟨e1.trans e2.symm⟩
  · have h1 := subsingleton_pageInfty_unknot_zero n e h
    have h2 := subsingleton_homology_unknot_zero n e h
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- For the unknot the limit page is isomorphic to the homology of the complex in homological
degree `-1`: both vanish. -/
theorem pageInfty_unknot_neg_one_equiv_homology (d : ℕ) :
    Nonempty (pageInfty n unknot (-1) (2 * d + 1 + n) ≃ₗ[ℚ]
      homology n unknot (-1) (2 * d + 1 + n)) := by
  have h1 := subsingleton_pageInfty_unknot_neg_one n d
  have h2 := subsingleton_homology_unknot_neg_one n d
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end UnknotLink

/-! ### The second page of the unknot and triply graded homology -/

section OneVariableOdd

open MvPolynomial

variable {σ : Type*} (r : σ) (hσ : ∀ s : σ, s = r)

include hσ

/-- With a single variable of weight two, no nonzero polynomial is homogeneous of odd weight. -/
theorem eq_zero_of_mem_homogeneous_of_odd (k : ℤ) (hk : Odd k) (f : MvPolynomial σ ℚ)
    (hf : f ∈ weightedHomogeneousSubmodule ℚ (fun _ : σ => (2 : ℤ)) k) : f = 0 := by
  rw [mem_weightedHomogeneousSubmodule] at hf
  ext d
  rw [coeff_zero]
  by_contra hne
  have := hf hne
  rw [weight_two_of_unique r hσ] at this
  obtain ⟨c, hc⟩ := hk
  omega

end OneVariableOdd

section UnknotTriple

variable (n : ℕ)

/-- The filtration of the complex of the unknot vanishes in every bidegree other than
`(-1, 2 d + 1 + n)` and `(0, 2 e + 1 - n)`, the bidegrees of the monomials. -/
theorem filtration_unknot_eq_bot_of_bidegree (i j p : ℤ)
    (h : ¬ (i = -1 ∧ ∃ d : ℕ, j = 2 * d + 1 + n)) (h' : ¬ (i = 0 ∧ ∃ e : ℕ, j = 2 * e + 1 - n)) :
    filtration n unknot i j p = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨z, rfl⟩ := unknotClass_surjective n y
  rw [mem_filtration_unknot_iff, mem_cubePiece_unknot_iff] at hy
  rw [Submodule.mem_bot]
  have key : ∀ (c : ℤ) (f : MvPolynomial (Mark unknot) ℚ),
      f ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Mark unknot => (2 : ℤ)) c →
      (¬ ∃ d : ℕ, c = 2 * d) → f = 0 := by
    intro c f hf hc
    by_cases hneg : c < 0
    · exact eq_zero_of_mem_homogeneous_of_neg unknotMark (fun s => mark_unknot_eq s _) _ hneg _ hf
    · by_cases hodd : Odd c
      · exact eq_zero_of_mem_homogeneous_of_odd unknotMark (fun s => mark_unknot_eq s _) _ hodd _ hf
      · exfalso
        rw [Int.not_odd_iff_even] at hodd
        obtain ⟨t, ht⟩ := hodd
        exact hc ⟨t.toNat, by omega⟩
  have h0 : z unknotResolution ∅ = 0 := by
    have h1 := hy.1
    by_cases hc : i = -1 ∧ p ≤ -1
    · rw [if_pos hc] at h1
      refine key _ _ h1 ?_
      rintro ⟨d, hd⟩
      exact h ⟨hc.1, d, by omega⟩
    · rw [if_neg hc] at h1
      exact (Submodule.mem_bot _).mp h1
  have h1 : z unknotResolution {unknotMark} = 0 := by
    have h2 := hy.2
    by_cases hc : i = 0 ∧ p ≤ 1
    · rw [if_pos hc] at h2
      refine key _ _ h2 ?_
      rintro ⟨e, he⟩
      exact h' ⟨hc.1, e, by omega⟩
    · rw [if_neg hc] at h2
      exact (Submodule.mem_bot _).mp h2
  have hz : z = 0 := by
    rw [eq_unknotVector z, h0, h1]
    funext ε I
    simp [unknotVector]
  rw [hz, map_zero]

/-- Every page of the unknot vanishes in every bidegree other than `(-1, 2 d + 1 + n)` and
`(0, 2 e + 1 - n)`. -/
theorem subsingleton_page_unknot_of_bidegree (k i j : ℤ)
    (h : ¬ (i = -1 ∧ ∃ d : ℕ, j = 2 * d + 1 + n)) (h' : ¬ (i = 0 ∧ ∃ e : ℕ, j = 2 * e + 1 - n)) :
    Subsingleton (page n unknot k i j) :=
  DirectSum.subsingleton_of_forall _ fun p =>
    FilteredComplex.subsingleton_page_of_eq_bot _ _ _ _ _ _ _
      (filtration_unknot_eq_bot_of_bidegree n i j p h h')

end UnknotTriple

section UnknotTripleHHH

/-- The triply graded homology of the polynomial ring in one variable is a line in homological
degree zero, Hochschild degree `h = 0` or `1` and internal degree `2 d - 2 h`. -/
theorem nonempty_HHH_regular_one_equiv (d h' : ℕ) (hh : h' ≤ 1) (a h b : ℤ)
    (ha : a = 2 * d - 2 * h') (hh' : h = h') (hb : b = 0) :
    Nonempty (Soergel.HHH (Soergel.regular ℚ 1) a h b ≃ₗ[ℚ] ℚ) := by
  subst ha hh' hb
  have hrank : Module.finrank ℚ (Soergel.HHH (Soergel.regular ℚ 1)
      (2 * (d : ℤ) - 2 * (h' : ℤ)) h' 0) = 1 := by
    rw [Soergel.HHH.finrank_regular, Nat.multichoose_one, mul_one]
    interval_cases h' <;> rfl
  have : Module.Finite ℚ (Soergel.HHH (Soergel.regular ℚ 1) (2 * (d : ℤ) - 2 * (h' : ℤ)) h' 0) :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact Nat.one_pos)
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [hrank, Module.finrank_self])

/-- The triply graded homology of the polynomial ring in one variable vanishes in all other
degrees. -/
theorem subsingleton_HHH_regular_one (a h b : ℤ)
    (hc : ¬ (b = 0 ∧ (h = 0 ∨ h = 1) ∧ ∃ d : ℕ, a + 2 * h = 2 * d)) :
    Subsingleton (Soergel.HHH (Soergel.regular ℚ 1) a h b) := by
  by_cases hb : b = 0
  · subst hb
    by_cases hneg : h < 0
    · exact Soergel.HHH.regular_subsingleton_of_neg ℚ 1 a hneg 0
    by_cases hbig : 2 ≤ h
    · have : IsEmpty {I : Finset (Fin 1) // (I.card : ℤ) = h} := by
        refine ⟨fun I => ?_⟩
        have h1 : I.1.card ≤ 1 := by
          have := Finset.card_le_univ I.1
          simpa using this
        have := I.2
        omega
      exact (Soergel.HHH.regularEquiv ℚ 1 a h).toEquiv.subsingleton
    · have h01 : h = 0 ∨ h = 1 := by omega
      refine Soergel.HHH.regular_subsingleton_of_polyPiece ℚ 1 ?_ 0
      by_cases hneg' : a + 2 * h < 0
      · exact Soergel.polyPiece_eq_bot_of_neg ℚ 1 hneg'
      · by_cases hodd : Odd (a + 2 * h)
        · exact Soergel.polyPiece_eq_bot_of_odd ℚ 1 hodd
        · exfalso
          rw [Int.not_odd_iff_even] at hodd
          obtain ⟨t, ht⟩ := hodd
          exact hc ⟨rfl, h01, t.toNat, by omega⟩
  · exact Soergel.HHH.regular_subsingleton ℚ 1 a h hb

end UnknotTripleHHH

section UnknotTriplePage

variable (n : ℕ)

/-- The second page of the unknot is its triply graded homology with the gradings collapsed as
in Rasmussen's theorem, for the empty word on one strand: in homological degree `i` and quantum
degree `j` it is the sum over the Hochschild degrees `h` of the triply graded homology of the
polynomial ring in one variable in internal degree `j - 2 h - 1 - n (2 h - 1)` and homological
degree `i + h`. -/
theorem page_two_unknot_equiv_HHH (i j : ℤ) :
    Nonempty (page n unknot 2 i j ≃ₗ[ℚ]
      DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 1 unknot)
        (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) := by
  have hreg : Soergel.rouquierEH ℚ 1 unknot = Soergel.regular ℚ 1 := rfl
  rw [hreg]
  by_cases hA : i = 0 ∧ ∃ e : ℕ, j = 2 * e + 1 - n
  · obtain ⟨rfl, e, rfl⟩ := hA
    obtain ⟨e1⟩ := page_unknot_zero n 2 e (Or.inl le_rfl)
    obtain ⟨e2⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℚ
      (fun h : ℤ => Soergel.HHH (Soergel.regular ℚ 1)
        (2 * (e : ℤ) + 1 - n - 2 * h - 1 - n * (2 * h - 1)) h (0 + h)) 0
      (fun h hh => subsingleton_HHH_regular_one _ _ _ (by rintro ⟨hb, -⟩; omega))
    obtain ⟨e3⟩ := nonempty_HHH_regular_one_equiv e 0 (by omega)
      (2 * (e : ℤ) + 1 - n - 2 * 0 - 1 - n * (2 * 0 - 1)) 0 (0 + 0)
      (by push_cast; ring) (by simp) (by simp)
    exact ⟨e1.trans (e2.trans e3).symm⟩
  by_cases hB : i = -1 ∧ ∃ d : ℕ, j = 2 * d + 1 + n
  · obtain ⟨rfl, d, rfl⟩ := hB
    obtain ⟨e1⟩ := page_unknot_neg_one n 2 le_rfl d
    obtain ⟨e2⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℚ
      (fun h : ℤ => Soergel.HHH (Soergel.regular ℚ 1)
        (2 * (d : ℤ) + 1 + n - 2 * h - 1 - n * (2 * h - 1)) h (-1 + h)) 1
      (fun h hh => subsingleton_HHH_regular_one _ _ _ (by rintro ⟨hb, -⟩; omega))
    obtain ⟨e3⟩ := nonempty_HHH_regular_one_equiv d 1 le_rfl
      (2 * (d : ℤ) + 1 + n - 2 * 1 - 1 - n * (2 * 1 - 1)) 1 (-1 + 1)
      (by push_cast; ring) (by simp) (by simp)
    exact ⟨e1.trans (e2.trans e3).symm⟩
  · have h1 : Subsingleton (page n unknot 2 i j) :=
      subsingleton_page_unknot_of_bidegree n 2 i j hB hA
    have h2 : Subsingleton (DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.regular ℚ 1)
        (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) := by
      refine DirectSum.subsingleton_of_forall _ fun h => subsingleton_HHH_regular_one _ _ _ ?_
      rintro ⟨hb, h01, d, hd⟩
      rcases h01 with rfl | rfl
      · exact hA ⟨by omega, d, by omega⟩
      · exact hB ⟨by omega, d, by omega⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end UnknotTriplePage

/-! ### The collapse of the triply graded homology under stabilisation -/

section Markov

/-- A finite-dimensional rational vector space of dimension one is a line, and one of dimension
zero is trivial. -/
theorem nonempty_equiv_or_subsingleton_of_finrank (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] :
    (Module.finrank ℚ V = 1 → Nonempty (V ≃ₗ[ℚ] ℚ)) ∧ (Module.finrank ℚ V = 0 → Subsingleton V) :=
  ⟨fun h => FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [h, Module.finrank_self]),
    fun h => (Module.finrank_eq_zero_iff_of_free ℚ V).mp h⟩

/-- The triply graded homology of the braid word of one generator on two strands is finite
dimensional in every tridegree. -/
theorem finite_HHH_crossing (a h b : ℤ) :
    Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing) a h b) := by
  obtain ⟨e⟩ := Soergel.Crossing.HHH_rouquierEH_nonempty_linearEquiv ℚ 2 crossing a h b
  have : Module.Finite ℚ (Soergel.HHH (Soergel.rouquierHM ℚ 2 crossing)
      (a + (crossing.map fun x => if x.2 then (1 : ℤ) else -1).sum) h
      (b - (crossing.map fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
    Soergel.Crossing.finite_HHH_rouquierHM_crossing ℚ _ _ _
  exact Module.Finite.equiv e.symm

/-- The triply graded homology of the braid word of the inverse of a generator on two strands
is finite dimensional in every tridegree. -/
theorem finite_HHH_crossingInv (a h b : ℤ) :
    Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv) a h b) := by
  obtain ⟨e⟩ := Soergel.Crossing.HHH_rouquierEH_nonempty_linearEquiv ℚ 2 crossingInv a h b
  have : Module.Finite ℚ (Soergel.HHH (Soergel.rouquierHM ℚ 2 crossingInv)
      (a + (crossingInv.map fun x => if x.2 then (1 : ℤ) else -1).sum) h
      (b - (crossingInv.map fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
    Soergel.Crossing.finite_HHH_rouquierHM_inverse_crossing ℚ _ _ _
  exact Module.Finite.equiv e.symm

end Markov

section MarkovSummands

variable (n : ℕ)

/-- The triply graded homology of the braid word of one generator on two strands is a line in
homological degree one, Hochschild degrees zero and one and odd internal degrees `a` with
`a + 1 + 2 h ≥ 0`. -/
theorem nonempty_HHH_crossing_equiv (a h b : ℤ)
    (hc : b = 1 ∧ (h = 0 ∨ h = 1) ∧ 0 ≤ a + 1 + 2 * h ∧ Odd a) :
    Nonempty (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing) a h b ≃ₗ[ℚ] ℚ) := by
  have := finite_HHH_crossing a h b
  exact (nonempty_equiv_or_subsingleton_of_finrank
    (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing) a h b)).1
    ((Soergel.Crossing.finrank_HHH_rouquierEH_crossing ℚ a h b).trans (if_pos hc))

/-- The triply graded homology of the braid word of one generator on two strands vanishes in all
other tridegrees. -/
theorem subsingleton_HHH_crossing (a h b : ℤ)
    (hc : ¬ (b = 1 ∧ (h = 0 ∨ h = 1) ∧ 0 ≤ a + 1 + 2 * h ∧ Odd a)) :
    Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing) a h b) := by
  have := finite_HHH_crossing a h b
  exact (nonempty_equiv_or_subsingleton_of_finrank
    (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing) a h b)).2
    ((Soergel.Crossing.finrank_HHH_rouquierEH_crossing ℚ a h b).trans (if_neg hc))

/-- The triply graded homology of the braid word of the inverse of a generator on two strands
is a line in homological degree zero, Hochschild degrees one and two and odd internal degrees
`a` with `a + 1 + 2 h ≥ 0`. -/
theorem nonempty_HHH_crossingInv_equiv (a h b : ℤ)
    (hc : b = 0 ∧ (h = 1 ∨ h = 2) ∧ 0 ≤ a + 1 + 2 * h ∧ Odd a) :
    Nonempty (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv) a h b ≃ₗ[ℚ] ℚ) := by
  have := finite_HHH_crossingInv a h b
  exact (nonempty_equiv_or_subsingleton_of_finrank
    (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv) a h b)).1
    ((Soergel.Crossing.finrank_HHH_rouquierEH_inverse_crossing ℚ a h b).trans (if_pos hc))

/-- The triply graded homology of the braid word of the inverse of a generator on two strands
vanishes in all other tridegrees. -/
theorem subsingleton_HHH_crossingInv (a h b : ℤ)
    (hc : ¬ (b = 0 ∧ (h = 1 ∨ h = 2) ∧ 0 ≤ a + 1 + 2 * h ∧ Odd a)) :
    Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv) a h b) := by
  have := finite_HHH_crossingInv a h b
  exact (nonempty_equiv_or_subsingleton_of_finrank
    (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv) a h b)).2
    ((Soergel.Crossing.finrank_HHH_rouquierEH_inverse_crossing ℚ a h b).trans (if_neg hc))

/-- A summand of the collapsed triply graded homology of the generator on two strands is
isomorphic to the summand of the unknot of the same Hochschild degree. -/
theorem nonempty_HHH_crossing_equiv_regular (j h b b' : ℤ) (hb : b' = b + 1) :
    Nonempty (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing)
        (j - 2 * h - 2 - n * (2 * h - 1)) h b' ≃ₗ[ℚ]
      Soergel.HHH (Soergel.regular ℚ 1) (j - 2 * h - 1 - n * (2 * h - 1)) h b) := by
  subst hb
  by_cases hC : b = 0 ∧ (h = 0 ∨ h = 1) ∧ ∃ d : ℕ, j - 1 - n * (2 * h - 1) = 2 * d
  · obtain ⟨rfl, h01, d, hd⟩ := hC
    have ha : j - 2 * h - 2 - n * (2 * h - 1) = 2 * d - 2 * h - 1 := by linarith
    obtain ⟨f1⟩ := nonempty_HHH_crossing_equiv (j - 2 * h - 2 - n * (2 * h - 1)) h (0 + 1)
      ⟨by norm_num, h01, by rw [ha]; omega, ⟨d - h - 1, by rw [ha]; ring⟩⟩
    obtain ⟨f2⟩ := nonempty_HHH_regular_one_equiv d h.toNat (by omega)
      (j - 2 * h - 1 - n * (2 * h - 1)) h 0
      (by have : ((h.toNat : ℕ) : ℤ) = h := by omega
          rw [this]; linarith) (by omega) rfl
    exact ⟨f1.trans f2.symm⟩
  · have s1 : Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing)
        (j - 2 * h - 2 - n * (2 * h - 1)) h (b + 1)) := by
      refine subsingleton_HHH_crossing _ _ _ ?_
      rintro ⟨hb, h01, hpos, c, hodd⟩
      refine hC ⟨by omega, h01, (c + 1 + h).toNat, ?_⟩
      have h2 : j - 1 - n * (2 * h - 1) = 2 * (c + 1 + h) := by linarith
      have h3 : 0 ≤ c + 1 + h := by linarith
      rw [h2]
      omega
    have s2 : Subsingleton (Soergel.HHH (Soergel.regular ℚ 1)
        (j - 2 * h - 1 - n * (2 * h - 1)) h b) := by
      refine subsingleton_HHH_regular_one _ _ _ ?_
      rintro ⟨hb, h01, d, hd⟩
      exact hC ⟨hb, h01, d, by linarith⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A summand of the collapsed triply graded homology of the inverse of the generator on two
strands is isomorphic to the summand of the unknot whose Hochschild degree is one less. -/
theorem nonempty_HHH_crossingInv_equiv_regular (j h b b' : ℤ) (hb : b' = b) :
    Nonempty (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv)
        (j - 2 * (h + 1) - 2 - n * (2 * (h + 1) - 3)) (h + 1) b' ≃ₗ[ℚ]
      Soergel.HHH (Soergel.regular ℚ 1) (j - 2 * h - 1 - n * (2 * h - 1)) h b) := by
  subst hb
  by_cases hC : b' = 0 ∧ (h = 0 ∨ h = 1) ∧ ∃ d : ℕ, j - 1 - n * (2 * h - 1) = 2 * d
  · obtain ⟨rfl, h01, d, hd⟩ := hC
    have ha : j - 2 * (h + 1) - 2 - n * (2 * (h + 1) - 3) = 2 * d - 2 * h - 3 := by
      linear_combination hd
    obtain ⟨f1⟩ := nonempty_HHH_crossingInv_equiv
      (j - 2 * (h + 1) - 2 - n * (2 * (h + 1) - 3)) (h + 1) 0
      ⟨rfl, by omega, by rw [ha]; omega, ⟨d - h - 2, by rw [ha]; ring⟩⟩
    obtain ⟨f2⟩ := nonempty_HHH_regular_one_equiv d h.toNat (by omega)
      (j - 2 * h - 1 - n * (2 * h - 1)) h 0
      (by have : ((h.toNat : ℕ) : ℤ) = h := by omega
          rw [this]; linarith) (by omega) rfl
    exact ⟨f1.trans f2.symm⟩
  · have s1 : Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv)
        (j - 2 * (h + 1) - 2 - n * (2 * (h + 1) - 3)) (h + 1) b') := by
      refine subsingleton_HHH_crossingInv _ _ _ ?_
      rintro ⟨hb, h12, hpos, c, hodd⟩
      refine hC ⟨hb, by omega, (c + h + 2).toNat, ?_⟩
      have h2 : j - 1 - n * (2 * h - 1) = 2 * (c + h + 2) := by linear_combination hodd
      rw [hodd] at hpos
      rw [h2]
      omega
    have s2 : Subsingleton (Soergel.HHH (Soergel.regular ℚ 1)
        (j - 2 * h - 1 - n * (2 * h - 1)) h b') := by
      refine subsingleton_HHH_regular_one _ _ _ ?_
      rintro ⟨hb, h01, d, hd⟩
      exact hC ⟨hb, h01, d, by linarith⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- The collapse of the triply graded homology used in Rasmussen's theorem takes the same value
on the generator on two strands, whose closed braid is an unknot with one positive crossing, as
on the empty word on one strand: in every bidegree `(i, j)` the sums over the Hochschild degrees
`h` of the homology in internal degree `j - 2 h - m - n (e - m + 2 h)` and homological degree
`i + e + h` are isomorphic, where `(m, e) = (2, 1)` for the generator and `(1, 0)` for the
empty word. -/
theorem collapsed_HHH_crossing_equiv_unknot (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing)
        (j - 2 * h - 2 - n * (2 * h - 1)) h (i + 1 + h)) ≃ₗ[ℚ]
      DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 1 unknot)
        (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) := by
  have hreg : Soergel.rouquierEH ℚ 1 unknot = Soergel.regular ℚ 1 := rfl
  rw [hreg]
  obtain ⟨e1⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℚ
    (fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing)
      (j - 2 * h - 2 - n * (2 * h - 1)) h (i + 1 + h)) (-i)
    (fun h hh => subsingleton_HHH_crossing _ _ _ (by rintro ⟨hb, -⟩; omega))
  obtain ⟨e2⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℚ
    (fun h : ℤ => Soergel.HHH (Soergel.regular ℚ 1)
      (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) (-i)
    (fun h hh => subsingleton_HHH_regular_one _ _ _ (by rintro ⟨hb, -⟩; omega))
  obtain ⟨e3⟩ := nonempty_HHH_crossing_equiv_regular n j (-i) (i + -i) (i + 1 + -i) (by ring)
  exact ⟨e1.trans (e3.trans e2.symm)⟩

/-- The collapse of the triply graded homology used in Rasmussen's theorem takes the same value
on the inverse of the generator on two strands, whose closed braid is an unknot with one
negative crossing, as on the empty word on one strand; here `(m, e) = (2, -1)`. -/
theorem collapsed_HHH_crossingInv_equiv_unknot (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv)
        (j - 2 * h - 2 - n * (2 * h - 3)) h (i - 1 + h)) ≃ₗ[ℚ]
      DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 1 unknot)
        (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) := by
  have hreg : Soergel.rouquierEH ℚ 1 unknot = Soergel.regular ℚ 1 := rfl
  rw [hreg]
  obtain ⟨e1⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℚ
    (fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv)
      (j - 2 * h - 2 - n * (2 * h - 3)) h (i - 1 + h)) (-i + 1)
    (fun h hh => subsingleton_HHH_crossingInv _ _ _ (by rintro ⟨hb, -⟩; omega))
  obtain ⟨e2⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℚ
    (fun h : ℤ => Soergel.HHH (Soergel.regular ℚ 1)
      (j - 2 * h - 1 - n * (2 * h - 1)) h (i + h)) (-i)
    (fun h hh => subsingleton_HHH_regular_one _ _ _ (by rintro ⟨hb, -⟩; omega))
  obtain ⟨e3⟩ := nonempty_HHH_crossingInv_equiv_regular n j (-i) (i + -i) (i - 1 + (-i + 1))
    (by ring)
  exact ⟨e1.trans (e3.trans e2.symm)⟩

/-- The second page of the unknot is also the collapsed triply graded homology of the generator
on two strands, whose closed braid is an unknot with one positive crossing: the number of
strands and the exponent sum enter the collapse so that it is not changed by this
stabilisation. -/
theorem page_two_unknot_equiv_HHH_crossing (i j : ℤ) :
    Nonempty (page n unknot 2 i j ≃ₗ[ℚ]
      DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 crossing)
        (j - 2 * h - 2 - n * (2 * h - 1)) h (i + 1 + h)) := by
  obtain ⟨e1⟩ := page_two_unknot_equiv_HHH n i j
  obtain ⟨e2⟩ := collapsed_HHH_crossing_equiv_unknot n i j
  exact ⟨e1.trans e2.symm⟩

/-- The second page of the unknot is also the collapsed triply graded homology of the inverse of
the generator on two strands, whose closed braid is an unknot with one negative crossing. -/
theorem page_two_unknot_equiv_HHH_crossingInv (i j : ℤ) :
    Nonempty (page n unknot 2 i j ≃ₗ[ℚ]
      DirectSum ℤ fun h : ℤ => Soergel.HHH (Soergel.rouquierEH ℚ 2 crossingInv)
        (j - 2 * h - 2 - n * (2 * h - 3)) h (i - 1 + h)) := by
  obtain ⟨e1⟩ := page_two_unknot_equiv_HHH n i j
  obtain ⟨e2⟩ := collapsed_HHH_crossingInv_equiv_unknot n i j
  exact ⟨e1.trans e2.symm⟩

end MarkovSummands

/-! ### The homology of the unknot and the link homology of Khovanov and Rozansky -/

section UnknotLinkHomology

variable (n : ℕ)

/-- The homology of the complex of the unknot vanishes in every bidegree other than
`(-1, 2 d + 1 + n)` and `(0, 2 e + 1 - n)`. -/
theorem subsingleton_homology_unknot_of_bidegree (i j : ℤ)
    (h : ¬ (i = -1 ∧ ∃ d : ℕ, j = 2 * d + 1 + n)) (h' : ¬ (i = 0 ∧ ∃ e : ℕ, j = 2 * e + 1 - n)) :
    Subsingleton (homology n unknot i j) := by
  refine Submodule.subsingleton_quotient_submoduleOf fun y hy => ?_
  have hbot : ⨆ p : ℤ, filtration n unknot i j p = ⊥ :=
    le_antisymm (iSup_le fun p => (filtration_unknot_eq_bot_of_bidegree n i j p h h').le) bot_le
  have hy1 : y ∈ (⊥ : Submodule ℚ (homologyPlus n unknot)) := hbot ▸ hy.1
  rw [(Submodule.mem_bot ℚ).mp hy1]
  exact Submodule.zero_mem _

/-- The homology of the complex of the unknot is `ℚ` in homological degree `0` and the quantum
degrees `1 - n, 3 - n, …, n - 1`, and zero in every other bidegree. -/
theorem homology_unknot_equiv_or_subsingleton (i j : ℤ) :
    ((i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n) ∧ Nonempty (homology n unknot i j ≃ₗ[ℚ] ℚ)) ∨
      (¬(i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n) ∧ Subsingleton (homology n unknot i j)) := by
  by_cases hA : i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n
  · refine Or.inl ⟨hA, ?_⟩
    obtain ⟨rfl, a, ha, rfl⟩ := hA
    exact homology_unknot_zero n a ha
  · refine Or.inr ⟨hA, ?_⟩
    by_cases h0 : i = 0 ∧ ∃ e : ℕ, j = 2 * e + 1 - n
    · obtain ⟨rfl, e, rfl⟩ := h0
      exact subsingleton_homology_unknot_zero n e (not_lt.mp fun he => hA ⟨rfl, e, he, rfl⟩)
    by_cases h1 : i = -1 ∧ ∃ d : ℕ, j = 2 * d + 1 + n
    · obtain ⟨rfl, d, rfl⟩ := h1
      exact subsingleton_homology_unknot_neg_one n d
    exact subsingleton_homology_unknot_of_bidegree n i j h1 h0

/-- The homology of the complex of the unknot is `ℚ[x]/(xⁿ)` with its grading shifted, in
homological degree `0`: it has dimension one in homological degree `0` and the quantum degrees
`1 - n, 3 - n, …, n - 1`, and vanishes in all other bidegrees. -/
theorem finrank_homology_unknot (i j : ℤ) :
    Module.finrank ℚ (homology n unknot i j) =
      if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  rcases homology_unknot_equiv_or_subsingleton n i j with ⟨hA, ⟨e⟩⟩ | ⟨hA, hs⟩
  · rw [if_pos hA, e.finrank_eq, Module.finrank_self]
  · rw [if_neg hA]
    exact Module.finrank_zero_of_subsingleton

/-- In every bidegree the homology of the complex of the unknot has the dimension of the link
homology of Khovanov and Rozansky of the diagram of the closed braid of the empty word on one
strand, the unknot without crossings. -/
theorem finrank_homology_unknot_eq_finrank_linkHomology (i j : ℤ) :
    Module.finrank ℚ (homology n unknot i j) =
      Module.finrank ℚ (linkHomology n (Braid.closureDiagram unknot)
        (Braid.closureOrientation unknot) i j) := by
  rw [finrank_homology_unknot,
    finrank_linkHomology_of_loops_eq_one (Braid.closureDiagram unknot)
      (Braid.closureOrientation unknot) rfl (by decide) n i j]

/-- In every bidegree the homology of the complex of the unknot is isomorphic to the link
homology of Khovanov and Rozansky of the diagram of the closed braid of the empty word on one
strand, the unknot without crossings: the last isomorphism of Rasmussen's theorem, for this
braid. -/
theorem homology_unknot_equiv_linkHomology (i j : ℤ) :
    Nonempty (homology n unknot i j ≃ₗ[ℚ]
      linkHomology n (Braid.closureDiagram unknot) (Braid.closureOrientation unknot) i j) := by
  have hfin : Module.Finite ℚ (homology n unknot i j) := by
    rcases homology_unknot_equiv_or_subsingleton n i j with ⟨-, ⟨e⟩⟩ | ⟨-, hs⟩
    · exact Module.Finite.equiv e.symm
    · exact Module.Finite.of_finite
  have hfin' := finite_linkHomology_of_loops_eq_one (Braid.closureDiagram unknot)
    (Braid.closureOrientation unknot) rfl (by decide) n i j
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (finrank_homology_unknot_eq_finrank_linkHomology n i j)

end UnknotLinkHomology

/-! ### Values on the diagonal, and the closed braids of one letter -/

section Diagonal

open MvPolynomial

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The point at which every mark takes the value `c s` of its position `s`. -/
def diagonal (c : Fin m → ℚ) : Mark w → ℚ :=
  fun r => c (ofLex r).2

/-- The second entries of the Koszul pairs vanish at the points where the marks at each position
are equal, in both resolutions of every crossing. -/
theorem eval_diagonal_rowPair_snd (c : Fin m → ℚ) (ε : Fin w.length → Bool) (r : Mark w) :
    eval (diagonal w c) (rowPair n w X ε r).2 = 0 := by
  obtain ⟨l, s, rfl⟩ : ∃ l s, r = toLex (l, s) := ⟨(ofLex r).1, (ofLex r).2, rfl⟩
  induction l using Fin.cases with
  | zero =>
    rw [rowPair_zero]
    simp [arcRow, diagonal]
  | succ j =>
    rw [rowPair_succ]
    split_ifs with h1 h2
    · simp [firstRow, diagonal, above, below]
    · cases hε : ε j <;> simp [secondRow, diagonal, above, below]
    · simp [arcRow, diagonal, above, below]

/-- The coefficients of a boundary of `d₊` vanish on the diagonal. -/
theorem eval_diagonal_dPlusPoly (c : Fin m → ℚ) (u : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    eval (diagonal w c) (dPlusPoly n w u ε I) = 0 := by
  change eval _ (dPlus n w X u ε I) = 0
  rw [dPlus_apply, map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_mul, map_mul, eval_diagonal_rowPair_snd, mul_zero, zero_mul]

/-- Two cycles of `d₊` with the same class in `H⁺` have coefficients with the same values on
the diagonal. -/
theorem eval_diagonal_eq_of_cycleClass_eq (c : Fin m → ℚ)
    (y z : ↥(LinearMap.ker (dPlusPoly n w))) (h : cycleClass n w y = cycleClass n w z)
    (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    eval (diagonal w c) ((y : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε I) =
      eval (diagonal w c) ((z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε I) := by
  have h0 : cycleClass n w (y - z) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff n w _).mp h0
  have h1 := eval_diagonal_dPlusPoly n w c u ε I
  rw [hu] at h1
  have h2 : ((y - z : ↥(LinearMap.ker (dPlusPoly n w))) : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε I
      = (y : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε I -
        (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε I := rfl
  rw [h2, map_sub, sub_eq_zero] at h1
  exact h1

/-- A homogeneous polynomial with a non-zero constant coefficient has degree `0`. -/
theorem eq_zero_of_hasDegree_of_eval_zero_ne_zero {f : MvPolynomial (Mark w) ℚ} {k : ℤ}
    (hf : MatrixFactorization.HasDegree f k) (h0 : eval (diagonal w 0) f ≠ 0) : k = 0 := by
  have h1 : MvPolynomial.coeff 0 f ≠ 0 := by
    have h2 : eval (diagonal w 0) f = constantCoeff f := by
      rw [show diagonal w 0 = (0 : Mark w → ℚ) from rfl, MvPolynomial.eval_zero]
    rw [h2] at h0
    exact h0
  rw [← hf h1]
  exact map_zero _

/-- The degrees of a cycle in a piece of the cube of resolutions are determined by any of its
coefficients with a non-zero constant coefficient: the piece has the homological degree and the
quantum degree of the generator at that resolution and that set, and its filtration degree is at
most that of the generator. -/
theorem degrees_of_mem_cubePiece (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε₀ : Fin w.length → Bool) (I₀ : Finset (Mark w)) (i j p : ℤ) (hz : z ∈ cubePiece n w i j p)
    (h0 : eval (diagonal w 0) (z ε₀ I₀) ≠ 0) :
    i = cubeDegree w ε₀ + I₀.card - m ∧
      j = qShift w ε₀ I₀ + n * (writhe w + m - 2 * (I₀.card : ℤ)) ∧
      p ≤ 2 * (I₀.card : ℤ) - writhe w - m := by
  obtain ⟨hdeg, hzero⟩ := (mem_cubePiece_iff n w i j p z).mp hz ε₀ I₀
  have hcond : cubeDegree w ε₀ + (I₀.card : ℤ) - m = i ∧
      p ≤ 2 * (I₀.card : ℤ) - writhe w - m := by
    by_contra hc
    rw [hzero hc, map_zero] at h0
    exact h0 rfl
  have hk := eq_zero_of_hasDegree_of_eval_zero_ne_zero w (hdeg hcond) h0
  exact ⟨hcond.1.symm, by linarith, hcond.2⟩

/-- The steps of the filtration that contain the class of a cycle `z` lying in a piece of the
cube, one of whose coefficients, at the resolution `ε₀` and the set `I₀`, has a non-zero
constant coefficient: the class lies in the step `p` of the filtration in the bidegree `(i, j)`
exactly when `(i, j)` is the bidegree of the piece and `p` is at most the filtration degree of
the generator at `ε₀` and `I₀`. -/
theorem cycleClass_mem_filtration_iff (z : ↥(LinearMap.ker (dPlusPoly n w)))
    (ε₀ : Fin w.length → Bool) (I₀ : Finset (Mark w))
    (h0 : eval (diagonal w 0) ((z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε₀ I₀) ≠ 0)
    (i₀ j₀ : ℤ)
    (hz : (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈
      cubePiece n w i₀ j₀ (2 * (I₀.card : ℤ) - writhe w - m)) (i j p : ℤ) :
    cycleClass n w z ∈ filtration n w i j p ↔
      i = i₀ ∧ j = j₀ ∧ p ≤ 2 * (I₀.card : ℤ) - writhe w - m := by
  obtain ⟨hi₀, hj₀, -⟩ := degrees_of_mem_cubePiece n w _ ε₀ I₀ _ _ _ hz h0
  rw [mem_filtration_iff]
  constructor
  · rintro ⟨z', hz', hzc⟩
    have h1 := eval_diagonal_eq_of_cycleClass_eq n w 0 z' z hzc ε₀ I₀
    obtain ⟨hi, hj, hp⟩ := degrees_of_mem_cubePiece n w _ ε₀ I₀ _ _ _ hz' (h1 ▸ h0)
    exact ⟨hi.trans hi₀.symm, hj.trans hj₀.symm, hp⟩
  · rintro ⟨rfl, rfl, hp⟩
    exact ⟨z, cubePiece_antitone n w i j hp hz, rfl⟩

end Diagonal

section Bottom

open MvPolynomial

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The element of the cube of resolutions with the coefficient `f` at the resolution `ε₀` and
the empty set, and `0` elsewhere. -/
noncomputable def bottom (ε₀ : Fin w.length → Bool) (f : MvPolynomial (Mark w) ℚ) :
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  fun ε I => if ε = ε₀ ∧ I = ∅ then f else 0

/-- An element of exterior degree `0` is a cycle of `d₊`, which lowers the exterior degree. -/
theorem bottom_mem_ker (ε₀ : Fin w.length → Bool) (f : MvPolynomial (Mark w) ℚ) :
    bottom w ε₀ f ∈ LinearMap.ker (dPlusPoly n w) := by
  refine LinearMap.mem_ker.mpr ?_
  funext ε I
  change dPlus n w X (bottom w ε₀ f) ε I = 0
  rw [dPlus_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h : bottom w ε₀ f ε (insert r I) = 0 := if_neg fun h => Finset.insert_ne_empty r I h.2
  rw [h, mul_zero]

/-- The class in `H⁺` of the element with the coefficient `f` at the resolution `ε₀` and the
empty set. -/
noncomputable def bottomClass (ε₀ : Fin w.length → Bool) (f : MvPolynomial (Mark w) ℚ) :
    homologyPlus n w :=
  cycleClass n w ⟨bottom w ε₀ f, bottom_mem_ker n w ε₀ f⟩

/-- A class of exterior degree `0` whose polynomial does not vanish on the diagonal is not
zero. -/
theorem bottomClass_ne_zero (ε₀ : Fin w.length → Bool) (f : MvPolynomial (Mark w) ℚ)
    (c : Fin m → ℚ) (hf : eval (diagonal w c) f ≠ 0) : bottomClass n w ε₀ f ≠ 0 := by
  intro h
  have h1 := eval_diagonal_eq_of_cycleClass_eq n w c ⟨bottom w ε₀ f, bottom_mem_ker n w ε₀ f⟩ 0
    (h.trans (map_zero _).symm) ε₀ ∅
  have h2 : bottom w ε₀ f ε₀ ∅ = f := if_pos ⟨rfl, rfl⟩
  have h3 : ((0 : ↥(LinearMap.ker (dPlusPoly n w))) : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε₀ ∅
      = 0 := rfl
  rw [h3, map_zero] at h1
  exact hf (by rw [← h2]; exact h1)

/-- The generator of the cube at the resolution `ε₀` and the empty set lies in the piece of its
three degrees. -/
theorem bottom_one_mem_cubePiece (ε₀ : Fin w.length → Bool) :
    bottom w ε₀ 1 ∈ cubePiece n w (cubeDegree w ε₀ - m) (qShift w ε₀ ∅ + n * (writhe w + m))
      (2 * ((∅ : Finset (Mark w)).card : ℤ) - writhe w - m) := by
  have hval : bottom w ε₀ (1 : MvPolynomial (Mark w) ℚ) ε₀ ∅ = 1 := if_pos ⟨rfl, rfl⟩
  refine (mem_cubePiece_iff n w _ _ _ (bottom w ε₀ 1)).mpr fun ε I => ?_
  by_cases hεI : ε = ε₀ ∧ I = ∅
  · obtain ⟨rfl, rfl⟩ := hεI
    refine ⟨fun _ => ?_, fun hc => absurd ⟨?_, le_rfl⟩ hc⟩
    · rw [hval]
      refine MatrixFactorization.HasDegree.one.congr ?_
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
      ring
    · simp only [Finset.card_empty, Nat.cast_zero, add_zero]
  · have h0 : bottom w ε₀ (1 : MvPolynomial (Mark w) ℚ) ε I = 0 := if_neg hεI
    refine ⟨fun _ => ?_, fun _ => h0⟩
    rw [h0]
    exact MatrixFactorization.HasDegree.zero _

/-- The class of the generator of the cube at the resolution `ε₀` and the empty set lies in the
step `p` of the filtration in the bidegree `(i, j)` exactly when `i` is its homological degree
`cubeDegree w ε₀ - m`, `j` is its quantum degree, the `q`-exponent `qShift w ε₀ ∅` plus `n`
times the `a`-exponent `writhe w + m`, and `p` is at most minus its `a`-exponent. -/
theorem bottomClass_one_mem_filtration_iff (ε₀ : Fin w.length → Bool) (i j p : ℤ) :
    bottomClass n w ε₀ 1 ∈ filtration n w i j p ↔
      i = cubeDegree w ε₀ - m ∧ j = qShift w ε₀ ∅ + n * (writhe w + m) ∧ p ≤ -(writhe w + m) := by
  have h := cycleClass_mem_filtration_iff n w ⟨bottom w ε₀ 1, bottom_mem_ker n w ε₀ 1⟩ ε₀ ∅
    (by
      change eval (diagonal w 0) (bottom w ε₀ 1 ε₀ ∅) ≠ 0
      rw [show bottom w ε₀ (1 : MvPolynomial (Mark w) ℚ) ε₀ ∅ = 1 from if_pos ⟨rfl, rfl⟩, map_one]
      exact one_ne_zero)
    _ _ (bottom_one_mem_cubePiece n w ε₀) i j p
  rw [show 2 * ((∅ : Finset (Mark w)).card : ℤ) - writhe w - m = -(writhe w + m) by
    rw [Finset.card_empty, Nat.cast_zero]; ring] at h
  exact h

/-- The coefficient of `(d₋ + d_v) z` at a resolution and the empty set is that of `d_v z`:
the differential `d₋` raises the exterior degree. -/
theorem dTotalPoly_apply_empty (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (ε : Fin w.length → Bool) : dTotalPoly n w z ε ∅ = dVert w X z ε ∅ := by
  change dMinus n w X z ε ∅ + dVert w X z ε ∅ = _
  rw [dMinus_apply, Finset.sum_empty, zero_add]

/-- Every cycle that represents the image under the differential of the class of a cycle `z`
has, at each resolution and the empty set, the same values on the diagonal as `d_v z`. -/
theorem eval_diagonal_of_differential_eq (c : Fin m → ℚ) (z y : ↥(LinearMap.ker (dPlusPoly n w)))
    (h : differential n w (cycleClass n w z) = cycleClass n w y) (ε : Fin w.length → Bool) :
    eval (diagonal w c) ((y : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε ∅) =
      eval (diagonal w c) (dVert w X (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ε ∅) := by
  rw [differential_cycleClass_eq] at h
  rw [← dTotalPoly_apply_empty n w]
  exact (eval_diagonal_eq_of_cycleClass_eq n w c _ _ h ε ∅).symm

end Bottom

section OneLetter

open MvPolynomial

variable (n : ℕ)

/-- In `H⁺` of the closed braid of a generator on two strands, at the oriented resolution, the
variables of the marks below and above the crossing on the right act in the same way: the
oriented resolution joins these two marks. -/
theorem bottomClass_crossing_eq_zero :
    bottomClass n crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 1))) = 0 := by
  refine (cycleClass_eq_zero_iff n crossing _).mpr ?_
  have h := rowPair_snd_mul_mem_range n crossing (toLex (1, 1)) (bottom crossing (fun _ => false) 1)
    (bottom_mem_ker n crossing _ _)
  have h3 : (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
      (fun _ => false) (toLex (1, 1))).2 = X (toLex (1, 1)) - X (toLex (0, 1)) := by
    rw [show (toLex ((1 : Fin (crossing.length + 1)), (1 : Fin 2)) : Mark crossing) =
      toLex (Fin.succ (⟨0, by decide⟩ : Fin crossing.length), (1 : Fin 2)) from rfl,
      rowPair_succ]
    rfl
  have heq : bottom crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 1))) =
      fun ε I => (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) ε
        (toLex (1, 1))).2 * bottom crossing (fun _ => false) 1 ε I := by
    funext ε I
    by_cases hεI : ε = (fun _ => false) ∧ I = ∅
    · obtain ⟨rfl, rfl⟩ := hεI
      have h1 : bottom crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 1)))
          (fun _ => false) ∅ = X (toLex (1, 1)) - X (toLex (0, 1)) := if_pos ⟨rfl, rfl⟩
      have h2 : bottom crossing (fun _ => false) (1 : MvPolynomial (Mark crossing) ℚ)
          (fun _ => false) ∅ = 1 := if_pos ⟨rfl, rfl⟩
      rw [h1, h2, h3, mul_one]
    · have h1 : ∀ f, bottom crossing (fun _ => false) f ε I = 0 := fun f => if_neg hεI
      rw [h1, h1, mul_zero]
  change bottom crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 1))) ∈ _
  rw [heq]
  exact h

/-- In `H⁺` of the closed braid of a generator on two strands, at the oriented resolution, the
variable of the mark below the crossing on the right and that of the mark above it on the left
act differently: the oriented resolution does not join these two marks, and its closure
consists of two circles. -/
theorem bottomClass_crossing_ne_zero :
    bottomClass n crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 0))) ≠ 0 := by
  refine bottomClass_ne_zero n crossing _ _ (fun s => (s : ℚ)) ?_
  simp [diagonal]

/-- The differential of the complex of the closed braid of a generator sends the class of the
generator of the cube at the wide edge to a class whose coefficient at the oriented resolution
is `1`: every cycle that represents the image has the value `1` there, at the empty set, on the
diagonal. The map between the resolutions of a generator goes from the wide edge to the
oriented resolution, and it is the identity on the sets without the second mark. -/
theorem differential_bottomClass_crossing (c : Fin 2 → ℚ)
    (y : ↥(LinearMap.ker (dPlusPoly n crossing)))
    (h : differential n crossing (bottomClass n crossing (fun _ => true) 1) =
      cycleClass n crossing y) :
    eval (diagonal crossing c)
      ((y : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => false) ∅) = 1 := by
  rw [eval_diagonal_of_differential_eq n crossing c _ y h, dVert_apply]
  have hu : Function.update (fun _ : Fin crossing.length => false) ⟨0, by decide⟩
      (crossing.get ⟨0, by decide⟩).2 = fun _ => true := by decide
  have hw : wideBefore crossing (fun _ => false) ⟨0, by decide⟩ = 0 := by decide
  have hv : vertFactor crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
      ⟨0, by decide⟩ ∅ = 1 := if_neg (by decide)
  have hs : ∀ f : Fin crossing.length → MvPolynomial (Mark crossing) ℚ,
      ∑ j, f j = f ⟨0, by decide⟩ := fun f => Fin.sum_univ_one f
  rw [hs, if_pos (by decide)]
  change eval _ ((-1) ^ ((∅ : Finset (Mark crossing)).card +
    wideBefore crossing (fun _ => false) ⟨0, by decide⟩) * vertFactor crossing X ⟨0, by decide⟩ ∅ *
    bottom crossing (fun _ => true) 1 (Function.update (fun _ => false) ⟨0, by decide⟩
      (crossing.get ⟨0, by decide⟩).2) ∅) = 1
  rw [hu, hw, hv, show bottom crossing (fun _ => true) (1 : MvPolynomial (Mark crossing) ℚ)
    (fun _ => true) ∅ = 1 from if_pos ⟨rfl, rfl⟩]
  simp

/-- The differential of the complex of the closed braid of a generator does not vanish on the
class of the generator of the cube at the wide edge. -/
theorem differential_bottomClass_crossing_ne_zero :
    differential n crossing (bottomClass n crossing (fun _ => true) 1) ≠ 0 := by
  intro h
  have h1 := differential_bottomClass_crossing n 0 0 (h.trans (map_zero _).symm)
  have h2 : ((0 : ↥(LinearMap.ker (dPlusPoly n crossing))) :
      CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => false) ∅ = 0 := rfl
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

/-- The differential of the complex of the closed braid of the inverse of a generator sends the
class of the generator of the cube at the oriented resolution to a class whose coefficient at
the wide edge is `x₄ - x₂`, the variable of the mark above the crossing on the left minus that
of the mark below it on the right: every cycle that represents the image has there, at the
empty set, the value `c 0 - c 1` at the point of the diagonal with the values `c`. The map
between the resolutions of the inverse of a generator goes from the oriented resolution to the
wide edge, and it multiplies by `x₄ - x₂` on the sets without the second mark. -/
theorem differential_bottomClass_crossingInv (c : Fin 2 → ℚ)
    (y : ↥(LinearMap.ker (dPlusPoly n crossingInv)))
    (h : differential n crossingInv (bottomClass n crossingInv (fun _ => false) 1) =
      cycleClass n crossingInv y) :
    eval (diagonal crossingInv c)
      ((y : CubeSpace crossingInv (MvPolynomial (Mark crossingInv) ℚ)) (fun _ => true) ∅) =
      c 0 - c 1 := by
  rw [eval_diagonal_of_differential_eq n crossingInv c _ y h, dVert_apply]
  have hu : Function.update (fun _ : Fin crossingInv.length => true) ⟨0, by decide⟩
      (crossingInv.get ⟨0, by decide⟩).2 = fun _ => false := by decide
  have hw : wideBefore crossingInv (fun _ => true) ⟨0, by decide⟩ = 0 := by decide
  have hv : vertFactor crossingInv (X : Mark crossingInv → MvPolynomial (Mark crossingInv) ℚ)
      ⟨0, by decide⟩ ∅ = X (toLex (0, 0)) - X (toLex (1, 1)) := if_pos (by decide)
  have hs : ∀ f : Fin crossingInv.length → MvPolynomial (Mark crossingInv) ℚ,
      ∑ j, f j = f ⟨0, by decide⟩ := fun f => Fin.sum_univ_one f
  rw [hs, if_pos (by decide)]
  change eval _ ((-1) ^ ((∅ : Finset (Mark crossingInv)).card +
    wideBefore crossingInv (fun _ => true) ⟨0, by decide⟩) *
    vertFactor crossingInv X ⟨0, by decide⟩ ∅ *
    bottom crossingInv (fun _ => false) 1 (Function.update (fun _ => true) ⟨0, by decide⟩
      (crossingInv.get ⟨0, by decide⟩).2) ∅) = c 0 - c 1
  rw [hu, hw, hv, show bottom crossingInv (fun _ => false)
    (1 : MvPolynomial (Mark crossingInv) ℚ) (fun _ => false) ∅ = 1 from if_pos ⟨rfl, rfl⟩]
  simp [diagonal]

/-- The class of the generator of the cube at the oriented resolution of the closed braid of a
generator on two strands, of writhe `1`: it has homological degree `-2`, `a`-exponent `3` and
`q`-exponent `1`, so it lies in the step `p` of the filtration in the bidegree `(i, j)` exactly
when `i = -2`, `j = 3 n + 1` and `p ≤ -3`. -/
theorem bottomClass_crossing_mem_filtration_iff (i j p : ℤ) :
    bottomClass n crossing (fun _ => false) 1 ∈ filtration n crossing i j p ↔
      i = -2 ∧ j = 3 * n + 1 ∧ p ≤ -3 := by
  rw [bottomClass_one_mem_filtration_iff,
    show cubeDegree crossing (fun _ => false) = 0 by decide,
    show qShift crossing (fun _ => false) ∅ = 1 by decide, show writhe crossing = 1 by decide]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The class of the generator of the cube at the wide edge of the closed braid of a generator
on two strands lies in the step `p` of the filtration in the bidegree `(i, j)` exactly when
`i = -3`, `j = 3 n + 1` and `p ≤ -3`: the differential, which maps it to the oriented
resolution, raises the homological degree by one and preserves the two other degrees. -/
theorem bottomClass_crossing_wide_mem_filtration_iff (i j p : ℤ) :
    bottomClass n crossing (fun _ => true) 1 ∈ filtration n crossing i j p ↔
      i = -3 ∧ j = 3 * n + 1 ∧ p ≤ -3 := by
  rw [bottomClass_one_mem_filtration_iff,
    show cubeDegree crossing (fun _ => true) = -1 by decide,
    show qShift crossing (fun _ => true) ∅ = 1 by decide, show writhe crossing = 1 by decide]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The class of the generator of the cube at the oriented resolution of the closed braid of the
inverse of a generator on two strands, of writhe `-1`: it has homological degree `-2`,
`a`-exponent `1` and `q`-exponent `3`, so it lies in the step `p` of the filtration in the
bidegree `(i, j)` exactly when `i = -2`, `j = n + 3` and `p ≤ -1`. -/
theorem bottomClass_crossingInv_mem_filtration_iff (i j p : ℤ) :
    bottomClass n crossingInv (fun _ => false) 1 ∈ filtration n crossingInv i j p ↔
      i = -2 ∧ j = n + 3 ∧ p ≤ -1 := by
  rw [bottomClass_one_mem_filtration_iff,
    show cubeDegree crossingInv (fun _ => false) = 0 by decide,
    show qShift crossingInv (fun _ => false) ∅ = 3 by decide,
    show writhe crossingInv = -1 by decide]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

end OneLetter

/-! ### A non-zero homology class of the closed braid of a generator -/

section WedgeLinear

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CommRing A]

/-- Exterior multiplication is additive in the vector. -/
theorem wedge_add (a a' : ι → A) : wedge (a + a') = wedge a + wedge a' := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, wedge_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Exterior multiplication by a multiple of a vector. -/
theorem wedge_smul (c : A) (a : ι → A) : wedge (c • a) = c • wedge a := by
  refine LinearMap.ext fun z => funext fun I => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, wedge_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Exterior multiplication of integer vectors, in any commutative ring. -/
theorem wedge_intCast (a : ι → ℤ) (y : Finset ι → ℤ) (I : Finset ι) :
    wedge (fun r => ((a r : ℤ) : A)) (fun J => ((y J : ℤ) : A)) I = ((wedge a y I : ℤ) : A) := by
  simp only [wedge_apply, koszulSign]
  push_cast
  rfl

end WedgeLinear

section Top

open MvPolynomial

variable (n : ℕ)

/-- A sum over the four marks of the closed braid of one letter on two strands. -/
theorem sum_mark_crossing {A : Type*} [AddCommMonoid A] (F : Mark crossing → A) :
    ∑ r, F r = F (toLex (0, 0)) + F (toLex (0, 1)) + F (toLex (1, 0)) + F (toLex (1, 1)) := by
  rw [← Fintype.sum_equiv toLex (fun p => F (toLex p)) F fun _ => rfl, Fintype.sum_prod_type]
  have h2 : ∀ G : Fin (crossing.length + 1) → A, ∑ k, G k = G 0 + G 1 := fun G =>
    Fin.sum_univ_two G
  rw [h2, Fin.sum_univ_two, Fin.sum_univ_two]
  abel

/-- The second entries of the Koszul pairs of the oriented resolution of the closed braid of a
generator: `x - y` for the two closing arcs, and `x₁ + x₂ - x₃ - x₄` and `x₂ - x₃` for the
crossing. -/
theorem rowPair_crossing_oriented_snd :
    (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false)
        (toLex (0, 0))).2 = X (toLex (0, 0)) - X (toLex (1, 0)) ∧
      (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false)
        (toLex (0, 1))).2 = X (toLex (0, 1)) - X (toLex (1, 1)) ∧
      (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false)
        (toLex (1, 0))).2 =
          X (toLex (1, 0)) + X (toLex (1, 1)) - X (toLex (0, 1)) - X (toLex (0, 0)) ∧
      (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false)
        (toLex (1, 1))).2 = X (toLex (1, 1)) - X (toLex (0, 1)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The vector `e₁ + e₂ + e₃` on the marks of the closed braid of one letter, the marks being
numbered in their order: it is `1` at every mark but the one below the crossing on the right. -/
def xiVector : Mark crossing → ℤ :=
  fun r => if r = toLex (1, 1) then 0 else 1

/-- The vector `e₂ + e₄`: it is `1` at the two marks of the position on the right. -/
def etaVector : Mark crossing → ℤ :=
  fun r => if (ofLex r).2 = 1 then 1 else 0

/-- The integer coefficients of the exterior product `(e₁ + e₂ + e₃) ∧ (e₂ + e₄)`. -/
def topCoeff : Finset (Mark crossing) → ℤ :=
  wedge xiVector (wedge etaVector fun I => if I = ∅ then 1 else 0)

/-- The product `(e₁ + e₂ + e₃) ∧ (e₂ + e₄)` has exterior degree two. -/
theorem topCoeff_eq_zero (I : Finset (Mark crossing)) (hI : I.card ≠ 2) : topCoeff I = 0 := by
  revert I
  decide

/-- Over the polynomial ring the integers `topCoeff I` are the coefficients of the exterior
product of the two vectors and of the unit of the exterior algebra. -/
theorem topCoeff_cast :
    (fun I => ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ)) =
      wedge (fun r => ((xiVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
        (wedge (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
          fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ)) := by
  funext I
  rw [show (wedge (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
      fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ)) =
    fun J => ((wedge etaVector (fun I => if I = ∅ then 1 else 0) J : ℤ) :
      MvPolynomial (Mark crossing) ℚ) from funext fun J => wedge_intCast _ _ J, wedge_intCast]
  rfl

/-- The product `(e₁ + e₂ + e₃) ∧ (e₂ + e₄)` is a cycle of the contraction with the second
entries of the Koszul pairs of the oriented resolution: the entries at the marks `1`, `2`, `3`
add up to zero, and so do the entries at the marks `2` and `4`. -/
theorem contract_topCoeff :
    contract (fun r => (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
        (fun _ => false) r).2)
      (fun I => ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ)) = 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := rowPair_crossing_oriented_snd n
  have hcast := topCoeff_cast
  have hxi : ∑ r, ((xiVector r : ℤ) : MvPolynomial (Mark crossing) ℚ) *
      (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
        (fun _ => false) r).2 = 0 := by
    rw [sum_mark_crossing, b1, b2, b3, b4,
      show xiVector (toLex (0, 0)) = 1 by decide, show xiVector (toLex (0, 1)) = 1 by decide,
      show xiVector (toLex (1, 0)) = 1 by decide, show xiVector (toLex (1, 1)) = 0 by decide]
    push_cast
    ring
  have heta : ∑ r, ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ) *
      (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
        (fun _ => false) r).2 = 0 := by
    rw [sum_mark_crossing, b1, b2, b3, b4,
      show etaVector (toLex (0, 0)) = 0 by decide, show etaVector (toLex (0, 1)) = 1 by decide,
      show etaVector (toLex (1, 0)) = 0 by decide, show etaVector (toLex (1, 1)) = 1 by decide]
    push_cast
    ring
  have h0 : contract (fun r => (rowPair n crossing
      (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false) r).2)
      (fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ)) = 0 := by
    funext I
    rw [contract_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg (Finset.insert_ne_empty r I), Int.cast_zero, mul_zero]
  have h1 := LinearMap.congr_fun (contract_comp_wedge_add
    (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
    (fun r => (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
      (fun _ => false) r).2))
    (fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ))
  rw [heta, zero_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, h0, map_zero, add_zero] at h1
  have h2 := LinearMap.congr_fun (contract_comp_wedge_add
    (fun r => ((xiVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
    (fun r => (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
      (fun _ => false) r).2))
    (wedge (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
      fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ))
  rw [hxi, zero_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, h1, map_zero, add_zero] at h2
  rw [hcast]
  exact h2

/-- The element of the cube of resolutions of the closed braid of a generator whose coefficients
at the oriented resolution are those of `f (e₁ + e₂ + e₃) ∧ (e₂ + e₄)`, and which vanishes at
the wide edge. -/
noncomputable def top (f : MvPolynomial (Mark crossing) ℚ) :
    CubeSpace crossing (MvPolynomial (Mark crossing) ℚ) :=
  fun ε I => if ε = fun _ => false then f * ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ)
    else 0

/-- The elements `top f` are cycles of `d₊`. -/
theorem top_mem_ker (f : MvPolynomial (Mark crossing) ℚ) :
    top f ∈ LinearMap.ker (dPlusPoly n crossing) := by
  refine LinearMap.mem_ker.mpr ?_
  funext ε
  change contract (fun r => (rowPair n crossing
    (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) ε r).2) (top f ε) = 0
  by_cases hε : ε = fun _ => false
  · subst hε
    have h : top f (fun _ => false) =
        f • fun I => ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ) := by
      funext I
      exact if_pos rfl
    rw [h, map_smul, contract_topCoeff, smul_zero]
  · have h : top f ε = 0 := by
      funext I
      exact if_neg hε
    rw [h, map_zero]

/-- The class in `H⁺` of the cycle `top f`. -/
noncomputable def topClass (f : MvPolynomial (Mark crossing) ℚ) : homologyPlus n crossing :=
  cycleClass n crossing ⟨top f, top_mem_ker n f⟩

/-- The cycle `top f`, for `f` homogeneous of degree `2 e`, has homological degree `0`, quantum
degree `2 e + 1 - n` and filtration degree `1`. -/
theorem top_mem_cubePiece (f : MvPolynomial (Mark crossing) ℚ) (e : ℕ)
    (hf : MatrixFactorization.HasDegree f (2 * e)) :
    top f ∈ cubePiece n crossing 0 (2 * e + 1 - n) 1 := by
  have hq : ∀ I : Finset (Mark crossing), qShift crossing (fun _ => false) I = 1 := by decide
  refine (mem_cubePiece_iff n crossing _ _ _ _).mpr fun ε I => ?_
  by_cases hε : ε = fun _ => false
  · subst hε
    have hval : top f (fun _ => false) I =
        f * ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ) := if_pos rfl
    by_cases hI : I.card = 2
    · refine ⟨fun _ => ?_, fun hc => absurd ⟨?_, ?_⟩ hc⟩
      · rw [hval]
        refine (hf.mul (MatrixFactorization.HasDegree.intCast _)).congr ?_
        rw [hI, show writhe crossing = 1 by decide, hq I]
        push_cast
        ring
      · rw [hI, show cubeDegree crossing (fun _ => false) = 0 by decide]
        norm_num
      · rw [hI, show writhe crossing = 1 by decide]
        norm_num
    · have h0 : top f (fun _ => false) I = 0 := by
        rw [hval, topCoeff_eq_zero I hI, Int.cast_zero, mul_zero]
      refine ⟨fun _ => ?_, fun _ => h0⟩
      rw [h0]
      exact MatrixFactorization.HasDegree.zero _
  · have h0 : top f ε I = 0 := if_neg hε
    refine ⟨fun _ => ?_, fun _ => h0⟩
    rw [h0]
    exact MatrixFactorization.HasDegree.zero _

/-- The class of `(e₁ + e₂ + e₃) ∧ (e₂ + e₄)` at the oriented resolution of the closed braid
of a generator lies in the step `p` of the filtration in the bidegree `(i, j)` exactly when
`i = 0`, `j = 1 - n` and `p ≤ 1`: these are the three degrees of the class of `θ` in the complex
of the unknot without crossings, although the writhe is `1` here and `0` there. -/
theorem topClass_one_mem_filtration_iff (i j p : ℤ) :
    topClass n 1 ∈ filtration n crossing i j p ↔ i = 0 ∧ j = 1 - n ∧ p ≤ 1 := by
  have hp : 2 * (({toLex (1, 0), toLex (1, 1)} : Finset (Mark crossing)).card : ℤ) -
      writhe crossing - ((2 : ℕ) : ℤ) = 1 := by
    rw [show ({toLex (1, 0), toLex (1, 1)} : Finset (Mark crossing)).card = 2 by decide,
      show writhe crossing = 1 by decide]
    norm_num
  have hz := top_mem_cubePiece n 1 0 (MatrixFactorization.HasDegree.one.congr (by norm_num))
  have h := cycleClass_mem_filtration_iff n crossing ⟨top 1, top_mem_ker n 1⟩ (fun _ => false)
    {toLex (1, 0), toLex (1, 1)}
    (by
      change eval (diagonal crossing 0) (top 1 (fun _ => false) {toLex (1, 0), toLex (1, 1)}) ≠ 0
      rw [show top (1 : MvPolynomial (Mark crossing) ℚ) (fun _ => false)
        {toLex (1, 0), toLex (1, 1)} = 1 * ((topCoeff {toLex (1, 0), toLex (1, 1)} : ℤ) :
          MvPolynomial (Mark crossing) ℚ) from if_pos rfl,
        show topCoeff {toLex (1, 0), toLex (1, 1)} = 1 from by decide, Int.cast_one, mul_one,
        map_one]
      exact one_ne_zero)
    0 (1 - n) (by rw [hp]; simpa using hz) i j p
  rw [hp] at h
  exact h

/-- A polynomial that vanishes when the variable `s` is replaced by the variable `r` is a
multiple of `X r - X s`. -/
theorem exists_eq_mul_sub_of_aeval_eq_zero {σ : Type*} [DecidableEq σ] (r s : σ)
    (f : MvPolynomial σ ℚ)
    (hf : aeval (fun t => if t = s then (X r : MvPolynomial σ ℚ) else X t) f = 0) :
    ∃ g, f = g * (X r - X s) := by
  have key : ∀ f : MvPolynomial σ ℚ, ∃ g,
      f - aeval (fun t => if t = s then (X r : MvPolynomial σ ℚ) else X t) f =
        g * (X r - X s) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, by rw [aeval_C, zero_mul]; exact sub_self _⟩
    | add p q hp hq =>
      obtain ⟨g₁, h₁⟩ := hp
      obtain ⟨g₂, h₂⟩ := hq
      exact ⟨g₁ + g₂, by rw [map_add, add_mul, ← h₁, ← h₂]; ring⟩
    | mul_X p t hp =>
      obtain ⟨g, hg⟩ := hp
      rw [map_mul, aeval_X]
      by_cases ht : t = s
      · subst ht
        rw [if_pos rfl]
        exact ⟨g * X t - aeval (fun u => if u = t then (X r : MvPolynomial σ ℚ) else X u) p,
          by linear_combination X t * hg⟩
      · rw [if_neg ht]
        exact ⟨g * X t, by linear_combination X t * hg⟩
  obtain ⟨g, hg⟩ := key f
  exact ⟨g, by rw [← hg, hf, sub_zero]⟩

/-- The first entries of the Koszul pairs of the oriented resolution of the closed braid of a
generator: those at the marks `2`, `3`, `4` combine to a multiple `g (x₁ - x₃)` of the second
entry at the mark `1`, and those at the marks `1`, `3` to `-g (x₂ - x₄)`, because the potential
of the closed braid vanishes. -/
theorem exists_factor_rowPair_crossing_oriented_fst :
    ∃ g : MvPolynomial (Mark crossing) ℚ,
      (rowPair n crossing X (fun _ => false) (toLex (0, 1))).1 -
          (rowPair n crossing X (fun _ => false) (toLex (1, 0))).1 -
          (rowPair n crossing X (fun _ => false) (toLex (1, 1))).1 =
        g * (X (toLex (0, 0)) - X (toLex (1, 0))) ∧
      (rowPair n crossing X (fun _ => false) (toLex (0, 0))).1 -
          (rowPair n crossing X (fun _ => false) (toLex (1, 0))).1 =
        -(g * (X (toLex (0, 1)) - X (toLex (1, 1)))) := by
  obtain ⟨b1, b2, b3, b4⟩ := rowPair_crossing_oriented_snd n
  have hsum := sum_rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
    (fun _ => false)
  rw [sum_mark_crossing, b1, b2, b3, b4] at hsum
  generalize (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
    (fun _ => false) (toLex (0, 0))).1 = a1 at hsum ⊢
  generalize (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
    (fun _ => false) (toLex (0, 1))).1 = a2 at hsum ⊢
  generalize (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
    (fun _ => false) (toLex (1, 0))).1 = a3 at hsum ⊢
  generalize (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
    (fun _ => false) (toLex (1, 1))).1 = a4 at hsum ⊢
  have hrel : (a1 - a3) * (X (toLex (0, 0)) - X (toLex (1, 0))) +
      (a2 - a3 - a4) * (X (toLex (0, 1)) - X (toLex (1, 1))) = 0 := by
    linear_combination hsum
  have hne1 : (X (toLex (0, 0)) - X (toLex (1, 0)) : MvPolynomial (Mark crossing) ℚ) ≠ 0 :=
    sub_ne_zero.mpr fun h => absurd (X_injective h) (by decide)
  have hne2 : (X (toLex (0, 1)) - X (toLex (1, 1)) : MvPolynomial (Mark crossing) ℚ) ≠ 0 :=
    sub_ne_zero.mpr fun h => absurd (X_injective h) (by decide)
  have hσ := congrArg (aeval (fun t : Mark crossing => if t = toLex (1, 0) then
    (X (toLex (0, 0)) : MvPolynomial (Mark crossing) ℚ) else X t)) hrel
  have h1 : aeval (fun t : Mark crossing => if t = toLex (1, 0) then
      (X (toLex (0, 0)) : MvPolynomial (Mark crossing) ℚ) else X t)
      (X (toLex (0, 0)) - X (toLex (1, 0)) : MvPolynomial (Mark crossing) ℚ) = 0 := by
    rw [map_sub, aeval_X, aeval_X, if_neg (by decide), if_pos rfl, sub_self]
  have h2 : aeval (fun t : Mark crossing => if t = toLex (1, 0) then
      (X (toLex (0, 0)) : MvPolynomial (Mark crossing) ℚ) else X t)
      (X (toLex (0, 1)) - X (toLex (1, 1)) : MvPolynomial (Mark crossing) ℚ) =
        X (toLex (0, 1)) - X (toLex (1, 1)) := by
    rw [map_sub, aeval_X, aeval_X, if_neg (by decide), if_neg (by decide)]
  rw [map_add, map_mul, map_mul, h1, h2, mul_zero, zero_add, map_zero] at hσ
  obtain ⟨g, hg⟩ := exists_eq_mul_sub_of_aeval_eq_zero (toLex (0, 0)) (toLex (1, 0)) (a2 - a3 - a4)
    ((mul_eq_zero.mp hσ).resolve_right hne2)
  refine ⟨g, hg, mul_right_cancel₀ hne1 ?_⟩
  rw [hg] at hrel
  linear_combination hrel

/-- Exterior multiplication by the first entries of the Koszul pairs of the oriented resolution
maps the product `(e₁ + e₂ + e₃) ∧ (e₂ + e₄)` to a boundary of the contraction with the second
entries: to the contraction of `g e₁ ∧ e₂ ∧ (e₁ + e₂ + e₃) ∧ (e₂ + e₄)`. -/
theorem exists_contract_eq_wedge_topCoeff :
    ∃ V : Finset (Mark crossing) → MvPolynomial (Mark crossing) ℚ,
      contract (fun r => (rowPair n crossing
          (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false) r).2) V =
        wedge (fun r => (rowPair n crossing
          (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false) r).1)
          (fun I => ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ)) := by
  obtain ⟨g, hg2, hg1⟩ := exists_factor_rowPair_crossing_oriented_fst n
  obtain ⟨b1, b2, -, -⟩ := rowPair_crossing_oriented_snd n
  have hT := contract_topCoeff n
  have hcast := topCoeff_cast
  generalize (fun I => ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ)) = T at hT hcast ⊢
  generalize hβ : (fun r => (rowPair n crossing
    (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false) r).2) = β at hT ⊢
  generalize hα : (fun r => (rowPair n crossing
    (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (fun _ => false) r).1) = α
  have hb1 : β (toLex (0, 0)) = X (toLex (0, 0)) - X (toLex (1, 0)) := by rw [← hβ]; exact b1
  have hb2 : β (toLex (0, 1)) = X (toLex (0, 1)) - X (toLex (1, 1)) := by rw [← hβ]; exact b2
  have ha2 : α (toLex (0, 1)) - α (toLex (1, 0)) - α (toLex (1, 1)) =
      g * β (toLex (0, 0)) := by rw [← hα, hb1]; exact hg2
  have ha1 : α (toLex (0, 0)) - α (toLex (1, 0)) = -(g * β (toLex (0, 1))) := by
    rw [← hα, hb2]; exact hg1
  -- contraction of a product with a basis vector
  have hc : ∀ (r₀ : Mark crossing) (Y : Finset (Mark crossing) → MvPolynomial (Mark crossing) ℚ),
      contract β (wedge (Pi.single r₀ 1) Y) =
        β r₀ • Y - wedge (Pi.single r₀ 1) (contract β Y) := by
    intro r₀ Y
    have h := LinearMap.congr_fun (contract_comp_wedge_add
      (Pi.single r₀ (1 : MvPolynomial (Mark crossing) ℚ)) β) Y
    have hsum : (∑ s, (Pi.single r₀ (1 : MvPolynomial (Mark crossing) ℚ) :
        Mark crossing → _) s * β s) = β r₀ := by
      simp [Pi.single_apply]
    rw [hsum] at h
    exact eq_sub_of_add_eq h
  have hV : contract β (wedge (Pi.single (toLex (0, 0)) 1) (wedge (Pi.single (toLex (0, 1)) 1) T))
      = β (toLex (0, 0)) • wedge (Pi.single (toLex (0, 1)) 1) T -
        β (toLex (0, 1)) • wedge (Pi.single (toLex (0, 0)) 1) T := by
    rw [hc, hc, hT, map_zero, sub_zero, map_smul]
  have hxi : wedge (fun r => ((xiVector r : ℤ) : MvPolynomial (Mark crossing) ℚ)) T = 0 := by
    rw [hcast]
    exact LinearMap.congr_fun (wedge_comp_wedge _) _
  have heta : wedge (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ)) T = 0 := by
    rw [hcast]
    have h := LinearMap.congr_fun (wedge_comp_wedge_add
      (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
      (fun r => ((xiVector r : ℤ) : MvPolynomial (Mark crossing) ℚ)))
      (wedge (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ))
        fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ))
    have h' := LinearMap.congr_fun (wedge_comp_wedge
      (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ)))
      (fun I => (((if I = ∅ then 1 else 0 : ℤ) : ℤ) : MvPolynomial (Mark crossing) ℚ))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h h'
    rw [h', map_zero, add_zero] at h
    exact h
  have hvec : α = (α (toLex (0, 0)) - α (toLex (1, 0))) • Pi.single (toLex (0, 0)) 1 +
      (α (toLex (0, 1)) - α (toLex (1, 0)) - α (toLex (1, 1))) • Pi.single (toLex (0, 1)) 1 +
      α (toLex (1, 0)) • (fun r => ((xiVector r : ℤ) : MvPolynomial (Mark crossing) ℚ)) +
      α (toLex (1, 1)) • (fun r => ((etaVector r : ℤ) : MvPolynomial (Mark crossing) ℚ)) := by
    have hall : ∀ r : Mark crossing, r = toLex (0, 0) ∨ r = toLex (0, 1) ∨ r = toLex (1, 0) ∨
        r = toLex (1, 1) := by decide
    funext r
    rcases hall r with rfl | rfl | rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (toLex (0, 0) : Mark crossing) ≠ toLex (0, 1) by decide),
        show xiVector (toLex (0, 0)) = 1 by decide, show etaVector (toLex (0, 0)) = 0 by decide,
        Int.cast_one, Int.cast_zero]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (toLex (0, 1) : Mark crossing) ≠ toLex (0, 0) by decide),
        show xiVector (toLex (0, 1)) = 1 by decide, show etaVector (toLex (0, 1)) = 1 by decide,
        Int.cast_one]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (show (toLex (1, 0) : Mark crossing) ≠ toLex (0, 0) by decide),
        Pi.single_eq_of_ne (show (toLex (1, 0) : Mark crossing) ≠ toLex (0, 1) by decide),
        show xiVector (toLex (1, 0)) = 1 by decide, show etaVector (toLex (1, 0)) = 0 by decide,
        Int.cast_one, Int.cast_zero]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (show (toLex (1, 1) : Mark crossing) ≠ toLex (0, 0) by decide),
        Pi.single_eq_of_ne (show (toLex (1, 1) : Mark crossing) ≠ toLex (0, 1) by decide),
        show xiVector (toLex (1, 1)) = 0 by decide, show etaVector (toLex (1, 1)) = 1 by decide,
        Int.cast_one, Int.cast_zero]
      ring
  refine ⟨g • wedge (Pi.single (toLex (0, 0)) 1) (wedge (Pi.single (toLex (0, 1)) 1) T), ?_⟩
  rw [map_smul, hV]
  conv_rhs => rw [hvec]
  rw [wedge_add, wedge_add, wedge_add, wedge_smul, wedge_smul, wedge_smul, wedge_smul,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hxi, heta, smul_zero,
    smul_zero, add_zero, add_zero, ha1, ha2]
  module

/-- The differential of the complex of the closed braid of a generator vanishes on the classes
of the cycles `top f`. -/
theorem differential_topClass (f : MvPolynomial (Mark crossing) ℚ) :
    differential n crossing (topClass n f) = 0 := by
  obtain ⟨V, hV⟩ := exists_contract_eq_wedge_topCoeff n
  have hlet : ∀ j : Fin crossing.length, (crossing.get j).2 = true := by decide
  rw [topClass, differential_cycleClass_eq]
  refine (cycleClass_eq_zero_iff n crossing _).mpr
    ⟨fun ε I => if ε = fun _ => false then f * V I else 0, ?_⟩
  funext ε
  change contract (fun r => (rowPair n crossing
      (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) ε r).2)
      (fun I => if ε = fun _ => false then f * V I else 0) =
    wedge (fun r => (rowPair n crossing
      (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) ε r).1) (top f ε) +
    dVert crossing X (top f) ε
  have hvert : dVert crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ) (top f) ε =
      0 := by
    funext I
    rw [dVert_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hne : Function.update ε j (crossing.get j).2 ≠ fun _ => false := fun h' => by
        have h'' := congrFun h' j
        rw [Function.update_self, hlet j] at h''
        exact Bool.noConfusion h''
      rw [show top f (Function.update ε j (crossing.get j).2) I = 0 from if_neg hne, mul_zero]
    · rfl
  rw [hvert, add_zero]
  by_cases hε : ε = fun _ => false
  · subst hε
    have h1 : (fun I => if (fun _ : Fin crossing.length => false) = fun _ => false then f * V I
        else 0) = f • V := by
      funext I
      exact if_pos rfl
    have h2 : top f (fun _ => false) =
        f • fun I => ((topCoeff I : ℤ) : MvPolynomial (Mark crossing) ℚ) := by
      funext I
      exact if_pos rfl
    rw [h1, h2, map_smul, map_smul, hV]
  · have h1 : (fun I => if ε = fun _ => false then f * V I else 0) =
        (0 : Finset (Mark crossing) → MvPolynomial (Mark crossing) ℚ) := by
      funext I
      exact if_neg hε
    have h2 : top f ε = 0 := by
      funext I
      exact if_neg hε
    rw [h1, h2, map_zero, map_zero]

/-- A polynomial homogeneous of negative degree vanishes. -/
theorem eq_zero_of_hasDegree_of_neg {f : MvPolynomial (Mark crossing) ℚ} {k : ℤ}
    (hf : MatrixFactorization.HasDegree f k) (hk : k < 0) : f = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h1 := hf hd
  have h2 : (0 : ℤ) ≤ Finsupp.weight (fun _ : Mark crossing => (2 : ℤ)) d := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun i _ => nsmul_nonneg (by norm_num) _
  omega

/-- For `e < n` the class of `x^e (e₁ + e₂ + e₃) ∧ (e₂ + e₄)`, with `x` the variable of the mark
above the crossing on the left, is not the image under the differential of a class of the
bidegree `(-1, 2 e + 1 - n)`: the cycles of that bidegree vanish at the oriented resolution in
exterior degree one, and the map from the wide edge multiplies by `x₄ - x₂`, which vanishes
where all the marks are equal. -/
theorem topClass_not_mem_map_differential (e : ℕ) (he : e < n) :
    topClass n (X (toLex (0, 0)) ^ e) ∉
      (⨆ p : ℤ, filtration n crossing (-1) (2 * e + 1 - n) p).map (differential n crossing) := by
  rintro ⟨u, hu, hdu⟩
  have hdir : Directed (· ≤ ·) fun p : ℤ => filtration n crossing (-1) (2 * e + 1 - n) p :=
    fun p q => ⟨min p q, filtration_antitone n crossing _ _ (min_le_left p q),
      filtration_antitone n crossing _ _ (min_le_right p q)⟩
  obtain ⟨p, hp⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hu
  obtain ⟨y, hy, rfl⟩ := (mem_filtration_iff n crossing _ _ _ _).mp hp
  rw [differential_cycleClass_eq] at hdu
  have h1 := eval_diagonal_eq_of_cycleClass_eq n crossing (fun _ => 1) _
    ⟨top (X (toLex (0, 0)) ^ e), top_mem_ker n _⟩ hdu (fun _ => false)
    {toLex (1, 0), toLex (1, 1)}
  change eval (diagonal crossing fun _ => 1) (dMinus n crossing X
      (y : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => false)
        {toLex (1, 0), toLex (1, 1)} +
      dVert crossing X (y : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ))
        (fun _ => false) {toLex (1, 0), toLex (1, 1)}) =
    eval (diagonal crossing fun _ => 1) (top (X (toLex (0, 0)) ^ e) (fun _ => false)
      {toLex (1, 0), toLex (1, 1)}) at h1
  -- the right-hand side is `1`
  rw [show top (X (toLex (0, 0)) ^ e : MvPolynomial (Mark crossing) ℚ) (fun _ => false)
      {toLex (1, 0), toLex (1, 1)} = X (toLex (0, 0)) ^ e *
        ((topCoeff {toLex (1, 0), toLex (1, 1)} : ℤ) : MvPolynomial (Mark crossing) ℚ) from
      if_pos rfl, show topCoeff {toLex (1, 0), toLex (1, 1)} = 1 from by decide, Int.cast_one,
    mul_one, map_pow, eval_X,
    show diagonal crossing (fun _ => (1 : ℚ)) (toLex (0, 0)) = 1 from rfl, one_pow] at h1
  -- the coefficients of `y` at the oriented resolution in exterior degree one vanish
  have hy1 : ∀ J : Finset (Mark crossing), J.card = 1 →
      (y : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => false) J = 0 := by
    intro J hJ
    obtain ⟨hdeg, hzero⟩ := (mem_cubePiece_iff n crossing _ _ _ _).mp hy (fun _ => false) J
    by_cases hc : cubeDegree crossing (fun _ => false) + (J.card : ℤ) - (2 : ℕ) = -1 ∧
        p ≤ 2 * (J.card : ℤ) - writhe crossing - (2 : ℕ)
    · refine eq_zero_of_hasDegree_of_neg (hdeg hc) ?_
      rw [hJ, show writhe crossing = 1 by decide,
        show ∀ J : Finset (Mark crossing), qShift crossing (fun _ => false) J = 1 by decide]
      push_cast
      have : (e : ℤ) < n := by exact_mod_cast he
      linarith
    · exact hzero hc
  rw [dMinus_apply, dVert_apply] at h1
  have hs : ∀ F : Fin crossing.length → MvPolynomial (Mark crossing) ℚ,
      ∑ j, F j = F ⟨0, by decide⟩ := fun F => Fin.sum_univ_one F
  rw [hs, if_pos (by decide), Finset.sum_eq_zero (fun r hr => by
    rw [hy1 _ (by
      rw [Finset.card_erase_of_mem hr]
      rfl), mul_zero]), zero_add] at h1
  have hv : vertFactor crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
      ⟨0, by decide⟩ {toLex (1, 0), toLex (1, 1)} = X (toLex (0, 0)) - X (toLex (1, 1)) :=
    if_pos (by decide)
  rw [hv, map_mul, map_mul, map_sub, eval_X, eval_X] at h1
  have hd : diagonal crossing (fun _ => (1 : ℚ)) (toLex (0, 0)) -
      diagonal crossing (fun _ => (1 : ℚ)) (toLex (1, 1)) = 0 := sub_self _
  rw [hd, mul_zero, zero_mul] at h1
  exact zero_ne_one h1

/-- The homology of the complex of the closed braid of a generator on two strands, an unknot
with one crossing, does not vanish in the bidegrees `(0, 2 e + 1 - n)` with `e < n`, those in
which the homology of the unknot without crossings is `ℚ`: the class of
`x^e (e₁ + e₂ + e₃) ∧ (e₂ + e₄)` at the oriented resolution is a cycle of the differential and
not a boundary. -/
theorem nontrivial_homology_crossing (e : ℕ) (he : e < n) :
    Nontrivial (homology n crossing 0 (2 * e + 1 - n)) := by
  have hf : MatrixFactorization.HasDegree
      (X (toLex (0, 0)) ^ e : MvPolynomial (Mark crossing) ℚ) (2 * e) :=
    ((MatrixFactorization.HasDegree.X _).pow e).congr (by ring)
  have hmem : topClass n (X (toLex (0, 0)) ^ e) ∈
      (⨆ p : ℤ, filtration n crossing 0 (2 * e + 1 - n) p) ⊓
        LinearMap.ker (differential n crossing) :=
    ⟨Submodule.mem_iSup_of_mem 1 ((mem_filtration_iff n crossing _ _ _ _).mpr
      ⟨⟨top (X (toLex (0, 0)) ^ e), top_mem_ker n _⟩, top_mem_cubePiece n _ e hf, rfl⟩),
      LinearMap.mem_ker.mpr (differential_topClass n _)⟩
  refine ⟨⟨Submodule.Quotient.mk ⟨_, hmem⟩, 0, fun h => ?_⟩⟩
  have h0 := (Submodule.Quotient.mk_eq_zero _).mp h
  have h1 : topClass n (X (toLex (0, 0)) ^ e) ∈
      (⨆ p : ℤ, filtration n crossing (0 - 1) (2 * e + 1 - n) p).map
        (differential n crossing) := h0
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at h1
  exact topClass_not_mem_map_differential n e he h1

end Top

/-! ### A class of exterior degree one at the wide edge -/

section WideSecond

open MvPolynomial

variable (n : ℕ)

/-- The element `(x₄ - x₂) e₂ + e₄` of exterior degree one at the wide edge of the closed braid
of a generator, where `e₄` belongs to the second mark of the crossing, `e₂` to the mark above it
and `x₄` to the first mark: its coefficient is `1` at the set of the second mark, `x₄ - x₂` at
the set of the mark above it, and `0` elsewhere. -/
noncomputable def wideSecond : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ) :=
  fun ε I => if ε = fun _ => true then
      if I = {toLex (1, 1)} then 1
      else if I = {toLex (0, 1)} then X (toLex (0, 0)) - X (toLex (1, 1)) else 0
    else 0

/-- The element `(x₄ - x₂) e₂ + e₄` at the wide edge is a cycle of `d₊`: the second entry of the
second pair of the wide edge is `x₄ - x₂` times that of the closing arc on the right, up to
sign. -/
theorem wideSecond_mem_ker : wideSecond ∈ LinearMap.ker (dPlusPoly n crossing) := by
  refine LinearMap.mem_ker.mpr ?_
  funext ε I
  change dPlus n crossing X wideSecond ε I = 0
  rw [dPlus_apply]
  by_cases hε : ε = fun _ => true
  · subst hε
    by_cases hI : I = ∅
    · subst hI
      rw [Finset.compl_empty, sum_mark_crossing]
      have x00 : wideSecond (fun _ => true) (insert (toLex (0, 0)) ∅) = 0 := rfl
      have x01 : wideSecond (fun _ => true) (insert (toLex (0, 1)) ∅) =
          X (toLex (0, 0)) - X (toLex (1, 1)) := rfl
      have x10 : wideSecond (fun _ => true) (insert (toLex (1, 0)) ∅) = 0 := rfl
      have x11 : wideSecond (fun _ => true) (insert (toLex (1, 1)) ∅) = 1 := rfl
      have b01 : (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
          (fun _ => true) (toLex (0, 1))).2 = X (toLex (0, 1)) - X (toLex (1, 1)) := rfl
      have b11 : (rowPair n crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
          (fun _ => true) (toLex (1, 1))).2 =
            (X (toLex (0, 0)) - X (toLex (1, 1))) * (X (toLex (1, 1)) - X (toLex (0, 1))) := rfl
      have hk : ∀ r : Mark crossing, koszulSign r (∅ : Finset (Mark crossing)) =
          (1 : MvPolynomial (Mark crossing) ℚ) := fun r => by
        unfold koszulSign
        rw [Finset.filter_empty, Finset.card_empty, pow_zero]
      rw [x00, x01, x10, x11, b01, b11, hk, hk, hk, hk]
      ring
    · refine Finset.sum_eq_zero fun u hu => ?_
      have hc : 2 ≤ (insert u I).card := by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hu)]
        have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI)
        omega
      have h0 : wideSecond (fun _ => true) (insert u I) = 0 := by
        unfold wideSecond
        rw [if_pos rfl, if_neg, if_neg]
        · intro h
          rw [h, Finset.card_singleton] at hc
          omega
        · intro h
          rw [h, Finset.card_singleton] at hc
          omega
      rw [h0, mul_zero]
  · refine Finset.sum_eq_zero fun u _ => ?_
    rw [show wideSecond ε (insert u I) = 0 from if_neg hε, mul_zero]

/-- The class in `H⁺` of the element `(x₄ - x₂) e₂ + e₄` at the wide edge. -/
noncomputable def wideSecondClass : homologyPlus n crossing :=
  cycleClass n crossing ⟨wideSecond, wideSecond_mem_ker n⟩

/-- The element `(x₄ - x₂) e₂ + e₄` at the wide edge lies in the piece of homological degree
`-2`, quantum degree `n + 3` and filtration degree at least `-1`: both its coefficients have
exterior degree one, hence `a`-exponent `1`, and `q`-exponent `3`, the wide edge adding `2` to
the `q`-exponent of the generator at the set of its second mark. -/
theorem wideSecond_mem_cubePiece :
    wideSecond ∈ cubePiece n crossing (-2) (n + 3)
      (2 * (({toLex (1, 1)} : Finset (Mark crossing)).card : ℤ) - writhe crossing - (2 : ℕ)) := by
  have hw : writhe crossing = 1 := by decide
  have hd : cubeDegree crossing (fun _ => true) = -1 := by decide
  have hq1 : qShift crossing (fun _ => true) {toLex (1, 1)} = 3 := by decide
  have hq0 : qShift crossing (fun _ => true) {toLex (0, 1)} = 1 := by decide
  refine (mem_cubePiece_iff n crossing _ _ _ wideSecond).mpr fun ε I => ?_
  by_cases hε : ε = fun _ => true
  · subst hε
    by_cases h1 : I = {toLex (1, 1)}
    · subst h1
      refine ⟨fun _ => ?_, fun hc => absurd ⟨?_, le_rfl⟩ hc⟩
      · rw [show wideSecond (fun _ => true) {toLex (1, 1)} = 1 from rfl]
        refine MatrixFactorization.HasDegree.one.congr ?_
        rw [hq1, hw, Finset.card_singleton]
        push_cast
        ring
      · rw [hd, Finset.card_singleton]
        norm_num
    · by_cases h2 : I = {toLex (0, 1)}
      · subst h2
        refine ⟨fun _ => ?_, fun hc => absurd ⟨?_, ?_⟩ hc⟩
        · rw [show wideSecond (fun _ => true) {toLex (0, 1)} =
            X (toLex (0, 0)) - X (toLex (1, 1)) from rfl]
          refine ((MatrixFactorization.HasDegree.X _).sub
            (MatrixFactorization.HasDegree.X _)).congr ?_
          rw [hq0, hw, Finset.card_singleton]
          push_cast
          ring
        · rw [hd, Finset.card_singleton]
          norm_num
        · rw [Finset.card_singleton, Finset.card_singleton]
      · have h0 : wideSecond (fun _ => true) I = 0 := by
          unfold wideSecond
          rw [if_pos rfl, if_neg h1, if_neg h2]
        refine ⟨fun _ => ?_, fun _ => h0⟩
        rw [h0]
        exact MatrixFactorization.HasDegree.zero _
  · have h0 : wideSecond ε I = 0 := if_neg hε
    refine ⟨fun _ => ?_, fun _ => h0⟩
    rw [h0]
    exact MatrixFactorization.HasDegree.zero _

/-- The class of `(x₄ - x₂) e₂ + e₄` at the wide edge of the closed braid of a generator on two
strands lies in the step `p` of the filtration in the bidegree `(i, j)` exactly when `i = -2`,
`j = n + 3` and `p ≤ -1`: at the set of the second mark of a wide edge the generator of the
cube has the `q`-exponent `3`, two more than at the sets of one other mark, which is the degree
of the factor `x₄ - x₂`. -/
theorem wideSecondClass_mem_filtration_iff (i j p : ℤ) :
    wideSecondClass n ∈ filtration n crossing i j p ↔ i = -2 ∧ j = n + 3 ∧ p ≤ -1 := by
  have h := cycleClass_mem_filtration_iff n crossing ⟨wideSecond, wideSecond_mem_ker n⟩
    (fun _ => true) {toLex (1, 1)}
    (by
      change eval (diagonal crossing 0) (wideSecond (fun _ => true) {toLex (1, 1)}) ≠ 0
      rw [show wideSecond (fun _ => true) {toLex (1, 1)} = 1 from rfl, map_one]
      exact one_ne_zero)
    _ _ (wideSecond_mem_cubePiece n) i j p
  rw [show 2 * (({toLex (1, 1)} : Finset (Mark crossing)).card : ℤ) - writhe crossing - (2 : ℕ) =
    -1 by rw [Finset.card_singleton, show writhe crossing = 1 by decide]; norm_num] at h
  exact h

/-- The coefficients of `(d₋ + d_v) ((x₄ - x₂) e₂ + e₄)` at the oriented resolution and the two
sets of one mark on the right are both `-(x₄ - x₂)`: the map between the resolutions multiplies
by `x₄ - x₂` the coefficient at the set of the second mark only, and carries the sign
`(-1)^|I|`. -/
theorem dTotalPoly_wideSecond (I : Finset (Mark crossing))
    (hI : I = {toLex (0, 1)} ∨ I = {toLex (1, 1)}) :
    dTotalPoly n crossing wideSecond (fun _ => false) I =
      -(X (toLex (0, 0)) - X (toLex (1, 1))) := by
  change dMinus n crossing X wideSecond (fun _ => false) I +
    dVert crossing X wideSecond (fun _ => false) I = _
  have h1 : dMinus n crossing X wideSecond (fun _ => false) I = 0 := by
    rw [dMinus_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [show wideSecond (fun _ => false) (I.erase r) = 0 from
      if_neg fun h => absurd (congrFun h ⟨0, by decide⟩) (by decide), mul_zero]
  have hu : Function.update (fun _ : Fin crossing.length => false) ⟨0, by decide⟩
      (crossing.get ⟨0, by decide⟩).2 = fun _ => true := by decide
  have hw : wideBefore crossing (fun _ => false) ⟨0, by decide⟩ = 0 := by decide
  have hs : ∀ f : Fin crossing.length → MvPolynomial (Mark crossing) ℚ,
      ∑ j, f j = f ⟨0, by decide⟩ := fun f => Fin.sum_univ_one f
  have h2 : dVert crossing X wideSecond (fun _ => false) I =
      -(X (toLex (0, 0)) - X (toLex (1, 1))) := by
    rw [dVert_apply, hs, if_pos (by decide), hu, hw]
    rcases hI with rfl | rfl
    · rw [show vertFactor crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
          ⟨0, by decide⟩ {toLex (0, 1)} = 1 from if_neg (by decide),
        show wideSecond (fun _ => true) {toLex (0, 1)} =
          X (toLex (0, 0)) - X (toLex (1, 1)) from rfl, Finset.card_singleton]
      ring
    · rw [show vertFactor crossing (X : Mark crossing → MvPolynomial (Mark crossing) ℚ)
          ⟨0, by decide⟩ {toLex (1, 1)} = X (toLex (0, 0)) - X (toLex (1, 1)) from
            if_pos (by decide),
        show wideSecond (fun _ => true) {toLex (1, 1)} = 1 from rfl, Finset.card_singleton]
      ring
  rw [h1, h2, zero_add]

/-- The differential of the complex of the closed braid of a generator sends the class of
`(x₄ - x₂) e₂ + e₄` at the wide edge to the class of `-(x₄ - x₂) (e₂ + e₄)` at the oriented
resolution: every cycle that represents the image has, at the oriented resolution and at each
of the two sets of one mark on the right, the value `c 1 - c 0` on the diagonal. The map
between the resolutions multiplies by `x₄ - x₂` at the set of the second mark only, and its
sign `(-1)^|I|` makes it anticommute with `d₊`. -/
theorem differential_wideSecondClass (c : Fin 2 → ℚ)
    (y : ↥(LinearMap.ker (dPlusPoly n crossing)))
    (h : differential n crossing (wideSecondClass n) = cycleClass n crossing y)
    (I : Finset (Mark crossing)) (hI : I = {toLex (0, 1)} ∨ I = {toLex (1, 1)}) :
    eval (diagonal crossing c)
      ((y : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => false) I) =
        c 1 - c 0 := by
  rw [wideSecondClass, differential_cycleClass_eq] at h
  rw [← eval_diagonal_eq_of_cycleClass_eq n crossing c _ y h (fun _ => false) I]
  change eval _ (dTotalPoly n crossing wideSecond (fun _ => false) I) = _
  rw [dTotalPoly_wideSecond n I hI, map_neg, map_sub, eval_X, eval_X]
  change -(c 0 - c 1) = c 1 - c 0
  ring

end WideSecond

/-! ### The page zero -/

section PageZero

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The page zero of the spectral sequence of a braid word is the associated graded space of the
filtration: in the bidegree `(i, j)` it is the sum over `p` of the quotients of the step `p` of
the filtration by the step `p + 1`. -/
theorem page_zero_equiv (i j : ℤ) :
    Nonempty (page n w 0 i j ≃ₗ[ℚ] DirectSum ℤ fun p =>
      ↥(filtration n w i j p) ⧸
        (filtration n w i j (p + 1)).submoduleOf (filtration n w i j p)) := by
  have h : ∀ p : ℤ, Nonempty (FilteredComplex.page (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) 0 p ≃ₗ[ℚ]
      (↥(filtration n w i j p) ⧸
        (filtration n w i j (p + 1)).submoduleOf (filtration n w i j p))) := fun p =>
    FilteredComplex.Sanity.page_zero_equiv (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j)
      (filtration_antitone n w i j)
      (fun q a ha => by
        have h1 := filtration_le_comap_differential n w (i - 1) j q ha
        rwa [sub_add_cancel] at h1)
      (fun q b hb => filtration_le_comap_differential n w i j q hb) p
  exact ⟨DFinsupp.mapRange.linearEquiv fun p => (h p).some⟩

/-- The pages of index `k ≤ 0` of a braid word are the page zero as well: the associated graded
space of the filtration. -/
theorem page_equiv_of_nonpos (k : ℤ) (hk : k ≤ 0) (i j : ℤ) :
    Nonempty (page n w k i j ≃ₗ[ℚ] DirectSum ℤ fun p =>
      ↥(filtration n w i j p) ⧸
        (filtration n w i j (p + 1)).submoduleOf (filtration n w i j p)) := by
  have h : ∀ p : ℤ, Nonempty (FilteredComplex.page (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) k p ≃ₗ[ℚ]
      (↥(filtration n w i j p) ⧸
        (filtration n w i j (p + 1)).submoduleOf (filtration n w i j p))) := fun p =>
    FilteredComplex.Sanity.page_equiv_of_nonpos (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j)
      (filtration_antitone n w (i - 1) j) (filtration_antitone n w (i + 1) j)
      (fun q a ha => by
        have h1 := filtration_le_comap_differential n w (i - 1) j q ha
        rwa [sub_add_cancel] at h1)
      (fun q b hb => filtration_le_comap_differential n w i j q hb) k hk p
  exact ⟨DFinsupp.mapRange.linearEquiv fun p => (h p).some⟩

end PageZero

/-! ### The pages come in pairs, and the limit page is the homology -/

section Limit

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The filtration degrees of the complex of a braid word all have the parity of
`writhe w + m`: the filtration does not jump at an index of the other parity. -/
theorem filtration_eq_succ_of_odd (i j p : ℤ) (hp : Odd (p + writhe w + m)) :
    filtration n w i j p = filtration n w i j (p + 1) := by
  have h : cubePiece n w i j p = cubePiece n w i j (p + 1) := by
    ext z
    rw [mem_cubePiece_iff, mem_cubePiece_iff]
    refine forall_congr' fun ε => forall_congr' fun I => ?_
    have hiff : p ≤ 2 * (I.card : ℤ) - writhe w - m ↔ p + 1 ≤ 2 * (I.card : ℤ) - writhe w - m := by
      obtain ⟨t, ht⟩ := hp
      omega
    rw [hiff]
  unfold filtration
  rw [h]

/-- The pages of the spectral sequence of a braid word are equal in pairs: for every even `k`
the page `k - 1` is isomorphic to the page `k`, in every bidegree. The filtration degree, minus
the `a`-exponent, takes values of one parity, so the differentials of odd index vanish; in
particular the first and the second page agree. -/
theorem page_pred_equiv_of_even (k : ℤ) (hk : Even k) (i j : ℤ) :
    Nonempty (page n w (k - 1) i j ≃ₗ[ℚ] page n w k i j) := by
  have hodd : ∀ q : ℤ, Odd (q - -(writhe w + m)) → Odd (q + writhe w + m) := fun q hq => by
    rwa [show q + writhe w + (m : ℤ) = q - -(writhe w + m) by ring]
  have h : ∀ p : ℤ, Nonempty (FilteredComplex.page (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) (k - 1) p ≃ₗ[ℚ]
      FilteredComplex.page (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) k p) := fun p =>
    FilteredComplex.nonempty_page_pred_equiv_of_even _ _ _ _ _ (-(writhe w + m))
      (fun q hq => filtration_eq_succ_of_odd n w _ j q (hodd q hq))
      (fun q hq => filtration_eq_succ_of_odd n w _ j q (hodd q hq))
      (fun q hq => filtration_eq_succ_of_odd n w _ j q (hodd q hq)) k hk p
  exact ⟨DFinsupp.mapRange.linearEquiv fun p => (h p).some⟩

/-- The spectral sequence of every braid word converges to the homology of the complex: in
every bidegree the limit page is isomorphic to the homology. The filtration of a bidegree has
finite length, so the homology is isomorphic to the sum of the quotients of consecutive steps of
its filtration, and these quotients are the limit terms. -/
theorem pageInfty_equiv_homology (i j : ℤ) :
    Nonempty (pageInfty n w i j ≃ₗ[ℚ] homology n w i j) :=
  FilteredComplex.nonempty_directSum_pageInfty_equiv (differential n w) (differential n w)
    (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j)
    (differential_comp_differential n w)
    (filtration_antitone n w (i - 1) j) (filtration_antitone n w i j)
    (filtration_antitone n w (i + 1) j)
    (p₀ := -writhe w - m) (p₁ := 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
    (fun p hp => filtration_eq_of_le n w (i - 1) j p hp)
    (fun p hp => filtration_eq_of_le n w i j p hp)
    (filtration_eq_bot_of_lt n w i j _ (by omega))
    (filtration_eq_bot_of_lt n w (i + 1) j _ (by omega))

/-- The limit page of the closed braid of a generator on two strands, an unknot with one
crossing, does not vanish in the bidegrees `(0, 2 e + 1 - n)` with `e < n`, those in which the
limit page of the unknot without crossings is `ℚ`. -/
theorem nontrivial_pageInfty_crossing (e : ℕ) (he : e < n) :
    Nontrivial (pageInfty n crossing 0 (2 * e + 1 - n)) := by
  obtain ⟨f⟩ := pageInfty_equiv_homology n crossing 0 (2 * e + 1 - n)
  have := nontrivial_homology_crossing n e he
  exact f.toEquiv.nontrivial

/-- The spectral sequence of every braid word stops: from the index `2 (ℓ + 1) m + 1` on, with
`ℓ` the number of letters, every page is isomorphic to the limit page, in every bidegree. -/
theorem page_equiv_pageInfty_of_le (k : ℤ)
    (hk : 2 * (((w.length + 1) * m : ℕ) : ℤ) + 1 ≤ k) (i j : ℤ) :
    Nonempty (page n w k i j ≃ₗ[ℚ] pageInfty n w i j) := by
  have h : ∀ p : ℤ, Nonempty (FilteredComplex.page (differential n w) (differential n w)
      (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) k p ≃ₗ[ℚ]
      FilteredComplex.pageInfty (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) p) := fun p =>
    FilteredComplex.nonempty_page_equiv_pageInfty_of_le _ _ _ _ _
      (differential_comp_differential n w) (filtration_antitone n w (i - 1) j) (filtration_antitone n w i j)
      (filtration_antitone n w (i + 1) j)
      (p₀ := -writhe w - m) (p₁ := 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1)
      (fun p hp => filtration_eq_of_le n w (i - 1) j p hp)
      (fun p hp => filtration_eq_of_le n w i j p hp)
      (filtration_eq_bot_of_lt n w i j _ (by omega))
      (filtration_eq_bot_of_lt n w (i + 1) j _ (by omega)) k (by omega) p
  exact ⟨DFinsupp.mapRange.linearEquiv fun p => (h p).some⟩

/-- From the index `2 (ℓ + 1) m + 1` on, every page of a braid word is isomorphic to the
homology of the complex, in every bidegree. -/
theorem page_equiv_homology_of_le (k : ℤ)
    (hk : 2 * (((w.length + 1) * m : ℕ) : ℤ) + 1 ≤ k) (i j : ℤ) :
    Nonempty (page n w k i j ≃ₗ[ℚ] homology n w i j) := by
  obtain ⟨e⟩ := page_equiv_pageInfty_of_le n w k hk i j
  obtain ⟨f⟩ := pageInfty_equiv_homology n w i j
  exact ⟨e.trans f⟩

/-- The pages of index at least `9` of the closed braid of a generator on two strands do not
vanish in the bidegrees `(0, 2 e + 1 - n)` with `e < n`. -/
theorem nontrivial_page_crossing (k : ℤ) (hk : 9 ≤ k) (e : ℕ) (he : e < n) :
    Nontrivial (page n crossing k 0 (2 * e + 1 - n)) := by
  obtain ⟨f⟩ := page_equiv_homology_of_le n crossing k
    (by change 2 * (((1 + 1) * 2 : ℕ) : ℤ) + 1 ≤ k; omega) 0 (2 * e + 1 - n)
  have := nontrivial_homology_crossing n e he
  exact f.toEquiv.nontrivial

end Limit

/-! ### The unlink of two components: the differential in exterior degree two -/

/-- The empty braid word on two strands; its closed braid is the unlink of two components. -/
def unlink : List (Fin (2 - 1) × Bool) :=
  []

/-- The empty word on two strands has no crossing. -/
theorem isEmpty_fin_length_unlink : IsEmpty (Fin unlink.length) :=
  inferInstanceAs (IsEmpty (Fin 0))

section UnlinkCube

variable {A : Type*} [CommRing A] (n : ℕ) (x : Mark unlink → A)

/-- The Koszul pairs of the unlink: `(π(x, x); 0)` at each of its two marks, each closing arc
runs from its mark to itself. -/
theorem rowPair_unlink (ε : Fin unlink.length → Bool) (r : Mark unlink) :
    rowPair n unlink x ε r = (arcPoly n (x r) (x r), 0) := by
  have h1 : ∀ r : Mark unlink,
      (toLex ((0 : Fin (unlink.length + 1)), (ofLex r).2) : Mark unlink) = r := by decide
  have h2 : ∀ r : Mark unlink,
      (toLex (Fin.last unlink.length, (ofLex r).2) : Mark unlink) = r := by decide
  have h3 : ∀ r : Mark unlink, (ofLex r).1 = 0 := by decide
  unfold rowPair
  rw [h3 r, Fin.cases_zero, h1, h2, arcRow, sub_self]

/-- For the unlink `d₊` vanishes. -/
theorem dPlus_unlink : dPlus n unlink x = 0 := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  simp [dPlus, contract, rowPair_unlink]

/-- For the unlink `d_v` vanishes: there is no crossing. -/
theorem dVert_unlink : dVert unlink x = 0 := by
  have := isEmpty_fin_length_unlink
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  simp [dVert]

end UnlinkCube

section UnlinkHomology

open MvPolynomial

variable (n : ℕ)

/-- For the unlink `d₊` vanishes on the cube over the polynomial ring. -/
theorem dPlusPoly_unlink : dPlusPoly n unlink = 0 := by
  unfold dPlusPoly
  rw [dPlus_unlink]
  rfl

/-- On the cube of the unlink over the polynomial ring `d₋ + d_v` is the exterior product with
`(n + 1) x₁ⁿ e₁ + (n + 1) x₂ⁿ e₂`: at the set of both marks it takes the coefficient at the
first mark to `-(n + 1) x₂ⁿ` times itself, the second mark coming after the first. -/
theorem dTotalPoly_unlink_both (z : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ))
    (ε : Fin unlink.length → Bool) :
    dTotalPoly n unlink z ε {toLex (0, 0), toLex (0, 1)} =
      ((n : ℚ) + 1) • (X (toLex (0, 0)) ^ n * z ε {toLex (0, 1)}
        - X (toLex (0, 1)) ^ n * z ε {toLex (0, 0)}) := by
  have h : dTotalPoly n unlink z ε {toLex (0, 0), toLex (0, 1)} =
      dMinus n unlink X z ε {toLex (0, 0), toLex (0, 1)} +
        dVert unlink X z ε {toLex (0, 0), toLex (0, 1)} := rfl
  rw [h, dVert_unlink]
  have e1 : ({toLex (0, 0), toLex (0, 1)} : Finset (Mark unlink)).erase (toLex (0, 0))
      = {toLex (0, 1)} := by decide
  have e2 : ({toLex (0, 0), toLex (0, 1)} : Finset (Mark unlink)).erase (toLex (0, 1))
      = {toLex (0, 0)} := by decide
  have s1 : (koszulSign (toLex (0, 0) : Mark unlink) {toLex (0, 0), toLex (0, 1)} :
      MvPolynomial (Mark unlink) ℚ) = 1 := by
    have hc : (({toLex (0, 0), toLex (0, 1)} : Finset (Mark unlink)).filter
        (· < toLex (0, 0))).card = 0 := by decide
    rw [koszulSign, hc, pow_zero]
  have s2 : (koszulSign (toLex (0, 1) : Mark unlink) {toLex (0, 0), toLex (0, 1)} :
      MvPolynomial (Mark unlink) ℚ) = -1 := by
    have hc : (({toLex (0, 0), toLex (0, 1)} : Finset (Mark unlink)).filter
        (· < toLex (0, 1))).card = 1 := by decide
    rw [koszulSign, hc, pow_one]
  have hne : (toLex (0, 0) : Mark unlink) ≠ toLex (0, 1) := by decide
  simp only [dMinus, wedge, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.zero_apply, Pi.zero_apply, add_zero, rowPair_unlink, arcPoly_self,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton, e1, e2, s1, s2,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_add,
    map_natCast, map_one]
  push_cast
  ring

/-- Value. The two-component unlink, in exterior degree two. The differential takes the class of
`e₁`, the generator of the cube at the set of the first mark, to the class of
`-(n + 1) x₂ⁿ e₁ ∧ e₂`: every cycle that represents the image has the coefficient
`-(n + 1) x₂ⁿ` at the set of both marks. The exterior product with
`(n + 1) x₁ⁿ e₁ + (n + 1) x₂ⁿ e₂` puts `e₂` in front of `e₁`, and the sign of the position of the
second mark after the first is `-1`. -/
theorem differential_unlink_first (z y : ↥(LinearMap.ker (dPlusPoly n unlink)))
    (hz : ∀ ε I, (z : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ)) ε I =
      if I = {toLex (0, 0)} then 1 else 0)
    (h : differential n unlink (cycleClass n unlink z) = cycleClass n unlink y)
    (ε : Fin unlink.length → Bool) :
    (y : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ)) ε {toLex (0, 0), toLex (0, 1)} =
      -(((n : ℚ) + 1) • X (toLex (0, 1)) ^ n) := by
  rw [differential_cycleClass_eq] at h
  have h0 : cycleClass n unlink (⟨dTotalPoly n unlink z, (dTotalPoly_stable n unlink).1 z z.2⟩ - y)
      = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff n unlink _).mp h0
  rw [LinearMap.congr_fun (dPlusPoly_unlink n) u, LinearMap.zero_apply] at hu
  have h1 : (y : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ)) = dTotalPoly n unlink z := by
    have h2 : dTotalPoly n unlink z - (y : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ)) = 0 :=
      hu.symm
    exact (sub_eq_zero.mp h2).symm
  rw [h1, dTotalPoly_unlink_both, hz, hz, if_neg (by decide), if_pos rfl, mul_zero, mul_one,
    zero_sub, smul_neg]

end UnlinkHomology

end Sanity
end Rasmussen
end KhovanovRozansky
