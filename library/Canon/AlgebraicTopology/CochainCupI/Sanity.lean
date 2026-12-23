import Canon.AlgebraicTopology.CochainCupI
import Canon.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.AlgebraicTopology.CupI.Codimension
import Canon.Lemmas.AlgebraicTopology.CupI.Singular
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for Steenrod's cup-`i` products of cochains

The two sets of vertices cut out by a set of cut vertices are computed, and the cup-`i` product
`AlgebraicTopology.cochainCupI` is evaluated: on the one-point simplicial set, where it counts
the summands; in low degrees and for two cochains of one degree in the next degree, where the
faces that occur are faces `δ j σ`; on the standard `2`-simplex, where the cup-`1` product is
seen not to be commutative; and on the nerve of the group `ℤ/2`, a simplicial model of the
infinite real projective space, where for the `1`-cocycle `x` one finds `x² ⌣₁ x² = 0` and
`x³ ⌣₂ x³ = x⁴` as cochains, and `x⁴` is not a coboundary.
Then come the properties: the cup-`0` product is the cup product of cochains, the cup-`p` product
of `p`-cochains is the pointwise product, the product vanishes outside degree `p + q - i`, it is
natural, and it satisfies the coboundary formula
`d (u ⌣ᵢ v) = d u ⌣ᵢ v + u ⌣ᵢ d v + u ⌣ᵢ₋₁ v + v ⌣ᵢ₋₁ u`, on simplicial sets and for singular
cochains, with its consequences for relative cocycles and coboundaries.
The last two sections treat an arbitrary commutative ring of coefficients: values over `ℤ`, where
the signs are seen, the coboundary formula with Steenrod's signs, the formula of the cup-`1`
product by outer and inner faces with its signs, and the cup-`1` square of a cocycle.
-/

namespace AlgebraicTopology.CochainCupISanity

universe u v

open CategoryTheory Simplicial Opposite Finset

section Vertices

/-- The cut vertices `1 < 3 < 4` cut `0, …, 5` into `[0, 1]`, `[1, 3]`, `[3, 4]`, `[4, 5]`; the
first set of vertices is `[0, 1] ∪ [3, 4]`. -/
theorem cupIFront_example :
    cupIFront (univ : Finset (Fin 6)) {1, 3, 4} = {0, 1, 3, 4} := by
  decide

/-- For the cut vertices `1 < 3 < 4` of `0, …, 5` the second set of vertices is
`[1, 3] ∪ [4, 5]`. -/
theorem cupIBack_example :
    cupIBack (univ : Finset (Fin 6)) {1, 3, 4} = {1, 2, 3, 4, 5} := by
  decide

/-- With no cut vertex the first set is everything and the second is empty. -/
theorem cupIFront_empty_cupIBack_empty (s : Finset ℕ) :
    cupIFront s ∅ = s ∧ cupIBack s ∅ = ∅ := by
  constructor
  · ext x
    simp [cupIFront]
  · ext x
    simp [cupIBack]

/-- One cut vertex `j` cuts `s` into the part up to `j` and the part from `j` on. -/
theorem cupIFront_singleton_cupIBack_singleton (s : Finset ℕ) (j : ℕ) :
    cupIFront s {j} = s.filter (· ≤ j) ∧ cupIBack s {j} = s.filter (j ≤ ·) :=
  ⟨CupI.cupIFront_singleton s j, CupI.cupIBack_singleton s j⟩

/-- The two sets of vertices overlap exactly in the cut vertices: together they have as many
elements as there are vertices and cut vertices. -/
theorem card_cupIFront_add_card_cupIBack {s J : Finset ℕ} (hJ : J ⊆ s) :
    (cupIFront s J).card + (cupIBack s J).card = s.card + J.card :=
  CupI.card_cupIFront_add_card_cupIBack hJ

end Vertices

section Point

/-- On the one-point simplicial set every cochain is a constant, and the cup-`i` product of the
constants `1` counts the summands modulo 2.  The cup-`0` product of a `1`-cochain and a
`0`-cochain has the one summand `u(01) v(1)`. -/
theorem point_zero_one_zero :
    cochainCupI (R := ZMod 2) (S := ((Functor.const _).obj PUnit : SSet.{0})) 0 1 0 1 (fun _ => 1)
      (fun _ => 1)
      PUnit.unit = 1 := by
  decide

/-- On the one-point simplicial set the cup-`0` product of a `0`-cochain and a `1`-cochain has
the one summand `u(0) v(01)`. -/
theorem point_zero_zero_one :
    cochainCupI (R := ZMod 2) (S := ((Functor.const _).obj PUnit : SSet.{0})) 0 0 1 1 (fun _ => 1)
      (fun _ => 1)
      PUnit.unit = 1 := by
  decide

/-- On the one-point simplicial set the cup-`1` product of a `2`-cochain and a `1`-cochain has
the two summands `u(012) v(01)` and `u(012) v(12)`. -/
theorem point_one_two_one :
    cochainCupI (R := ZMod 2) (S := ((Functor.const _).obj PUnit : SSet.{0})) 1 2 1 2 (fun _ => 1)
      (fun _ => 1)
      PUnit.unit = 0 := by
  decide

/-- On the one-point simplicial set the cup-`1` product of a `1`-cochain and a `2`-cochain has
the one summand `u(02) v(012)`. -/
theorem point_one_one_two :
    cochainCupI (R := ZMod 2) (S := ((Functor.const _).obj PUnit : SSet.{0})) 1 1 2 2 (fun _ => 1)
      (fun _ => 1)
      PUnit.unit = 1 := by
  decide

/-- On the one-point simplicial set the cup-`1` product of two `1`-cochains in degree `2`,
which is not the degree `1 + 1 - 1`, has no summand. -/
theorem point_one_one_one_two :
    cochainCupI (R := ZMod 2) (S := ((Functor.const _).obj PUnit : SSet.{0})) 1 1 1 2 (fun _ => 1)
      (fun _ => 1)
      PUnit.unit = 0 := by
  decide

end Point

section LowDegrees

variable {S : SSet.{u}}

/-- On a `2`-simplex `σ = (012)` the cup-`0` product of two `1`-cochains is
`u(01) v(12)`. -/
theorem apply_zero_one_one (u v : S _⦋1⦌ → ZMod 2) (σ : S _⦋2⦌) :
    cochainCupI 0 1 1 2 u v σ = u (S.δ 2 σ) * v (S.δ 0 σ) :=
  cochainCupI_zero_one_one u v σ

/-- On a `2`-simplex `σ = (012)` the cup-`1` product of a `2`-cochain `u` and a `1`-cochain `v`
is `u(012) (v(01) + v(12))`. -/
theorem apply_one_two_one (u : S _⦋2⦌ → ZMod 2) (v : S _⦋1⦌ → ZMod 2) (σ : S _⦋2⦌) :
    cochainCupI 1 2 1 2 u v σ = u σ * (v (S.δ 2 σ) + v (S.δ 0 σ)) :=
  cochainCupI_one_two_one u v σ

/-- On a `2`-simplex `σ = (012)` the cup-`1` product of a `1`-cochain `u` and a `2`-cochain `v`
is `u(02) v(012)`. -/
theorem apply_one_one_two (u : S _⦋1⦌ → ZMod 2) (v : S _⦋2⦌ → ZMod 2) (σ : S _⦋2⦌) :
    cochainCupI 1 1 2 2 u v σ = u (S.δ 1 σ) * v σ :=
  cochainCupI_one_one_two u v σ

/-- On a `3`-simplex `σ = (0123)` the cup-`1` product of two `2`-cochains is
`u(023) v(012) + u(013) v(123)`. -/
theorem apply_one_two_two (u v : S _⦋2⦌ → ZMod 2) (σ : S _⦋3⦌) :
    cochainCupI 1 2 2 3 u v σ = u (S.δ 1 σ) * v (S.δ 3 σ) + u (S.δ 2 σ) * v (S.δ 0 σ) :=
  cochainCupI_one_two_two u v σ

/-- On a `4`-simplex `σ = (01234)` the cup-`2` product of two `3`-cochains is
`u(0123) v(0134) + u(0234) v(0124) + u(0123) v(1234) + u(0134) v(1234)`. -/
theorem apply_two_three_three (u v : S _⦋3⦌ → ZMod 2) (σ : S _⦋4⦌) :
    cochainCupI 2 3 3 4 u v σ =
      u (S.δ 4 σ) * v (S.δ 2 σ) + u (S.δ 1 σ) * v (S.δ 3 σ) + u (S.δ 4 σ) * v (S.δ 0 σ) +
        u (S.δ 2 σ) * v (S.δ 0 σ) :=
  cochainCupI_two_three_three u v σ

/-- In every degree: on a `(k + 2)`-simplex `σ` the cup-`k` product of two `(k + 1)`-cochains is
the sum, over the pairs `a < b` of vertices of `σ`, of `u(δ_b σ) v(δ_a σ)` when `a` and `b` are
even and of `u(δ_a σ) v(δ_b σ)` when `a` and `b` are odd, where `δ_j σ` is the face opposite to
the vertex `j`. -/
theorem apply_succ_succ (k : ℕ) (u v : S _⦋k + 1⦌ → ZMod 2) (σ : S _⦋k + 2⦌) :
    cochainCupI k (k + 1) (k + 1) (k + 2) u v σ =
      ∑ a : Fin (k + 3), ∑ b : Fin (k + 3),
        if a < b then
          if Even (a : ℕ) ∧ Even (b : ℕ) then u (S.δ b σ) * v (S.δ a σ)
          else if Odd (a : ℕ) ∧ Odd (b : ℕ) then u (S.δ a σ) * v (S.δ b σ) else 0
        else 0 :=
  cochainCupI_succ_succ k u v σ

end LowDegrees

section StandardSimplex

/-- A computed value.  On `Δ[2]` take the constant `2`-cochain `1` and the `1`-cochain sending
an edge to the number of its end vertex modulo 2: it is `1` on the edge `[0, 1]` and `0` on
`[0, 2]` and `[1, 2]`.  On the triangle `[0, 1, 2]` their cup-`1` product is
`1 · (1 + 0) = 1`. -/
theorem stdSimplex_two_cupOne_one :
    cochainCupI 1 2 1 2 (fun _ : (Δ[2] : SSet.{0}) _⦋2⦌ => 1)
      (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ZMod 2))
      (SSet.stdSimplex.triangle (n := 2) 0 1 2 (by decide) (by decide)) = 1 := by
  rw [cochainCupI_one_two_one]
  decide

/-- A computed value.  In the other order the cup-`1` product of the two cochains on the
triangle `[0, 1, 2]` is the value `0` of the `1`-cochain on the edge `[0, 2]`. -/
theorem stdSimplex_one_cupOne_two :
    cochainCupI 1 1 2 2 (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ZMod 2))
      (fun _ : (Δ[2] : SSet.{0}) _⦋2⦌ => 1)
      (SSet.stdSimplex.triangle (n := 2) 0 1 2 (by decide) (by decide)) = 0 := by
  rw [cochainCupI_one_one_two]
  decide

/-- The cup-`1` product is not commutative. -/
theorem cupOne_not_commutative :
    cochainCupI 1 2 1 2 (fun _ : (Δ[2] : SSet.{0}) _⦋2⦌ => 1)
        (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ZMod 2)) ≠
      cochainCupI 1 1 2 2 (fun e : (Δ[2] : SSet.{0}) _⦋1⦌ => (((e 1 : Fin 3) : ℕ) : ZMod 2))
        (fun _ : (Δ[2] : SSet.{0}) _⦋2⦌ => 1) := by
  intro h
  have h' := congrFun h (SSet.stdSimplex.triangle (n := 2) 0 1 2 (by decide) (by decide))
  rw [stdSimplex_two_cupOne_one, stdSimplex_one_cupOne_two] at h'
  exact absurd h' (by decide)

end StandardSimplex

section Nerve

/-- The nerve of the group `ℤ/2` in homogeneous coordinates: an `n`-simplex is a sequence
`(f 0, …, f n)` of elements of `ℤ/2` with `f 0 = 0`, that is, a sequence of `n + 1` elements of
the group up to a common translation, and a map `θ` of finite ordinals sends `f` to `f ∘ θ`
translated back to start at `0`. -/
def nerveZModTwo : SSet.{0} where
  obj n := {f : Fin (n.unop.len + 1) → ZMod 2 // f 0 = 0}
  map θ := ↾fun f => ⟨fun i => f.1 (θ.unop.toOrderHom i) - f.1 (θ.unop.toOrderHom 0), sub_self _⟩
  map_id n := by
    ext f i
    show f.1 i - f.1 0 = f.1 i
    rw [f.2, sub_zero]
  map_comp θ η := by
    ext f i
    show f.1 _ - f.1 _ = f.1 _ - f.1 _ - (f.1 _ - f.1 _)
    rw [sub_sub_sub_cancel_right]
    rfl

/-- The `n`-simplex of `nerveZModTwo` with the given sequence of elements of `ℤ/2`. -/
abbrev simplex {n : ℕ} (f : Fin (n + 1) → ZMod 2) (h : f 0 = 0) : nerveZModTwo _⦋n⦌ := ⟨f, h⟩

/-- The cochain `xᵏ` of `nerveZModTwo`: its value on `(f 0, …, f k)` is the product of the
differences `f (j + 1) - f j`, so it is `1` on the alternating sequence `(0, 1, 0, 1, …)` and `0`
on the other `k`-simplices.  For `k = 1` it is the `1`-cochain `x` sending `(0, a)` to `a`. -/
def genPow (k : ℕ) : nerveZModTwo _⦋k⦌ → ZMod 2 :=
  fun f => ∏ j : Fin k, (f.1 j.succ - f.1 j.castSucc)

/-- A `2`-simplex of `nerveZModTwo` is the sequence of its values. -/
theorem eq_simplex_two (σ : nerveZModTwo _⦋2⦌) : σ = simplex ![0, σ.1 1, σ.1 2] rfl := by
  obtain ⟨f, hf⟩ := σ
  exact Subtype.ext (funext fun i => by fin_cases i <;> first | (exact hf) | rfl)

/-- A `3`-simplex of `nerveZModTwo` is the sequence of its values. -/
theorem eq_simplex_three (σ : nerveZModTwo _⦋3⦌) :
    σ = simplex ![0, σ.1 1, σ.1 2, σ.1 3] rfl := by
  obtain ⟨f, hf⟩ := σ
  exact Subtype.ext (funext fun i => by fin_cases i <;> first | (exact hf) | rfl)

/-- A `4`-simplex of `nerveZModTwo` is the sequence of its values. -/
theorem eq_simplex_four (σ : nerveZModTwo _⦋4⦌) :
    σ = simplex ![0, σ.1 1, σ.1 2, σ.1 3, σ.1 4] rfl := by
  obtain ⟨f, hf⟩ := σ
  exact Subtype.ext (funext fun i => by fin_cases i <;> first | (exact hf) | rfl)

/-- The faces of the `2`-simplex `(0, a, b)` of `nerveZModTwo` are `(0, b - a)`, `(0, b)` and
`(0, a)`. -/
theorem sum_δ_simplex_two (a b : ZMod 2) (w : nerveZModTwo _⦋1⦌ → ZMod 2) :
    ∑ j : Fin 3, w (nerveZModTwo.δ j (simplex ![0, a, b] rfl)) =
      w (simplex ![0, b - a] rfl) + w (simplex ![0, b] rfl) + w (simplex ![0, a] rfl) := by
  rw [Fin.sum_univ_three]
  congr 2 <;> congr 1 <;> exact Subtype.ext (funext fun i => by
    fin_cases i <;> first | rfl | (exact sub_self _) | (exact sub_zero _))

/-- The faces of the `4`-simplex `(0, a, b, c, d)` of `nerveZModTwo` are
`(0, b - a, c - a, d - a)`, `(0, b, c, d)`, `(0, a, c, d)`, `(0, a, b, d)` and `(0, a, b, c)`. -/
theorem sum_δ_simplex_four (a b c d : ZMod 2) (w : nerveZModTwo _⦋3⦌ → ZMod 2) :
    ∑ j : Fin 5, w (nerveZModTwo.δ j (simplex ![0, a, b, c, d] rfl)) =
      w (simplex ![0, b - a, c - a, d - a] rfl) + w (simplex ![0, b, c, d] rfl) +
        w (simplex ![0, a, c, d] rfl) + w (simplex ![0, a, b, d] rfl) +
        w (simplex ![0, a, b, c] rfl) := by
  rw [Fin.sum_univ_five]
  congr 4 <;> congr 1 <;> exact Subtype.ext (funext fun i => by
    fin_cases i <;> first | rfl | (exact sub_self _) | (exact sub_zero _))

/-- The cochain `x` is a cocycle: it is the homomorphism `(0, a) ↦ a`. -/
theorem genPow_one_cocycle (σ : nerveZModTwo _⦋2⦌) :
    ∑ j : Fin 3, genPow 1 (nerveZModTwo.δ j σ) = 0 := by
  rw [eq_simplex_two σ, sum_δ_simplex_two]
  generalize σ.1 1 = a
  generalize σ.1 2 = b
  revert a b
  decide

/-- The cup-`0` square of `x` is `x²`. -/
theorem genPow_one_cupZero_self : cochainCupI 0 1 1 2 (genPow 1) (genPow 1) = genPow 2 := by
  funext σ
  rw [cochainCupI_zero_one_one, eq_simplex_two σ]
  generalize σ.1 1 = a
  generalize σ.1 2 = b
  revert a b
  decide

/-- The cochain `x²` is not a coboundary: a coboundary `d w` takes the value `w(0, 0)` on both
`(0, 0, 0)` and `(0, 1, 0)`, and `x²` takes the values `0` and `1`. -/
theorem genPow_two_not_coboundary :
    ¬ ∃ w : nerveZModTwo _⦋1⦌ → ZMod 2,
      ∀ σ : nerveZModTwo _⦋2⦌, ∑ j : Fin 3, w (nerveZModTwo.δ j σ) = genPow 2 σ := by
  rintro ⟨w, hw⟩
  have h1 := hw (simplex ![0, 0, 0] rfl)
  have h2 := hw (simplex ![0, 1, 0] rfl)
  rw [sum_δ_simplex_two] at h1 h2
  have g1 : genPow 2 (simplex ![0, 0, 0] rfl) = 0 := by decide
  have g2 : genPow 2 (simplex ![0, 1, 0] rfl) = 1 := by decide
  rw [g1] at h1
  rw [g2] at h2
  change w (simplex ![0, 0] rfl) + w (simplex ![0, 0] rfl) + w (simplex ![0, 0] rfl) = 0 at h1
  change w (simplex ![0, 1] rfl) + w (simplex ![0, 0] rfl) + w (simplex ![0, 1] rfl) = 1 at h2
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  have key : (1 : ZMod 2) = 0 := by
    linear_combination (-1 : ZMod 2) * h1 - h2 + two (w (simplex ![0, 0] rfl)) +
      two (w (simplex ![0, 0] rfl)) + two (w (simplex ![0, 1] rfl))
  exact absurd key (by decide)

/-- The cup-`1` square of `x²` vanishes as a cochain. -/
theorem genPow_two_cupOne_self : cochainCupI 1 2 2 3 (genPow 2) (genPow 2) = 0 := by
  funext σ
  rw [cochainCupI_one_two_two, eq_simplex_three σ]
  generalize σ.1 1 = a
  generalize σ.1 2 = b
  generalize σ.1 3 = c
  revert a b c
  decide

/-- The cochain `x³` is a cocycle. -/
theorem genPow_three_cocycle (σ : nerveZModTwo _⦋4⦌) :
    ∑ j : Fin 5, genPow 3 (nerveZModTwo.δ j σ) = 0 := by
  rw [eq_simplex_four σ]
  generalize σ.1 1 = a
  generalize σ.1 2 = b
  generalize σ.1 3 = c
  generalize σ.1 4 = d
  revert a b c d
  decide

/-- The cup-`2` square of `x³` is `x⁴`. -/
theorem genPow_three_cupTwo_self : cochainCupI 2 3 3 4 (genPow 3) (genPow 3) = genPow 4 := by
  funext σ
  rw [cochainCupI_two_three_three, eq_simplex_four σ]
  generalize σ.1 1 = a
  generalize σ.1 2 = b
  generalize σ.1 3 = c
  generalize σ.1 4 = d
  revert a b c d
  decide

/-- The cochain `x⁴` is not a coboundary: over the four simplices `(0, 0, 0, 0, 0)`,
`(0, 0, 0, 1, 0)`, `(0, 1, 0, 0, 1)` and `(0, 1, 0, 1, 0)`, whose faces cancel in pairs, the
values of a coboundary add up to `0` and those of `x⁴` to `1`. -/
theorem genPow_four_not_coboundary :
    ¬ ∃ w : nerveZModTwo _⦋3⦌ → ZMod 2,
      ∀ σ : nerveZModTwo _⦋4⦌, ∑ j : Fin 5, w (nerveZModTwo.δ j σ) = genPow 4 σ := by
  rintro ⟨w, hw⟩
  have h1 := hw (simplex ![0, 0, 0, 0, 0] rfl)
  have h2 := hw (simplex ![0, 0, 0, 1, 0] rfl)
  have h3 := hw (simplex ![0, 1, 0, 0, 1] rfl)
  have h4 := hw (simplex ![0, 1, 0, 1, 0] rfl)
  rw [sum_δ_simplex_four] at h1 h2 h3 h4
  have g1 : genPow 4 (simplex ![0, 0, 0, 0, 0] rfl) = 0 := by decide
  have g2 : genPow 4 (simplex ![0, 0, 0, 1, 0] rfl) = 0 := by decide
  have g3 : genPow 4 (simplex ![0, 1, 0, 0, 1] rfl) = 0 := by decide
  have g4 : genPow 4 (simplex ![0, 1, 0, 1, 0] rfl) = 1 := by decide
  rw [g1] at h1
  rw [g2] at h2
  rw [g3] at h3
  rw [g4] at h4
  change w (simplex ![0, 0, 0, 0] rfl) + w (simplex ![0, 0, 0, 0] rfl) +
    w (simplex ![0, 0, 0, 0] rfl) + w (simplex ![0, 0, 0, 0] rfl) +
    w (simplex ![0, 0, 0, 0] rfl) = 0 at h1
  change w (simplex ![0, 0, 1, 0] rfl) + w (simplex ![0, 0, 1, 0] rfl) +
    w (simplex ![0, 0, 1, 0] rfl) + w (simplex ![0, 0, 0, 0] rfl) +
    w (simplex ![0, 0, 0, 1] rfl) = 0 at h2
  change w (simplex ![0, 1, 1, 0] rfl) + w (simplex ![0, 0, 0, 1] rfl) +
    w (simplex ![0, 1, 0, 1] rfl) + w (simplex ![0, 1, 0, 1] rfl) +
    w (simplex ![0, 1, 0, 0] rfl) = 0 at h3
  change w (simplex ![0, 1, 0, 1] rfl) + w (simplex ![0, 0, 1, 0] rfl) +
    w (simplex ![0, 1, 1, 0] rfl) + w (simplex ![0, 1, 0, 0] rfl) +
    w (simplex ![0, 1, 0, 1] rfl) = 1 at h4
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  have key : (1 : ZMod 2) = 0 := by
    linear_combination (-1 : ZMod 2) * h1 - h2 - h3 - h4 +
      3 * two (w (simplex ![0, 0, 0, 0] rfl)) + 2 * two (w (simplex ![0, 0, 1, 0] rfl)) +
      two (w (simplex ![0, 0, 0, 1] rfl)) + two (w (simplex ![0, 1, 1, 0] rfl)) +
      2 * two (w (simplex ![0, 1, 0, 1] rfl)) + two (w (simplex ![0, 1, 0, 0] rfl))
  exact absurd key (by decide)

end Nerve

section Properties

variable {S : SSet.{u}}

/-- The cup-`0` product is the cup product of cochains: the first cochain on the front face
times the second on the back face. -/
theorem cup_zero_eq_cochainCup (p q : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2) :
    cochainCupI 0 p q (p + q) u v = cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) p q u v :=
  cochainCupI_zero_eq_cochainCup p q u v

/-- The cup-`p` product of two `p`-cochains is their pointwise product: the one summand has all
vertices as cut vertices. -/
theorem apply_top (p : ℕ) (u v : S _⦋p⦌ → ZMod 2) (σ : S _⦋p⦌) :
    cochainCupI p p p p u v σ = u σ * v σ :=
  cochainCupI_top p u v σ

/-- The cup-`p` square of a `p`-cochain modulo 2 is the cochain itself. -/
theorem top_self (p : ℕ) (u : S _⦋p⦌ → ZMod 2) : cochainCupI p p p p u u = u :=
  cochainCupI_top_self p u

/-- The cup-`i` product of a `p`-cochain and a `q`-cochain vanishes in every degree other than
`p + q - i`. -/
theorem eq_zero_of_degree_ne {i p q n : ℕ} (h : n + i ≠ p + q) (u : S _⦋p⦌ → ZMod 2)
    (v : S _⦋q⦌ → ZMod 2) : cochainCupI i p q n u v = 0 :=
  cochainCupI_eq_zero_of_ne h u v

/-- The cup-`i` product is natural: it commutes with pulling cochains back along a map of
simplicial sets. -/
theorem naturality {T : SSet.{u}} (f : S ⟶ T) (i p q n : ℕ) (u : T _⦋p⦌ → ZMod 2)
    (v : T _⦋q⦌ → ZMod 2) (σ : S _⦋n⦌) :
    cochainCupI i p q n (fun x => u (f.app _ x)) (fun x => v (f.app _ x)) σ =
      cochainCupI i p q n u v (f.app _ σ) :=
  cochainCupI_naturality f i p q n u v σ

/-- The coboundary formula for the cup-`0` product, `d (u ⌣₀ v) = d u ⌣₀ v + u ⌣₀ d v`, the
coboundary of a cochain modulo 2 being the sum of its values on the faces. -/
theorem coboundary_zero (p q n : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), cochainCupI 0 p q n u v (S.δ j σ) =
      cochainCupI 0 (p + 1) q (n + 1) (fun τ => ∑ j : Fin (p + 2), u (S.δ j τ)) v σ +
        cochainCupI 0 p (q + 1) (n + 1) u (fun τ => ∑ j : Fin (q + 2), v (S.δ j τ)) σ :=
  cochainCupI_zero_coboundary p q n u v σ

/-- The coboundary formula for the higher cup products,
`d (u ⌣ᵢ₊₁ v) = d u ⌣ᵢ₊₁ v + u ⌣ᵢ₊₁ d v + u ⌣ᵢ v + v ⌣ᵢ u`: the cup-`(i + 1)` product is a
homotopy between the cup-`i` product and the cup-`i` product in the other order. -/
theorem coboundary_succ (i p q n : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), cochainCupI (i + 1) p q n u v (S.δ j σ) =
      cochainCupI (i + 1) (p + 1) q (n + 1) (fun τ => ∑ j : Fin (p + 2), u (S.δ j τ)) v σ +
        cochainCupI (i + 1) p (q + 1) (n + 1) u (fun τ => ∑ j : Fin (q + 2), v (S.δ j τ)) σ +
        cochainCupI i p q (n + 1) u v σ + cochainCupI i q p (n + 1) v u σ :=
  cochainCupI_succ_coboundary i p q n u v σ

end Properties

section Singular

variable {X : Type u} [TopologicalSpace X]

/-- The coboundary formula for the singular cochains modulo 2 of a space. -/
theorem singular_coboundary_succ (i p q n : ℕ) (u : singularCochain X (ZMod 2) p)
    (v : singularCochain X (ZMod 2) q) :
    singularCoboundary (ZMod 2) X (ZMod 2) n (cochainCupI (i + 1) p q n u v) =
      cochainCupI (i + 1) (p + 1) q (n + 1) (singularCoboundary (ZMod 2) X (ZMod 2) p u) v +
        cochainCupI (i + 1) p (q + 1) (n + 1) u (singularCoboundary (ZMod 2) X (ZMod 2) q v) +
        cochainCupI i p q (n + 1) u v + cochainCupI i q p (n + 1) v u :=
  singularCoboundary_cochainCupI_succ i p q n u v

/-- The cup-`i` product of singular cochains commutes with pulling back along a continuous
map. -/
theorem singular_naturality {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (i p q n : ℕ)
    (u : singularCochain Y (ZMod 2) p) (v : singularCochain Y (ZMod 2) q) :
    singularCochainMap (ZMod 2) (ZMod 2) n f (cochainCupI i p q n u v) =
      cochainCupI i p q n (singularCochainMap (ZMod 2) (ZMod 2) p f u)
        (singularCochainMap (ZMod 2) (ZMod 2) q f v) :=
  singularCochainMap_cochainCupI f i p q n u v

/-- The cup-`i` square of a relative cocycle modulo 2 of a pair `(X, A)` is a relative
cocycle. -/
theorem self_mem_relativeCocycles {A : Set X} (i : ℕ) {n : ℕ} (m : ℕ)
    {u : singularCochain X (ZMod 2) n} (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) A n) :
    cochainCupI i n n m u u ∈ relativeCocycles (ZMod 2) X (ZMod 2) A m :=
  cochainCupI_self_mem_relativeCocycles i m hu

/-- The cup-`i` square of a relative coboundary modulo 2 is a relative coboundary. -/
theorem self_mem_relativeCoboundaries {A : Set X} (i : ℕ) {n : ℕ} (m : ℕ)
    {φ : singularCochain X (ZMod 2) n}
    (hφ : φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) A n) :
    cochainCupI i n n m φ φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) A m :=
  cochainCupI_self_mem_relativeCoboundaries i m hφ

/-- For relative cocycles `u`, `v` modulo 2 the cochain `u ⌣ᵢ v + v ⌣ᵢ u` is a relative
coboundary, so that the class of `u ⌣ᵢ u` is additive in `u`. -/
theorem add_swap_mem_relativeCoboundaries {A : Set X} (i : ℕ) {n : ℕ} (m : ℕ)
    {u v : singularCochain X (ZMod 2) n} (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) A n)
    (hv : v ∈ relativeCocycles (ZMod 2) X (ZMod 2) A n) :
    cochainCupI i n n m u v + cochainCupI i n n m v u ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) A m :=
  cochainCupI_add_swap_mem_relativeCoboundaries i m hu hv

/-- The cup-`1` square represents the Steenrod square `Sqⁿ⁻¹` on the classes of degree
`n = k + 1` modulo 2. -/
theorem cupOne_self_eq_steenrodSq {A : Set X} (k : ℕ)
    (u : relativeCocycles (ZMod 2) X (ZMod 2) A (k + 1)) :
    steenrodSq k A (n := k + 1) (m := k + 1 + k) rfl (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (⟨cochainCupI 1 (k + 1) (k + 1) (k + 1 + k) u.1 u.1,
        cochainCupI_self_mem_relativeCocycles 1 _ u.2⟩ :
          relativeCocycles (ZMod 2) X (ZMod 2) A (k + 1 + k)) := by
  have h : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show cochainCupI (k + 1 - k) (k + 1) (k + 1) (k + 1 + k) u.1 u.1 = _
  rw [h]

end Singular

section IntegralPoint

/-- Over `ℤ` on the one-point simplicial set the cup-`1` product of the constant `1`-cochain and
the constant `2`-cochain has the one summand `u(02) v(012)`, with the sign `-1`. -/
theorem point_int_one_one_two :
    cochainCupI (S := ((Functor.const _).obj PUnit : SSet.{0})) 1 1 2 2
      (fun _ => (1 : ℤ)) (fun _ => 1) PUnit.unit = -1 := by
  decide

/-- Over `ℤ` the two summands of the cup-`1` product of a `2`-cochain and a `1`-cochain both have
the sign `+1`. -/
theorem point_int_one_two_one :
    cochainCupI (S := ((Functor.const _).obj PUnit : SSet.{0})) 1 2 1 2
      (fun _ => (1 : ℤ)) (fun _ => 1) PUnit.unit = 2 := by
  decide

/-- Over `ℤ` the two summands of the cup-`1` product of two `2`-cochains have opposite signs. -/
theorem point_int_one_two_two :
    cochainCupI (S := ((Functor.const _).obj PUnit : SSet.{0})) 1 2 2 3
      (fun _ => (1 : ℤ)) (fun _ => 1) PUnit.unit = 0 := by
  decide

end IntegralPoint

section Coefficients

variable {S : SSet.{u}} {A : Type v} [CommRing A]

/-- The coboundary of a cochain: the alternating sum of its values on the faces. -/
def cobd {n : ℕ} (w : S _⦋n⦌ → A) (σ : S _⦋n + 1⦌) : A :=
  ∑ j : Fin (n + 2), (-1) ^ (j : ℕ) * w (S.δ j σ)

/-- Steenrod's formula for `i = 0`: `d (u ⌣₀ v) = d u ⌣₀ v + (-1)ᵖ u ⌣₀ d v`. -/
theorem cobd_zero (p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A) :
    cobd (cochainCupI 0 p q n u v) =
      cochainCupI 0 (p + 1) q (n + 1) (cobd u) v +
        (-1 : A) ^ p • cochainCupI 0 p (q + 1) (n + 1) u (cobd v) :=
  funext fun σ => cochainCupI_zero_coboundary_signed p q n u v σ

/-- Steenrod's formula, in degree `n = p + q - (i + 1)`:
`d (u ⌣ᵢ₊₁ v) = d u ⌣ᵢ₊₁ v + (-1)ᵖ u ⌣ᵢ₊₁ d v + (-1)ⁿ u ⌣ᵢ v + (-1)^(pq+p+q) v ⌣ᵢ u`. -/
theorem cobd_succ (i p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A) :
    cobd (cochainCupI (i + 1) p q n u v) =
      cochainCupI (i + 1) (p + 1) q (n + 1) (cobd u) v +
        (-1 : A) ^ p • cochainCupI (i + 1) p (q + 1) (n + 1) u (cobd v) +
        (-1 : A) ^ n • cochainCupI i p q (n + 1) u v +
        (-1 : A) ^ (p * q + p + q) • cochainCupI i q p (n + 1) v u :=
  funext fun σ => cochainCupI_succ_coboundary_signed i p q n u v σ

/-- In any ring the cup-`0` product is the cup product of cochains. -/
theorem cup_zero_eq_cochainCup_ring (p q : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A) :
    cochainCupI 0 p q (p + q) u v = cochainCup (LinearMap.mul A A) p q u v :=
  cochainCupI_zero_eq_cochainCup p q u v

/-- In any ring the cup-`p` product of two `p`-cochains is their product, with no sign. -/
theorem apply_top_ring (p : ℕ) (u v : S _⦋p⦌ → A) (σ : S _⦋p⦌) :
    cochainCupI p p p p u v σ = u σ * v σ :=
  cochainCupI_top p u v σ

/-- In any ring the product vanishes in every degree other than `p + q - i`. -/
theorem eq_zero_of_degree_ne_ring {i p q n : ℕ} (h : n + i ≠ p + q) (u : S _⦋p⦌ → A)
    (v : S _⦋q⦌ → A) : cochainCupI i p q n u v = 0 :=
  cochainCupI_eq_zero_of_ne h u v

/-- In any ring the product commutes with pulling back along a map of simplicial sets. -/
theorem naturality_ring {T : SSet.{u}} (f : S ⟶ T) (i p q n : ℕ) (u : T _⦋p⦌ → A)
    (v : T _⦋q⦌ → A) (σ : S _⦋n⦌) :
    cochainCupI i p q n (fun x => u (f.app _ x)) (fun x => v (f.app _ x)) σ =
      cochainCupI i p q n u v (f.app _ σ) :=
  cochainCupI_naturality f i p q n u v σ

/-- Reduction modulo 2 carries the integral product to the product modulo 2. -/
theorem reduction_mod_two (i p q n : ℕ) (u : S _⦋p⦌ → ℤ) (v : S _⦋q⦌ → ℤ) (σ : S _⦋n⦌) :
    ((cochainCupI i p q n u v σ : ℤ) : ZMod 2) =
      cochainCupI i p q n (fun x => (u x : ZMod 2)) (fun x => (v x : ZMod 2)) σ :=
  cochainCupI_map_ringHom (Int.castRingHom (ZMod 2)) i p q n u v σ

/-- The outer face of degree `p + 1` of a `(p + q + 1)`-simplex at `a`: its image is
`{0, …, a} ∪ {a + q + 1, …, p + q + 1}`. -/
def outerFace (p q : ℕ) (a : Fin (p + 1)) : ⦋p + 1⦌ ⟶ ⦋p + q + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨if (j : ℕ) ≤ a then (j : ℕ) else j + q, by split_ifs <;> omega⟩, fun x y hxy => by
      have hxy' : (x : ℕ) ≤ y := hxy
      show (if (x : ℕ) ≤ a then (x : ℕ) else x + q) ≤ if (y : ℕ) ≤ a then (y : ℕ) else y + q
      split_ifs <;> omega⟩

/-- The inner face of degree `q + 1` of a `(p + q + 1)`-simplex at `a`: its image is
`{a, …, a + q + 1}`. -/
def innerFace (p q : ℕ) (a : Fin (p + 1)) : ⦋q + 1⦌ ⟶ ⦋p + q + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨a + j, by omega⟩, fun _ _ hxy => Nat.add_le_add_left hxy _⟩

/-- Two cut vertices `a < b` give the first face `[0, a] ∪ [b, m]`. -/
theorem cupIFront_pair {m : ℕ} {a b : Fin (m + 1)} (h : a < b) :
    cupIFront (univ : Finset (Fin (m + 1))) {a, b} = univ.filter fun x => x ≤ a ∨ b ≤ x := by
  ext x
  have hab : (a : ℕ) < b := h
  simp only [cupIFront, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
    card_filter, sum_pair h.ne, Nat.even_iff]
  rw [Fin.le_def, Fin.le_def]
  simp only [Fin.lt_def]
  split_ifs <;> simp <;> omega

/-- Two cut vertices `a < b` give the second face `[a, b]`. -/
theorem cupIBack_pair {m : ℕ} {a b : Fin (m + 1)} (h : a < b) :
    cupIBack (univ : Finset (Fin (m + 1))) {a, b} = Icc a b := by
  ext x
  have hab : (a : ℕ) < b := h
  simp only [cupIBack, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mem_Icc,
    Fin.ext_iff, card_filter, sum_pair h.ne, Nat.odd_iff]
  rw [Fin.le_def, Fin.le_def]
  simp only [Fin.lt_def]
  split_ifs <;> simp <;> omega

/-- Two cut vertices `a < b` of `0, …, m` carry the exponent `(m + 1 - b) (b - a + 1)`. -/
theorem cupISignExponent_pair {m : ℕ} {a b : Fin (m + 1)} (h : a < b) :
    cupISignExponent (univ : Finset (Fin (m + 1))) {a, b} =
      (m + 1 - b) * ((b : ℕ) - a + 1) := by
  have e1 : (univ.filter (a < ·)).filter (b ≤ ·) = Ici b := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    exact ⟨And.right, fun hx => ⟨h.trans_le hx, hx⟩⟩
  have e2 : (univ.filter (a < ·)).filter (· ≤ b) = Ioc a b := by
    ext x
    simp
  rw [cupISignExponent, sum_pair h.ne]
  simp [filter_insert, filter_singleton, h, h.not_gt, CupI.cupIBack_empty, CupI.cupIBack_singleton,
    CupI.cupIFront_singleton, e1, e2]

/-- **The cup-`1` product by outer and inner faces**, with the signs of Schwede's exercise: for
`f` of degree `p + 1` and `g` of degree `q + 1` it is
`∑ₐ (-1)^((p + 1 - a) (q + 2)) f(outer face at a) g(inner face at a)`, `0 ≤ a ≤ p`. -/
theorem cupOne_outer_inner (p q : ℕ) (f : S _⦋p + 1⦌ → A) (g : S _⦋q + 1⦌ → A)
    (σ : S _⦋p + q + 1⦌) :
    cochainCupI 1 (p + 1) (q + 1) (p + q + 1) f g σ =
      ∑ a : Fin (p + 1), (-1) ^ ((p + 1 - (a : ℕ)) * (q + 1 + 1)) *
        (f (S.map (outerFace p q a).op σ) * g (S.map (innerFace p q a).op σ)) := by
  let lo : Fin (p + 1) → Fin (p + q + 1 + 1) := fun a => ⟨a, by omega⟩
  let hi : Fin (p + 1) → Fin (p + q + 1 + 1) := fun a => ⟨a + q + 1, by omega⟩
  have hlh : ∀ a, lo a < hi a := fun a => by simp [lo, hi, Fin.lt_def]
  show ∑ J ∈ powersetCard 2 (univ : Finset (Fin (p + q + 1 + 1))), _ = _
  refine (sum_of_injOn (fun a => {lo a, hi a}) ?_ ?_ ?_ ?_).symm
  · intro a _ a' _ e
    have h1 : lo a ∈ ({lo a', hi a'} : Finset _) := by
      have : ({lo a, hi a} : Finset _) = {lo a', hi a'} := e
      rw [← this]; simp
    have h2 : lo a' ∈ ({lo a, hi a} : Finset _) := by
      have : ({lo a, hi a} : Finset _) = {lo a', hi a'} := e
      rw [this]; simp
    simp [lo, hi, Fin.ext_iff] at h1 h2
    exact Fin.ext (by omega)
  · intro a _
    simp [mem_powersetCard, card_pair (hlh a).ne]
  · intro J hJ hout
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hJ).2
    wlog hlt : x < y generalizing x y
    · rw [pair_comm] at hJ hout ⊢
      exact this y x hxy.symm hJ hout (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
    rw [cupIBack_pair hlt]
    have hc : (Icc x y).card ≠ q + 1 + 1 := by
      rw [Fin.card_Icc]
      intro hc
      have hy := y.isLt
      have hlt' : (x : ℕ) < y := hlt
      refine hout ⟨⟨x, by omega⟩, by simp, ?_⟩
      show ({lo _, hi _} : Finset _) = {x, y}
      congr 1
      simp [hi, Fin.ext_iff]
      omega
    unfold cochainOnFace
    rw [dif_neg hc, mul_zero, mul_zero]
  · intro a _
    have ho : StrictMono (outerFace p q a).toOrderHom := by
      intro x y hxy
      have hxy' : (x : ℕ) < y := hxy
      show (if (x : ℕ) ≤ a then (x : ℕ) else x + q) < if (y : ℕ) ≤ a then (y : ℕ) else y + q
      split_ifs <;> omega
    have hi' : StrictMono (innerFace p q a).toOrderHom := by
      intro x y hxy
      have hxy' : (x : ℕ) < y := hxy
      show (a : ℕ) + x < a + y
      omega
    have hF : (cupIFront univ {lo a, hi a}) = univ.image (outerFace p q a).toOrderHom := by
      rw [cupIFront_pair (hlh a)]
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image, Fin.le_def, Fin.ext_iff]
      show ((x : ℕ) ≤ a ∨ (a : ℕ) + q + 1 ≤ x) ↔
        ∃ j : Fin (p + 1 + 1), (if (j : ℕ) ≤ a then (j : ℕ) else j + q) = x
      constructor
      · intro hx
        have := x.isLt
        by_cases hxa : (x : ℕ) ≤ a
        · refine ⟨⟨x, by omega⟩, ?_⟩
          simp [hxa]
        · refine ⟨⟨x - q, by omega⟩, ?_⟩
          simp only
          split_ifs <;> omega
      · rintro ⟨j, hj⟩
        split_ifs at hj <;> omega
    have hB : (cupIBack univ {lo a, hi a}) = univ.image (innerFace p q a).toOrderHom := by
      rw [cupIBack_pair (hlh a)]
      ext x
      simp only [mem_Icc, mem_univ, true_and, mem_image, Fin.le_def, Fin.ext_iff]
      show ((a : ℕ) ≤ x ∧ (x : ℕ) ≤ a + q + 1) ↔ ∃ j : Fin (q + 1 + 1), (a : ℕ) + j = x
      constructor
      · intro hx
        exact ⟨⟨x - a, by omega⟩, by simp; omega⟩
      · rintro ⟨j, hj⟩
        have := j.isLt
        omega
    have cF : (cupIFront univ {lo a, hi a}).card = p + 1 + 1 := by
      rw [hF, card_image_of_injective _ ho.injective]
      simp
    have cB : (cupIBack univ {lo a, hi a}).card = q + 1 + 1 := by
      rw [hB, card_image_of_injective _ hi'.injective]
      simp
    have hexp : cupISignExponent univ {lo a, hi a} = (p + 1 - (a : ℕ)) * (q + 1 + 1) := by
      rw [cupISignExponent_pair (hlh a)]
      show (p + q + 1 + 1 - ((a : ℕ) + q + 1)) * ((a : ℕ) + q + 1 - a + 1) = _
      congr 1 <;> omega
    beta_reduce
    rw [hexp]
    unfold cochainOnFace simplexFaceOn
    rw [dif_pos cF, dif_pos cB]
    congr 4
    · congr 2
      refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
      exact orderEmbOfFin_unique cF (fun j => hF ▸ mem_image_of_mem _ (mem_univ j)) ho
    · congr 2
      refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
      exact orderEmbOfFin_unique cB (fun j => hB ▸ mem_image_of_mem _ (mem_univ j)) hi'

/-- Schwede's coboundary formula for `f` of degree `n` and `g` of degree `m`, where
`d + 1 = n + m`:
`δ(f ⌣₁ g) = δf ⌣₁ g + (-1)ⁿ f ⌣₁ δg - (-1)^(n+m) f ⌣ g - (-1)^((n+1)(m+1)) g ⌣ f`. -/
theorem cupOne_coboundary {n m d : ℕ} (hd : d + 1 = n + m) (f : S _⦋n⦌ → A) (g : S _⦋m⦌ → A) :
    cobd (cochainCupI 1 n m d f g) =
      cochainCupI 1 (n + 1) m (d + 1) (cobd f) g +
        (-1 : A) ^ n • cochainCupI 1 n (m + 1) (d + 1) f (cobd g) -
        (-1 : A) ^ (n + m) • cochainCupI 0 n m (d + 1) f g -
        (-1 : A) ^ ((n + 1) * (m + 1)) • cochainCupI 0 m n (d + 1) g f := by
  have e1 : (-1 : A) ^ d = -(-1) ^ (n + m) := by rw [← hd, pow_succ]; ring
  have e2 : (-1 : A) ^ (n * m + n + m) = -(-1) ^ ((n + 1) * (m + 1)) := by
    rw [show (n + 1) * (m + 1) = n * m + n + m + 1 by ring, pow_succ]; ring
  rw [cobd_succ, e1, e2]
  module

/-- The cup-`1` square of a cocycle of even degree is a cocycle. -/
theorem cupOne_self_cocycle_of_even {n m : ℕ} (hn : Even n) (hm : m + 1 = n + n)
    (f : S _⦋n⦌ → A) (hf : cobd f = 0) : cobd (cochainCupI 1 n n m f f) = 0 := by
  have hmo : Odd m := ⟨n - 1, by omega⟩
  have he : Even (n * n + n + n) := ((hn.mul_right n).add hn).add hn
  simp [cobd_succ, hf, hmo.neg_one_pow, he.neg_one_pow]

/-- The coboundary of the cup-`1` square of a cocycle of odd degree is `-2` times its cup
square, so it vanishes modulo 2. -/
theorem cupOne_self_cobd_of_odd {n m : ℕ} (hn : Odd n) (hm : m + 1 = n + n)
    (f : S _⦋n⦌ → A) (hf : cobd f = 0) :
    cobd (cochainCupI 1 n n m f f) = -(2 : A) • cochainCupI 0 n n (m + 1) f f := by
  have hmo : Odd m := ⟨n - 1, by omega⟩
  have ho : Odd (n * n + n + n) := ((hn.mul hn).add_odd hn).add_odd hn
  simp [cobd_succ, hf, hmo.neg_one_pow, ho.neg_one_pow]
  module

/-- The coboundary squares to zero. -/
theorem cobd_cobd {n : ℕ} (w : S _⦋n⦌ → A) : cobd (cobd w) = 0 := by
  funext σ
  simpa [cobd, zsmul_eq_mul] using alternating_faces_sq S n w σ

/-- The class of the cup-`1` square of a cocycle `f` of even degree `k + 1` depends only on the
class of `f`: adding `d a` changes the square by an explicit coboundary. -/
theorem cupOne_self_class (l : ℕ) (f : S _⦋2 * l + 1 + 1⦌ → A) (a : S _⦋2 * l + 1⦌ → A)
    (hf : cobd f = 0) :
    cochainCupI 1 (2 * l + 1 + 1) (2 * l + 1 + 1) (4 * l + 2 + 1) (f + cobd a) (f + cobd a) =
      cochainCupI 1 (2 * l + 1 + 1) (2 * l + 1 + 1) (4 * l + 2 + 1) f f +
        cobd (cochainCupI 1 (2 * l + 1) (2 * l + 1 + 1) (4 * l + 2) a f) +
        cobd (cochainCupI 1 (2 * l + 1 + 1) (2 * l + 1) (4 * l + 2) f a) +
        cobd (cochainCupI 1 (2 * l + 1) (2 * l + 1 + 1) (4 * l + 2) a (cobd a)) +
        cobd (cochainCupI 0 (2 * l + 1) (2 * l + 1) (4 * l + 2) a a) := by
  have h1 : Odd (2 * l + 1) := ⟨l, rfl⟩
  have h2 : Even (2 * l + 1 + 1) := ⟨l + 1, by ring⟩
  have h3 : Even (4 * l + 2) := ⟨2 * l + 1, by ring⟩
  have h4 : Odd ((2 * l + 1) * (2 * l + 1 + 1) + (2 * l + 1) + (2 * l + 1 + 1)) :=
    ((h2.mul_left (2 * l + 1)).add_odd h1).add_even h2
  have h5 : Odd ((2 * l + 1 + 1) * (2 * l + 1) + (2 * l + 1 + 1) + (2 * l + 1)) :=
    ((h2.mul_right (2 * l + 1)).add h2).add_odd h1
  simp only [cobd_succ, cobd_zero, hf, cobd_cobd, map_add, map_zero, LinearMap.add_apply,
    LinearMap.zero_apply, h1.neg_one_pow, h2.neg_one_pow, h3.neg_one_pow, h4.neg_one_pow,
    h5.neg_one_pow]
  module

/-- In a ring with `2 = 0`, as `R/2R`, the class of the cup-`1` square of a cocycle `f` of any
positive degree `k + 1` depends only on the class of `f`. -/
theorem cupOne_self_class_of_two_eq_zero (h2 : (2 : A) = 0) (k : ℕ) (f : S _⦋k + 1⦌ → A)
    (a : S _⦋k⦌ → A) (hf : cobd f = 0) :
    cochainCupI 1 (k + 1) (k + 1) (k + k + 1) (f + cobd a) (f + cobd a) =
      cochainCupI 1 (k + 1) (k + 1) (k + k + 1) f f +
        cobd (cochainCupI 1 k (k + 1) (k + k) a f) +
        cobd (cochainCupI 1 (k + 1) k (k + k) f a) +
        cobd (cochainCupI 1 k (k + 1) (k + k) a (cobd a)) +
        cobd (cochainCupI 0 k k (k + k) a a) := by
  have hneg : (-1 : A) = 1 := by linear_combination -h2
  simp only [cobd_succ, cobd_zero, hf, cobd_cobd, map_add, map_zero, LinearMap.add_apply,
    LinearMap.zero_apply, hneg, one_pow, one_smul]
  have h0 : ∀ (m : ℕ) (x : S _⦋m⦌ → A), x + x = 0 := fun m x => by
    rw [← two_smul A x, h2, zero_smul]
  linear_combination (norm := module)
    (-1 : A) • (h0 _ (cochainCupI 0 k (k + 1) (k + k + 1) a f) +
      h0 _ (cochainCupI 0 (k + 1) k (k + k + 1) f a) +
      h0 _ (cochainCupI 0 k (k + 1) (k + k + 1) a (cobd a)) +
      h0 _ (cochainCupI 0 (k + 1) k (k + k + 1) (cobd a) a))

end Coefficients

end AlgebraicTopology.CochainCupISanity
