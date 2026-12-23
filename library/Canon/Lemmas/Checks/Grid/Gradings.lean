/-
The Maslov and Alexander functions as values of a bilinear form on formal sums of point sets.
-/
import Canon.Grid.Grading
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Maslov and Alexander functions in the plane

Manolescu, Ozsváth, Szabó and Thurston draw a grid state as `n` points of the plane with integer
coordinates and the decorations as points with half-integer coordinates. They define the two
functions by one bilinear form `J` on formal sums of finite point sets, whose value at two sets is
half the number of pairs in which one point lies below and to the left of the other:
`M(x) = J(x - O, x - O) + 1` and `A_c(x) = J(x - (X + O)/2, X_c - O_c) - (n_c - 1)/2`.
The definitions of the library count pairs of points with doubled coordinates and are written out
without `J`. Here they are shown to be the functions of the source.

## Main results

* `existsUnique_form`: there is exactly one bilinear form `J`.
* `maslov_eq`: formula (1) of the source.
* `alexander_eq`: formula (2) of the source.
-/

namespace Checks.GridGradings

open Grid Finsupp

variable {n : ℕ} {J : (Finset (ℝ × ℝ) →₀ ℚ) →ₗ[ℚ] (Finset (ℝ × ℝ) →₀ ℚ) →ₗ[ℚ] ℚ}

open Classical in
/-- The pairs of a point of `A` and a point of `B` which lies above and to the right of it. -/
noncomputable def risingPairs (A B : Finset (ℝ × ℝ)) : Finset ((ℝ × ℝ) × ℝ × ℝ) :=
  (A ×ˢ B).filter fun p => p.1.1 < p.2.1 ∧ p.1.2 < p.2.2

/-- A bilinear form on formal sums of finite sets of points of the plane is the form `J` of the
source if its value at two sets `A` and `B` is `(I(A, B) + I(B, A)) / 2`. -/
def IsForm (J : (Finset (ℝ × ℝ) →₀ ℚ) →ₗ[ℚ] (Finset (ℝ × ℝ) →₀ ℚ) →ₗ[ℚ] ℚ) : Prop :=
  ∀ A B, J (single A 1) (single B 1) = ((risingPairs A B).card + (risingPairs B A).card) / 2

/-- There is exactly one form `J`. -/
theorem existsUnique_form : ∃! J, IsForm J := by
  refine ⟨linearCombination ℚ fun A => linearCombination ℚ fun B =>
    (((risingPairs A B).card + (risingPairs B A).card) / 2 : ℚ), fun A B => ?_, fun J hJ => ?_⟩
  · simp
  · ext A B
    simpa using hJ A B

open Classical in
/-- The points of a grid state in the plane. -/
noncomputable def statePoints (x : Equiv.Perm (Fin n)) : Finset (ℝ × ℝ) :=
  Finset.univ.image fun i : Fin n => (((i : ℕ) : ℝ), ((x i : ℕ) : ℝ))

open Classical in
/-- The decorations `σ` of the columns `s` in the plane. -/
noncomputable def marks (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Finset (ℝ × ℝ) :=
  s.image fun i : Fin n => (((i : ℕ) : ℝ) + 1 / 2, ((σ i : ℕ) : ℝ) + 1 / 2)

/-- The point of the plane with given doubled coordinates. -/
noncomputable def halve (p : ℕ × ℕ) : ℝ × ℝ := ((p.1 : ℝ) / 2, (p.2 : ℝ) / 2)

/-- Halving the coordinates keeps the order of the first coordinates. -/
theorem halve_fst_lt {p q : ℕ × ℕ} : (halve p).1 < (halve q).1 ↔ p.1 < q.1 := by
  simp only [halve, div_lt_div_iff_of_pos_right (two_pos (α := ℝ)), Nat.cast_lt]

/-- Halving the coordinates keeps the order of the second coordinates. -/
theorem halve_snd_lt {p q : ℕ × ℕ} : (halve p).2 < (halve q).2 ↔ p.2 < q.2 := by
  simp only [halve, div_lt_div_iff_of_pos_right (two_pos (α := ℝ)), Nat.cast_lt]

/-- Points with different doubled coordinates are different. -/
theorem halve_injective : Function.Injective halve := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Nat.cast_injective (R := ℝ) ?_) (Nat.cast_injective (R := ℝ) ?_)
  · simpa [halve] using h1
  · simpa [halve] using h2

open Classical in
/-- The points of a state are those that the library records with doubled coordinates. -/
theorem statePoints_eq (x : Equiv.Perm (Fin n)) :
    statePoints x = (statePointsB x).image halve := by
  rw [statePoints, statePointsB, Finset.image_image]
  congr 1
  ext i <;> simp [halve]

open Classical in
/-- The decorations are those that the library records with doubled coordinates. -/
theorem marks_eq (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    marks σ s = (markPoints σ s).image halve := by
  rw [marks, markPoints, Finset.image_image]
  congr 1
  ext i <;> simp [halve] <;> ring

open Classical in
/-- Doubling the coordinates changes no count of pairs. -/
theorem card_risingPairs (A B : Finset (ℕ × ℕ)) :
    (risingPairs (A.image halve) (B.image halve)).card = pairCount A B := by
  rw [pairCount, ← Finset.card_image_of_injective _ (halve_injective.prodMap halve_injective)]
  congr 1
  ext ⟨a, b⟩
  simp only [risingPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
    Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨p, q, hA, rfl⟩, r, s, hB, rfl⟩, h1, h2⟩
    exact ⟨p, q, r, s, ⟨⟨hA, hB⟩, halve_fst_lt.1 h1, halve_snd_lt.1 h2⟩, rfl, rfl⟩
  · rintro ⟨p, q, r, s, ⟨⟨hA, hB⟩, h1, h2⟩, rfl, rfl⟩
    exact ⟨⟨⟨_, _, hA, rfl⟩, _, _, hB, rfl⟩, halve_fst_lt.2 h1, halve_snd_lt.2 h2⟩

open Classical in
/-- The value of `J` at two sets with doubled coordinates. -/
theorem IsForm.apply_image (hJ : IsForm J) (A B : Finset (ℕ × ℕ)) :
    J (single (A.image halve) 1) (single (B.image halve) 1) = (symPairCount A B : ℚ) / 2 := by
  rw [hJ, card_risingPairs, card_risingPairs, symPairCount]
  push_cast
  rfl

/-- Formula (1) of the source: `M(x) = J(x - O, x - O) + 1`. -/
theorem maslov_eq (hJ : IsForm J) (G : Diagram n) (x : Equiv.Perm (Fin n)) :
    (G.maslov x : ℚ) =
      J (single (statePoints x) 1 - single (marks G.O Finset.univ) 1)
        (single (statePoints x) 1 - single (marks G.O Finset.univ) 1) + 1 := by
  rw [statePoints_eq, marks_eq]
  simp only [map_sub, LinearMap.sub_apply, hJ.apply_image, Diagram.maslov, symPairCount]
  push_cast
  ring

/-- Formula (2) of the source: `A_c(x) = J(x - (X + O)/2, X_c - O_c) - (n_c - 1)/2`. -/
theorem alexander_eq (hJ : IsForm J) (G : Diagram n) (x : Equiv.Perm (Fin n)) (c : G.Component) :
    G.alexander x c =
      J (single (statePoints x) 1 -
          (1 / 2 : ℚ) • (single (marks G.X Finset.univ) 1 + single (marks G.O Finset.univ) 1))
        (single (marks G.X (G.columns c)) 1 - single (marks G.O (G.columns c)) 1)
      - (G.numO c - 1) / 2 := by
  simp only [statePoints_eq, marks_eq]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hJ.apply_image, Diagram.alexander, Rat.mkRat_eq_div]
  push_cast
  ring

end Checks.GridGradings
