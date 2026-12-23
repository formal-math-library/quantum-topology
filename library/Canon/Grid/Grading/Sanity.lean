/-
Tests for the Maslov and Alexander functions of a grid diagram.
-/
import Canon.Grid.Grading
import Canon.Grid.Rect
import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests for `Grid.Diagram.maslov` and `Grid.Diagram.alexander`

Values on the `2 × 2` unknot, the `5 × 5` trefoil, the `4 × 4` Hopf link and unlink; the value
`1 - n` of the Maslov function on the generator at the lower left corners of the `O`-squares; the
change of both functions across an empty rectangle, for every grid diagram, which determines the
Maslov function and determines each Alexander function up to a constant; their independence of
the place where the torus is cut open and their invariance under the reflection in the diagonal
and the half turn, for every grid diagram; their behaviour under the quarter turn and the
exchange of the two kinds of markings, for every grid diagram; integrality of the Alexander
function on the diagrams of knots and half-integrality on all diagrams, of every grid number;
the signed count of the generators of the trefoil diagram, which is the Alexander polynomial of
the trefoil times `(1 - t⁻¹) ^ 4`.
-/

namespace Grid

namespace Diagram

open Equiv

variable {n : ℕ}

/-! ### The auxiliary count `I(A, B)` -/

/-- A point below and to the left of another one is counted once. -/
theorem pairCount_lower_left : pairCount {(0, 0)} {(1, 1)} = 1 := by decide

/-- The count is not symmetric: the first point has to be the lower left one. -/
theorem pairCount_upper_right : pairCount {(1, 1)} {(0, 0)} = 0 := by decide

/-- Two points on one horizontal line are not counted: both inequalities are strict. -/
theorem pairCount_same_height : pairCount {(0, 0)} {(1, 0)} = 0 := by decide

/-- Two points on one vertical line are not counted. -/
theorem pairCount_same_abscissa : pairCount {(0, 0)} {(0, 1)} = 0 := by decide

/-- Three points on a rising diagonal: three increasing pairs. -/
theorem pairCount_diagonal :
    pairCount {(0, 0), (1, 1), (2, 2)} {(0, 0), (1, 1), (2, 2)} = 3 := by decide

/-- Three points on a falling diagonal: no increasing pair. -/
theorem pairCount_antidiagonal :
    pairCount {(0, 2), (1, 1), (2, 0)} {(0, 2), (1, 1), (2, 0)} = 0 := by decide

/-- The count `I(A, B)` for two families of points indexed by `Fin n` is a count of pairs of
indices. -/
theorem pairCount_image_image (f g : Fin n → ℕ × ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    pairCount (Finset.univ.image f) (Finset.univ.image g) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p => (f p.1).1 < (g p.2).1 ∧ (f p.1).2 < (g p.2).2).card := by
  unfold pairCount
  symm
  apply Finset.card_bij (fun p _ => (f p.1, g p.2))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, hp⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hf h.1) (hg h.2)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
      true_and] at hab
    obtain ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, h⟩ := hab
    exact ⟨(i, j), by simpa using h, rfl⟩

/-! ### Values of the Maslov function -/

/-- On the `2 × 2` diagram of the unknot (`O`s on the diagonal) the two generators have Maslov
gradings `-1` and `0`. -/
theorem maslov_unknot_one : (mk 1 (swap 0 1) (by decide) : Diagram 2).maslov 1 = -1 := by decide

theorem maslov_unknot_swap :
    (mk 1 (swap 0 1) (by decide) : Diagram 2).maslov (swap 0 1) = 0 := by decide

/-- On the `5 × 5` diagram of the trefoil with the `O`s on the diagonal and the `X`s two rows
higher, the generator at the lower left corners of the `O`-squares has Maslov grading `-4`. -/
theorem maslov_trefoil_O :
    (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).maslov 1 = -4 := by decide

/-- On the same diagram the generator at the lower left corners of the `X`-squares has Maslov
grading `2`. -/
theorem maslov_trefoil_X :
    (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).maslov (finRotate 5 ^ 2) = 2 := by decide

/-- On the `4 × 4` diagram of the Hopf link the generator at the lower left corners of the
`X`-squares has Maslov grading `1`. -/
theorem maslov_hopf_X :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).maslov (finRotate 4 ^ 2) = 1 := by decide

/-- The generator `x₀` whose points are the lower left corners of the squares decorated by an `O`
has Maslov grading `1 - n`. -/
theorem maslov_O (G : Diagram n) : G.maslov G.O = 1 - n := by
  have hs : Function.Injective (fun i : Fin n => (2 * (i : ℕ), 2 * (G.O i : ℕ))) := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  have hm : Function.Injective (fun i : Fin n => (2 * (i : ℕ) + 1, 2 * (G.O i : ℕ) + 1)) := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ G.O p.1 < G.O p.2
    with hS
  set D := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2 with hD
  have e1 : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => 2 * (p.1 : ℕ) < 2 * (p.2 : ℕ) ∧ 2 * (G.O p.1 : ℕ) < 2 * (G.O p.2 : ℕ)) = S := by
    apply Finset.filter_congr
    intro p _
    simp only [Fin.lt_def]
    omega
  have e2 : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => 2 * (p.1 : ℕ) < 2 * (p.2 : ℕ) + 1 ∧ 2 * (G.O p.1 : ℕ) < 2 * (G.O p.2 : ℕ) + 1) =
        S ∪ D := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hS, hD]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p.1 = p.2
      · exact Or.inr h
      · refine Or.inl ⟨lt_of_le_of_ne (by rw [Fin.le_def]; omega) h, lt_of_le_of_ne
          (by rw [Fin.le_def]; omega) fun h' => h (G.O.injective h')⟩
    · rintro (⟨h1, h2⟩ | h)
      · rw [Fin.lt_def] at h1 h2; omega
      · rw [h]; omega
  have e3 : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => 2 * (p.1 : ℕ) + 1 < 2 * (p.2 : ℕ) ∧ 2 * (G.O p.1 : ℕ) + 1 < 2 * (G.O p.2 : ℕ)) =
        S := by
    apply Finset.filter_congr
    intro p _
    simp only [Fin.lt_def]
    omega
  have e4 : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => 2 * (p.1 : ℕ) + 1 < 2 * (p.2 : ℕ) + 1 ∧
        2 * (G.O p.1 : ℕ) + 1 < 2 * (G.O p.2 : ℕ) + 1) = S := by
    apply Finset.filter_congr
    intro p _
    simp only [Fin.lt_def]
    omega
  have hdisj : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [hS, hD, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    exact absurd hp' (ne_of_lt hp.1)
  have hcard : D.card = n := by
    have : D = (Finset.univ : Finset (Fin n)).image fun i => (i, i) := by
      ext p
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨p.1, Prod.ext rfl h⟩
      · rintro ⟨i, rfl⟩; rfl
    rw [this, Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1)]
    simp
  unfold maslov symPairCount statePointsB markPoints
  rw [pairCount_image_image _ _ hs hs, pairCount_image_image _ _ hs hm,
    pairCount_image_image _ _ hm hs, pairCount_image_image _ _ hm hm]
  simp only [e1, e2, e3, e4, Finset.card_union_of_disjoint hdisj, hcard]
  push_cast
  ring

/-! ### Values of the Alexander function -/

/-- On the `2 × 2` diagram of the unknot the two generators have Alexander gradings `-1` and
`0`. -/
theorem alexander_unknot_one (c : (mk 1 (swap 0 1) (by decide) : Diagram 2).Component) :
    (mk 1 (swap 0 1) (by decide) : Diagram 2).alexander 1 c = -1 := by
  revert c; decide

theorem alexander_unknot_swap (c : (mk 1 (swap 0 1) (by decide) : Diagram 2).Component) :
    (mk 1 (swap 0 1) (by decide) : Diagram 2).alexander (swap 0 1) c = 0 := by
  revert c; decide

/-- On the `5 × 5` diagram of the trefoil the generator at the lower left corners of the
`X`-squares has Alexander grading `1`, the genus of the trefoil. -/
theorem alexander_trefoil_X (c : (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).Component) :
    (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).alexander (finRotate 5 ^ 2) c = 1 := by
  revert c; decide

/-- On the same diagram the generator at the lower left corners of the `O`-squares has Alexander
grading `-5`. -/
theorem alexander_trefoil_O (c : (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).Component) :
    (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).alexander 1 c = -5 := by
  revert c; decide

/-- On the `4 × 4` diagram of the Hopf link the Alexander gradings are half-integers: the
generator at the lower left corners of the `X`-squares has grading `1/2` for both components. -/
theorem alexander_hopf_X (c : (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).Component) :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander (finRotate 4 ^ 2) c =
      mkRat 1 2 := by
  revert c; decide

/-- On the same diagram the generator at the lower left corners of the `O`-squares has grading
`-3/2` for both components. -/
theorem alexander_hopf_O (c : (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).Component) :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander 1 c = mkRat (-3) 2 := by
  revert c; decide

/-- The two components of the Hopf diagram are told apart: the generator `(1, 0, 3, 2)` has
grading `1/2` for the component through column `0` and `-3/2` for the one through column `1`. -/
theorem alexander_hopf_swaps :
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander (swap 0 1 * swap 2 3)
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 0) = mkRat 1 2 ∧
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander (swap 0 1 * swap 2 3)
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 1) = mkRat (-3) 2 := by
  decide

/-- On the `4 × 4` diagram of the two-component unlink made of two `2 × 2` blocks the Alexander
gradings are integers: the generator at the lower left corners of the `O`-squares has grading
`-1` for both components. -/
theorem alexander_unlink_O
    (c : (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).Component) :
    (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).alexander 1 c = -1 := by
  revert c; decide

/-- The trefoil diagram has exactly one generator of Alexander grading `1` and five of Alexander
grading `0`. -/
theorem card_alexander_trefoil :
    (Finset.univ.filter fun x : Perm (Fin 5) =>
      (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).alexander x
        ((mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).comp 0) = 1).card = 1 ∧
    (Finset.univ.filter fun x : Perm (Fin 5) =>
      (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).alexander x
        ((mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).comp 0) = 0).card = 5 := by
  decide +kernel

/-! ### Empty rectangles -/

/-- Lemma 2.5 of the source, for every grid diagram: across an empty rectangle `r` from the state
`x` to the state `y` the Maslov function satisfies `M(x) = M(y) + 1 - 2 #(O ∩ r)`. -/
theorem maslov_emptyRect (G : Diagram n) (r : EmptyRectB n) :
    G.maslov r.src = G.maslov r.tgt + 1 - 2 * ∑ i, r.rect.chain (i, G.O i) :=
  G.maslov_src r

/-- For every grid diagram: across an empty rectangle `r` from the state `x` to the state `y`
the Alexander function of the component `c` changes by the number of `X`s of `c` in `r` minus the
number of `O`s of `c` in `r`. -/
theorem alexander_emptyRect (G : Diagram n) (r : EmptyRectB n) (c : G.Component) :
    G.alexander r.src c - G.alexander r.tgt c =
      ((∑ j ∈ G.columns c, (r.rect.chain (j, G.X j) - r.rect.chain (j, G.O j)) : ℤ) : ℚ) :=
  G.alexander_src_sub_tgt r c

/-- The Maslov function is the only function on the generators that has the value `1 - n` on
`x₀` and changes as in Lemma 2.5 across every empty rectangle: the generators are connected by
empty rectangles. Neither condition mentions the place where the torus is cut open. -/
theorem maslov_unique (G : Diagram n) (f : Perm (Fin n) → ℤ) (h₀ : f G.O = 1 - n)
    (h : ∀ r : EmptyRectB n, f r.src = f r.tgt + 1 - 2 * ∑ i, r.rect.chain (i, G.O i))
    (x : Perm (Fin n)) : f x = G.maslov x := by
  have key := eq_of_forall_emptyRect (fun y => f y - G.maslov y)
    (fun r => by rw [h r, G.maslov_emptyRect r]; ring) x G.O
  rw [h₀, G.maslov_O] at key
  linarith

/-- The Alexander function of a component is determined up to an additive constant by its
change across empty rectangles. -/
theorem alexander_unique (G : Diagram n) (c : G.Component) (f : Perm (Fin n) → ℚ)
    (h : ∀ r : EmptyRectB n, f r.src - f r.tgt =
      ((∑ j ∈ G.columns c, (r.rect.chain (j, G.X j) - r.rect.chain (j, G.O j)) : ℤ) : ℚ))
    (x y : Perm (Fin n)) : f x - G.alexander x c = f y - G.alexander y c :=
  eq_of_forall_emptyRect (fun z => f z - G.alexander z c)
    (fun r => by linarith [h r, G.alexander_emptyRect r c]) x y

/-- The two formulas on an example: the rectangle of the `2 × 2` diagram of the unknot from the
identity state to the other state whose lower left corner is the point `(0, 0)` contains the `O`
of column `0` and no `X`; across it the Maslov function and the Alexander function both rise by
one, so that the term `U₀ y` of the differential of `x` has the Maslov grading of `x` minus
one and the Alexander grading of `x`. -/
theorem maslov_alexander_emptyRect_unknot
    (c : (mk 1 (swap 0 1) (by decide) : Diagram 2).Component) :
    ∃ r : EmptyRectB 2, r.src = 1 ∧ r.tgt = swap 0 1 ∧ r.rect.left = 0 ∧ r.rect.bottom = 0 ∧
      ∑ i, r.rect.chain (i, (1 : Perm (Fin 2)) i) = 1 ∧
      ∑ i, r.rect.chain (i, swap (0 : Fin 2) 1 i) = 0 ∧
      (mk 1 (swap 0 1) (by decide) : Diagram 2).maslov r.tgt =
        (mk 1 (swap 0 1) (by decide) : Diagram 2).maslov r.src + 1 ∧
      (mk 1 (swap 0 1) (by decide) : Diagram 2).alexander r.tgt c =
        (mk 1 (swap 0 1) (by decide) : Diagram 2).alexander r.src c + 1 := by
  revert c
  decide +kernel

/-! ### Independence of the cut -/

/-- Lemma 2.4 of the source for the vertical cut, for every grid diagram: moving the leftmost
column of a diagram and of a generator to the far right does not change the Maslov function. -/
theorem maslov_rotate_columns (G G' : Diagram n) (hO : G'.O = G.O * finRotate n)
    (x : Perm (Fin n)) : G'.maslov (x * finRotate n) = G.maslov x :=
  maslov_mul_finRotate G G' hO x

/-- Lemma 2.4 of the source for the horizontal cut, for every grid diagram: moving the top row
of a diagram and of a generator to the bottom does not change the Maslov function. -/
theorem maslov_rotate_rows (G G' : Diagram n) (hO : G'.O = finRotate n * G.O)
    (x : Perm (Fin n)) : G'.maslov (finRotate n * x) = G.maslov x :=
  maslov_finRotate_mul G G' hO x

/-- Lemma 2.6 of the source for the vertical cut, for every grid diagram and every component of
its link: moving the leftmost column of a diagram and of a generator to the far right does not
change the Alexander function of the component. -/
theorem alexander_rotate_columns (G G' : Diagram n) (hO : G'.O = G.O * finRotate n)
    (hX : G'.X = G.X * finRotate n) (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander (x * finRotate n) (G'.comp i) = G.alexander x (G.comp (finRotate n i)) :=
  alexander_mul_finRotate G G' hO hX x i

/-- Lemma 2.6 of the source for the horizontal cut, for every grid diagram and every component
of its link: moving the top row of a diagram and of a generator to the bottom does not change
the Alexander function of the component. -/
theorem alexander_rotate_rows (G G' : Diagram n) (hO : G'.O = finRotate n * G.O)
    (hX : G'.X = finRotate n * G.X) (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander (finRotate n * x) (G'.comp i) = G.alexander x (G.comp i) :=
  alexander_finRotate_mul G G' hO hX x i

/-- Lemmas 2.4 and 2.6 of the source in the form of the grid move "cyclic permutation": when the
rows of a diagram and of a generator are moved up by `a` and their columns left by `b`, cyclically,
neither function changes; the component of the column `i` of the new diagram is the component of
the column `i + b` of the old one. -/
theorem maslov_alexander_cyclic_permutation (G G' : Diagram n) (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (hX : G'.X = finCycle a * G.X * finCycle b)
    (x : Perm (Fin n)) (i : Fin n) :
    G'.maslov (finCycle a * x * finCycle b) = G.maslov x ∧
      G'.alexander (finCycle a * x * finCycle b) (G'.comp i) =
        G.alexander x (G.comp (finCycle b i)) :=
  ⟨maslov_finCycle G G' a b hO x, alexander_finCycle G G' a b hO hX x i⟩

/-! ### Symmetries -/

/-- Reflecting a diagram and a generator in the diagonal (exchanging the two coordinates) changes
neither the Maslov nor the Alexander function, for every grid diagram and every component. -/
theorem maslov_alexander_transpose (G G' : Diagram n) (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (x : Perm (Fin n)) (i : Fin n) : G'.maslov x⁻¹ = G.maslov x ∧
      G'.alexander x⁻¹ (G'.comp (G.O i)) = G.alexander x (G.comp i) :=
  ⟨maslov_inv G G' hO x, alexander_inv G G' hO hX x i⟩

/-- Turning a diagram and a generator by a half turn changes neither the Maslov nor the
Alexander function, for every grid diagram and every component: the square in column `i` and row
`j` goes to the square in column `n - 1 - i` and row `n - 1 - j`, and the point `(i, j)` of a
generator to the point `(-i, -j)`, coordinates being taken modulo the grid number. -/
theorem maslov_alexander_half_turn (G G' : Diagram n)
    (hO : G'.O = Fin.revPerm * G.O * Fin.revPerm) (hX : G'.X = Fin.revPerm * G.X * Fin.revPerm)
    (x : Perm (Fin n)) (i : Fin n) :
    G'.maslov (Equiv.neg (Fin n) * x * Equiv.neg (Fin n)) = G.maslov x ∧
      G'.alexander (Equiv.neg (Fin n) * x * Equiv.neg (Fin n)) (G'.comp i) =
        G.alexander x (G.comp (Fin.rev i)) :=
  ⟨maslov_half_turn G G' hO x, alexander_half_turn G G' hO hX x i⟩

/-- The diagram of the Hopf link is its own reflection in the diagonal, and its Alexander
functions do not change when a generator is reflected. -/
theorem alexander_transpose_hopf : ∀ (x : Perm (Fin 4)) (i : Fin 4),
    (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander x⁻¹
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp i) =
      (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander x
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp i) := by
  decide +kernel

/-- Turning a diagram by a quarter turn, which gives a diagram of the mirror image, changes the
signs of the symmetrised functions `M + (n - 1) / 2` and `A + (n_c - 1) / 2`, for every grid
diagram of positive grid number and every component `c`, where `n_c` is the number of `O`s on
`c`: the square in column `i` and row `j` goes to the square in column `n - 1 - j` and row `i`,
and the point `(i, j)` of a generator to the point `(-j, i)`, coordinates being taken modulo the
grid number.  (The grid number is written `n + 1` here.) -/
theorem maslov_alexander_quarter_turn (G G' : Diagram (n + 1))
    (hO : G'.O = G.O⁻¹ * Fin.revPerm) (hX : G'.X = G.X⁻¹ * Fin.revPerm)
    (x : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    G'.maslov (x⁻¹ * Equiv.neg (Fin (n + 1))) = -G.maslov x - n ∧
      G'.alexander (x⁻¹ * Equiv.neg (Fin (n + 1))) (G'.comp (Fin.rev (G.O i))) =
        -G.alexander x (G.comp i) - ((G.numO (G.comp i) : ℚ) - 1) :=
  ⟨maslov_quarter_turn G G' hO x, alexander_quarter_turn G G' hO hX x i⟩

/-! ### Exchanging the two kinds of markings -/

/-- Exchanging the two kinds of markings, which reverses the orientation of the link, changes the
sign of the symmetrised Alexander function `A + (n_c - 1) / 2` of every component `c`, where `n_c`
is the number of `O`s on `c`: for every grid diagram. -/
theorem alexander_exchange (G G' : Diagram n) (hO : G'.O = G.X) (hX : G'.X = G.O)
    (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander x (G'.comp i) = -G.alexander x (G.comp i) - ((G.numO (G.comp i) : ℚ) - 1) :=
  alexander_of_exchange G G' hO hX x i

/-- Exchanging the two kinds of markings on one component of the Hopf link only (the one through
the columns `0` and `2`): the symmetrised Alexander function `A + 1 / 2` of that component changes
its sign, and the Alexander function of the other component does not change. -/
theorem alexander_exchange_component_hopf : ∀ x : Perm (Fin 4),
    (mk (swap 0 2) (swap 1 3) (by decide) : Diagram 4).alexander x
        ((mk (swap 0 2) (swap 1 3) (by decide) : Diagram 4).comp 0) + mkRat 1 2 =
      -((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander x
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 0) + mkRat 1 2) ∧
    (mk (swap 0 2) (swap 1 3) (by decide) : Diagram 4).alexander x
        ((mk (swap 0 2) (swap 1 3) (by decide) : Diagram 4).comp 1) =
      (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander x
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 1) := by
  decide +kernel

/-- Under the same exchange on one component of the Hopf link the Maslov function changes by
`-2 (A + 1 / 2) - 1`, where `A` is the Alexander function of that component and `-1` is the
linking number of the two components. -/
theorem maslov_exchange_component_hopf : ∀ x : Perm (Fin 4),
    (((mk (swap 0 2) (swap 1 3) (by decide) : Diagram 4).maslov x -
        (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).maslov x : ℤ) : ℚ) =
      -2 * ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander x
        ((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).comp 0) + mkRat 1 2) - 1 := by
  decide +kernel

/-- Exchanging the two kinds of markings changes the Maslov function by twice the sum of the
Alexander functions of the components plus `n - ℓ`, for `ℓ` components: for every grid
diagram. -/
theorem maslov_sub_maslov_exchange (G G' : Diagram n) (hO : G'.O = G.X) (x : Perm (Fin n)) :
    ((G.maslov x - G'.maslov x : ℤ) : ℚ) =
      2 * ∑ c, G.alexander x c + ((n : ℚ) - Fintype.card G.Component) :=
  maslov_sub_maslov_of_exchange G G' hO x

/-- The same relation on the diagram of the Hopf link, of grid number four with two
components. -/
theorem maslov_sub_maslov_exchange_hopf : ∀ x : Perm (Fin 4),
    (((mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).maslov x -
      (mk (finRotate 4 ^ 2) 1 (by decide) : Diagram 4).maslov x : ℤ) : ℚ) =
      2 * ∑ c, (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).alexander x c + 2 := by
  decide +kernel

/-! ### Integrality -/

/-- The Alexander function of a grid diagram of a knot, of any grid number, takes integer
values. -/
theorem alexander_knot_integral (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (x : Perm (Fin n)) (c : G.Component) : ∃ a : ℤ, G.alexander x c = a :=
  G.exists_int_alexander hG x c

/-- The values of the Alexander function are half-integers: twice the Alexander function of any
component of any grid diagram, of any grid number, is an integer. -/
theorem alexander_half_integral (G : Diagram n) (x : Perm (Fin n)) (c : G.Component) :
    ∃ a : ℤ, 2 * G.alexander x c = a :=
  G.exists_int_two_mul_alexander x c

/-! ### The signed count of generators -/

/-- The generators of the trefoil diagram, counted with the sign `(-1) ^ M` in each Alexander
grading `1 - a` for `a = 0, …, 6`: the coefficients of `(1 - t⁻¹) ^ 4 * (t - 1 + t⁻¹)`, the
product of the Alexander polynomial of the trefoil with `(1 - t⁻¹) ^ (n - 1)`. -/
theorem sum_sign_maslov_trefoil :
    (∑ x : Perm (Fin 5), fun a : Fin 7 =>
      if (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).alexander x
          ((mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).comp 0) = 1 - (a : ℕ) then
        (-1 : ℤ) ^ ((mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).maslov x).natAbs
      else 0) = ![1, -5, 11, -14, 11, -5, 1] := by
  set_option maxRecDepth 100000 in decide +kernel

end Diagram

end Grid
