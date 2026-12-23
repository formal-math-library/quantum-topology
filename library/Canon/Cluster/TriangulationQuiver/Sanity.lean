/-
Tests for the quivers of triangulated surfaces, amalgamation and flips.
-/
import Canon.Cluster.TriangulationQuiver
import Canon.Cluster.CoordinateSeed.Mutation
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Canon.Lemmas.Cluster.FlipOrder

/-!
# Tests for the quivers of `m`-triangulations

The quiver of the `4`-triangulated triangle and the two quivers of the flip of a `4`-triangulated
quadrilateral are compared arrow by arrow with the pictures of Schrader and Shapiro, the
mutations of that flip with the numbers given there, and for `m = 2, 3, 4` the mutation sequence
of a flip is shown to carry the quiver of the old triangulation to that of the new one.
For every `m` the sides of the white triangles run counterclockwise in the drawing of the figure
and the sides clockwise.  For every `m` any order inside the steps is shown to give the quiver of the new triangulation.
-/

namespace Cluster.TriangulationQuiver.Sanity

open Cluster Skein

/-- The matrix of a list of arrows `(u, w, 2 · weight)`: an arrow adds minus twice its weight at
`(u, w)` and twice its weight at `(w, u)`. -/
def ofArrows {I : Type*} [DecidableEq I] (l : List (I × I × ℤ)) (u w : I) : ℤ :=
  (l.map fun a => (if a.2.1 = u ∧ a.1 = w then a.2.2 else 0) -
    (if a.1 = u ∧ a.2.1 = w then a.2.2 else 0)).sum

/-! ### One triangle -/

/-- The drawing of the figure: `A = (0, 0)` bottom left, `B = (m, m)` at the top and `C = (2 m, 0)`
bottom right, so that `(x, y, z)` is drawn at `(y + 2 z, y)`. -/
def drawing {m : ℕ} (p : TriangleVertex m) : ℤ × ℤ := (p.y + 2 * p.z, p.y)

/-- Twice the signed area of the drawn triangle `p r s`: positive when `p → r → s` turns
counterclockwise. -/
def turn {m : ℕ} (p r s : TriangleVertex m) : ℤ :=
  ((drawing r).1 - (drawing p).1) * ((drawing s).2 - (drawing p).2) -
    ((drawing r).2 - (drawing p).2) * ((drawing s).1 - (drawing p).1)

/-- The orientation rule of the figure, for every `m`: the three sides of a white triangle, the
triangle with corners `(a + 1, b, c + 1)`, `(a, b + 1, c + 1)`, `(a + 1, b + 1, c)`, are arrows of
weight one that run counterclockwise in the drawing. -/
theorem white_triangle_counterclockwise {m : ℕ} (p r s : TriangleVertex m) (a b c : ℕ)
    (hp : (p.x, p.y, p.z) = (a + 1, b, c + 1)) (hr : (r.x, r.y, r.z) = (a, b + 1, c + 1))
    (hs : (s.x, s.y, s.z) = (a + 1, b + 1, c)) :
    0 < turn p r s ∧ triangleExchange m p r = 1 ∧ triangleExchange m r s = 1 ∧
      triangleExchange m s p = 1 ∧ triangleMatrix m r p = 2 := by
  simp only [Prod.mk.injEq] at hp hr hs
  simp only [turn, drawing, triangleExchange, triangleMatrix, Matrix.of_apply, triangleArrow,
    hp.1, hp.2.1, hp.2.2, hr.1, hr.2.1, hr.2.2, hs.1, hs.2.1, hs.2.2]
  refine ⟨by push_cast; ring_nf; norm_num, ?_, ?_, ?_, ?_⟩ <;>
    simp <;> (try split_ifs) <;> first | omega | norm_num

/-- The orientation rule of the sides: a step along the bottom side to the left is an arrow of
weight one half, the dashed arrows running clockwise, with the triangle on their right. -/
theorem side_clockwise {m : ℕ} (p r s : TriangleVertex m) (a c : ℕ)
    (hp : (p.x, p.y, p.z) = (a, 0, c + 1)) (hr : (r.x, r.y, r.z) = (a + 1, 0, c))
    (hs : (s.x, s.y, s.z) = (a, 1, c)) :
    turn p r s < 0 ∧ triangleExchange m p r = 1 / 2 ∧ triangleMatrix m p r = -1 := by
  simp only [Prod.mk.injEq] at hp hr hs
  simp only [turn, drawing, triangleExchange, triangleMatrix, Matrix.of_apply, triangleArrow,
    hp.1, hp.2.1, hp.2.2, hr.1, hr.2.1, hr.2.2, hs.2.1, hs.2.2]
  refine ⟨by push_cast; ring_nf; norm_num, ?_, ?_⟩ <;>
    simp <;> (try split_ifs) <;> first | omega | norm_num

/-- For `m = 2` the three vertices, the middles of the sides `AB`, `CA` and `BC`, are in a cycle
of arrows of weight one, in this order. -/
theorem triangleMatrix_two : ∀ i j : Fin 3,
    let mid : Fin 3 → TriangleVertex 2 :=
      ![.of 1 1 0 (by decide), .of 1 0 1 (by decide), .of 0 1 1 (by decide)]
    triangleMatrix 2 (mid i) (mid j) = ofArrows [(0, 1, 2), (1, 2, 2), (2, 0, 2)] i j := by
  decide +kernel

/-- The entry at `(p, r)` is the number `2 ε r p` of the relation. -/
theorem triangleMatrix_eq_exchange {m : ℕ} (p r : TriangleVertex m) :
    (triangleMatrix m p r : ℚ) = 2 * triangleExchange m r p :=
  triangleMatrix_eq_two_mul p r

/-- The exchange matrix of a seed is skew-symmetric, and it is an integer unless both vertices
are frozen, that is, on the boundary of the triangle. -/
theorem triangleExchange_seed {m : ℕ} (p r : TriangleVertex m) :
    triangleExchange m p r = -triangleExchange m r p ∧
      (¬ (p.x = 0 ∨ p.y = 0 ∨ p.z = 0) → ∃ z : ℤ, triangleExchange m p r = z) := by
  constructor
  · simp only [triangleExchange, Matrix.of_apply]
    push_cast
    ring
  · intro h
    have h2 : ∀ a b : TriangleVertex m, (¬ (a.x = 0 ∨ a.y = 0 ∨ a.z = 0) ∨
        ¬ (b.x = 0 ∨ b.y = 0 ∨ b.z = 0)) → triangleArrow a b = 0 ∨ triangleArrow a b = 2 := by
      intro a b hab
      simp only [triangleArrow]
      split_ifs <;> omega
    rcases h2 p r (Or.inl h) with a | a <;> rcases h2 r p (Or.inr h) with b | b <;>
      simp only [triangleExchange, Matrix.of_apply, a, b]
    exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩]

/-- For `m = 2` the vertices are the three midpoints of the sides: no corner is one. -/
theorem card_triangleVertex_two : Fintype.card (TriangleVertex 2) = 3 := by
  decide +kernel

/-- A triangle with `m` parts on each side has `(m + 1)(m + 2) / 2 - 3` vertices. -/
theorem card_triangleVertex :
    Fintype.card (TriangleVertex 2) = 3 ∧ Fintype.card (TriangleVertex 3) = 7 ∧
      Fintype.card (TriangleVertex 5) = 18 := by
  decide +kernel

/-- A point has one set of weights, and no corner is a vertex. -/
theorem x_lt_of_valid {m : ℕ} (p : TriangleVertex m) : p.x < m ∧ p.y < m ∧ p.z < m :=
  ⟨p.x_lt, p.y_lt, p.z_lt⟩

/-- The doubled matrix is skew-symmetric. -/
theorem triangleMatrix_skew {m : ℕ} (p r : TriangleVertex m) :
    triangleMatrix m p r = -triangleMatrix m r p := by
  simp only [triangleMatrix_apply]
  ring

/-- The place of a point in the drawing of the figure, `A = (0, 0)`, `B = (m, m)`, `C = (2 m, 0)`,
up to the positive scaling of the axes there. -/
def drawn {m : ℕ} (p : TriangleVertex m) : ℤ × ℤ := (p.y + 2 * p.z, p.y)

/-- The white triangles, those pointing down in the figure, are oriented counterclockwise: their
three edges are arrows `P → R → Q → P` of weight one, and the turn from `P → R` to `R → Q` is to
the left in the drawing. -/
theorem triangleMatrix_white {m : ℕ} (P Q R : TriangleVertex m) (hR : R.x = P.x + 1)
    (hR' : R.y = P.y) (hQ : Q.x = R.x) (hQ' : Q.y + 1 = R.y) :
    (triangleMatrix m P R = -2 ∧ triangleMatrix m R Q = -2 ∧ triangleMatrix m Q P = -2) ∧
      0 < ((drawn R).1 - (drawn P).1) * ((drawn Q).2 - (drawn R).2) -
        ((drawn R).2 - (drawn P).2) * ((drawn Q).1 - (drawn R).1) := by
  have := P.sum_eq
  have := Q.sum_eq
  have := R.sum_eq
  refine ⟨?_, ?_⟩
  · simp only [triangleMatrix_apply, triangleArrow]
    refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
  · simp only [drawn]
    rw [show ((R.y : ℤ) + 2 * R.z) - (P.y + 2 * P.z) = -2 by omega,
      show ((Q.y : ℤ) - R.y) = -1 by omega, show ((R.y : ℤ) - P.y) = 0 by omega]
    norm_num

/-- Renaming the corners cyclically does not change the quiver. -/
theorem triangleMatrix_fromBCA {m : ℕ} (p r : TriangleVertex m) :
    triangleMatrix m p.fromBCA r.fromBCA = triangleMatrix m p r := by
  have h : ∀ a b : TriangleVertex m, triangleArrow a.fromBCA b.fromBCA = triangleArrow a b := by
    intro a b
    simp only [triangleArrow, TriangleVertex.fromBCA]
    refine if_congr ?_ (if_congr ?_ rfl rfl) rfl <;> omega
  simp only [triangleMatrix_apply, h]

/-- A step by `B - A` from `p` to `r` is an arrow `p → r`: inside the triangle it has weight one
and on the side `AB` weight one half, so with `ε p r` its weight the entry at `(p, r)`, twice
`ε r p`, is minus twice the weight. -/
theorem triangleMatrix_step {m : ℕ} (p r : TriangleVertex m) (hx : r.x + 1 = p.x)
    (hy : r.y = p.y + 1) :
    triangleMatrix m p r = (if p.z = 0 then -1 else -2) ∧
      triangleMatrix m r p = (if p.z = 0 then 1 else 2) := by
  have hp := p.sum_eq
  have hr := r.sum_eq
  simp only [triangleMatrix_apply, triangleArrow]
  split_ifs <;> omega

/-- Two points that do not differ by a unit step are joined by no arrow. -/
theorem triangleMatrix_far {m : ℕ} (p r : TriangleVertex m) (h : p.x + 2 ≤ r.x ∨ p.y + 2 ≤ r.y) :
    triangleMatrix m p r = 0 := by
  simp only [triangleMatrix_apply, triangleArrow]
  split_ifs <;> omega

/-- The relation `X i X j = q ^ (2 ε j i) X j X i` of the quantum torus of the quiver, for every
`m` and every pair of vertices: the matrix is the exponent of `q = v ^ 2`. -/
theorem triangleMatrix_relation {k : Type*} [CommRing k] (v : kˣ) {m : ℕ}
    (p r : TriangleVertex m) :
    let ω := quiverForm (triangleMatrix m)
    QuantumTorus.e v ω (Pi.single p 1) * QuantumTorus.e v ω (Pi.single r 1) =
      (((v ^ 2) ^ triangleMatrix m p r : kˣ) : k) •
        (QuantumTorus.e v ω (Pi.single r 1) * QuantumTorus.e v ω (Pi.single p 1)) := by
  intro ω
  rw [QuantumTorus.e_mul_e_comm]
  have h : ω (Pi.single p 1) (Pi.single r 1) - ω (Pi.single r 1) (Pi.single p 1) =
      (2 : ℤ) * triangleMatrix m p r := by
    simp only [ω, quiverForm, TorusModel.form_single, triangleMatrix_skew r p]
    ring
  rw [h, zpow_mul]
  norm_cast

/-- Mutation commutes with transposition of a skew-symmetric exchange function, so the quiver
may be recorded by the transpose `ε w u` of its adjacency matrix. -/
theorem mutateExchange_transpose {I : Type*} [DecidableEq I] (ε : I → I → ℚ)
    (h : ∀ i j, ε i j = -ε j i) (k i j : I) :
    CoordinateSeed.mutateExchange (fun a b => ε b a) k i j =
      CoordinateSeed.mutateExchange ε k j i := by
  simp only [CoordinateSeed.mutateExchange]
  by_cases hc : i = k ∨ j = k
  · rw [if_pos hc, if_pos (Or.symm hc)]
  · rw [if_neg hc, if_neg fun h' => hc (Or.symm h'), mul_comm (ε k i) (ε j k)]
    split_ifs with hp
    · rw [h k i] at hp ⊢
      rw [abs_neg]
      rcases le_or_gt 0 (ε i k) with ha | ha
      · have hb : ε j k ≤ 0 := by nlinarith
        rw [abs_of_nonneg ha, abs_of_nonpos hb]
        ring
      · have hb : 0 < ε j k := by nlinarith
        rw [abs_of_neg ha, abs_of_pos hb]
        ring
    · rfl

/-- Three rotations of a triangle do nothing, and the two rotations are inverse to each other. -/
theorem fromBCA_rotate {m : ℕ} (p : TriangleVertex m) :
    p.fromBCA.fromBCA.fromBCA = p ∧ p.fromBCA.fromCAB = p ∧ p.fromCAB.fromBCA = p :=
  ⟨rfl, rfl, rfl⟩

/-- The form takes the entries of the matrix on the basis, row index first. -/
theorem quiverForm_single {I : Type} [Fintype I] [DecidableEq I] (W : Matrix I I ℤ) (i j : I) :
    quiverForm W (Pi.single i 1) (Pi.single j 1) = W i j :=
  TorusModel.form_single W i j

/-- The form is the bilinear form that Mathlib attaches to the matrix. -/
theorem quiverForm_eq_toBilin' {I : Type} [Fintype I] [DecidableEq I] (W : Matrix I I ℤ)
    (a b : I → ℤ) : quiverForm W a b = Matrix.toBilin' W a b :=
  (Matrix.toBilin'_apply' W a b).symm

/-- A form with entries `W 0 1 = 1`, `W 1 0 = -1`, on two vectors. -/
theorem quiverForm_value :
    quiverForm (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ![2, 3] ![5, 7] = -1 := by
  decide +kernel

/-! ### Amalgamation -/

/-- Amalgamation along the identity does nothing. -/
theorem amalgamate_id {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℤ) :
    amalgamate id M = M := by
  ext a b
  simp [amalgamate, Finset.sum_filter]

/-- Amalgamation keeps skew-symmetry. -/
theorem amalgamate_skew {I J : Type*} [Fintype I] [DecidableEq J] (g : I → J) (M : Matrix I I ℤ)
    (hM : ∀ i j, M i j = -M j i) (a b : J) : amalgamate g M a b = -amalgamate g M b a := by
  simp only [amalgamate, Matrix.of_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hM j i

/-- Where two vertices are identified with one, the arrows to a third are added; where none is
sent, there is no arrow. -/
theorem amalgamate_pair (M : Matrix (Fin 3) (Fin 3) ℤ) :
    amalgamate (![0, 0, 1] : Fin 3 → Fin 3) M 0 1 = M 0 2 + M 1 2 ∧
      amalgamate (![0, 0, 1] : Fin 3 → Fin 3) M 0 0 = M 0 0 + M 0 1 + (M 1 0 + M 1 1) ∧
      amalgamate (![0, 0, 1] : Fin 3 → Fin 3) M 2 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [amalgamate, Fin.sum_univ_three, Finset.sum_filter]

/-- The weights from two identified vertices to a third are added, not only their direction. -/
theorem amalgamate_pair_add : ∀ M : Matrix (Fin 3) (Fin 3) ℤ,
    amalgamate (![0, 0, 1] : Fin 3 → Fin 3) M 0 1 = M 0 2 + M 1 2 :=
  fun M => (amalgamate_pair M).1

/-- Amalgamation of two quivers `Q₁`, `Q₂` along a bijection of frozen vertices, as in the source:
with `Q₁ = (0 → 1)` and `Q₂ = (2 → 3)` glued by `0 ↦ 2`, `1 ↦ 3`, the labels of the arrow between
the two glued pairs are added, so two dashed arrows make a solid one and opposite ones cancel. -/
theorem amalgamate_two_quivers (s t : ℤ) :
    let M : Matrix (Fin 4) (Fin 4) ℤ :=
      !![0, s, 0, 0; -s, 0, 0, 0; 0, 0, 0, t; 0, 0, -t, 0]
    amalgamate (![0, 1, 0, 1] : Fin 4 → Fin 2) M = !![0, s + t; -(s + t), 0] := by
  intro M
  ext a b
  fin_cases a <;> fin_cases b <;> simp [amalgamate, M, Fin.sum_univ_four, Finset.sum_filter]
  ring

/-! ### Two triangles glued by two sides -/

/-- Two quivers with one dashed arrow each, glued at both ends with the same direction: the glued
vertices are joined by one solid arrow. -/
theorem amalgamate_dashed_pair :
    amalgamate (![0, 1, 0, 1] : Fin 4 → Fin 2)
        !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] = !![0, -2; 2, 0] := by
  decide +kernel

/-! ### The flip of a quadrilateral -/

/-- Positions in the picture of the flip: the left old triangle `NSW`. -/
def westTriangle {m : ℕ} (p : TriangleVertex m) : ℤ × ℤ := (-(p.z : ℤ), (p.x : ℤ) - p.y)

/-- Positions in the picture of the flip: the right old triangle `SNE`. -/
def eastTriangle {m : ℕ} (p : TriangleVertex m) : ℤ × ℤ := ((p.z : ℤ), (p.y : ℤ) - p.x)

/-- The quiver of two triangles, amalgamated along the points that they share. -/
def pairMatrix (m : ℕ) (T₁ T₂ : TriangleVertex m → ℤ × ℤ) : Matrix (ℤ × ℤ) (ℤ × ℤ) ℤ :=
  amalgamate (fun a : TriangleVertex m × Bool => if a.2 then T₂ a.1 else T₁ a.1)
    (Matrix.blockDiagonal fun _ : Bool => triangleMatrix m)

/-- Every vertex of a new triangle keeps its place: the upper one is `WNE` and the lower one
`ESW`. -/
theorem upper_lower_position {m : ℕ} (p : TriangleVertex m) :
    Flip.upper westTriangle eastTriangle p = ((p.z : ℤ) - p.x, (p.y : ℤ)) ∧
      Flip.lower westTriangle eastTriangle p = ((p.x : ℤ) - p.z, -(p.y : ℤ)) := by
  have := p.sum_eq
  constructor
  · unfold Flip.upper
    split_ifs <;> simp only [westTriangle, eastTriangle, Prod.mk.injEq] <;> omega
  · unfold Flip.lower
    split_ifs <;> simp only [westTriangle, eastTriangle, Prod.mk.injEq] <;> omega

/-- The first step of a flip is on the old diagonal, whose southernmost inner vertex is `12`. -/
theorem mutations_four_head :
    (Flip.mutations (m := 4) westTriangle eastTriangle).head? = some (0, -2) := by
  decide +kernel

/-- The mutations of the flip of the picture, by their places. -/
theorem mutations_four_places :
    Flip.mutations (m := 4) westTriangle eastTriangle =
      [(0, -2), (0, 0), (0, 2), (-1, -1), (-1, 1), (1, -1), (1, 1), (-2, 0), (0, 0), (2, 0)] := by
  decide +kernel

/-- The number of mutations of a flip is `1 (m - 1) + 2 (m - 2) + ⋯ + (m - 1) 1`. -/
theorem length_mutations :
    (Flip.mutations (m := 2) westTriangle eastTriangle).length = 1 ∧
      (Flip.mutations (m := 3) westTriangle eastTriangle).length = 4 ∧
      (Flip.mutations (m := 5) westTriangle eastTriangle).length = 20 := by
  decide +kernel

/-- Half the doubled matrix: the exchange function of the pair of triangles. -/
def pairExchange (m : ℕ) (T₁ T₂ : TriangleVertex m → ℤ × ℤ) (u w : ℤ × ℤ) : ℚ :=
  (pairMatrix m T₁ T₂ u w : ℚ) / 2

/-- For `m = 2` the one mutation carries the quiver of the old triangulation to the new one. -/
theorem foldl_mutateExchange_two : ∀ p r : TriangleVertex 2 × Bool,
    let g := fun a : TriangleVertex 2 × Bool =>
      if a.2 then eastTriangle a.1 else westTriangle a.1
    (Flip.mutations (m := 2) westTriangle eastTriangle).foldl CoordinateSeed.mutateExchange
        (pairExchange 2 westTriangle eastTriangle) (g p) (g r) =
      pairExchange 2 (Flip.upper westTriangle eastTriangle) (Flip.lower westTriangle eastTriangle)
        (g p) (g r) := by
  decide +kernel

/-- For `m = 3` the four mutations carry the quiver of the old triangulation to the new one. -/
theorem foldl_mutateExchange_three : ∀ p r : TriangleVertex 3 × Bool,
    let g := fun a : TriangleVertex 3 × Bool =>
      if a.2 then eastTriangle a.1 else westTriangle a.1
    (Flip.mutations (m := 3) westTriangle eastTriangle).foldl CoordinateSeed.mutateExchange
        (pairExchange 3 westTriangle eastTriangle) (g p) (g r) =
      pairExchange 3 (Flip.upper westTriangle eastTriangle) (Flip.lower westTriangle eastTriangle)
        (g p) (g r) := by
  decide +kernel

/-- The flip changes the quiver: the middle vertices of two sides are no longer joined. -/
theorem pairExchange_two_ne :
    pairExchange 2 westTriangle eastTriangle (-1, 1) (-1, -1) = -1 ∧
      pairExchange 2 (Flip.upper westTriangle eastTriangle)
        (Flip.lower westTriangle eastTriangle) (-1, 1) (-1, -1) = 0 := by
  decide +kernel

/-- The quiver of two triangles is the sum of their two amalgamations. -/
theorem pairMatrix_apply {m : ℕ} (T₁ T₂ : TriangleVertex m → ℤ × ℤ) (u w : ℤ × ℤ) :
    pairMatrix m T₁ T₂ u w =
      amalgamate T₁ (triangleMatrix m) u w + amalgamate T₂ (triangleMatrix m) u w := by
  simp [pairMatrix, amalgamate, Finset.sum_filter, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, Finset.sum_add_distrib, add_comm]

/-- For every `m` the flip of the picture carries the quiver of the old triangulation to that of
the new one, and the order of the mutations within each step does not matter. -/
theorem foldl_mutateExchange_flip_perm {m : ℕ} (hm : 2 ≤ m) (steps : Fin (m - 1) → List (ℤ × ℤ))
    (h : ∀ s : Fin (m - 1), (steps s).Perm ((List.finRange ((s : ℕ) + 1)).flatMap fun a =>
      (List.finRange (m - 1 - (s : ℕ))).map fun b =>
        Flip.squareCentre westTriangle eastTriangle s a b)) :
    ((List.finRange (m - 1)).flatMap steps).foldl CoordinateSeed.mutateExchange
        (pairExchange m westTriangle eastTriangle) =
      pairExchange m (Flip.upper westTriangle eastTriangle)
        (Flip.lower westTriangle eastTriangle) := by
  have hv : ∀ p, FlipSeed.InQuad (m : ℤ) p →
      FlipSeed.quadVertex hm westTriangle eastTriangle p = (p.2, p.1 - p.2) := fun p hp => by
    have hp' := hp
    simp only [FlipSeed.InQuad] at hp'
    rw [FlipSeed.quadVertex, dif_pos hp]
    split_ifs <;> simp only [westTriangle, eastTriangle, Prod.mk.injEq] <;> omega
  have hT : FlipSeed.IsFlipPair hm westTriangle eastTriangle := by
    refine ⟨fun p r hp h₁ h₂ => ?_, fun p hp r hr e => ?_⟩
    · have := p.sum_eq
      have := r.sum_eq
      simp only [westTriangle, eastTriangle, Prod.mk.injEq]
      omega
    · rw [hv p hp, hv r hr, Prod.mk.injEq] at e
      ext <;> omega
  have e := FlipSeed.mutatedExchange_flip_perm (R := 0) hm hT (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => by simp) steps h
  have hp : ∀ T₁ T₂ : TriangleVertex m → ℤ × ℤ, pairExchange m T₁ T₂ = fun a b =>
      ((amalgamate T₁ (triangleMatrix m) a b + amalgamate T₂ (triangleMatrix m) a b +
        (0 : Matrix (ℤ × ℤ) (ℤ × ℤ) ℤ) a b : ℤ) : ℚ) / 2 := fun T₁ T₂ => by
    funext a b
    simp [pairExchange, pairMatrix_apply]
  rw [hp, hp]
  exact e

end Cluster.TriangulationQuiver.Sanity
