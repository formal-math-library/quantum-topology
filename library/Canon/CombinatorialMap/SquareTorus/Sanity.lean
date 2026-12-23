import Canon.CombinatorialMap.SquareTorus
import Canon.CombinatorialMap.Witnesses.SquareTorus

/-!
# Tests for the square lattice on the torus

The lattice is a connected decomposition of a surface of genus `1`, not of a sphere. Its edges
join neighbouring lattice points, four edges leave each point, the rotation is a quarter turn
anticlockwise, and the face of a dart is the unit square to its left, named by its lower left
corner. The edges at a vertex and the sides of a face are the star and the plaquette of the toric
code. On the `1 × 1` torus both edges are loops; for `L ≥ 2` no edge is a loop, and on the
`2 × 2` torus two edges join each pair of neighbours.
-/

namespace CombinatorialMapB

namespace SquareTorusTest

variable (L : ℕ) [NeZero L]

/-- A quarter turn anticlockwise of a vector on the torus. -/
def quarter (v : ZMod L × ZMod L) : ZMod L × ZMod L := (-v.2, v.1)

/-- The lattice lies on the torus. -/
theorem hasGenus_one : (squareTorus L).HasGenus 1 :=
  squareTorus_hasGenus L

/-- The lattice does not lie on the sphere. -/
theorem not_hasGenus_zero : ¬ (squareTorus L).HasGenus 0 := by
  rintro ⟨-, -, h⟩
  have h' := (squareTorus_hasGenus L).2.2
  omega

/-- The edge `(x, y, 0)` joins `(x, y)` to `(x + 1, y)` and the edge `(x, y, 1)` joins `(x, y)`
to `(x, y + 1)`. -/
theorem exists_edge_ends (x y : ZMod L) :
    (∃ d, (squareTorus L).edge d = (x, y, 0) ∧ (squareTorus L).vert d = (x, y) ∧
      (squareTorus L).vert ((squareTorus L).flip d) = (x + 1, y)) ∧
    ∃ d, (squareTorus L).edge d = (x, y, 1) ∧ (squareTorus L).vert d = (x, y) ∧
      (squareTorus L).vert ((squareTorus L).flip d) = (x, y + 1) :=
  ⟨⟨(x, y, 0), rfl, rfl, rfl⟩, ⟨(x, y, 1), rfl, rfl, rfl⟩⟩

/-- The next dart at a vertex points a quarter turn anticlockwise from the given one. -/
theorem step_rot (d : ZMod L × ZMod L × Fin 4) :
    (squareTorus L).vert ((squareTorus L).flip ((squareTorus L).rot d)) -
        (squareTorus L).vert d =
      quarter L ((squareTorus L).vert ((squareTorus L).flip d) - (squareTorus L).vert d) := by
  obtain ⟨x, y, k⟩ := d
  fin_cases k <;>
    simp [quarter, squareTorus, ofTables, squareTorusRot, squareTorusFlip, squareTorusFlipFun,
      Function.Involutive.toPerm]

/-- The face of a dart is the unit square on its left: twice the centre of the square with lower
left corner `p`, which is `2 p + (1, 1)`, is twice the start of the dart plus its step plus a
quarter turn of the step. -/
theorem centre_face (d : ZMod L × ZMod L × Fin 4) :
    2 • (squareTorus L).face d + (1, 1) = 2 • (squareTorus L).vert d +
      ((squareTorus L).vert ((squareTorus L).flip d) - (squareTorus L).vert d) +
      quarter L ((squareTorus L).vert ((squareTorus L).flip d) - (squareTorus L).vert d) := by
  obtain ⟨x, y, k⟩ := d
  fin_cases k <;>
    simp [quarter, squareTorus, ofTables, squareTorusFlip, squareTorusFlipFun, squareTorusFace,
      Function.Involutive.toPerm, Prod.ext_iff] <;>
    (try constructor) <;> ring

/-- Each vertex has four darts. -/
theorem card_darts_at_vertex (v : ZMod L × ZMod L) :
    Nat.card {d // (squareTorus L).vert d = v} = 4 := by
  let g : Fin 4 → {d // (squareTorus L).vert d = v} := fun k => ⟨(v.1, v.2, k), rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => ?_, ?_⟩
    · exact (Prod.ext_iff.1 (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).2).2
    · rintro ⟨⟨x, y, k⟩, rfl⟩
      exact ⟨k, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The edges at the vertex `(x, y)`: the star of the toric code. -/
theorem edges_at_vertex (x y : ZMod L) :
    (squareTorus L).edge '' {d | (squareTorus L).vert d = (x, y)} =
      {(x, y, 0), (x, y, 1), (x - 1, y, 0), (x, y - 1, 1)} := by
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x', y', k⟩, h, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    fin_cases k
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨(x, y, 0), rfl, rfl⟩, ⟨(x, y, 1), rfl, rfl⟩, ⟨(x, y, 2), rfl, rfl⟩,
      ⟨(x, y, 3), rfl, rfl⟩]

/-- The darts with the face `(x, y)` on their left start at its four corners. -/
theorem darts_of_face (x y : ZMod L) :
    {d | (squareTorus L).face d = (x, y)} =
      {(x, y, 0), (x + 1, y, 1), (x + 1, y + 1, 2), (x, y + 1, 3)} := by
  ext ⟨x', y', k⟩
  fin_cases k <;>
    simp [squareTorus, ofTables, squareTorusFace, sub_eq_iff_eq_add]

/-- The sides of the face `(x, y)`: the plaquette of the toric code. -/
theorem edges_of_face (x y : ZMod L) :
    (squareTorus L).edge '' {d | (squareTorus L).face d = (x, y)} =
      {(x, y, 0), (x + 1, y, 1), (x, y + 1, 0), (x, y, 1)} := by
  rw [darts_of_face]
  simp [Set.image_insert_eq, squareTorus, ofTables, squareTorusEdge]

/-- The lattice has `2 L²` edges. -/
theorem card_edges : Nat.card (Set.range (squareTorus L).edge) = 2 * L ^ 2 := by
  rw [(squareTorus L).edge_surjective.range_eq, Nat.card_coe_set_eq, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring

/-- For `L ≥ 2` no edge is a loop. -/
theorem flip_vert_ne (hL : 2 ≤ L) (d : ZMod L × ZMod L × Fin 4) :
    (squareTorus L).vert ((squareTorus L).flip d) ≠ (squareTorus L).vert d := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨x, y, k⟩ := d
  fin_cases k <;>
    simp [squareTorus, ofTables, squareTorusFlip, squareTorusFlipFun, Function.Involutive.toPerm]

/-- On the `1 × 1` torus every edge is a loop at the one vertex. -/
theorem flip_vert_one : ∀ d : ZMod 1 × ZMod 1 × Fin 4,
    (squareTorus 1).vert ((squareTorus 1).flip d) = (squareTorus 1).vert d := by
  decide

/-- On the `2 × 2` torus two different edges join `(0, 0)` to `(1, 0)`. -/
theorem two_edges_between_neighbours :
    ∃ d e : ZMod 2 × ZMod 2 × Fin 4, (squareTorus 2).edge d ≠ (squareTorus 2).edge e ∧
      (squareTorus 2).vert d = (0, 0) ∧ (squareTorus 2).vert e = (0, 0) ∧
      (squareTorus 2).vert ((squareTorus 2).flip d) = (1, 0) ∧
      (squareTorus 2).vert ((squareTorus 2).flip e) = (1, 0) := by
  decide

end SquareTorusTest

end CombinatorialMapB
