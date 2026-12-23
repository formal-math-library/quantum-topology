/-
Euler structures of a product of finite CW complexes; the torus.
-/
import Canon.Lemmas.CWComplex.Prod
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Euler structures of products and of the torus

For the product `X × Y` of two finite CW complexes, with its CW structure
`Topology.CWComplex.prod`:

* the alternating sum over the cells of `X × Y` is the iterated alternating sum over the cells
  of `X` and of `Y` (`Topology.CWComplex.signedCellSum_prod`), so the alternating number of
  cells, the Euler characteristic, is multiplicative
  (`Topology.CWComplex.signedCellSum_one_prod`);
* hence a product of two path-connected finite CW complexes has an Euler structure exactly when
  the Euler characteristic of one of the factors vanishes
  (`Topology.CWComplex.nonempty_eulerStructure_prod_iff`).

The torus `S¹ × S¹`, the product of two circles with one vertex and one edge, has four cells:
the vertex, two edges and the square (`Topology.CWComplex.signedCellSum_torus`,
`Topology.CWComplex.openCell_torus_square`).  It carries an
Euler structure (`Topology.CWComplex.nonempty_eulerStructure_torus`), and so does the
three-dimensional torus (`Topology.CWComplex.nonempty_eulerStructure_torus_three`).
-/

namespace Topology.CWComplex

universe u

open CategoryTheory AlgebraicTopology

section Product

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [cwX : CWComplex (Set.univ : Set X)] [cwY : CWComplex (Set.univ : Set Y)]
  [finX : Finite (Set.univ : Set X)] [finY : Finite (Set.univ : Set Y)]

attribute [local instance] prod finite_prod

/-- The alternating sum over the cells of a product is the alternating sum over the cells of
`X` of the alternating sums over the cells of `Y`: the sign of a product cell is the product of
the signs of its factors. -/
theorem signedCellSum_prod {M : Type*} [AddCommGroup M]
    (f : (Σ k, cell (Set.univ : Set (X × Y)) k) → M) :
    signedCellSum f =
      signedCellSum fun a : Σ m, cell (Set.univ : Set X) m =>
        signedCellSum fun b : Σ n, cell (Set.univ : Set Y) n => f (prodCellEquiv.symm (a, b)) := by
  have h1 : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  have h2 : _root_.Finite (Σ n, cell (Set.univ : Set Y) n) := RelCWComplex.finite_cells_of_finite
  let _ := Fintype.ofFinite (Σ n, cell (Set.univ : Set X) n)
  let _ := Fintype.ofFinite (Σ n, cell (Set.univ : Set Y) n)
  rw [signedCellSum_eq_finsum, ← finsum_comp_equiv (prodCellEquiv (X := X) (Y := Y)).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, signedCellSum_eq_finsum,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [signedCellSum_eq_finsum, finsum_eq_sum_of_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, ← pow_add]
  rfl

/-- **The Euler characteristic is multiplicative**: the alternating number of cells of a
product of two finite CW complexes is the product of the alternating numbers of cells of the
factors. -/
theorem signedCellSum_one_prod :
    signedCellSum (fun _ : Σ k, cell (Set.univ : Set (X × Y)) k => (1 : ℤ)) =
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) *
        signedCellSum (fun _ : Σ n, cell (Set.univ : Set Y) n => (1 : ℤ)) := by
  rw [signedCellSum_prod, signedCellSum_const, smul_eq_mul]

/-- **Euler structures of a product.** A product of two path-connected finite CW complexes has
an Euler structure exactly when the alternating number of cells of one of the two factors
vanishes. -/
theorem nonempty_eulerStructure_prod_iff [PathConnectedSpace X] [PathConnectedSpace Y] :
    Nonempty (EulerStructure (X × Y)) ↔
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 ∨
        signedCellSum (fun _ : Σ n, cell (Set.univ : Set Y) n => (1 : ℤ)) = 0 := by
  rw [nonempty_eulerStructure_iff, signedCellSum_one_prod, mul_eq_zero]

end Product

section Torus

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex prod
  finite_prod

/-- The circle with one vertex and one edge has alternating number of cells `0`. -/
theorem signedCellSum_one_circle :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set UnitAddCircle) n => (1 : ℤ)) = 0 := by
  rw [signedCellSum_eq_finsum, UnitAddCircle.finsum_cell]
  simp

/-- **The cells of the torus.** The torus `S¹ × S¹`, the product of two circles with one vertex
and one edge, has four cells: the vertex, the two edges (an edge times the vertex and the vertex
times an edge) and the square.  The alternating sum over its cells is the term of the vertex,
minus the terms of the two edges, plus the term of the square. -/
theorem signedCellSum_torus {M : Type*} [AddCommGroup M]
    (f : (Σ k, cell (Set.univ : Set (UnitAddCircle × UnitAddCircle)) k) → M) :
    signedCellSum f =
      f (prodCellEquiv.symm (⟨0, vertex⟩, ⟨0, vertex⟩)) -
        f (prodCellEquiv.symm (⟨0, vertex⟩, ⟨1, edge⟩)) -
        f (prodCellEquiv.symm (⟨1, edge⟩, ⟨0, vertex⟩)) +
        f (prodCellEquiv.symm (⟨1, edge⟩, ⟨1, edge⟩)) := by
  rw [signedCellSum_prod, signedCellSum_eq_finsum, UnitAddCircle.finsum_cell,
    signedCellSum_eq_finsum, UnitAddCircle.finsum_cell, signedCellSum_eq_finsum,
    UnitAddCircle.finsum_cell]
  simp only [pow_zero, pow_one, one_smul, neg_smul]
  abel

/-- The square of the torus is a cell of dimension `2`, and its open cell is the complement of
the two circles `{0} × S¹` and `S¹ × {0}`. -/
theorem openCell_torus_square :
    (prodCellEquiv.symm ((⟨1, edge⟩ : Σ n, cell (Set.univ : Set UnitAddCircle) n),
      (⟨1, edge⟩ : Σ n, cell (Set.univ : Set UnitAddCircle) n))).1 = 2 ∧
    openCell (C := (Set.univ : Set (UnitAddCircle × UnitAddCircle)))
        (prodCellEquiv.symm ((⟨1, edge⟩ : Σ n, cell (Set.univ : Set UnitAddCircle) n),
          (⟨1, edge⟩ : Σ n, cell (Set.univ : Set UnitAddCircle) n))).1
        (prodCellEquiv.symm ((⟨1, edge⟩ : Σ n, cell (Set.univ : Set UnitAddCircle) n),
          (⟨1, edge⟩ : Σ n, cell (Set.univ : Set UnitAddCircle) n))).2 =
      ({(0 : UnitAddCircle)}ᶜ : Set UnitAddCircle) ×ˢ
        ({(0 : UnitAddCircle)}ᶜ : Set UnitAddCircle) := by
  refine ⟨rfl, ?_⟩
  rw [openCell_prod]
  show openCell 1 edge ×ˢ openCell 1 edge = _
  rw [UnitAddCircle.openCell_edge]

/-- **The torus carries an Euler structure**: it is path connected and has one vertex, two
edges and one square. -/
theorem nonempty_eulerStructure_torus :
    Nonempty (EulerStructure (UnitAddCircle × UnitAddCircle)) :=
  nonempty_eulerStructure_prod_iff.2 (Or.inl signedCellSum_one_circle)

/-- The three-dimensional torus `(S¹ × S¹) × S¹`, a closed 3-manifold, carries an Euler
structure. -/
theorem nonempty_eulerStructure_torus_three :
    Nonempty (EulerStructure ((UnitAddCircle × UnitAddCircle) × UnitAddCircle)) :=
  nonempty_eulerStructure_prod_iff.2 (Or.inr signedCellSum_one_circle)

end Torus

end Topology.CWComplex
