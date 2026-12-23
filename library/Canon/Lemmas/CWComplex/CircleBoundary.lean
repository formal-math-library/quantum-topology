/-
The boundary of the edge of the circle in bases of the cellular chains of the line.
-/
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.CWComplex.OrientedCellularBasis
import Canon.Lemmas.Torsion.ContractionTorsion.TwoPoint

/-!
# The boundary coefficient of the circle

The circle has one vertex and one edge.  In bases of the cellular chain complex of the line
over the group ring of the translations, given by a lifted vertex `a`, a lifted edge
`[b, b + 1]` and orientations, the differential has one coefficient: the boundary of the edge
is `± (g - 1) g ^ (b - a)` times the vertex, where `g` is the translation by `1`.

## Main results

* `UnitAddCircle.eq_vertex_or_eq_edge`: the cells of the circle.
* `UnitAddCircle.eq_vertex_and_eq_edge_of_repr_d_ne_zero`: the only coefficient of the
  differential.
* `UnitAddCircle.repr_d_edge_fundamentalFamily`, `UnitAddCircle.exists_repr_d_edge_eq`: its
  value.
* `UnitAddCircle.exists_basis_and_contraction`: for a ring homomorphism `ρ` to a commutative
  ring under which this coefficient becomes a unit `u`, the matrix of the differential has a
  chain contraction `s`, and the determinant of the sum from odd to even degrees is `u`.
-/

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set

namespace UnitAddCircle

attribute [local instance] cwComplex uniqueCellZero uniqueCellOne continuousConstSMul_deck

/-- The circle has two cells, the vertex and the edge. -/
theorem eq_vertex_or_eq_edge (x : Σ n, cell (univ : Set UnitAddCircle) n) :
    x = ⟨0, vertex⟩ ∨ x = ⟨1, edge⟩ := by
  obtain ⟨n, i⟩ := x
  match n, i with
  | 0, i => exact Or.inl rfl
  | 1, i => exact Or.inr rfl
  | k + 2, i => exact (isEmpty_cell_add_two k).elim i

variable (B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n)
  (MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
  ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
    (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X n))

/-- In bases of the cellular chain complex of the line over the circle, the differential has
one coefficient only that may not vanish: that of the vertex in the boundary of the edge. -/
theorem eq_vertex_and_eq_edge_of_repr_d_ne_zero (x y : Σ n, cell (univ : Set UnitAddCircle) n)
    (h : (B x.1).repr (((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d y.1 x.1).hom
        (B y.1 y.2)) x.2 ≠ 0) : x = ⟨0, vertex⟩ ∧ y = ⟨1, edge⟩ := by
  have hrel : (ComplexShape.down ℕ).Rel y.1 x.1 := by
    by_contra hrel
    apply h
    rw [HomologicalComplex.shape _ _ _ hrel]
    simp
  rw [ComplexShape.down_Rel] at hrel
  rcases eq_vertex_or_eq_edge x with rfl | rfl <;> rcases eq_vertex_or_eq_edge y with rfl | rfl
  · simp at hrel
  · exact ⟨rfl, rfl⟩
  · simp at hrel
  · simp at hrel

/-- The coefficient of the vertex in the boundary of the edge, in the bases of the cellular
chain complex of the line given by the vertex `a` and the edge `[b, b + 1]` with orientations
`o`: it is `± (g - 1) g ^ (b - a)`, for the translation `g` by `1`, with the sign the product of
the two orientations. -/
theorem repr_d_edge_fundamentalFamily (a b : ℤ) (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ)
    (hB : ∀ n i, B n i = o n i • equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n
        ((fundamentalFamily a b).lift n i)) :
    (B 0).repr (((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom (B 1 edge)) vertex =
      ((o 0 vertex * o 1 edge : ℤˣ) : ℤ) •
        ((MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
          MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck (b - a))) := by
  have h0 : equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a) =
      o 0 vertex • B 0 vertex := by
    rw [hB, smul_smul, Int.units_mul_self, one_smul]
    rfl
  have h1 : B 1 edge = o 1 edge • equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b) := hB 1 edge
  rw [h1, Units.smul_def, map_zsmul, d_equivariantCellClass_edgeLift ℤ a b, h0, Units.smul_def,
    map_zsmul, map_smul, map_zsmul, Module.Basis.repr_self]
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, Units.val_mul]
  rw [mul_smul_comm, mul_one, smul_smul, mul_comm]

/-- The coefficient of the vertex in the boundary of the edge, in the bases of the cellular
chain complex of the line given by any fundamental family of cells with orientations: it is
`± (g - 1) g ^ k` for an integer `k`, where `g` is the translation by `1`. -/
theorem exists_repr_d_edge_eq (f : Topology.CWComplex.FundamentalFamily ((↑) : ℝ → UnitAddCircle))
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ)
    (hB : ∀ n i, B n i = o n i • equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n (f.lift n i)) :
    ∃ (ε : ℤˣ) (k : ℤ),
      (B 0).repr (((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom (B 1 edge))
          vertex = (ε : ℤ) •
        ((MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
          MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck k)) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_fundamentalFamily f
  exact ⟨_, _, repr_d_edge_fundamentalFamily B a b o hB⟩

/-- **The circle: a basis and a contraction.**  Let `ρ` be a ring homomorphism from the group
ring of the translations to a commutative ring `R`, and `u` a unit of `R` that is the image of
the coefficient `± (g - 1) g ^ (b - a)` of the differential in the basis of the vertex `a` and
the edge `[b, b + 1]` with orientations `o`.  Then there are bases `B` of the cellular chains of
the line given by these oriented cells, a matrix `s` raising degrees by one with
`D s + s D = 1`, where `D` is the matrix over `R` of the differential in the bases `B`, and a
bijection between the cells of even and of odd dimension, for which the determinant of
`D + s` from the cells of odd dimension to those of even dimension is `u`. -/
theorem exists_basis_and_contraction {R : Type*} [CommRing R]
    (ρ : MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) →+* R) (a b : ℤ)
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ) (u : Rˣ)
    (hu : (u : R) = (((o 0 vertex * o 1 edge : ℤˣ) : ℤ) : R) *
      ((ρ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) - 1) *
        ρ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
          (deck (b - a))))) :
    ∃ B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n)
        (MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
        ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X n),
      (∀ n i, B n i = o n i • equivariantCellClass ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n
          ((fundamentalFamily a b).lift n i)) ∧
      ∀ [Fintype (Σ n, cell (univ : Set UnitAddCircle) n)]
        [DecidableEq (Σ n, cell (univ : Set UnitAddCircle) n)]
        [Fintype {i : Σ n, cell (univ : Set UnitAddCircle) n // Even ((i.1 : ℕ) : ℤ)}]
        [DecidableEq {i : Σ n, cell (univ : Set UnitAddCircle) n // Even ((i.1 : ℕ) : ℤ)}],
      ∃ (s : Matrix (Σ n, cell (univ : Set UnitAddCircle) n)
          (Σ n, cell (univ : Set UnitAddCircle) n) R)
        (e : {i : Σ n, cell (univ : Set UnitAddCircle) n // Even ((i.1 : ℕ) : ℤ)} ≃
          {i : Σ n, cell (univ : Set UnitAddCircle) n // ¬ Even ((i.1 : ℕ) : ℤ)}),
        (∀ i j, s i j ≠ 0 → ((i.1 : ℕ) : ℤ) = ((j.1 : ℕ) : ℤ) + 1) ∧
        (Matrix.of fun x y : Σ n, cell (univ : Set UnitAddCircle) n =>
            ρ ((B x.1).repr (((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
              (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d y.1 x.1).hom
                (B y.1 y.2)) x.2)) * s +
          s * (Matrix.of fun x y : Σ n, cell (univ : Set UnitAddCircle) n =>
            ρ ((B x.1).repr (((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
              (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d y.1 x.1).hom
                (B y.1 y.2)) x.2)) = 1 ∧
        (u : R) = (((Matrix.of fun x y : Σ n, cell (univ : Set UnitAddCircle) n =>
            ρ ((B x.1).repr (((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
              (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d y.1 x.1).hom
                (B y.1 y.2)) x.2)) + s).submatrix Subtype.val fun i => (e i).val).det := by
  choose B hB using fun n => exists_basis_units_smul_equivariantCellClass
    isQuotientCoveringMap_coe (fundamentalFamily a b) n (o n)
  refine ⟨B, hB, ?_⟩
  intro _ _ _ _
  refine Matrix.exists_contraction_of_two
    (fun x : Σ n, cell (univ : Set UnitAddCircle) n => ((x.1 : ℕ) : ℤ)) eq_vertex_or_eq_edge
    (by simp) (by simp) (fun x y h => ?_) u ?_
  · refine eq_vertex_and_eq_edge_of_repr_d_ne_zero B x y fun h0 => h ?_
    rw [Matrix.of_apply]
    exact (congrArg ρ h0).trans (map_zero ρ)
  · rw [hu, Matrix.of_apply]
    refine Eq.symm ((congrArg ρ (repr_d_edge_fundamentalFamily B a b o hB)).trans ?_)
    rw [map_zsmul, map_mul, map_sub, map_one, zsmul_eq_mul]

end UnitAddCircle
