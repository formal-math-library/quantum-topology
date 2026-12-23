/-
The relative cellular homology of the circle and its vertex, and of the extreme subcomplexes.
-/
import Canon.Lemmas.CWComplex.RelativeCellular
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Homology.TensorCoefficients

/-!
# Values of the relative cellular homology

* `Topology.CWComplex.Subcomplex.nonempty_iso_relativeCellularHomology_skeletonLT_zero`: the
  relative homology of a CW complex and its empty subcomplex is the homology of its cellular
  chain complex.
* `Topology.CWComplex.Subcomplex.isZero_relativeCellularHomology_skeletonLT_top`: the relative
  homology of a CW complex and itself vanishes.
* `UnitAddCircle.isZero_relativeCellularHomology_vertex_zero`,
  `UnitAddCircle.nonempty_iso_relativeCellularHomology_vertex_one` and
  `UnitAddCircle.isZero_relativeCellularHomology_vertex_add_two`: for the circle with one vertex
  and one edge, the homology relative to the vertex, which is the reduced homology of the
  circle, vanishes in degree `0`, is free of rank one in degree `1` and vanishes in the degrees
  at least `2`.
* `UnitAddCircle.nonempty_iso_relativeCellularHomology_empty_zero`: relative to the empty
  subcomplex, the homology of the circle in degree `0` is free of rank one.
-/

open CategoryTheory Limits AlgebraicTopology Set

universe u v

namespace Topology.CWComplex.Subcomplex

open Topology.RelCWComplex

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X]
  (C : Set X) [CWComplex C]

/-- **Relative to the empty subcomplex.**  The relative homology of a CW complex and its
subcomplex without cells is the homology of its cellular chain complex. -/
theorem nonempty_iso_relativeCellularHomology_skeletonLT_zero (n : ℕ) :
    Nonempty (relativeCellularHomology R (skeletonLT C 0) n ≅
      (cellularChainComplexB R (id : X → X) C).homology n) := by
  obtain ⟨e, -⟩ := exists_iso_relativeCellularChainComplex_skeletonLT_zero R (C := C)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso e.symm⟩

/-- **Relative to the whole complex.**  The relative homology of a CW complex and the subcomplex
of all its cells vanishes in every degree. -/
theorem isZero_relativeCellularHomology_skeletonLT_top (n : ℕ) :
    IsZero (relativeCellularHomology R (skeletonLT C ⊤) n) :=
  isZero_relativeCellularHomology R (skeletonLT C ⊤) fun i => by
    rw [skeletonLT_I]
    exact WithTop.coe_lt_top n

end Topology.CWComplex.Subcomplex

namespace UnitAddCircle

open Topology Topology.RelCWComplex Topology.CWComplex.Subcomplex

attribute [local instance] cwComplex

variable (R : Type v) [CommRing R]

/-- The vertex of the circle is a cell of its skeleton of the cells of dimension less than
`1`. -/
theorem mem_skeletonLT_one_I_zero (i : cell (univ : Set UnitAddCircle) 0) :
    i ∈ (skeletonLT (univ : Set UnitAddCircle) 1).I 0 := by
  rw [skeletonLT_I]
  exact_mod_cast (zero_lt_one : (0 : ℕ∞) < 1)

/-- The edge of the circle is not a cell of its skeleton of the cells of dimension less than
`1`. -/
theorem notMem_skeletonLT_one_I_one (i : cell (univ : Set UnitAddCircle) 1) :
    i ∉ (skeletonLT (univ : Set UnitAddCircle) 1).I 1 := by
  rw [skeletonLT_I]
  exact_mod_cast lt_irrefl (1 : ℕ∞)

/-- The homology of the circle relative to its vertex vanishes in degree `0`. -/
theorem isZero_relativeCellularHomology_vertex_zero :
    IsZero (relativeCellularHomology R (skeletonLT (univ : Set UnitAddCircle) 1) 0) :=
  isZero_relativeCellularHomology R _ mem_skeletonLT_one_I_zero

/-- The homology of the circle relative to its vertex vanishes in the degrees at least `2`. -/
theorem isZero_relativeCellularHomology_vertex_add_two (n : ℕ) :
    IsZero (relativeCellularHomology R (skeletonLT (univ : Set UnitAddCircle) 1) (n + 2)) :=
  isZero_relativeCellularHomology R _ fun i => (isEmpty_cell_add_two n).elim i

/-- The relative cellular `1`-chains of the circle and its vertex are free of rank one, on the
class of the edge. -/
theorem nonempty_linearEquiv_relativeCellularChainComplex_vertex_one :
    Nonempty ((relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 1)).X 1
      ≃ₗ[R] R) := by
  obtain ⟨b, -⟩ := exists_basis_relativeCellularChainComplex R
    (skeletonLT (univ : Set UnitAddCircle) 1) 1
  have : Unique {i : cell (univ : Set UnitAddCircle) 1 //
      i ∉ (skeletonLT (univ : Set UnitAddCircle) 1).I 1} :=
    ⟨⟨⟨edge, notMem_skeletonLT_one_I_one edge⟩⟩, fun j => Subtype.ext (eq_edge j.1)⟩
  exact ⟨b.repr.trans (Finsupp.uniqueLinearEquiv R R default)⟩

/-- **The reduced homology of the circle in degree `1`.**  The homology of the circle relative
to its vertex is free of rank one in degree `1`. -/
theorem nonempty_iso_relativeCellularHomology_vertex_one :
    Nonempty (relativeCellularHomology R (skeletonLT (univ : Set UnitAddCircle) 1) 1 ≅
      ModuleCat.of R R) := by
  have h0 := subsingleton_relativeCellularChainComplex_X R
    (skeletonLT (univ : Set UnitAddCircle) 1) mem_skeletonLT_one_I_zero
  have h2 := subsingleton_relativeCellularChainComplex_X R
    (skeletonLT (univ : Set UnitAddCircle) 1) (n := 2) fun i => (isEmpty_cell_add_two 0).elim i
  have hd₁ : (relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 1)).d
      ((ComplexShape.down ℕ).prev 1) 1 = 0 := by
    rw [ChainComplex.prev]
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  have hd₂ : (relativeCellularChainComplex R (skeletonLT (univ : Set UnitAddCircle) 1)).d 1
      ((ComplexShape.down ℕ).next 1) = 0 := by
    rw [ChainComplex.next_nat_succ]
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
  obtain ⟨e⟩ := nonempty_linearEquiv_relativeCellularChainComplex_vertex_one R
  exact ⟨HomologicalComplex.homologyIsoX _ 1 hd₁ hd₂ ≪≫ e.toModuleIso⟩

/-- **The circle relative to nothing.**  The homology of the circle relative to its empty
subcomplex is free of rank one in degree `0`: the class of the vertex is not divided out. -/
theorem nonempty_iso_relativeCellularHomology_empty_zero :
    Nonempty (relativeCellularHomology R (skeletonLT (univ : Set UnitAddCircle) 0) 0 ≅
      ModuleCat.of R R) := by
  obtain ⟨e⟩ := nonempty_iso_relativeCellularHomology_skeletonLT_zero R
    (univ : Set UnitAddCircle) 0
  exact ⟨e ≪≫ ((AlgebraicTopology.cycleClassEquiv R _ (idCellularChainComplex_d R) 0).symm.trans
    ((idZeroBasis (ι := Unit) R).repr.trans (Finsupp.uniqueLinearEquiv R R ()))).toModuleIso⟩

end UnitAddCircle
