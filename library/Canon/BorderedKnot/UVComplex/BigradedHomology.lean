/-
The homology of a complex over F[U,V]/(UV) as a bigraded module.
-/
import Canon.Lemmas.BorderedKnot.HomologyPieces
import Canon.Lemmas.StatementNotions.BorderedKnot.HomologySplitting
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Bigraded modules over `F[U, V] / (U V)`

The homology of a bigraded complex over `F[U, V] / (U V)` is the direct sum of its pieces, and the
variables move the pieces by their bidegrees: it is a bigraded module.

## Main definitions

* `BorderedKnot.BigradedUVModule`: a bigraded module over `F[U, V] / (U V)`.
* `BorderedKnot.BigradedUVComplex.IsComplex.bigradedHomology`: the homology of a complex as one.
-/

namespace BorderedKnot

/-- A bigraded module over `F[U, V] / (U V)`: a module that is the direct sum of additive subgroups,
one for each Maslov grading and Alexander grading, such that `U` lowers the bidegree by `(2, 1)` and
`V` raises it by `(0, 1)`. -/
structure BigradedUVModule : Type 1 where
  /-- The underlying type of the module. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module UVRing carrier]
  /-- The elements of bidegree `(d, s)`. -/
  piece : ℤ → ℚ → AddSubgroup carrier
  /-- The module is the direct sum of the pieces. -/
  isInternal : DirectSum.IsInternal fun p : ℤ × ℚ => piece p.1 p.2
  /-- `U` has bidegree `(-2, -1)`. -/
  U_smul_mem : ∀ {d s x}, x ∈ piece d s → UVRing.U • x ∈ piece (d - 2) (s - 1)
  /-- `V` has bidegree `(0, 1)`. -/
  V_smul_mem : ∀ {d s x}, x ∈ piece d s → UVRing.V • x ∈ piece d (s + 1)

namespace BigradedUVModule

instance : CoeSort BigradedUVModule Type :=
  ⟨carrier⟩

instance (M : BigradedUVModule) : AddCommGroup M :=
  M.addCommGroup

instance (M : BigradedUVModule) : Module UVRing M :=
  M.module

end BigradedUVModule

/-- The homology of a bigraded complex over `F[U, V] / (U V)` as a bigraded module: its elements of
bidegree `(d, s)` are the classes of the cycles of that bidegree.

See more: ozsvath-szabo-kauffman-states-bordered p.106 -/
noncomputable def BigradedUVComplex.IsComplex.bigradedHomology {C : BigradedUVComplex}
    (hC : C.IsComplex) : BigradedUVModule where
  carrier := C.homology
  piece := C.homologyPiece
  isInternal := by
    classical
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
    · rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hx
      refine DFinsupp.ext fun p => ?_
      by_cases hp : p ∈ x.support
      · exact Subtype.ext (hC.eq_zero_of_sum_homologyPiece x.support (fun p => x p)
          (fun p _ => (x p).2) hx p hp)
      · exact DFinsupp.notMem_support_iff.1 hp
    · refine AddSubmonoid.closure_le (S := AddMonoidHom.mrange _).2 ?_
        (hC.mem_closure_homologyPiece x)
      refine Set.iUnion_subset fun p y hy => ?_
      exact ⟨DirectSum.of (fun p : ℤ × ℚ => C.homologyPiece p.1 p.2) p ⟨y, hy⟩,
        DirectSum.coeAddMonoidHom_of _ _ _⟩
  U_smul_mem := C.U_smul_mem_homologyPiece
  V_smul_mem := C.V_smul_mem_homologyPiece

end BorderedKnot
