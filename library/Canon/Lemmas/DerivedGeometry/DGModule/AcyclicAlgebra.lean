import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars

/-!
# Modules over an acyclic algebra

The modules over a dg algebra are all zero exactly if the unit of the algebra is a boundary, as
for the algebra with one generator whose differential is `1`.

## Main results

* `DerivedGeometry.isZero_modules_iff`
* `DerivedGeometry.exists_subsingleton_zeroHomology`
-/

universe u

open CategoryTheory Limits InfinityCat CommDGAlgCat DerivedGeometry.DGModule

namespace DerivedGeometry

/-- **The modules over an algebra are zero** exactly if its homology in degree zero is. -/
theorem isZero_modules_iff {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} :
    (∀ X : SSet.hoFunctor.obj (moduleCategory R), IsZero X) ↔ Subsingleton (zeroHomology R.1) := by
  refine ⟨fun h => ⟨fun _ _ => bijective_scalarEnd_unitObject.1 ((h _).eq_of_src _ _)⟩,
    fun h X => ?_⟩
  have key : ∀ Y Z : SSet.hoFunctor.obj (moduleCategory R), Nonempty (Unique (Y ⟶ Z)) :=
    fun Y Z => by
    obtain ⟨M, rfl⟩ := exists_hoObj_eq Y
    obtain ⟨N, rfl⟩ := exists_hoObj_eq Z
    have := Module.subsingleton (zeroHomology R.1) (homHomology M.toDGModule N.toDGModule 0)
    exact ⟨⟨⟨hoClass 0⟩, fun f => by
      obtain ⟨y, rfl⟩ := hoClass_bijective.2 f
      exact congrArg hoClass (Subsingleton.elim _ _)⟩⟩
  exact ⟨key X, fun Y => key Y X⟩

/-- There is a semifree algebra in which `1` is a boundary. -/
theorem exists_subsingleton_zeroHomology (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, Subsingleton (zeroHomology R.1) := by
  let E := CellExtension.ofCycles (groundAlgebra k) (fun _ : PUnit.{u + 1} => 1)
    (fun _ => (1 : (groundAlgebra k).obj.carrier)) (fun _ => by
      simpa using SetLike.one_mem_graded (groundAlgebra k).obj.deg) fun _ => DGAlgCat.d_unit _
  refine ⟨⟨E.total, E.isSemifree_total (isSemifree_groundAlgebra k)⟩,
    subsingleton_of_zero_eq_one (Ideal.Quotient.eq_zero_iff_mem.2 ?_).symm⟩
  exact ⟨E.gen PUnit.unit, E.gen_mem _, E.d_gen _⟩

end DerivedGeometry
