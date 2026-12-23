import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexes

/-!
# Tuples of complexes in degree zero

The tuples of complexes in degree zero are connective, so their chains give chains of connective
complexes over pointed finite sets, and a map of them is coCartesian there when it is one among all
tuples of complexes.

## Main definitions and results

* `DerivedGeometry.zeroTupleForms`: the chains of tuples in degree zero.
* `DerivedGeometry.isCoCartesianEdge_zeroTupleForms`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k]

/-- The tuples of complexes in degree zero. -/
def IsZeroTuple : ObjectProperty (SemifreeOperators (groundAlgebra k)) := fun X =>
  ∀ a (i : ℤ), i ≠ 0 → ∀ x ∈ (X.obj a).toDGModule.deg i, x = 0

variable {k} in
/-- A tuple of modules is in degree zero. -/
theorem isZeroTuple_moduleTuple {X : SemifreeOperators (groundAlgebra k)}
    (h : ∀ a, ∃ V : ModuleCat.{u} k, X.obj a = moduleComplex V) : IsZeroTuple k X := by
  intro a i hi
  obtain ⟨V, hV⟩ := h a
  rw [hV]
  exact fun x hx => eq_zero_of_mem_moduleComplex hi hx

/-- The chains of tuples in degree zero, as chains of connective complexes. -/
def zeroTupleForms :
    (nerve (IsZeroTuple k).FullSubcategory : SSet.{u + 1}) ⟶ (connectiveVect k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (nerveMap (IsZeroTuple k).ι ≫ constantForms (groundSemifree k)) (by
    rintro d _ ⟨y, rfl⟩ v a i hi x ⟨hx, -⟩
    rw [show x = 0 from ((y : ComposableArrows _ _).obj _).property a i hi.ne x hx]
    exact zero_mem _)

theorem zeroTupleForms_ι :
    zeroTupleForms k ≫ (connectiveVect k).ι =
      nerveMap (IsZeroTuple k).ι ≫ constantForms (groundSemifree k) :=
  rfl

/-- The chains of tuples lie over the sets of their positions. -/
theorem zeroTupleForms_app_proj (d : SimplexCategoryᵒᵖ)
    (x : ComposableArrows (IsZeroTuple k).FullSubcategory d.unop.len) :
    (connectiveVectProj k).app d ((zeroTupleForms k).app d x) =
      (x ⋙ (IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) :
        ComposableArrows FinPtd.{u + 1} d.unop.len) :=
  comp_app_of_comp_eq (constantForms_comp_toNFin (groundSemifree k)) d (x ⋙ (IsZeroTuple k).ι)

variable {k}

/-- A map of tuples in degree zero is coCartesian among connective complexes if it is so among all
complexes. -/
theorem isCoCartesianEdge_zeroTupleForms {X Y : (IsZeroTuple k).FullSubcategory} (F : X ⟶ Y)
    (h : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F.hom))) :
    IsCoCartesianEdge (connectiveVectProj k)
      ((zeroTupleForms k).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  refine (isCoCartesianEdge_fullSubcomplex_ι _ _).comp_of_app (p := (connectiveVect k).ι) ?_
  refine Eq.mpr (congrArg (IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))) ?_) h
  exact congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌))
    (nerveMap_app_mk₁ (IsZeroTuple k).ι F)

end DerivedGeometry
