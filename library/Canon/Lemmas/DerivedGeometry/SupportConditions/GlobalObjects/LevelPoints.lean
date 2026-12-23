import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.InfinityCat.RelativeNerveArrows
import Canon.Lemmas.InfinityCat.StrictTransport

/-!
# Strict diagrams of semifree algebras

A strict diagram of semifree algebras gives one of dg algebras, and maps of such diagrams bijective
on homology give invertible transformations of animated algebras.

## Main results

* `DerivedGeometry.isInvertibleTransformation_semifreeDiagram`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The semifree algebras with maps of dg algebras, as dg algebras. -/
abbrev semifreeDiagram : nerve (ULiftHom.{u + 1} (SemifreeAlgebraMaps k)) ⟶ DGAlgebra k :=
  CoherentNerve.nerveToCoherent (ULiftHom.down ⋙ algebraConstantForms k)

variable {k} {J : Type (u + 1)} [SmallCategory J]

/-- The nerve of a diagram of semifree algebras, as dg algebras. -/
theorem nerveMap_up_semifreeDiagram (F : J ⥤ SemifreeAlgebraMaps k) :
    nerveMap (F ⋙ ULiftHom.up) ≫ semifreeDiagram k =
      CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k) :=
  rfl

/-- Maps bijective on homology give an invertible transformation of diagrams of dg algebras. -/
theorem isInvertibleTransformation_semifreeDiagram [Algebra ℚ k]
    {F G : J ⥤ ULiftHom.{u + 1} (SemifreeAlgebraMaps k)} (c : F ⟶ G)
    (hc : ∀ j, IsHomologyBijective (c.app j).down.hom) :
    IsInvertibleTransformation
      (InfinityCat.nerveHomotopy c ≫ semifreeDiagram k ≫ toAnimated k) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  intro x
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hc j).isInvertibleEdge_algebraEdge
  refine (isInvertibleEdge_iff_edge _).2 ⟨(I.map (toAnimated k)).ofEq ?_⟩
  change (toAnimated k).app (op ⦋1⦌) (algebraEdge (c.app j).down.hom).edge =
    SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      InfinityCat.nerveHomotopy c ≫ semifreeDiagram k ≫ toAnimated k)
  rw [← Category.assoc _ (InfinityCat.nerveHomotopy c), SSet.yonedaEquiv_comp,
    component_nerveHomotopy]
  refine congrArg ((toAnimated k).app (op ⦋1⦌)) ?_
  exact congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (algebraMapHom (c.app j).down.hom))
      rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry
