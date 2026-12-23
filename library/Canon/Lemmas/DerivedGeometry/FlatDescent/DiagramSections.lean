import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.FlatDescent.AlgebraCone
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModules

/-!
# Sections of single modules as diagrams

A map from the nerve of a category to the single modules is a coherent diagram of modules on any
small category mapping to it, and an extension of its algebras over an initial object adjoined
is an extension of those of the diagram.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.ofSection`, `DerivedGeometry.ModuleDiagram.AlgebraCone.ofSection`;
* `DerivedGeometry.ModuleDiagram.toSection`: a diagram, as a map to the single modules.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u + 1} C]
  {P : Type u} [Category.{u} P]

/-- A map to the single modules, as a diagram on a category mapping to its source. -/
noncomputable def ofSection (u' : P ⥤ C) (c : nerve C ⟶ (singleModules k : SSet.{u + 1})) :
    ModuleDiagram k P where
  simplex {n} σ := (c.app (op ⦋n⦌) (σ ⋙ u')).1
  simplex_comap f σ :=
    (NatTrans.naturality_apply (c ≫ (singleModules k).ι) f.op (σ ⋙ u')).symm
  toNFin_simplex {n} σ := (mem_ofSimplex_vertex_iff _ _).1 (c.app (op ⦋n⦌) (σ ⋙ u')).2

/-- A diagram on a category to which the source maps, as a map to the single modules. -/
noncomputable def toSection (D : ModuleDiagram k P) (e' : C ⥤ P) :
    nerve C ⟶ (singleModules k : SSet.{u + 1}) where
  app d := ↾fun x => ⟨D.simplex (n := d.unop.len) (x ⋙ e'),
    (mem_ofSimplex_vertex_iff _ _).2 (D.toNFin_simplex _)⟩
  naturality d d' θ := by
    ext x
    exact Subtype.ext (D.simplex_comap θ.unop (x ⋙ e')).symm

/-- An extension of the algebras of a section over an initial object adjoined, as one of the
algebras of its diagram. -/
noncomputable def AlgebraCone.ofSection (u' : P ⥤ C)
    {c : nerve C ⟶ (singleModules k : SSet.{u + 1})} (X : nerve (WithInitial C) ⟶ DGAlgebra k)
    (hc : c ≫ singleModulesProj k = nerveMap WithInitial.incl ≫ X)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star) = algebraVertex R) :
    (ModuleDiagram.ofSection u' c).AlgebraCone R where
  simplex {n} x := X.app (op ⦋n⦌) (x ⋙ WithInitial.map u')
  simplex_comap f x := (NatTrans.naturality_apply X f.op (x ⋙ WithInitial.map u')).symm
  simplex_incl {n} σ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋n⦌)) (σ ⋙ u')).symm
  simplex_star := (congrArg (X.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hR

end DerivedGeometry.ModuleDiagram
