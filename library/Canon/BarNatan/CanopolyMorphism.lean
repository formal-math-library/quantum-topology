/-
Morphisms from the canopoly of cobordisms to the canopoly of dotted cobordisms.
-/
import Canon.BarNatan.DotlOperation
import Canon.BarNatan.PlanarOperation
import Mathlib.CategoryTheory.Pi.Basic

/-!
# From the canopoly of cobordisms to the canopoly of dotted cobordisms

The categories `Cob³/l` of cobordisms form a canopoly, and so do the categories `Cob³•/l` of dotted
cobordisms: planar arc diagrams place smoothings and morphisms into their holes.  A morphism between
canopolies consists of functors that respect these operations.

## Main definitions

* `FurtherNotions.RespectsOperations`: functors respect operations of the planar arc diagrams.
* `BarNatan.IsCanopolyMorphism`: functors from `Cob³/l` to `Cob³•/l` respect the operations of the
  planar arc diagrams.
-/

open CategoryTheory BarNatan

universe v u v' u'

/-- Planar arc diagrams `D` act on categories `C k`, one for every number `k` of boundary points, by
functors `op D`, and on categories `C' k` by functors `op' D`.  The functors `F k` respect these
operations: if objects or morphisms are placed into the holes of `D`, the functor sends the result
to what one obtains by placing their images into the holes. -/
def FurtherNotions.RespectsOperations {C : ℕ → Type u} [∀ k, Category.{v} (C k)] {C' : ℕ → Type u'}
    [∀ k, Category.{v'} (C' k)]
    (op : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
      PlanarArcDiagram (Fin d) ks k → (∀ i, C (ks i)) ⥤ C k)
    (op' : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
      PlanarArcDiagram (Fin d) ks k → (∀ i, C' (ks i)) ⥤ C' k)
    (F : ∀ k, C k ⥤ C' k) : Prop :=
  ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k),
    op D ⋙ F k = Functor.pi (fun i => F (ks i)) ⋙ op' D

namespace BarNatan

/-- The functors `F k` from the categories `Cob³/l` to the categories `Cob³•/l`, for smoothings with
`k` boundary points, form a **morphism of canopolies**: they respect the operations of all planar
arc diagrams `D`.  Equivalently they form a map of the planar algebras of all morphisms
(`BarNatan.isCanopolyMorphism_iff_map_coblOp`); to regard cobordisms as dotted cobordisms without
dots is one (`BarNatan.isCanopolyMorphism_toDotted`).  If smoothings or morphisms of `Cob³/l` are
placed into the holes of `D`, the functor sends the result to what one obtains by placing their
images into the holes.

See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.51
Convention: the two canopolies are fixed, cobordisms modulo the local relations over `ℤ` and dotted cobordisms modulo theirs over `R`; the functors respect the operations strictly, not up to isomorphism. -/
def IsCanopolyMorphism {R : Type} [CommRing R] (F : ∀ k, Cob3l k ⥤ Cob3Dotl R k) : Prop :=
  FurtherNotions.RespectsOperations (fun D => D.toArcDiagram.coblOp D.planar)
    (fun D => D.toArcDiagram.dotlOp D.planar) F

end BarNatan
