/-
Morphisms of canopolies on the planar algebras of all morphisms.
-/
import Canon.BarNatan.CanopolyMorphism
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Morphisms of canopolies and planar algebras of morphisms

The morphisms of all the categories of a canopoly form a planar algebra.  Functors make up a
morphism of canopolies exactly when they respect the operations of this planar algebra.

## Main result

* `BarNatan.isCanopolyMorphism_iff_map_coblOp`
-/

open CategoryTheory

namespace BarNatan

/-- **A morphism of canopolies is a map of the planar algebras of morphisms.**  Functors `F k` from
`Cob³/l` to `Cob³•/l` form a morphism of canopolies exactly when, for every planar arc diagram `D`
and all cobordisms `f i` for its holes, the image of the cobordism that `D` glues from the `f i` is
the dotted cobordism that `D` glues from their images. -/
theorem isCanopolyMorphism_iff_map_coblOp {R : Type} [CommRing R]
    (F : ∀ k, Cob3l k ⥤ Cob3Dotl R k) :
    IsCanopolyMorphism F ↔
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        {S S' : ∀ i, Cob3l (ks i)} (f : S ⟶ S'),
        Arrow.mk ((F k).map ((D.toArcDiagram.coblOp D.planar).map f)) =
          Arrow.mk ((D.toArcDiagram.dotlOp D.planar).map
            ((Functor.pi fun i => F (ks i)).map f)) :=
  ⟨fun h {_ _ _} D _ _ f => congrArg (fun G => Arrow.mk (G.map f)) (h D),
    fun h {_ _ _} D => Arrow.functor_ext fun _ _ f => h D f⟩

end BarNatan
