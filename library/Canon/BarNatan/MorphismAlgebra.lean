/-
The planar algebra of the morphisms of the cobordism categories.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Laws
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The planar algebra of the morphisms of `Cob³/l`

The morphisms of the categories `Cob3l k`, for all numbers `k` of boundary points, form a planar
algebra: a planar arc diagram with `d` holes sends `d` morphisms, one for every hole and with as
many boundary points as the hole has marked points, to the morphism obtained by placing them
into the cylinders over its holes, where they are joined by the curtains over its arcs
(`BarNatan.ArcDiagram.coblMap`).

In the source planar arc diagrams and smoothings are taken up to planar isotopy.  Here a smoothing
is recorded by its arcs and by a set of loops, and a planar arc diagram makes the loops of its value
out of its own closed arcs, of the loops in its holes and of the closed curves through its seams.
So a morphism placed into the hole of a radial diagram comes back between smoothings whose loops are
named anew, and morphisms placed into nested diagrams in one step and in two steps go between
smoothings whose loops are named differently.  The two laws of a planar algebra therefore hold up to
the names of the loops: one renaming for every smoothing carries one side to the other, for all
morphisms at once.

## Main definitions

* `BarNatan.Cob3l.Mor k`: the morphisms of `Cob3l k`.
* `ComplementaryLemmas.PlanarMorphisms.MorphismAlgebra`: planar algebras on the morphisms of `Cob³/l`.
* `BarNatan.Cob3l.Mor.planarAlgebra`: the planar algebra of the morphisms of `Cob³/l`.
-/

open CategoryTheory BarNatan

/-- The morphisms of `Cob³/l` with `k` boundary points: all the morphisms of the category
`Cob3l k`, between any two of its objects. -/
abbrev BarNatan.Cob3l.Mor (k : ℕ) : Type 1 := Arrow (Cob3l k)

namespace ComplementaryLemmas.PlanarMorphisms

open Cob3l (Mor)

/-- A planar algebra on the morphisms of the categories `Cob3l k`, graded by the number `k` of
boundary points: every planar arc diagram makes a smoothing out of smoothings for its holes (`obj`)
and a morphism out of morphisms for its holes (`op`), between the smoothings made out of their ends.
The radial diagrams act as identities, and the operations are associative: if `F` is the diagram
obtained by placing diagrams `E i` into the holes of `D`, its holes being numbered hole after hole
of `D`, then the operation of `F` is the operation of `D` applied to the results of the operations
of the `E i`.

A diagram may name the loops of the smoothings that it makes.  So each law comes with a renaming of
the loops for every smoothing, or for every family of smoothings, and the cylinders along these
renamings carry one side of the law to the other for all morphisms.

See more: bar-natan-tangles-cobordisms p.23
Convention: this is the source's notion of a planar algebra for the sets of morphisms of `Cob³/l`; a smoothing is recorded by its arcs and a set of loops, and the laws hold up to one renaming of the loops of every smoothing, the same for all morphisms. -/
structure MorphismAlgebra where
  /-- The smoothing that a planar arc diagram makes out of smoothings for its holes. -/
  obj : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
    PlanarArcDiagram (Fin d) ks k → (∀ i, Cob3l (ks i)) → Cob3l k
  /-- The morphism that a planar arc diagram makes out of morphisms for its holes. -/
  op : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (f : ∀ i, Mor (ks i)), obj D (fun i => (f i).left) ⟶ obj D fun i => (f i).right
  /-- The radial diagrams act as identities, up to the names of loops. -/
  op_radial : ∀ (k : ℕ) (D : PlanarArcDiagram (Fin 1) (fun _ => k) k),
    D.toArcDiagram = ArcDiagram.radial k →
    ∃ a : ∀ X : Cob3l k, (obj D fun _ => X).smoothing.Iso X.smoothing, ∀ f : Mor k,
      op D (fun _ => f) ≫ (renameLoops (a f.right)).hom = (renameLoops (a f.left)).hom ≫ f.hom
  /-- Associativity, up to the names of loops: placing diagrams into the holes of a diagram composes
  the operations. -/
  op_subst : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
    (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
    D.IsSubst E finSigmaFinEquiv F →
    ∃ a : ∀ X : ∀ i j, Cob3l (ls i j),
        (obj F fun c => X (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2).smoothing.Iso
          (obj D fun i => obj (E i) (X i)).smoothing,
      ∀ f : ∀ i j, Mor (ls i j),
        op F (fun c => f (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≫
            (renameLoops (a fun i j => (f i j).right)).hom =
          (renameLoops (a fun i j => (f i j).left)).hom ≫
            op D fun i => Arrow.mk (op (E i) (f i))

end ComplementaryLemmas.PlanarMorphisms

open ComplementaryLemmas.PlanarMorphisms in
/-- **The planar algebra of the morphisms of `Cob³/l`**: a planar arc diagram `D` takes morphisms
`f i`, one for every hole `i` of `D` and with as many boundary points as that hole has marked
points, to the morphism obtained by placing them into the cylinders over the holes of `D` and
joining them along the curtains over the arcs of `D` (`BarNatan.ArcDiagram.coblMap`).

See more: standard textbooks
See more: bar-natan-tangles-cobordisms p.23
Convention: smoothings are recorded up to isotopy, by their arcs and a set of loops, and an operation names the loops of its value anew; so the two laws of a planar algebra hold up to one renaming of loops for every smoothing, natural in all morphisms. -/
noncomputable def BarNatan.Cob3l.Mor.planarAlgebra : MorphismAlgebra where
  obj D X := Cob3l.of (D.toArcDiagram.smoothing fun i => (X i).smoothing)
  op D f := D.toArcDiagram.coblMap D.planar fun i => (f i).hom
  op_radial _ D hD :=
    let ⟨a, ha⟩ := exists_iso_radial D hD
    ⟨a, fun f => ha f.hom⟩
  op_subst _ _ _ _ _ h :=
    let ⟨a, ha⟩ := exists_iso_subst h
    ⟨a, fun f => ha fun i j => (f i j).hom⟩
