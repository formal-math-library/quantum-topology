/-
Factorization homology of framed or oriented surfaces.
-/
import Canon.FactorizationHomology.SurfaceDisks
import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.OverSliceCocone
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Factorization homology of surfaces

## Left Kan extensions from a simplicial subset

Let `p : P ⟶ N(Fin_*)` and `q : V ⟶ N(Fin_*)` present symmetric monoidal ∞-categories, let `D`
be a simplicial subset of `P` and `m` an object of the underlying ∞-category of `P`.

* `InfinityCat.subcomplexOver p D m`: the part of `D` over `m`, inside the fat slice over `m`
  of the underlying ∞-category of `P`.
* `InfinityCat.subcomplexOverCocone p D m`: the tautological cocone on the part of `D` over
  `m`.
* `InfinityCat.IsLeftKanExtendedAt q p D F m`: the map `F : P ⟶ V` is, at the object `m`, a
  left Kan extension of its restriction to `D`.

## Surfaces

* `FactorizationHomology.Mfld2Op.vertex M`: the object of the ∞-category of surfaces that a
  surface `M` is.
* `FactorizationHomology.IsSurfaceFactorizationHomology s b q A F`: the functor `F` on
  surfaces is the factorization homology `M ↦ ∫_M A` with coefficients in the disk algebra
  `A`, a left Kan extension of `A` along the inclusion of disks in surfaces.
* `FactorizationHomology.IsLeftKanExtendedFromDisk2 s b q F`: the functor `F` on surfaces is a
  left Kan extension of its restriction to disks.

## Sizes

The surfaces have their points in a universe `u`, and the two notions on surfaces have a
second universe `v`, that of the small sets: the colimits are asked at the surfaces whose set
of points is `v`-small.  For `v = u` these are all the surfaces.  A target such as the
presentable categories of a universe `w`, which form a simplicial set of the universe `w + 2`
and have the colimits of `w`-small diagrams only, is met with `u = w + 1` and `v = w`; every
second countable surface is `v`-small, whatever `v` is.
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory

namespace InfinityCat

variable {P V : SSet.{u}}

/-- The part of a simplicial subset `D` of `P` over an object `m` of the underlying
∞-category of `p : P ⟶ N(Fin_*)`: inside the fat slice over `m` of that ∞-category, the
simplices that the projection of the slice sends into `D`.  Its objects are the morphisms to
`m` from the objects of the underlying ∞-category that lie in `D`. -/
noncomputable def subcomplexOver (p : P ⟶ NFin.{u}) (D : P.Subcomplex)
    (m : (underlying p : SSet.{u}) _⦋0⦌) :
    (altSliceOver (SSet.yonedaEquiv.symm m)).Subcomplex :=
  D.preimage (altSliceOver.forget _ ≫ (underlying p).ι)

/-- The tautological cocone on the part of `D` over `m`: the map to the underlying
∞-category of `p : P ⟶ N(Fin_*)` whose edge at a morphism `d ⟶ m`, with `d` in `D`, is that
morphism.  It starts at the projection of the slice and ends at the constant map at `m`. -/
noncomputable def subcomplexOverCocone (p : P ⟶ NFin.{u}) (D : P.Subcomplex)
    (m : (underlying p : SSet.{u}) _⦋0⦌) :
    (subcomplexOver p D m : SSet.{u}) ⊗ Δ[1] ⟶ (underlying p : SSet.{u}) :=
  ((subcomplexOver p D m).ι ▷ Δ[1]) ≫ altSliceOver.cocone m

/-- The map `F : P ⟶ V` is, *at the object `m`, a left Kan extension of its restriction to
`D`*: the cocone that `F` makes on the part of `D` over `m` is a colimit cocone in the
underlying ∞-category of `q : V ⟶ N(Fin_*)`, with vertex `F(m)`. -/
def IsLeftKanExtendedAt (q : V ⟶ NFin.{u}) (p : P ⟶ NFin.{u}) (D : P.Subcomplex) (F : P ⟶ V)
    (m : (underlying p : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ (h : (subcomplexOver p D m : SSet.{u}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u}))
    (x : (underlying q : SSet.{u}) _⦋0⦌),
    h ≫ (underlying q).ι = subcomplexOverCocone p D m ≫ (underlying p).ι ≫ F ∧
      x.1 = F.app _ m.1 ∧ IsColimitCocone h x

end InfinityCat

noncomputable section

namespace FactorizationHomology

/-- The object of the ∞-category of surfaces, the underlying ∞-category of `Mfld2Op s`, that a
surface `M` is: the vertex of the family whose one member is `M`, which lies over the pointed
set `⟨1⟩`.

See more: lurie-htt p.41
Convention: the source identifies the objects of a topological category with the vertices of its nerve; a surface, an object of the category of surfaces, is here the vertex of its one-member family in the part of `Mfld2Op s` over `⟨1⟩`. -/
def Mfld2Op.vertex {s : Bool} (M : Surface.{u} s) :
    (InfinityCat.underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌ :=
  ⟨Mfld2Op.pt M, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (Mfld2Op.proj_pt M)⟩

variable {V : SSet.{u + 1}}

/-- The map `F`, a functor from the ∞-category of surfaces to the underlying ∞-category of
`q : V ⟶ N(Fin_*)`, is the *factorization homology* `M ↦ ∫_M A` with coefficients in the map
`A` from the disks `Disk2Op s b` to `V`: the map `A` is a `Disk₂`-algebra in the symmetric
monoidal ∞-category `q`, and `F` is a left Kan extension of `A` along the inclusion of disks
in surfaces.  That is, `F` is `A` on the disjoint unions of disks, and for every surface `M`
whose set of points is `v`-small the value `F(M) = ∫_M A` is a colimit, in the underlying
∞-category of `V`, of the diagram `Disk_{/M} → Disk → V` that sends an embedding in `M` of a
disjoint union `D` of disks to `A(D)`, through the maps that `F` assigns to these embeddings;
the disks over `M` are the simplices of the fat slice over `M` of the ∞-category of surfaces
that project into `Disk2Op s b`.

The universe `v` is that of the small sets, among which the source takes its surfaces and the
target has its colimits; the surfaces have their points in the universe `u`, and for `v = u`
the colimit is asked at every surface.  The value `∫_M A` is the value of `F` at
`Mfld2Op.vertex M`; a cone is a map out of a product with the interval.

See more: bzbj-integrating-quantum-groups p.17
See more: gjs-finiteness-skein-modules p.18
See more: bzbj-integrating-quantum-groups p.16; bzbj-integrating-quantum-groups p.17
Convention: a left Kan extension is unique only up to equivalence, so this is a relation between `A` and a functor `F`, false unless `A` is a disk algebra; the source's surfaces are those whose set of points is small for a universe `v`, all surfaces when `v = u`, and the colimit is asked at each of them. -/
def IsSurfaceFactorizationHomology (s b : Bool) (q : V ⟶ InfinityCat.NFin.{u + 1})
    (A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V)
    (F : (InfinityCat.underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (InfinityCat.underlying q : SSet.{u + 1})) : Prop :=
  IsDiskAlgebra s b q A ∧
    ((Disk2Op.{u} s b).preimage (InfinityCat.underlying (Mfld2Op.{u} s).2).ι).ι ≫ F ≫
        (InfinityCat.underlying q).ι = (Disk2Op.{u} s b).fromPreimage _ ≫ A ∧
    ∀ M : Surface.{u} s, Small.{v} M →
      InfinityCat.IsColimitCocone
        (InfinityCat.subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b)
          (Mfld2Op.vertex M) ≫ F)
        (F.app _ (Mfld2Op.vertex M))

/-- The map `F` from surfaces to `V` *is a left Kan extension of its restriction to the disks*
`Disk2Op s b`: for every surface `M` whose set of points is `v`-small, the cocone that `F`
makes on the disks over `M` is a colimit cocone in the underlying ∞-category of
`q : V ⟶ N(Fin_*)`, with vertex `F(M)`.  So `F(M)` is a colimit over the disks over `M` of the
restriction of `F` to disks, through the maps that `F` assigns to the embeddings of disks in
`M`.  The universe `v` is that of the small sets, among which the target has its colimits;
for `v = u`, the universe of the points of the surfaces, the colimit is asked at every surface.
The functor extended is the one that `F` gives on underlying ∞-categories, and a cone is a map
out of the product with the interval.

In the source's domain `q` presents an ∞-category as its part over `⟨1⟩` and `F` lies over
`N(Fin_*)`, so that it restricts to a functor between the underlying ∞-categories, and the
relation is the property of this functor.  For any other map `F`, or target `q`, the relation
still has the meaning of the formula: it asks that `F` carry the cones on the disks over each
such `M` into the underlying simplicial set of `q`, as colimit cocones there.

See more: lurie-htt p.289
See more: lurie-htt p.290
Convention: `C⁰` is the disks, `C` the `v`-small surfaces, with fat slices; outside the source's domain any map `F` of operadic simplicial sets and any target are admitted, the relation holding exactly when `F` takes the disks over each `M`, with their cones, to colimit cocones in the target's underlying part. -/
def IsLeftKanExtendedFromDisk2 (s b : Bool) (q : V ⟶ InfinityCat.NFin.{u + 1})
    (F : (Mfld2Op.{u} s).1 ⟶ V) : Prop :=
  ∀ M : Surface.{u} s, Small.{v} M →
    InfinityCat.IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) F (Mfld2Op.vertex M)

end FactorizationHomology
