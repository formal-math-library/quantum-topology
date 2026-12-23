import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.Representation.Equivariant
import Canon.InfinityCat.SymmetricMonoidal

/-!
# The operator category of complexes of comodules

An object is a finite tuple of complexes of comodules.  A map is a map of tuples of the underlying
complexes of vector spaces all of whose multilinear maps are equivariant, so maps to one complex
from several are the maps of complexes of comodules out of their tensor product.

Over a Hopf algebra of functions on an affine group `G` this is the category of operators of the
symmetric monoidal category of complexes of representations of `G`.

## Main definitions

* `DerivedGeometry.ComoduleTuple k H`: the category;
* `DerivedGeometry.ComoduleTuple.forget`, `DerivedGeometry.ComoduleTuple.toFinPtd`: its functors
  to tuples of complexes of vector spaces and to pointed finite sets;
* `DerivedGeometry.ComoduleTuple.restrict`: change of the bialgebra;
* `DerivedGeometry.ComoduleTuple.quasiIsoEdges`: the quasi-isomorphisms of complexes.
-/

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

/-- An object of the operator category of complexes of comodules over a bialgebra `H`: a pointed
finite set with a complex of comodules at each of its positions.

See more: standard textbooks -/
structure ComoduleTuple (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H] where
  /-- The pointed finite set of positions. -/
  index : FinPtd.{u}
  /-- The complexes. -/
  obj : Fin index.card → ComoduleComplex k H

namespace ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The tuple of underlying complexes of vector spaces. -/
noncomputable abbrev toModuleTuple (X : ComoduleTuple k H) : ModuleTuple.{u} k where
  alg := groundAlgebra k
  index := X.index
  obj a := (X.obj a).toDGModule

/-- A map of tuples of complexes of comodules: a map of the underlying tuples with equivariant
multilinear maps.

See more: standard textbooks
Convention: the tensor product of complexes of comodules is presented by the equivariant multilinear maps, with the Koszul sign on reordering; the variables keep the order of the tuple. -/
def Hom (X Y : ComoduleTuple k H) : Type u :=
  {f : X.toModuleTuple ⟶ Y.toModuleTuple // ∀ j, IsEquivariant (f.maps j)}

noncomputable instance : Category.{u} (ComoduleTuple k H) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun j => isEquivariant_proj j (ModuleTuple.fibre_id j)⟩
  comp f g := ⟨f.1 ≫ g.1, fun l =>
    isEquivariant_comp f.1.maps (g.1.maps l)
      (isPreimage_fibre f.1.indexHom g.1.indexHom l) f.2 (g.2 l)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (k H) in
/-- Forgetting the coactions. -/
noncomputable def forget : ComoduleTuple k H ⥤ ModuleTuple.{u} k where
  obj := toModuleTuple
  map f := f.1

variable (k H) in
/-- The functor to pointed finite sets. -/
noncomputable def toFinPtd : ComoduleTuple k H ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of X.index.card
  map f := f.1.indexHom

variable (k H) in
/-- The map from the nerve of the operator category to the nerve of pointed finite sets: a tuple
goes to its positions, a map to its map of positions.

See more: standard textbooks -/
noncomputable def proj : nerve (ComoduleTuple k H) ⟶ NFin.{u + 1} where
  app _ := ↾fun F => F ⋙ toFinPtd k H
  naturality _ _ _ := rfl

section restrict

variable {H' : Type u} [CommRing H'] [Bialgebra k H']

/-- Change of the bialgebra along a map `H → H'`, on tuples: for affine groups, restriction of
representations along a homomorphism, with its monoidal structure.

See more: standard textbooks -/
noncomputable def restrict (h : H →ₐc[k] H') : ComoduleTuple k H ⥤ ComoduleTuple k H' where
  obj X := ⟨X.index, fun a => (X.obj a).restrict h⟩
  map {X _} f :=
    ⟨{ algHom := f.1.algHom
       indexHom := f.1.indexHom
       maps := fun j => restrictMap h (f.1.maps j) },
      fun j => isEquivariant_restrictMap h (f.2 j)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end restrict

/-- A complex of comodules, as a tuple with one position. -/
abbrev single (M : ComoduleComplex k H) : ComoduleTuple k H :=
  ⟨FinPtd.of 1, fun _ => M⟩

/-- A complex of comodules, as an object of the fibre over the set with one point.

See more: standard textbooks -/
noncomputable def objectVertex (M : ComoduleComplex k H) :
    (underlying (proj k H) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (single M), by
    show (proj k H).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (single M)) ∈
      (SSet.Subcomplex.ofSimplex (NFin.pt.{u + 1} 1)).obj (Opposite.op ⦋0⦌)
    rw [show (proj k H).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (single M)) = NFin.pt 1 from
      ComposableArrows.ext₀ rfl]
    exact SSet.Subcomplex.mem_ofSimplex_obj _⟩

/-- The edges of the complexes of comodules, the fibre over the set with one point, given by
quasi-isomorphisms.

See more: standard textbooks -/
noncomputable def quasiIsoEdges :
    Set ((underlying (proj k H) : SSet.{u + 1}) _⦋1⦌) :=
  {e | ModuleTuple.IsQuasiIso
    ((forget k H).map ((show ComposableArrows (ComoduleTuple k H) 1 from e.1).hom))}

end ComoduleTuple

end DerivedGeometry
