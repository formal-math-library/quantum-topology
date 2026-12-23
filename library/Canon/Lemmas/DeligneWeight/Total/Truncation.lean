/-
The canonical truncations of functors on log pairs.
-/
import Canon.Lemmas.DeligneWeight.Purity.Truncation
import Canon.Lemmas.DeligneWeight.Total.Components
import Canon.Lemmas.DeligneWeight.Total.Cone

/-!
# Canonical truncations of functors on log pairs

The complexes that a functor gives have their canonical truncations, and a natural transformation
respects these.  An automorphism of a functor on log pairs gives one of the weight spectral sequence
of each functor that natural quasi-isomorphisms join to it.

## Main definitions

* `FurtherNotions.DeligneWeight.ComponentPairFunctor.truncate F`: the complexes of the functor `F` with
  their canonical truncations.
* `FurtherNotions.DeligneWeight.PairFunctor.SpectralEquiv.conjugation`: the automorphism.
-/

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v w

attribute [local instance] Module.Grassmannian.classicalTopology

namespace ComponentPairFunctor

/-- The complexes of a functor with their **canonical truncations**. -/
def truncate (F : ComponentPairFunctor.{u}) : ComponentPairFunctor.{u} where
  obj P c := (F.obj P c).truncate
  map hf := (F.map hf).truncate
  map_comp := F.map_comp

/-- A natural transformation respects the canonical truncations. -/
def Hom.truncate {F : ComponentPairFunctor.{u}} {G : ComponentPairFunctor.{v}} (φ : F.Hom G) :
    F.truncate.Hom G.truncate where
  app P c := (φ.app P c).truncate
  app_map := φ.app_map

/-- The complexes of a functor **without their filtrations**. -/
def unfiltered (F : ComponentPairFunctor.{u}) : ComponentPairFunctor.{u} where
  obj P c := (F.obj P c).unfiltered
  map hf := { F.map hf with f_mem := (F.map hf).f_mem }
  map_comp := F.map_comp

/-- The canonical truncations of complexes with filtrations like those by the number of poles are
contained in the steps of these filtrations. -/
def truncateHom {F : ComponentPairFunctor.{u}} (h : ∀ P c, (F.obj P c).IsPoleFiltration) :
    F.unfiltered.truncate.Hom F where
  app P c := (h P c).truncateHom
  app_map _ _ := rfl

end ComponentPairFunctor

variable {F : PairFunctor.{u}} {G : PairFunctor.{v}} {K : PairFunctor.{w}}

/-- The **automorphism of the weight spectral sequence** of `F` that the automorphism `c` of `G`
gives, along natural quasi-isomorphisms from `K` to both. -/
def PairFunctor.SpectralEquiv.conjugation {f : K.Hom F} {g : K.Hom G} {c : G.Hom G}
    (hf : ∀ P, (f.app P).cechHom.IsQuasiIso) (hg : ∀ P, (g.app P).cechHom.IsQuasiIso)
    (hc : ∀ P, (c.app P).cechHom.IsQuasiIso) : SpectralEquiv F F :=
  ((ofHom f hf).symm.trans (ofHom g hg)).trans
    ((ofHom c hc).trans ((ofHom g hg).symm.trans (ofHom f hf)))

end FurtherNotions.DeligneWeight
