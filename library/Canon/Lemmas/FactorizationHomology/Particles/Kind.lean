import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.Particles.Configurations
import Canon.Lemmas.InfinityCat.SpacesTimes

/-!
# Particles on surfaces

The particles on a surface may be its points, or the planes that are embedded in it. The
configurations of particles with disjoint bodies form a space, on which the embeddings act.

## Main definitions

* `FactorizationHomology.ParticleKind`: the kinds of particles.
* `FactorizationHomology.ParticleKind.config`: the space of configurations.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory InfinityCat Topology

noncomputable section

namespace FactorizationHomology

/-- A *kind of particles* on surfaces. Every surface has a space of particles, on which the
embeddings act continuously. A particle has a body, a connected set of points of the surface, with
a centre that lies in an embedded plane, and a particle whose body lies in an embedded surface comes
from this surface. Compact families of particles can be shrunk into neighbourhoods of their
centres. -/
structure ParticleKind (s : Bool) where
  /-- The space of particles on a surface. -/
  space : Surface.{0} s → TopCat.{0}
  /-- The action of embeddings. -/
  act {M N : Surface.{0} s} : (M ⟶ N) → space M → space N
  act_id {M : Surface.{0} s} (x : space M) : act (𝟙 M) x = x
  act_comp {M N P : Surface.{0} s} (f : M ⟶ N) (g : N ⟶ P) (x : space M) :
    act (f ≫ g) x = act g (act f x)
  continuous_act (M N : Surface.{0} s) : Continuous fun p : (M ⟶ N) × space M => act p.1 p.2
  /-- The body of a particle. -/
  body {M : Surface.{0} s} : space M → Set M
  isPreconnected_body {M : Surface.{0} s} (x : space M) : IsPreconnected (body x)
  body_act {M N : Surface.{0} s} (f : M ⟶ N) (x : space M) :
    body (act f x) = Surface.Hom.toContinuousMap f '' body x
  /-- The centre of a particle. -/
  centre (M : Surface.{0} s) : C(space M, M)
  centre_mem {M : Surface.{0} s} (x : space M) : centre M x ∈ body x
  centre_act {M N : Surface.{0} s} (f : M ⟶ N) (x : space M) :
    centre N (act f x) = Surface.Hom.toContinuousMap f (centre M x)
  exists_plane {M : Surface.{0} s} (x : space M) :
    ∃ f : Surface.plane.{0} s ⟶ M, centre M x ∈ Set.range (Surface.Hom.toContinuousMap f)
  isEmbedding_act {M N : Surface.{0} s} (f : M ⟶ N) : IsEmbedding (act f)
  mem_range_act {M N : Surface.{0} s} (f : M ⟶ N) {y : space N}
    (hy : body y ⊆ Set.range (Surface.Hom.toContinuousMap f)) : y ∈ Set.range (act f)
  exists_shrinking {M : Surface.{0} s} {K : Set (space M)} (hK : IsCompact K) {V : Set M}
    (hV : IsOpen V) (hKV : ∀ x ∈ K, centre M x ∈ V) :
    ∃ φ : C(unitInterval × space M, space M), (∀ x, φ (0, x) = x) ∧
      (∀ t x, centre M (φ (t, x)) = centre M x) ∧ (∀ t x, body (φ (t, x)) ⊆ body x) ∧
        ∀ x ∈ K, body (φ (1, x)) ⊆ V

namespace ParticleKind

variable {s : Bool} (K : ParticleKind s) (M : Surface.{0} s)

/-- The configurations of particles on a surface: finite sets of particles with disjoint bodies. -/
def config : SSet.{0} :=
  TopCat.configurations (K.space M) fun x y => Disjoint (K.body x) (K.body y)

instance : SSet.KanComplex (K.config M) :=
  TopCat.kanComplex_configurations fun x h =>
    Set.disjoint_left.1 h (K.centre_mem x) (K.centre_mem x)

/-- The families of surfaces. -/
abbrev Families (s : Bool) : Type 1 :=
  OperadicNerve.Fam (Surface.forget.{0} s) (Surface.continuous_comp.{0} s)

variable {M}

/-- The configurations of particles on the members of a family. -/
def configFam (X : Families s) : CatFamily.{0} :=
  ⟨X.1, fun i => (⟨K.config (X.2 i), inferInstance⟩ : SSet.QCat.{0})⟩

end ParticleKind

end FactorizationHomology

end
