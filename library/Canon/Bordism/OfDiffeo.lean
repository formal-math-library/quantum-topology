/-
The morphism of the bordism category attached to a diffeomorphism.
-/
import Canon.Bordism.Category
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The morphism of a diffeomorphism

An orientation-preserving diffeomorphism `f : M ≃ N` of closed oriented manifolds gives a morphism
from `M` to `N` in the bordism category: the class of the cylinder over `M` whose outgoing end is
read through `f`.  This is the cylinder construction, (2.17) of Carqueville–Runkel; the morphism
is an isomorphism, with inverse the morphism of the inverse diffeomorphism.

## Main definitions

* `BordismB.Hom.relabelOut f g hg`: the class `f` with its outgoing end read through a
  diffeomorphism `g`.
* `BordismB.Hom.ofDiffeo f hf`: the class of the bordism attached to an orientation-preserving
  diffeomorphism `f : M ≃ N`.
* `BordismB.ClosedOrientedManifold.isoOfDiffeo`: the isomorphism of the bordism category attached
  to an orientation-preserving diffeomorphism.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The class of bordisms `f` from `M` to `N`, seen as a class from `M` to `N'` through an
orientation-preserving diffeomorphism `g : N ≃ N'`: the class of any representative with its
outgoing end relabelled along `g`.  It does not depend on the representative, since relabelling
respects equivalence of bordisms. -/
def Hom.relabelOut (f : Hom M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) : Hom M N' :=
  Quotient.map (fun W => W.relabelOut g hg) (fun _ _ h => Equiv.relabelOut h g hg) f

/-- The class of the bordism attached to an orientation-preserving diffeomorphism `f : M ≃ N`:
the identity of `M`, the class of the cylinder over `M`, with its outgoing end read through
`f`, so that it is parametrised by `N`. -/
def Hom.ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : Hom M N :=
  Hom.relabelOut (𝟙 M) f hf

namespace ClosedOrientedManifold

/-- The isomorphism of the bordism category attached to an orientation-preserving diffeomorphism
`f : M ≃ N`: the class of the bordism attached to `f`, with inverse the class of the bordism
attached to the inverse of `f`. -/
def isoOfDiffeo {M N : ClosedOrientedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : M ≅ N where
  hom := Hom.ofDiffeo f hf
  inv := Hom.ofDiffeo f.symm hf.diffeomorph_symm
  hom_inv_id := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f hf hf.diffeomorph_symm
  inv_hom_id := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f.symm hf.diffeomorph_symm hf

end ClosedOrientedManifold

end BordismB
