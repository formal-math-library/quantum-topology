import Canon.AlgebraicTopology.FactorizationHomology.Conical

/-!
# Structures on a singular manifold

For a category of basics `B → Bsc` a structure on a singular manifold `X` is a lift to `B` of the
tangent classifier of `X`, the projection to `Bsc` of the basics over `X`.

## Main definitions

* `BManifold.BStructure B X`: the `B`-structures on `X`.
-/

open CategoryTheory Simplicial SSet Topology

noncomputable section

namespace BManifold

/-- A `B`-structure on a singular manifold `X`: a map from the basics over `X` to `B` whose
composite with `B → Bsc` is the projection to the basics, that is a lift of the tangent
classifier of `X`.  These are the `B`-manifolds with singular manifold `X`.

See more: ayala-francis-primer p.44
See more: ayala-francis-primer p.45
See more: ayala-francis-primer p.44
Convention: as for `BManifold.mfld`; the opposite of the exit-path ∞-category over `Bsc`, which unstraightens the presheaf of embeddings into `X`, is modelled by the basics over `X`. -/
def BStructure (B : CategoryOfBasics) (X : SnglrInfty) : Type 1 :=
  {g : basicsOver (yonedaEquiv.symm (snglrNerve.vertex X)) ⟶ B.carrier //
    g ≫ B.toBsc = basicsOver.toBsc (yonedaEquiv.symm (snglrNerve.vertex X))}

end BManifold
