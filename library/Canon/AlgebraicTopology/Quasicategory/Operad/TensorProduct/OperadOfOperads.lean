import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# The ∞-operad of ∞-operads

The small ∞-operads are the colours of a simplicial coloured operad, whose operations with several
inputs are the multilinear maps.  Its operadic nerve is the ∞-operad of small ∞-operads.

## Main definitions

* `SSet.OperadOfOperads`: the ∞-operad `Op(∞)^⊗` of small ∞-operads.
* `SSet.OperadOfOperads.proj`: its map to the nerve of pointed finite sets.

See more: Lurie, *Higher algebra*, Section 2.2.5.
-/

universe u

open InfinityCat FurtherNotions.SimplicialOperad

namespace SSet

/-- `Op(∞)^⊗ = N^⊗(Op∞^Δ)`: the operadic nerve of the simplicial coloured operad of small
∞-operads.  The space of operations from a finite family `O_i` to `O'` consists of the multilinear
maps: the maps from the product of the `O_i^⊗` to `O'^⊗` that lie over a smash product functor and
preserve inert morphisms.
See more: Lurie, Higher Algebra, Construction 2.2.5.12.
See more: lurie-ha p.222
Catalogue: ht-con-the-operad-op-of-small-operads. -/
noncomputable def OperadOfOperads : SSet.{u + 1} :=
  operadicNerve InfinityOperad.simplicialColoredOperad.{u}

/-- The structure map `Op(∞)^⊗ → N(Fin∗)`: a finite sequence of ∞-operads goes to the pointed set
of its indices.
See more: Lurie, Higher Algebra, Construction 2.2.5.12. -/
noncomputable def OperadOfOperads.proj : OperadOfOperads.{u} ⟶ NFin.{u + 1} :=
  operadicNerveProj InfinityOperad.simplicialColoredOperad.{u}

end SSet
