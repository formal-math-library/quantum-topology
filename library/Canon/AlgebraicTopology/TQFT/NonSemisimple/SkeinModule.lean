import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The kernel of an evaluation of fillings

Skein modules of decorated manifolds are quotients by the combinations of fillings of a ball on
which a graph evaluation vanishes.
-/

/-- The kernel of the linear extension of an evaluation `ev` of fillings: the formal combinations
whose evaluation is zero.

This is only the last step in the definition of the space `R_U` of local skein relations of a sphere
decorated by `U`, not this space itself.  There the fillings are the decorated cobordisms from the
sphere to the empty surface whose manifold is a ball, the scalars are the complex numbers, and `ev`
is the Reshetikhin–Turaev evaluation of the ribbon graph of a filling, a morphism from `F(U)` to the
unit object.  Here the set `G` of fillings, the module `V` and `ev` are arbitrary. -/
noncomputable def ballFillingKernel {R G V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ev : G → V) : Submodule R (G →₀ R) :=
  LinearMap.ker (Finsupp.linearCombination R ev)
