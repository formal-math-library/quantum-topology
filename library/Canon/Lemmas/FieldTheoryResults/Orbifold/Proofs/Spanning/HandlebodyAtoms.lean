/-
The model surfaces that bound the standard handlebodies.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.Homfly.GraphBasis.Proofs.Existence.Transport
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.ConnectedSpanning

/-!
# The surfaces of the atoms

The standard handlebody of genus `g` is the thickened disc with `g` holes. Its boundary, with a
Lagrangian subspace, is the surface through which partners of vectors are compared.

## Main definitions

* `FieldTheoryResults.Orbifold.atomSurface g`: the model surface of genus `g`.
-/

open BordismB SkeinStructure.GraphBasis

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The model surface of genus `g`, with a Lagrangian subspace. -/
def atomSurface (g : ℕ) : BordismB.ExtendedSurface :=
  ⟨Model.surface g, _,
    (SkeinStructure.GraphBasis.exists_isLagrangianB (Model.surface g)).choose_spec⟩

end FieldTheoryResults.Orbifold

end
