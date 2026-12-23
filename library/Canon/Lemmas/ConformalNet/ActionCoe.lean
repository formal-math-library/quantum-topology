/-
Actions of the algebras of a net as functions of their elements.
-/
import Canon.ConformalNet.Net

/-!
# Actions as functions of elements

Nets, sectors and intertwiners are full of values `π x` of actions
`π : M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)`.  Written out, each value repeats the structures of both rings
of operators.  Here the type of actions and its map to functions have names, and

`attribute [local instance] ConformalNet.actionCoe`

lets a file write its values with them.  Statements stay the same up to unfolding these names.

## Main definitions

* `ConformalNet.ActionOn`: the representations of an algebra on a Hilbert space, normal or not.
* `ConformalNet.actionCoe`: an action as a function of elements.
-/

noncomputable section

namespace ConformalNet

variable (M : VonNeumannAlgCat.{0}) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

/-- The unital `*`-representations of an algebra on a Hilbert space, normal or not: the limit of the
entries of diagonal operators along a free ultrafilter is one that is not normal. Sectors and
bimodules, whose actions are normal, ask for that in fields of their own. -/
abbrev ActionOn : Type := M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)

/-- Actions are functions of elements. -/
@[reducible] def actionFunLike : FunLike (ActionOn M K) M.Elements (K →L[ℂ] K) :=
  inferInstanceAs (FunLike (M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) M.Elements (K →L[ℂ] K))

/-- An action as a function of elements. -/
@[reducible] def actionCoe :
    CoeFun (M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) fun _ => M.Elements → K →L[ℂ] K :=
  ⟨fun π => @DFunLike.coe (ActionOn M K) M.Elements (fun _ => K →L[ℂ] K) (actionFunLike M K) π⟩

end ConformalNet
