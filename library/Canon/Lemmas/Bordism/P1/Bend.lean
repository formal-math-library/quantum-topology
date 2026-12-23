/-
Reversed surfaces and bent bordisms with p₁-structure.
-/
import Canon.Bordism.P1.DisjointUnion
import Canon.Lemmas.Bordism.P1.Reverse

/-!
# Reversed surfaces and bent bordisms with `p₁`-structure

The reversed surface carries the `p₁`-structure with the stabilising line turned round.  So the
outgoing end of a bordism with `p₁`-structure can be read as an incoming end with the reversed
surface.

* `BordismB.P1Surface.reverse M`: the reversed surface.
* `BordismB.P1Cobordism.bendOut W`: the bordism `W : M → N` as a bordism from `N̄ ⊔ M` to `∅`.
-/

open Manifold Module
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

/-- The reversed surface, with the stabilising line of the `p₁`-structure turned round. -/
def P1Surface.reverse (M : P1Surface) : P1Surface :=
  ⟨M.manifold.reverse, M.p1Structure.reverse⟩

/-- The bordism `W` from `M` to `N` as a bordism from `N̄ ⊔ M` to the empty surface. -/
def P1Cobordism.bendOut {M N : P1Surface} (W : P1Cobordism M N) :
    P1Cobordism (N.reverse.sum M) P1Surface.empty where
  bordism := W.bordism.bendOut
  p1Structure := W.p1Structure
  restrict_inCollar
    | Sum.inl y, u => by
      refine (congrArg (fun v => W.p1Structure.toFun _ (0, v)) ((stableEndMap_elimCollar_inl
        W.bordism.bendOut.isLocalDiffeomorph_inCollar 1 y u).trans
          ?_)).trans (W.restrict_outCollar (show N.manifold.carrier from y) (-u.1, u.2))
      exact congrArg (fun a : ℝ => mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.bordism.outCollar
        (halfLineMk 0, y) (EuclideanSpace.single (0 : Fin 1) a, u.2)) (by simp)
    | Sum.inr y, u => (congrArg (fun v => W.p1Structure.toFun _ (0, v)) (stableEndMap_elimCollar_inr
        W.bordism.bendOut.isLocalDiffeomorph_inCollar 1 y u)).trans
          (W.restrict_inCollar y u)
  restrict_outCollar y := isEmptyElim y

end BordismB
