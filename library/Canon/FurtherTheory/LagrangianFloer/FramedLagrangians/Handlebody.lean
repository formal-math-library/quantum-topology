/-
The framed Lagrangian of a handlebody.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.TwistedVariety

/-!
# The framed Lagrangian of a handlebody

## Main definitions

* `FurtherTheory.LagrangianFloer.framedLagrangian hU z φ`: the classes of the twisted
  representations which extend over the handlebody `U`.
-/

open FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] {S U : Set Y} {g : ℕ}

/-- The framed Lagrangian `L#` of a handlebody `U` with boundary `S`, a surface of genus `g` with
standard generators `φ` of its group at `z`, in the twisted character variety of `S# = S # T²`.  It
consists of the classes of the representations of `π₁(S# ∖ {w})` that factor through the free
product of `π₁(U)` and the group of the torus without `w`: their values at the first `2 * g`
generators come from a representation of `π₁(U)`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.16
See more: abouzaid-manolescu-sheaf-theoretic-model p.17
Convention: also for other sets `S ⊆ U`, when the group of `S` is that of the surface. -/
def framedLagrangian (hU : S ⊆ U) (z : S)
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup S z) : Set (TwistedCharacterVariety (g + 1)) :=
  TwistedCharacterVariety.mk '' {ρ | ∃ η : FundamentalGroup U ⟨z, hU z.2⟩ →* SL(2, ℂ),
    ∀ s : Fin g ⊕ Fin g,
      ρ.1 (.of (s.map Fin.castSucc Fin.castSucc)) = η (inclusionMap hU z (φ (.of s)))}

end FurtherTheory.LagrangianFloer

end
