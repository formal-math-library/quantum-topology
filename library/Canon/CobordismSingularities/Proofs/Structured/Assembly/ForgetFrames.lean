import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.CobordismSingularities.Structured.ForgetFrames

/-!
# Equivariant maps out of free simplicial sets

The name used by the assembly for the lemma that equivariant maps out of a free simplicial set
into a Kan complex form a Kan complex.

## Main results

* `CobordismSingularities.Structured.kanComplex_equivariantHom`: equivariant maps out of a free
  simplicial set into a Kan complex form a Kan complex.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismSingularities.Structured

variable {G P : SSet.{u}} [GrpObj G] [ModObj G P]

/-- The equivariant maps out of a free simplicial set into a Kan complex form a Kan complex. -/
theorem kanComplex_equivariantHom
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    (Y : SSet.{u}) [ModObj G Y] [SSet.KanComplex Y] :
    SSet.KanComplex (equivariantHom G P Y).toSSet :=
  CobordismLurie.Equivariant.kanComplex_equivariantHom (Y := Y) hfree

end CobordismSingularities.Structured
