/-
The morphisms of the category of decorated cobordisms.
-/
import Canon.CGP.DecoratedCobordism

/-!
# Diffeomorphism classes of decorated cobordisms

In the category `Cob` of Blanchet, Costantino, Geer and Patureau-Mirand an object is a decorated
surface and an arrow between two of them is a decorated cobordism seen up to diffeomorphism.
This file defines the type of these arrows.  The operations of `Cob` are relations between
representatives elsewhere in the library (`CGP.DecoratedCobordism.IsGluing`,
`CGP.DecoratedCobordism.IsDisjointUnion`).

## Main definitions

* `CGP.CobordismClass S T`: the arrows from `S` to `T`.
* `CGP.CobordismClass.mk M`: the arrow represented by the decorated cobordism `M`.
-/

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The **morphisms of `Cob`** from the decorated surface `S` to the decorated surface `T`: the
diffeomorphism classes of decorated cobordisms from `S` to `T`.

See more: bcgp-non-semisimple-tqft p.13
See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.12
See more: bcgp-non-semisimple-tqft p.13
Convention: this is the type of morphisms alone, the objects being `CGP.DecoratedSurface r`; composition, identities, tensor product and symmetry of `Cob` are relations between representatives and are not part of it. -/
def CobordismClass (S T : DecoratedSurface r) : Type 1 :=
  Quot (DecoratedCobordism.IsDiffeomorphic (S := S) (S' := T))

/-- The morphism of `Cob` represented by a decorated cobordism. -/
def CobordismClass.mk {S T : DecoratedSurface r} (M : DecoratedCobordism S T) :
    CobordismClass S T :=
  Quot.mk _ M

end CGP
