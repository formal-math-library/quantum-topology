/-
The superselection sectors of a fusion theory.
-/
import Canon.FusionTheory.Basic

/-!
# Superselection sectors

The first of the basic data of a theory of anyons is a finite set, whose elements are called
superselection sectors, particle types or labels. A particle carries one of them, its anyonic
charge, and the splitting spaces of the theory are indexed by triples of them.

## Main definitions

* `FusionTheory.Sector T`: the superselection sectors of the fusion theory `T`.
-/

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The superselection sectors of a fusion theory `T`, also called its particle types or its
labels: the elements of the finite set `M` on which the theory is given. A sector is the anyonic
charge of a particle, and the sectors index the splitting spaces: for sectors `a`, `b`, `c` the
fusion theory records the basis `T.V a b c` of the space `V_c^{ab}` of splittings of `c` into
`a` and `b`.

See more: kitaev-anyons p.68
See more: kitaev-anyons p.19
See more: kitaev-anyons p.67
Convention: the theory of anyons is given by its algebraic data, a fusion theory; the set of sectors is part of these data and is not derived from the states of a physical system. -/
def Sector (_T : FusionTheory M) : Type _ :=
  M

instance Sector.instFintype (T : FusionTheory M) : Fintype T.Sector := by
  unfold Sector
  infer_instance

instance Sector.instDecidableEq (T : FusionTheory M) : DecidableEq T.Sector := by
  unfold Sector
  infer_instance

end FusionTheory
