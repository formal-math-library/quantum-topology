/-
The full subcategory of open boundary types of Costello's category of open–closed surfaces.
-/
import Canon.ChainFactorization.FullDGSubcategory
import Canon.ChainFactorization.OpenClosedMonoidal

/-!
# The category `O^d_Λ`

The open boundary types, those without closed boundaries, span a full subcategory of `OC^d_Λ`
closed under disjoint union.  Its inclusion is in `Canon.ChainFactorization.OpenCategory.Inclusion`.

The morphisms are cellular chains.  Over a field of characteristic zero the category is
quasi-isomorphic to `StatementNotions.OpenModuli.ModuliChains`, whose morphisms are the singular chains
on the moduli spaces of surfaces; this is proved in
`Canon.ChainFactorization.OpenCategory.Proofs.ModuliChains`.

## Main definitions

* `ChainFactorization.Open`: the category `O^d_Λ`.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory

variable (K : Type w) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The objects of `OC^d_Λ` without closed boundaries, those of the form `(0, O, s, t)`.

See more: costello-tcft-calabi-yau p.18 -/
def OpenClosed.hasNoClosed : ObjectProperty (OpenClosed K d L) := fun X =>
  X.boundary.numClosed = 0

/-- The category `O^d_Λ`: the full subcategory of `OC^d_Λ` on the objects `(0, O, s, t)`, those
without closed boundaries.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.18
Convention: `OC^d_Λ` is the cellular model of the chains on moduli with coefficients in `det^d`; its open part is `D^d_open` of p. 34, quasi-isomorphic to the chains on moduli by Lemma 6.1.7, proved here only over fields of characteristic 0 (`FurtherNotions.OpenCategory.quasiIsomorphic_moduliChains`). -/
abbrev Open : Type u := (OpenClosed.hasNoClosed K d L).FullSubcategory

variable {K d L}

theorem OpenClosed.hasNoClosed_tensorObj (X Y : OpenClosed K d L)
    (hX : OpenClosed.hasNoClosed K d L X) (hY : OpenClosed.hasNoClosed K d L Y) :
    OpenClosed.hasNoClosed K d L (DGSymmetricMonoidalCategory.tensorObj X Y) :=
  show X.boundary.numClosed + Y.boundary.numClosed = 0 by rw [hX, hY]

/-- `O^d_Λ` is a dg category: its complexes of morphisms are those of `OC^d_Λ`.

See more: costello-tcft-calabi-yau p.20
Convention: this is `D^d_open` of p. 34, the cellular model of the chains on moduli with coefficients in `det^d`; Lemma 6.1.7 of the source says it is quasi-isomorphic to them, which is proved here only over fields of characteristic 0 (`FurtherNotions.OpenCategory.quasiIsomorphic_moduliChains`). -/
instance Open.chainDGCategory : ChainDGCategory K (Open K d L) :=
  fullChainDGCategory _

/-- `O^d_Λ` is differential graded symmetric monoidal under the disjoint union of `OC^d_Λ`.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.20
Convention: this is `D^d_open` of p. 34, the cellular model of the chains on moduli with coefficients in `det^d`; Lemma 6.1.7 of the source, not proved here, says it is quasi-isomorphic to them. -/
instance Open.disjointUnion : DGSymmetricMonoidalCategory K (Open K d L) :=
  fullDGSymmetricMonoidal _ OpenClosed.hasNoClosed_tensorObj

end ChainFactorization

end
