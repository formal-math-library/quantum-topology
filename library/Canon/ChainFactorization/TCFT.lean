/-
Open and open–closed topological conformal field theories.
-/
import Canon.ChainFactorization.FieldTheory
import Canon.ChainFactorization.OpenCategory.Inclusion

/-!
# Open and open–closed topological conformal field theories

An open theory of dimension `d` with branes in `Λ` is an h-split symmetric monoidal dg functor
from `O^d_Λ` to complexes, an open–closed theory one from `OC^d_Λ`.  The empty boundary type is
the unit object of both; as in the source, a theory need not send it to the ground field.

## Main definitions

* `ChainFactorization.closedCircles`: the objects with closed boundaries only.
* `ChainFactorization.emptyOpen`: the empty boundary type as an open one.
* `ChainFactorization.OpenTCFT`, `ChainFactorization.OpenClosedTCFT`: the two categories of
  theories.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory

variable (K : Type u) [Field K] (d : ℤ) (L : Type u)

/-- The object of `OC^d_Λ` with `C` closed boundaries and no open ones.

See more: costello-tcft-calabi-yau p.18 -/
def closedCircles (C : ℕ) : OpenClosed K d L := ⟨⟨C, 0, Fin.elim0, Fin.elim0⟩⟩

variable [CharZero K]

/-- The empty boundary type as an object of `O^d_Λ`: the unit of disjoint union, not the strip
`{λ, λ}` at which the unit of a brane `λ` lives.

See more: costello-tcft-calabi-yau p.18 -/
def emptyOpen : Open K d L := ⟨closedCircles K d L 0, rfl⟩

/-- The category of open TCFTs of dimension `d` with the fixed set of branes `Λ`: the h-split
symmetric monoidal dg functors from `O^d_Λ` to complexes over `K`, with the monoidal natural
transformations.  The category in which the set of branes varies along maps is
`OpenTCFTOverBranes`, of which this is the fibre at `Λ`.

The relations between the stable cells of `O^d_Λ` are changes of orientation alone
(`ChainFactorization.SurfaceCellsSanity.relation_iff_of_isSurface`); the rules that absorb small
discs put no further relation on these (`FurtherTheory.Costello.bijective_ofStable`).

See more: costello-tcft-calabi-yau p.8
See more: costello-tcft-calabi-yau p.27
Convention: `Λ` is fixed (p. 8), so morphisms keep it; maps of branes: `OpenTCFTOverBranes`; `O^d_Λ` is the cellular model of p. 34, quasi-isomorphic to chains on moduli by Lemma 6.1.7, so in characteristic zero with equivalent theories (`isHomotopyEquivalent_open`); nothing is asked at ∅ (p. 21). In full: `O^d_Λ` is the cellular model of p. 34, quasi-isomorphic to chains on moduli by Lemma 6.1.7 (not formalised), so in characteristic zero with equivalent theories (4.4.3); the equivalence of theories is proved by now. -/
abbrev OpenTCFT := FieldTheory.{u, u, u, u} K (Open K d L)

/-- The category of open–closed TCFTs of dimension `d` with branes in `Λ`: the h-split symmetric
monoidal dg functors from `OC^d_Λ` to complexes over `K`.

See more: costello-tcft-calabi-yau p.8
See more: costello-tcft-calabi-yau p.28
Convention: `Λ` is fixed, as in Theorem A; `OC^d_Λ` is the cellular model of pp. 33–36, incoming circles marked once, compared by the source only on its open part (Lemma 6.1.7); nothing is asked at the empty type (p. 21), so the zero functor is a theory. -/
abbrev OpenClosedTCFT := FieldTheory.{u, u, u, u} K (OpenClosed K d L)

/-- The dg functor of an open TCFT. -/
abbrev OpenTCFT.functor {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
    (Φ : OpenTCFT K d L) :
    DGSymmetricMonoidalCategory.LeftModule.{u, u, u, u} K (Open K d L) :=
  Φ.obj

/-- The dg functor of an open–closed TCFT. -/
abbrev OpenClosedTCFT.functor {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
    (Φ : OpenClosedTCFT K d L) :
    DGSymmetricMonoidalCategory.LeftModule.{u, u, u, u} K (OpenClosed K d L) :=
  Φ.obj

end ChainFactorization

end
