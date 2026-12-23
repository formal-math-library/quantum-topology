/-
The twisted character variety of a surface as a space.
-/
import Canon.FurtherTheory.LagrangianFloer.TwistedCharacterVariety
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The space of the twisted character variety

## Main definitions

* `FurtherTheory.LagrangianFloer.TwistedCharacterVariety n`: the classes of the twisted
  representations of a surface of genus `n`.
* `FurtherTheory.LagrangianFloer.TwistedCharacterVariety.mk ρ`: the class of `ρ`.
-/

open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ}

variable (n) in
/-- The twisted character variety `X_tw(Σ)` of a surface `Σ` of genus `n`.  Without a point `w` the
surface has a free group, with standard generators `aᵢ, bᵢ`, and `∏ [aᵢ, bᵢ]` is a loop around `w`.
The points of `X_tw(Σ)` are the representations of this group in `SL₂(ℂ)` which take the loop to
`-1`, up to conjugation.  It has the quotient of the topology of the matrices at the generators.

See more: abouzaid-manolescu-sheaf-theoretic-model p.14
See more: abouzaid-manolescu-sheaf-theoretic-model p.7 -/
def TwistedCharacterVariety : TopCat where
  carrier := Quot fun ρ ρ' : TwistedRep (MulEquiv.refl (FreeGroup (Fin n ⊕ Fin n))) =>
    ∃ A : SL(2, ℂ), ∀ γ, ρ'.1 γ = A * ρ.1 γ * A⁻¹
  str := .coinduced (Quot.mk _) (.induced TwistedRep.matrices inferInstance)

/-- The class of a twisted representation. -/
def TwistedCharacterVariety.mk (ρ : TwistedRep (MulEquiv.refl (FreeGroup (Fin n ⊕ Fin n)))) :
    TwistedCharacterVariety n :=
  Quot.mk _ ρ

end FurtherTheory.LagrangianFloer

end
