import Canon.AlgebraicGeometry.FundamentalGroup.PartialFrobenius
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- The `n`-fold iterate `F_X^n` of the absolute `p`-Frobenius of a scheme `X` of
characteristic `p`: the identity on the underlying space and `s ↦ s ^ p ^ n` on sections. For
`n = 0` it is `𝟙 X`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.1.
Catalogue: rt-con-frobenius-morphism. -/
noncomputable def Scheme.iterateFrobenius (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    X ⟶ X :=
  End.of (X.absoluteFrobenius p h) ^ n

/-- The `q`-power Frobenius `Fr_q : X ⟶ X` of a scheme `s : X ⟶ Spec F_q` over a finite field
`F_q` of characteristic `p`, with `q = p ^ f`: the `f`-fold iterate of the absolute Frobenius. It
is the identity on the underlying space and raises coordinates to the `q`-th power, and it is a
morphism over `Spec F_q`. Its `n`-th power `Fr_n = Fr_q ^ n` is taken in `End X`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.1.
Catalogue: rt-con-frobenius-morphism. -/
noncomputable def Scheme.frobeniusOver {X : Scheme.{u}} {F : Type u} [Field F] [Fintype F]
    [CharP F p] (s : X ⟶ Spec (.of F)) : X ⟶ X :=
  X.iterateFrobenius p
    (by
      have e := congrArg (fun a : F => s.appTop.hom ((Scheme.ΓSpecIso (.of F)).inv.hom a))
        (CharP.cast_eq_zero F p)
      simpa only [map_natCast, map_zero] using e)
    (Nat.log p (Fintype.card F))

end AlgebraicGeometry
