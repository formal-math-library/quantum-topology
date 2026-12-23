/-
Statement: when the Drinfeld double has a quasi-ribbon element.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Hopf.DualHopfAlgebra
import Canon.Hopf.Modulus
import Canon.FurtherTheorems.QuasiRibbon

/-!
# Quasi-ribbon elements of the Drinfeld double

The Drinfeld double of a finite-dimensional Hopf algebra has a quasi-ribbon element exactly when
both distinguished group-like elements have group-like square roots.
-/

universe u v

open Hopf

namespace FurtherTheorems

/-- **Kauffman–Radford criterion, first part.** A finite-dimensional Hopf algebra `H` over a field
has exactly one distinguished character `α`, a group-like element of `H*`, and exactly one
distinguished group-like element `g`, read off the right integrals on `H`. The Drinfeld double
`(D(H), R)` has a quasi-ribbon element if and only if there are group-like elements `l` of `H` and
`β` of `H*` with `l² = g` and `β² = α`.

Catalogue: qt-thm-w-part-drinfeld-double-2

See more: szl-ribbon-elements-drinfeld p.7 -/
theorem exists_isQuasiRibbon_iff (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    (∃! α : H →ₐ[k] k, IsDistinguishedCharacter k α) ∧
      (∃! g : H, IsRightDistinguishedGroupLike k g) ∧
      ∀ (α : H →ₐ[k] k) (g : H), IsDistinguishedCharacter k α → IsRightDistinguishedGroupLike k g →
        ((∃ v : DrinfeldDouble k H, IsQuasiRibbon k (DrinfeldDouble.rMatrix k H) v) ↔
          ∃ (l : H) (β : Dual k H), IsGroupLikeElem k l ∧ IsGroupLikeElem k β ∧ l * l = g ∧
            ∀ h : H, (β * β) h = α h) := sorry

end FurtherTheorems
