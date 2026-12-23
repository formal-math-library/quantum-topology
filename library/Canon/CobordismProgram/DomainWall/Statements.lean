import Canon.CobordismProgram.DomainWall
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold

/-!
# The cobordism hypothesis with domain walls, framed

For a symmetric monoidal `(∞, n + 1)`-category `C` with duals the field theories on the framed
bordisms of dimension `n + 1` with a domain wall form an `∞`-groupoid, and evaluation at the
interval that crosses the wall once identifies it with the space of all 1-morphisms of `C`.
-/

namespace CobordismProgram

open CategoryTheory HigherCat

/-- The cobordism hypothesis for framed bordisms with a domain wall. Let `n + 1 ≥ 1` be the
dimension and let `C` be a symmetric monoidal `(∞, n + 1)`-category with duals, presented as a
symmetric monoidal complete `(n + 1)`-fold Segal space. Then the symmetric monoidal functors to
`C` from the framed bordisms with a domain wall form an `∞`-groupoid, and evaluation at the
standard framed interval that crosses the wall once is a weak homotopy equivalence from the space
of these functors onto the space of all 1-morphisms of `C`.

Catalogue: qt-thm-w-cobordism-hypothesis-with-domain-walls

See more: lurie-classification-tft-cobordism-hypothesis p.104

Convention: the source's n ≥ 1 is n + 1 here; equivariance is dropped, as for framed bordisms with boundary. Bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); C is small; w runs from M₋ to M₊. -/
theorem cobordism_hypothesis_framed_domain_wall (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrWallGamma n (n + 1)) C) ∧
      IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) :=
  sorry

end CobordismProgram
