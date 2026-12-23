import Canon.CobordismProgram.FreeBoundary
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis with boundary conditions

For a symmetric monoidal higher category with duals, a field theory on the framed bordisms with
free boundary is a boundary condition: a 1-morphism out of the unit, the value at the standard
half-interval.  The statement is given in every positive dimension and, as two steps, in the
dimensions one and two.
-/

namespace CobordismProgram

open CategoryTheory HigherCat

/-- **The framed cobordism hypothesis with boundary conditions**, in dimension `n + 1`.  Let `C`
be a symmetric monoidal `(∞, n + 1)`-category with duals.  The symmetric monoidal functors from
the framed bordisms with free boundary to `C` form an `∞`-groupoid; evaluation at the standard
framed half-interval is a weak homotopy equivalence onto the space of 1-morphisms of `C` with
source identified with the unit; and for every choice `e` of the unit this space is, by the
comparison map, weakly equivalent to the homotopy fibre over that unit object of the map that
takes the source of a 1-morphism.

Catalogue: qt-thm-w-cobordism-hypothesis-with-free-boundaries

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the framed variation, equivariance dropped; the source's n ≥ 1 is n + 1; C is a small symmetric monoidal complete (n+1)-fold Segal space; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem cobordism_hypothesis_free_boundary (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord n) C) ∧
      IsWeakEquivalence (evalHalfInterval n C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber C e) :=
  sorry

/-- **The framed cobordism hypothesis with boundary conditions in dimension one.**  Let `C` be a
symmetric monoidal `(∞, 1)`-category with duals.  The symmetric monoidal functors from the
framed bordisms with free boundary of dimension one to `C` form an `∞`-groupoid; evaluation at
the standard framed half-interval is a weak homotopy equivalence onto the space of 1-morphisms
of `C` with source identified with the unit; and for every choice `e` of the unit this space is,
by the comparison map, weakly equivalent to the homotopy fibre of the source over that unit
object.

Catalogue: qt-thm-w-step-free-boundaries-in-dimension-one

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the case n = 1 of Example 4.3.22 in framed form; C is a small symmetric monoidal complete Segal space; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem cobordism_hypothesis_free_boundary_one
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord 0) C) ∧
      IsWeakEquivalence (evalHalfInterval 0 C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber (n := 0) C e) :=
  sorry

/-- **The framed cobordism hypothesis with boundary conditions in dimension two.**  Let `C` be a
symmetric monoidal `(∞, 2)`-category with duals.  The symmetric monoidal functors from the
framed bordisms with free boundary of dimension two to `C` form an `∞`-groupoid; evaluation at
the standard framed half-interval is a weak homotopy equivalence onto the space of 1-morphisms
of `C` with source identified with the unit; and for every choice `e` of the unit this space is,
by the comparison map, weakly equivalent to the homotopy fibre of the source over that unit
object.

Catalogue: qt-thm-w-step-free-boundaries-in-dimension-two

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the case n = 2 of Example 4.3.22 in framed form; C is a small symmetric monoidal complete 2-fold Segal space; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem cobordism_hypothesis_free_boundary_two
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord 1) C) ∧
      IsWeakEquivalence (evalHalfInterval 1 C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber (n := 1) C e) :=
  sorry

end CobordismProgram
