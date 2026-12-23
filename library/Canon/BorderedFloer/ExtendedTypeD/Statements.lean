/-
The structure theorem for extendable type D structures over the torus algebra.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.BorderedFloer.ExtendedTypeD

/-!
# Torus algebra modules are curves
-/

namespace BorderedFloer

/-- Every reduced extendable type D structure over the torus algebra is, up to homotopy
equivalence, the type D structure of finitely many immersed curves in the punctured torus
decorated with local systems, read in the parametrisation of the marked torus.

Catalogue: qt-thm-w-step-torus-algebra-modules-are-curves
See more: hrw-bordered-floer-homology p.6 ; hrw-bordered-floer-homology p.50 -/
theorem exists_decoratedCurves_of_reduced_extendable {G : Type*} [Fintype G] [DecidableEq G]
    (N : TypeD G) (hr : N.IsReduced) (he : N.IsExtendable) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)) :=
  sorry

end BorderedFloer
