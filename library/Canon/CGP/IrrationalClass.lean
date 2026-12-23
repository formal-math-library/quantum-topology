/-
Irrational cohomology classes of decorated surfaces.
-/
import Canon.CGP.DecoratedSurface

/-!
# Irrational classes of decorated surfaces

The cohomology class `ω` of a decorated surface, with coefficients in `ℂ / 2ℤ`, has a value on
every class of the first integral homology of the complement of the marked points.  The class is
irrational when none of these values, except the value on the zero class, is the class of a
rational number.  Classes are irrational generically, and for an irrational class the Torelli
group acts on the vector spaces of Blanchet, Costantino, Geer and Patureau-Mirand with infinite
order.

## Main definitions

* `CGP.DecoratedSurface.IsIrrational S`: the class of the decorated surface `S` is irrational.
-/

namespace CGP

namespace DecoratedSurface

variable {r : ℕ}

/-- The cohomology class of the decorated surface `S` is **irrational**: its value on every
non-zero class of the first integral homology of the complement of the marked points lies
outside `ℚ / 2ℤ`, that is, it is not the class modulo `2ℤ` of a rational number.

See more: bcgp-non-semisimple-tqft p.3
See more: bcgp-non-semisimple-tqft p.46
Convention: values outside ℚ/2ℤ as in Theorem 1.2 (§6.4's ℤ/2ℤ is the same without torsion); homology of the complement of marked points; every decorated surface: genus > 1 without marked points is §6.4's notion, lower genus gets the same condition as default; results needing a genus bound assume it. -/
def IsIrrational (S : DecoratedSurface r) : Prop :=
  ∀ x, x ≠ 0 → ∀ q : ℚ, S.periodHom x ≠ ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

end DecoratedSurface

end CGP
