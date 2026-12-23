/-
Pseudomonoids and balanced pseudomonoids on the object of the double delooping of `ℤ/4`.
-/
import Canon.Lemmas.Bicategory.DeloopFourBundle
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Pseudomonoids in the double delooping of `ℤ/4`

In the bicategory `DeloopFour.Deloop` the cells of a pseudomonoid on the object are elements of
`ℤ/4`, and its equations are linear equations between them and the structure constants of the
monoidal structure.  This file finds these equations by evaluation:

* the pentagon equation over the pentagonator `π` is `α = -π` (`pentagonLaw_iff`);
* the triangle equation over the middle 2-unitor `μ⁻¹` is `α + λ + μ⁻¹ = ρ` (`triangleLaw_iff`);
* the hexagon equations over the hexagonators `R`, `S` are `α = β - R` and `α = S - β`
  (`hexagonLaw_iff`, `hexagonLaw'_iff`);
* the balance equation over the syllepsis `σ` is `θ + 2β + σ = 0` (`balanceLaw_iff`), and the
  unit equation of the twist is `θ = 0` (`twistUnitLaw_iff`).

The pseudomonoids `pseudomonoid p m l` over `monoidal p m`, one for each value `l` of the left
unitor, and the balanced pseudomonoids `balanced p m y l` over `symMonBicat p m y` solve them.
Signs are visible, since `1 ≠ -1` in `ℤ/4`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.DeloopFour

/-- The only 1-cell of `Deloop`, as a multiplication on its object. -/
abbrev mulCell : tensorAssociator.tensorObj pt pt ⟶ pt := ()

/-- The only 1-cell of `Deloop`, as a unit of its object. -/
abbrev unitCell : tensorUnit.unit ⟶ pt := ()

/-- The pentagon equation over the pentagonator `π = p` holds for the associator `α = a`
exactly when `a = -p`: the associator enters one side three times and the other twice. -/
theorem pentagonLaw_iff (p a : ZMod 4) :
    Pseudomonoid.PentagonLaw (pentagonator p) mulCell (isoOf a) ↔ a = -p := by
  revert p a
  unfold Pseudomonoid.PentagonLaw
  decide +kernel

/-- The triangle equation over the middle 2-unitor `μ⁻¹ = m` holds for the associator `a` and
the unitors `x`, `y` exactly when `a + x + m = y`. -/
theorem triangleLaw_iff (l m r a x y : ZMod 4) :
    Pseudomonoid.TriangleLaw (twoUnitors l m r) mulCell unitCell (isoOf a) (isoOf x)
      (isoOf y) ↔ a + x + m = y := by
  have core : ∀ m a x y : ZMod 4,
      Pseudomonoid.TriangleLaw (twoUnitors 0 m 0) mulCell unitCell (isoOf a) (isoOf x)
        (isoOf y) ↔ a + x + m = y := by
    unfold Pseudomonoid.TriangleLaw
    decide +kernel
  exact core m a x y

/-- The first hexagon equation over the hexagonator `R = x` holds for the associator `a` and
the braiding `c` exactly when `a = c - x`. -/
theorem hexagonLaw_iff (x y a c : ZMod 4) :
    BalancedPseudomonoid.HexagonLaw (hexagonators x y) mulCell (isoOf a) (isoOf c) ↔
      a = c - x := by
  have core : ∀ x a c : ZMod 4,
      BalancedPseudomonoid.HexagonLaw (hexagonators x 0) mulCell (isoOf a) (isoOf c) ↔
        a = c - x := by
    unfold BalancedPseudomonoid.HexagonLaw
    decide +kernel
  exact core x a c

/-- The second hexagon equation over the hexagonator `S = y` holds for the associator `a` and
the braiding `c` exactly when `a = y - c`. -/
theorem hexagonLaw'_iff (x y a c : ZMod 4) :
    BalancedPseudomonoid.HexagonLaw' (hexagonators x y) mulCell (isoOf a) (isoOf c) ↔
      a = y - c := by
  have core : ∀ y a c : ZMod 4,
      BalancedPseudomonoid.HexagonLaw' (hexagonators 0 y) mulCell (isoOf a) (isoOf c) ↔
        a = y - c := by
    unfold BalancedPseudomonoid.HexagonLaw'
    decide +kernel
  exact core y a c

/-- The balance equation over the syllepsis `σ = s` holds for the braiding `c` and the twist
`t` exactly when `t + 2c + s = 0`: the double braiding has value `2c + s`. -/
theorem balanceLaw_iff (s c t : ZMod 4) :
    BalancedPseudomonoid.BalanceLaw (syllepsis s) mulCell (isoOf c) (isoOf t) ↔
      t + 2 * c + s = 0 := by
  revert s c t
  unfold BalancedPseudomonoid.BalanceLaw
  decide +kernel

/-- The unit equation of a twist `t` holds exactly when `t = 0`: whiskering does nothing in
`Deloop`. -/
theorem twistUnitLaw_iff (t : ZMod 4) :
    BalancedPseudomonoid.TwistUnitLaw unitCell (isoOf t) ↔ t = 0 := by
  revert t
  unfold BalancedPseudomonoid.TwistUnitLaw
  decide +kernel

/-- The pseudomonoid on the object of `Deloop` over `monoidal p m` with left unitor `λ = l`:
its associator is `-p` and its right unitor `-p + l + m`, as the pentagon and the triangle
equations demand. -/
def pseudomonoid (p m l : ZMod 4) : Pseudomonoid (monoidal p m) where
  carrier := pt
  mul := mulCell
  one := unitCell
  assoc := isoOf (-p)
  leftUnit := isoOf l
  rightUnit := isoOf (-p + l + m)
  pentagon := (pentagonLaw_iff p (-p)).2 rfl
  triangle := (triangleLaw_iff p m p (-p) l (-p + l + m)).2 rfl

/-- The balanced pseudomonoid on the object of `Deloop` over `symMonBicat p m y` with left
unitor `l`: its braiding is `p + y` and its twist is zero, as the hexagon equations, the
balance equation and the unit equation of the twist demand. -/
def balanced (p m y l : ZMod 4) : BalancedPseudomonoid (symMonBicat p m y) where
  toPseudomonoid := pseudomonoid p m l
  braid := isoOf (p + y)
  twist := isoOf 0
  hexagon := (hexagonLaw_iff (2 * p + y) y (-p) (p + y)).2 (by revert p y; decide)
  hexagon' := (hexagonLaw'_iff (2 * p + y) y (-p) (p + y)).2 (by revert p y; decide)
  balance := (balanceLaw_iff (-(2 * p + y + y)) (p + y) 0).2 (by revert p y; decide)
  twist_one := (twistUnitLaw_iff 0).2 rfl

end CategoryTheory.Bicategory.DeloopFour
