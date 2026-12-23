import Canon.Braid.Plat
import Canon.BraidRep.Homological.Bigelow
import Canon.LinkPoly.Jones

/-!
# Bigelow's homological formula for the Jones polynomial

Bigelow writes the Jones polynomial of the plat closure of an oriented braid as the pairing of
the ball `S̃` with the image of the torus `T̃` under the braid, at `t = -q⁻¹`.
-/

namespace BraidRep.Homological

open Braid

open LaurentPolynomial in
/-- **Bigelow's homological definition of the Jones polynomial.**  Let `n ≥ 1`, let `2n`
punctures on the real axis of the unit disc and `n` boundary points below it be given, with a
choice `c̃` over the boundary points in the covering space of the configurations.  Let the braid
`β` on the `2n` punctures be represented by a word `w` in the half twists and their inverses, with
exponent sum `e`, and let the plat closure `L` of `w` be oriented, with writhe `wr`.  Then, with
`x = q^(1/4)`,

`(-x^2 - x^-2) V_L = (-x^3)^wr x^(-(e + 2n)) ⟨S̃, β T̃⟩ at t = -q⁻¹`,

where `V_L` is the Jones polynomial in the variable `q`.

Convention: the flag `true` is the counterclockwise half twist, drawn as the flag `true` crossing of `Braid.platClosure`, and the last letter acts first; the covering space is oriented by `(x_1, …, x_n, y_1, …, y_n)`, so the trivial braid pairs to `(-1 - q)^n`.

Catalogue: qt-thm-w-bigelow-s-homological-formula-for-the-jones-poly
First proved or stated (we believe): Lawrence (1993), A functorial approach to the one-variable Jones polynomial [essentially the same definition]; Bigelow (2002), A homological definition of the Jones polynomial [explicit form and new proof]. -/
theorem bigelow_jones (n : ℕ) (hn : 1 ≤ n) (D : PlatDisc n) (c : D.BaseLift)
    (β : DiscBraidGroup D.marked) (w : List (Fin (2 * n - 1) × Bool)) (hw : D.wordBraid w = β)
    (o : (platClosure n w).Orientation) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (isUnit_T 2).unit
        (LinkPoly.jones (platClosure n w) o) =
      C (((-1 : ℤˣ) ^ (platClosure n w).writhe o : ℤˣ) : ℤ) *
        T (3 * (platClosure n w).writhe o -
          ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ))) *
        PlatDisc.substitute
          (D.standardBallPairing c ((D.braidAction c β).val (D.torusClass c))) :=
  sorry

end BraidRep.Homological
