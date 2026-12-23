/-
The Euler characteristic of the hat grid homology of a knot and of a link: statements.
-/
import Canon.Alexander.Multivariable
import Canon.Algebra.GradedEulerChar
import Canon.Diagram.Presents
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.Grid.SignAssignment
import Canon.LinkPoly.SymmetrizedAlexander
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Euler characteristic of hat grid homology: statements

* `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander`: for a grid diagram
  of a knot, the graded Euler characteristic of the hat version of grid homology is, up to sign,
  the symmetrised Alexander polynomial of the knot.
* `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_alexander`: for a grid diagram of a link
  with several components, the multi-graded Euler characteristic of the hat version of grid
  homology is, up to sign, the symmetrised multivariable Alexander polynomial of the link times
  the product of the `tᵢ^(1/2) - tᵢ^(-1/2)`.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- The Euler characteristic of hat grid homology (knots).  Let `G` be a planar grid diagram
presenting the knot `K` in the 3-sphere, and let `i` be a column of `G`; the hat version of grid
homology sets the variable of the `O` of column `i` to zero, and `HL-hat_d(G, s)` is its summand
in Maslov grading `d` and Alexander grading `s`, with coefficients in the field with two elements,
or in the integers with a sign assignment `S`.  Then the Euler characteristic
`χ(t) = ∑ (-1) ^ d * rank HL-hat_d(G, s) * t ^ s` is `ε * Δ_K(t)` for a sign `ε = ±1`, where
`Δ_K(t) = C_K(t^(1/2) - t^(-1/2))` is the symmetrised Alexander polynomial of `K`, obtained from
the Conway polynomial `C_K` of an oriented diagram `(D, o)` of `K`: the knot has such a diagram,
and the identity holds for every one.  The sum runs over all Maslov gradings `d` and all Alexander
gradings `s`, so the identity also says which powers of `t` occur in `χ`.  It is written in the
variable `T = t^(1/2)`, among the integral combinations of monomials `T ^ r` with rational
exponents `r`: the left side is `χ` with all exponents doubled, the right side is the Laurent
polynomial `Δ_K` in `T`.

Catalogue: qt-thm-euler-characteristic-of-grid-homology-of-a-knot

Convention: the symmetrised Alexander polynomial of K is LinkPoly.symmetrizedAlexander of an oriented diagram (D, o) of K, in the variable T = t^(1/2); χ(t) = ε Δ_K(t) is stated with all exponents doubled, in the group algebra of the rationals over ℤ; rank is Module.finrank.
First proved or stated (we believe): Ozsváth, Szabó (2004), Holomorphic disks and knot invariants [for knot Floer homology]; Rasmussen (2003), Floer homology and knot complements [independently, for knot Floer homology]; Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology [grid identification over F₂]. -/
theorem exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Diagram n) (hG : G.Presents K) (i : Fin n) :
    (∃ (D : _root_.Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
      ∀ (D : _root_.Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
        (∃ ε : ℤˣ, AddMonoidAlgebra.mapDomain (fun s : G.Component → ℚ => 2 * s (G.comp i))
            (Module.gradedEulerChar (ZMod 2) fun (d : ℤ) (s : G.Component → ℚ) =>
              G.gridHomology (ZMod 2) (fun _ => 1) {i} d s) =
            (ε : ℤ) • AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ))
              (LinkPoly.symmetrizedAlexander D o)) ∧
          ∀ S : SignAssignment n, ∃ ε : ℤˣ,
            AddMonoidAlgebra.mapDomain (fun s : G.Component → ℚ => 2 * s (G.comp i))
              (Module.gradedEulerChar ℤ fun (d : ℤ) (s : G.Component → ℚ) =>
                G.gridHomology ℤ S.sign {i} d s) =
            (ε : ℤ) • AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ))
              (LinkPoly.symmetrizedAlexander D o) :=
  sorry

/-- The Euler characteristic of hat grid homology (links with several components).  Let `K` be
an oriented link in the 3-sphere with `l > 1` numbered components and let `G` be a planar grid
diagram presenting `K`, the `O` of the column `start k` lying on the `k`-th component.  The hat
version of grid homology sets the variables of these `l` markings, one on each component, to
zero, and `HL-hat_d(G, s)` is its summand in Maslov grading `d` and Alexander multi-grading `s`,
with coefficients in the field with two elements, or in the integers with a sign assignment `S`.
Then the Euler characteristic `χ = ∑ (-1) ^ d * rank HL-hat_d(G, s) * t ^ s`, in which the
exponent of `t_k` is the Alexander grading of the `k`-th component, is
`ε * ∏ k, (t_k^(1/2) - t_k^(-1/2)) * Δ` for a sign `ε = ±1`, where `Δ` is the symmetrised
multivariable Alexander polynomial of `K`: the link has one, and the identity holds for every
one.

Catalogue: qt-thm-euler-characteristic-of-grid-homology-of-a-link

Convention: a monomial t^s, s in ℚ^l, is the basis element s of the group algebra of ℚ^l over ℤ; K has a symmetrised multivariable Alexander polynomial Δ, determined up to sign, and the claim is made for every one; the markings set to zero are those of the columns start k; rank is Module.finrank.
First proved or stated (we believe): Ozsváth, Szabó (2005), Holomorphic disks, link invariants and the multi-variable Alexander polynomial [for link Floer homology]; Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology [grid identification over F₂]; Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology [ℤ case, combinatorial proof]. -/
theorem exists_gradedEulerChar_gridHomology_eq_alexander {l : ℕ} (hl : 1 < l)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    {n : ℕ} (G : Diagram n) (start : Fin l → Fin n) (hG : G.PresentsAt start K) :
    (∃ Δ : AddMonoidAlgebra ℤ (Fin l → ℚ), K.IsSymmetrizedAlexanderPolynomial Δ) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin l → ℚ), K.IsSymmetrizedAlexanderPolynomial Δ →
        (∃ ε : ℤˣ, AddMonoidAlgebra.mapDomain
            (fun (s : G.Component → ℚ) (k : Fin l) => s (G.comp (start k)))
            (Module.gradedEulerChar (ZMod 2) fun (d : ℤ) (s : G.Component → ℚ) =>
              G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) d s) =
            (ε : ℤ) • ((∏ k : Fin l, (AddMonoidAlgebra.single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
              AddMonoidAlgebra.single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ))) * Δ)) ∧
          ∀ S : SignAssignment n, ∃ ε : ℤˣ, AddMonoidAlgebra.mapDomain
            (fun (s : G.Component → ℚ) (k : Fin l) => s (G.comp (start k)))
            (Module.gradedEulerChar ℤ fun (d : ℤ) (s : G.Component → ℚ) =>
              G.gridHomology ℤ S.sign (Finset.univ.image start) d s) =
            (ε : ℤ) • ((∏ k : Fin l, (AddMonoidAlgebra.single (Pi.single k (1 / 2 : ℚ)) (1 : ℤ) -
              AddMonoidAlgebra.single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ))) * Δ) :=
  sorry

end Diagram

end Grid
