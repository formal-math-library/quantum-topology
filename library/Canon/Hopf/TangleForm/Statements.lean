/-
Lyubashenko's link invariant for the modules of a 3-modular Hopf algebra is the Hennings
invariant: statement.
-/
import Canon.Diagram.BottomTangle
import Canon.Hennings.Sliced
import Canon.Hopf.Integral
import Canon.Hopf.TangleForm
import Canon.Hopf.ThreeModular

/-!
# Lyubashenko's link invariant and the Hennings invariant

Let `A` be a finite-dimensional 3-modular Hopf algebra with universal R-matrix `R` and balancing
element `κ`, and let `σ` be a left integral on `A`.  Lyubashenko's invariant `τ(L, σ)` of a framed
link `L` is computed in the category of finite-dimensional modules of `A` from a diagram of `L`
that is cut open at one point of each component.  The statement says that its calculation gives
the scalar of the Hennings algorithm for the same diagram, by the graphical rules of Hennings,
Kauffman and Radford: in the form of Kauffman and Radford, for the right integral `σ ∘ S` and
the braiding of the opposite sign.
-/

open TensorProduct

namespace Hopf

/-- Lyubashenko's link invariant `τ(L, σ)` for the modules of a 3-modular Hopf algebra is the
Hennings invariant of `L`, up to the sign of the braiding.

Let `A` be a finite-dimensional Hopf algebra over a field `k` that is 3-modular, with universal
R-matrix `R` and balancing element `κ`, and let `σ` be a left integral on `A`.  Let the sliced
word `T` draw a link diagram with `m` components cut open at one point of each component, the
`2 m` loose ends lying on the bottom line (a bottom tangle).  Then the invariant `τ(L, σ)`
computed from `T` in the category of modules of `A` exists and is unique, and it is the scalar
that the graphical rules of Hennings, Kauffman and Radford give on the link diagram: the sum,
over the terms of one R-matrix for every crossing, of the products over the components of the
values of the integral on the product of the beads of the component, which are legs of
R-matrices transformed by powers of the antipode, and of a power of `κ`.

Here the rules are those of `Hennings.closureBracket`, with the left integral `σ`, with `G = κ`,
which is invertible, and with the legs `s j`, `t j` of the universal R-matrix, for any way of
writing `R = ∑ s j ⊗ t j`; a crossing is the braiding of the modules, so that, in the form of
Kauffman and Radford, the scalar is that of the right integral `σ ∘ S` and of the diagram with
all crossings switched: the braiding is taken with the opposite sign.

Convention: the link diagram is a bottom tangle `T`, the link cut at one point of each component; the Hennings side takes `σ`, `G = κ`, any legs `R = ∑ s j ⊗ t j`, and at a crossing the braiding of the modules, which is the braiding of Kauffman and Radford with the opposite sign.

Catalogue: qt-thm-hennings-invariant
First proved or stated (we believe): Lyubashenko (1995), Invariants of 3-manifolds and projective representations of mapping class groups via quantum groups at roots of unity [comparison]; Hennings (1996), Invariants of links and 3-manifolds obtained from Hopf algebras [bead sum]; Kauffman, Radford (1995), Invariants of 3-manifolds derived from finite dimensional Hopf algebras [bead sum]. -/
theorem isLyubashenkoValue_iff_closureBracket
    (k : Type*) [Field k] (A : Type*) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (R : A ⊗[k] A) (κ : A) (hA : IsThreeModular k R κ)
    (σ : A →ₗ[k] k) (hσ : IsLeftIntegralOn k σ)
    {ι : Type*} [Fintype ι] (s t : ι → A) (hst : ∑ j, s j ⊗ₜ[k] t j = R)
    (T : List (List Diagram.Elementary)) (m : ℕ) (hT : Diagram.Sliced.IsBottomTangle T m) :
    ∃ G : Aˣ, (G : A) = κ ∧ ∀ z : k,
      IsLyubashenkoValue k R κ σ T m z ↔ z = Hennings.closureBracket σ G s t T m := sorry

end Hopf
