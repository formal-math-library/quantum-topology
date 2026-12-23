/-
The centre of Khovanov's arc algebra is the cohomology ring of the Springer fibre: proof.
-/
import Canon.Khovanov.ArcAlgebra.Statements
import Canon.Lemmas.Khovanov.ArcAlgebra.CentreRing

/-!
# The centre of the arc algebra: proof

Central elements are families in the rings `A^{⊗ circles of W(a)a}` over the matchings `a` that
agree after restriction to every pair of matchings; classes on the Springer fibre are the same
families, read on the union of tori in a power of the sphere to which the fibre is homeomorphic.
-/

namespace KhovanovArc

/-- **The centre of the arc algebra** (Khovanov); proved.  For every `n` the centre of `Hⁿ` is
isomorphic as a graded ring to the integral cohomology ring of the `(n, n)` Springer fibre.

Route: the source reduces the theorem to the space `S~`, the union of the tori `S_a` of the
matchings in a power of the sphere (its Theorem on `Z(Hⁿ)` and `H*(S~)`): central elements are the
diagonals of the families over the matchings with equal images for every pair
(`KhovanovArc.leftMul_comm_iff`, `KhovanovArc.centreFamily`), and by Mayer-Vietoris sequences along
an order of the matchings these families are the classes on `S~` (its lemmas on `S_{<a} ∩ S_a` and
its two propositions of exact sequences: `DiagonalCollapse.eq_zero_of_restrict_torus`,
`DiagonalCollapse.exists_restrict_torus_eq`, then `ArcAlgebra.exists_algEquiv_compatibleFamilies`).
Departures: the presentations of `Z(Hⁿ)`, of `H*(S~)` and, after de Concini and Procesi, of the
cohomology of the Springer fibre by generators and relations are not used; instead the fibre is
shown to be homeomorphic to `S~`, which the source states as a conjecture
(`Khovanov.SpringerFibre.homeomorphDiagonal`,
`Khovanov.SpringerFibre.exists_algEquiv_springerFibre`); the matchings are ordered by total height
rather than by distance; assembled with the degrees in `KhovanovArc.exists_centre_ringEquiv`. -/
theorem centre_equiv_cohomology_proved (n : ℕ) :
    ∃ e : Subring.center (ArcAlgebra n) ≃+*
        AlgebraicTopology.singularCohomologyRing ℤ
          (Khovanov.SpringerFibre (Khovanov.twoBlockNilpotent n)),
      ∀ (k : ℤ) (x : Subring.center (ArcAlgebra n)),
        (x : ArcAlgebra n) ∈ ArcAlgebra.grading n k ↔
          ∀ i : ℕ, (i : ℤ) ≠ k →
            DirectSum.component ℤ ℕ (fun i => AlgebraicTopology.singularCohomologyB ℤ
              (Khovanov.SpringerFibre (Khovanov.twoBlockNilpotent n)) ℤ i) i (e x) = 0 :=
  KhovanovArc.exists_centre_ringEquiv (H := ArcAlgebra n) (AddEquiv.refl _) fun _ _ => rfl

end KhovanovArc
