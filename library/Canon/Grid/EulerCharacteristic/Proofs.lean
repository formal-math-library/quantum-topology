/-
The Euler characteristic of the hat grid homology of a knot and of a link: proofs.
-/
import Canon.Grid.EulerCharacteristic.Statements
import Canon.Grid.MinusHomology.Proofs
import Canon.Lemmas.Alexander.SymmetrizedNormalisation
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Grid.ConwayBraidWord
import Canon.Lemmas.Grid.EulerCharacteristicAlexander
import Canon.Lemmas.Grid.EulerCharacteristicHat
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.StateSumAlexander

/-!
# The Euler characteristic of the hat grid homology of a knot and of a link: proofs

* `Grid.Diagram.exists_mapDomain_gradedEulerChar_eq_mapDomain_symmetrizedAlexander`:
  `Grid.Diagram.exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander` with the Euler
  characteristic taken over all rational Alexander gradings, as an identity among the combinations
  of monomials with rational exponents.
* `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander_proved`: the proof of
  `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander`.
* `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_alexander_proved`: the proof of
  `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_alexander`, for links with several
  components.
-/

open scoped Manifold

open LaurentPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Over a Noetherian domain `k`, with signs that can serve over `k`: for a grid diagram `G` of a
knot `K` and a column `i`, the graded Euler characteristic of the hat version of grid homology
over all rational Alexander gradings, with its exponents doubled, is, up to sign, the symmetrised
Alexander polynomial of every oriented diagram of `K`, read with rational exponents. -/
theorem exists_mapDomain_gradedEulerChar_eq_mapDomain_symmetrizedAlexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (hG : G.Presents K) (i : Fin n) (D : _root_.Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOfSphere o K) (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k]
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    ∃ ε : ℤˣ, AddMonoidAlgebra.mapDomain (fun s : G.Component → ℚ => 2 * s (G.comp i))
        (Module.gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k S {i} d s) =
      (ε : ℤ) • AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ))
        (LinkPoly.symmetrizedAlexander D o) := by
  have hcomp : ∀ a b, G.comp a = G.comp b := fun a b =>
    (Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le).elim _ _
  have : Nonempty G.Component := ⟨G.comp i⟩
  obtain ⟨ε, hε⟩ := exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander K G hG i D o hD k hS
  refine ⟨ε, ?_⟩
  have hcompo : ∀ x : AddMonoidAlgebra ℤ ℤ,
      AddMonoidAlgebra.mapDomain (fun s : G.Component → ℚ => 2 * s (G.comp i))
        (AddMonoidAlgebra.mapDomain (fun (s : ℤ) (_ : G.Component) => (s : ℚ)) x) =
      AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ))
        (AddMonoidAlgebra.mapDomain (fun s : ℤ => 2 * s) x) := by
    intro x
    ext a
    simp only [AddMonoidAlgebra.coeff_mapDomain, ← Finsupp.mapDomain_comp]
    congr 2
    funext s
    simp
  rw [← G.mapDomain_gradedEulerChar_gridHomology_int hcomp k hS {i}, hcompo, hε]
  change AddMonoidAlgebra.mapDomainRingHom ℤ (Int.castAddHom ℚ) _ =
    _ • AddMonoidAlgebra.mapDomainRingHom ℤ (Int.castAddHom ℚ) _
  rw [map_zsmul]

-- The statements are elaborated where `ZMod 2` is known only as a commutative ring; the following
-- makes the ring structures of `ZMod 2` be found here the same way, not through its field
-- structure, so that the theorems below have the very types of their statements.
attribute [local instance 10] DivisionSemiring.toSemiring DivisionRing.toRing
  Semifield.toCommSemiring

/-- The proof of `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander`.

Route: the first half is that of Section 6 of the source. The Euler characteristic of the hat
version times `(1 - t⁻¹) ^ (n - 1)` is the state sum `∑ x, (-1) ^ M(x) * t ^ A(x)` over the grid
states (Proposition 4.22 there; `Grid.Diagram.gradedEulerChar_gridHomology_singleton_mul`, from
`Grid.Diagram.gradedEulerChar_gridHomology_mul_prod`: the variables of one component act alike on
homology, by homotopies that carry the signs of the sign assignment over the integers, and the Euler
characteristic of the complex with all variables set to zero is computed on its generators), and the
state sum is a determinant (`Grid.Diagram.mapDomain_stateSum_eq_det`). Departure: the source
identifies this determinant with the Alexander polynomial (Proposition 6.2) by Fox calculus on
Neuwirth's presentation of the group of the knot, read off the grid, and fixes the power of `t` by
the symmetry of the homology (Proposition 5.3). Neither is used. The determinant is expressed
through the Burau matrices of the braid word read off the columns of the grid, with its exact power
of `t` (`Grid.Diagram.mapDomain_stateSum`); the link of the grid is a closed braid of that word
(`Grid.Diagram.exists_isClosedBraid_isotopic`), so the Conway polynomial of every diagram of the
knot is the one that the Burau representation gives for this braid
(`Grid.Diagram.conway_eq_conwayPolynomial_braidWord`, through the skein relation, which determines
the Conway polynomial); a diagram exists by `Diagram.PD.exists_isDiagramOfSphere_link`. The
Alexander gradings of the grid states of a knot are integers, so the homology vanishes in the other
rational gradings (`Grid.Diagram.subsingleton_gridHomology_of_forall_ne`) and the Euler
characteristic over all rational gradings is the one over the integers
(`Grid.Diagram.mapDomain_gradedEulerChar_gridHomology_int`). The two coefficient rings are the two
cases of `Grid.Diagram.exists_mapDomain_gradedEulerChar_eq_mapDomain_symmetrizedAlexander`, which
rests on `Grid.Diagram.exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander`. -/
theorem exists_gradedEulerChar_gridHomology_eq_symmetrizedAlexander_proved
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
              (LinkPoly.symmetrizedAlexander D o) := by
  refine ⟨_root_.Diagram.PD.exists_isDiagramOfSphere_link K, fun D o hD => ⟨?_, fun S => ?_⟩⟩
  · exact exists_mapDomain_gradedEulerChar_eq_mapDomain_symmetrizedAlexander K G hG i D o hD
      (ZMod 2) (Or.inl (by decide))
  · exact exists_mapDomain_gradedEulerChar_eq_mapDomain_symmetrizedAlexander K G hG i D o hD ℤ
      (Or.inr ⟨S, rfl⟩)

/-- The proof of `Grid.Diagram.exists_gradedEulerChar_gridHomology_eq_alexander`.

Route: that of Section 6 of the source, whose proof cites Propositions 4.22, 6.2 and 5.3.
Proposition 4.22: the Euler characteristic of the hat version, times `1 - t_c⁻¹` for every column
that is not marked, is the signed count `∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states
(`Grid.Diagram.gradedEulerChar_gridHomology_mul_prod`; with the components numbered,
`Grid.Diagram.mapDomain_gradedEulerChar_gridHomology_mul_prod`). Proposition 6.2: the signed count
is a determinant, equal to the Alexander polynomial up to sign, monomials and factors `1 - t_c`.
Departure: the source applies Fox calculus to Neuwirth's presentation of the group of the link, read
off the grid. Here the signed count, times `t_c⁻¹ - 1` for the component `c` of the last column, is
a principal cofactor of one minus the coloured Burau matrix of the reversed braid word read off the
columns of the grid, up to sign, a monomial and the `t_c⁻¹ - 1` of all rows
(`Grid.Diagram.rowColour_sub_one_mul_sum_single_alexander`,
`Grid.Diagram.gradedEulerChar_gridHomology_mul_rowColour_sub_one`); the coloured Burau matrix is the
matrix of the free differentials of the Artin automorphism of the word
(`Burau.foxMatrix_eq_colBurau`), so such a cofactor is `t_q⁻¹ - 1` times an order of the Alexander
module of the group presented by the Artin relators of the word
(`Burau.associated_adjugate_one_sub_colBurau`, from `Burau.associated_adjugate_one_sub_foxMatrix`,
`Alexander.isOrder_multiModule_iff_of_isRelPrime` and `Matrix.associated_adjugate_of_isRelPrime`);
the link of the grid is a closed braid of the braid word
(`Grid.Diagram.exists_isClosedBraidFrom_isotopic`), whose group is presented by the Artin relators,
the generators being inverses of meridians
(`Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_of_two_le`), and also by the relators of
the reversed word (`Braid.exists_mulEquiv_presentedGroup_reverse`); the strands carry the numbers of
their components (`Grid.Diagram.strandLabel_base`, `Grid.Diagram.strandLabel_strandPerm`), the
inversion of the variables is `Alexander.isOrder_multiModule_congr`, and two cofactors on different
components, whose factors `t_c⁻¹ - 1` are relatively prime, give the product of all the `1 - t_c`
(`Grid.Diagram.exists_isUnit_mapDomain_neg_gradedEulerChar_eq`,
`Grid.Diagram.exists_isUnit_mapDomain_neg_gradedEulerChar_eq_of_presentsAt`). Proposition 5.3, which
fixes the powers of the `t_c`: the Euler characteristic is invariant under the inversion of all the
variables (`Grid.Diagram.mapDomain_neg_mapDomain_gradedEulerChar`). Departure: instead of exchanging
the `O`s and the `X`s of the diagram, its half turn is used, which presents the same link with the
same numbering (`Grid.Diagram.PresentsAt.halfTurn`); the hat versions of the diagram and of its half
turn have the same ranks by the invariance of grid homology
(`Grid.Diagram.minusHomology_addEquiv_of_presentsAt_proved`), and the signed count of the half turn
is that of the diagram with the variables inverted, up to a sign and a monomial
(`Grid.Diagram.mapDomain_sum_single_halfTurn`); only the symmetry of the Euler characteristic is
proved, not that of the homology. The normalisation is
`Knot.Link.exists_eq_smul_prod_mul_of_mapDomain_neg_eq`: the units of the group ring are the signed
monomials (`AddMonoidAlgebra.int_isUnit_iff`), the link has a multivariable Alexander polynomial
(`Knot.Link.exists_isMultivariableAlexanderPolynomial`), and a symmetrised one is unique up to sign
(`Knot.Link.IsSymmetrizedAlexanderPolynomial.eq_or_eq_neg`). The Euler characteristic does not
depend on the coefficients nor on the signs
(`Grid.Diagram.mapDomain_gradedEulerChar_gridHomology_eq`) and a sign assignment exists
(`Grid.nonempty_signAssignment`), so both cases of coefficients follow from the computation over the
integers with one sign assignment. -/
theorem exists_gradedEulerChar_gridHomology_eq_alexander_proved {l : ℕ} (hl : 1 < l)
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
              AddMonoidAlgebra.single (Pi.single k (-1 / 2 : ℚ)) (1 : ℤ))) * Δ) := by
  have hbij := hG.bijective
  let e : G.Component ≃ Fin l := (Equiv.ofBijective _ hbij).symm
  have he : ∀ k, e (G.comp (start k)) = k := fun k =>
    (Equiv.ofBijective _ hbij).symm_apply_apply k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have := (start ⟨0, by omega⟩).isLt; omega⟩
  obtain ⟨S₀⟩ := nonempty_signAssignment (m + 1)
  obtain ⟨Δ₀, hΔ₀⟩ := K.exists_isMultivariableAlexanderPolynomial
  -- the Euler characteristic of the hat version is symmetric
  have he' : ∀ k, (G.halfTurnComponent.symm.trans e) (G.halfTurn.comp (G.O (start k))) = k :=
    fun k => by
      rw [Equiv.trans_apply, ← G.halfTurnComponent_comp, Equiv.symm_apply_apply, he]
  have hsym := G.mapDomain_neg_mapDomain_gradedEulerChar start e he ℤ (S₀.isSignFunction ℤ)
    (S₀.isSignFunction ℤ) (fun d s => by
      obtain ⟨-, h⟩ := minusHomology_addEquiv_of_presentsAt_proved K G G.halfTurn start
        (fun i => G.O (start i)) hG hG.halfTurn e he (G.halfTurnComponent.symm.trans e) he' S₀ S₀
      obtain ⟨Φ⟩ := h d s
      exact Φ.toIntLinearEquiv.finrank_eq)
  -- it is the Alexander polynomial up to a unit
  obtain ⟨U, hU, hXU⟩ := G.exists_isUnit_mapDomain_neg_gradedEulerChar_eq_of_presentsAt start e
    he ℤ hl K hG (S₀.isSignFunction ℤ) hΔ₀
  rw [hsym] at hXU
  obtain ⟨hex, hall⟩ := K.exists_eq_smul_prod_mul_of_mapDomain_neg_eq hΔ₀ hsym ⟨U, hU, hXU⟩
  refine ⟨hex, fun Δ hΔ => ⟨?_, fun S => ?_⟩⟩
  · obtain ⟨ε, hε⟩ := hall Δ hΔ
    exact ⟨ε, (G.mapDomain_gradedEulerChar_gridHomology_eq start e he (ZMod 2)
      (Or.inl (by decide)) ℤ (S₀.isSignFunction ℤ)).trans hε⟩
  · obtain ⟨ε, hε⟩ := hall Δ hΔ
    exact ⟨ε, (G.mapDomain_gradedEulerChar_gridHomology_eq start e he ℤ
      (S.isSignFunction ℤ) ℤ (S₀.isSignFunction ℤ)).trans hε⟩

end Diagram

end Grid
