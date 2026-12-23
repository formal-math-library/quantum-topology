/-
Homomorphisms from a knot group to the symmetric group on three letters and to the dihedral group
of order ten, and finite type invariants: proof.
-/
import Canon.Knot.HomCount.Statements
import Canon.Lemmas.Knot.HomCountDihedral

/-!
# Homomorphisms from a knot group to `S₃` and `D₅`, and finite type invariants: proof
-/

open scoped Manifold
open Metric LaurentPolynomial

namespace Knot

/-- For a knot `K` of the 3-sphere the numbers `h_{S₃}(K)` and `h_{D₅}(K)` of homomorphisms from
the group of `K` to `S₃` and to `D₅` count Fox colourings, are functions of the Jones polynomial
and of the Kauffman polynomial, and are pointwise limits of Vassiliev invariants read off from the
expansions of these polynomials in powers of `h`, without being Vassiliev invariants.

Route: the source gives the four assertions with references and without proofs; each is proved
here.  (1) Colourings: `Knot.Link.homCount_dihedralGroup`, `Knot.Link.homCount_perm_three`.  A
knot is a closed braid by Alexander's theorem (`Knot.Link.exists_isotopic_braided`,
`Braid.IsBraided.exists_isClosure`), the group of a closed braid is presented by the Artin
relators of its word (`Braid.IsClosedBraid.nonempty_mulEquiv_presentedGroup_complement`), the
homomorphisms from that group to the dihedral group `D_p` are `p` that send the generators to one
rotation and one for each vector over `ℤ/p` fixed by the Burau matrix of the braid at `t = -1`
(`Braid.card_monoidHom_artinPresented_dihedralGroup`), these vectors are the Fox colourings of
the closure diagram (`Braid.numFoxColourings_closureDiagram`), and the number of colourings is the
same for all diagrams of the knot by Reidemeister's theorem
(`Diagram.PD.ReidemeisterEquivalent.numFoxColourings_eq`).  (2) The remark that the source
cites for the Jones and Kauffman polynomials is the pair of evaluations
`Knot.three_mul_normSq_jonesAt`, the number of colourings modulo `3` is `3 |V|²` at
`t = e ^ (iπ / 3)`, and `Knot.five_mul_normSq_kauffmanF`, the number of colourings modulo `5` is
`5 |F|²` at `a = 1`, `z = 2 cos (2π / 5)`.  They are proved on closed braids through the Gaussian
operators on the functions on `(ℤ/p)ⁿ`: these satisfy the relations of the
Birman–Murakami–Wenzl algebra with those parameters, so that the normalised trace computes
Kauffman's invariant of the closure (`BMWAlgebraB.apply_closureDiagram_of_tower`,
`LinkPoly.three_mul_normSq_normBracket_closureDiagram`,
`LinkPoly.five_mul_normSq_kauffmanLambda_closureDiagram`), and the square modulus of the trace
of the operator of a braid counts the vectors fixed by its Burau matrix
(`BraidRep.normSq_trace_gaussWord`).  (3), (4) The expansions: the coefficients are Vassiliev
invariants by the theorem of Birman and Lin
(`Vassiliev.exists_isVassilievOfOrderLE_coeff_of_exists`), moved from `ℝ³` to the 3-sphere by
`Knot.Link.isVassilievOfOrderLE_of_comp_toSphere`; the partial sums of the expansions at
`h = iπ / 3` and `h = iπ / 10` converge to the two evaluations
(`LaurentPolynomial.tendsto_sum_coeff_expExpansion`,
`LaurentPolynomial.tendsto_sum_coeff_eval₂_expUnit`), which gives the sequences
`Knot.exists_tendsto_homCount_perm_three` and `Knot.exists_tendsto_homCount_dihedralGroup_five`
(with `N = 16`), and with them `Knot.homCount_eq_of_forall_isVassilievOfOrderLE`; the lemmas
speak of the expansions `LaurentPolynomial.expExpansion c` at `T = e ^ (c h)`, which are the
statement's substitution `LaurentPolynomial.expSubstB` followed by the rescaling of `h` by `c`
(`LaurentPolynomial.rescale_expExpansion_one`).  The assertion
that `h_G` is not a Vassiliev invariant, for which the source cites the literature, is
`Vassiliev.not_isVassilievOfOrderLE_numFoxColourings`: on the closures of the odd powers of the
generator on two strands a Vassiliev invariant is a polynomial in the exponent, and the number of
colourings is bounded and not constant.
Departure: the source speaks of the polynomials of a knot; here they are taken on the diagrams
of the knot, and the Kauffman polynomial and its expansion are functions on diagrams with the
defining properties.  Such functions exist (`Knot.exists_isKauffmanF_unit_T_C_T`, by
`LinkPoly.exists_isKauffmanF`) and take the same values on the diagrams of knots
(`LinkPoly.IsKauffmanF.eq_of_isDiagramOfSphere`): a diagram of a knot is a planar code other
than the empty one, and there the defining properties determine the function when `z` is a
regular element (`LinkPoly.IsKauffmanF.eq_of_isPlanar`), as the variable `z` and the power
series `-i (e ^ h - e ^ (-h))` are. -/
theorem homCount_perm_three_and_dihedralGroup_five_proved :
    (∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
        ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          K.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
            K.homCount x (DihedralGroup 5) = P.numFoxColourings 5 + 5) ∧
    (∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F ∧
      (∀ F' : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
        LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F' →
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
          (o : P.Orientation), P.IsDiagramOfSphere o K → F' ⟨P, o⟩ = F ⟨P, o⟩) ∧
      ∀ (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
        (x' : ↥(K'.carrierᶜ)) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
        (LinkPoly.jones P o = LinkPoly.jones P' o' →
          K.homCount x (Equiv.Perm (Fin 3)) = K'.homCount x' (Equiv.Perm (Fin 3))) ∧
        (F ⟨P, o⟩ = F ⟨P', o'⟩ →
          K.homCount x (DihedralGroup 5) = K'.homCount x' (DihedralGroup 5))) ∧
    (∀ (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
        (x' : ↥(K'.carrierᶜ)),
        (∀ (A : Type) [AddCommGroup A] (d : ℕ)
          (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
          Link.IsVassilievOfOrderLE d v → v K = v K') →
        K.homCount x (Equiv.Perm (Fin 3)) = K'.homCount x' (Equiv.Perm (Fin 3)) ∧
          K.homCount x (DihedralGroup 5) = K'.homCount x' (DihedralGroup 5)) ∧
    (∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
      (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
      (∀ (n : ℕ) (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
        PowerSeries.trunc (n + 1)
            (PowerSeries.rescale (1 / 2 : ℚ) (expSubstB (LinkPoly.jones P o))) =
          PowerSeries.trunc (n + 1)
            (PowerSeries.rescale (1 / 2 : ℚ) (expSubstB (LinkPoly.jones P' o'))) →
        v n K = v n K') ∧
      ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        Filter.Tendsto (fun n => v n K) Filter.atTop
          (nhds (K.homCount x (Equiv.Perm (Fin 3)) : ℝ))) ∧
    (∃ (N : ℤ) (a : (PowerSeries ℂ)ˣ) (z : PowerSeries ℂ)
        (Fh : (Σ D : Diagram.PD, D.Orientation) → PowerSeries ℂ),
      (a : PowerSeries ℂ) = PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expSubstB (T (N - 1))) ∧
      z = -(PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expSubstB (T 1 - T (-1)))) ∧
      LinkPoly.IsKauffmanF a z Fh ∧
      (∀ Fh' : (Σ D : Diagram.PD, D.Orientation) → PowerSeries ℂ,
        LinkPoly.IsKauffmanF a z Fh' →
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
          (o : P.Orientation), P.IsDiagramOfSphere o K → Fh' ⟨P, o⟩ = Fh ⟨P, o⟩) ∧
      ∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
        (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
        (∀ (n : ℕ) (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
          P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
          PowerSeries.trunc (n + 1) (Fh ⟨P, o⟩) = PowerSeries.trunc (n + 1) (Fh ⟨P', o'⟩) →
          v n K = v n K') ∧
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
          Filter.Tendsto (fun n => v n K) Filter.atTop
            (nhds (K.homCount x (DihedralGroup 5) : ℝ))) ∧
    ∀ (d : ℕ) (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ),
      Link.IsVassilievOfOrderLE d v →
      (∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        v K ≠ K.homCount x (Equiv.Perm (Fin 3))) ∧
      ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        v K ≠ K.homCount x (DihedralGroup 5) := by
  simp only [expSubstB, rescale_expExpansion_one]
  exact ⟨homCount_eq_numFoxColourings_add,
    exists_isKauffmanF_unit_T_C_T.imp fun F hF => ⟨hF.1, hF.2, fun K K' x x' P P' o o' hP hP' =>
      ⟨(homCount_eq_of_jones_eq_of_kauffmanF_eq K K' x x' P P' o o' hP hP').1,
        (homCount_eq_of_jones_eq_of_kauffmanF_eq K K' x x' P P' o o' hP hP').2 F hF.1⟩⟩,
    homCount_eq_of_forall_isVassilievOfOrderLE,
    exists_tendsto_homCount_perm_three, ⟨16, exists_tendsto_homCount_dihedralGroup_five⟩,
    fun _ _ hv => ⟨exists_ne_homCount_perm_three hv, exists_ne_homCount_dihedralGroup_five hv⟩⟩

end Knot
