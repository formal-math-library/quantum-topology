/-
The Euler characteristic of knot Floer homology and the Alexander–Conway polynomial: proof.
-/
import Canon.KnotFloer.EulerCharacteristic.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.KnotFloer.Proofs.GridAlexander
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.LinkExists
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.LinkEulerSum
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.LinkHomology
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.SymmetricMultiple

/-!
# The Euler characteristic of knot Floer homology: proof

The graded Euler characteristic of the hat knot Floer homology of a link does not depend on the
diagram and is the signed count of the generators.  So it can be read on a grid diagram of the link,
where the signed count is a determinant, the Alexander polynomial.
-/

open scoped Manifold

open LaurentPolynomial FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer

namespace KnotFloer

/-- The hat knot Floer homology of an oriented link with `m + 1` components in the three-sphere,
with coefficients in a Noetherian domain, exists, is finitely generated and not zero in finitely
many degrees only, and its graded Euler characteristic is `(T^(-1/2) - T^(1/2))^m` times the
Alexander–Conway polynomial of the link; for a knot it is unchanged by `T ↦ T⁻¹` and takes the value
`1` at `T = 1` (`KnotFloer.gradedEulerChar_hatHomology`); proved.

Route: the source derives the identity from its skein exact sequence (Theorem 10.2 there): the Euler
characteristics of the groups of a skein triple satisfy the skein relation of the Alexander–Conway
polynomial. Departure: no exact sequence is used, nor what the source draws on to read its sequence,
the groups of the Borromean knots (Proposition 9.2) and the Künneth principle (Corollary 7.2); the
Euler characteristic is that of one diagram of the link, a grid diagram. (1) The homology exists
(`FurtherNotions.KnotFloer.exists_isLinkHatHomology`): the knot `κ(L)` in the connected sum of copies of
`S² × S¹` has an admissible diagram, and the coherent orientations are those for which the Floer
homology of the manifold is free. (2) The Euler characteristic of a complex is that of its homology,
so it is the signed count of the generators. Heegaard moves join any two diagrams of `κ(L)` and give
filtered equivalences of the complexes of the disks that avoid the first basepoint, and of those
that avoid the second; so the count is the same for all diagrams and all coefficients
(`FurtherNotions.LinkKnotFloer.gradedEulerChar_of_isLinkHatHomology`). (3) A diagram of `κ(L)` is one of
`L` with tubes between its basepoints, which keep the generators and their gradings, and the sign by
which the greatest degree is counted; so the count is that of a diagram of `L`, and by the
invariance of the homology of links that of a grid diagram
(`FurtherNotions.KnotFloer.exists_linkPointed_hasEulerSum`). (4) On a grid diagram the count is a
determinant, the Alexander determinant of the Burau matrix of a braid whose closure is the link, and
the skein relation of the Conway polynomial identifies it
(`KnotFloer.mapDomain_gradedEulerChar_eq_symmetrizedAlexander`). (5) For a knot the symmetry and the
value at `1` are those of the Conway polynomial (`LinkPoly.isConwayNormalized_of_mapDomain_eq`). -/
theorem gradedEulerChar_hatHomology_proved (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) :
    (∃ H, IsLinkHatHomology R L H) ∧
      (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
      ∀ H, IsLinkHatHomology R L H →
        (∀ (d : ℚ) (i : ℤ), Module.Finite R (H d i)) ∧
          {p : ℚ × ℤ | Nontrivial (H p.1 p.2)}.Finite ∧
          ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
            AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)
                (Module.gradedEulerChar R fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) =
              (T (-1) - T 1 : ℤ[T;T⁻¹]) ^ m * LinkPoly.symmetrizedAlexander D o ∧
            (m = 0 →
              LaurentPolynomial.invert
                  (Module.gradedEulerChar R fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) =
                Module.gradedEulerChar R (fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) ∧
              LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
                (Module.gradedEulerChar R fun e i : ℤ => H ((e : ℚ) - (m : ℚ) / 2) i) = 1) := by
  have hD := Diagram.PD.exists_isDiagramOfSphere_link L
  refine ⟨exists_isLinkHatHomology R L, hD, fun H hH => ?_⟩
  -- a grid diagram of the link, with one column on each component
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth m.succ_pos L
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  obtain ⟨start, hstart : G.PresentsAt start L⟩ := id hG
  let c := Equiv.ofBijective _ hstart.bijective
  let u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c} :=
    ⟨fun k => start (c.symm k), c.apply_symm_apply⟩
  have hχ := fun D o => mapDomain_gradedEulerChar_eq_symmetrizedAlexander (D := D) (o := o)
    m.succ_pos hG S u
  obtain ⟨P, hP, hA, htube⟩ := exists_linkPointed_hasEulerSum m.succ_pos hstart S u
    fun k => Set.mem_range_self _
  rw [Nat.cast_succ, add_sub_cancel_right] at htube
  -- its Euler characteristic is symmetric up to sign and is that of the link
  obtain ⟨D₀, o₀, hD₀⟩ := hD
  obtain ⟨ε, hε⟩ := exists_invert_eq_of_mapDomain_eq (hχ D₀ o₀ hD₀)
  obtain ⟨hfin, hfin', heul⟩ := gradedEulerChar_of_isLinkHatHomology hP hA hε htube hH
  refine ⟨hfin, hfin', fun D o hD => ?_⟩
  have h := heul ▸ hχ D o hD
  refine ⟨h, fun hm => ?_⟩
  subst hm
  exact LinkPoly.isConwayNormalized_of_mapDomain_eq D o hD.numComponents_eq
    (h.trans (by rw [Nat.succ_sub_one, pow_zero, one_mul]))

end KnotFloer
