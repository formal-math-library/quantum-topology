/-
The Fox–Milnor theorem for topologically slice knots in the `3`-sphere, and the determinant of
a slice knot: proofs.
-/
import Canon.FoxMilnor.Statements
import Canon.Lemmas.CyclicCover.FiniteChart
import Canon.Lemmas.FoxMilnor.Assembly
import Canon.Lemmas.FoxMilnor.CoverDuality
import Canon.Lemmas.FoxMilnor.SliceCover

/-!
# The Fox–Milnor theorem in the `3`-sphere: proofs

The statements of `Canon.FoxMilnor.Statements` for knots in the `3`-sphere are assembled from
the lemmas of `Canon.Lemmas.FoxMilnor`, `Canon.Lemmas.CyclicCover` and `Canon.Lemmas.Duality`.

A slice disc of the knot `K` is doubled to a locally flat `2`-sphere `Z` in the `4`-sphere.  The
infinite cyclic covering `E` of the complement of `Z` is the union of two open halves, exchanged
by a lift of the reflection of the `4`-sphere, whose intersection is homotopy equivalent to the
infinite cyclic covering `EY` of the complement of `K`, compatibly with the deck
transformations.  With rational coefficients, the Mayer–Vietoris sequence of the two halves
expresses the characteristic polynomial `D` of the deck transformation on `H₁(EY)` through those
on `H₁(E)`, `H₂(E)` and on the homology of one half: `D * h² * a = b * g²`.  Milnor duality for
the two coverings gives `b ≐ a(T⁻¹)` and `D ≐ D(T⁻¹)`, and an Alexander polynomial of `K` is `D`
up to a unit of `ℚ[T;T⁻¹]`.  Unique factorisation in `ℚ[T;T⁻¹]` and Gauss's lemma finish the
proof.
-/

open LaurentPolynomial

namespace FoxMilnor

/-- The Fox–Milnor theorem for topologically slice knots in the `3`-sphere, proved.

Route: the source removes a tubular neighbourhood of the slice disc (its Theorem 5.5), shows that
the exterior is a homology circle (Proposition 15.3) whose homology with coefficients in
`ℤ[t, t⁻¹]` is finitely generated and torsion (Propositions 15.4 and 15.5), and compares orders
along the exact sequence of the pair of the exterior and the zero surgery (Lemma 15.8), using
Poincaré duality with twisted coefficients (Theorem A.15) and the universal coefficient spectral
sequence.  Departure: there is no tubular neighbourhood, no zero surgery, no twisted coefficients
and no spectral sequence.

* Doubling, in place of the exterior of Theorem 5.5 and Proposition 15.3
  (`FoxMilnor.exists_cover_of_isTopologicallySlice`): the double of a slice disc is a locally
  flat `2`-sphere `Z` in the `4`-sphere; the complement of `Z` has an infinite cyclic covering
  `E`, the union of two open halves stable under the deck transformations and exchanged by a lift
  of the reflection, whose intersection is homotopy equivalent to an infinite cyclic covering
  `EY` of the complement of `K`, compatibly with the deck transformations.
* Finite generation, in place of Proposition 15.4
  (`CyclicCovering.exists_finset_forall_eq_top_sphere`): the first integral homology of `EY` is
  finitely generated under the deck transformation and its inverse.
* The Alexander polynomial, in place of Definition 15.9 and Proposition 15.5
  (`Alexander.IsAlexanderPolynomial.eval₂_one_and_associated_charpoly_vadd`): an Alexander
  polynomial `Δ` of `K` satisfies `Δ(1) = ± 1`, and `Δ` or `Δ(T⁻¹)` is, up to a unit of
  `ℚ[T;T⁻¹]`, the characteristic polynomial `D` of the deck transformation on `H₁(EY; ℚ)`.
* Duality, in place of Theorem A.15, the spectral sequence and Lemma 15.8 (3), (4): Milnor
  duality for infinite cyclic coverings of complements of locally flat spheres of codimension
  two gives `b ≐ a(T⁻¹)` for the characteristic polynomials `a`, `b` on `H₁(E; ℚ)`, `H₂(E; ℚ)`
  (`FoxMilnor.exists_finite_and_associated_charpoly_sphere_four`), `D ≐ D(T⁻¹)`
  (`FoxMilnor.exists_finite_and_associated_charpoly_knot`) and `H₂(EY; ℚ) = 0`
  (`FoxMilnor.subsingleton_homology_two_knot`).
* Multiplicativity, in place of Lemma 15.8 (1), (2) (`FoxMilnor.exists_charpoly_mul_sq_mul_eq`):
  characteristic polynomials are multiplicative along the Mayer–Vietoris sequence of the two
  halves, which gives `D * h² * a = b * g²` with `g`, `h` not zero.
* Factorisation, the last step of the source
  (`FoxMilnor.exists_eq_T_mul_mul_invert_of_mul_eq_mul`): unique factorisation in `ℚ[T;T⁻¹]`,
  Gauss's lemma and `Δ(1) = ± 1`.

The steps after the doubling are combined in
`FoxMilnor.exists_eq_T_mul_mul_invert_of_split_covering`. -/
theorem fox_milnor_sphere_proved
    (K : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice
      ({p | ∃ t, (K t : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ) :
    ∃ f : ℤ[T;T⁻¹],
      (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
        ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := by
  obtain ⟨Z, -, hflat, hσ, E, _, _, p, hp, _, r, A, B, hr, hA, hB, hAB, hrA, htA, htB, -, -,
    EY, _, _, q, hq, _, h, hh⟩ := exists_cover_of_isTopologicallySlice K hK hslice
  exact exists_eq_T_mul_mul_invert_of_split_covering hp hq
    (CyclicCovering.exists_finset_forall_eq_top_sphere (n := 3) (m := 1)
      hK.isKnotImage_range.isClosed (fun x hx => hK.isKnotImage_range.hasFlatChartAt hx) hq 1)
    hA hB hAB (fun e he => htA 1 e he) (fun e he => htB 1 e he) r (fun e => hr 1 e) hrA h
    (fun y => hh 1 y) (subsingleton_homology_two_knot hK hq)
    (exists_finite_and_associated_charpoly_knot hK hq)
    (exists_finite_and_associated_charpoly_sphere_four hflat hσ hp) hΔ

/-- The determinant of a topologically slice knot is the square of an odd integer, proved.

Route: the source deduces the corollary from the Fox–Milnor theorem, its Theorem 3.15, by
evaluating at `t = -1`.  The same is done here, from the Fox–Milnor theorem for the `3`-sphere
in the form `FoxMilnor.fox_milnor_sphere_proved` (see its route): for
`Δ = ± T ^ n * f * f(T⁻¹)` the value `|Δ(-1)|` is `f(-1) ^ 2`, and `f(-1)` is odd because it is
congruent to `f(1) = ± 1` modulo `2` (`FoxMilnor.exists_odd_abs_eval₂_neg_one_eq_sq`). -/
theorem determinant_eq_odd_sq_of_isTopologicallySlice_proved
    (K : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice
      ({p | ∃ t, (K t : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ) :
    ∃ m : ℤ, Odd m ∧ |eval₂ (RingHom.id ℤ) (-1) Δ| = m ^ 2 :=
  exists_odd_abs_eval₂_neg_one_eq_sq (fox_milnor_sphere_proved K hK hslice Δ hΔ)

end FoxMilnor
