/-
The HOMFLYPT skein module of the 3-sphere is free of rank one: proof.
-/
import Canon.Homfly.SkeinModule.Statements
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.SkeinModule
import Canon.Lemmas.LinkPoly.HomflyExistence

/-!
# The HOMFLYPT skein module of the 3-sphere: proof
-/

open scoped Manifold

namespace Homfly

open LaurentPolynomial in
/-- The HOMFLYPT skein module of the 3-sphere, a module over `ℤ[v, v⁻¹, z, z⁻¹]`, is free of rank
one on the class of the empty link `K₀`, and every oriented link `K` with at least one component
satisfies `K = P(K) T₁ = P(K) ((v⁻¹ - v) / z) ∅` in it, where `P` is the HOMFLY polynomial.

Route: the source presents the theorem as a formulation of the existence of the polynomial and
refers to [FYHLMO] and [P-T-1] for it.  The existence of the polynomial, by the proof of
Lickorish and Millett on diagrams, is `LinkPoly.exists_isHomflyPT`, with the invariance under the
moves by `LinkPoly.Descent.homflyValue_eq_of_move`, followed by
`Homfly.exists_isHomflyPolynomial_of_isHomflyPT`, which rests on Reidemeister's theorem
`Diagram.PD.IsDiagramOfSphere.planarChain`; its uniqueness is `Homfly.IsHomflyPolynomial.ext`.
That crossing changes turn any diagram into one of a trivial link is
`Diagram.PlaneDiagram.exists_isDiagramOf_unlink`.
The module and the polynomial have the same skein triples, those in coordinate balls of the
3-sphere, and the proofs on diagrams reach them in both directions: a triple in a ball is a
triple of diagrams (`Knot.IsSkeinTriple.isLinkSkeinTriple`, after an isotopy that makes the ball
standard, `Knot.IsSkeinTriple.exists_isSkeinTriple_diagram`), which gives the relation of the
polynomial (`Homfly.linkSkein_of_isHomflyPT`), and every crossing of a diagram is the crossing
of a triple in a ball (`Knot.exists_isSkeinTriple_of_isMarking`), which gives the skein
induction `Knot.skein_induction_ball_toSphere` and with it the uniqueness
(`Knot.skein_unique_ball_toSphere`).  Then `Homfly.SkeinModule.mk_eq_smul_mk_unknot` gives
`K = P(K) T₁` by that induction, with the trivial links reached through the curls of
`Knot.exists_isSkeinTriple_unlink_ball`, and `Homfly.SkeinModule.mk_unknot_eq_smul_mk_empty`
gives `T₁ = ((v⁻¹ - v) / z) ∅`, the standard unknot being a trivial knot
(`Knot.isTrivialKnot_unknot_toSphere`); so the empty link spans.  It is linearly independent
because the polynomial gives a linear functional with the value `1` on it
(`Homfly.SkeinModule.Over.exists_functional`; every trivial knot of the 3-sphere is isotopic to
the standard unknot, `Knot.IsTrivialKnot.isotopic_unknot_toSphere`); the basis is
`Homfly.SkeinModule.exists_basis`.  The link with no components is unique (`Knot.Link.ext`), so
`K₀` is the empty link `(Knot.unlink 0).toSphere` of these lemmas.  These are the cases over
`ℤ[v, v⁻¹, z, z⁻¹]` of results on `Homfly.SkeinModule.Over`, the same quotient over any
commutative ring in which `z` is invertible.
Departures: the diagrams of the cited proof are planar-diagram codes placed on generic
projections. -/
theorem skeinModule_free_of_rank_one_proved
    (K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    (∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (SkeinModule (Manifold.sphereOrientation 3)),
        b 0 = SkeinModule.mk (Manifold.sphereOrientation 3) K₀) ∧
      ∃ P, IsHomflyPolynomial
          (Units.mkOfMulEqOne (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
            (LaurentPolynomial.C (LaurentPolynomial.T 1))
            (by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, map_one]) :
            (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) (LaurentPolynomial.T 1) P ∧
        (∀ P', IsHomflyPolynomial
          (Units.mkOfMulEqOne (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
            (LaurentPolynomial.C (LaurentPolynomial.T 1))
            (by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, map_one]) :
            (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) (LaurentPolynomial.T 1) P' → P' = P) ∧
        ∀ (n : ℕ)
          (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
          SkeinModule.mk (Manifold.sphereOrientation 3) K =
              P n K • SkeinModule.mk (Manifold.sphereOrientation 3) Knot.unknot.toSphere ∧
            SkeinModule.mk (Manifold.sphereOrientation 3) K =
              (P n K * ((LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
                LaurentPolynomial.C (LaurentPolynomial.T 1)) * LaurentPolynomial.T (-1))) •
                SkeinModule.mk (Manifold.sphereOrientation 3) K₀ := by
  obtain rfl : K₀ = (Knot.unlink 0).toSphere := Knot.Link.ext fun i => i.elim0
  have hu : (Units.mkOfMulEqOne (C (T (-1))) (C (T 1))
      (by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]) :
        (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) = laurentV⁻¹ := Units.ext rfl
  rw [hu]
  have hz := SkeinModule.T_one_mul_T_neg_one
  have hzu : IsUnit (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) := IsUnit.of_mul_eq_one _ hz
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT laurentV⁻¹ (T 1)
    ((((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) -
      (((laurentV⁻¹)⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * T (-1))
    (by linear_combination (((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) -
      (((laurentV⁻¹)⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * hz)
  obtain ⟨P, hP, -⟩ := exists_isHomflyPolynomial_of_isHomflyPT hzu.isRegular.left hF
  refine ⟨SkeinModule.exists_basis hP, P, hP,
    fun P' hP' => IsHomflyPolynomial.ext hP' hP,
    fun n K => ⟨SkeinModule.mk_eq_smul_mk_unknot hP n K, ?_⟩⟩
  rw [SkeinModule.mk_eq_smul_mk_unknot hP n K, SkeinModule.mk_unknot_eq_smul_mk_empty, smul_smul]

end Homfly
