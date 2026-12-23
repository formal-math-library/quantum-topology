/-
The presentation of the skein algebra of the closed torus by three curves: proof.
-/
import Canon.FurtherTheorems.TorusSkein.Statements
import Canon.Lemmas.FurtherTheorems.TorusSkein.SkeinTriple

/-!
# Generators and relations for the skein algebra of the torus: proof

A translation carries finitely many curves of the torus into the once-punctured torus, whose curves
have slopes in `ℤ × ℤ`.  Two curves which cross once have slopes `u`, `v` of determinant `±1`, and
the curves which cross both of them once are, up to isotopy, those of the slopes `u + v` and
`u - v`.  These are also the two curves into which the skein relation resolves the crossing, so the
product of the two classes is known, and the theorem reduces to the presentation of the skein
algebra by the classes of the straight curves of slopes `u`, `v`, `u + v`.
-/

open scoped Manifold

namespace FurtherTheorems.TorusSkein

open Skein

-- These priorities give the theorem the instances that its statement has.
attribute [local instance 10] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 Module.Finite.prod in
attribute [local instance 1001] ContMDiffAdd.toIsManifold IsSimpleModule.instIsNoetherian in
/-- **Presentation of the skein algebra of the torus**: proof of
`FurtherTheorems.TorusSkein.exists_algEquiv_of_crossOnce`.

Route: Bullock and Przytycki (Theorem 2.3, with Theorem 2.1) take two curves which meet once, read
the two curves meeting both of them once and the product `x y = A z + A⁻¹ w` from the resolution of
the crossing, and present the skein algebra of the once-punctured torus; filling the puncture then
adds the fourth relation.  The curves and the product are found here in the same way.
(1) The curves of the closed torus are translated off a point, and have slopes there: the vectors by
which the lifts to the plane advance (`FurtherTheorems.TorusSkein.exists_hasSlope`).  Curves which
cross once have slopes of determinant `±1` (`FurtherTheorems.TorusSkein.HasSlope.det_eq`).
(2) The second curve crossing `K₁` and `K₂` once runs in tubes of the two curves, and it is not
isotopic to `K₃`, because a character of the torus has degree zero on one of them only
(`FurtherTheorems.TorusSkein.exists_crossOnce_not_isotopicB`); the slopes of the two curves are the sum
and the difference of those of `K₁` and `K₂`
(`FurtherTheorems.TorusSkein.HasSlope.eq_or_eq_of_not_isotopicB`).
(3) Each of the four curves is isotopic to the curve `t ↦ (t ^ p, t ^ q)` of its slope `(p, q)`,
with the vertical framings (`FurtherTheorems.TorusSkein.HasSlope.isotopicB_slopeLink`).  For these
curves the skein triple is explicit (`FurtherTheorems.TorusSkein.exists_sign_isSkeinTriple`), so `K₃`
and `K₄` are the two resolutions of the crossing
(`FurtherTheorems.TorusSkein.isResolutionPair_cases`), and the skein relation is the product
of the classes (`FurtherTheorems.TorusSkein.IsResolutionPair.mul_eq`).  Which resolution has the
coefficient `A` depends on the orientation and on the order of `K₁` and `K₂`.
(4) Departure: the presentation is not deduced from that of the once-punctured torus but proved on
the closed torus (`FurtherTheorems.TorusSkein.surjective_lift_and_ker_of_crossOnce`,
`Skein.Punctured.presentation_mapAlgHom_val`).  The standard basis of the source, the curves of the
torus without contractible components, is replaced by the threaded one, which multiplies by the
product-to-sum formula; the four relations follow from the formula
(`Skein.TorusProductToSum.IsThreadedFamily.torusRelations`), and a comparison of leading terms shows
that there are no others (`Skein.TorusProductToSum.IsThreadedFamily.presentation_of_basis`).  The
isomorphism of the quotient is
`Skein.TorusProductToSum.exists_algEquiv_quotient_of_presentation`. -/
theorem exists_algEquiv_of_crossOnce_proved
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (R : Type*) [CommRing R] (A : Rˣ)
    (K₁ K₂ K₃ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1)
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₂₃ : Surface.CrossOnce K₂.carrier K₃.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier)
    (x y z : SkeinModule (thickenedOrientation o) R A)
    (hx : x = curveClass o R A K₁.carrier) (hy : y = curveClass o R A K₂.carrier)
    (hz : z = curveClass o R A K₃.carrier) :
    ∃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
      (IsResolutionPair o K₁ K₂ K₃ K₄ ∨ IsResolutionPair o K₁ K₂ K₄ K₃) ∧
      ∃ w : SkeinModule (thickenedOrientation o) R A, w = curveClass o R A K₄.carrier ∧
        (x * y = (A : R) • z + ((A⁻¹ : Rˣ) : R) • w ∨
          y * x = (A : R) • z + ((A⁻¹ : Rˣ) : R) • w) ∧
        (x * y = (A : R) • z + ((A⁻¹ : Rˣ) : R) • w →
          ∃ I : TwoSidedIdeal (FreeAlgebra R (Fin 3)),
            I = TwoSidedIdeal.span
              {(A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
                  ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
                  ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
                (A : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                  ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
                  ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
                (A : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
                  ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
                  ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1,
                (A : R) ^ 2 • FreeAlgebra.ι R 0 ^ 2 +
                    ((A⁻¹ : Rˣ) : R) ^ 2 • FreeAlgebra.ι R 1 ^ 2 +
                    (A : R) ^ 2 • FreeAlgebra.ι R 2 ^ 2 -
                  (A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                  algebraMap R (FreeAlgebra R (Fin 3))
                    (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))} ∧
            ∃ e : I.ringCon.Quotient ≃ₐ[R] SkeinModule (thickenedOrientation o) R A,
              e (I.ringCon.mk' (FreeAlgebra.ι R 0)) = x ∧
              e (I.ringCon.mk' (FreeAlgebra.ι R 1)) = y ∧
              e (I.ringCon.mk' (FreeAlgebra.ι R 2)) = z) := by
  -- the statement is kept as a hypothesis, so that the case analysis does not check it again
  refine (fun H : ∀ C : Prop, (_ → C) → C => H _ id) fun C hC => ?_
  obtain ⟨K₄, h₄₁, h₄₂, h₃₄⟩ := exists_crossOnce_not_isotopicB h₁₂ h₃₁ h₂₃.symm
  have hres := isResolutionPair_cases o h₁₂ h₃₁ h₂₃.symm h₄₁ h₄₂ h₃₄
  refine hC ⟨K₄, hres.imp And.left And.left, _, rfl, hres.imp (fun h => ?_) fun h => ?_,
    fun h => ?_⟩
  · rw [hx, hy, hz]
    exact h.1.mul_eq R A
  · rw [hx, hy, hz]
    exact h.2.mul_eq R A
  · obtain ⟨hs, hk⟩ :=
      surjective_lift_and_ker_of_crossOnce h₁₂ h₃₁ h₂₃.symm h₄₁ h₄₂ h₃₄ hx hy hz rfl h
    rw [mul_add]
    exact TorusProductToSum.exists_algEquiv_quotient_of_presentation A hs hk

end FurtherTheorems.TorusSkein
