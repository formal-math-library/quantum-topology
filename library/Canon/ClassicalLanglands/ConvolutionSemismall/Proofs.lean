import Canon.ClassicalLanglands.ConvolutionSemismall.Statements
import Canon.ClassicalLanglands.GrassmannianOrbit.Proofs
import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.SchubertInput

/-!
# Proof that convolution of Schubert varieties is stratified semismall

The statement is in `Canon.ClassicalLanglands.ConvolutionSemismall.Statements`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

/-- A proof of `convolution_isStratifiedSemismall`.

Route: the semi-infinite argument of Mirković and Vilonen in place of the perversity of the
convolution, so neither exactness of convolution nor nearby cycles is used. The twisted product of
two Schubert varieties is closed in a product by the shear, hence projective over the sum
(`AlgebraicGeometry.exists_projective_of_twisted`). The theorem on Schubert and semi-infinite
orbits (`schubertCells_semiInfiniteOrbits_proved`) and the Iwasawa and Cartan decompositions give
the order of orbits (`exists_orbitOrder`, `subsingleton_lowest`). From it come the image and the
one preimage over the open orbit, hence surjectivity and birationality
(`OrbitOrder.exists_birational_convolution`), and the bound of a fibre by the dimensions of
semi-infinite pieces of a Schubert variety (`OrbitOrder.fibre_eq_empty_or_exists_dimension`). -/
theorem convolution_isStratifiedSemismall_proved {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : BorelTorus k H X) :
    (∀ μ₁ μ₂ : X →+ ℤ, P.IsDominant μ₁ → P.IsDominant μ₂ →
      ∃ (A B : Over (Spec (CommRingCat.of k))) (f : A ⟶ B)
        (eA : (Scheme.schemePoints (CommRingCat.of k)).obj A ⋙ uliftFunctor.{u + 1} ≅
          (twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit μ₁))
            (pointsClosure (loopQuotient k H) (P.arcOrbit μ₂))).toFunctor)
        (eB : (Scheme.schemePoints (CommRingCat.of k)).obj B ⋙ uliftFunctor.{u + 1} ≅
          (pointsClosure (loopQuotient k H) (P.arcOrbit (μ₁ + μ₂))).toFunctor),
        Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map f)
            uliftFunctor.{u + 1} ≫ eB.hom ≫ Subfunctor.ι _ =
          eA.hom ≫ Subfunctor.ι _ ≫ convolutionMul k H ∧
        Surjective f.left ∧ IsProjectiveOver f ∧ f.left.IsBirational) ∧
    (∀ μ₁ μ₂ ν : X →+ ℤ, P.IsDominant μ₁ → P.IsDominant μ₂ → P.IsDominant ν →
      ∀ y ∈ P.arcOrbit ν,
        let fibre := twistedPoints k H (P.arcOrbit μ₁) (P.arcOrbit μ₂) ∩
          (convolutionMul k H).app (CommAlgCat.of k k) ⁻¹' {y}
        fibre = ∅ ∨ ∃ d : ℕ, pointsDimension (twistedSquare k H) fibre = d ∧
          2 * (d : ℤ) ≤ (μ₁ + μ₂ - ν) P.twoRho) := by
  obtain ⟨-, hY, hsemi, hdim⟩ := schubertCells_semiInfiniteOrbits_proved hG P
  exact P.isStratifiedSemismall_of_schubert hG hY hsemi hdim

end HopfAlgebra.BorelTorus

end
