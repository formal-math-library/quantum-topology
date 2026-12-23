import Canon.AlgebraicGeometry.Morphisms.Birational
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.ClassicalLanglands.IndScheme
import Canon.ClassicalLanglands.PointsDimension
import Canon.ClassicalLanglands.TwistedProduct
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Convolution of Schubert varieties is stratified semismall
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

/-- For a connected reductive group over an algebraically closed field of characteristic zero and
dominant cocharacters `μ₁`, `μ₂`, the convolution map carries `Gr^{≤μ₁} ×̃ Gr^{≤μ₂}` onto
`Gr^{≤μ₁+μ₂}` and is projective and birational there; and over every point `y` of `Gr^ν`, `ν`
dominant, the fibre of its restriction to `Gr^{μ₁} ×̃ Gr^{μ₂}` is empty or has dimension at most
`⟨ρ, μ₁+μ₂-ν⟩`.

Catalogue: qt-thm-w-gl-convolution-is-stratified-semismall
First proved or stated (we believe): Lusztig (1983), Singularities, character formulas, and a q-analog of weight multiplicities; Mirković, Vilonen (2000), Perverse sheaves on affine Grassmannians and Langlands duality [statement]; Mirković, Vilonen (2007), Geometric Langlands duality and representations of algebraic groups over commutative rings [proof]. -/
theorem convolution_isStratifiedSemismall {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : IsReductive k H)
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
          2 * (d : ℤ) ≤ (μ₁ + μ₂ - ν) P.twoRho) :=
  sorry

end HopfAlgebra.BorelTorus

end
