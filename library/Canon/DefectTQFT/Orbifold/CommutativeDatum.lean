/-
The orbifold datum of a commutative Frobenius algebra.
-/
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.FurtherNotions.CommutativeDatum
import Canon.TensorCat.Modular

/-!
# The orbifold datum of a commutative Frobenius algebra

A commutative Δ-separable symmetric Frobenius algebra `A` of a ribbon category gives an orbifold
datum in which all surfaces and lines have the label `A`.  In the orbifold every region is filled
with a network of `A`-lines, as in a region with the label `A` of a defect theory.

* `DefectTQFT.commutativeDatum hE A hA`: this datum.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

variable {k : Type w} {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E}

section Fusion

variable [Field k] [Preadditive E] [Linear k E]

/-- Scalars are the endomorphisms of the unit object of a fusion category. -/
theorem DefectTQFT.exists_mulEquiv_end (hE : IsPremodular k θ) :
    ∃ e : k ≃* End (𝟙_ E), ∀ c, e c = c • 1 :=
  have := hE.1
  ⟨(RingEquiv.ofBijective _ (IsTensor.unit_end (k := k) (C := E))).toMulEquiv,
    Algebra.algebraMap_eq_smul_one⟩

/-- A ribbon fusion category is a ribbon category whose scalars are the endomorphisms of the unit
object. -/
instance Supplements.coeOutIsPremodular :
    CoeOut (IsPremodular k θ) ((∃ e : k ≃* End (𝟙_ E), ∀ c, e c = c • 1) ∧ IsRibbon θ) :=
  ⟨fun hE => ⟨DefectTQFT.exists_mulEquiv_end hE, hE.2⟩⟩

end Fusion

namespace DefectTQFT

variable [Monoid k] [SMul k (End (𝟙_ E))]

/-- The **orbifold datum of the commutative algebra** `A` of a ribbon category whose scalars `k` are
the endomorphisms of the unit object: surfaces and lines have the label `A`, on which `A` acts from
all sides by the product, points of both signs have the label `μ ≫ Δ`, and there are no weights.

See more: crs-orbifolds-reshetikhin-turaev p.56
Convention: any ribbon category, as in the source, with `k = End(𝟙)` as for all special orbifold data; symmetry is that for the pivotal structure of the twist. -/
def commutativeDatum (hE : (∃ e : k ≃* End (𝟙_ E), ∀ c, e c = c • 1) ∧ IsRibbon θ) (A : E)
    [FrobeniusObj A] [IsCommMonObj A]
    (hA : letI := twistPivotal θ hE.2.1; IsDeltaSeparableSymmetric A) :
    SpecialOrbifoldDatum k θ where
  __ := FurtherNotions.CommutativeDatum.datum A hE.1 hE.2
    (Walls.isSymmetricAlgebra_of_isDeltaSeparableSymmetric hE.2 hA)
    (letI := twistPivotal θ hE.2.1; hA.comul_mul)
  A := A
  T := A
  bimodule :=
    { FurtherNotions.CommutativeDatum.bimodule A with
      actLeft := μ[A]
      actRight := A ◁ μ[A] ≫ μ[A] }
  alpha := μ[A] ≫ Δ[A]
  alphaBar := μ[A] ≫ Δ[A]
  psi := Iso.refl A
  phi := 1

end DefectTQFT

end
