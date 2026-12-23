/-
The standard readings of the data on planes of a balanced braided tensor category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardReadings
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Coefficient

/-!
# Standard readings of the coefficients

* `exists_standardReadings_coefficientPlanes`: the data on families of planes of a balanced
  braided tensor category read the standard morphisms as the algebra of the category.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- The data on families of planes of a balanced braided tensor category have standard readings. -/
theorem exists_standardReadings_coefficientPlanes
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (hθ : TensorCat.IsTwist θ) :
    ∃ pick : ∀ (n : ℕ) (j : Fin n),
      ((coefficientPlanes hA hθ).val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
        Hom.proj (planesPower A n) j,
      Nonempty ((coefficientPlanes hA hθ).StandardReadings
        (isCocontinuousMultilinear_curriedTensor hA) θ pick) := by
  let := balancedBraided hθ
  have := monoidalPreadditive hA
  have := monoidalLinear hA
  have := fun X : A.carrier => (tensorLeft_props hA X).choose_spec.2
  exact ⟨_, ⟨(HalfPlane.valComparison (HalfPlane.cocone (A := A.carrier) k)
    (HalfPlane.coconeOneDiscIso k HalfPlane.whole)).standardReadings
      (isCocontinuousMultilinear_curriedTensor hA) fun _ => rfl⟩⟩

end FactorizationHomology.Bridge

end
