/-
Classes of deformations of a bundle from classes of lifts of a family.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Lift
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Point
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# First-order deformations of a bundle through the charts

An invariant of the lifts of a two-chart family that is complete and natural gives the classes of
deformations of the bundle that it realises.

## Main results

* `ClassicalLanglands.BunG.exists_deformationClass_equiv_of_classes`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {P : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
  {E₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {r₀ : T₀.P₀.torsor.tot ⟶ E₀.tot}
  {r₁ : T₀.P₁.torsor.tot ⟶ E₀.tot} {W : Type*} [AddCommGroup W] [Module k W]

/-- **A complete natural invariant of lifts classifies deformations.** -/
theorem exists_deformationClass_equiv_of_classes (γ : Bun.ofAlgebra E₀ ≅ P)
    (hP : P.base = pointBase k) (h₀ : IsRealisation E₀ T₀ r₀ r₁)
    (κ : ∀ n : ℕ, FamilyLift T₀ (Fin n → k) → (Fin n → k) ⊗[k] W)
    (hsurj : ∀ n, Function.Surjective (κ n))
    (heq : ∀ n L L', κ n L = κ n L' ↔ L.IsIsomorphic L')
    (hnat : ∀ (n m : ℕ) (f : (Fin n → k) →ₗ[k] (Fin m → k)) (L : FamilyLift T₀ (Fin n → k))
      (L' : FamilyLift T₀ (Fin m → k)), L'.IsPullback f L → κ m L' = f.rTensor W (κ n L)) :
    ∃ e : (n : ℕ) → DeformationClass (Fin n → k) Bun.toBase P ≃ (Fin n → k) ⊗[k] W,
      ∀ (n m : ℕ) (f : (Fin n → k) →ₗ[k] (Fin m → k))
        (d : Deformation (M := Fin n → k) Bun.toBase P)
        (d' : Deformation (M := Fin m → k) Bun.toBase P),
        d'.IsPullback f d → e m d'.class = f.rTensor W (e n d.class) := by
  choose e₁ he₁ using fun n : ℕ ↦ exists_equiv_liftClass (M := Fin n → k) γ h₀ hP
  let e₂ : ∀ n : ℕ, Quot (FamilyLift.IsIsomorphic (T₀ := T₀) (M := Fin n → k)) ≃
      (Fin n → k) ⊗[k] W := fun n ↦
    Equiv.ofBijective (Quot.lift (κ n) fun L L' h ↦ (heq n L L').2 h) ⟨fun a b hab ↦ by
      induction a using Quot.ind with
      | _ a =>
        induction b using Quot.ind with
        | _ b => exact Quot.sound ((heq n a b).1 hab), fun c ↦ by
      obtain ⟨L, hL⟩ := hsurj n c
      exact ⟨Quot.mk _ L, hL⟩⟩
  refine ⟨fun n ↦ (e₁ n).trans (e₂ n), fun n m f d d' hf ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_isModel_lift γ h₀ d
  obtain ⟨L', hL'⟩ := exists_isModel_lift γ h₀ d'
  rw [Equiv.trans_apply, Equiv.trans_apply, he₁ n d L hL, he₁ m d' L' hL']
  exact hnat n m f L L' (IsModel.familyLift_isPullback h₀ hL hL' hf)

end ClassicalLanglands.BunG
