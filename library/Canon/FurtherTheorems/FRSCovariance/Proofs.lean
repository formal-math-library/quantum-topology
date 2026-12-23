/-
Covariance of the correlators of oriented world sheets: the proof.
-/
import Canon.DefectTQFT.FRS.MappingClassInvariance.Proofs
import Canon.FurtherTheorems.FRSCovariance.Proofs.ClassOperator
import Canon.FurtherTheorems.FRSCovariance.Statements

/-!
# Covariance of oriented correlators: the proof

Every class of isomorphisms has a representative whose lift has an operator, and isotopic
isomorphisms have one operator.  An operator carries a correlator to a correlator, and the
correlator of the target is unique.

## Main results

* `FurtherTheorems.FRSCovariance.covariance_correlator_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.FRS TensorCat

namespace FurtherTheorems.FRSCovariance

/-- **Covariance of oriented correlators.**

Route: the independence of the triangulation, cited as a proposition, is the uniqueness of the
correlator in `correlator_map_eq_proved`, from `exists_normalModel_of_wideLoops`; the computation
with the transported triangulation and functoriality are `isCorrelator_of_isCylinderOperator`, with
`Double.comap_lagrangian` for the footnote on Lagrangian subspaces.  Departure: the source takes as
known that the operator depends on the class `[f]` only; that is `operator_eq_of_isIsotopic`. -/
theorem covariance_correlator_proved {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A) :
    Nonempty (RTTheory ℂ θ D) ∧ ∀ Z : RTTheory ℂ θ D,
      (∀ X : WorldSheet ℂ A, Nonempty (Double X) ∧ ∀ Xd : Double X, ∃! x, IsCorrelator Z Xd x) ∧
      ∀ (X Y : WorldSheet ℂ A) (Xd : Double X) (Yd : Double Y) (f : WorldSheet.Iso X Y),
        ∃ φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface,
          (∀ ψ : Z.obj Xd.surface ⟶ Z.obj Yd.surface, (∃ f₁ g, f.IsIsotopic f₁ ∧
            Xd.IsLift Yd f₁ g ∧ IsCylinderOperator Z.map g ψ) ↔ ψ = φ) ∧
          ∀ x y, IsCorrelator Z Xd x → IsCorrelator Z Yd y → φ x = y := by
  obtain ⟨hne, h⟩ := correlator_map_eq_proved hθ hD hA
  refine ⟨hne, fun Z => ?_⟩
  obtain ⟨hX, hXY, -⟩ := h Z
  refine ⟨fun X => ⟨(hX X).1, fun Xd => ((hX X).2 Xd).2 hmΔ⟩, fun X Y Xd Yd f => ?_⟩
  obtain ⟨-, -, ⟨f₁, g, φ, hf₁, hg, hφ⟩, -, -⟩ := hXY X Y Xd Yd f
  refine ⟨φ, fun ψ => ⟨?_, ?_⟩, fun x y hx hy => ?_⟩
  · rintro ⟨f₂, g₂, hf₂, hg₂, hψ⟩
    exact operator_eq_of_isIsotopic Z.isGraphTQFT.1 (isIsotopic_of_isIsotopic hf₂ hf₁) hg₂ hg hψ hφ
  · rintro rfl
    exact ⟨f₁, g, hf₁, hg, hφ⟩
  · exact (((hX Y).2 Yd).2 hmΔ).unique ((hXY X Y Xd Yd f₁).2.2.2.2 g φ hg hφ x hx) hy

end FurtherTheorems.FRSCovariance
