/-
Two opposite tetrahedra on three common faces.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Formula
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.SymmetricAlgebra

/-!
# The pillow

Two opposite tetrahedra `0234` glued along their three faces at the vertex `4` are a ball whose
boundary is twice the face `023`.  Their value is that of the face alone, up to the weight `φ⁻²`
that the inner vertex `4` cancels.

## Main results

* `FieldTheoryResults.Orbifold.pillow`: the identity.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The trace over the first line of its contraction with the second, with the weights of the two
regions away from the second. -/
theorem loopLeft_contraction :
    loopLeft θ ((D.weightLeft ≫ D.weightAt 1) ▷ D.T ≫
        contraction (D.actAt 0) D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • D.weightLeft := by
  let T' : C := (D.Tᘁ : C)
  let g := D.psi.hom ≫ D.psi.hom
  have hg : IsCentralEnd g := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  let w := D.weightLeft ≫ D.weightAt 1
  let e : 𝟙_ C ⟶ D.A ⊗ D.A := η[D.A] ≫ Δ[D.A]
  have hw : (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫ D.leftWeight.hom ≫
      D.leftWeight.hom = w := by
    have hc := (D.leftWeight_sheetWeight 1).symm
    change _ = (D.leftWeight.hom ≫ D.leftWeight.hom) ≫
      (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom
    simp only [Category.assoc, hc, reassoc_of% hc]
  have hbub : (λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫
      (α_ T' D.T D.A).hom ≫ T' ◁ (w ▷ D.A ≫ D.actAt 0) ≫ ε_ D.T T' =
        ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (g ≫ ε[D.A]) := by
    rw [← hw]
    simp only [g, Category.assoc]
    exact D.bubble_zero_snd
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          T' ◁ (w ≫ (ρ_ D.T).inv ≫ D.T ◁ e)) ▷ D.T ⊗≫
        ((T' ◁ D.actAt 0) ▷ (D.A ⊗ D.T) ≫ (T' ⊗ D.T) ◁ D.bimodule.actLeft) ⊗≫
          ε_ D.T T' ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [loopLeft, contraction_eq, w, e, T']
      monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          T' ◁ (w ≫ (ρ_ D.T).inv ≫ D.T ◁ e)) ▷ D.T ⊗≫
        (T' ◁ D.actAt 0) ▷ (D.A ⊗ D.T) ⊗≫
          ((T' ⊗ D.T) ◁ D.bimodule.actLeft ≫ ε_ D.T T' ▷ D.T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((TensorCat.coevaluationTwisted θ D.T ≫ T' ◁ w) ▷ 𝟙_ C ≫ (T' ⊗ D.T) ◁ e) ▷ D.T ⊗≫
        (T' ◁ D.actAt 0 ≫ ε_ D.T T') ▷ (D.A ⊗ D.T) ⊗≫ D.bimodule.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = (λ_ D.T).inv ≫ (e ≫ ((λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫
          (α_ T' D.T D.A).hom ≫ T' ◁ (w ▷ D.A ≫ D.actAt 0) ≫ ε_ D.T T') ▷ D.A ≫
            (λ_ D.A).hom) ▷ D.T ≫ D.bimodule.actLeft := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [hbub, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        CrossingObject.copairing_counit hg, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, weightLeft_eq]
      rfl

/-- **The pillow**: `ᾱ` and `α` around a vertex, with `ψ²` on the three edges at it, closed up
along the third common face, are `φ⁻²` times the identity. -/
theorem pillow :
    loopLeft θ ((D.weightLeft ≫ D.weightAt 1) ▷ D.T ≫ D.alphaBar ≫ D.T ◁ D.weightLeft ≫
        D.alpha) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • 𝟙 D.T := by
  have h : D.alphaBar ≫ D.T ◁ D.weightLeft ≫ D.alpha =
      contraction (D.actAt 0) D.bimodule.actLeft ≫ D.T ◁ D.weightLeftInv := D.alphaBar_alpha
  rw [h, ← Category.assoc, loopLeft_comp_whiskerLeft, loopLeft_contraction, Linear.smul_comp,
    weightLeft_weightLeftInv]

end FieldTheoryResults.Orbifold

end
