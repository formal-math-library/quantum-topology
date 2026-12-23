/-
The data of the annulus of a finite net.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusStandard

/-!
# The data of the annulus

Standard forms of the two arcs on the vacuum circle and of their tensor product.

## Main results

* `ConformalNet.Net.exists_annulusForms`: these forms.
-/

open VonNeumannAlgebra HilbertTensor

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

/-- **The standard forms of the annulus.** -/
theorem exists_annulusForms (hA : A.IsConformal) {C : CircleRep A} (hC : C.IsVacuum) :
    ∃ (S₁ : StandardForm (A.alg innerArc).alg) (S₂ : StandardForm (A.alg outerArc).alg)
      (W₁ : S₁.space ≃ₗᵢ[ℂ] C.space) (W₂ : S₂.space ≃ₗᵢ[ℂ] C.space)
      (SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg))
      (k : SL.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space),
      (∀ u v, W₁ (S₁.rep u v) =
        C.act innerArc separated_innerArc_outerArc.left_length u (W₁ v)) ∧
      (∀ b, b ∈ C.algebra (⟨1 / 3, 11 / 3, by norm_num⟩ : Interval) (by norm_num) ↔
        ∃ u, ∀ v, W₁ ((S₁.right u).unop v) = b (W₁ v)) ∧
      (∀ x v, W₂ (S₂.rep x v) =
        C.act upperHalf upperHalf_length (A.map (Interval.affine outerArc upperHalf) x) (W₂ v)) ∧
      (∀ x v, W₂ ((S₂.right x).unop v) = C.act lowerHalf lowerHalf_length
        (A.map (toLowerHalf.comp (Interval.affine outerArc upperHalf)) x) (W₂ v)) ∧
      (∀ u v, k (SL.rep (leftFactor _ u) v) = leftAmp (S₁.rep u) (k v)) ∧
      (∀ y v, k (SL.rep (rightFactor _ y) v) = rightAmp (S₂.rep y) (k v)) ∧
      (∀ u v, k ((SL.right (leftFactor _ u)).unop v) = leftAmp (S₁.right u).unop (k v)) ∧
      ∀ y v, k ((SL.right (rightFactor _ y)).unop v) = rightAmp (S₂.right y).unop (k v) := by
  refine (hC.exists_standardForm hA (J := innerArc)
    separated_innerArc_outerArc.left_length (K := ⟨1 / 3, 11 / 3, by norm_num⟩) (by norm_num)
    (show (1 / 3 : ℝ) = 1 / 3 from rfl)
    (show (11 / 3 : ℝ) = -1 / 3 + 4 by norm_num)).elim fun S₁ h => h.elim fun W₁ h₁ => ?_
  refine (hC.exists_standardForm_affine outerArc).elim fun S₂ h => h.elim fun W₂ h₂ => ?_
  have := hA.separable innerArc
  have := hA.separable outerArc
  refine (S₁.exists_tensor S₂).elim fun SL h => h.elim fun k hk => ?_
  exact ⟨S₁, S₂, W₁, W₂, SL, k, h₁.1, h₁.2, h₂.1, h₂.2, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩

end Net

end ConformalNet
