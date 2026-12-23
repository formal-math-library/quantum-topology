import Canon.Bridge.Proofs.SpinModular.Pair.NormalisationCancel
import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaDual

/-!
# Normalised values of dual presentations

If a link made of `F'` and the duals of the components of `F` presents the sphere, the surgery
formula and the deletion of the duals give the values with `F` and with `F'` one normalisation,
also when the linking matrices are singular.

## Main results

* `Canon.RibbonValue.normalised_eq_of_dual`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.RibbonValue

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C] [HasScalarEnd_o k (𝟙_ C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- **The normalised values.** Linking data of a dual presentation of the sphere turn the surgery
formula with deleted duals into equal normalised values. -/
theorem normalised_eq_of_dual {F F' T : SpatialFramedLink}
    (e : Fin F'.numComponents ⊕ Fin F.numComponents ≃ Fin T.numComponents)
    (hdet : IsUnit T.linkingMatrix.det)
    (h₂ : ∀ i j, T.linkingMatrix (e (.inl i)) (e (.inl j)) = F'.linkingMatrix i j)
    (s : Fin F.numComponents → ℤˣ) (hs : ∀ i j, F.linkingMatrix i j =
      -(s i * s j : ℤ) * T.linkingMatrix⁻¹ (e (.inr i)) (e (.inr j)))
    {D : k} (hD : D * D = sphericalDim k C) {x x' : k}
    (h : sphericalDim k C ^ F.numComponents * x' = surgeryFactor k C T * x) :
    (D ^ (F.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) * x =
      (D ^ (F'.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) * x' := by
  classical
  obtain ⟨m, hF', hF, hp, hn⟩ :=
    IntegralForm.sigPos_sigNeg_eq_add_of_dual T.isSymm_linkingMatrix hdet e h₂ s hs
  rw [Fintype.card_fin] at hF hF'
  change F.sigmaPos + F.sigmaNeg + m = _ at hF
  change F'.sigmaPos + F'.sigmaNeg + m = _ at hF'
  change T.sigmaPos = F'.sigmaPos + F.sigmaNeg + m at hp
  change T.sigmaNeg = F'.sigmaNeg + F.sigmaPos + m at hn
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hΔ := gaussSum_mul_gaussSumInv hS
  have hg : gaussSum k C * gaussSumInv k C ≠ 0 :=
    mul_ne_zero (gaussSum_ne_zero hS) (gaussSumInv_ne_zero hS)
  have hD0 : D ≠ 0 := fun e => hg (by rw [hΔ, ← hD, e, mul_zero])
  have hr : gaussSumInv k C / D ≠ 0 := div_ne_zero (gaussSumInv_ne_zero hS) hD0
  rw [← hF, ← hF']
  refine normalisation_cancel hD0 hr ?_
  have h1 : gaussSum k C = D / (gaussSumInv k C / D) := by
    rw [div_div_eq_mul_div, hD, ← hΔ, mul_div_cancel_right₀ _ (gaussSumInv_ne_zero hS)]
  have h2 : gaussSumInv k C = gaussSumInv k C / D * D := (div_mul_cancel₀ _ hD0).symm
  rw [hD, hF, h, surgeryFactor, hp, hn, ← h1, ← h2]

end Canon.RibbonValue

end
