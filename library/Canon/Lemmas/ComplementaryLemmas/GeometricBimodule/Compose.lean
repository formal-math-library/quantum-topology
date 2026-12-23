import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Part
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Tensor
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeLaws

/-!
# The bimodule of a composite code

The contraction of the middle line identifies the tensor product of the bimodules of two codes with
the bimodule of the stacked code.
-/

open CategoryTheory TangleB KhovanovArc MulOpposite
open Published.Links.ArcAlgebra (arcEquiv)

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State}

/-- The contraction of the middle line, on the tensor product. -/
def composeHom (hs : s = Fin.append s₂ s₁) :
    tensor (codeBimodule D₂ s₂) (codeBimodule D₁ s₁) ⟶ codeBimodule (D₂.stack D₁) s :=
  tensorLift (P := codeBimodule (D₂.stack D₁) s) (composeMap hs)
    (fun v _ w => composeMap_balanced hs v _ w) (fun _ v w => composeMap_leftMul hs _ v w)
    (fun v w _ => composeMap_rightMul hs v w _)
    fun _ _ _ hv _ hw => bilinearOfCoeff_mem (κ := composeCoeff hs)
      (fun _ _ _ h => degree_of_composeCoeff_ne_zero hs h) hv hw

/-- **It is bijective.** -/
theorem composeHom_bijective (hs : s = Fin.append s₂ s₁) :
    Function.Bijective (composeHom (D₂ := D₂) (D₁ := D₁) hs).1 := by
  let E := balancedEquiv (codeBimodule D₂ s₂).actRight (codeBimodule D₁ s₁).actLeft
    (M' := (resolutionBimodule D₂ s₂).carrier) (N' := (resolutionBimodule D₁ s₁).carrier)
    (LinearEquiv.refl ℤ _) (LinearEquiv.refl ℤ _)
    (fun v x => congrArg (rightMul D₂ s₂ v) ((arcEquiv m).symm_apply_apply x))
    fun x w => congrArg (fun x => leftMul D₁ s₁ x w) ((arcEquiv m).symm_apply_apply x)
  let f : (resolutionBimodule D₂ s₂).carrier →+ (resolutionBimodule D₁ s₁).carrier →+
      (Generator (D₂.stack D₁) s → ℤ) :=
    AddMonoidHom.mk' (fun x => (composeMap hs x).toAddMonoidHom) fun x y => by
      ext z
      exact congrFun (LinearMap.congr_fun (map_add (composeMap hs) x y) z) _
  have hb : ∀ x (r : KhovanovArc.ArcAlgebra m) y, f (op r • x) y = f x (r • y) := fun x r y =>
    composeMap_balanced hs x r y
  have h := composeMap_lift_bijective hs f (fun _ _ => rfl) hb
  have h' : ∀ x, (composeHom (D₂ := D₂) (D₁ := D₁) hs).1 x =
      BalancedTensorProduct.lift f hb (E x) :=
    tensor_congr (f := (composeHom (D₂ := D₂) (D₁ := D₁) hs).1)
      (g := (BalancedTensorProduct.lift f hb).toIntLinearMap.comp E.toLinearMap) fun v w => rfl
  exact (funext h' : _ = _) ▸ h.comp E.bijective

/-- **The bimodule of a stacked code** is the tensor product of those of its parts. -/
def composeIso (hs : s = Fin.append s₂ s₁) :
    tensor (codeBimodule D₂ s₂) (codeBimodule D₁ s₁) ≅ codeBimodule (D₂.stack D₁) s :=
  isoOfBijective (composeHom hs) (composeHom_bijective hs)

end ComplementaryLemmas.GeometricBimodule
