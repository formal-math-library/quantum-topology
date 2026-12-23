/-
Universality of composites of families over a point.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.PointProduct
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Canon.Lemmas.BraidedDualizability.RelativeProductUnit

/-!
# Composites of families over a point

* `FamilyDual.isRelativeDeligneKellyProduct_compositeBalanced_point`: over the families on one
  point the exterior tensor product along `j` and `j'` is universal when `r ↦ (j r, j' r)` is
  bijective, so that `FamilyDual.centralCompositeOfUniversal` applies.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] famPreadditive famLinear endofunctorMonoidalCategory
  PrTensor.sectLMonoidal PrTensor.sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {S₁ X S₂ K K' J : Type u} (f : K → S₁) (g : K → X)
  (f' : K' → X) (g' : K' → S₂) (j : J → K) (j' : J → K')

/-- Over one middle index the exterior tensor product is universal when its indices are the
pairs of indices of the factors. -/
theorem isRelativeDeligneKellyProduct_compositeBalanced_point [Unique X]
    (hsq : ∀ s, g (j s) = f' (j' s)) (hjj : Function.Bijective fun s => (j s, j' s)) :
    letI := (famAlg (k := k) f g).rightAction
    letI := (famAlg (k := k) f' g').leftAction
    IsRelativeDeligneKellyProduct k (compositeBalanced (k := k) f g f' g' j j' hsq) := by
  let : MonoidalRightAction (famBr k X).carrier (famAlg (k := k) f g).carrier :=
    (famAlg (k := k) f g).rightAction
  let : MonoidalLeftAction (famBr k X).carrier (famAlg (k := k) f' g').carrier :=
    (famAlg (k := k) f' g').leftAction
  have hc : IsCocontinuousLinear k
      ((famAlg (k := k) f g).right ⋙ Center.forget (Fam k K)) :=
    ((famAlg (k := k) f g).isCocontinuousBilinear.1 (𝟙_ (Fam k S₁))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  exact isRelativeDeligneKellyProduct_of_isDeligneKellyProduct
    (compositeBalanced (k := k) f g f' g' j j' hsq)
    (isDeligneKellyProduct_famTensor (Equiv.ofBijective _ hjj))
    (fun x => (hc.comp k
      ((isPrTensor_fam (k := k) (S := K)).isCocontinuousBilinear_curriedTensor.1 x)).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm))
    natTrans_ext_unit

end BraidedDualizability.FamilyDual
