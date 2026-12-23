/-
Modules over a quotient ring against its strips.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Quotient

/-!
# Modules over the image against the strips of the image

Let `π : R → S` carry the strips of `R` from `e` to `g` to those of `S` without higher `Tor`. A
module over the corner of `π e`, read over the corner of `e` as its product with the strip from
`π e` to `e`, then has the same product with the strip of `R` as with that of `S`, and no higher
`Tor` with the latter if it has none with the former.

## Main definitions

* `FloerLinks.Webster.HasExactPull.productEquiv`: the products agree.

## Main results

* `FloerLinks.Webster.HasExactPull.productEquiv_tmul`: its value.
* `FloerLinks.Webster.HasExactPull.isTorAcyclic`: the vanishing passes to the image.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {R S : Type u} [Ring R] [Ring S] {π : R →ₙ+* S} {e g : R} {he : IsIdempotentElem e}
  {hg : IsIdempotentElem g} {K : Type u} [AddCommGroup K] [Module (he.map π).Cornerᵐᵒᵖ K]
  {M : Type u} [AddCommGroup M] [Module he.Cornerᵐᵒᵖ M]

/-- The strip between the images as the product of the two strips. -/
def HasExactPull.stripEquiv (h : HasExactPull π he hg) :
    BalancedTensorProduct he.Corner (Strip (NonUnitalRingHom.id S) (he.map π) π he)
        (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) ≃ₗ[(he.map π).Corner]
      Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π) :=
  (LinearEquiv.ofBijective Strip.pullLinear h.2).trans
    (Strip.congrRight (rfl : π g = NonUnitalRingHom.id S (π g)))

/-- The product over the corner of the image, from the product over the corner. -/
def HasExactPull.productEquiv (h : HasExactPull π he hg)
    (eK : BalancedTensorProduct (he.map π).Corner K
      (Strip (NonUnitalRingHom.id S) (he.map π) π he) ≃ₗ[he.Cornerᵐᵒᵖ] M) :
    BalancedTensorProduct he.Corner M (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)
      ≃+ BalancedTensorProduct (he.map π).Corner K
        (Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π)) :=
  ((AddEquiv.ofBijective _ (map_equiv_id_bijective eK.symm)).trans
    (tensorAssoc (he.map π).Corner he.Corner K (Strip (NonUnitalRingHom.id S) (he.map π) π he)
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg))).trans
    (AddEquiv.ofBijective _ (map_id_equiv_bijective (M := K) h.stripEquiv))

/-- The value of the identification. -/
theorem HasExactPull.productEquiv_tmul (h : HasExactPull π he hg)
    (eK : BalancedTensorProduct (he.map π).Corner K
      (Strip (NonUnitalRingHom.id S) (he.map π) π he) ≃ₗ[he.Cornerᵐᵒᵖ] M)
    (m : K) (x : Strip (NonUnitalRingHom.id S) (he.map π) π he)
    (y : Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)
    (z : Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π))
    (hz : x.val * π y.val = z.val) :
    h.productEquiv eK (tmulHom he.Corner M _ (eK (tmulHom (he.map π).Corner K _ m x)) y) =
      tmulHom (he.map π).Corner K _ m z := by
  simp only [productEquiv, AddEquiv.trans_apply, AddEquiv.ofBijective_apply, map_tmulHom,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply, tensorAssoc_tmul]
  refine congrArg _ (Strip.ext ?_)
  exact hz

/-- The vanishing passes to the image. -/
theorem HasExactPull.isTorAcyclic (h : HasExactPull π he hg)
    (eK : BalancedTensorProduct (he.map π).Corner K
      (Strip (NonUnitalRingHom.id S) (he.map π) π he) ≃ₗ[he.Cornerᵐᵒᵖ] M)
    (hM : IsTorAcyclic he.Corner M
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)) :
    IsTorAcyclic (he.map π).Corner K
      (Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π)) := by
  have hid : π e * π e = π e := (he.map π).eq
  have : Module.Projective (he.map π).Corner (Strip (NonUnitalRingHom.id S) (he.map π) π he) :=
    Strip.projective_of_le_right hid hid
  exact fun n => (IsTorAcyclic.tensor_right isTorAcyclic_of_projective_right h.1
    (fun m => (hM m).congr_left eK.symm) n).congr_right h.stripEquiv

end FloerLinks.Webster

end
