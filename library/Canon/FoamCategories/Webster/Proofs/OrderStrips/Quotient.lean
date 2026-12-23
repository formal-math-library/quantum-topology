/-
Products of strips in a quotient ring.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Products

/-!
# Products of strips after a change of rings

A multiplicative map from a ring `R` to a ring `S` may carry the strips between idempotents to
those between the images by tensoring over the corner of the left idempotent, without higher
`Tor`. Then exact products of strips of `R` give exact products of strips of `S`.

## Main definitions

* `FloerLinks.Webster.HasExactPull`: the strips of `S` are tensor products with those of `R`.

## Main results

* `FloerLinks.Webster.HasExactProduct.map`: exact products pass to `S`.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {R S : Type u} [Ring R] [Ring S] (π : R →ₙ+* S) {e f g : R}

/-- The strip of `S` from the image of `e` to that of `g` is the image of the corner of `e`
tensored with the strip of `R`, and their higher `Tor` vanishes. -/
def HasExactPull (he : IsIdempotentElem e) (hg : IsIdempotentElem g) : Prop :=
  IsTorAcyclic he.Corner (Strip (NonUnitalRingHom.id S) (he.map π) π he)
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) ∧
    Function.Bijective (Strip.pullHom : BalancedTensorProduct he.Corner
      (Strip (NonUnitalRingHom.id S) (he.map π) π he)
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) →+
        Strip (NonUnitalRingHom.id S) (he.map π) π hg)

attribute [local instance] tensorLeftModule tensorRightModule

/-- The second factor of an associated product is bijective with the first. -/
theorem bijective_inner_of_factor {A C : Type u} [Ring A] [Ring C] {M : Type u} [AddCommGroup M]
    [Module Aᵐᵒᵖ M] {X : Type u} [AddCommGroup X] [Module A X] [Module Cᵐᵒᵖ X]
    [SMulCommClass A Cᵐᵒᵖ X] {N' : Type u} [AddCommGroup N'] [Module C N'] {N : Type u}
    [AddCommGroup N] [Module A N] {M' : Type u} [AddCommGroup M'] [Module Cᵐᵒᵖ M']
    (eN : BalancedTensorProduct C X N' ≃ₗ[A] N) (eM : BalancedTensorProduct A M X ≃ₗ[Cᵐᵒᵖ] M')
    {T : Type*} [AddCommGroup T] {μ : BalancedTensorProduct A M N →+ T}
    {ρ : BalancedTensorProduct C M' N' →+ T} (hμ : Function.Bijective μ)
    (key : ∀ m x y, μ (tmulHom A M N m (eN (tmulHom C X N' x y))) =
      ρ (tmulHom C M' N' (eM (tmulHom A M X m x)) y)) : Function.Bijective ρ := by
  let Φ := (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (eN : _ →ₗ[A] N)).comp
    (tensorAssoc A C M X N').toAddMonoidHom
  have hΦ : Function.Bijective Φ :=
    (map_id_equiv_bijective eN).comp (tensorAssoc A C M X N').bijective
  have e : μ.comp Φ = ρ.comp (map (eM : _ →ₗ[Cᵐᵒᵖ] M') (LinearMap.id : N' →ₗ[C] N')) :=
    addHom_ext fun z y => by
      induction z using tmul_induction with
      | zero => simp
      | tmul m x => simpa [Φ] using key m x y
      | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq]
  refine (Function.Bijective.of_comp_iff _ (map_equiv_id_bijective eM)).1 ?_
  rw [show (ρ : _ → T) ∘ _ = _ from (congrArg DFunLike.coe e).symm]
  exact hμ.comp hΦ

variable {π} {he : IsIdempotentElem e} {hf : IsIdempotentElem f} {hg : IsIdempotentElem g}

/-- Exact products pass to the images. -/
theorem HasExactProduct.map (h : HasExactProduct he hf hg) (h₁ : HasExactPull π he hf)
    (h₂ : HasExactPull π he hg) (h₃ : HasExactPull π hf hg) :
    HasExactProduct (he.map π) (hf.map π) (hg.map π) := by
  let pullRight : BalancedTensorProduct he.Corner
      (Strip (NonUnitalRingHom.id S) (he.map π) π he)
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf) →ₗ[hf.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id S) (he.map π) π hf :=
    { toFun := Strip.pullHom
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul x y => exact Strip.ext (by simp [mul_assoc])
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
  let eX := LinearEquiv.ofBijective pullRight h₁.2
  let eP : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) ≃ₗ[he.Corner]
      Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg :=
    LinearEquiv.ofBijective Strip.mulLinearLeft h.2
  -- the strip of `S` against that of `R`
  have hacyc : IsTorAcyclic hf.Corner (Strip (NonUnitalRingHom.id S) (he.map π) π hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) := fun n =>
    (IsTorAcyclic.tensor h.1 h₁.1 (fun m => (h₂.1 m).congr_right eP.symm) n).congr_left eX
  have hpull : Function.Bijective (Strip.pullHom : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id S) (he.map π) π hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) →+
        Strip (NonUnitalRingHom.id S) (he.map π) π hg) :=
    bijective_inner_of_factor eP eX h₂.2 fun m x y => Strip.ext (by
      simp [eP, eX, pullRight, LinearEquiv.ofBijective_apply, mul_assoc]
      exact congrArg (m.val * ·) (map_mul π x.val y.val))
  -- change of rings along the strip between the images of `f`
  have hid : π f * π f = π f := (hf.map π).eq
  have : Module.Projective (hf.map π).Corner
      (Strip (NonUnitalRingHom.id S) (hf.map π) π hf) :=
    Strip.projective_of_le_right hid hid
  let eM : BalancedTensorProduct (hf.map π).Corner
      (Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hf.map π))
      (Strip (NonUnitalRingHom.id S) (hf.map π) π hf) ≃ₗ[hf.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id S) (he.map π) π hf :=
    LinearEquiv.ofBijective Strip.mulLinearRight (Strip.mulHom_bijective_of_le_right hid hid)
  let eN : BalancedTensorProduct hf.Corner (Strip (NonUnitalRingHom.id S) (hf.map π) π hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) ≃ₗ[(hf.map π).Corner]
      Strip (NonUnitalRingHom.id S) (hf.map π) (NonUnitalRingHom.id S) (hg.map π) :=
    (LinearEquiv.ofBijective Strip.pullLinear h₃.2).trans
      (Strip.congrRight (rfl : π g = NonUnitalRingHom.id S (π g)))
  let c : Strip (NonUnitalRingHom.id S) (he.map π) π hg ≃ₗ[(he.map π).Corner]
      Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π) :=
    Strip.congrRight (rfl : π g = NonUnitalRingHom.id S (π g))
  exact ⟨fun n => (IsTorAcyclic.tensor_right isTorAcyclic_of_projective_right h₃.1
      (fun m => (hacyc m).congr_left eM.symm) n).congr_right eN,
    bijective_of_factor eN eM c.toLinearMap.toAddMonoidHom c.bijective hpull
      fun m x y => by
        apply Strip.ext
        exact (mul_assoc m.val x.val (π y.val)).symm⟩

end FloerLinks.Webster

end
