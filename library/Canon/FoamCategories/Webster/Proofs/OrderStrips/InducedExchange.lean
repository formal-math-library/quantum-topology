/-
Induced modules killed by an ideal, against the strips of the quotient.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Pulled
import Canon.Lemmas.FloerLinks.Webster.Moves.InducedStrips

/-!
# Induced modules against strips of a quotient

Let `π : R → S` carry the strips from `e` to `g` to those of `S` and let a module induced from a
corner `f` to `e` be a module over the corner of `π e`. Then it has no higher `Tor` against the
strip from `π e` to `π g` once it has none against that from `e` to `g`, and if the pieces above
`g` lie under `f'`, its product with that strip is induced from the product of the module with
the strip from `f` to `f'`.

## Main definitions

* `FloerLinks.Webster.imageUnitEquiv`: a module over the corner of the image as a product.
* `FloerLinks.Webster.inducedImageEquiv`: the product of the induced module.

## Main results

* `FloerLinks.Webster.isTorAcyclic_induced_image`: the vanishing.
* `FloerLinks.Webster.inducedImageEquiv_symm_tmul`: the value of the inverse.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {R S : Type u} [Ring R] [Ring S] {π : R →ₙ+* S} {e g : R} {he : IsIdempotentElem e}
  {hg : IsIdempotentElem g}

section Unit

variable {M : Type u} [AddCommGroup M] [Module (he.map π).Cornerᵐᵒᵖ M] [Module he.Cornerᵐᵒᵖ M]
  (hM : ∀ (a : he.Corner) (b : (he.map π).Corner), cornerVal b = π (cornerVal a) →
    ∀ m : M, op b • m = op a • m)

/-- A module over the corner of the image, as its product with the strip from `π e` to `e`. -/
def imageUnitEquiv : BalancedTensorProduct (he.map π).Corner M
    (Strip (NonUnitalRingHom.id S) (he.map π) π he) ≃ₗ[he.Cornerᵐᵒᵖ] M :=
  let c : Strip (NonUnitalRingHom.id S) (he.map π) π he → (he.map π).Corner := fun x =>
    toCorner (he.map π) x.val x.left_val x.val_right
  let φ : BalancedTensorProduct (he.map π).Corner M
      (Strip (NonUnitalRingHom.id S) (he.map π) π he) →+ M :=
    lift (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun x => op (c x) • m) fun x y => by
        rw [show c (x + y) = c x + c y from cornerVal_injective rfl, op_add, add_smul])
      fun m m' => AddMonoidHom.ext fun x => smul_add (op (c x)) m m')
      fun m b x => by
        show op (c x) • op b • m = op (c (b • x)) • m
        rw [← mul_smul, ← op_mul]
        exact congrArg (fun a => op a • m) (cornerVal_injective rfl)
  let one : Strip (NonUnitalRingHom.id S) (he.map π) π he :=
    Strip.mk (π e) (he.map π).eq (he.map π).eq
  { toFun := φ
    map_add' := map_add _
    map_smul' := fun a z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul m x =>
        obtain ⟨a⟩ := a
        show op (c (op a • x)) • m = op a • op (c x) • m
        let b : (he.map π).Corner := toCorner (he.map π) (π (cornerVal a))
          (by rw [← map_mul, mul_cornerVal]) (by rw [← map_mul, cornerVal_mul_self])
        rw [← hM a b rfl, ← mul_smul, ← op_mul]
        exact congrArg (fun a => op a • m) (cornerVal_injective rfl)
      | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply]
    invFun := fun m => tmulHom _ M _ m one
    left_inv := fun z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul m x =>
        show tmulHom _ M _ (op (c x) • m) one = _
        rw [tmulHom_balanced]
        exact congrArg _ (Strip.ext x.val_right)
      | add z z' hz hz' =>
        show tmulHom _ M _ (φ (z + z')) one = z + z'
        rw [map_add, map_add, AddMonoidHom.add_apply]
        exact congrArg₂ (· + ·) hz hz'
    right_inv := fun m => by
      show op (c one) • m = m
      rw [show c one = 1 from cornerVal_injective rfl, op_one, one_smul] }

@[simp] theorem imageUnitEquiv_tmul (m : M) (x : Strip (NonUnitalRingHom.id S) (he.map π) π he) :
    imageUnitEquiv hM (tmulHom _ M _ m x) =
      op (toCorner (he.map π) x.val x.left_val x.val_right) • m :=
  rfl

end Unit

variable {B : Type u} [Ring B] {j : B →ₙ+* R} {f f' : B} {hf : IsIdempotentElem f}
  {hf' : IsIdempotentElem f'} {N : Type u} [AddCommGroup N] [Module hf.Cornerᵐᵒᵖ N]
  [Module (he.map π).Cornerᵐᵒᵖ
    (BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he))]
  (h₁ : j f * e = j f) (h₂ : e * j f = j f)
  (hM : ∀ (a : he.Corner) (b : (he.map π).Corner), cornerVal b = π (cornerVal a) →
    ∀ m : BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he),
      op b • m = op a • m)
  (h : HasExactPull π he hg)

include h₁ h₂ hM h in
/-- The higher `Tor` of the induced module against the strip of the image vanishes. -/
theorem isTorAcyclic_induced_image
    (he' : IsTorAcyclic hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he))
    (hg' : IsTorAcyclic hf.Corner N (Strip j hf (NonUnitalRingHom.id R) hg)) :
    IsTorAcyclic (he.map π).Corner
      (BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he))
      (Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π)) :=
  h.isTorAcyclic (imageUnitEquiv hM) (isTorAcyclic_induced h₁ h₂ he' hg')

variable (hpush : Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (Strip j hf' (NonUnitalRingHom.id R) hg) →+ Strip j hf (NonUnitalRingHom.id R) hg))
  {Z : Type u} [AddCommGroup Z] [Module hf'.Cornerᵐᵒᵖ Z]
  (Φ : BalancedTensorProduct hf.Corner N
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf') ≃ₗ[hf'.Cornerᵐᵒᵖ] Z)

/-- The product of the induced module with the strip of the image, induced from `f'`. -/
def inducedImageEquiv :
    BalancedTensorProduct (he.map π).Corner
      (BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he))
      (Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π)) ≃+
    BalancedTensorProduct hf'.Corner Z (Strip j hf' (NonUnitalRingHom.id R) hg) :=
  let pushLinear : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) →ₗ[hf.Corner]
        Strip j hf (NonUnitalRingHom.id R) hg :=
    { toFun := Strip.pushHom
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul x y => exact Strip.ext (by simp [mul_assoc])
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
  (((h.productEquiv (imageUnitEquiv hM)).symm.trans
    (inducedProductEquiv h₁ h₂ (hg := hg)).toAddEquiv).trans
    (AddEquiv.ofBijective _
      (map_id_equiv_bijective (M := N) (LinearEquiv.ofBijective pushLinear hpush))).symm).trans
    ((tensorAssoc hf.Corner hf'.Corner N
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg)).symm.trans
      (AddEquiv.ofBijective _ (map_equiv_id_bijective Φ)))

/-- The value of the inverse: `Φ (n ⊗ z) ⊗ y` goes to `(n ⊗ j f) ⊗ π (j z * y)`. -/
theorem inducedImageEquiv_symm_tmul (n : N)
    (z : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (y : Strip j hf' (NonUnitalRingHom.id R) hg)
    (s : Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π))
    (hs : s.val = π (j z.val * y.val)) :
    (inducedImageEquiv h₁ h₂ hM h hpush Φ).symm
        (tmulHom hf'.Corner Z _ (Φ (tmulHom hf.Corner N _ n z)) y) =
      tmulHom (he.map π).Corner _ _
        (tmulHom hf.Corner N _ n (Strip.mk (j f) (by rw [← map_mul, hf.eq]) h₁)) s := by
  have hz : f * z.val = z.val := z.left_val
  let r : Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg :=
    Strip.mk (j z.val * y.val)
      (show e * (j z.val * y.val) = _ by
        rw [← hz, map_mul, ← mul_assoc, ← mul_assoc e, h₂])
      (show j z.val * y.val * g = _ by rw [mul_assoc]; exact congrArg _ y.val_right)
  let x : Strip j hf (NonUnitalRingHom.id R) he := Strip.mk (j f) (by rw [← map_mul, hf.eq]) h₁
  let one : Strip (NonUnitalRingHom.id S) (he.map π) π he :=
    Strip.mk (π e) (he.map π).eq (he.map π).eq
  have key : h.productEquiv (imageUnitEquiv hM) (tmulHom he.Corner _ _ (tmulHom hf.Corner N _ n x) r)
      = tmulHom (he.map π).Corner _ _ (tmulHom hf.Corner N _ n x) s := by
    have h0 := h.productEquiv_tmul (imageUnitEquiv hM) (tmulHom hf.Corner N _ n x) one r s
      (by
        show π e * π r.val = s.val
        rw [← map_mul, hs]
        exact congrArg π r.left_val)
    rwa [imageUnitEquiv_tmul, show toCorner (he.map π) one.val one.left_val one.val_right = 1 from
      cornerVal_injective rfl, op_one, one_smul] at h0
  have key' := (AddEquiv.symm_apply_eq _).2 key.symm
  rw [AddEquiv.symm_apply_eq]
  simp only [inducedImageEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  rw [key', eq_comm, AddEquiv.ofBijective_apply, LinearEquiv.coe_addEquiv_apply,
    inducedProductEquiv_tmul]
  refine Eq.trans (congrArg _ (show _ = tmulHom hf'.Corner _ _ (tmulHom hf.Corner N _ n z) y
    from ?_)) (map_tmulHom _ _ _ _)
  rw [AddEquiv.symm_apply_eq, tensorAssoc_tmul, AddEquiv.symm_apply_eq, AddEquiv.ofBijective_apply,
    map_tmulHom]
  refine congrArg _ (Strip.ext ?_)
  show j f * (j z.val * y.val) = j z.val * y.val
  rw [← mul_assoc, ← map_mul, hz]

end FloerLinks.Webster

end
