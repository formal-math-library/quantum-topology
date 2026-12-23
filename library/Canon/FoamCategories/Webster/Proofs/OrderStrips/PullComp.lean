/-
Exact pulls along composites.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Pulled

/-!
# Exact pulls along composites

If `π` carries the strips from `e` to `g` exactly to those between the images and `π'` carries
the latter exactly onwards, the composite carries the strips from `e` to `g` exactly.

## Main results

* `FloerLinks.Webster.HasExactPull.comp`: the composite.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {R S T : Type u} [Ring R] [Ring S] [Ring T] {π : R →ₙ+* S} {π' : S →ₙ+* T} {e g : R}
  {he : IsIdempotentElem e} {hg : IsIdempotentElem g}

/-- Exact pulls compose. -/
theorem HasExactPull.comp (h' : HasExactPull π' (he.map π) (hg.map π))
    (h : HasExactPull π he hg) : HasExactPull (π'.comp π) he hg := by
  let M := Strip (NonUnitalRingHom.id T) ((he.map π).map π') π' (he.map π)
  let M' := Strip (NonUnitalRingHom.id T) (he.map (π'.comp π)) (π'.comp π) he
  let X := Strip (NonUnitalRingHom.id S) (he.map π) π he
  have hid : π e * π e = π e := (he.map π).eq
  let φ : BalancedTensorProduct (he.map π).Corner M X →+ M' :=
    lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => Strip.mk (x.val * π' y.val)
          (by rw [← mul_assoc]; exact congrArg (· * π' y.val) x.left_val)
          (show x.val * π' y.val * π' (π e) = _ by rw [mul_assoc, ← map_mul, y.val_right]))
        fun y y' => Strip.ext ((congrArg (Strip.val x * ·) (map_add π' (Strip.val y) (Strip.val y'))).trans
          (mul_add _ _ _)))
      fun x x' => AddMonoidHom.ext fun y => Strip.ext (add_mul (Strip.val x) (Strip.val x') _))
      fun x b y => Strip.ext (((mul_assoc (Strip.val x) _ _).trans
        (congrArg (Strip.val x * ·) (map_mul π' (cornerVal b) (Strip.val y)).symm)))
  let one : X := Strip.mk (π e) hid hid
  let back : M' →+ M := AddMonoidHom.mk' (fun x => Strip.mk x.val x.left_val x.val_right)
    fun _ _ => rfl
  let eX : BalancedTensorProduct (he.map π).Corner M X ≃ₗ[he.Cornerᵐᵒᵖ] M' :=
    { toFun := φ
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul x y =>
          obtain ⟨a⟩ := a
          exact Strip.ext ((congrArg (Strip.val x * ·) (map_mul π' (Strip.val y) _)).trans
            (mul_assoc _ _ _).symm)
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply]
      invFun := fun x => tmulHom _ M X (back x) one
      left_inv := fun z => by
        induction z using tmul_induction with
        | zero =>
          show tmulHom _ M X (back (φ 0)) one = 0
          rw [map_zero, map_zero, map_zero, AddMonoidHom.zero_apply]
        | tmul x y =>
          let c : (he.map π).Corner := toCorner (he.map π) y.val y.left_val y.val_right
          show tmulHom _ M X (back (φ (tmulHom _ M X x y))) one = _
          rw [show back (φ (tmulHom _ M X x y)) = op c • x from Strip.ext rfl,
            tmulHom_balanced]
          exact congrArg _ (Strip.ext y.val_right)
        | add z z' hz hz' =>
          show tmulHom _ M X (back (φ (z + z'))) one = z + z'
          rw [map_add, map_add, map_add, AddMonoidHom.add_apply]
          exact congrArg₂ (· + ·) hz hz'
      right_inv := fun x => Strip.ext x.val_right }
  have : Module.Projective (he.map π).Corner X := Strip.projective_of_le_right hid hid
  refine ⟨fun n => (IsTorAcyclic.tensor h.1 isTorAcyclic_of_projective_right
    (fun m => (h'.1 m).congr_right h.stripEquiv.symm) n).congr_left eX, ?_⟩
  let c : Strip (NonUnitalRingHom.id T) ((he.map π).map π') π' (hg.map π) ≃+
      Strip (NonUnitalRingHom.id T) (he.map (π'.comp π)) (π'.comp π) hg :=
    { toFun := fun x => Strip.mk x.val x.left_val x.val_right
      invFun := fun x => Strip.mk x.val x.left_val x.val_right
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact bijective_inner_of_factor h.stripEquiv eX
    (μ := c.toAddMonoidHom.comp Strip.pullHom) (c.bijective.comp h'.2) fun m x y => Strip.ext (by
      show m.val * π' (x.val * π y.val) = m.val * π' x.val * π' (π y.val)
      rw [map_mul, mul_assoc])

end FloerLinks.Webster

end
