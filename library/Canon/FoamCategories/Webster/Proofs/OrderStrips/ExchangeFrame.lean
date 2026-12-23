/-
A strip on the left of an induced module moved to one on its right.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.BlockPiece
import Canon.FoamCategories.Webster.Proofs.OrderStrips.InducedExchange
import Canon.FoamCategories.Webster.Proofs.OrderStrips.StripScalars

/-!
# The exchange of a strip with an induced module

Let `j` juxtapose a first block with further strands, let `π₁` and `π` carry the strips of the
further strands and of all strands to those of two quotients, and let `L` be a module of the
block. The strip of the quotient of the further strands, times the module induced from `L` and
the regular module above, is the module induced from `L` and the regular module at its other
end, times the strip of the quotient of all strands.

## Main results

* `FloerLinks.Webster.exists_exchangeEquiv`: the isomorphism and its value.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

variable {k : Type v} [Field k] {A₀ A₁ R S S₁ : Type u} [Ring A₀] [Algebra k A₀] [Ring A₁]
  [Algebra k A₁] [Ring R] [Ring S] [Ring S₁] [Algebra k S₁]
  {π : R →ₙ+* S} {π₁ : A₁ →ₙ+* S₁} {j : A₀ ⊗[k] A₁ →ₙ+* R} {e g : R} {f₀ : A₀} {e₁ g₁ : A₁}
  {he : IsIdempotentElem e} {hg : IsIdempotentElem g} {hf₀ : IsIdempotentElem f₀}
  {he₁ : IsIdempotentElem e₁} {hg₁ : IsIdempotentElem g₁}
  {hf : IsIdempotentElem (f₀ ⊗ₜ[k] e₁)} {hf' : IsIdempotentElem (f₀ ⊗ₜ[k] g₁)}
  {L : Type u} [AddCommGroup L] [Module k L] [Module hf₀.Cornerᵐᵒᵖ L]
  [SMulCommClass hf₀.Cornerᵐᵒᵖ k L] [IsScalarTower k hf₀.Cornerᵐᵒᵖ L]

set_option maxHeartbeats 400000 in
-- the types of the strips and modules are long
/-- **A strip on the left of the induced module moves to one on its right.** -/
theorem exists_exchangeEquiv (hπ₁ : ∀ (c : k) a, π₁ (c • a) = c • π₁ a)
    (h₁ : j (f₀ ⊗ₜ[k] e₁) * e = j (f₀ ⊗ₜ[k] e₁)) (h₂ : e * j (f₀ ⊗ₜ[k] e₁) = j (f₀ ⊗ₜ[k] e₁))
    (hπ : HasExactPull π he hg) (hpull : HasExactPull π₁ he₁ hg₁)
    (hpush : Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id _) hf (NonUnitalRingHom.id _) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) →+ Strip j hf (NonUnitalRingHom.id R) hg)) :
    letI Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
    letI Y' := Strip (NonUnitalRingHom.id S₁) (hg₁.map π₁) π₁ hg₁
    haveI : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
    haveI : IsScalarTower k hg₁.Cornerᵐᵒᵖ Y' := Strip.isScalarTower_right hπ₁
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := he₁) hf L Y
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hf' L Y'
    ∀ [Module (he.map π).Cornerᵐᵒᵖ
        (BalancedTensorProduct hf.Corner (L ⊗[k] Y) (Strip j hf (NonUnitalRingHom.id R) he))]
      [Module (hg₁.map π₁).Corner
        (BalancedTensorProduct hf'.Corner (L ⊗[k] Y') (Strip j hf' (NonUnitalRingHom.id R) hg))],
      (∀ (a : he.Corner) (b : (he.map π).Corner), cornerVal b = π (cornerVal a) →
        ∀ m : BalancedTensorProduct hf.Corner (L ⊗[k] Y) (Strip j hf (NonUnitalRingHom.id R) he),
          op b • m = op a • m) →
      (∀ (c : (hg₁.map π₁).Corner) (l : L) (y : Y') (x : Strip j hf' (NonUnitalRingHom.id R) hg),
        c • tmulHom hf'.Corner (L ⊗[k] Y') _ (l ⊗ₜ[k] y) x =
          tmulHom hf'.Corner (L ⊗[k] Y') _ (l ⊗ₜ[k] (c • y)) x) →
      ∃ Ψ : BalancedTensorProduct (hg₁.map π₁).Corner
          (Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) (NonUnitalRingHom.id S₁) (hg₁.map π₁))
          (BalancedTensorProduct hf'.Corner (L ⊗[k] Y') (Strip j hf' (NonUnitalRingHom.id R) hg))
        ≃+ BalancedTensorProduct (he.map π).Corner
          (BalancedTensorProduct hf.Corner (L ⊗[k] Y) (Strip j hf (NonUnitalRingHom.id R) he))
          (Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π)),
        ∀ (b : Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) (NonUnitalRingHom.id S₁) (hg₁.map π₁))
          (l : L) (x : Strip (NonUnitalRingHom.id A₁) he₁ (NonUnitalRingHom.id A₁) hg₁)
          (r : Strip j hf' (NonUnitalRingHom.id R) hg)
          (s : Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π)),
          b.val = π₁ x.val → s.val = π (j (f₀ ⊗ₜ[k] x.val) * r.val) →
          Ψ (tmulHom _ _ _ b (tmulHom hf'.Corner _ _
              (l ⊗ₜ[k] (Strip.mk (π₁ g₁) (hg₁.map π₁).eq (hg₁.map π₁).eq : Y')) r)) =
            tmulHom _ _ _ (tmulHom hf.Corner _ _
              (l ⊗ₜ[k] (Strip.mk (π₁ e₁) (he₁.map π₁).eq (he₁.map π₁).eq : Y))
              (Strip.mk (j (f₀ ⊗ₜ[k] e₁)) (by rw [← map_mul, hf.eq]) h₁)) s := by
  let Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
  let Y' := Strip (NonUnitalRingHom.id S₁) (hg₁.map π₁) π₁ hg₁
  let Z := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ hg₁
  let W := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) (NonUnitalRingHom.id S₁) (hg₁.map π₁)
  have : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
  have : IsScalarTower k hg₁.Cornerᵐᵒᵖ Y' := Strip.isScalarTower_right hπ₁
  have : IsScalarTower k hg₁.Cornerᵐᵒᵖ Z := Strip.isScalarTower_right hπ₁
  have : IsScalarTower k (hg₁.map π₁).Cornerᵐᵒᵖ W :=
    Strip.isScalarTower_right (j := NonUnitalRingHom.id S₁) fun _ _ => rfl
  have : IsScalarTower k (hg₁.map π₁).Corner Y' :=
    ⟨fun c a y => Strip.ext (smul_mul_assoc c (cornerVal a) (Strip.val y))⟩
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := he₁) hf L Y
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hf' L Y'
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hf' L Z
  intro _ _ hM hC
  let pullRight : BalancedTensorProduct he₁.Corner Y
      (Strip (NonUnitalRingHom.id A₁) he₁ (NonUnitalRingHom.id A₁) hg₁) →ₗ[hg₁.Cornerᵐᵒᵖ] Z :=
    { toFun := Strip.pullHom
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul x y =>
          obtain ⟨a⟩ := a
          exact Strip.ext ((congrArg (Strip.val x * ·) (map_mul π₁ y.val (cornerVal a))).trans
            (mul_assoc _ _ _).symm)
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
  let φ := LinearEquiv.ofBijective pullRight hpull.2
  obtain ⟨Φ, hΦ⟩ := exists_blockPieceEquiv (hf₀ := hf₀) (hf := hf) (hg := hf') (L := L) φ
    fun c y x => Strip.ext (by
      show (c • Strip.val y) * π₁ x.val = c • (Strip.val y * π₁ x.val)
      rw [smul_mul_assoc])
  have hid : π₁ g₁ * π₁ g₁ = π₁ g₁ := (hg₁.map π₁).eq
  let ψ : BalancedTensorProduct (hg₁.map π₁).Corner W Y' ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z :=
    LinearEquiv.ofBijective Strip.mulLinearRight (Strip.mulHom_bijective_of_le_right hid hid)
  obtain ⟨Ψ, hΨ⟩ := exists_inducedLeftEquiv (hf₀ := hf₀) (hg := hf') (L := L) (hgR := hg) (j := j)
    ψ (fun c b y => Strip.ext (smul_mul_assoc c (Strip.val b) (Strip.val y))) hC
  refine ⟨Ψ.trans (inducedImageEquiv h₁ h₂ hM hπ hpush Φ).symm, fun b l x r s hb hs => ?_⟩
  have hxl : e₁ * x.val = x.val := x.left_val
  have hxr : x.val * g₁ = x.val := x.val_right
  let z : Strip (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hf (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hf' :=
    Strip.mk (f₀ ⊗ₜ[k] x.val)
      (show (f₀ ⊗ₜ[k] e₁) * (f₀ ⊗ₜ x.val) = _ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, hxl])
      (show (f₀ ⊗ₜ[k] x.val) * (f₀ ⊗ₜ g₁) = _ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, hxr])
  let one : Y := Strip.mk (π₁ e₁) (he₁.map π₁).eq (he₁.map π₁).eq
  rw [AddEquiv.trans_apply, hΨ]
  refine Eq.trans (congrArg (inducedImageEquiv h₁ h₂ hM hπ hpush Φ).symm ?_)
    (inducedImageEquiv_symm_tmul h₁ h₂ hM hπ hpush Φ (l ⊗ₜ[k] one) z r s hs)
  rw [hΦ l one x z rfl]
  refine congrArg (fun y => tmulHom hf'.Corner (L ⊗[k] Z) _ (l ⊗ₜ[k] y) r) (Strip.ext ?_)
  show b.val * π₁ g₁ = π₁ e₁ * π₁ x.val
  rw [hb, ← map_mul, ← map_mul, hxl, hxr]

end FloerLinks.Webster

end
