/-
Modules induced from a cyclic module.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerStrip
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Modules induced from a cyclic module

Let a cyclic module over a corner be induced along a strip. An additive map of the ring onto a
group that kills exactly what the induction kills identifies the group with the induced module.
Over a field a map on a tensor product that kills what is killed in one factor factors through the
tensor product of the maps on the factors.

## Main statements

* `FloerLinks.Webster.exists_addEquiv_induced`: the identification.
* `FloerLinks.Webster.eq_zero_of_map_eq_zero`: the factorisation, on the kernel.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

/-- Over a field a map on a tensor product that kills what either factor map kills kills the
kernel of their tensor product. -/
theorem eq_zero_of_map_eq_zero {k : Type v} [Field k] {U V U' V' W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] (p : U →ₗ[k] U')
    (q : V →ₗ[k] V') (H : U ⊗[k] V →ₗ[k] W) (hp : ∀ u v, p u = 0 → H (u ⊗ₜ v) = 0)
    (hq : ∀ u v, q v = 0 → H (u ⊗ₜ v) = 0) {c : U ⊗[k] V}
    (hc : TensorProduct.map p q c = 0) : H c = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : U' →ₗ[k] U, ∀ u, p (σ (p u)) = p u := by
    obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
    obtain ⟨σ, hσ⟩ := LinearMap.exists_extend s
    exact ⟨σ, fun u => (congrArg p (LinearMap.congr_fun hσ ⟨p u, u, rfl⟩)).trans
      (congrArg Subtype.val (LinearMap.congr_fun hs ⟨p u, u, rfl⟩))⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : V' →ₗ[k] V, ∀ v, q (τ (q v)) = q v := by
    obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
    obtain ⟨τ, hτ⟩ := LinearMap.exists_extend s
    exact ⟨τ, fun v => (congrArg q (LinearMap.congr_fun hτ ⟨q v, v, rfl⟩)).trans
      (congrArg Subtype.val (LinearMap.congr_fun hs ⟨q v, v, rfl⟩))⟩
  have key : H = H ∘ₗ TensorProduct.map σ τ ∘ₗ TensorProduct.map p q := by
    refine TensorProduct.ext' fun u v => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    have h1 := hp (u - σ (p u)) v (by rw [map_sub, hσ, sub_self])
    have h2 := hq (σ (p u)) (v - τ (q v)) (by rw [map_sub, hτ, sub_self])
    rw [TensorProduct.sub_tmul, map_sub, sub_eq_zero] at h1
    rw [TensorProduct.tmul_sub, map_sub, sub_eq_zero] at h2
    rw [h1, h2]
  rw [key]
  simp [hc]

variable {A R : Type u} [Ring A] [Ring R] {f : A} {e : R}

/-- The element of a strip between the two idempotents below an element of the ring. -/
def stripBelow (j : A →ₙ+* R) (hf : IsIdempotentElem f) (he : IsIdempotentElem e) (z : R) :
    Strip j hf (NonUnitalRingHom.id R) he :=
  Strip.mk (j f * z * e) (by rw [← mul_assoc, ← mul_assoc, ← map_mul, hf.eq])
    (by rw [NonUnitalRingHom.id_apply, mul_assoc, he.eq])

variable {j : A →ₙ+* R} {hf : IsIdempotentElem f} {he : IsIdempotentElem e}

/-- Its value. -/
@[simp] theorem val_stripBelow (z : R) : (stripBelow j hf he z).val = j f * z * e := rfl

/-- An element of the strip is below its value. -/
theorem stripBelow_val (x : Strip j hf (NonUnitalRingHom.id R) he) :
    stripBelow j hf he x.val = x :=
  Strip.ext (by rw [val_stripBelow, x.left_val]; exact x.val_right)

variable {N : Type u} [AddCommGroup N] [Module hf.Cornerᵐᵒᵖ N]

/-- The class of an element of the ring in the induced module, under a generator. -/
def inducedClass (m₀ : N) : R →+
    BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he) :=
  AddMonoidHom.mk' (fun z => tmulHom _ _ _ m₀ (stripBelow j hf he z)) fun z z' => by
    rw [← map_add]
    exact congrArg _ (Strip.ext (by simp [mul_add, add_mul]))

/-- **A group onto which the ring maps, killing what the induction kills, is the induced
module.** -/
theorem exists_addEquiv_induced (m₀ : N) (hcyc : ∀ m : N, ∃ a : hf.Corner, op a • m₀ = m)
    {M : Type*} [AddCommGroup M] (F : R →+ M) (hsurj : Function.Surjective F)
    (hF : ∀ z, F (j f * z * e) = F z)
    (hkill : ∀ a : hf.Corner, op a • m₀ = 0 → ∀ z, F (j (cornerVal a) * z) = 0)
    (hker : ∀ z, F z = 0 → inducedClass (hf := hf) (j := j) (he := he) m₀ z = 0) :
    ∃ κ : M ≃+ BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he),
      (∀ z, κ (F z) = inducedClass (hf := hf) (j := j) (he := he) m₀ z) ∧
      ∀ (a : hf.Corner) x,
        κ.symm (tmulHom _ _ _ (op a • m₀) x) = F (j (cornerVal a) * x.val) := by
  let T := Strip j hf (NonUnitalRingHom.id R) he
  choose c hc using hcyc
  have hwd : ∀ (a b : hf.Corner) (x : R), op a • m₀ = op b • m₀ →
      F (j (cornerVal a) * x) = F (j (cornerVal b) * x) := fun a b x h => by
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← map_sub]
    exact hkill (a - b) (by rw [op_sub, sub_smul, h, sub_self]) x
  let Φ : N →+ T →+ M := AddMonoidHom.mk'
    (fun m => AddMonoidHom.mk' (fun x => F (j (cornerVal (c m)) * x.val))
      fun x y => by rw [Strip.val_add, mul_add, map_add])
    fun m m' => AddMonoidHom.ext fun x => by
      show F _ = F _ + F _
      rw [hwd (c (m + m')) (c m + c m') x.val (by rw [hc, op_add, add_smul, hc, hc]),
        cornerVal_add, map_add, add_mul, map_add]
  let Λ : BalancedTensorProduct hf.Corner N T →+ M :=
    BalancedTensorProduct.lift Φ fun m a x => by
      show F _ = F _
      rw [hwd (c (op a • m)) (c m * a) x.val (by rw [hc, op_mul, mul_smul, hc]), cornerVal_mul,
        map_mul j, mul_assoc]
      rfl
  have hΛ : ∀ (a : hf.Corner) (x : T),
      Λ (tmulHom _ _ _ (op a • m₀) x) = F (j (cornerVal a) * x.val) := fun a x => hwd _ _ _ (hc _)
  have hΛθ : ∀ z, Λ (inducedClass (hf := hf) (j := j) (he := he) m₀ z) = F z := fun z => by
    show Λ (tmulHom _ _ _ m₀ (stripBelow j hf he z)) = F z
    conv_lhs => rw [← one_smul hf.Cornerᵐᵒᵖ m₀, ← op_one]
    rw [hΛ, cornerVal_one, val_stripBelow, ← mul_assoc, ← mul_assoc, ← map_mul, hf.eq, hF]
  have hθ : Function.Surjective (inducedClass (hf := hf) (j := j) (he := he) m₀) := fun y => by
    induction y using tmul_induction with
    | zero => exact ⟨0, map_zero _⟩
    | tmul m x =>
      refine ⟨j (cornerVal (c m)) * x.val, ?_⟩
      show tmulHom _ _ _ m₀ _ = _
      conv_rhs => rw [← hc m]
      rw [tmulHom_balanced]
      refine congrArg _ (Strip.ext ?_)
      rw [val_stripBelow, Strip.val_smul, ← mul_assoc, ← map_mul, mul_cornerVal, mul_assoc]
      exact congrArg (_ * ·) x.val_right
    | add a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u + v, map_add _ _ _⟩
  have hright : ∀ y, ∃ z, inducedClass (hf := hf) (j := j) (he := he) m₀ z = y ∧ F z = Λ y :=
      fun y => by
    obtain ⟨z, rfl⟩ := hθ y
    exact ⟨z, rfl, (hΛθ z).symm⟩
  have hinj : Function.Injective Λ := (injective_iff_map_eq_zero Λ).2 fun y hy => by
    obtain ⟨z, rfl, hz⟩ := hright y
    exact hker z (hz.trans hy)
  have hsurjΛ : Function.Surjective Λ := fun x => by
    obtain ⟨z, rfl⟩ := hsurj x
    exact ⟨_, hΛθ z⟩
  refine ⟨(AddEquiv.ofBijective Λ ⟨hinj, hsurjΛ⟩).symm, fun z => ?_, fun a x => hΛ a x⟩
  exact (AddEquiv.symm_apply_eq _).2 (hΛθ z).symm

end FloerLinks.Webster

end
