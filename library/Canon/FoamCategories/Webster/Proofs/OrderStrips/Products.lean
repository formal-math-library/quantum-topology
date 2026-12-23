/-
Products of strips without higher Tor.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.StripPeel
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransitive

/-!
# Products of strips without higher Tor

For three idempotents of a ring, the product of the strips from the first to the second and from
the second to the third may be bijective and without higher `Tor` over the middle corner. This
passes to orthogonal sums of outer idempotents and along chains of idempotents.

## Main definitions

* `FloerLinks.Webster.HasExactProduct`: both properties.

## Main results

* `FloerLinks.Webster.HasExactProduct.sum_left`, `FloerLinks.Webster.HasExactProduct.sum_right`
* `FloerLinks.Webster.HasExactProduct.trans`: four idempotents in a row.
-/

noncomputable section

universe u w

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {R : Type u} [Ring R] {e f g : R}

/-- The product of the strips from `e` to `f` and from `f` to `g` is bijective, and their higher
`Tor` over the corner of `f` vanishes. -/
def HasExactProduct (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hg : IsIdempotentElem g) :
    Prop :=
  IsTorAcyclic hf.Corner (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) ∧
    Function.Bijective (Strip.mulHom : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) →+
        Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)

namespace HasExactProduct

variable {he : IsIdempotentElem e} {hf : IsIdempotentElem f} {hg : IsIdempotentElem g}

/-- The product is exact when `e` lies in the corner of `f`. -/
theorem of_le_left (h₁ : e * f = e) (h₂ : f * e = e) : HasExactProduct he hf hg :=
  ⟨haveI : Module.Projective hf.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf) :=
    Strip.projective_of_le_left h₁ h₂
   isTorAcyclic_of_projective_left, Strip.mulHom_bijective_of_le_left h₁ h₂⟩

/-- The product is exact when `g` lies in the corner of `f`. -/
theorem of_le_right (h₁ : g * f = g) (h₂ : f * g = g) : HasExactProduct he hf hg :=
  ⟨haveI : Module.Projective hf.Corner
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg) :=
    Strip.projective_of_le_right h₁ h₂
   isTorAcyclic_of_projective_right, Strip.mulHom_bijective_of_le_right h₁ h₂⟩

variable {α : Type w} {U : Finset α} {E : α → R}

/-- Exactness passes to an orthogonal sum of idempotents on the left. -/
theorem sum_left (heq : e = ∑ a ∈ U, E a) (hidem : ∀ a ∈ U, IsIdempotentElem (E a))
    (horth : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → E a * E b = 0)
    (h : ∀ a (ha : a ∈ U), HasExactProduct (hidem a ha) hf hg) : HasExactProduct he hf hg := by
  classical
  have hsub : ∀ a ∈ U, e * E a = E a := fun a ha => by
    rw [heq, Finset.sum_mul, Finset.sum_eq_single_of_mem a ha fun b hb hne => horth b hb a ha hne,
      (hidem a ha).eq]
  let s : ∀ a : U, Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf →ₗ[hf.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) (hidem a a.2) (NonUnitalRingHom.id R) hf := fun a =>
    { toFun := fun x => Strip.mk (E a * x.val)
        (show E a * (E a * x.val) = E a * x.val by rw [← mul_assoc, (hidem a a.2).eq])
        (show E a * x.val * f = E a * x.val by rw [mul_assoc]; exact congrArg _ x.val_right)
      map_add' := fun x y => Strip.ext (by simp [mul_add])
      map_smul' := fun c x => Strip.ext (by simp [mul_assoc]) }
  let r : ∀ a : U, Strip (NonUnitalRingHom.id R) (hidem a a.2) (NonUnitalRingHom.id R) hf
      →ₗ[hf.Cornerᵐᵒᵖ] Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf := fun a =>
    { toFun := fun x => Strip.mk x.val (show e * x.val = x.val by
        rw [← show E a * x.val = x.val from x.left_val, ← mul_assoc, hsub a a.2]) x.val_right
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hsum : ∀ x, ∑ a : U, r a (s a x) = x := fun x => Strip.ext (by
    rw [Strip.val_sum]
    show ∑ a : U, E a * x.val = x.val
    rw [← Finset.sum_mul, Finset.sum_coe_sort U E, ← heq]
    exact x.left_val)
  have hsup : ∀ x, ∀ T, (Finset.univ : Finset U) ⊆ T → ∑ a ∈ T, r a (s a x) = x := fun x T hT => by
    rw [Finset.univ_subset_iff.1 hT, hsum]
  refine ⟨fun n => TorVanishes.of_family_left s r (fun x => ⟨Finset.univ, hsup x⟩)
    fun a => (h a a.2).1 n, ?_⟩
  have hs : ∀ a z, (Strip.mulHom (map (s a) (LinearMap.id : Strip (NonUnitalRingHom.id R) hf
      (NonUnitalRingHom.id R) hg →ₗ[hf.Corner] _) z)).val = E a * (Strip.mulHom z).val :=
    fun a z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul x y => simp [s, mul_assoc]
      | add p q hp hq => simp only [map_add, Strip.val_add, hp, hq, mul_add]
  have hr : ∀ a q, (Strip.mulHom (map (r a) (LinearMap.id : Strip (NonUnitalRingHom.id R) hf
      (NonUnitalRingHom.id R) hg →ₗ[hf.Corner] _) q)).val = (Strip.mulHom q).val :=
    fun a q => by
      induction q using tmul_induction with
      | zero => simp
      | tmul x y => simp only [map_tmulHom, Strip.val_mulHom_tmul]; rfl
      | add p q hp hq => simp only [map_add, Strip.val_add, hp, hq]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · have hz' : ∑ a : U, map (r a) (LinearMap.id : Strip (NonUnitalRingHom.id R) hf
        (NonUnitalRingHom.id R) hg →ₗ[hf.Corner] _) (map (s a) LinearMap.id z) = z := by
      clear hz
      induction z using tmul_induction with
      | zero => simp
      | tmul x y =>
        simp only [map_tmulHom, LinearMap.id_apply]
        rw [← AddMonoidHom.finsetSum_apply, ← map_sum, hsum]
      | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq]
    rw [← hz']
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(h a a.2).2.1 (a₁ := map (s a) LinearMap.id z) (a₂ := 0)
      (Strip.ext (by rw [hs, hz]; simp)), map_zero]
  · choose q hq using fun a : U => (h a a.2).2.2 (Strip.mk (E a * y.val)
      (show E a * (E a * y.val) = E a * y.val by rw [← mul_assoc, (hidem a a.2).eq])
      (show E a * y.val * g = E a * y.val by rw [mul_assoc]; exact congrArg _ y.val_right))
    refine ⟨∑ a : U, map (r a) LinearMap.id (q a), Strip.ext ?_⟩
    rw [map_sum, Strip.val_sum]
    simp only [hr, hq, Strip.val_mk]
    rw [← Finset.sum_mul, Finset.sum_coe_sort U E, ← heq]
    exact y.left_val

/-- Exactness passes to an orthogonal sum of idempotents on the right. -/
theorem sum_right (heq : g = ∑ a ∈ U, E a) (hidem : ∀ a ∈ U, IsIdempotentElem (E a))
    (horth : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → E a * E b = 0)
    (h : ∀ a (ha : a ∈ U), HasExactProduct he hf (hidem a ha)) : HasExactProduct he hf hg := by
  classical
  have hsub : ∀ a ∈ U, E a * g = E a := fun a ha => by
    rw [heq, Finset.mul_sum,
      Finset.sum_eq_single_of_mem a ha fun b hb hne => horth a ha b hb hne.symm, (hidem a ha).eq]
  let s : ∀ a : U, Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg →ₗ[hf.Corner]
      Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) (hidem a a.2) := fun a =>
    { toFun := fun x => Strip.mk (x.val * E a)
        (show f * (x.val * E a) = x.val * E a by
          rw [← mul_assoc]; exact congrArg (· * E a) x.left_val)
        (show x.val * E a * E a = x.val * E a by rw [mul_assoc, (hidem a a.2).eq])
      map_add' := fun x y => Strip.ext (by simp [add_mul])
      map_smul' := fun c x => Strip.ext (by simp [mul_assoc]) }
  let r : ∀ a : U, Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) (hidem a a.2)
      →ₗ[hf.Corner] Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg := fun a =>
    { toFun := fun x => Strip.mk x.val x.left_val (show x.val * g = x.val by
        rw [← show x.val * E a = x.val from x.val_right, mul_assoc, hsub a a.2])
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hsum : ∀ x, ∑ a : U, r a (s a x) = x := fun x => Strip.ext (by
    rw [Strip.val_sum]
    show ∑ a : U, x.val * E a = x.val
    rw [← Finset.mul_sum, Finset.sum_coe_sort U E, ← heq]
    exact x.val_right)
  have hsup : ∀ x, ∀ T, (Finset.univ : Finset U) ⊆ T → ∑ a ∈ T, r a (s a x) = x := fun x T hT => by
    rw [Finset.univ_subset_iff.1 hT, hsum]
  refine ⟨fun n => TorVanishes.of_family_right s r (fun x => ⟨Finset.univ, hsup x⟩)
    fun a => (h a a.2).1 n, ?_⟩
  have hs : ∀ a z, (Strip.mulHom (map (LinearMap.id : Strip (NonUnitalRingHom.id R) he
      (NonUnitalRingHom.id R) hf →ₗ[hf.Cornerᵐᵒᵖ] _) (s a) z)).val =
      (Strip.mulHom z).val * E a :=
    fun a z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul x y => simp [s, mul_assoc]
      | add p q hp hq => simp only [map_add, Strip.val_add, hp, hq, add_mul]
  have hr : ∀ a q, (Strip.mulHom (map (LinearMap.id : Strip (NonUnitalRingHom.id R) he
      (NonUnitalRingHom.id R) hf →ₗ[hf.Cornerᵐᵒᵖ] _) (r a) q)).val = (Strip.mulHom q).val :=
    fun a q => by
      induction q using tmul_induction with
      | zero => simp
      | tmul x y => simp only [map_tmulHom, Strip.val_mulHom_tmul]; rfl
      | add p q hp hq => simp only [map_add, Strip.val_add, hp, hq]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · have hz' : ∑ a : U, map (LinearMap.id : Strip (NonUnitalRingHom.id R) he
        (NonUnitalRingHom.id R) hf →ₗ[hf.Cornerᵐᵒᵖ] _) (r a)
          (map LinearMap.id (s a) z) = z := by
      clear hz
      induction z using tmul_induction with
      | zero => simp
      | tmul x y =>
        simp only [map_tmulHom, LinearMap.id_apply]
        rw [← map_sum, hsum]
      | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, hp, hq]
    rw [← hz']
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(h a a.2).2.1 (a₁ := map LinearMap.id (s a) z) (a₂ := 0)
      (Strip.ext (by rw [hs, hz]; simp)), map_zero]
  · choose q hq using fun a : U => (h a a.2).2.2 (Strip.mk (y.val * E a)
      (show e * (y.val * E a) = y.val * E a by
        rw [← mul_assoc]; exact congrArg (· * E a) y.left_val)
      (show y.val * E a * E a = y.val * E a by rw [mul_assoc, (hidem a a.2).eq]))
    refine ⟨∑ a : U, map LinearMap.id (r a) (q a), Strip.ext ?_⟩
    rw [map_sum, Strip.val_sum]
    simp only [hr, hq, Strip.val_mk]
    rw [← Finset.mul_sum, Finset.sum_coe_sort U E, ← heq]
    exact y.val_right

attribute [local instance] tensorLeftModule tensorRightModule

/-- Four idempotents in a row: exactness at the pairs gives it at the second. -/
theorem trans {f₂ : R} {hf₂ : IsIdempotentElem f₂} (h₁ : HasExactProduct he hf hf₂)
    (hX : HasExactProduct hf hf₂ hg) (h : HasExactProduct he hf₂ hg) :
    HasExactProduct he hf hg := by
  let eN : BalancedTensorProduct hf₂.Corner
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hf₂)
      (Strip (NonUnitalRingHom.id R) hf₂ (NonUnitalRingHom.id R) hg) ≃ₗ[hf.Corner]
      Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hg :=
    LinearEquiv.ofBijective Strip.mulLinearLeft hX.2
  let eM : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf)
      (Strip (NonUnitalRingHom.id R) hf (NonUnitalRingHom.id R) hf₂) ≃ₗ[hf₂.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hf₂ :=
    LinearEquiv.ofBijective Strip.mulLinearRight h₁.2
  exact ⟨fun n => (IsTorAcyclic.tensor_right h₁.1 hX.1
      (fun m => (h.1 m).congr_left eM.symm) n).congr_right eN,
    bijective_of_factor eN eM (AddMonoidHom.id _) Function.bijective_id h.2
      fun m x y => Strip.ext (mul_assoc m.val x.val y.val).symm⟩

end HasExactProduct

end FloerLinks.Webster

end
