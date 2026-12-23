/-
Restriction along a black last strand in the cut quotient.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.AddLast
import Canon.FoamCategories.Webster.Proofs.RedCut.Corner
import Canon.FoamCategories.Webster.Proofs.RedCut.CutKernel
import Canon.Lemmas.FloerLinks.Webster.Moves.QuotientExchange

/-!
# The exchange with a black last strand modulo the cut

Modulo the cut ideal the strips between two orders of red colours induce, along a black last
strand, those of one strand more from either side. The side out of the smaller corner comes from
freeness of the diagrams and the kernel of the cut; the reflection turns it into the other side.

## Main statements

* `FloerLinks.Webster.RedCut.pushHom_cutAddLast_bijective`,
  `FloerLinks.Webster.RedCut.pullHom_cutAddLast_bijective`: the two sides.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra MulOpposite BalancedTensorProduct
open scoped Classical

namespace FloerLinks.Webster

/-- An anti-automorphism carries the products on one side to those on the other. -/
theorem Strip.pullHom_bijective_of_flip {B S : Type u} [Ring B] [Ring S] {j : B →ₙ+* S}
    {p : S} {p' q' : B} {hp : IsIdempotentElem p} {hp' : IsIdempotentElem p'}
    {hq' : IsIdempotentElem q'} (φ : S →+* Sᵐᵒᵖ) (ψ : B →+* Bᵐᵒᵖ)
    (hφ : ∀ a, (φ (φ a).unop).unop = a) (hψ : ∀ a, (ψ (ψ a).unop).unop = a)
    (hj : ∀ b, φ (j b) = op (j (ψ b).unop)) (h₀ : φ p = op p) (h₁ : ψ p' = op p')
    (h₂ : ψ q' = op q')
    (h : Function.Bijective (Strip.pushHom : BalancedTensorProduct hp'.Corner
      (Strip (NonUnitalRingHom.id B) hq' (NonUnitalRingHom.id B) hp')
      (Strip j hp' (NonUnitalRingHom.id S) hp) →+ Strip j hq' (NonUnitalRingHom.id S) hp)) :
    Function.Bijective (Strip.pullHom : BalancedTensorProduct hp'.Corner
      (Strip (NonUnitalRingHom.id S) hp j hp')
      (Strip (NonUnitalRingHom.id B) hp' (NonUnitalRingHom.id B) hq') →+
        Strip (NonUnitalRingHom.id S) hp j hq') := by
  let u : S →+ S := AddMonoidHom.mk' (fun s => (φ s).unop) fun a b => by simp
  let v : B →+ B := AddMonoidHom.mk' (fun b => (ψ b).unop) fun a b => by simp
  have hu : ∀ a b, u (a * b) = u b * u a := fun a b => by simp [u]
  have hv : ∀ a b, v (a * b) = v b * v a := fun a b => by simp [v]
  have huj : ∀ b, u (j b) = j (v b) := fun b => by simp [u, v, hj]
  have hup : u p = p := by simp [u, h₀]
  have hvp : v p' = p' := by simp [v, h₁]
  have hvq : v q' = q' := by simp [v, h₂]
  have huu : ∀ a, u (u a) = a := hφ
  have hvv : ∀ a, v (v a) = a := hψ
  have hvl : ∀ {f b}, v f = f → b * f = b → f * v b = v b := fun {f b} hf hb => by
    conv_lhs => rw [← hf, ← hv, hb]
  have hvr : ∀ {f b}, v f = f → f * b = b → v b * f = v b := fun {f b} hf hb => by
    conv_lhs => rw [← hf, ← hv, hb]
  have hul : ∀ {f b}, u f = f → b * f = b → f * u b = u b := fun {f b} hf hb => by
    conv_lhs => rw [← hf, ← hu, hb]
  have hur : ∀ {f b}, u f = f → f * b = b → u b * f = u b := fun {f b} hf hb => by
    conv_lhs => rw [← hf, ← hu, hb]
  have hujp : u (j p') = j p' := by rw [huj, hvp]
  have hujq : u (j q') = j q' := by rw [huj, hvq]
  let fwd : BalancedTensorProduct hp'.Corner (Strip (NonUnitalRingHom.id S) hp j hp')
      (Strip (NonUnitalRingHom.id B) hp' (NonUnitalRingHom.id B) hq') →+
      BalancedTensorProduct hp'.Corner
      (Strip (NonUnitalRingHom.id B) hq' (NonUnitalRingHom.id B) hp')
      (Strip j hp' (NonUnitalRingHom.id S) hp) :=
    lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => tmulHom hp'.Corner _ _
        (Strip.mk (v y.val) (hvl hvq y.val_right) (hvr hvp y.left_val) :
          Strip (NonUnitalRingHom.id B) hq' (NonUnitalRingHom.id B) hp')
        (Strip.mk (u x.val) (hul hujp x.val_right) (hur hup x.left_val) :
          Strip j hp' (NonUnitalRingHom.id S) hp))
      fun y y' => by
        rw [← AddMonoidHom.add_apply, ← map_add]
        exact congrArg (fun a => tmulHom hp'.Corner _ _ a _) (Strip.ext (by simp)))
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [← map_add]
        exact congrArg _ (Strip.ext (by simp)))
      fun x b y => by
        let b' : hp'.Corner := toCorner hp' (v (cornerVal b))
          (hvl hvp (cornerVal_mul_self b)) (hvr hvp (mul_cornerVal b))
        let X : Strip j hp' (NonUnitalRingHom.id S) hp :=
          Strip.mk (u x.val) (hul hujp x.val_right) (hur hup x.left_val)
        let Y : Strip (NonUnitalRingHom.id B) hq' (NonUnitalRingHom.id B) hp' :=
          Strip.mk (v y.val) (hvl hvq y.val_right) (hvr hvp y.left_val)
        refine Eq.trans ?_ ((tmulHom_balanced (D := hp'.Corner) Y b' X).symm.trans ?_)
        · exact congrArg (tmulHom hp'.Corner _ _ Y) (Strip.ext (by simp [b', X, hu, huj]))
        · exact congrArg (fun a => tmulHom hp'.Corner _ _ a _) (Strip.ext (by simp [b', Y, hv]))
  let bwd : BalancedTensorProduct hp'.Corner
      (Strip (NonUnitalRingHom.id B) hq' (NonUnitalRingHom.id B) hp')
      (Strip j hp' (NonUnitalRingHom.id S) hp) →+
      BalancedTensorProduct hp'.Corner (Strip (NonUnitalRingHom.id S) hp j hp')
      (Strip (NonUnitalRingHom.id B) hp' (NonUnitalRingHom.id B) hq') :=
    lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => tmulHom hp'.Corner _ _
        (Strip.mk (u y.val) (hul hup y.val_right) (hur hujp y.left_val) :
          Strip (NonUnitalRingHom.id S) hp j hp')
        (Strip.mk (v x.val) (hvl hvp x.val_right) (hvr hvq x.left_val) :
          Strip (NonUnitalRingHom.id B) hp' (NonUnitalRingHom.id B) hq'))
      fun y y' => by
        rw [← AddMonoidHom.add_apply, ← map_add]
        exact congrArg (fun a => tmulHom hp'.Corner _ _ a _) (Strip.ext (by simp)))
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [← map_add]
        exact congrArg _ (Strip.ext (by simp)))
      fun x b y => by
        let b' : hp'.Corner := toCorner hp' (v (cornerVal b))
          (hvl hvp (cornerVal_mul_self b)) (hvr hvp (mul_cornerVal b))
        let Y : Strip (NonUnitalRingHom.id S) hp j hp' :=
          Strip.mk (u y.val) (hul hup y.val_right) (hur hujp y.left_val)
        let X : Strip (NonUnitalRingHom.id B) hp' (NonUnitalRingHom.id B) hq' :=
          Strip.mk (v x.val) (hvl hvp x.val_right) (hvr hvq x.left_val)
        refine Eq.trans ?_ ((tmulHom_balanced (D := hp'.Corner) Y b' X).symm.trans ?_)
        · exact congrArg (tmulHom hp'.Corner _ _ Y) (Strip.ext (by simp [b', X, hv]))
        · exact congrArg (fun a => tmulHom hp'.Corner _ _ a _)
            (Strip.ext (by simp [b', Y, hu, huj]))
  have hfwd : Function.Bijective fwd := Function.bijective_iff_has_inverse.2
    ⟨bwd, fun z => DFunLike.congr_fun (addHom_ext (φ := bwd.comp fwd) (ψ := AddMonoidHom.id _)
      fun x y => congrArg₂ (fun a b => tmulHom hp'.Corner _ _ a b) (Strip.ext (huu x.val))
        (Strip.ext (hvv y.val))) z,
    fun z => DFunLike.congr_fun (addHom_ext (φ := fwd.comp bwd) (ψ := AddMonoidHom.id _)
      fun x y => congrArg₂ (fun a b => tmulHom hp'.Corner _ _ a b) (Strip.ext (hvv x.val))
        (Strip.ext (huu y.val))) z⟩
  have key : ∀ z, u (Strip.pullHom z).val = (Strip.pushHom (fwd z)).val := fun z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => simp [fwd, hu, huj]
    | add a b ha hb => simp [ha, hb]
  refine ⟨fun a b hab => hfwd.1 (h.1 (Strip.ext ?_)), fun w => ?_⟩
  · rw [← key, ← key, hab]
  · obtain ⟨t, ht⟩ := h.2 (Strip.mk (u w.val) (hul hujq w.val_right) (hur hup w.left_val))
    obtain ⟨z, rfl⟩ := hfwd.2 t
    exact ⟨z, Strip.ext (by rw [← huu (Strip.pullHom z).val, key, ht, Strip.val_mk, huu])⟩

namespace RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ} {c : I}

/-- **A black last strand on the left induces the strips.** -/
theorem pushHom_cutAddLast_bijective (hc : c ∉ red) (σ : List I) {τ : List I} (hτ : τ.Nodup) :
    Function.Bijective (Strip.pushHom : BalancedTensorProduct
      ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red τ)).map
        (cutMap P red n)).Corner
      (Strip (NonUnitalRingHom.id (CutAlgebra P red n))
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).map (cutMap P red n))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red τ)).map (cutMap P red n)))
      (Strip (cutAddLast P red n c)
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red τ)).map (cutMap P red n))
        (NonUnitalRingHom.id (CutAlgebra P red (n + 1)))
        ((isIdempotentElem_cornerIdem (P := P) (n := n + 1) (orderLists red τ)).map
          (cutMap P red (n + 1)))) →+
      Strip (cutAddLast P red n c)
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).map (cutMap P red n))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_cornerIdem (P := P) (n := n + 1) (orderLists red τ)).map
          (cutMap P red (n + 1)))) := by
  refine Strip.pushHom_bijective_map (hf := isIdempotentElem_cornerIdem _)
    (hf' := isIdempotentElem_cornerIdem _) (hg := isIdempotentElem_cornerIdem _)
    (j := addLast P n c) (fun b => cutAddLast_cutMap c b) cutMap_surjective cutMap_surjective
    (((lastStrand P n c).freeIn (orderLists red τ)).pushHom_bijective fun m => ?_) fun y hy => ?_
  · have h := eraseIdx_mem_orderLists m.2 hc m.1.1.2.2
    exact ⟨by rw [slotIdem, cornerIdem_mul_E, if_pos h],
      by rw [slotIdem, E_mul_cornerIdem, if_pos h]⟩
  · refine mem_closure_of_cutMap_eq_zero (hO := isIdempotentElem_cornerIdem
      ({l | l.dropLast ∈ orderLists red σ} ∩ {l : List I | l[n]? = some c}))
      (hasExactPull_cutMap hτ (n + 1) _) ?_ y hy
    rw [addLast_apply, addStrand_cornerIdem, colour_eq_cornerIdem, cornerIdem_mul_cornerIdem]

/-- **A black last strand on the right induces the strips.** -/
theorem pullHom_cutAddLast_bijective (hc : c ∉ red) {σ : List I} (hσ : σ.Nodup) (τ : List I) :
    Function.Bijective (Strip.pullHom : BalancedTensorProduct
      ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).map
        (cutMap P red n)).Corner
      (Strip (NonUnitalRingHom.id (CutAlgebra P red (n + 1)))
        ((isIdempotentElem_cornerIdem (P := P) (n := n + 1) (orderLists red σ)).map
          (cutMap P red (n + 1)))
        (cutAddLast P red n c)
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).map (cutMap P red n)))
      (Strip (NonUnitalRingHom.id (CutAlgebra P red n))
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red σ)).map (cutMap P red n))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red τ)).map (cutMap P red n)))
      →+ Strip (NonUnitalRingHom.id (CutAlgebra P red (n + 1)))
        ((isIdempotentElem_cornerIdem (P := P) (n := n + 1) (orderLists red σ)).map
          (cutMap P red (n + 1)))
        (cutAddLast P red n c)
        ((isIdempotentElem_cornerIdem (P := P) (n := n) (orderLists red τ)).map
          (cutMap P red n))) := by
  refine Strip.pullHom_bijective_of_flip (cutFlip P red (n + 1)) (cutFlip P red n) cutFlip_cutFlip
    cutFlip_cutFlip (fun b => ?_) (cutFlip_cornerIdem _) (cutFlip_cornerIdem _)
    (cutFlip_cornerIdem _) (pushHom_cutAddLast_bijective hc τ hσ)
  obtain ⟨r, rfl⟩ := cutMap_surjective b
  rw [cutAddLast_cutMap, cutFlip_cutMap, cutFlip_cutMap, unop_op, cutAddLast_cutMap,
    reflect_addLast]

end RedCut

end FloerLinks.Webster

end
