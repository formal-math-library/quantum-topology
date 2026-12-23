/-
A first block against strips between orders modulo an ideal.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FirstBlock
import Canon.FoamCategories.Webster.Proofs.OrderStrips.InducedExchange
import Canon.FoamCategories.Webster.Proofs.OrderStrips.StripScalars
import Canon.Lemmas.FloerLinks.Webster.CornerFamily

/-!
# A first block against strips between orders, modulo an ideal

Let maps out of the diagrams on the further strands and on all strands carry the strips between
orders to those of their images without higher `Tor`. A module induced from the first block and
the image of the corner of an order of the further strands that lives on the image has no higher
`Tor` against the strips between orders that begin with the block.

## Main results

* `FloerLinks.Webster.exists_isLeftFree_firstBlock`: the elements above an order that begins
  with the block are free on the left with pieces in the orders of the two parts.
* `FloerLinks.Webster.pushHom_firstBlock_bijective`: they are induced from those parts.
* `FloerLinks.Webster.isTorAcyclic_image_firstBlock`: the vanishing.
-/

noncomputable section

universe u v w

open MulOpposite BalancedTensorProduct Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ} {S : Set I} {σ₀ σ τ : List I}

/-- Freeness on the left depends on the idempotent only through the elements it fixes. -/
theorem IsLeftFree.congr_above {A B : Type u} [Ring A] [Ring B] {j : A →ₙ+* B} {e e' : B}
    {ι : Type w} {x : ι → A} {y : ι → B} (h : IsLeftFree j e x y)
    (he : ∀ z, j 1 * z = z → z * e = z * e') : IsLeftFree j e' x y where
  idem := h.idem
  mul_right m := by
    rw [← he _ (by rw [← h.left_mul m, ← mul_assoc, ← map_mul, one_mul]), h.mul_right]
  left_mul := h.left_mul
  exists_coeff z h₁ h₂ := h.exists_coeff z h₁ (by rw [he z h₁, h₂])
  eq_zero := h.eq_zero

/-- The elements above an order that begins with the block are free on the left with pieces in the
orders of the two parts. -/
theorem exists_isLeftFree_firstBlock
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (τ : Multiset I)) (hnd : (σ₀ ++ τ).Nodup) :
    ∃ (ι : Type u) (x : ι → KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν'))
      (y : ι → SizeAlgebra P (size (ν + ν'))),
      IsLeftFree (firstBlock P ν ν') (orderIdem P (size (ν + ν')) S (σ₀ ++ τ)) x y ∧
      ∀ m, (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S τ) * x m = x m ∧
        x m * (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S τ) = x m := by
  let κ := {s : Seq (ν + ν') // s.1 ∈ orderLists S (σ₀ ++ τ)}
  have hsum := IsLeftFree.sum (fun s : κ => isLeftFree_firstBlock (P := P) s.1)
    (fun s => isIdempotentElem_E (P := P) s.1.1)
    (fun s t hst => (E_mul_E (P := P) (n := size (ν + ν')) s.1.1 t.1.1).trans
      (if_neg (show ¬ s.1.1 = t.1.1 from fun h => hst (Subtype.ext (Seq.ext h)))))
    (e := ∑ s : κ, E (n := size (ν + ν')) P s.1.1) rfl
  refine ⟨_, _, _, hsum.congr_above fun z hz => ?_, fun m => ?_⟩
  · obtain ⟨w, rfl⟩ : ∃ w, z = Pi.single ⟨ν + ν', rfl⟩ w := ⟨z ⟨ν + ν', rfl⟩, by
      conv_lhs => rw [← hz, ← single_firstBlock_apply, single_mul_apply]
      conv_rhs => rw [← hz, Pi.mul_apply]⟩
    rw [single_mul_apply, single_mul_apply, Finset.sum_apply]
    refine congrArg (fun r => Pi.single (M := fun μ : SizeWeight I (size (ν + ν')) =>
      KLRAlgebra P μ.1) ⟨ν + ν', rfl⟩ (w * r)) ?_
    show _ = ∑ s : Seq (ν + ν'), if s.1 ∈ orderLists S (σ₀ ++ τ) then e P s else 0
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_congr (Finset.subtype_univ _).symm fun s _ =>
      E_apply (⟨ν + ν', rfl⟩ : SizeWeight I (size (ν + ν'))) s.1
  · obtain ⟨s, m⟩ := m
    obtain ⟨hl, hr⟩ := parts_mem_orderLists hν hν' hnd s.2 m
    have h1 := (cornerIdem_mul_e (P := P) (n := size ν) (O := orderLists S σ₀) ⟨ν, rfl⟩
      m.leftSeq).trans (if_pos hl)
    have h2 : e P m.leftSeq * blockOrder P ν S σ₀ = e P m.leftSeq := by
      show e P m.leftSeq * ∑ t, _ = _
      rw [Finset.mul_sum, Finset.sum_eq_single m.leftSeq]
      · rw [if_pos hl, e_mul_self]
      · intro t _ ht
        split_ifs
        · exact e_mul_of_ne P fun h => ht h.symm
        · rw [mul_zero]
      · simp
    have he : blockSection P ν ν' (e P m.leftSeq ⊗ₜ[k] e P m.rightSeq) =
        e P m.leftSeq ⊗ₜ[k] E (n := size ν') P m.rightSeq.1 := blockSection_e m
    rw [he, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h1, h2,
      orderIdem, cornerIdem_mul_E, E_mul_cornerIdem, if_pos hr]
    exact ⟨rfl, rfl⟩

variable {hf : IsIdempotentElem (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ)}
  {hf' : IsIdempotentElem (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S τ)}

/-- The elements from the block into an order are induced along that order of the further
strands. -/
theorem pushHom_firstBlock_bijective
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (τ : Multiset I)) (hnd : (σ₀ ++ τ).Nodup) :
    Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id _) hf (NonUnitalRingHom.id _) hf')
      (Strip (firstBlock P ν ν') hf' (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ τ)))) →+
      Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ τ)))) := by
  obtain ⟨ι, x, y, h, hu⟩ := exists_isLeftFree_firstBlock (P := P) hν hν' hnd
  exact h.pushHom_bijective hu

variable {S₁ : Type (max u v)} [Ring S₁] [Algebra k S₁]
  {π' : SizeAlgebra P (size ν') →ₙ+* S₁} {S₂ : Type (max u v)} [Ring S₂]
  {π : SizeAlgebra P (size (ν + ν')) →ₙ+* S₂}
  {L : Type (max u v)} [AddCommGroup L] [Module k L]
  [Module (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  [SMulCommClass (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ k L]
  [IsScalarTower k (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]

/-- **The module induced from the block and the image of an order of the further strands**, if it
lives on the image, has no higher `Tor` against the strips of the image between orders that begin
with the block. -/
theorem isTorAcyclic_image_firstBlock (hπ' : ∀ (c : k) b, π' (c • b) = c • π' b)
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (σ : Multiset I)) (hperm : σ.Perm τ)
    (hnd : (σ₀ ++ σ).Nodup)
    (hcut : ∀ ρ, σ.Perm ρ → ∀ t, t ∈ orderLists S ρ → HasExactPull π'
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
      (isIdempotentElem_E (P := P) t))
    (hpull : HasExactPull π
      (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ σ)))
      (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ τ)))) :
    letI he' := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)
    letI he := isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ σ))
    letI Y := Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he'
    haveI : IsScalarTower k he'.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ'
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀) (hf₁ := he') hf L Y
    ∀ [Module (he.map π).Cornerᵐᵒᵖ (BalancedTensorProduct hf.Corner (L ⊗[k] Y)
      (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _) he))],
      (∀ (a : he.Corner) (b : (he.map π).Corner), cornerVal b = π (cornerVal a) →
        ∀ m : BalancedTensorProduct hf.Corner (L ⊗[k] Y)
          (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _) he), op b • m = op a • m) →
      IsTorAcyclic (he.map π).Corner (BalancedTensorProduct hf.Corner (L ⊗[k] Y)
          (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _) he))
        (Strip (NonUnitalRingHom.id S₂) (he.map π) (NonUnitalRingHom.id S₂)
          ((isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν'))
            (orderLists S (σ₀ ++ τ))).map π)) := by
  let he' := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)
  have : IsScalarTower k he'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he') :=
    Strip.isScalarTower_right hπ'
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀) (hf₁ := he') hf L
    (Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he')
  intro _ hM
  exact isTorAcyclic_induced_image firstBlock_mul_orderIdem.1 firstBlock_mul_orderIdem.2 hM hpull
    (isTorAcyclic_firstBlock hν hν' hnd fun t ht => (hcut σ (List.Perm.refl σ) t ht).1)
    (isTorAcyclic_firstBlock hν (hν'.trans (Multiset.coe_eq_coe.2 hperm))
      ((List.perm_append_left_iff σ₀).2 hperm |>.nodup_iff.1 hnd) fun t ht =>
        (hcut τ hperm t ht).1)

end FloerLinks.Webster

end
