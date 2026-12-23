/-
A block of strands in front against the strips towards any order that keeps the order inside it.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FirstBlockExchange

/-!
# A block in front against strips towards any order

A module induced from a first block of strands and further strands lives on the image of the
order that begins with the block. Let an order of the red colours restrict to the order of the
block and to some order of the further strands. The diagrams into that order from the
juxtaposition still split by the shuffles into diagrams of the two parts, so the induced module has
no higher `Tor` against the strip of the image towards it: a block may be carried to any place.

## Main results

* `FloerLinks.Webster.isTorAcyclic_firstBlock_order`: against the elements above such an order.
* `FloerLinks.Webster.isTorAcyclic_image_firstBlock_order`: the vanishing for the induced
  module over the image.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

/-- Two sublists of a list without repetition that have the same entries are equal. -/
theorem eq_of_sublist_of_perm {α : Type*} {A B ρ : List α} (hA : A.Sublist ρ) (hB : B.Sublist ρ)
    (hρ : ρ.Nodup) (h : A.Perm B) : A = B := by
  induction ρ generalizing A B with
  | nil => rw [List.sublist_nil.1 hA, List.sublist_nil.1 hB]
  | cons a ρ ih =>
    obtain ⟨ha, hρ⟩ := List.nodup_cons.1 hρ
    cases hA with
    | cons _ hA =>
      cases hB with
      | cons _ hB => exact ih hA hB hρ h
      | cons_cons _ hB => exact absurd (hA.subset (h.mem_iff.2 (by simp))) ha
    | cons_cons _ hA =>
      cases hB with
      | cons _ hB => exact absurd (hB.subset (h.mem_iff.1 (by simp))) ha
      | cons_cons _ hB => rw [ih hA hB hρ h.cons_inv]

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ} {S : Set I} {σ₀ σ τ ρ : List I}

/-- A shuffle into an order that restricts to `σ₀` and `τ` consists of sequences of these. -/
theorem parts_mem_orderLists_of_sublist
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (τ : Multiset I))
    (hρ : ρ.Nodup) (h₀ : σ₀.Sublist ρ) (h₁ : τ.Sublist ρ)
    {s : Seq (ν + ν')} (hs : s.1 ∈ orderLists S ρ) (m : Shuffle ν ν' s) :
    m.leftSeq.1 ∈ orderLists S σ₀ ∧ m.rightSeq.1 ∈ orderLists S τ := by
  rw [mem_orderLists] at hs
  refine ⟨?_, ?_⟩ <;> rw [mem_orderLists]
  · have hsub := (leftPart_sublist m.1 s.1).filter (fun a => decide (a ∈ S))
    rw [hs] at hsub
    refine eq_of_sublist_of_perm hsub h₀ hρ (Multiset.coe_eq_coe.1 ?_)
    rw [← hν, ← m.leftSeq.2, Multiset.filter_coe]
  · have hsub := (rightPart_sublist m.1 s.1).filter (fun a => decide (a ∈ S))
    rw [hs] at hsub
    refine eq_of_sublist_of_perm hsub h₁ hρ (Multiset.coe_eq_coe.1 ?_)
    rw [← hν', ← m.rightSeq.2, Multiset.filter_coe]

variable {L : Type (max u v)} [AddCommGroup L] [Module k L]
  [Module (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  [SMulCommClass (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ k L]
  [IsScalarTower k (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  {hf : IsIdempotentElem (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ)}

section Above

variable {Y : Type (max u v)} [AddCommGroup Y] [Module k Y]
  [Module (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Cornerᵐᵒᵖ Y]
  [SMulCommClass (isIdempotentElem_cornerIdem (P := P) (n := size ν')
    (orderLists S σ)).Cornerᵐᵒᵖ k Y]
  [IsScalarTower k (isIdempotentElem_cornerIdem (P := P) (n := size ν')
    (orderLists S σ)).Cornerᵐᵒᵖ Y]

/-- **Against the elements above an order** that restricts to those of the two parts. -/
theorem isTorAcyclic_firstBlock_order
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (τ : Multiset I))
    (hρ : ρ.Nodup) (h₀ : σ₀.Sublist ρ) (h₁ : τ.Sublist ρ)
    (hY : ∀ t, t ∈ orderLists S τ → IsTorAcyclic
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Corner Y
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (size ν')))
        (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
        (NonUnitalRingHom.id (SizeAlgebra P (size ν'))) (isIdempotentElem_E (P := P) t))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    IsTorAcyclic hf.Corner (L ⊗[k] Y)
      (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S ρ))) := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  exact isTorAcyclic_strip_of_seq ⟨ν + ν', rfl⟩ single_firstBlock_apply fun s =>
    isTorAcyclic_firstBlock_parts (parts_mem_orderLists_of_sublist hν hν' hρ h₀ h₁ s.2) hY

end Above

variable {S₁ : Type (max u v)} [Ring S₁] [Algebra k S₁]
  {π' : SizeAlgebra P (size ν') →ₙ+* S₁} {S₂ : Type (max u v)} [Ring S₂]
  {π : SizeAlgebra P (size (ν + ν')) →ₙ+* S₂}

/-- **The module induced from the block in front**, if it lives on the image, has no higher `Tor`
against the strip of the image towards any order that keeps the order of the block. -/
theorem isTorAcyclic_image_firstBlock_order (hπ' : ∀ (c : k) b, π' (c • b) = c • π' b)
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (σ : Multiset I)) (hnd : (σ₀ ++ σ).Nodup)
    (hperm : σ.Perm τ) (hρ : ρ.Nodup) (h₀ : σ₀.Sublist ρ) (h₁ : τ.Sublist ρ)
    (hcut : ∀ ρ', σ.Perm ρ' → ∀ t, t ∈ orderLists S ρ' → HasExactPull π'
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
      (isIdempotentElem_E (P := P) t))
    (hpull : HasExactPull π
      (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ σ)))
      (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S ρ))) :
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
            (orderLists S ρ)).map π)) := by
  let he' := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)
  have : IsScalarTower k he'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he') :=
    Strip.isScalarTower_right hπ'
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀) (hf₁ := he') hf L
    (Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he')
  intro _ hM
  exact isTorAcyclic_induced_image firstBlock_mul_orderIdem.1 firstBlock_mul_orderIdem.2 hM hpull
    (isTorAcyclic_firstBlock hν hν' hnd fun t ht => (hcut σ (List.Perm.refl σ) t ht).1)
    (isTorAcyclic_firstBlock_order hν (hν'.trans (Multiset.coe_eq_coe.2 hperm)) hρ h₀ h₁
      fun t ht => (hcut τ hperm t ht).1)

end FloerLinks.Webster

end
