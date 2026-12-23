/-
A block of strands at the back against the strips towards any order that keeps the order inside it.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.EndBlock

/-!
# A block at the back against strips towards any order

A block of strands is juxtaposed behind further strands. As for a block in front, the diagrams
from the juxtaposition into an order that restricts to the orders of the two parts split by the
shuffles, so a module induced from the two parts that lives on the image of the juxtaposed order
has no higher `Tor` against the strips of the image towards such an order. The block cannot be
moved to the front by reflection from left to right, which does not keep the cut ideal.

## Main definitions

* `FloerLinks.Webster.lastBlock`: juxtaposition behind all weights of the further strands.

## Main results

* `FloerLinks.Webster.isTorAcyclic_lastBlock_order`: against the elements above such an order.
* `FloerLinks.Webster.isTorAcyclic_image_lastBlock_order`: the vanishing for the induced
  module over the image.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) (ν ν' : I →₀ ℕ)

/-- A diagram of the block and one of the further strands, in the other order. -/
def blockSwap : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν') →+*
    KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν :=
  ((Algebra.TensorProduct.comm k (KLRAlgebra P ν) (KLRAlgebra P ν')).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (KLRAlgebra P ν))
      (Pi.evalAlgHom k (fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1) ⟨ν', rfl⟩))).toRingHom

/-- Juxtaposition of the block behind further strands of every weight, read at one of them. -/
def lastBlock : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν') →ₙ+* SizeAlgebra P (size (ν' + ν)) :=
  (blockJuxtapose P ν' ν).comp (blockSwap P ν ν').toNonUnitalRingHom

/-- A pair of diagrams with the block behind, as one of the block and further strands. -/
def lastSection : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν →ₙ+*
    KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν') :=
  (blockSection P ν ν').comp
    (Algebra.TensorProduct.comm k (KLRAlgebra P ν') (KLRAlgebra P ν)).toRingHom.toNonUnitalRingHom

variable {P ν ν'}

/-- The juxtaposition of a pure tensor. -/
theorem lastBlock_apply_tmul (a : KLRAlgebra P ν) (b : SizeAlgebra P (size ν')) :
    lastBlock P ν ν' (a ⊗ₜ[k] b) = Pi.single ⟨ν' + ν, rfl⟩
      (juxtapose P ν' ν (b ⟨ν', rfl⟩ ⊗ₜ a)) :=
  rfl

/-- The juxtaposition lies in the factor of the sum of the weights. -/
theorem single_lastBlock_apply (c : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν')) :
    Pi.single (M := fun μ : SizeWeight I (size (ν' + ν)) => KLRAlgebra P μ.1) ⟨ν' + ν, rfl⟩
      (lastBlock P ν ν' c ⟨ν' + ν, rfl⟩) = lastBlock P ν ν' c := by
  rw [lastBlock]
  simp only [NonUnitalRingHom.comp_apply, blockJuxtapose_apply, Pi.single_eq_same]

/-- The diagrams from the juxtaposition into a sequence are free on the shuffles. -/
theorem isLeftFree_lastBlock (s : Seq (ν' + ν)) :
    IsLeftFree (lastBlock P ν ν') (E P s.1)
      (fun f : Shuffle ν' ν s => lastSection P ν ν' (e P f.leftSeq ⊗ₜ[k] e P f.rightSeq))
      (fun f : Shuffle ν' ν s => Pi.single ⟨ν' + ν, rfl⟩
        (crossingWord P (ν' + ν) (shuffleLetters 0 f.1) * e P s)) := by
  refine (isLeftFree_blockJuxtapose (P := P) s).comp _ (lastSection P ν ν') (fun c => ?_)
    fun a c => ?_
  · induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul a b =>
      show (Pi.single (M := fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1)
        ⟨ν', rfl⟩ a ⟨ν', rfl⟩) ⊗ₜ[k] b = a ⊗ₜ b
      rw [Pi.single_eq_same]
  · induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul x y =>
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, hp, hq]
      | tmul p q =>
        show (p ⊗ₜ[k] q) * (y ⊗ₜ[k] Pi.single (M := fun μ : SizeWeight I (size ν') =>
            KLRAlgebra P μ.1) ⟨ν', rfl⟩ x) =
          lastSection P ν ν' ((q ⟨ν', rfl⟩ ⊗ₜ[k] p) * (x ⊗ₜ[k] y))
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_single_apply]
        rfl

/-- The piece of a shuffle. -/
theorem lastSection_e {s : Seq (ν' + ν)} (m : Shuffle ν' ν s) :
    lastSection P ν ν' (e P m.leftSeq ⊗ₜ[k] e P m.rightSeq) =
      e P m.rightSeq ⊗ₜ[k] E (n := size ν') P m.leftSeq.1 := by
  show e P m.rightSeq ⊗ₜ[k] Pi.single (M := fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1)
    ⟨ν', rfl⟩ (e P m.leftSeq) = _
  refine congrArg _ (funext fun μ' => ?_)
  by_cases hμ : μ' = ⟨ν', rfl⟩
  · subst hμ
    rw [Pi.single_eq_same]
    exact (E_apply (⟨ν', rfl⟩ : SizeWeight I (size ν')) m.leftSeq).symm
  · rw [Pi.single_eq_of_ne hμ, E_apply_of_ne μ' fun h => hμ (Subtype.ext
      (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp (h.symm.trans m.leftSeq.2)))]

variable {S : Set I} {σ₀ σ τ ρ : List I}

/-- The juxtaposed idempotent lies under that of the whole order. -/
theorem lastBlock_mul_orderIdem :
    lastBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) *
        orderIdem P (size (ν' + ν)) S (σ ++ σ₀) =
      lastBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) ∧
    orderIdem P (size (ν' + ν)) S (σ ++ σ₀) *
        lastBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) =
      lastBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) := by
  let μ : SizeWeight I (size (ν' + ν)) := ⟨ν' + ν, rfl⟩
  have hjux : juxtapose P ν' ν
      (orderIdem P (size ν') S σ ⟨ν', rfl⟩ ⊗ₜ[k] blockOrder P ν S σ₀) =
      ∑ t : Seq ν', ∑ s : Seq ν, if t.1 ∈ orderLists S σ ∧ s.1 ∈ orderLists S σ₀ then
        e P (t.append s) else 0 := by
    show juxtapose P ν' ν ((∑ t : Seq ν', if t.1 ∈ orderLists S σ then e P t else 0) ⊗ₜ[k]
      (∑ s : Seq ν, if s.1 ∈ orderLists S σ₀ then e P s else 0)) = _
    rw [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum (R := k), map_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.1 ∈ orderLists S σ₀ <;> by_cases ht : t.1 ∈ orderLists S σ <;>
      simp [hs, ht]
  have hmem : ∀ (t : Seq ν') (s : Seq ν), t.1 ∈ orderLists S σ → s.1 ∈ orderLists S σ₀ →
      (t.append s).1 ∈ orderLists S (σ ++ σ₀) := fun t s ht hs => by
    rw [mem_orderLists] at hs ht ⊢
    show (t.1 ++ s.1).filter _ = _
    rw [List.filter_append, hs, ht]
  rw [lastBlock_apply_tmul, single_mul_apply, mul_single_apply]
  refine ⟨congrArg (Pi.single (M := fun μ : SizeWeight I (size (ν' + ν)) => KLRAlgebra P μ.1) μ) ?_,
    congrArg (Pi.single (M := fun μ : SizeWeight I (size (ν' + ν)) => KLRAlgebra P μ.1) μ) ?_⟩ <;>
    simp only [hjux, Finset.sum_mul, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  · split_ifs with h
    · show e P (t.append s) * ∑ q : Seq μ.1, _ = _
      rw [Finset.mul_sum, Finset.sum_eq_single (t.append s)]
      · rw [if_pos (hmem t s h.1 h.2), e_mul_self]
      · intro q _ hq
        split_ifs
        · exact e_mul_of_ne P fun h' => hq h'.symm
        · rw [mul_zero]
      · simp
    · rw [zero_mul]
  · split_ifs with h
    · exact (cornerIdem_mul_e (P := P) (n := size (ν' + ν))
        (O := orderLists S (σ ++ σ₀)) μ (t.append s)).trans (if_pos (hmem t s h.1 h.2))
    · rw [mul_zero]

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
theorem isTorAcyclic_lastBlock_order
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
      (Strip (lastBlock P ν ν') hf (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S ρ))) := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  exact isTorAcyclic_strip_of_seq ⟨ν' + ν, rfl⟩ single_lastBlock_apply fun s =>
    isTorAcyclic_blockPieces (isLeftFree_lastBlock s.1) (fun m => ⟨_, _, lastSection_e m,
      (parts_mem_orderLists_of_sublist hν' hν hρ h₁ h₀ s.2 m).symm⟩) hY

end Above

variable {S₁ : Type (max u v)} [Ring S₁] [Algebra k S₁]
  {π' : SizeAlgebra P (size ν') →ₙ+* S₁} {S₂ : Type (max u v)} [Ring S₂]
  {π : SizeAlgebra P (size (ν' + ν)) →ₙ+* S₂}

/-- **The module induced from the block at the back**, if it lives on the image, has no higher
`Tor` against the strip of the image towards any order that keeps the order of the block. -/
theorem isTorAcyclic_image_lastBlock_order (hπ' : ∀ (c : k) b, π' (c • b) = c • π' b)
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (σ : Multiset I)) (hnd : (σ ++ σ₀).Nodup)
    (hperm : σ.Perm τ) (hρ : ρ.Nodup) (h₀ : σ₀.Sublist ρ) (h₁ : τ.Sublist ρ)
    (hcut : ∀ ρ', σ.Perm ρ' → ∀ t, t ∈ orderLists S ρ' → HasExactPull π'
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
      (isIdempotentElem_E (P := P) t))
    (hpull : HasExactPull π
      (isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀)))
      (isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S ρ))) :
    letI he' := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)
    letI he := isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν)) (orderLists S (σ ++ σ₀))
    letI Y := Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he'
    haveI : IsScalarTower k he'.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ'
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀) (hf₁ := he') hf L Y
    ∀ [Module (he.map π).Cornerᵐᵒᵖ (BalancedTensorProduct hf.Corner (L ⊗[k] Y)
      (Strip (lastBlock P ν ν') hf (NonUnitalRingHom.id _) he))],
      (∀ (a : he.Corner) (b : (he.map π).Corner), cornerVal b = π (cornerVal a) →
        ∀ m : BalancedTensorProduct hf.Corner (L ⊗[k] Y)
          (Strip (lastBlock P ν ν') hf (NonUnitalRingHom.id _) he), op b • m = op a • m) →
      IsTorAcyclic (he.map π).Corner (BalancedTensorProduct hf.Corner (L ⊗[k] Y)
          (Strip (lastBlock P ν ν') hf (NonUnitalRingHom.id _) he))
        (Strip (NonUnitalRingHom.id S₂) (he.map π) (NonUnitalRingHom.id S₂)
          ((isIdempotentElem_cornerIdem (P := P) (n := size (ν' + ν))
            (orderLists S ρ)).map π)) := by
  let he' := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)
  have : IsScalarTower k he'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he') :=
    Strip.isScalarTower_right hπ'
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀) (hf₁ := he') hf L
    (Strip (NonUnitalRingHom.id S₁) (he'.map π') π' he')
  intro _ hM
  exact isTorAcyclic_induced_image lastBlock_mul_orderIdem.1 lastBlock_mul_orderIdem.2 hM hpull
    (isTorAcyclic_lastBlock_order hν hν' hnd (List.sublist_append_right σ σ₀)
      (List.sublist_append_left σ σ₀) fun t ht => (hcut σ (List.Perm.refl σ) t ht).1)
    (isTorAcyclic_lastBlock_order hν (hν'.trans (Multiset.coe_eq_coe.2 hperm)) hρ h₀ h₁
      fun t ht => (hcut τ hperm t ht).1)

end FloerLinks.Webster

end
