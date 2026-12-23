/-
The other strands pass the exchange of a block in front.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedShuffles

/-!
# The strands behind a block in front pass its exchange

Below let a block stand first, then the strands of the left part above and of the other strands
above juxtaposed. Along the word that carries the block past the left part a juxtaposed diagram of
these parts passes upwards, the second part behind the block, up to what is killed. So a
combination over the shuffles behind the block goes to the combination over the rotations by them.

## Main definitions

* `FloerLinks.Webster.RedKLR.tailLift`: diagrams behind the block below.
* `FloerLinks.Webster.RedKLR.exchangeTail`: their images past the left part.

## Main results

* `FloerLinks.Webster.RedKLR.exchange_tailLift_sub_mem`: the passing.
* `FloerLinks.Webster.RedKLR.exchange_shuffleMap_sub_mem`: combinations over shuffles.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' μ : I →₀ ℕ}

variable (P ν ν' μ) in
/-- The diagrams of two parts standing behind the block below. -/
def tailLift : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν + (ν' + μ)) :=
  (weightCast P (add_left_comm ν' ν μ)).toLinearMap ∘ₗ
    (juxtapose P ν' (ν + μ) : KLRAlgebra P ν' ⊗[k] KLRAlgebra P (ν + μ) →ₗ[k]
      KLRAlgebra P (ν' + (ν + μ))) ∘ₗ TensorProduct.mk k _ _ 1 ∘ₗ
    (juxtapose P ν μ : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν + μ))

/-- The diagrams behind the block multiply. -/
theorem tailLift_mul (c c' : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) :
    tailLift P ν ν' μ (c * c') = tailLift P ν ν' μ c * tailLift P ν ν' μ c' := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (c * c'))) = _
  rw [map_mul, ← one_mul (1 : KLRAlgebra P ν'), juxtapose_mul_mul, map_mul]
  rfl

/-- An idempotent behind the block. -/
theorem tailLift_e (a : Canon.KLR.Seq ν) (b : Canon.KLR.Seq μ) :
    tailLift P ν ν' μ (e P a ⊗ₜ e P b) = frontColumn P ν' (a.append b) := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (e P a ⊗ₜ e P b))) = _
  rw [juxtapose_e, ← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [juxtapose_e, weightCast_e]; rfl

variable (P ν ν' μ) in
/-- Where the diagrams behind the block go above. -/
def tailTop : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν + (ν' + μ)) :=
  (juxtapose P ν (ν' + μ) : KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ) →ₗ[k]
      KLRAlgebra P (ν + (ν' + μ))) ∘ₗ
    LinearMap.lTensor (KLRAlgebra P ν) ((juxtapose P ν' μ : KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ
      →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ TensorProduct.mk k _ _ 1)

/-- What goes above, on two diagrams. -/
theorem tailTop_tmul (a : KLRAlgebra P ν) (b : KLRAlgebra P μ) :
    tailTop P ν ν' μ (a ⊗ₜ b) = juxtapose P ν (ν' + μ) (a ⊗ₜ juxtapose P ν' μ (1 ⊗ₜ b)) :=
  rfl

/-- What goes above multiplies. -/
theorem tailTop_mul (c c' : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) :
    tailTop P ν ν' μ (c * c') = tailTop P ν ν' μ c * tailTop P ν ν' μ c' := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b =>
    induction c' using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tailTop_tmul, tailTop_tmul, tailTop_tmul,
        ← one_mul (1 : KLRAlgebra P ν'), juxtapose_mul_mul, juxtapose_mul_mul, one_mul]

variable (P ν ν' μ) in
/-- The word that carries the block past the left part, on the juxtaposed parts. -/
def exchangeWord : KLRAlgebra P (ν + (ν' + μ)) :=
  concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0
    (rotateShuffle ν' (List.replicate (size ν) true ++ List.replicate (size μ) false)))

/-- The targets of the exchange behind the block. -/
theorem shuffleTarget_rotateShuffle {p : ℕ} (hp : p < size ν + size μ) :
    shuffleTarget (rotateShuffle ν' (List.replicate (size ν) true ++ List.replicate (size μ) false))
      (size ν' + p) = if p < size ν then p else size ν' + p := by
  simp only [shuffleTarget, rotateShuffle, List.getElem?_append, List.getElem?_replicate,
    List.length_replicate, List.take_append, List.take_replicate, List.count_append,
    List.count_replicate]
  by_cases h : p < size ν
  · simp [h]
    omega
  · simp [h, show p - size ν < size μ by omega]
    omega

section Killed

variable {J : Submodule k (KLRAlgebra P ν)}
  (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ J)

include hJ in
/-- A dot behind the block passes the exchange. -/
theorem exchangeWord_mul_x_sub_mem {p : ℕ} (hp : p < size ν + size μ)
    (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    exchangeWord P ν ν' μ * x P _ (size ν' + p) * e P (frontSeq t v) -
        x P _ (if p < size ν then p else size ν' + p) * (exchangeWord P ν ν' μ *
          e P (frontSeq t v)) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  obtain ⟨hG, hl, -⟩ := crossingWord_rotateShuffle (P := P) (ν := ν) (ν' := ν') (μ := μ)
    (h := List.replicate (size ν) true ++ List.replicate (size μ) false)
    (by simp [List.count_replicate])
  have hm := shuffleWord_mul_x_sub_mem (P := P) _ hG (size ν' + p) (by
    rw [hG.1, size_add, size_add]; omega)
  rw [shuffleTarget_rotateShuffle hp, hl] at hm
  convert mul_e_mem_killed_of_mem_shuffleSpan hJ (frontSeq_take t v) hm using 1
  rw [exchangeWord]
  noncomm_ring

include hJ in
/-- A crossing inside one of the parts behind the block passes the exchange. -/
theorem exchangeWord_mul_tau_sub_mem {p : ℕ} (hp : p + 1 < size ν + size μ)
    (hne : p + 1 ≠ size ν) (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    exchangeWord P ν ν' μ * tau P _ (size ν' + p) * e P (frontSeq t v) -
        tau P _ (if p < size ν then p else size ν' + p) * (exchangeWord P ν ν' μ *
          e P (frontSeq t v)) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  obtain ⟨hG, hl, -⟩ := crossingWord_rotateShuffle (P := P) (ν := ν) (ν' := ν') (μ := μ)
    (h := List.replicate (size ν) true ++ List.replicate (size μ) false)
    (by simp [List.count_replicate])
  have he : (rotateShuffle ν'
        (List.replicate (size ν) true ++ List.replicate (size μ) false))[size ν' + p]? =
      (rotateShuffle ν'
        (List.replicate (size ν) true ++ List.replicate (size μ) false))[size ν' + p + 1]? := by
    simp only [rotateShuffle, List.getElem?_append, List.getElem?_replicate,
      List.length_replicate]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hm := shuffleWord_mul_tau_sub_mem (P := P) _ hG (size ν' + p) (by
    rw [hG.1, size_add, size_add]; omega) he
  rw [shuffleTarget_rotateShuffle (by omega), hl] at hm
  convert mul_e_mem_killed_of_mem_shuffleSpan hJ (frontSeq_take t v) hm using 1
  rw [exchangeWord]
  noncomm_ring

end Killed

/-- The units of the parts behind the block fix the exchange. -/
theorem tailTop_one_mul_exchangeWord (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    tailTop P ν ν' μ 1 * (exchangeWord P ν ν' μ * e P (frontSeq t v)) =
      exchangeWord P ν ν' μ * e P (frontSeq t v) := by
  have h : tailTop P ν ν' μ (1 : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) =
      juxtapose P ν (ν' + μ) (1 ⊗ₜ juxtapose P ν' μ (1 ⊗ₜ 1)) := rfl
  rw [h, ← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum,
    map_sum, Finset.sum_mul, Finset.sum_eq_single t]
  · rw [exchangeWord, juxtapose_e_mul_rotate (by simp [size_add]) (by simp [List.count_replicate]),
      if_pos rfl]
  · exact fun t' _ ht => by
      rw [exchangeWord, juxtapose_e_mul_rotate (by simp [size_add])
        (by simp [List.count_replicate]), if_neg ht]
  · simp

/-- A shuffle without crossings cuts a list in two. -/
theorem leftPart_rightPart_replicate : ∀ (A B : List I),
    leftPart (List.replicate A.length true ++ List.replicate B.length false) (A ++ B) = A ∧
      rightPart (List.replicate A.length true ++ List.replicate B.length false) (A ++ B) = B
  | [], [] => by simp [leftPart, rightPart]
  | [], i :: B => by
    obtain ⟨e₁, e₂⟩ := leftPart_rightPart_replicate [] B
    simp only [List.length_nil, List.replicate_zero, List.nil_append] at e₁ e₂
    simp [List.replicate_succ, leftPart, rightPart, e₁, e₂]
  | i :: A, B => by
    obtain ⟨e₁, e₂⟩ := leftPart_rightPart_replicate A B
    simp [List.replicate_succ, leftPart, rightPart, e₁, e₂]

/-- Behind the block only juxtaposed sequences are left. -/
theorem tailLift_one_mul_e_of_forall_ne (t : Canon.KLR.Seq ν') {v : Canon.KLR.Seq (ν + μ)}
    (hv : ∀ a b, v ≠ Seq.append (ν := ν) (ν' := μ) a b) :
    tailLift P ν ν' μ 1 * e P (frontSeq t v) = 0 := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1))) * _ = _
  rw [show e P (frontSeq t v) = weightCast P (add_left_comm ν' ν μ)
      (juxtapose P ν' (ν + μ) (e P t ⊗ₜ e P v)) by rw [juxtapose_e, weightCast_e]; rfl,
    ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, juxtapose_one,
    show concatUnit P ν μ * e P v = 0 by
      simp only [concatUnit, Finset.sum_mul]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        e_mul_of_ne P fun e' => hv a b e'.symm]
  simp

/-- The units behind the block fix the exchange below. -/
theorem exchangeWord_mul_tailLift_one (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    exchangeWord P ν ν' μ * tailLift P ν ν' μ 1 * e P (frontSeq t v) =
      exchangeWord P ν ν' μ * e P (frontSeq t v) := by
  set h := List.replicate (size ν) true ++ List.replicate (size μ) false with hh
  have hlen : (rotateShuffle ν' h).length = (frontSeq (ν := ν) t v).1.length := by
    rw [Seq.length_eq, rotateShuffle, List.length_append, List.length_replicate, hh,
      List.length_append, List.length_replicate, List.length_replicate, size_add, size_add]
    omega
  obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P (rotateShuffle ν' h)
    (frontSeq (ν := ν) t v).1 [] (frontSeq t v) hlen rfl
  rw [exchangeWord, mul_assoc, mul_assoc]
  by_cases hv : ∃ a b, v = Seq.append (ν := ν) (ν' := μ) a b
  · obtain ⟨a, b, rfl⟩ := hv
    suffices h1 : tailLift P ν ν' μ 1 * e P (frontSeq t (a.append b)) =
        e P (frontSeq (ν := ν) t (a.append b)) by rw [h1, ← mul_assoc]
    show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1))) * _ = _
    rw [show e P (frontSeq t (a.append b)) = weightCast P (add_left_comm ν' ν μ)
        (juxtapose P ν' (ν + μ) (e P t ⊗ₜ e P (a.append b))) by
      rw [juxtapose_e, weightCast_e]; rfl, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, juxtapose_one, concatUnit_mul_e_append]
  · have hz := tailLift_one_mul_e_of_forall_ne (P := P) t (v := v)
      fun a b e' => hv ⟨a, b, e'⟩
    have h0 : concatUnit P ν (ν' + μ) * (crossingWord P _ (shuffleLetters 0
        (rotateShuffle ν' h)) * e P (frontSeq t v)) = 0 := by
      rw [crossingWord_mul_e, ← mul_assoc, show concatUnit P ν (ν' + μ) * e P _ = 0 from ?_,
        zero_mul]
      simp only [concatUnit, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        e_mul_of_ne P fun e' => hv ?_
      rw [List.length_nil, ← e', List.nil_append, Seq.append_val] at hw
      have hla : a.1 = leftPart (rotateShuffle ν' h) (frontSeq (ν := ν) t v).1 :=
        (List.append_inj hw (by
          rw [a.length_eq, length_leftPart hlen]
          simp [rotateShuffle, hh, List.count_replicate])).1
      rw [rotateShuffle, ← t.length_eq,
        show (frontSeq (ν := ν) t v).1 = t.1 ++ v.1 from rfl,
        (leftPart_rightPart_rotateShuffle t.1 v.1 h).1] at hla
      have hlv : h.length = v.1.length := by simp [hh, v.length_eq, size_add]
      obtain ⟨v₁, v₂, hv12, hl1⟩ : ∃ v₁ v₂, v.1 = v₁ ++ v₂ ∧ v₁.length = size ν :=
        ⟨_, _, (List.take_append_drop (size ν) v.1).symm, by
          rw [List.length_take, v.length_eq, size_add]; omega⟩
      have hl2 : v₂.length = size μ := by
        have := congrArg List.length hv12
        rw [v.length_eq, size_add, List.length_append] at this
        omega
      rw [hh, hv12, ← hl1, ← hl2, (leftPart_rightPart_replicate v₁ v₂).1] at hla
      refine ⟨a, ⟨v₂, ?_⟩, Seq.ext (by rw [Seq.append_val, hla, hv12])⟩
      have h2 := v.2
      rw [hv12, ← Multiset.coe_add, ← hla, a.2, map_add] at h2
      exact add_left_cancel h2
    rw [hz, mul_zero, mul_zero, mul_assoc, ← hh, h0]

/-- The unit behind the block fixes what is behind it. -/
theorem frontLift_one_mul_tailLift (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) :
    frontLift P ν ν' μ 1 * tailLift P ν ν' μ c = tailLift P ν ν' μ c := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ 1)) *
    weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ c)) = _
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  rfl

/-- An idempotent behind the block picks its sequence above the exchange. -/
theorem tailTop_e_mul_exchangeWord (a : Canon.KLR.Seq ν) (b : Canon.KLR.Seq μ)
    (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    tailTop P ν ν' μ (e P a ⊗ₜ e P b) * (exchangeWord P ν ν' μ * e P (frontSeq t v)) =
      if v = a.append b then exchangeWord P ν ν' μ * e P (frontSeq t v) else 0 := by
  by_cases hv : ∃ a' b', v = Seq.append (ν := ν) (ν' := μ) a' b'
  · obtain ⟨a', b', rfl⟩ := hv
    set h := List.replicate (size ν) true ++ List.replicate (size μ) false with hh
    have hlen : (rotateShuffle ν' h).length =
        (frontSeq (ν := ν) t (a'.append b')).1.length := by
      rw [Seq.length_eq, rotateShuffle, List.length_append, List.length_replicate, hh,
        List.length_append, List.length_replicate, List.length_replicate, size_add, size_add]
      omega
    obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P (rotateShuffle ν' h)
      (frontSeq (ν := ν) t (a'.append b')).1 [] (frontSeq t (a'.append b')) hlen rfl
    have hw' : wordSeq (shuffleLetters 0 (rotateShuffle ν' h)) (frontSeq t (a'.append b')) =
        a'.append (t.append b') := Seq.ext (by
      rw [List.length_nil, List.nil_append] at hw
      obtain ⟨e₁, e₂⟩ := leftPart_rightPart_rotateShuffle t.1 (a'.append b').1 h
      obtain ⟨e₃, e₄⟩ := leftPart_rightPart_replicate a'.1 b'.1
      rw [a'.length_eq, b'.length_eq] at e₃ e₄
      rw [hw, show (frontSeq (ν := ν) t (a'.append b')).1 = t.1 ++ (a'.append b').1 from rfl,
        rotateShuffle, ← t.length_eq, e₁, e₂, hh, Seq.append_val, Seq.append_val, Seq.append_val,
        e₃, e₄])
    rw [exchangeWord, ← hh, mul_assoc (concatUnit P ν (ν' + μ)), crossingWord_mul_e, hw',
      ← mul_assoc (concatUnit P ν (ν' + μ)), concatUnit_mul_e_append, tailTop_tmul, ← mul_assoc,
      ← juxtapose_e, ← juxtapose_e, ← juxtapose_mul_mul, ← juxtapose_mul_mul, one_mul]
    by_cases hab : a' = a ∧ b' = b
    · rw [if_pos (by rw [hab.1, hab.2]), hab.1, hab.2, e_mul_self, e_mul_self]
    · rw [if_neg fun e' => hab (Seq.append_injective e')]
      rcases not_and_or.1 hab with h1 | h1
      · rw [e_mul_of_ne P (Ne.symm h1)]; simp
      · rw [e_mul_of_ne P (Ne.symm h1)]; simp
  · rw [if_neg fun e' => hv ⟨a, b, e'⟩, ← exchangeWord_mul_tailLift_one, mul_assoc,
      tailLift_one_mul_e_of_forall_ne t fun a' b' e' => hv ⟨a', b', e'⟩, mul_zero, mul_zero]

/-- **The parts behind the block pass the exchange.** -/
theorem exchange_tailLift_sub_mem (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) : ∀ t v,
    exchangeWord P ν ν' μ * tailLift P ν ν' μ c * e P (frontSeq t v) -
        tailTop P ν ν' μ c * (exchangeWord P ν ν' μ * e P (frontSeq t v)) ∈
      juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  have hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i →
      ∀ r, r * e P u ∈ blockHeaded P ν ν' := fun u i hi hu r => mul_e_mem_blockHeaded u i hi hu r
  set N := exchangeWord P ν ν' μ
  let R : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ → Prop := fun c => ∀ t v,
    N * tailLift P ν ν' μ c * e P (frontSeq t v) -
        tailTop P ν ν' μ c * (N * e P (frontSeq t v)) ∈
      juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P (ν' + μ)))
  have hleft : ∀ c y, y ∈ juxtaposeKilled (blockHeaded P ν ν')
        (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) →
      tailTop P ν ν' μ c * y ∈ juxtaposeKilled (blockHeaded P ν ν')
        (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) :=
    fun c y hy => juxtapose_mul_mem_blockHeaded (ν' := ν') _ hy
  have hadd : ∀ c d, R c → R d → R (c + d) := fun c d hc hd t v => by
    convert add_mem (hc t v) (hd t v) using 1
    simp only [map_add, mul_add, add_mul]
    abel
  have hzero : R 0 := fun t v => by simp
  have hmul : ∀ c d, R c → R d → R (c * d) := fun c d hc hd t v => by
    have hsum : ∑ t', ∑ v', (N * tailLift P ν ν' μ c * e P (frontSeq t' v') -
          tailTop P ν ν' μ c * (N * e P (frontSeq t' v'))) *
            (tailLift P ν ν' μ d * e P (frontSeq t v)) =
        N * tailLift P ν ν' μ (c * d) * e P (frontSeq t v) -
          tailTop P ν ν' μ c * (N * tailLift P ν ν' μ d * e P (frontSeq t v)) := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        ← frontLift_one]
      rw [← mul_assoc (frontLift P ν ν' μ 1), frontLift_one_mul_tailLift,
        ← mul_assoc (tailLift P ν ν' μ c), ← tailLift_mul]
    have h₁ : ∑ t', ∑ v', (N * tailLift P ν ν' μ c * e P (frontSeq t' v') -
          tailTop P ν ν' μ c * (N * e P (frontSeq t' v'))) *
            (tailLift P ν ν' μ d * e P (frontSeq t v)) ∈
        juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) :=
      sum_mem fun t' _ => sum_mem fun v' _ => mul_mem_juxtaposeKilled _ _ (hc t' v') _
    rw [hsum] at h₁
    convert add_mem h₁ (hleft c _ (hd t v)) using 1
    rw [mul_sub, ← mul_assoc (tailTop P ν ν' μ c) (tailTop P ν ν' μ d), ← tailTop_mul]
    abel
  have hsmul : ∀ (a : k) c, R c → R (a • c) := fun a c hc t v => by
    convert Submodule.smul_mem _ a (hc t v) using 1
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
  have hone : R 1 := fun t v => by
    rw [exchangeWord_mul_tailLift_one, tailTop_one_mul_exchangeWord, sub_self]
    exact zero_mem _
  have he : ∀ a b, R (e P a ⊗ₜ e P b) := fun a b t v => by
    rw [tailTop_e_mul_exchangeWord, mul_assoc, tailLift_e, frontColumn, Finset.sum_mul]
    split_ifs with hv
    · subst hv
      rw [Finset.sum_eq_single t, e_mul_self, sub_self]
      · exact zero_mem _
      · exact fun t' _ ht => e_mul_of_ne P fun e' => ht (frontSeq_injective e').1
      · simp
    · rw [Finset.sum_eq_zero fun t' _ => e_mul_of_ne P fun e' =>
        hv (frontSeq_injective e').2.symm, mul_zero, sub_zero]
      exact zero_mem _
  have hgen : ∀ c g g', tailLift P ν ν' μ c = g * tailLift P ν ν' μ 1 →
      tailTop P ν ν' μ c = g' * tailTop P ν ν' μ 1 →
      (∀ t v, N * g * e P (frontSeq t v) - g' * (N * e P (frontSeq t v)) ∈
        juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P (ν' + μ)))) → R c :=
    fun c g g' h₁ h₂ hg t v => by
      rw [h₁, h₂, mul_assoc g', tailTop_one_mul_exchangeWord, ← mul_assoc N, mul_assoc (N * g)]
      by_cases hv : ∃ a b, v = Seq.append (ν := ν) (ν' := μ) a b
      · obtain ⟨a, b, rfl⟩ := hv
        have e₁ : tailLift P ν ν' μ 1 * e P (frontSeq (ν := ν) t (a.append b)) =
            e P (frontSeq t (a.append b)) := by
          show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1))) * _ = _
          rw [show e P (frontSeq (ν := ν) t (a.append b)) = weightCast P (add_left_comm ν' ν μ)
              (juxtapose P ν' (ν + μ) (e P t ⊗ₜ e P (a.append b))) by
            rw [juxtapose_e, weightCast_e]; rfl, ← map_mul, ← map_mul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, juxtapose_one, concatUnit_mul_e_append]
        rw [e₁]
        exact hg t (a.append b)
      · have h0 : N * e P (frontSeq (ν := ν) t v) = 0 := by
          rw [← exchangeWord_mul_tailLift_one, mul_assoc,
            tailLift_one_mul_e_of_forall_ne t fun a b e' => hv ⟨a, b, e'⟩, mul_zero]
        rw [tailLift_one_mul_e_of_forall_ne t fun a b e' => hv ⟨a, b, e'⟩, h0, mul_zero, mul_zero,
          sub_zero]
        exact zero_mem _
  have h2 : R c := by
    have hl : ∀ r : KLRAlgebra P ν, R (r ⊗ₜ 1) := fun r => by
      induction r using Canon.KLR.induction with
      | algebraMap a =>
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
        exact hsmul a _ hone
      | e a =>
        rw [← sum_e (P := P) (ν := μ), TensorProduct.tmul_sum]
        exact Finset.sum_induction _ R hadd hzero fun b _ => he a b
      | x p =>
        rcases le_or_gt (size ν) p with hp | hp
        · rw [x_out P hp, TensorProduct.zero_tmul]; exact hzero
        refine hgen _ (x P _ (size ν' + p)) (x P _ p) ?_ ?_ fun t v => by
          simpa [if_pos hp] using
            exchangeWord_mul_x_sub_mem hJ (show p < size ν + size μ by omega) t v
        · show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (x P ν p ⊗ₜ 1))) =
            _ * weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1)))
          rw [juxtapose_x_one P hp, juxtapose_one, juxtapose_mul_x, map_mul, weightCast_x]
        · rw [tailTop_tmul, ← mul_one (x P ν p), juxtapose_x_mul P hp]
          rfl
      | tau p =>
        rcases le_or_gt (size ν) (p + 1) with hp | hp
        · rw [tau_out P hp, TensorProduct.zero_tmul]; exact hzero
        refine hgen _ (tau P _ (size ν' + p)) (tau P _ p) ?_ ?_ fun t v => by
          simpa [if_pos (show p < size ν by omega)] using exchangeWord_mul_tau_sub_mem hJ
            (show p + 1 < size ν + size μ by omega) (by omega) t v
        · show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (tau P ν p ⊗ₜ 1))) =
            _ * weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1)))
          rw [juxtapose_tau_one P hp, juxtapose_one, juxtapose_mul_tau, map_mul, weightCast_tau]
        · rw [tailTop_tmul, ← mul_one (tau P ν p), juxtapose_tau_mul P hp]
          rfl
      | add p q hp hq => rw [TensorProduct.add_tmul]; exact hadd _ _ hp hq
      | mul p q hp hq => simpa using hmul _ _ hp hq
    have hr : ∀ r : KLRAlgebra P μ, R (1 ⊗ₜ r) := fun r => by
      induction r using Canon.KLR.induction with
      | algebraMap a =>
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
        exact hsmul a _ hone
      | e b =>
        rw [← sum_e (P := P) (ν := ν), TensorProduct.sum_tmul]
        exact Finset.sum_induction _ R hadd hzero fun a _ => he a b
      | x p =>
        rcases le_or_gt (size μ) p with hp | hp
        · rw [x_out P hp, TensorProduct.tmul_zero]; exact hzero
        refine hgen _ (x P _ (size ν' + (size ν + p))) (x P _ (size ν' + (size ν + p))) ?_ ?_
          fun t v => by
          simpa [if_neg (show ¬ size ν + p < size ν by omega)] using
            exchangeWord_mul_x_sub_mem hJ (show size ν + p < size ν + size μ by omega) t v
        · show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ x P μ p))) =
            _ * weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1)))
          rw [juxtapose_one_x, juxtapose_one, juxtapose_mul_x, map_mul, weightCast_x]
        · rw [tailTop_tmul, ← mul_one (x P μ p), juxtapose_mul_x, juxtapose_mul_x,
            Nat.add_left_comm]
          rfl
      | tau p =>
        rcases le_or_gt (size μ) (p + 1) with hp | hp
        · rw [tau_out P hp, TensorProduct.tmul_zero]; exact hzero
        refine hgen _ (tau P _ (size ν' + (size ν + p))) (tau P _ (size ν' + (size ν + p))) ?_ ?_
          fun t v => by
          simpa [if_neg (show ¬ size ν + p < size ν by omega)] using exchangeWord_mul_tau_sub_mem hJ
            (show size ν + p + 1 < size ν + size μ by omega) (by omega) t v
        · show weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ tau P μ p))) =
            _ * weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ juxtapose P ν μ (1 ⊗ₜ 1)))
          rw [juxtapose_one_tau, juxtapose_one, juxtapose_mul_tau, map_mul, weightCast_tau]
        · rw [tailTop_tmul, ← mul_one (tau P μ p), juxtapose_mul_tau, juxtapose_mul_tau,
            Nat.add_left_comm]
          rfl
      | add p q hp hq => rw [TensorProduct.tmul_add]; exact hadd _ _ hp hq
      | mul p q hp hq => simpa using hmul _ _ hp hq
    induction c using TensorProduct.induction_on with
    | zero => exact hzero
    | add p q hp hq => exact hadd p q hp hq
    | tmul p q => simpa using hmul _ _ (hl p) (hr q)
  exact h2

/-- The letters of a shuffle further right are shifted. -/
theorem shuffleLetters_add : ∀ (f : List Bool) (n o : ℕ),
    shuffleLetters (n + o) f = (shuffleLetters o f).map (n + ·)
  | [], _, _ => rfl
  | true :: f, n, o => by
    simpa [shuffleLetters, add_assoc] using shuffleLetters_add f n (o + 1)
  | false :: f, n, o => by
    have hp : ∀ T o, passLetters (n + o) T = (passLetters o T).map (n + ·) := by
      intro T
      induction T with
      | zero => intro o; rfl
      | succ T ih => intro o; simp [passLetters, ← ih (o + 1), add_assoc]
    simp [shuffleLetters, hp, ← shuffleLetters_add f n (o + 1), add_assoc]

variable (P ν ν' μ) in
/-- A diagram of the strands behind the block, carried past the left part. -/
def exchangeTail : KLRAlgebra P (ν + μ) →ₗ[k] KLRAlgebra P (ν + (ν' + μ)) :=
  LinearMap.mulLeft k (exchangeWord P ν ν' μ) ∘ₗ
    (weightCast P (add_left_comm ν' ν μ)).toLinearMap ∘ₗ
    (juxtapose P ν' (ν + μ) : KLRAlgebra P ν' ⊗[k] KLRAlgebra P (ν + μ) →ₗ[k]
      KLRAlgebra P (ν' + (ν + μ))) ∘ₗ TensorProduct.mk k _ _ 1

/-- **A combination over shuffles behind the block becomes one over the rotations.** -/
theorem exchange_shuffleMap_sub_mem (v : Canon.KLR.Seq (ν + μ))
    (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) :
    exchangeTail P ν ν' μ (∑ g, juxtapose P ν μ (c g) *
        (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) -
      ∑ g, tailTop P ν ν' μ (c g) * (concatUnit P ν (ν' + μ) *
        (crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' g.1)) * frontColumn P ν' v)) ∈
      juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  let L : KLRAlgebra P (ν + μ) → KLRAlgebra P (ν + (ν' + μ)) := fun z =>
    weightCast P (add_left_comm ν' ν μ) (juxtapose P ν' (ν + μ) (1 ⊗ₜ z))
  have hLmul : ∀ z z', L (z * z') = L z * L z' := fun z z' => by
    simp only [L]
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hLe : L (e P v) = frontColumn P ν' v := by
    simp only [L]
    rw [← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [juxtapose_e, weightCast_e]; rfl
  have hword : ∀ (l : List ℕ) (z : KLRAlgebra P (ν + μ)), L (crossingWord P (ν + μ) l * z) =
      crossingWord P _ (l.map (size ν' + ·)) * L z := fun l z => by
    induction l with
    | nil => simp [crossingWord]
    | cons p l ih =>
      simp only [crossingWord, List.map_cons, List.prod_cons] at ih ⊢
      rw [mul_assoc, mul_assoc, ← ih]
      simp only [L]
      rw [juxtapose_mul_tau, map_mul, weightCast_tau]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun g _ => ?_
  have hsum : exchangeTail P ν ν' μ (juxtapose P ν μ (c g) *
      (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) =
      exchangeWord P ν ν' μ * tailLift P ν ν' μ (c g) *
        (crossingWord P _ (shuffleLetters (size ν') g.1) * frontColumn P ν' v) := by
    show exchangeWord P ν ν' μ * L _ = exchangeWord P ν ν' μ * L _ * _
    rw [hLmul, hword, hLe, ← shuffleLetters_add g.1 (size ν') 0, Nat.add_zero, mul_assoc]
    rfl
  have htop : tailTop P ν ν' μ (c g) * (concatUnit P ν (ν' + μ) *
      (crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' g.1)) * frontColumn P ν' v)) =
      tailTop P ν ν' μ (c g) * (exchangeWord P ν ν' μ *
        (crossingWord P _ (shuffleLetters (size ν') g.1) * frontColumn P ν' v)) := by
    rw [(crossingWord_rotateShuffle (P := P) (ν' := ν') (μ := μ)
      (count_true_of_shuffle v g)).2.2, exchangeWord]
    simp only [mul_assoc]
  rw [hsum, htop, frontColumn, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine sum_mem fun t _ => ?_
  set w := wordSeq (shuffleLetters (size ν') g.1) (frontSeq (ν := ν) t v)
  have hw : ∃ t' v', w = frontSeq (ν := ν) t' v' := by
    have hl : g.1.length = v.1.length := g.length_eq
    obtain ⟨hws, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P g.1 v.1 t.1
      (frontSeq (ν := ν) t v) hl rfl
    rw [t.length_eq] at hws
    refine ⟨t, ⟨leftPart g.1 v.1 ++ rightPart g.1 v.1, ?_⟩, Seq.ext ?_⟩
    · rw [← Multiset.coe_add]
      exact (congrArg₂ (· + ·) g.leftSeq.2 g.rightSeq.2).trans (map_add _ _ _).symm
    · show w.1 = t.1 ++ (leftPart g.1 v.1 ++ rightPart g.1 v.1)
      rw [hws, List.append_assoc]
  obtain ⟨t', v', hw⟩ := hw
  rw [crossingWord_mul_e, show wordSeq _ _ = w from rfl, hw]
  have h := mul_mem_juxtaposeKilled _ _ (exchange_tailLift_sub_mem (c g) t' v')
    (crossingWord P _ (shuffleLetters (size ν') g.1))
  convert h using 1
  simp only [sub_mul, mul_assoc]

end FloerLinks.Webster.RedKLR

end
