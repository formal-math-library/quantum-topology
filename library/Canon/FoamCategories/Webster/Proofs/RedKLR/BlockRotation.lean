/-
A block of strands moves from the front below to the front of the right part above.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.BlockExchange

/-!
# The block in front below passes the left part above

Below let a block of strands of weight `ν'` stand first, above a part of weight `ν` on the left of
that block and of further strands of weight `μ`. A shuffle either puts a strand of the block first
on the left above, and then it is killed if the left part kills the sequences that begin with a
colour of the block, or its word is the exchange of the block with the left part over the word of
a shuffle of the other strands. Along the latter words a diagram of the block passes to the right
part above, up to what is killed.

## Main results

* `FloerLinks.Webster.RedKLR.juxtapose_mul_crossingWord_mem_killed`: the killed shuffles.
* `FloerLinks.Webster.RedKLR.rotate_x_sub_mem`,
  `FloerLinks.Webster.RedKLR.rotate_tau_sub_mem`: dots and crossings of the block pass.
* `FloerLinks.Webster.RedKLR.rotate_frontLift_sub_mem`: all diagrams of the block pass.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct

variable {I : Type u}

/-- A block going right prepends the word of its exchange. -/
theorem shuffleLetters_replicate_false_append (n : ℕ) (h : List Bool) : ∀ o : ℕ,
    shuffleLetters o (List.replicate n false ++ h) =
      shuffleLetters o (List.replicate n false ++ List.replicate (h.count true) true) ++
        shuffleLetters (o + n) h := by
  induction n with
  | zero =>
    intro o
    have := shuffleLetters_replicate_append_replicate (h.count true) 0 o
    simp only [List.replicate_zero, List.append_nil] at this
    simp [this]
  | succ n ih =>
    intro o
    simp only [List.replicate_succ, List.cons_append, shuffleLetters, ih (o + 1),
      List.count_append, List.count_replicate, List.append_assoc]
    simp [add_assoc, add_comm 1 n]

/-- The length of the word of the exchange of two blocks. -/
theorem length_shuffleLetters_replicate (a b o : ℕ) :
    (shuffleLetters o (List.replicate a false ++ List.replicate b true)).length = a * b := by
  induction a generalizing o with
  | zero =>
    have := shuffleLetters_replicate_append_replicate b 0 o
    simp only [List.replicate_zero, List.append_nil] at this
    simp [this]
  | succ a ih =>
    simp [List.replicate_succ, shuffleLetters, length_passLetters, ih (o + 1),
      List.count_replicate, add_mul, add_comm]

/-- If one of the first strands goes to the left, the first colour on the left is among theirs. -/
theorem exists_mem_take_head?_leftPart : ∀ (n : ℕ) (f : List Bool) (L : List I),
    f.length = L.length → true ∈ f.take n → ∃ i ∈ L.take n, (leftPart f L).head? = some i
  | 0, _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h
  | _ + 1, _ :: _, [], h, _ => by simp at h
  | _ + 1, true :: _, i :: _, _, _ => ⟨i, by simp, by simp [leftPart]⟩
  | n + 1, false :: f, i :: L, hl, h => by
    obtain ⟨j, hj, hj'⟩ := exists_mem_take_head?_leftPart n f L (by simpa using hl)
      (by simpa using h)
    exact ⟨j, by simp [hj], by simpa [leftPart] using hj'⟩

section Rotation

variable {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : Canon.KLRParameters D k}
  {ν ν' μ : I →₀ ℕ} {J : Submodule k (KLRAlgebra P ν)}
  (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ J)
  {s : Canon.KLR.Seq (ν + (ν' + μ))} (hs : ∀ i ∈ s.1.take (size ν'), ν' i ≠ 0)

include hJ hs in
/-- A shuffle that puts a strand of the block on the left above is killed. -/
theorem juxtapose_mul_crossingWord_mem_killed (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ))
    {f : List Bool} (hf : IsBlockShuffle ν (ν' + μ) f) (ht : true ∈ f.take (size ν')) :
    juxtapose P ν (ν' + μ) c * (crossingWord P _ (shuffleLetters 0 f) * e P s) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  classical
  have hlen : f.length = s.1.length := hf.1.trans s.length_eq.symm
  obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P f s.1 [] s hlen rfl
  rw [crossingWord_mul_e, ← juxtapose_mul_concatUnit c, mul_assoc,
    ← mul_assoc (concatUnit P ν (ν' + μ))]
  by_cases h : ∃ u v, wordSeq (shuffleLetters 0 f) s = Seq.append (ν := ν) (ν' := ν' + μ) u v
  · obtain ⟨u, v, huv⟩ := h
    rw [huv, concatUnit_mul_e_append, ← juxtapose_e, ← mul_assoc, ← map_mul]
    refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
    have hu : u.1 = leftPart f s.1 := by
      rw [List.nil_append, List.length_nil, huv, Seq.append_val] at hw
      exact (List.append_inj hw (by rw [u.length_eq, length_leftPart hlen, hf.2])).1
    obtain ⟨i, hi, hi'⟩ := exists_mem_take_head?_leftPart _ f s.1 hlen ht
    have hJu := hJ u i (hs i hi) (by rw [hu]; exact hi')
    clear hw huv hu hi'
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero J).2 (hJu p), TensorProduct.zero_tmul]
  · simp only [not_exists] at h
    have h0 : concatUnit P ν (ν' + μ) * e P (wordSeq (shuffleLetters 0 f) s) = 0 := by
      simp only [concatUnit, Finset.sum_mul]
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
        e_mul_of_ne P fun e' => h u v e'.symm
    rw [h0, zero_mul, mul_zero]
    exact zero_mem _

include hJ hs in
/-- What is shorter than the exchange of the block is killed. -/
theorem mul_e_mem_killed_of_mem_shuffleSpan {y : KLRAlgebra P (ν + (ν' + μ))}
    (hy : y ∈ shuffleSpan P ν (ν' + μ) (size ν' * size ν)) :
    y * e P s ∈ juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
  | mem y hy =>
    obtain ⟨c, f, hf, hl, rfl⟩ := hy
    rw [mul_assoc]
    refine juxtapose_mul_crossingWord_mem_killed hJ hs c hf ?_
    by_contra ht
    have hle : size ν' ≤ f.length := by rw [hf.1, size_add, size_add]; omega
    have hfl : f.take (size ν') = List.replicate (size ν') false := List.eq_replicate_iff.2
      ⟨by simp [hle], fun x hx => by cases x <;> simp_all⟩
    have hc : (f.drop (size ν')).count true = size ν := by
      have h0 : f.count true = (f.take (size ν')).count true + (f.drop (size ν')).count true := by
        rw [← List.count_append, List.take_append_drop]
      rw [hfl, hf.2] at h0
      simpa [List.count_replicate] using h0.symm
    rw [← List.take_append_drop (size ν') f, hfl, shuffleLetters_replicate_false_append,
      List.length_append, length_shuffleLetters_replicate, hc] at hl
    omega

variable (ν') in
/-- The shuffle that carries the block past the left part and shuffles the others by `h`. -/
def rotateShuffle (h : List Bool) : List Bool := List.replicate (size ν') false ++ h

variable {h : List Bool} (hh : h.length = size (ν + μ)) (hT : h.count true = size ν)
include hh hT

omit hh hJ hs in
/-- The word of such a shuffle factors through the exchange of the block. -/
theorem crossingWord_rotateShuffle :
    let G := rotateShuffle ν' (List.replicate (size ν) true ++ List.replicate (size μ) false)
    IsBlockShuffle ν (ν' + μ) G ∧ (shuffleLetters 0 G).length = size ν' * size ν ∧
      crossingWord P (ν + (ν' + μ)) (shuffleLetters 0 (rotateShuffle ν' h)) =
        crossingWord P (ν + (ν' + μ)) (shuffleLetters 0 G) *
          crossingWord P (ν + (ν' + μ)) (shuffleLetters (size ν') h) := by
  have h₁ : shuffleLetters 0 (rotateShuffle ν'
      (List.replicate (size ν) true ++ List.replicate (size μ) false)) =
      shuffleLetters 0 (List.replicate (size ν') false ++ List.replicate (size ν) true) := by
    rw [rotateShuffle, shuffleLetters_replicate_false_append,
      shuffleLetters_replicate_append_replicate, List.append_nil]
    simp [List.count_replicate]
  refine ⟨⟨by simp [rotateShuffle, size_add]; omega, by simp [rotateShuffle, List.count_replicate]⟩,
    by rw [h₁, length_shuffleLetters_replicate], ?_⟩
  rw [h₁, rotateShuffle, shuffleLetters_replicate_false_append, hT, Nat.zero_add]
  simp [crossingWord]

omit hT hJ hs in
/-- The word of the other strands keeps the colours of the block. -/
theorem take_wordSeq_rotate (P : Canon.KLRParameters D k) :
    (wordSeq (shuffleLetters (size ν') h) s).1.take (size ν') = s.1.take (size ν') := by
  have hl : size ν' ≤ s.1.length := by rw [s.length_eq, size_add, size_add]; omega
  have hp : (s.1.take (size ν')).length = size ν' := by
    rw [List.length_take]; exact min_eq_left hl
  obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P h (s.1.drop (size ν'))
    (s.1.take (size ν')) s
    (by simp only [List.length_drop, hh, s.length_eq, size_add]; omega)
    (List.take_append_drop _ _).symm
  rw [hp] at hw
  rw [hw, List.append_assoc]
  exact List.take_left' hp

omit hh hT hJ hs in
/-- The word of the other strands commutes with what is left of it. -/
theorem commute_crossingWord_of_le {g : KLRAlgebra P (ν + (ν' + μ))}
    (hg : ∀ b, size ν' ≤ b → Commute g (tau P (ν + (ν' + μ)) b)) :
    crossingWord P (ν + (ν' + μ)) (shuffleLetters (size ν') h) * g =
      g * crossingWord P (ν + (ν' + μ)) (shuffleLetters (size ν') h) := by
  refine (Commute.list_prod_right _ _ fun y hy => ?_).eq.symm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  exact hg b (mem_shuffleLetters hb).1

include hJ hs in
/-- What passes the exchange of the block passes the rotation. -/
theorem rotate_sub_mem {g g' : KLRAlgebra P (ν + (ν' + μ))}
    (hg : ∀ b, size ν' ≤ b → Commute g (tau P (ν + (ν' + μ)) b))
    (hG : concatUnit P ν (ν' + μ) * crossingWord P (ν + (ν' + μ)) (shuffleLetters 0
        (rotateShuffle ν' (List.replicate (size ν) true ++ List.replicate (size μ) false))) * g -
          g' * (concatUnit P ν (ν' + μ) * crossingWord P (ν + (ν' + μ)) (shuffleLetters 0
            (rotateShuffle ν' (List.replicate (size ν) true ++ List.replicate (size μ) false)))) ∈
      shuffleSpan P ν (ν' + μ) (size ν' * size ν)) :
    concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) * g *
          e P s -
        g' * (concatUnit P ν (ν' + μ) *
          crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) * e P s) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  obtain ⟨-, -, hw⟩ := crossingWord_rotateShuffle (P := P) (ν' := ν') (μ := μ) hT
  set A := crossingWord P (ν + (ν' + μ)) (shuffleLetters 0
    (rotateShuffle ν' (List.replicate (size ν) true ++ List.replicate (size μ) false)))
  set S := crossingWord P (ν + (ν' + μ)) (shuffleLetters (size ν') h)
  have hc : S * g = g * S := commute_crossingWord_of_le hg
  have hse : S * e P s = e P (wordSeq (shuffleLetters (size ν') h) s) * S :=
    crossingWord_mul_e _ _ _
  have h0 := mul_mem_juxtaposeKilled _ _
    (mul_e_mem_killed_of_mem_shuffleSpan hJ
      (s := wordSeq (shuffleLetters (size ν') h) s)
      (fun i hi => hs i (by rw [← take_wordSeq_rotate hh P]; exact hi)) hG) S
  convert h0 using 1
  rw [hw, mul_assoc _ _ S, ← hse]
  simp only [sub_mul, mul_assoc]
  rw [← mul_assoc S g, hc, mul_assoc]

include hJ hs in
/-- A dot of the block passes the rotation to the right part above. -/
theorem rotate_x_sub_mem {a : ℕ} (ha : a < size ν') :
    concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) *
          x P _ a * e P s -
        x P _ (size ν + a) * (concatUnit P ν (ν' + μ) *
          crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) * e P s) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  obtain ⟨hG, hl, -⟩ := crossingWord_rotateShuffle (P := P) (ν' := ν') (μ := μ) hT
  refine rotate_sub_mem hJ hs hh hT
    (fun b hb => (tau_mul_x P (show a ≠ b by omega) (show a ≠ b + 1 by omega)).symm) ?_
  have hm := shuffleWord_mul_x_sub_mem (P := P) _ hG a (by
    rw [hG.1, size_add, size_add]; omega)
  rw [hl] at hm
  convert hm using 3
  simp only [shuffleTarget, rotateShuffle, List.getElem?_append, List.getElem?_replicate,
    List.length_replicate, List.take_append, List.take_replicate, List.count_append,
    List.count_replicate, ha, if_true]
  simp [show min a (size ν') = a by omega, show a - size ν' = 0 by omega]

include hJ hs in
/-- A crossing inside the block passes the rotation to the right part above. -/
theorem rotate_tau_sub_mem {a : ℕ} (ha : a + 1 < size ν') :
    concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) *
          tau P _ a * e P s -
        tau P _ (size ν + a) * (concatUnit P ν (ν' + μ) *
          crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) * e P s) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  obtain ⟨hG, hl, -⟩ := crossingWord_rotateShuffle (P := P) (ν' := ν') (μ := μ) hT
  refine rotate_sub_mem hJ hs hh hT (fun b hb => tau_mul_tau P (show a + 1 < b by omega)) ?_
  have hm := shuffleWord_mul_tau_sub_mem (P := P) _ hG a (by
    rw [hG.1, size_add, size_add]; omega) (by
    simp [rotateShuffle, List.getElem?_append, ha, show a < size ν' by omega])
  rw [hl] at hm
  convert hm using 3
  simp only [shuffleTarget, rotateShuffle, List.getElem?_append, List.getElem?_replicate,
    List.length_replicate, List.take_append, List.take_replicate, List.count_append,
    List.count_replicate, show a < size ν' by omega, if_true]
  simp [show min a (size ν') = a by omega, show a - size ν' = 0 by omega]

end Rotation

section Diagrams

variable {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : Canon.KLRParameters D k}
  {ν ν' μ : I →₀ ℕ} {J : Submodule k (KLRAlgebra P ν)}

variable (P ν ν' μ) in
/-- The diagrams of the block standing first below. -/
def frontLift : KLRAlgebra P ν' →ₗ[k] KLRAlgebra P (ν + (ν' + μ)) :=
  (weightCast P (add_left_comm ν' ν μ)).toLinearMap ∘ₗ
    (juxtapose P ν' (ν + μ) : KLRAlgebra P ν' ⊗[k] KLRAlgebra P (ν + μ) →ₗ[k]
      KLRAlgebra P (ν' + (ν + μ))) ∘ₗ (TensorProduct.mk k _ _).flip 1

/-- The diagrams of the block multiply. -/
theorem frontLift_mul (d d' : KLRAlgebra P ν') :
    frontLift P ν ν' μ (d * d') = frontLift P ν ν' μ d * frontLift P ν ν' μ d' := by
  show weightCast P _ (juxtapose P ν' (ν + μ) ((d * d') ⊗ₜ 1)) = _
  conv_lhs => rw [← one_mul (1 : KLRAlgebra P (ν + μ)), juxtapose_mul_mul, map_mul]
  rfl

/-- A sequence with the block first. -/
def frontSeq (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    Canon.KLR.Seq (ν + (ν' + μ)) :=
  ⟨t.1 ++ v.1, add_left_comm ν' ν μ ▸ (t.append v).2⟩

/-- The first colours of such a sequence are those of the block. -/
theorem frontSeq_take (t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) (i : I)
    (hi : i ∈ (frontSeq t v).1.take (size ν')) : ν' i ≠ 0 := by
  classical
  rw [show (frontSeq t v).1.take (size ν') = t.1 from List.take_left' t.length_eq] at hi
  rw [← Finsupp.mem_support_iff, ← Finsupp.toFinset_toMultiset, Multiset.mem_toFinset, ← t.2]
  exact hi

/-- A sequence with the block first determines both parts. -/
theorem frontSeq_injective {t t' : Canon.KLR.Seq ν'} {v v' : Canon.KLR.Seq (ν + μ)}
    (e : frontSeq t v = frontSeq t' v') : t = t' ∧ v = v' := by
  have e' : t.1 ++ v.1 = t'.1 ++ v'.1 := congrArg (fun s : Canon.KLR.Seq _ => s.1) e
  obtain ⟨e₁, e₂⟩ := List.append_inj e' (t.length_eq.trans t'.length_eq.symm)
  exact ⟨Seq.ext e₁, Seq.ext e₂⟩

/-- An idempotent of the block below, as a sum of those of the whole. -/
theorem frontLift_e (t : Canon.KLR.Seq ν') :
    frontLift P ν ν' μ (e P t) = ∑ v, e P (frontSeq t v) := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (e P t ⊗ₜ 1)) = _
  rw [← sum_e (P := P) (ν := ν + μ), TensorProduct.tmul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [juxtapose_e, weightCast_e]; rfl

/-- The unit of the block below is the sum of the idempotents with the block first. -/
theorem frontLift_one : frontLift P ν ν' μ 1 = ∑ t, ∑ v, e P (frontSeq t v) := by
  rw [← sum_e (P := P) (ν := ν'), map_sum]
  exact Finset.sum_congr rfl fun t _ => frontLift_e t

/-- A dot of the block below. -/
theorem frontLift_x {a : ℕ} (ha : a < size ν') :
    frontLift P ν ν' μ (x P ν' a) = x P _ a * frontLift P ν ν' μ 1 := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (x P ν' a ⊗ₜ 1)) =
    _ * weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ 1))
  rw [juxtapose_x_one P ha, juxtapose_one, map_mul, weightCast_x]

/-- A crossing of the block below. -/
theorem frontLift_tau {a : ℕ} (ha : a + 1 < size ν') :
    frontLift P ν ν' μ (tau P ν' a) = tau P _ a * frontLift P ν ν' μ 1 := by
  show weightCast P _ (juxtapose P ν' (ν + μ) (tau P ν' a ⊗ₜ 1)) =
    _ * weightCast P _ (juxtapose P ν' (ν + μ) (1 ⊗ₜ 1))
  rw [juxtapose_tau_one P ha, juxtapose_one, map_mul, weightCast_tau]

/-- Diagrams of the right part keep what is killed in the left part. -/
theorem juxtapose_one_tmul_mul_mem_killed (z : KLRAlgebra P (ν' + μ))
    {y : KLRAlgebra P (ν + (ν' + μ))}
    (hy : y ∈ juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ)))) :
    juxtapose P ν (ν' + μ) (1 ⊗ₜ z) * y ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul c p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hp
  | mem y hy =>
    obtain ⟨c, r, hc, rfl⟩ := hy
    refine Submodule.subset_span ⟨(1 ⊗ₜ z) * c, r, ?_, by rw [map_mul, mul_assoc]⟩
    have key : TensorProduct.map J.mkQ (⊥ : Submodule k (KLRAlgebra P (ν' + μ))).mkQ ∘ₗ
          LinearMap.mulLeft k ((1 : KLRAlgebra P ν) ⊗ₜ z) =
        TensorProduct.map LinearMap.id (Submodule.mapQ ⊥ ⊥ (LinearMap.mulLeft k z) (by simp)) ∘ₗ
          TensorProduct.map J.mkQ (⊥ : Submodule k (KLRAlgebra P (ν' + μ))).mkQ :=
      TensorProduct.ext' fun p q => by simp [Algebra.TensorProduct.tmul_mul_tmul]; rfl
    simpa [hc] using LinearMap.congr_fun key c

variable (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i →
    ∀ r, r * e P u ∈ J)
  {h : List Bool} (hh : h.length = size (ν + μ)) (hT : h.count true = size ν)

omit hJ hh hT in
/-- Parts of a front sequence under a rotation. -/
theorem leftPart_rightPart_rotateShuffle : ∀ (T v : List I) (h : List Bool),
    leftPart (List.replicate T.length false ++ h) (T ++ v) = leftPart h v ∧
      rightPart (List.replicate T.length false ++ h) (T ++ v) = T ++ rightPart h v
  | [], _, _ => by simp
  | i :: T, v, h => by
    obtain ⟨e₁, e₂⟩ := leftPart_rightPart_rotateShuffle T v h
    simp [List.replicate_succ, leftPart, rightPart, e₁, e₂]

include hh hT in
open scoped Classical in
/-- The idempotents of the block pick the first part on the right above. -/
theorem juxtapose_e_mul_rotate (t' t : Canon.KLR.Seq ν') (v : Canon.KLR.Seq (ν + μ)) :
    juxtapose P ν (ν' + μ) (1 ⊗ₜ juxtapose P ν' μ (e P t' ⊗ₜ 1)) *
        (concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) *
          e P (frontSeq t v)) =
      if t' = t then concatUnit P ν (ν' + μ) *
        crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) * e P (frontSeq t v) else 0 := by
  classical
  have hlen : (rotateShuffle ν' h).length = (frontSeq (ν := ν) t v).1.length := by
    rw [Seq.length_eq, rotateShuffle, List.length_append, List.length_replicate, hh, size_add,
      size_add, size_add]
    omega
  obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P (rotateShuffle ν' h)
    (frontSeq (ν := ν) t v).1 [] (frontSeq t v) hlen rfl
  set w := wordSeq (shuffleLetters 0 (rotateShuffle ν' h)) (frontSeq t v)
  rw [mul_assoc (concatUnit P ν (ν' + μ)), crossingWord_mul_e,
    ← mul_assoc (concatUnit P ν (ν' + μ))]
  by_cases hx : ∃ u x, w = Seq.append (ν := ν) (ν' := ν' + μ) u x
  · obtain ⟨u, x, hux⟩ := hx
    have hlu : u.1.length = (leftPart (rotateShuffle ν' h) (frontSeq (ν := ν) t v).1).length := by
      rw [u.length_eq, length_leftPart hlen, rotateShuffle]
      simp [List.count_replicate, hT]
    have hxv : x.1 = t.1 ++ rightPart h v.1 := by
      rw [List.nil_append, List.length_nil, show wordSeq _ _ = u.append x from hux,
        Seq.append_val] at hw
      rw [(List.append_inj hw hlu).2, rotateShuffle, ← t.length_eq]
      exact (leftPart_rightPart_rotateShuffle t.1 v.1 h).2
    let r : Canon.KLR.Seq μ := ⟨rightPart h v.1, by
      have hx2 := x.2
      rw [hxv, ← Multiset.coe_add, t.2, map_add] at hx2
      exact add_left_cancel hx2⟩
    rw [show wordSeq _ _ = u.append x from hux, concatUnit_mul_e_append, ← juxtapose_e,
      show x = t.append r from Seq.ext hxv,
      ← juxtapose_e]
    split_ifs with ht
    · subst ht
      rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, e_mul_self]
    · rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, e_mul_of_ne P ht]
      simp
  · simp only [not_exists] at hx
    have h0 : concatUnit P ν (ν' + μ) * e P w = 0 := by
      simp only [concatUnit, Finset.sum_mul]
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ =>
        e_mul_of_ne P fun e' => hx u x e'.symm
    rw [show wordSeq _ _ = w from rfl, h0]
    simp

include hJ hh hT in
/-- **A diagram of the block below passes the rotation to the right part above.** -/
theorem rotate_frontLift_sub_mem (d : KLRAlgebra P ν') : ∀ t v,
    concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) *
          frontLift P ν ν' μ d * e P (frontSeq t v) -
        juxtapose P ν (ν' + μ) (1 ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)) *
          (concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h)) *
            e P (frontSeq t v)) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  classical
  set N := concatUnit P ν (ν' + μ) * crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' h))
  let R : KLRAlgebra P ν' → Prop := fun d => ∀ t v,
    N * frontLift P ν ν' μ d * e P (frontSeq t v) -
        juxtapose P ν (ν' + μ) (1 ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)) * (N * e P (frontSeq t v)) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ)))
  have hfront : ∀ t v, frontLift P ν ν' μ 1 * e P (frontSeq (ν := ν) (μ := μ) t v) =
      e P (frontSeq t v) := fun t v => by
    rw [frontLift_one, Finset.sum_mul]
    simp only [Finset.sum_mul]
    rw [Finset.sum_eq_single t, Finset.sum_eq_single v]
    · exact e_mul_self P _
    · exact fun v' _ hv => e_mul_of_ne P fun e' => hv (frontSeq_injective e').2
    · simp
    · exact fun t' _ ht => Finset.sum_eq_zero fun v' _ =>
        e_mul_of_ne P fun e' => ht (frontSeq_injective e').1
    · simp
  have hmul : ∀ d d', R d → R d' → R (d * d') := fun d d' hd hd' t v => by
    set z := juxtapose P ν' μ (d ⊗ₜ (1 : KLRAlgebra P μ))
    have hsum : ∑ t', ∑ v', (N * frontLift P ν ν' μ d * e P (frontSeq t' v') -
          juxtapose P ν (ν' + μ) (1 ⊗ₜ z) * (N * e P (frontSeq t' v'))) *
            (frontLift P ν ν' μ d' * e P (frontSeq t v)) =
        N * frontLift P ν ν' μ (d * d') * e P (frontSeq t v) -
          juxtapose P ν (ν' + μ) (1 ⊗ₜ z) *
            (N * frontLift P ν ν' μ d' * e P (frontSeq t v)) := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        ← frontLift_one]
      rw [← mul_assoc (frontLift P ν ν' μ 1), ← frontLift_mul, one_mul,
        ← mul_assoc (frontLift P ν ν' μ d), ← frontLift_mul]
    have h₁ : ∑ t', ∑ v', (N * frontLift P ν ν' μ d * e P (frontSeq t' v') -
          juxtapose P ν (ν' + μ) (1 ⊗ₜ z) * (N * e P (frontSeq t' v'))) *
            (frontLift P ν ν' μ d' * e P (frontSeq t v)) ∈
        juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) :=
      sum_mem fun t' _ => sum_mem fun v' _ => mul_mem_juxtaposeKilled _ _ (hd t' v') _
    rw [hsum] at h₁
    convert add_mem h₁ (juxtapose_one_tmul_mul_mem_killed z (hd' t v)) using 1
    rw [mul_sub, ← mul_assoc (juxtapose P ν (ν' + μ) (1 ⊗ₜ z)) (juxtapose P ν (ν' + μ) _),
      ← juxtapose_mul_mul, one_mul, ← juxtapose_mul_mul, one_mul]
    abel
  have hadd : ∀ d d', R d → R d' → R (d + d') := fun d d' hd hd' t v => by
    convert add_mem (hd t v) (hd' t v) using 1
    simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, add_mul]
    abel
  have hzero : R 0 := fun t v => by simp
  have he : ∀ t', R (e P t') := fun t' t v => by
    rcases eq_or_ne t' t with rfl | hne
    · have e1 : frontLift P ν ν' μ (e P t') * e P (frontSeq t' v) = e P (frontSeq t' v) := by
        rw [frontLift_e, Finset.sum_mul, Finset.sum_eq_single v]
        · exact e_mul_self P _
        · exact fun v' _ hv => e_mul_of_ne P fun e' => hv (frontSeq_injective e').2
        · simp
      rw [mul_assoc N, e1, juxtapose_e_mul_rotate hh hT, if_pos rfl, sub_self]
      exact zero_mem _
    · have e1 : frontLift P ν ν' μ (e P t') * e P (frontSeq (ν := ν) t v) = 0 := by
        rw [frontLift_e, Finset.sum_mul]
        exact Finset.sum_eq_zero fun v' _ =>
          e_mul_of_ne P fun e' => hne (frontSeq_injective e').1
      rw [mul_assoc N, e1, mul_zero, juxtapose_e_mul_rotate hh hT, if_neg hne, sub_self]
      exact zero_mem _
  have hunit : ∀ t v, juxtapose P ν (ν' + μ) (1 ⊗ₜ juxtapose P ν' μ (1 ⊗ₜ 1)) *
      (N * e P (frontSeq t v)) = N * e P (frontSeq t v) := fun t v => by
    rw [← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum,
      map_sum, Finset.sum_mul, Finset.sum_eq_single t]
    · rw [juxtapose_e_mul_rotate hh hT, if_pos rfl]
    · exact fun t' _ ht => by rw [juxtapose_e_mul_rotate hh hT, if_neg ht]
    · simp
  have hone : R 1 := by
    rw [← sum_e (P := P) (ν := ν')]
    exact Finset.sum_induction _ R hadd hzero fun t' _ => he t'
  have hgen : R d := by
    induction d using Canon.KLR.induction with
    | algebraMap c =>
      intro t v
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← TensorProduct.smul_tmul', map_smul,
        TensorProduct.tmul_smul, map_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        ← smul_sub]
      exact Submodule.smul_mem _ c (hone t v)
    | e t' => exact he t'
    | x a =>
      intro t v
      rcases le_or_gt (size ν') a with ha | ha
      · simp [x_out P ha]
      · have hx := rotate_x_sub_mem hJ (frontSeq_take t v) hh hT ha
        rw [frontLift_x ha, mul_assoc N, mul_assoc _ _ (e P _), hfront, ← mul_assoc]
        convert hx using 2
        rw [← mul_one (x P ν' a), ← one_mul (1 : KLRAlgebra P μ), juxtapose_mul_mul,
          juxtapose_x_one P ha, mul_assoc, concatUnit_mul_juxtapose_tmul, juxtapose_mul_x,
          mul_assoc, hunit]
    | tau a =>
      intro t v
      rcases le_or_gt (size ν') (a + 1) with ha | ha
      · simp [tau_out P ha]
      · have hx := rotate_tau_sub_mem hJ (frontSeq_take t v) hh hT ha
        rw [frontLift_tau ha, mul_assoc N, mul_assoc _ _ (e P _), hfront, ← mul_assoc]
        convert hx using 2
        rw [← mul_one (tau P ν' a), ← one_mul (1 : KLRAlgebra P μ), juxtapose_mul_mul,
          juxtapose_tau_one P ha, mul_assoc, concatUnit_mul_juxtapose_tmul, juxtapose_mul_tau,
          mul_assoc, hunit]
    | add p q hp hq => exact hadd p q hp hq
    | mul p q hp hq => exact hmul p q hp hq
  exact hgen

end Diagrams

end FloerLinks.Webster.RedKLR

end
