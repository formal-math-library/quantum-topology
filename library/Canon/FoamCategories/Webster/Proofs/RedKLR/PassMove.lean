import Canon.FoamCategories.Webster.Proofs.RedKLR.PassStrand

/-!
# A block and a strand exchanged by a word

Where only one shuffle is possible, putting the word of a strand of a colour of its own over the
diagrams of a block is bijective modulo what is killed in the block and on the strand. Where the
colours of the block at every shuffle are killed, so is everything.

## Main results

* `FloerLinks.Webster.RedKLR.isMove_passWord`: the strand comes from the left end.
* `FloerLinks.Webster.RedKLR.isMove_passWordBack`: the strand comes from the right end.
* `FloerLinks.Webster.RedKLR.juxtapose_mul_mem_killed_left`: all coefficients are killed.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ ν ν' β : I →₀ ℕ}

/-- A move where everything below both tops is killed. -/
theorem IsMove.of_killed {e₀ e₀' ψ : KLRAlgebra P μ} {X X' : Submodule k (KLRAlgebra P μ)}
    {s : Canon.KLR.Seq μ} (h : ∀ z, e₀ * z * e P s ∈ X) (h' : ∀ z, e₀' * z * e P s ∈ X') :
    IsMove e₀ e₀' ψ X X' s :=
  ⟨fun z => ⟨0, by simpa using h z⟩, fun z _ => h' z⟩

/-- The identity is a move with nothing killed. -/
theorem IsMove.refl (a : KLRAlgebra P μ) (ha : a * a = a) (s : Canon.KLR.Seq μ) :
    IsMove a a a ⊥ ⊥ s :=
  ⟨fun z => ⟨z, by simp [← mul_assoc, ha]⟩,
    fun z h => by simpa [← mul_assoc, ha] using h⟩

section Killed

variable {X : Submodule k (KLRAlgebra P ν)} {Y : Submodule k (KLRAlgebra P ν')}
  {s : Canon.KLR.Seq (ν + ν')}

/-- The coefficients of a diagram below two juxtaposed tops. -/
theorem exists_juxtapose_mul_eq_sum (m : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν')
    (z : KLRAlgebra P (ν + ν')) :
    ∃ C : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      juxtapose P ν ν' m * z * e P s = ∑ f, juxtapose P ν ν'
        (m * C f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
          (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) := by
  obtain ⟨C, hC⟩ := exists_shuffle_sum (P := P) s z
  refine ⟨C, ?_⟩
  calc juxtapose P ν ν' m * z * e P s
      = juxtapose P ν ν' m * (concatUnit P ν ν' * z * e P s) := by
        simp only [← mul_assoc, juxtapose_mul_concatUnit]
    _ = _ := by
        rw [hC, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by simp only [map_mul, mul_assoc]

/-- Where every left coefficient is killed, so is everything. -/
theorem juxtapose_mul_mem_killed_left {a : KLRAlgebra P ν} (b : KLRAlgebra P ν')
    (h : ∀ (f : Shuffle ν ν' s) u, a * u * e P f.leftSeq ∈ X) (z : KLRAlgebra P (ν + ν')) :
    juxtapose P ν ν' (a ⊗ₜ b) * z * e P s ∈ juxtaposeKilled X Y := by
  obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s) (a ⊗ₜ b) z
  rw [hC]
  refine Submodule.sum_mem _ fun f _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
  generalize C f = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [mul_add, add_mul, map_add, hp, hq, add_zero]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.map_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero X).2 (h f u),
      TensorProduct.zero_tmul]

/-- Where every right coefficient is killed, so is everything. -/
theorem juxtapose_mul_mem_killed_right (a : KLRAlgebra P ν) {b : KLRAlgebra P ν'}
    (h : ∀ (f : Shuffle ν ν' s) v, b * v * e P f.rightSeq ∈ Y) (z : KLRAlgebra P (ν + ν')) :
    juxtapose P ν ν' (a ⊗ₜ b) * z * e P s ∈ juxtaposeKilled X Y := by
  obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s) (a ⊗ₜ b) z
  rw [hC]
  refine Submodule.sum_mem _ fun f _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
  generalize C f = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [mul_add, add_mul, map_add, hp, hq, add_zero]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.map_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero Y).2 (h f v),
      TensorProduct.tmul_zero]

end Killed

section Scalar

variable {J : Submodule k (KLRAlgebra P ν)} {Y : Submodule k (KLRAlgebra P ν')}

/-- The exchange of the factors exchanges what is killed. -/
theorem map_mkQ_comm_eq_zero {C : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'}
    (h : TensorProduct.map J.mkQ Y.mkQ C = 0) :
    TensorProduct.map Y.mkQ J.mkQ (TensorProduct.comm k _ _ C) = 0 := by
  rw [TensorProduct.map_comm, h, map_zero]

end Scalar

section Word

variable {c : I}

/-- What is killed below the strand and the block, transported. -/
def besideKilled (c : I) (J : Submodule k (KLRAlgebra P β))
    (Y : Submodule k (KLRAlgebra P (Finsupp.single c 1))) :
    Submodule k (KLRAlgebra P (β + Finsupp.single c 1)) :=
  (juxtaposeKilled Y J).map (weightCast P (single_add_comm c β)).toLinearMap

variable {J : Submodule k (KLRAlgebra P β)} {Y : Submodule k (KLRAlgebra P (Finsupp.single c 1))}

/-- It is stable on the right. -/
theorem mul_mem_besideKilled {y : KLRAlgebra P (β + Finsupp.single c 1)}
    (h : y ∈ besideKilled c J Y) (r : KLRAlgebra P (β + Finsupp.single c 1)) :
    y * r ∈ besideKilled c J Y := by
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨y * (weightCast P (single_add_comm c β)).symm r, mul_mem_juxtaposeKilled _ _ hy _, ?_⟩
  simp

variable (hc : β c = 0)

include hc

/-- The word takes what is killed beside the strand to what is killed before it. -/
theorem passWord_mul_mem {y : KLRAlgebra P (β + Finsupp.single c 1)}
    (h : y ∈ besideKilled c J Y) : passWord P β c * y ∈ juxtaposeKilled J Y := by
  obtain ⟨y, hy, rfl⟩ := h
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨C, r, hC, rfl⟩ := hy
    simp only [AlgEquiv.toLinearMap_apply, map_mul]
    rw [← mul_assoc, ← juxtapose_comm_mul_passWord hc, mul_assoc]
    exact Submodule.subset_span ⟨_, _, map_mkQ_comm_eq_zero hC, rfl⟩
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | smul a p _ hp => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ a hp

/-- The word back takes what is killed before the strand to what is killed beside it. -/
theorem passWordBack_mul_mem {y : KLRAlgebra P (β + Finsupp.single c 1)}
    (h : y ∈ juxtaposeKilled J Y) : passWordBack P β c * y ∈ besideKilled c J Y := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨C, r, hC, rfl⟩ := hy
    rw [← mul_assoc, show C = TensorProduct.comm k _ _ ((TensorProduct.comm k _ _).symm C) from
      ((TensorProduct.comm k _ _).apply_symm_apply C).symm,
      ← weightCast_juxtapose_mul_passWordBack hc, mul_assoc]
    refine mul_mem_besideKilled ⟨_, Submodule.subset_span ⟨_, 1, ?_, (mul_one _).symm⟩, rfl⟩ _
    exact map_mkQ_comm_eq_zero hC
  | zero => simp
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul a p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hp

variable (hJ : ∀ x ∈ J, ∀ r, x * r ∈ J) (hYmul : ∀ y ∈ Y, ∀ r, y * r ∈ Y)
  (hY : ∀ d, ∃ a : k, d - a • 1 ∈ Y)
  {b : KLRAlgebra P β} (t : Canon.KLR.Seq β) {s : Canon.KLR.Seq (β + Finsupp.single c 1)}

open scoped Classical in
include hJ hYmul hY in
/-- **The word is a move above the strand at the left end.** -/
theorem isMove_passWord (hs : s.1 = c :: t.1) :
    IsMove (juxtapose P β (Finsupp.single c 1) (b ⊗ₜ 1)) (besideStrand c b) (passWord P β c)
      (juxtaposeKilled J Y) (besideKilled c J Y) s := by
  have hsB : besideStrand c (e P t) = e P s := by
    rw [besideStrand_e]
    exact congrArg _ (Seq.ext hs.symm)
  have huniq : ∀ f : Shuffle β (Finsupp.single c 1) s,
      f.1 = false :: List.replicate (size β) true := fun f => by
    have hlen := f.length_eq
    have hcount := f.count_true
    have hleft := f.leftSeq.2
    rcases hf : f.1 with _ | ⟨_ | _, g⟩
    · rw [hf, hs] at hlen; simp at hlen
    · rw [hf] at hlen hcount
      rw [hs] at hlen
      simp only [List.length_cons, Nat.succ.injEq, t.length_eq] at hlen
      rw [List.count_cons_of_ne (by simp)] at hcount
      rw [List.eq_replicate_iff.2 ⟨hlen, fun x hx => (List.count_eq_length.1
        (hcount.trans hlen.symm) x hx).symm⟩]
    · refine absurd ?_ (notMem_of_eq_zero hc f.leftSeq)
      show c ∈ leftPart f.1 s.1
      rw [hf, hs, leftPart]
      exact List.mem_cons_self ..
  have hseq : ∀ f : Shuffle β (Finsupp.single c 1) s,
      f.leftSeq = t ∧ f.rightSeq = Seq.const c 1 := fun f => by
    refine ⟨Seq.ext ?_, Seq.eq_const _⟩
    show leftPart f.1 s.1 = t.1
    rw [huniq f, hs, leftPart, ← t.length_eq]
    generalize t.1 = L
    induction L with
    | nil => rfl
    | cons i L ih => simp [List.replicate_succ, leftPart, ih]
  have hword : ∀ f : Shuffle β (Finsupp.single c 1) s,
      crossingWord P _ (shuffleLetters 0 f.1) * e P s = passWord P β c * e P s := fun f => by
    rw [huniq f, passWord, mul_assoc, ← hsB, ← besideStrand_mul, one_mul, shuffleLetters,
      List.count_replicate_self]
    have h := shuffleLetters_replicate_append_replicate (size β) 0 1
    rw [List.replicate_zero, List.append_nil] at h
    rw [h, List.append_nil]
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s) (b ⊗ₜ 1) z
    have hu : ∀ f, ∃ u, TensorProduct.map J.mkQ Y.mkQ
        (b ⊗ₜ 1 * C f * e P t ⊗ₜ e P (Seq.const c 1)) =
          TensorProduct.map J.mkQ Y.mkQ ((b * u * e P t) ⊗ₜ 1) := fun f => by
      generalize C f = d
      induction d using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add p q hp hq =>
        obtain ⟨u, hu⟩ := hp
        obtain ⟨v, hv⟩ := hq
        exact ⟨u + v, by simp only [mul_add, add_mul, map_add, hu, hv, TensorProduct.add_tmul]⟩
      | tmul u d =>
        obtain ⟨a, ha⟩ := hY d
        refine ⟨a • u, ?_⟩
        have h := (Submodule.Quotient.eq Y).2 ha
        simp only [Algebra.TensorProduct.tmul_mul_tmul, e_const, one_mul, mul_one,
          TensorProduct.map_tmul, Submodule.mkQ_apply, h, Submodule.Quotient.mk_smul,
          TensorProduct.tmul_smul, mul_smul_comm, smul_mul_assoc, ← TensorProduct.smul_tmul',
          map_smul]
    choose u hu using hu
    refine ⟨∑ f, besideStrand c (u f * e P t), ?_⟩
    rw [hC, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun f _ => ?_
    rw [(hseq f).1, (hseq f).2, hword f, ← besideStrand_mul,
      ← mul_assoc (passWord P β c) _ (e P s),
      ← juxtapose_mul_passWord hc, mul_assoc (juxtapose P β _ ((b * _) ⊗ₜ 1)), ← sub_mul,
      ← map_sub]
    exact Submodule.subset_span ⟨_, _, by rw [map_sub, hu f, ← mul_assoc, sub_self], rfl⟩
  · obtain ⟨z₀, rfl⟩ := (weightCast P (single_add_comm c β)).surjective z
    let s₀ : Canon.KLR.Seq (Finsupp.single c 1 + β) := ⟨s.1, (single_add_comm c β).symm ▸ s.2⟩
    have hs₀ : e P s = weightCast P (single_add_comm c β) (e P s₀) := by rw [weightCast_e]
    obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s₀) (1 ⊗ₜ b) z₀
    have huniq' : ∀ f : Shuffle (Finsupp.single c 1) β s₀,
        f.1 = true :: List.replicate (size β) false ∧ f.leftSeq = Seq.const c 1 ∧
          f.rightSeq = t := fun f => by
      have hlen : f.1.length = (c :: t.1).length := f.length_eq.trans (congrArg List.length hs)
      have hcount := f.count_true
      have hl : leftPart f.1 (c :: t.1) = [c] := by
        rw [← hs, ← List.replicate_one, ← Seq.const_val, ← Seq.eq_const f.leftSeq]
        rfl
      rw [size_single] at hcount
      rcases hf : f.1 with _ | ⟨_ | _, g⟩
      · rw [hf] at hlen; simp at hlen
      · exfalso
        rw [hf] at hlen
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine notMem_of_eq_zero hc t ((perm_leftPart_append_rightPart hlen).subset ?_)
        rw [hf, leftPart] at hl
        simp [hl]
      · rw [hf] at hlen hcount
        simp only [List.length_cons, Nat.succ.injEq, t.length_eq] at hlen
        rw [List.count_cons_self, Nat.succ_inj] at hcount
        have hg : g = List.replicate (size β) false :=
          List.eq_replicate_iff.2 ⟨hlen, fun x hx => by
            rcases x with _ | _
            · rfl
            · exact absurd hx (List.count_eq_zero.1 hcount)⟩
        refine ⟨by rw [hg], Seq.eq_const _, Seq.ext ?_⟩
        show rightPart f.1 s.1 = t.1
        rw [hf, hs, rightPart, hg, ← t.length_eq]
        generalize t.1 = L
        induction L with
        | nil => rfl
        | cons i L ih => simp [List.replicate_succ, rightPart, ih]
    have hword' : ∀ f : Shuffle (Finsupp.single c 1) β s₀,
        crossingWord P (Finsupp.single c 1 + β) (shuffleLetters 0 f.1) = 1 := fun f => by
      rw [(huniq' f).1, show true :: List.replicate (size β) false =
        List.replicate 1 true ++ List.replicate (size β) false from rfl,
        shuffleLetters_replicate_append_replicate]
      rfl
    have hz' : besideStrand c b * weightCast P (single_add_comm c β) z₀ * e P s =
        ∑ f, weightCast P (single_add_comm c β) (juxtapose P (Finsupp.single c 1) β
          (1 ⊗ₜ b * C f * e P (Seq.const c 1) ⊗ₜ e P t)) * e P s := by
      rw [hs₀, besideStrand, ← map_mul, ← map_mul, hC, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hword' f, one_mul, map_mul, (huniq' f).2.1, (huniq' f).2.2]
    rw [hz'] at hz ⊢
    set S := ∑ f, (1 ⊗ₜ b * C f * e P (Seq.const c 1) ⊗ₜ e P t) with hS
    have hsum : (∑ f, weightCast P (single_add_comm c β) (juxtapose P (Finsupp.single c 1) β
        (1 ⊗ₜ b * C f * e P (Seq.const c 1) ⊗ₜ e P t)) * e P s) =
        weightCast P (single_add_comm c β) (juxtapose P (Finsupp.single c 1) β S) * e P s := by
      rw [hS, map_sum, map_sum, Finset.sum_mul]
    rw [hsum] at hz ⊢
    refine mul_mem_besideKilled ⟨_, Submodule.subset_span ⟨S, 1, ?_, (mul_one _).symm⟩, rfl⟩ _
    have hSt : TensorProduct.comm k _ _ S * e P t ⊗ₜ e P (Seq.const c 1) =
        TensorProduct.comm k _ _ S := by
      rw [hS, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      generalize C f = d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
      | tmul u d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul, mul_assoc,
          e_mul_self]
    rw [← mul_assoc, ← juxtapose_comm_mul_passWord hc, mul_assoc] at hz
    let f₀ : Shuffle β (Finsupp.single c 1) s := ⟨false :: List.replicate (size β) true, by
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, List.length_replicate, ← Seq.length_eq s, hs, List.length_cons,
          t.length_eq]
      · rw [hs, leftPart, ← t.length_eq]
        refine Eq.trans (congrArg _ ?_) t.2
        generalize t.1 = L
        induction L with
        | nil => rfl
        | cons i L ih => simp [List.replicate_succ, leftPart, ih]⟩
    have h0 := map_mkQ_eq_zero_of_mem (X := J) (Y := Y) s hJ hYmul
      (fun _ => TensorProduct.comm k _ _ S) (by
        rw [Finset.sum_eq_single f₀ (fun g _ hg => absurd (Subtype.ext (huniq g)) hg) (by simp),
          (hseq f₀).1, (hseq f₀).2, hSt, hword f₀]
        exact hz) f₀
    rw [(hseq f₀).1, (hseq f₀).2, hSt] at h0
    simpa using map_mkQ_comm_eq_zero h0

omit hc in
/-- The word back on a colour sequence. -/
theorem passWordBack_mul_e (hs : s.1 = t.1 ++ [c]) :
    passWordBack P β c * e P s =
      crossingWord P _ (passLetters 0 (size β)).reverse * e P s := by
  let s' : Canon.KLR.Seq (β + Finsupp.single c 1) := ⟨c :: t.1,
    (Multiset.coe_eq_coe.2 (List.perm_append_singleton c t.1).symm).trans (hs ▸ s.2)⟩
  have hrev : ∀ (μ : I →₀ ℕ) (w : List ℕ), MulOpposite.unop
      (reflection P μ (crossingWord P μ w)) = crossingWord P μ w.reverse := by
    intro μ w
    induction w with
    | nil => simp [crossingWord]
    | cons a w ih =>
      rw [crossingWord_cons, map_mul, MulOpposite.unop_mul, ih, reflection_tau,
        MulOpposite.unop_op, List.reverse_cons, crossingWord_append]
      simp [crossingWord]
  have hW : crossingWord P (β + Finsupp.single c 1) (passLetters 0 (size β)) * e P s' =
      e P s * crossingWord P (β + Finsupp.single c 1) (passLetters 0 (size β)) := by
    rw [crossingWord_mul_e]
    congr 2
    refine Seq.ext ?_
    rw [wordSeq_passLetters_val s' rfl t.length_eq.ge, hs,
      List.take_of_length_le t.length_eq.le, List.drop_of_length_le t.length_eq.le]
  have hR : crossingWord P (β + Finsupp.single c 1) (passLetters 0 (size β)).reverse * e P s =
      e P s' * crossingWord P (β + Finsupp.single c 1) (passLetters 0 (size β)).reverse := by
    have h := congrArg (fun r => MulOpposite.unop (reflection P _ r)) hW
    simpa [hrev] using h.symm
  have hU : MulOpposite.unop (reflection P _ (besideStrand c (1 : KLRAlgebra P β))) * e P s' =
      e P s' := by
    have hB : besideStrand c (e P t) = e P s' := besideStrand_e t
    have h : e P s' * besideStrand c (1 : KLRAlgebra P β) = e P s' := by
      rw [← hB, ← besideStrand_mul, mul_one]
    have h' := congrArg (fun r => MulOpposite.unop (reflection P _ r)) h
    simpa using h'
  rw [passWordBack, passWord, map_mul, MulOpposite.unop_mul, hrev, mul_assoc, hR, ← mul_assoc,
    hU]

open scoped Classical in
include hJ hYmul hY in
/-- **The word back is a move above the strand at the right end.** -/
theorem isMove_passWordBack (hs : s.1 = t.1 ++ [c]) :
    IsMove (besideStrand c b) (juxtapose P β (Finsupp.single c 1) (b ⊗ₜ 1)) (passWordBack P β c)
      (besideKilled c J Y) (juxtaposeKilled J Y) s := by
  have hsJ : juxtapose P β (Finsupp.single c 1) (e P t ⊗ₜ 1) = e P s := by
    rw [← e_const P, juxtapose_e]
    exact congrArg _ (Seq.ext (by rw [hs, Seq.append_val, Seq.const_val, List.replicate_one]))
  let s₀ : Canon.KLR.Seq (Finsupp.single c 1 + β) := ⟨s.1, (single_add_comm c β).symm ▸ s.2⟩
  have hs₀ : e P s = weightCast P (single_add_comm c β) (e P s₀) := by rw [weightCast_e]
  have huniq : ∀ f : Shuffle (Finsupp.single c 1) β s₀,
      f.1 = List.replicate (size β) false ++ [true] := fun f => by
    have hlen : f.1.length = (t.1 ++ [c]).length := f.length_eq.trans (congrArg List.length hs)
    have hl : leftPart f.1 (t.1 ++ [c]) = [c] := by
      rw [← hs, ← List.replicate_one, ← Seq.const_val, ← Seq.eq_const f.leftSeq]
      rfl
    rw [List.length_append, List.length_singleton] at hlen
    have hnot := notMem_of_eq_zero hc t
    rw [← t.length_eq]
    generalize f.1 = g at hlen hl
    generalize t.1 = L at hlen hl hnot
    induction L generalizing g with
    | nil =>
      rcases g with _ | ⟨b, _ | _⟩ <;> simp at hlen
      cases b
      · simp [leftPart] at hl
      · rfl
    | cons i L ih =>
      rcases g with _ | ⟨b, g⟩
      · simp at hlen
      · simp only [List.mem_cons, not_or] at hnot
        cases b
        · simp only [List.cons_append, leftPart] at hl
          rw [List.length_cons, List.replicate_succ, List.cons_append,
            ih g (by simpa using hlen) hl hnot.2]
        · simp only [List.cons_append, leftPart, List.cons.injEq] at hl
          exact absurd hl.1.symm hnot.1
  have hseq : ∀ f : Shuffle (Finsupp.single c 1) β s₀,
      f.leftSeq = Seq.const c 1 ∧ f.rightSeq = t := fun f => by
    refine ⟨Seq.eq_const _, Seq.ext ?_⟩
    show rightPart f.1 s.1 = t.1
    rw [huniq f, hs, ← t.length_eq]
    generalize t.1 = L
    induction L with
    | nil => rfl
    | cons i L ih => simp [List.replicate_succ, rightPart, ih]
  have hletters : ∀ (n o : ℕ), shuffleLetters o (List.replicate n false ++ [true]) =
      (passLetters o n).reverse := fun n => by
    induction n with
    | zero => intro o; rfl
    | succ n ih =>
      intro o
      rw [List.replicate_succ, List.cons_append, shuffleLetters, ih (o + 1), List.count_append,
        List.count_replicate, passLetters, List.reverse_append]
      simp [passLetters]
  have hword : ∀ f : Shuffle (Finsupp.single c 1) β s₀,
      weightCast P (single_add_comm c β)
        (crossingWord P _ (shuffleLetters 0 f.1) * e P s₀) = passWordBack P β c * e P s :=
    fun f => by
    rw [huniq f, hletters, map_mul, ← hs₀, passWordBack_mul_e t hs]
    congr 1
    generalize (passLetters 0 (size β)).reverse = w
    induction w with
    | nil => simp [crossingWord]
    | cons a w ih => rw [crossingWord_cons, crossingWord_cons, map_mul, ih, weightCast_tau]
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨z₀, rfl⟩ := (weightCast P (single_add_comm c β)).surjective z
    obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s₀) (1 ⊗ₜ b) z₀
    have hu : ∀ f, ∃ u, TensorProduct.map Y.mkQ J.mkQ
        (1 ⊗ₜ b * C f * e P (Seq.const c 1) ⊗ₜ e P t) =
          TensorProduct.map Y.mkQ J.mkQ (1 ⊗ₜ (b * u * e P t)) := fun f => by
      generalize C f = d
      induction d using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add p q hp hq =>
        obtain ⟨u, hu⟩ := hp
        obtain ⟨v, hv⟩ := hq
        exact ⟨u + v, by simp only [mul_add, add_mul, map_add, hu, hv, TensorProduct.tmul_add]⟩
      | tmul d u =>
        obtain ⟨a, ha⟩ := hY d
        refine ⟨a • u, ?_⟩
        have h := (Submodule.Quotient.eq Y).2 ha
        simp only [Algebra.TensorProduct.tmul_mul_tmul, e_const, one_mul, mul_one,
          TensorProduct.map_tmul, Submodule.mkQ_apply, h, Submodule.Quotient.mk_smul,
          TensorProduct.tmul_smul, mul_smul_comm, smul_mul_assoc, ← TensorProduct.smul_tmul',
          map_smul]
    choose u hu using hu
    refine ⟨∑ f, juxtapose P β (Finsupp.single c 1) ((u f * e P t) ⊗ₜ 1), ?_⟩
    rw [hs₀, besideStrand, ← map_mul, ← map_mul, hC, map_sum, ← hs₀, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun f _ => ?_
    have hb := weightCast_juxtapose_mul_passWordBack (P := P) hc
      ((1 : KLRAlgebra P (Finsupp.single c 1)) ⊗ₜ[k] (b * u f * e P t))
    rw [TensorProduct.comm_tmul] at hb
    rw [map_mul, hword f, (hseq f).1, (hseq f).2, ← map_mul (juxtapose P β _),
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← mul_assoc b, ← mul_assoc (passWordBack P β c),
      ← hb, mul_assoc (weightCast P _ (juxtapose P _ β (1 ⊗ₜ (b * u f * e P t)))), ← sub_mul,
      ← map_sub, ← map_sub]
    exact mul_mem_besideKilled ⟨_, Submodule.subset_span
      ⟨_, 1, by rw [map_sub, hu f, sub_self], (mul_one _).symm⟩, rfl⟩ _
  · have huniq' : ∀ f : Shuffle β (Finsupp.single c 1) s,
        f.1 = List.replicate (size β) true ++ [false] ∧ f.leftSeq = t ∧
          f.rightSeq = Seq.const c 1 := fun f => by
      have hlen : f.1.length = (t.1 ++ [c]).length := f.length_eq.trans (congrArg List.length hs)
      have hr : rightPart f.1 (t.1 ++ [c]) = [c] := by
        rw [← hs, ← List.replicate_one, ← Seq.const_val, ← Seq.eq_const f.rightSeq]
        rfl
      rw [List.length_append, List.length_singleton] at hlen
      have hnot := notMem_of_eq_zero hc t
      have hg : f.1 = List.replicate t.1.length true ++ [false] := by
        generalize f.1 = g at hlen hr
        generalize t.1 = L at hlen hr hnot
        induction L generalizing g with
        | nil =>
          rcases g with _ | ⟨b, _ | _⟩ <;> simp at hlen
          cases b
          · rfl
          · simp [rightPart] at hr
        | cons i L ih =>
          rcases g with _ | ⟨b, g⟩
          · simp at hlen
          · simp only [List.mem_cons, not_or] at hnot
            cases b
            · simp only [List.cons_append, rightPart, List.cons.injEq] at hr
              exact absurd hr.1.symm hnot.1
            · simp only [List.cons_append, rightPart] at hr
              rw [List.length_cons, List.replicate_succ, List.cons_append,
                ih g (by simpa using hlen) hr hnot.2]
      refine ⟨by rw [hg, t.length_eq], Seq.ext ?_, Seq.eq_const _⟩
      show leftPart f.1 s.1 = t.1
      rw [hg, hs]
      generalize t.1 = L
      induction L with
      | nil => rfl
      | cons i L ih => simp [List.replicate_succ, leftPart, ih]
    obtain ⟨C, hC⟩ := exists_juxtapose_mul_eq_sum (s := s) (b ⊗ₜ 1) z
    have hsum : juxtapose P β (Finsupp.single c 1) (b ⊗ₜ 1) * z * e P s =
        juxtapose P β (Finsupp.single c 1)
          (∑ f, b ⊗ₜ 1 * C f * e P t ⊗ₜ e P (Seq.const c 1)) * e P s := by
      rw [hC, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [(huniq' f).1, show [false] = List.replicate 1 false from rfl,
        shuffleLetters_replicate_append_replicate, (huniq' f).2.1, (huniq' f).2.2]
      simp [crossingWord]
    rw [hsum] at hz ⊢
    set S := ∑ f, b ⊗ₜ 1 * C f * e P t ⊗ₜ e P (Seq.const c 1) with hS
    refine mul_mem_juxtaposeKilled _ _ (Submodule.subset_span ⟨S, 1, ?_, (mul_one _).symm⟩) _
    have hb := weightCast_juxtapose_mul_passWordBack (P := P) hc
      ((TensorProduct.comm k _ _).symm S)
    rw [LinearEquiv.apply_symm_apply] at hb
    rw [← mul_assoc, ← hb, mul_assoc] at hz
    obtain ⟨y, hy, hy'⟩ := hz
    let f₀ : Shuffle (Finsupp.single c 1) β s₀ := ⟨List.replicate (size β) false ++ [true], by
      refine ⟨?_, ?_⟩
      · rw [List.length_append, List.length_replicate, ← Seq.length_eq s₀]
        show _ = s.1.length
        rw [hs, List.length_append, t.length_eq]
        rfl
      · show (leftPart _ s.1 : Multiset I) = _
        rw [hs, ← t.length_eq, ← (Seq.const c 1).2, Seq.const_val, List.replicate_one]
        congr 1
        generalize t.1 = L
        induction L with
        | nil => rfl
        | cons i L ih => simp [List.replicate_succ, leftPart, ih]⟩
    have hSt : (TensorProduct.comm k _ _).symm S * e P (Seq.const c 1) ⊗ₜ e P t =
        (TensorProduct.comm k _ _).symm S := by
      rw [hS, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      generalize C f = d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
      | tmul u d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_symm_tmul, mul_assoc,
          e_mul_self]
    have h0 := map_mkQ_eq_zero_of_mem (X := Y) (Y := J) s₀ hYmul hJ
      (fun _ => (TensorProduct.comm k _ _).symm S) (by
        rw [Finset.sum_eq_single f₀ (fun g _ hg => absurd (Subtype.ext (huniq g)) hg) (by simp),
          (hseq f₀).1, (hseq f₀).2, hSt]
        refine Eq.mpr (congrArg (· ∈ juxtaposeKilled Y J) ?_) hy
        refine (weightCast P (single_add_comm c β)).injective ?_
        rw [map_mul, hword f₀]
        exact hy'.symm) f₀
    rw [(hseq f₀).1, (hseq f₀).2, hSt] at h0
    simpa using map_mkQ_comm_eq_zero h0

end Word

end FloerLinks.Webster.RedKLR

end
