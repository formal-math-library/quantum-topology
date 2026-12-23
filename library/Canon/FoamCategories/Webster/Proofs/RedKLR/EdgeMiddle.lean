import Canon.FoamCategories.Webster.Proofs.RedKLR.BlockEdge
import Canon.FoamCategories.Webster.Proofs.RedKLR.SlideMove

/-!
# Black strands at the edge of a part in the middle

A diagram of a block of positions below the unit of a part in the middle is one of that part. So
what factors through a black strand at the left edge of the positions is killed in the part, once
the part kills the sequences that begin with a black strand.

## Main results

* `FloerLinks.Webster.RedKLR.inMiddle_mul_blockAlg_e_mem`: diagrams of the positions over
  killed sequences.
* `FloerLinks.Webster.RedKLR.inMiddle_mul_mem_of_mem_edgeSpan`: the edge is killed.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν₁ ν₂ ν₃ : I →₀ ℕ} {R : Set I}

/-- The unit of the middle part is the sum of the sequences that split into the three parts. -/
theorem inMiddle_one_eq_sum : inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂) =
    ∑ s : Canon.KLR.Seq ν₁, ∑ t : Canon.KLR.Seq ν₂, ∑ q : Canon.KLR.Seq ν₃,
      e P (s.append (t.append q)) := by
  rw [inMiddle, juxtapose_one, ← sum_e P (ν := ν₁), TensorProduct.sum_tmul, map_sum, concatUnit]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [TensorProduct.tmul_sum, map_sum, juxtapose_e]

/-- A crossing inside the middle part commutes with its unit. -/
theorem tau_mul_inMiddle_one {a : ℕ} (ha : a + 1 < size ν₂) :
    tau P (ν₁ + (ν₂ + ν₃)) (size ν₁ + a) * inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂) =
      inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂) * tau P (ν₁ + (ν₂ + ν₃)) (size ν₁ + a) := by
  simp only [inMiddle_one_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Fintype.sum_bijective (fun t : Canon.KLR.Seq ν₂ => t.swap a)
    (Function.Involutive.bijective fun t : Canon.KLR.Seq ν₂ => Seq.swap_swap t a) _ _ fun t => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tau_mul_e]
  congr 2
  refine Seq.ext ?_
  show swapAt (s.1 ++ (t.1 ++ q.1)) (size ν₁ + a) = s.1 ++ (swapAt t.1 a ++ q.1)
  rw [← s.length_eq, swapAt_append_right, swapAt_append_left _ _ (by rw [t.length_eq]; omega)]

/-- **A diagram of the positions below the unit of the middle part is one of the three parts.** -/
theorem inMiddle_one_mul_mem_parts {u : KLRAlgebra P (ν₁ + (ν₂ + ν₃))}
    (hu : u ∈ blockAlg P (ν₁ + (ν₂ + ν₃)) (size ν₁) (size ν₂)) :
    inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂) * u ∈ Submodule.span k {y | ∃ a v c,
        y = juxtapose P ν₁ (ν₂ + ν₃) (a ⊗ₜ juxtapose P ν₂ ν₃ (v ⊗ₜ c))} ∧
      Commute (inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂)) u := by
  set U := inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂)
  have hUU : U * U = U := by rw [← inMiddle_mul, one_mul]
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with (⟨s, rfl⟩ | ⟨a, ⟨ha, ha'⟩, rfl⟩) | ⟨a, ⟨ha, ha'⟩, rfl⟩
    · have hcomm : Commute U (e P s) := by
        simp only [U, inMiddle_one_eq_sum]
        refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
          Commute.sum_left _ _ _ fun c _ => ?_
        by_cases h : a.append (b.append c) = s
        · rw [h]
        · rw [Commute, SemiconjBy, e_mul_of_ne P h, e_mul_of_ne P (Ne.symm h)]
      refine ⟨?_, hcomm⟩
      simp only [U, inMiddle_one_eq_sum, Finset.sum_mul]
      refine sum_mem fun a _ => sum_mem fun b _ => sum_mem fun c _ => ?_
      by_cases h : a.append (b.append c) = s
      · rw [h, e_mul_self, ← h]
        exact Submodule.subset_span ⟨e P a, e P b, e P c, by rw [juxtapose_e, juxtapose_e]⟩
      · rw [e_mul_of_ne P h]
        exact zero_mem _
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
      have hcomm : Commute U (x P _ (size ν₁ + b)) := by
        simp only [U, inMiddle_one_eq_sum]
        exact Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b' _ =>
          Commute.sum_left _ _ _ fun c _ => (x_mul_e P _ _).symm
      refine ⟨?_, hcomm⟩
      rw [hcomm.eq]
      refine Submodule.subset_span ⟨1, x P ν₂ b * 1, 1, ?_⟩
      rw [juxtapose_x_mul P (by omega), juxtapose_mul_x]
      rfl
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
      have hcomm : Commute U (tau P _ (size ν₁ + b)) :=
        (tau_mul_inMiddle_one (by omega)).symm
      refine ⟨?_, hcomm⟩
      rw [hcomm.eq]
      refine Submodule.subset_span ⟨1, tau P ν₂ b * 1, 1, ?_⟩
      rw [juxtapose_tau_mul P (by omega), juxtapose_mul_tau]
      rfl
  | algebraMap r =>
    refine ⟨?_, (Algebra.commutes r U).symm⟩
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, 1, 1, rfl⟩)
  | add u u' _ _ h h' => exact ⟨by rw [mul_add]; exact add_mem h.1 h'.1, h.2.add_right h'.2⟩
  | mul u u' _ _ h h' =>
    refine ⟨?_, h.2.mul_right h'.2⟩
    rw [show U * (u * u') = U * u * (U * u') by
      rw [mul_assoc U u, ← mul_assoc u U, ← h.2.eq, ← mul_assoc U (U * u), ← mul_assoc U U, hUU,
        mul_assoc]]
    refine Submodule.span_induction₂ (p := fun y z _ _ => y * z ∈ Submodule.span k _)
      (fun y z hy hz => ?_) (fun z _ => by simp) (fun y _ => by simp)
      (fun y y' z _ _ _ hy hy' => by rw [add_mul]; exact add_mem hy hy')
      (fun y z z' _ _ _ hz hz' => by rw [mul_add]; exact add_mem hz hz')
      (fun r y z _ _ hy => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy)
      (fun r y z _ _ hy => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy) h.1 h'.1
    obtain ⟨a, v, c, rfl⟩ := hy
    obtain ⟨a', v', c', rfl⟩ := hz
    exact Submodule.subset_span ⟨a * a', v * v', c * c', by
      rw [juxtapose_mul_mul, ← juxtapose_mul_mul, ← juxtapose_mul_mul]⟩

variable {X : Submodule k (KLRAlgebra P ν₂)} {b : KLRAlgebra P ν₂}

/-- A diagram of the positions over a sequence whose middle sequences are killed is killed. -/
theorem inMiddle_mul_blockAlg_e_mem {u : KLRAlgebra P (ν₁ + (ν₂ + ν₃))}
    (hu : u ∈ blockAlg P (ν₁ + (ν₂ + ν₃)) (size ν₁) (size ν₂))
    (w : Canon.KLR.Seq (ν₁ + (ν₂ + ν₃)))
    (hw : ∀ (s : Canon.KLR.Seq ν₁) (t : Canon.KLR.Seq ν₂) (q : Canon.KLR.Seq ν₃),
      s.append (t.append q) = w → ∀ v, b * v * e P t ∈ X)
    (r : KLRAlgebra P (ν₁ + (ν₂ + ν₃))) :
    inMiddle ν₁ ν₃ b * (u * e P w * r) ∈ middleKilled ν₁ ν₃ X := by
  obtain ⟨hmem, hcomm⟩ := inMiddle_one_mul_mem_parts hu
  set U := inMiddle ν₁ ν₃ (1 : KLRAlgebra P ν₂)
  rw [← mul_assoc, show inMiddle ν₁ ν₃ b * (u * e P w) =
      inMiddle ν₁ ν₃ b * (U * u) * (U * e P w) by
    have hUU : U * U = U := by rw [← inMiddle_mul, one_mul]
    have hbU : inMiddle ν₁ ν₃ b * U = inMiddle ν₁ ν₃ b := by rw [← inMiddle_mul, mul_one]
    have h : U * u * U = U * u := by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hUU]
    rw [mul_assoc (inMiddle ν₁ ν₃ b), ← mul_assoc (U * u), h, mul_assoc U,
      ← mul_assoc (inMiddle ν₁ ν₃ b) U, hbU]]
  by_cases hsplit : ∃ (s : Canon.KLR.Seq ν₁) (t : Canon.KLR.Seq ν₂) (q : Canon.KLR.Seq ν₃),
      s.append (t.append q) = w
  swap
  · rw [show U * e P w = 0 by
      simp only [U, inMiddle_one_eq_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
        fun q _ => e_mul_of_ne P fun h => hsplit ⟨s, t, q, h⟩, mul_zero, zero_mul]
    exact zero_mem _
  obtain ⟨s, t, q, rfl⟩ := hsplit
  have hwe : U * e P (s.append (t.append q)) =
      juxtapose P ν₁ _ (e P s ⊗ₜ juxtapose P ν₂ ν₃ (e P t ⊗ₜ e P q)) := by
    rw [← juxtapose_e, ← juxtapose_e, show U = juxtapose P ν₁ _
      ((1 : KLRAlgebra P ν₁) ⊗ₜ juxtapose P ν₂ ν₃ (1 ⊗ₜ 1)) from rfl]
    simp only [← juxtapose_mul_mul, one_mul]
  rw [hwe]
  refine mul_mem_middleKilled ?_ r
  generalize U * u = g at hmem ⊢
  induction hmem using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ c hy
  | mem y hy =>
    obtain ⟨a, v, c, rfl⟩ := hy
    simp only [inMiddle, ← juxtapose_mul_mul, one_mul]
    have h : b * v * e P t ∈ X := hw s t q rfl v
    refine Submodule.subset_span ⟨_, 1, ?_, (mul_one _).symm⟩
    rw [TensorProduct.map_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (juxtaposeKilled X ⊥)).2
        (Submodule.subset_span ⟨(b * v * e P t) ⊗ₜ (c * e P q), 1, ?_, (mul_one _).symm⟩),
      TensorProduct.tmul_zero]
    rw [TensorProduct.map_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 h,
      TensorProduct.zero_tmul]

/-- **What factors through a black strand at the edge of the middle part is killed.** -/
theorem inMiddle_mul_mem_of_mem_edgeSpan
    (hXR : ∀ t : Canon.KLR.Seq ν₂, ∀ a l, t.1 = a :: l → a ∉ R → ∀ u, b * u * e P t ∈ X)
    (hn : size ν₂ ≠ 0) {y : KLRAlgebra P (ν₁ + (ν₂ + ν₃))}
    (hy : y ∈ edgeSpan P (ν₁ + (ν₂ + ν₃)) R (size ν₁) (size ν₂)) :
    inMiddle ν₁ ν₃ b * y ∈ middleKilled ν₁ ν₃ X := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | mem y hy =>
    obtain ⟨u, hu, w, ⟨a₀, ha₀, hw⟩, r, rfl⟩ := hy
    refine inMiddle_mul_blockAlg_e_mem hu w (fun s t q hstq => ?_) r
    subst hstq
    simp only [Seq.append_val] at hw
    rw [← s.length_eq, List.getElem?_append_right le_rfl, Nat.sub_self] at hw
    rcases ht : t.1 with _ | ⟨a, l⟩
    · exact absurd (by rw [← t.length_eq, ht]; rfl) hn
    · rw [ht, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hw
      exact hXR t a l ht (hw ▸ ha₀)

end FloerLinks.Webster.RedKLR

end
