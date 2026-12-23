import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Flip
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CycleTriples
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Independence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.OneRedStrand

/-!
# Diagrams with one red strand read from the right

`T̃` with one red strand is the KLR algebra of the extended datum modulo the red dots, and the flip
of left and right there gives an involution of `T̃` of degree zero, with a sign `-1` at a crossing of
two black strands of one colour.

## Main definitions

* `FloerLinks.Webster.OneRed.revFlip`: the involution.

## Main statements

* `FloerLinks.Webster.OneRed.revFlip_revFlip`: it is an involution.
* `FloerLinks.Webster.OneRed.revFlip_mem_degreePiece`: it keeps degrees.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.OneRed

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {μ : I →₀ ℕ}

/-- The strands of a triple from the right. -/
def tripleRev {ℓ : ℕ} (w : Triple μ ℓ) : Triple μ ℓ :=
  ⟨w.1.reverse, (Multiset.coe_eq_coe.2 (List.reverse_perm _)).trans w.2⟩

/-- Reading from the right twice. -/
@[simp]
theorem tripleRev_tripleRev {ℓ : ℕ} (w : Triple μ ℓ) : tripleRev (tripleRev w) = w :=
  Triple.ext (List.reverse_reverse _)

/-- Two neighbours, read from the right. -/
theorem tripleRev_val_append {ℓ : ℕ} {w : Triple μ ℓ} {l₁ l₂ : List (Option I)} {p q : Option I}
    (hw : w.1 = l₁ ++ p :: q :: l₂) :
    (tripleRev w).1 = l₂.reverse ++ q :: p :: l₁.reverse := by
  simp [tripleRev, hw]

/-- The triple of the colours from the right. -/
theorem ofRedSeq_rev (s : Canon.KLR.Seq (redContent μ 1)) :
    Triple.ofRedSeq s.rev = tripleRev (Triple.ofRedSeq s) :=
  Triple.ext (List.map_reverse ..)

/-- A triple is that of its colours. -/
theorem ofRedSeq_toSeq (w : Triple μ 1) : Triple.ofRedSeq w.toSeq = w :=
  Triple.ext (map_strandOfColour_colours 0 w.1)

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (μ)

/-- With one red strand every colour sequence is that of a triple. -/
theorem redUnit_eq_one : redUnit P lam μ = 1 := by
  rw [redUnit, ← Canon.KLR.sum_e (extParams P lam)]
  exact Fintype.sum_bijective (fun w : Triple μ 1 => w.toSeq)
    ⟨Triple.toSeq_injective, fun s => ⟨Triple.ofRedSeq s, Triple.ofRedSeq_bijective.1
      (ofRedSeq_toSeq _)⟩⟩ _ _ fun _ => rfl

/-- The flip of the KLR algebra of the extended datum, read in `T̃`. -/
def flipMap : RedAlgebra P lam μ →ₐ[k] Canon.StendhalAlgebra P lam μ :=
  (oneRedMap μ P lam).comp (Canon.KLR.flip (extParams P lam) (redContent μ 1))

/-- The dots on the red strand go to zero. -/
theorem flipMap_redDot (m : Fin 1) : flipMap μ P lam (redDot P lam μ m) = 0 := by
  rw [redDot, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hmem : (Sum.inr ((m : ℕ)) : I ⊕ ℕ) ∈ s.1 := by
    rw [← Multiset.mem_coe, s.2, toMultiset_redContent, Multiset.mem_add]
    exact .inr (by simp)
  obtain ⟨l₁, l₂, hs, hl⟩ : ∃ l₁ l₂, s.1 = l₁ ++ Sum.inr (m : ℕ) :: l₂ ∧
      s.1.idxOf (Sum.inr (m : ℕ)) = l₁.length := by
    have hlt := List.idxOf_lt_length_iff.2 hmem
    refine ⟨s.1.take (s.1.idxOf (Sum.inr (m : ℕ))), s.1.drop (s.1.idxOf (Sum.inr (m : ℕ)) + 1),
      ?_, by rw [List.length_take]; omega⟩
    conv_lhs => rw [← List.take_append_drop (s.1.idxOf (Sum.inr (m : ℕ))) s.1,
      List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]
  have hn := congrArg List.length hs
  simp at hn
  rw [hl, flipMap, AlgHom.comp_apply, map_mul, Canon.KLR.flip_x _ (by omega), Canon.KLR.flip_e,
    map_mul, oneRedMap_x, oneRedMap_e,
    show Canon.KLR.size (redContent μ 1) - 1 - l₁.length = l₂.length by omega]
  refine StendhalAlgebra.x_red P lam (l₁ := l₂.reverse.map strandOfColour)
    (l₂ := l₁.reverse.map strandOfColour) ?_ (by simp)
  simp [Canon.KLR.Seq.rev, hs, strandOfColour]

/-- The flip, read in `T̃`, on the quotient by the red dots. -/
def quotientFlip : RedAlgebra P lam μ ⧸ redIdeal P lam μ →ₐ[k] Canon.StendhalAlgebra P lam μ :=
  Ideal.Quotient.liftₐ (redIdeal P lam μ) (flipMap μ P lam) fun a ha => by
    induction ha using Submodule.span_induction with
    | mem y hy => obtain ⟨m, rfl⟩ := hy; exact flipMap_redDot μ P lam m
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]

/-- **Reading the diagrams of `T̃` from the right.** -/
def revFlip : Canon.StendhalAlgebra P lam μ →ₐ[k] Canon.StendhalAlgebra P lam μ :=
  AlgHom.ofLinearMap
    ((quotientFlip μ P lam).toLinearMap ∘ₗ
      (IsIdempotentElem.Corner.inclusion k (isIdempotentElem_quotient_redUnit P lam μ) :
        RedCorner P lam μ →ₗ[k] _) ∘ₗ (redEmbedding P lam μ).toLinearMap)
    (by
      show quotientFlip μ P lam (redEmbedding P lam μ 1).val = 1
      rw [map_one, IsIdempotentElem.Corner.val_one, redUnit_eq_one, map_one, map_one])
    fun a b => by
      show quotientFlip μ P lam (redEmbedding P lam μ (a * b)).val = _
      rw [map_mul, IsIdempotentElem.Corner.val_mul, map_mul]
      rfl

variable {μ P lam}

/-- A product realised in the KLR algebra, read from the right. -/
theorem revFlip_of_val_eq {a : Canon.StendhalAlgebra P lam μ} {r : RedAlgebra P lam μ}
    (h : (redEmbedding P lam μ a).val = redQuotientMap P lam μ r) :
    revFlip μ P lam a = flipMap μ P lam r := by
  show quotientFlip μ P lam (redEmbedding P lam μ a).val = _
  rw [h]
  rfl

/-- The idempotent of a triple goes to that of the triple from the right. -/
@[simp]
theorem revFlip_e (w : Triple μ 1) : revFlip μ P lam (e P lam w) = e P lam (tripleRev w) := by
  rw [revFlip_of_val_eq ((congrArg _ (redEmbedding_e w)).trans (val_redGen_e w)), flipMap,
    AlgHom.comp_apply, Canon.KLR.flip_e, oneRedMap_e, ofRedSeq_rev, ofRedSeq_toSeq]

/-- A dot goes to the dot of the same strand. -/
theorem revFlip_x {a : ℕ} (ha : a < Canon.KLR.size μ + 1) :
    revFlip μ P lam (x P lam μ a) = x P lam μ (Canon.KLR.size μ - a) := by
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← StendhalAlgebra.sum_e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_lhs => rw [← tripleRev_tripleRev w, ← revFlip_e, ← map_mul]
  rw [revFlip_of_val_eq (r := Canon.KLR.x (extParams P lam) _ a *
      Canon.KLR.e _ (tripleRev w).toSeq), flipMap, AlgHom.comp_apply, map_mul,
    Canon.KLR.flip_x _ (by rw [size_redContent]; exact ha), Canon.KLR.flip_e, map_mul,
    oneRedMap_x, oneRedMap_e, ofRedSeq_rev, ofRedSeq_toSeq, tripleRev_tripleRev, size_redContent]
  · congr 2
  · rw [map_mul, redEmbedding_x, redEmbedding_e]
    exact (Realises.dot a).1

/-- A crossing goes to the crossing of the same strands, up to sign. -/
theorem revFlip_tau_mul_e {w : Triple μ 1} {l₁ l₂ : List (Option I)} {p q : Option I} {a : ℕ}
    (hw : w.1 = l₁ ++ p :: q :: l₂) (ha : a = l₁.length) :
    revFlip μ P lam (tau P lam μ a * e P lam w) =
      (if p = q then -1 else 1 : k) • (tau P lam μ l₂.length * e P lam (tripleRev w)) := by
  have hpq : p ≠ none ∨ q ≠ none := by
    rcases p with - | i
    · refine .inr fun hq => ?_
      have := w.redCount_eq
      rw [hw, hq, redCount_append] at this
      simp [redCount] at this
      omega
    · exact .inl (by simp)
  have hn := w.length_eq
  simp [hw] at hn
  obtain ⟨c, c', u₁, u₂, hs, hlen, hc, hc'⟩ : ∃ c c' u₁ u₂, w.toSeq.1 = u₁ ++ c :: c' :: u₂ ∧
      u₁.length = l₁.length ∧ strandOfColour c = p ∧ strandOfColour c' = q := by
    have h := map_strandOfColour_colours 0 w.1
    rw [← show w.toSeq.1 = colours 0 w.1 from rfl, hw, List.map_eq_append_iff] at h
    obtain ⟨u₁, v, hs, h₁, hv⟩ := h
    obtain ⟨c, v', rfl, hc, hv'⟩ := List.map_eq_cons_iff.1 hv
    obtain ⟨c', u₂, rfl, hc', -⟩ := List.map_eq_cons_iff.1 hv'
    exact ⟨c, c', u₁, u₂, hs, by rw [← h₁, List.length_map], hc, hc'⟩
  have hu := congrArg List.length hs
  simp at hu
  rw [revFlip_of_val_eq (r := Canon.KLR.tau (extParams P lam) _ a * Canon.KLR.e _ w.toSeq),
    flipMap, AlgHom.comp_apply, map_mul,
    Canon.KLR.flip_tau _ (by rw [size_redContent]; omega), Canon.KLR.flip_e,
    size_redContent, show Canon.KLR.size μ + 1 - 2 - a = l₂.length by omega,
    Canon.KLR.flipTau_mul_e, map_smul, map_mul, oneRedMap_tau, oneRedMap_e, ofRedSeq_rev,
    ofRedSeq_toSeq]
  · congr 1
    rw [Canon.KLR.crossingSign_append (Canon.KLR.Seq.rev_val_append hs)
      (by simp [size_redContent] at hu ⊢; omega)]
    subst hc hc'
    rcases c with i | m <;> rcases c' with j | m' <;>
      simp_all [strandOfColour, eq_comm]
  · rw [map_mul, redEmbedding_tau, redEmbedding_e]
    exact (Realises.crossing hw ha hpq).1

/-- **Reading from the right is an involution.** -/
theorem revFlip_revFlip (r : Canon.StendhalAlgebra P lam μ) :
    revFlip μ P lam (revFlip μ P lam r) = r := by
  suffices h : (revFlip μ P lam).comp (revFlip μ P lam) = AlgHom.id k _ from AlgHom.congr_fun h r
  refine StendhalAlgebra.algHom_ext (fun w => by simp) (fun a => ?_) fun a => ?_
  · rcases lt_or_ge a (Canon.KLR.size μ + 1) with h | h
    · rw [AlgHom.comp_apply, revFlip_x h, revFlip_x (by omega), AlgHom.id_apply]
      congr 1
      omega
    · simp [StendhalAlgebra.x_out P lam h]
  · rcases Nat.lt_or_ge (a + 1) (Canon.KLR.size μ + 1) with h | h
    · refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
      rw [← StendhalAlgebra.sum_e, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨l₁, l₂, p, q, hw, ha⟩ := w.exists_split₂ h
      show revFlip μ P lam (revFlip μ P lam (tau P lam μ a)) * e P lam w = tau P lam μ a * e P lam w
      conv_lhs => rw [← tripleRev_tripleRev w, ← revFlip_e, ← map_mul, ← revFlip_e, ← map_mul,
        revFlip_tau_mul_e hw ha, map_smul, revFlip_tau_mul_e (tripleRev_val_append hw)
          (List.length_reverse).symm, tripleRev_tripleRev, List.length_reverse, smul_smul]
      rw [← ha]
      rcases eq_or_ne p q with rfl | hpq
      · simp
      · simp [hpq, hpq.symm]
    · simp [StendhalAlgebra.tau_out P lam h]

/-- **Reading from the right keeps degrees.** -/
theorem revFlip_mem_degreePiece {n : ℤ} {r : Canon.StendhalAlgebra P lam μ}
    (hr : r ∈ StendhalAlgebra.degreePiece P lam μ n) :
    revFlip μ P lam r ∈ StendhalAlgebra.degreePiece P lam μ n := by
  induction hr using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    induction ha with
    | e w => rw [revFlip_e]; exact Submodule.subset_span (HasDegree.e _)
    | x a w =>
      rcases lt_or_ge a (Canon.KLR.size μ + 1) with h | h
      · obtain ⟨l₁, l₂, p, hw, ha⟩ := w.exists_split₁ h
        have hn := w.length_eq
        simp [hw] at hn
        rw [map_mul, revFlip_x h, revFlip_e, show Canon.KLR.size μ - a = l₂.length by omega,
          show dotDegree D w.1 a = dotDegree D (tripleRev w).1 l₂.length by
            subst ha; simp [dotDegree, tripleRev, hw]]
        exact Submodule.subset_span (HasDegree.x _ _)
      · simp [StendhalAlgebra.x_out P lam h]
    | tau a w =>
      rcases Nat.lt_or_ge (a + 1) (Canon.KLR.size μ + 1) with h | h
      · obtain ⟨l₁, l₂, p, q, hw, ha⟩ := w.exists_split₂ h
        rw [revFlip_tau_mul_e hw ha]
        refine Submodule.smul_mem _ _ ?_
        rw [show crossingDegree D lam w.1 a =
            crossingDegree D lam (tripleRev w).1 l₂.length by
          subst ha
          have hc := w.redCount_eq
          rw [hw] at hc
          rw [tripleRev_val_append hw, hw]
          rcases p with - | i <;> rcases q with - | j <;>
            simp [crossingDegree, D.dot_comm, redCount_append, redCount] at hc ⊢
          · rw [show redCount l₁ = 0 by omega,
              show redCount l₂.reverse = 0 by
                rw [redCount_perm (List.reverse_perm _)]; omega]
            exact .inl rfl
          · rw [show redCount l₁ = 0 by omega,
              show redCount l₂.reverse = 0 by
                rw [redCount_perm (List.reverse_perm _)]; omega]
            exact .inl rfl]
        exact Submodule.subset_span (HasDegree.tau _ _)
      · simp [StendhalAlgebra.tau_out P lam h]
    | mul hr hs ihr ihs =>
      rw [map_mul]
      exact SetLike.GradedMul.mul_mem ihr ihs

end FloerLinks.Webster.OneRed

end
