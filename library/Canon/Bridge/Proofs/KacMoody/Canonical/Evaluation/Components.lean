/-
Strands added at the far right and diagrams appended on the right.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Words
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# Added strands as appended diagrams

At the component of the content `ν₀ + β` the strands of a word of content `β` added at the far
right append the idempotent of the word, and the dots and crossings on them append the generators
of the quiver Hecke algebra of `β`.

* `Canon.Stendhal.Components.shiftWord_apply_add`: added strands as an appended idempotent.
* `Canon.Stendhal.Components.layerElt_dot_mul_shiftWord`,
  `Canon.Stendhal.Components.layerElt_cross_mul_shiftWord`: dots and crossings on them.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.Stendhal.Components

open TensorProductAlgebra (appendBlack ofStendhal)

universe u v

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν₀ β : I →₀ ℕ}

/-- Added strands lengthen the words of a sum of triples. -/
theorem shiftWord_predIdem (x : List I) (p : List (Option I) → Prop) :
    shiftWord P lam x (predIdem P lam p) =
      predIdem P lam fun l => ∃ l', l = l' ++ x.map some ∧ p l' := by
  induction x generalizing p with
  | nil => simp
  | cons s x ih =>
    rw [shiftWord_cons, shift_predIdem, ih]
    refine predIdem_congr fun ν w => ⟨?_, ?_⟩
    · rintro ⟨l, hl, l', rfl, hp⟩
      exact ⟨l', by simpa using hl, hp⟩
    · rintro ⟨l, hl, hp⟩
      exact ⟨l ++ [some s], by simpa using hl, l, rfl, hp⟩

/-- A sum of triples followed by a sequence is an appended idempotent. -/
theorem appendBlack_predIdem (p : List (Option I) → Prop) (s : KLR.Seq β) :
    appendBlack P lam ν₀ β (predIdem P lam p ν₀ ⊗ₜ KLR.e P s) =
      predIdem P lam (fun l => ∃ l', l = l' ++ s.1.map some ∧ p l') (ν₀ + β) := by
  simp only [predIdem, ← Finset.sum_filter, TensorProduct.sum_tmul, map_sum,
    TensorProductAlgebra.appendBlack_e]
  refine Finset.sum_bij (fun w _ => (w.append (Triple.ofSeq s) : Triple (ν₀ + β) ℓ))
    (fun w hw => ?_) (fun w _ z _ h => ?_) (fun z hz => ?_) fun w _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w.1, rfl, (Finset.mem_filter.1 hw).2⟩
  · exact (Triple.append_injective (m := 0) h).1
  · obtain ⟨l, hl, hp⟩ := (Finset.mem_filter.1 hz).2
    refine ⟨⟨l, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, Triple.ext hl.symm⟩
    have h := z.2
    rw [hl, ← Multiset.coe_add, ← Multiset.map_coe, s.2, map_add, Multiset.map_add,
      add_right_comm] at h
    exact add_right_cancel h

/-- The idempotent of a sequence at a content. -/
theorem appendBlack_one_tmul (s : KLR.Seq β) :
    appendBlack P lam ν₀ β (1 ⊗ₜ KLR.e P s) = tail P lam s.1 (ν₀ + β) := by
  rw [← sum_e, tail]
  have h := appendBlack_predIdem (P := P) (lam := lam) (ν₀ := ν₀) (fun _ => True) s
  simp only [and_true, predIdem, if_true] at h
  exact h

/-- The right placement of a sequence. -/
theorem appendBlack_one_tmul_ofKLR (b : KLR.KLRAlgebra P β) :
    appendBlack P lam ν₀ β (1 ⊗ₜ b) = ofStendhal P lam (ν₀ + β)
      ((Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom P
        (StendhalAlgebra.ofKLR P β _ b)) := by
  show TensorProductAlgebra.juxtapose P (ℓ := ℓ) (m := 0) lam ν₀ β
    (1 ⊗ₜ StendhalAlgebra.ofKLR P β _ b) = _
  refine Eq.trans (congrArg (fun a => TensorProductAlgebra.juxtapose P (ℓ := ℓ) (m := 0) lam ν₀ β
    (a ⊗ₜ StendhalAlgebra.ofKLR P β _ b)) (map_one (ofStendhal P _ ν₀)).symm) ?_
  refine (TensorProductAlgebra.juxtapose_ofStendhal P (ℓ := ℓ) (m := 0) lam ν₀ β 1 _).trans
    (congrArg _ ?_)
  rw [StendhalAlgebra.juxtapose_tmul, Placement.hom_one,
    Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν₀ β lam P, ← Placement.hom_one,
    ← map_mul, one_mul]

/-- A dot appended to a sequence. -/
theorem appendBlack_x (s : KLR.Seq β) {p : ℕ} (hp : p < KLR.size β) :
    appendBlack P lam ν₀ β (1 ⊗ₜ (KLR.x P β p * KLR.e P s)) =
      lastDot P lam (KLR.size β - p) (ν₀ + β) * tail P lam s.1 (ν₀ + β) := by
  rw [← appendBlack_one_tmul, appendBlack_one_tmul_ofKLR, appendBlack_one_tmul_ofKLR, lastDot,
    if_pos (by simp; omega), ← map_mul, map_mul (StendhalAlgebra.ofKLR P β _),
    StendhalAlgebra.ofKLR_x, map_mul ((Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom P),
    (Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom_x P (by omega), mul_assoc,
    ← Placement.hom_one, ← map_mul, one_mul,
    show KLR.size (ν₀ + β) + ℓ - (KLR.size β - p) =
      (Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).offset + p by
        simp [Placement.right]; omega]

/-- A crossing appended to a sequence. -/
theorem appendBlack_tau (s : KLR.Seq β) {p : ℕ} (hp : p + 1 < KLR.size β) :
    appendBlack P lam ν₀ β (1 ⊗ₜ (KLR.tau P β p * KLR.e P s)) =
      lastCross P lam (KLR.size β - p) (ν₀ + β) * tail P lam s.1 (ν₀ + β) := by
  rw [← appendBlack_one_tmul, appendBlack_one_tmul_ofKLR, appendBlack_one_tmul_ofKLR, lastCross,
    if_pos (by simp; omega), ← map_mul, map_mul (StendhalAlgebra.ofKLR P β _),
    StendhalAlgebra.ofKLR_tau, map_mul ((Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom P),
    (Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom_tau P (by omega), mul_assoc,
    ← Placement.hom_one, ← map_mul, one_mul,
    show KLR.size (ν₀ + β) + ℓ - (KLR.size β - p) =
      (Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).offset + p by
        simp [Placement.right]; omega]

/-- The strands of a word append its idempotent to the unit. -/
theorem shiftWord_one_apply (s : KLR.Seq β) :
    shiftWord P lam s.1 1 (ν₀ + β) = appendBlack P lam ν₀ β (1 ⊗ₜ KLR.e P s) := by
  rw [show (1 : Components P lam) = predIdem P lam fun _ => True from funext fun ν => by
    simp [predIdem, sum_e], shiftWord_predIdem, ← appendBlack_predIdem]
  simp [predIdem, sum_e]

/-- A diagram appended to the left of a sequence. -/
theorem appendBlack_tmul_e (a : StendhalAlgebra P (fun a => lam (Fin.castAdd 0 a)) ν₀)
    (s : KLR.Seq β) :
    appendBlack P lam ν₀ β (ofStendhal P lam ν₀ a ⊗ₜ KLR.e P s) =
      ofStendhal P lam (ν₀ + β) ((Placement.left ν₀ β (ℓ := ℓ) (m := 0) lam).hom P a *
        (Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom P
          (StendhalAlgebra.ofKLR P β _ (KLR.e P s))) :=
  (TensorProductAlgebra.juxtapose_ofStendhal P (ℓ := ℓ) (m := 0) lam ν₀ β a _).trans
    (congrArg _ (StendhalAlgebra.juxtapose_tmul P (ℓ := ℓ) (m := 0) lam ν₀ β a _))

/-- A dot appended to the left of a sequence. -/
theorem appendBlack_lastDot (s : KLR.Seq β) {c : ℕ} (hc : 1 ≤ c) :
    appendBlack P lam ν₀ β (lastDot P lam c ν₀ ⊗ₜ KLR.e P s) =
      lastDot P lam (c + KLR.size β) (ν₀ + β) * shiftWord P lam s.1 1 (ν₀ + β) := by
  rw [shiftWord_one_apply, appendBlack_one_tmul_ofKLR, lastDot, lastDot, KLR.size_add]
  by_cases h : c ≤ KLR.size ν₀ + ℓ
  · rw [if_pos h, if_pos (by omega), appendBlack_tmul_e]
    erw [(Placement.left ν₀ β (ℓ := ℓ) (m := 0) lam).hom_x P (a := KLR.size ν₀ + ℓ - c)
      (by omega)]
    rw [mul_assoc,
      Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν₀ β lam P, ← Placement.hom_one,
      ← map_mul ((Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom P), one_mul, map_mul,
      show KLR.size ν₀ + KLR.size β + ℓ - (c + KLR.size β) =
        (Placement.left ν₀ β (ℓ := ℓ) (m := 0) lam).offset + (KLR.size ν₀ + ℓ - c) by
          simp [Placement.left]; omega]
  · rw [if_neg h, if_neg (by omega), TensorProduct.zero_tmul, map_zero, zero_mul]

/-- A crossing appended to the left of a sequence. -/
theorem appendBlack_lastCross (s : KLR.Seq β) {c : ℕ} (hc : 2 ≤ c) :
    appendBlack P lam ν₀ β (lastCross P lam c ν₀ ⊗ₜ KLR.e P s) =
      lastCross P lam (c + KLR.size β) (ν₀ + β) * shiftWord P lam s.1 1 (ν₀ + β) := by
  rw [shiftWord_one_apply, appendBlack_one_tmul_ofKLR, lastCross, lastCross, KLR.size_add]
  by_cases h : c ≤ KLR.size ν₀ + ℓ
  · rw [if_pos h, if_pos (by omega), appendBlack_tmul_e]
    erw [(Placement.left ν₀ β (ℓ := ℓ) (m := 0) lam).hom_tau P (a := KLR.size ν₀ + ℓ - c)
      (by omega)]
    rw [mul_assoc,
      Placement.unit_left_eq_unit_right (ℓ := ℓ) (m := 0) ν₀ β lam P, ← Placement.hom_one,
      ← map_mul ((Placement.right ν₀ β (ℓ := ℓ) (m := 0) lam).hom P), one_mul, map_mul,
      show KLR.size ν₀ + KLR.size β + ℓ - (c + KLR.size β) =
        (Placement.left ν₀ β (ℓ := ℓ) (m := 0) lam).offset + (KLR.size ν₀ + ℓ - c) by
          simp [Placement.left]; omega]
  · rw [if_neg h, if_neg (by omega), TensorProduct.zero_tmul, map_zero, zero_mul]

/-- Added strands see only the component below them. -/
theorem shiftWord_apply_eq_zero (x : List I) {b : Components P lam} {ν : I →₀ ℕ} (hb : b ν = 0) :
    shiftWord P lam x b (ν + Multiset.toFinsupp (x : Multiset I)) = 0 := by
  induction x generalizing b ν with
  | nil => rw [Multiset.coe_nil, map_zero, add_zero]; exact hb
  | cons s x ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      ← add_assoc, shiftWord_cons]
    exact ih (by rw [shift_apply_add, hb, map_zero])

/-- At the content `ν₀ + β` the strands of a word of content `β` append its idempotent. -/
theorem shiftWord_apply_add (b : Components P lam) (s : KLR.Seq β) :
    shiftWord P lam s.1 b (ν₀ + β) = appendBlack P lam ν₀ β (b ν₀ ⊗ₜ KLR.e P s) := by
  have key := exists_of_forall_generators (P := P) (lam := lam)
    (Q := fun b => shiftWord P lam s.1 b (ν₀ + β) = appendBlack P lam ν₀ β (b ν₀ ⊗ₜ KLR.e P s))
    ?_ (fun r b hb => ?_) (fun b b' hb hb' => ?_) (fun b b' hb hb' => ?_) (fun p => ?_)
    (fun c hc => ?_) (fun c hc => ?_) (b ν₀)
  · obtain ⟨b', hb, hQ⟩ := key
    have h0 := shiftWord_apply_eq_zero (P := P) (lam := lam) (b := b - b') (ν := ν₀) s.1
      (by rw [Pi.sub_apply, hb, sub_self])
    rw [show Multiset.toFinsupp (s.1 : Multiset I) = β by rw [s.2]; simp, map_sub, Pi.sub_apply,
      sub_eq_zero] at h0
    rw [h0, hQ, hb]
  · rw [show (1 : Components P lam) = predIdem P lam fun _ => True from funext fun ν => by
      simp [predIdem, sum_e], shiftWord_predIdem, appendBlack_predIdem]
  · rw [map_smul, Pi.smul_apply, hb, Pi.smul_apply, ← TensorProduct.smul_tmul', map_smul]
  · rw [map_add, Pi.add_apply, hb, hb', Pi.add_apply, TensorProduct.add_tmul, map_add]
  · rw [map_mul, Pi.mul_apply, hb, hb', ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      KLR.e_mul_self, Pi.mul_apply]
  · rw [shiftWord_predIdem, appendBlack_predIdem]
  · rw [← mul_one (lastDot P lam c), shiftWord_lastDot_mul _ hc, Pi.mul_apply, Pi.mul_apply,
      Pi.one_apply, mul_one, s.length_eq]
    exact (appendBlack_lastDot s hc).symm
  · rw [← mul_one (lastCross P lam c), shiftWord_lastCross_mul _ hc, Pi.mul_apply, Pi.mul_apply,
      Pi.one_apply, mul_one, s.length_eq]
    exact (appendBlack_lastCross s hc).symm

/-- The dot of a layer on added strands appends the dot. -/
theorem layerElt_dot_mul_shiftWord (b : Components P lam) {s : KLR.Seq β} {x₁ x₂ : List I}
    {i : I} (hs : s.1 = x₁ ++ i :: x₂) :
    layerElt P lam (x₁, (i, none), x₂) (ν₀ + β) * shiftWord P lam s.1 b (ν₀ + β) =
      appendBlack P lam ν₀ β (b ν₀ ⊗ₜ (KLR.x P β x₁.length * KLR.e P s)) := by
  have hlen : x₁.length + (1 + x₂.length) = KLR.size β := by
    rw [← s.length_eq, hs]
    simp [add_comm]
  have ht : shiftWord P lam x₂ (dot P lam i) * tail P lam s.1 =
      lastDot P lam (KLR.size β - x₁.length) * tail P lam s.1 := by
    rw [shiftWord_dot, mul_assoc, (tail_mul_of_suffix (hs ▸ List.suffix_append _ _)).1,
      show KLR.size β - x₁.length = 1 + x₂.length by omega]
  rw [← one_mul b, map_mul, Pi.mul_apply, ← mul_assoc, shiftWord_apply_add b s,
    shiftWord_one_apply, appendBlack_one_tmul, layerElt, ← Pi.mul_apply, ht, Pi.mul_apply,
    ← appendBlack_x s (by omega), ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_assoc, KLR.e_mul_self, one_mul]

/-- The crossing of a layer on added strands appends the crossing. -/
theorem layerElt_cross_mul_shiftWord (b : Components P lam) {s : KLR.Seq β} {x₁ x₂ : List I}
    {i j : I} (hs : s.1 = x₁ ++ i :: j :: x₂) :
    layerElt P lam (x₁, (i, some j), x₂) (ν₀ + β) * shiftWord P lam s.1 b (ν₀ + β) =
      appendBlack P lam ν₀ β (b ν₀ ⊗ₜ (KLR.tau P β x₁.length * KLR.e P s)) := by
  have hlen : x₁.length + (2 + x₂.length) = KLR.size β := by
    rw [← s.length_eq, hs]
    simp
    omega
  have ht : shiftWord P lam x₂ (cross P lam i j) * tail P lam s.1 =
      lastCross P lam (KLR.size β - x₁.length) * tail P lam s.1 := by
    rw [shiftWord_cross, mul_assoc, (tail_mul_of_suffix (hs ▸ List.suffix_append _ _)).1,
      show KLR.size β - x₁.length = 2 + x₂.length by omega]
  rw [← one_mul b, map_mul, Pi.mul_apply, ← mul_assoc, shiftWord_apply_add b s,
    shiftWord_one_apply, appendBlack_one_tmul, layerElt, ← Pi.mul_apply, ht, Pi.mul_apply,
    ← appendBlack_tau s (by omega), ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_assoc, KLR.e_mul_self, one_mul]

end Canon.Stendhal.Components

end
