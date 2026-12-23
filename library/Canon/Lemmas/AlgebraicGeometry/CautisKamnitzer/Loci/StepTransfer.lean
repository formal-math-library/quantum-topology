/-
Steps moved between the chains of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepShift

/-!
# Steps moved between the chains of a cap

Where the members `k + 2` and `k + 3` of one chain are the preimages under `z` of the members `k`
and `k + 1` of another, `z` and moving coordinates up carry the steps into each other, are
transposes of each other and so also move the dual steps, and bases correspond up to units.

## Main results

* `CautisKamnitzer.dotProduct_shiftUp`: the transpose of `z`.
* `CautisKamnitzer.Chain.mem_of_shiftUp`, `Chain.annihilator_shiftUp`, `Chain.annihilator_shift`
* `CautisKamnitzer.Chain.dotProduct_shift_mul_eq_one`
* `CautisKamnitzer.mem_span_annihilator_of_mem_map`
-/

noncomputable section

open Matrix AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {A : Type} [CommRing A] {N : ℕ}

/-- Moving coordinates up is the transpose of `z`. -/
theorem dotProduct_shiftUp (c x : Fin 2 × Fin N → A) :
    shiftUp A N c ⬝ᵥ x = c ⬝ᵥ shift A N x := by
  obtain _ | M := N
  · simp [dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [shiftUp_apply, if_pos (by rfl), zero_mul, zero_add,
    shift_apply_of_le _ _ _ (by simp), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shiftUp_apply, if_neg (by simp), shift_apply_of_lt _ _ _ (by simp)]
  rfl

/-- `z` is the transpose of moving coordinates up. -/
theorem dotProduct_shift (c x : Fin 2 × Fin N → A) :
    shift A N c ⬝ᵥ x = c ⬝ᵥ shiftUp A N x := by
  rw [dotProduct_comm, ← dotProduct_shiftUp, dotProduct_comm]

namespace Chain

variable {a b k l : ℕ} {M : Chain A N a} {L : Chain A N b} (hk : k ≤ a) (hkN : k < N)
  (h : L.member l = (M.member k).comap (shift A N))

include hk hkN h in
/-- Moving up carries a member into its preimage in the other chain. -/
theorem mem_of_shiftUp {x : Fin 2 × Fin N → A} (hx : x ∈ M.member k) :
    shiftUp A N x ∈ L.member l := by
  rw [h, Submodule.mem_comap, shift_shiftUp_of_mem hk hkN hx]
  exact hx

include h in
/-- Moving forms up carries the annihilator of a member into that of its preimage. -/
theorem annihilator_shiftUp {c : Fin 2 × Fin N → A}
    (hc : c ∈ annihilatorVectors (M.member k)) :
    shiftUp A N c ∈ annihilatorVectors (L.member l) := fun x hx =>
  (dotProduct_shiftUp c x).trans (hc _ (Submodule.mem_comap.1 (h ▸ hx)))

include hk hkN h in
/-- `z` carries the annihilator of a preimage into that of the member. -/
theorem annihilator_shift {c : Fin 2 × Fin N → A}
    (hc : c ∈ annihilatorVectors (L.member l)) :
    shift A N c ∈ annihilatorVectors (M.member k) := fun x hx =>
  (dotProduct_shift c x).trans (hc _ (mem_of_shiftUp hk hkN h hx))

omit hk hkN h in
/-- **Bases of two steps matched by `z` correspond up to inverse units.** -/
theorem dotProduct_shift_mul_eq_one {c e c' e' : Fin 2 × Fin N → A} (hk : k + 1 ≤ a)
    (hkN : k + 1 < N) (hb : IsStepBasis M k c e) (hb' : IsStepBasis L l c' e')
    (h₀ : L.member l = (M.member k).comap (shift A N))
    (h₁ : L.member (l + 1) = (M.member (k + 1)).comap (shift A N)) :
    (c' ⬝ᵥ shiftUp A N e) * (c ⬝ᵥ shift A N e') = 1 := by
  have h := hb'.2.2.2 _ (mem_of_shiftUp hk hkN h₁ hb.1)
  rw [h₀, Submodule.mem_comap, map_sub, map_smul, shift_shiftUp_of_mem hk hkN hb.1] at h
  have h' := hb.2.2.1 _ h
  rw [dotProduct_sub, dotProduct_smul, hb.2.1, smul_eq_mul, sub_eq_zero] at h'
  exact h'.symm

omit hk hkN h in
/-- Bases of the same step correspond up to inverse units. -/
theorem dotProduct_mul_eq_one {c e c' e' : Fin 2 × Fin N → A} (hb : IsStepBasis M k c e)
    (hb' : IsStepBasis L l c' e') (h₀ : L.member l = M.member k)
    (h₁ : L.member (l + 1) = M.member (k + 1)) : (c' ⬝ᵥ e) * (c ⬝ᵥ e') = 1 := by
  have h := hb'.2.2.2 e (h₁.symm ▸ hb.1)
  rw [h₀] at h
  have h' := hb.2.2.1 _ h
  rw [dotProduct_sub, dotProduct_smul, hb.2.1, smul_eq_mul, sub_eq_zero] at h'
  exact h'.symm

end Chain

variable {n : ℕ} {hn : n ≤ N} {U : ChartSet n}

/-- The annihilators of the members of a base change of a universal chain are spanned by base
changes of annihilators. -/
theorem mem_span_annihilator_of_mem_map (χ : chartOverlap hn U →+* A) (k : ℕ)
    {c : Fin 2 × Fin N → A}
    (hc : c ∈ annihilatorVectors (((chartChain hn U).map χ).member k)) :
    c ∈ Submodule.span A
      ((χ ∘ ·) '' (annihilatorVectors ((chartChain hn U).member k) : Set _)) := by
  obtain ⟨m, f, M, hM⟩ := exists_isFramed_member_chartChain hn U k
  rw [Chain.member_map, annihilatorVectors_eq_span (hM.coordMap χ)] at hc
  refine Submodule.span_mono ?_ hc
  rintro _ ⟨q, rfl⟩
  exact ⟨frameForm M f q, (annihilatorVectors_eq_span hM).ge (Submodule.subset_span ⟨q, rfl⟩),
    comp_frameForm χ M f q⟩

/-- The members of a base change of a universal chain are spanned by base changes of members. -/
theorem mem_span_member_of_mem_map (χ : chartOverlap hn U →+* A) (k : ℕ)
    {x : Fin 2 × Fin N → A} (hx : x ∈ ((chartChain hn U).map χ).member k) :
    x ∈ Submodule.span A ((χ ∘ ·) '' ((chartChain hn U).member k : Set _)) := by
  rw [Chain.member_map] at hx
  exact hx

section Weight

variable {P : Type} [Preorder P] {Z : GradedRingDiagram P} (d : ℤ) (w : Fin 2 → ℤ) {V : P}
  {v : Fin 2 × Fin N → Z.ring V} {k : ℤ}

/-- Moving up raises the weights of sections by `d`. -/
theorem shiftUp_mem_piece (hv : ∀ x, v x ∈ Z.piece V (k - torusWeight d w x))
    (x : Fin 2 × Fin N) : shiftUp _ N v x ∈ Z.piece V (k + d - torusWeight d w x) := by
  obtain ⟨b, j⟩ := x
  rw [shiftUp_apply]
  split_ifs with hj
  · exact zero_mem _
  · convert hv (b, ⟨(j : ℕ) - 1, by omega⟩) using 2
    simp only [torusWeight]
    push_cast [show 1 ≤ (j : ℕ) by omega]
    ring

/-- Moving up lowers the weights of forms by `d`. -/
theorem shiftUp_mem_piece_dual (hv : ∀ x, v x ∈ Z.piece V (k - -torusWeight d w x))
    (x : Fin 2 × Fin N) : shiftUp _ N v x ∈ Z.piece V (k + -d - -torusWeight d w x) := by
  obtain ⟨b, j⟩ := x
  rw [shiftUp_apply]
  split_ifs with hj
  · exact zero_mem _
  · convert hv (b, ⟨(j : ℕ) - 1, by omega⟩) using 2
    simp only [torusWeight]
    push_cast [show 1 ≤ (j : ℕ) by omega]
    ring

/-- `z` lowers the weights of sections by `d`. -/
theorem shift_mem_piece (hv : ∀ x, v x ∈ Z.piece V (k - torusWeight d w x))
    (x : Fin 2 × Fin N) : shift _ N v x ∈ Z.piece V (k + -d - torusWeight d w x) := by
  obtain ⟨b, j⟩ := x
  by_cases hj : (j : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ hj]
    convert hv (b, ⟨(j : ℕ) + 1, hj⟩) using 2
    simp only [torusWeight]
    push_cast
    ring
  · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt hj)]
    exact zero_mem _

/-- `z` raises the weights of forms by `d`. -/
theorem shift_mem_piece_dual (hv : ∀ x, v x ∈ Z.piece V (k - -torusWeight d w x))
    (x : Fin 2 × Fin N) : shift _ N v x ∈ Z.piece V (k + d - -torusWeight d w x) := by
  obtain ⟨b, j⟩ := x
  by_cases hj : (j : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ hj]
    convert hv (b, ⟨(j : ℕ) + 1, hj⟩) using 2
    simp only [torusWeight]
    push_cast
    ring
  · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt hj)]
    exact zero_mem _

end Weight

end CautisKamnitzer

end
