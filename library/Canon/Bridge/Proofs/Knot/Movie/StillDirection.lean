import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent

/-!
# Directions where a cobordism is at rest

Where a cobordism is the product over its first link, near a point of that link at all times, the
two end links run through the point in the same direction.

## Main results

* `Canon.LinkCobordism.sameRay_deriv_of_still`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Near a point at which a cobordism rests from time `0` to time `1` its two end links run in
the same direction. -/
theorem sameRay_deriv_of_still {i : Fin L₀.numComponents} {j : Fin L₁.numComponents} {a b : ℝ}
    (hab : L₁.curve j b = L₀.curve i a)
    (hstill : ∀ᶠ y in 𝓝 (L₀.curve i a), ∀ t ∈ Icc (0 : ℝ) 1,
      (y, t) ∈ T.carrier ↔ y ∈ L₀.image) :
    SameRay ℝ (deriv (L₀.curve i) a) (deriv (L₁.curve j) b) := by
  set x := L₀.curve i a with hx
  set v := deriv (L₀.curve i) a with hv
  have hxi : x ∈ L₀.image := mem_iUnion.2 ⟨i, a, rfl⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ T.carrier := fun t ht =>
    (hstill.self_of_nhds t ht).2 hxi
  have hsmooth : HasDerivAt (L₀.curve i) v a :=
    (((L₀.smooth i).differentiable (by simp)) a).hasDerivAt
  have hev : ∀ᶠ s in 𝓝 a, L₀.curve i s ∈ L₀.image ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (L₀.curve i s, t) ∈ T.carrier ↔ L₀.curve i s ∈ L₀.image :=
    (hsmooth.continuousAt.tendsto.eventually hstill).mono fun s hs =>
      ⟨mem_iUnion.2 ⟨i, s, rfl⟩, hs⟩
  have hhor : ∀ t ∈ Icc (0 : ℝ) 1, ((v, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ tangentSpan
      T.carrier (x, t) :=
    fun t ht => mem_tangentSpan_of_eventually (γ := fun s => (L₀.curve i s, t))
      (hsmooth.prodMk (hasDerivAt_const a t)) (hev.mono fun s hs => (hs.2 t ht).2 hs.1)
  have hup : ∀ t ∈ Icc (0 : ℝ) 1,
      ((0, 1) : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ tangentSpan T.carrier (x, t) := fun t ht =>
    mem_tangentSpan_of_hasDerivWithinAt (γ := fun τ : ℝ => (x, τ)) (A := Icc 0 1)
      ((hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _))
      ((uniqueDiffOn_Icc one_pos t ht).accPt) fun τ hτ => hmem τ hτ
  obtain ⟨form, hcont, halt, hnd, hiff⟩ := T.exists_form
  obtain ⟨w₀, hw₀, hpos₀⟩ := T.slice_zero.2 i a
  obtain ⟨w₁, hw₁, hpos₁⟩ := T.slice_one.2 j b
  rw [hab] at hpos₁
  have hv0 : ((v, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) ≠ 0 :=
    (T.linearIndependent_of_isPositiveFrame hpos₀).ne_zero 1
  have hli : LinearIndependent ℝ ![((0, 1) : EuclideanSpace ℝ (Fin 3) × ℝ), (v, 0)] := by
    rw [LinearIndependent.pair_iff]
    intro c k h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp at h₁ h₂
    refine ⟨h₂, ?_⟩
    rcases h₁ with h₁ | h₁
    · exact h₁
    · exact absurd (by rw [h₁]; rfl) hv0
  set f : ℝ → ℝ := fun t => form (x, t) (0, 1) (v, 0)
  have hf : ContinuousOn f (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => form (x, t)) (Icc 0 1) :=
      hcont.comp (by fun_prop) fun t ht => hmem t ht
    exact (h1.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht =>
    hnd _ (hmem t ht) _ (hup t ht) _ (hhor t ht) hli
  -- positive at time zero
  have hf₀ : 0 < f 0 := by
    have h01 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
    refine lt_of_not_ge fun hle => ?_
    have hneg : T.IsPositiveFrame (x, 0) (0, 1) (-v, 0) := by
      have e : ((-v, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) = (-1 : ℝ) • (v, 0) := by simp
      refine (hiff _ _ _).2 ⟨hmem 0 h01, hup 0 h01, ?_, ?_⟩
      · rw [e]
        exact Submodule.smul_mem _ _ (hhor 0 h01)
      · rw [e, map_smul, smul_eq_mul]
        have := lt_of_le_of_ne hle (hne 0 h01)
        simp only [f] at this
        linarith
    obtain ⟨k, hk, he⟩ :=
      T.exists_pos_smul_of_isPositiveFrame hpos₀ hneg hw₀ zero_lt_one
    have he' : ((1 + k) : ℝ) • v = 0 := by rw [add_smul, one_smul, ← he, add_neg_cancel]
    rcases smul_eq_zero.1 he' with h | h
    · exact hk.not_ge ((le_add_of_nonneg_left zero_le_one).trans_eq h)
    · exact hv0 (by rw [h]; rfl)
  -- hence positive at time one
  have hf₁ : 0 < f 1 := by
    refine lt_of_not_ge fun hle => ?_
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' zero_le_one hf ⟨hle, hf₀.le⟩
    exact hne t ht ht'
  have h11 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨k, hk, he⟩ := T.exists_pos_smul_of_isPositiveFrame
    ((hiff _ _ _).2 ⟨hmem 1 h11, hup 1 h11, hhor 1 h11, hf₁⟩) hpos₁ zero_lt_one hw₁
  rw [he]
  exact SameRay.sameRay_pos_smul_right v hk

end Canon.LinkCobordism

end
