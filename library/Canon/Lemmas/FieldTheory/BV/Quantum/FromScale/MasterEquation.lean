/-
The master equation along the flow of interactions.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Support
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Local
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.Avoid
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.DefectFlow
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Cutoff

/-!
# The flow keeps the master equation

If an interaction solves the master equation for a kernel `K`, then the interaction to which it
flows by `P` solves it for `K - Q P`.  For compact supports the defect of the master equation flows
like an observable.  In general the interaction is cut off far from the points in question: the
defect of the cut-off interaction starts far away and does not reach them.  In the same way a term
of the defect does not change along the flow when those of lower rank vanish at the start.

## Main results

* `BVTheory.exists_eqOver_masterDefect`: the defect is local.
* `BVTheory.IsInteractionLine.masterDefect_eq`: the lowest term of the defect is constant.
* `BVTheory.IsInteractionLine.masterDefect_eq_zero`: the master equation along the flow.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P K : Kernel E 2} {Q : FieldOp E}
  {C L : Set M}

/-- **The defect of the master equation is local**: over a compact set it sees an interaction whose
coefficients are confined over it only over a larger compact set. -/
theorem exists_eqOver_masterDefect (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hC : IsCompact C) (hL : IsCompact L) :
    ∃ C', IsCompact C' ∧ ∀ {i m : ℕ}, 0 < m → ∀ {A A' : Series E}, IsInteraction A →
      IsInteraction A' →
      (∀ j l, 2 * j + l ≤ 2 * i + m → IsConfinedOver (distSupport (A j l)) C L) →
      (∀ j l, 2 * j + l ≤ 2 * i + m → EqOver C' (A j l) (A' j l)) →
        EqOver C (masterDefect Q K A i m) (masterDefect Q K A' i m) := by
  obtain ⟨C', hC', h⟩ := exists_eqOver_flowField hK hKp hC hL
  refine ⟨C ∪ C', hC.union hC', fun {i m} hm {A A'} hA hA' hAL hAA' w hw hwC => ?_⟩
  rw [masterDefect_apply _ _ _ _ _ hw.1, masterDefect_apply _ _ _ _ _ hw.1]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_)
    (h hm hA hA' (fun j l hjl => hAL j l (weight_le_of_seriesRank_lt hjl))
      (fun j l hjl => (hAA' j l (weight_le_of_seriesRank_lt hjl)).mono subset_union_right) w hw hwC)
  exact hAA' i m le_rfl _ (hQ.isTestKernel_applyAt 1 b hw.parity) fun x hx =>
    have ⟨p, hp⟩ := hwC x (tsupport_parity_subset w (hQ.tsupport_applyAt 1 b hw.parity.1 hx))
    ⟨p, .inl hp⟩

/-- **The lowest term of the defect does not flow**: on a line of the flow of interactions with
kernel `P` a term of the defect for the kernel `K - t Q P` is the same at all times if the terms of
lower rank vanish at the start. -/
theorem IsInteractionLine.masterDefect_eq {γ : ℝ → Series E} (hγ : IsInteractionLine P γ)
    (hQ : IsFieldOperator 1 Q) (hP : IsContractionKernel P) (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
    {i m : ℕ} (hm : 0 < m) (h0 : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → 0 < l →
      ∀ w : Kernel E l, IsTestKernel w → masterDefect Q K (γ 0) j l w = 0) (t : ℝ)
    {w : Kernel E m} (hw : IsTestKernel w) :
    masterDefect Q (K - t • ∑ b, applyAt 1 Q b P) (γ t) i m w = masterDefect Q K (γ 0) i m w := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨hq, hqp, hqe⟩ := hP.sum_applyAt hQ
  set qP : Kernel E 2 := ∑ b, applyAt 1 Q b P with hqP
  have hKs : ∀ s : ℝ, IsSmoothKernel (K - s • qP) := fun s => by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hK.add (hq.const_smul _)
  have hKsp := isProper_sub_smul hKp hqp
  have hA := hγ.isInteraction 0
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le (2 * i + m)
  obtain ⟨C, hC, hwC⟩ := exists_meets_compact hw.2 hm
  -- the defect at the time `t` is local
  choose L hL hconf using fun b : s₀ =>
    exists_isConfinedOver_interactionLine hP hA.hasProperSupport b.1 hC
  obtain ⟨C', hC', hloc⟩ := exists_eqOver_masterDefect hQ (hKs t) (hKsp t) hC (isCompact_iUnion hL)
  choose D hD hline using fun b : s₀ =>
    exists_eqOver_interactionLine hP hA.hasProperSupport b.1 hC'
  -- a defect that starts far away stays away
  obtain ⟨F, hF, havoid⟩ :=
    exists_avoids (S := tsupport P) hP.isProper hA.hasProperSupport (i, m) hC
  obtain ⟨F₁, hF₁, hFF₁⟩ := exists_compact_superset (hF.union hC)
  choose G hG hconf₀ using fun b : s₀ =>
    exists_isConfinedOver (S := distSupport (γ 0 b.1.1 b.1.2)) (hA.hasProperSupport b.1.1 b.1.2) hF₁
  obtain ⟨F', hF', hloc₀⟩ := exists_eqOver_masterDefect hQ hK hKp hF₁ (isCompact_iUnion hG)
  -- the cut-off interaction and its flow
  obtain ⟨A', hA', hAc, hAs, hAA'⟩ :=
    hA.exists_hasCompactSupportIn (hF'.union (isCompact_iUnion hD))
  obtain ⟨γ', rfl, hγ', hγc, hdγ'⟩ := exists_interactionPath hP hA' fun j l =>
    ⟨hA'.isDistribution j l, hAc j l, hA'.isSymmetric j l, hA'.isOfDegree j l⟩
  have hover : ∀ {B : Set M}, B ⊆ F' ∪ ⋃ b, D b → ∀ b : ℕ × ℕ,
      EqOver B (γ 0 b.1 b.2) (γ' 0 b.1 b.2) := fun hB b v hv hvB =>
    (hAA' _ _ v hv.1 fun x hx => (hvB x hx).imp fun _ h => hB h).symm
  have hdef : ∀ s j l, masterDefect Q (K - s • qP) (γ' s) j l ∈ observableTerms E l univ 1 :=
    fun s j => (isClassicalObservable_masterDefect hQ (hKs s) (fun x α h => by
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hKe x α h, hqe x α h, smul_zero,
        sub_zero]) (fun j => isClassicalObservable_of_coeff (hγc s j)) j).coeff
  -- the defect without its last term at the start
  let η : ℝ → Series E := fun s => masterDefect Q (K - s • qP) (γ' s) -
    Pi.single i (Pi.single m (masterDefect Q K (γ' 0) i m))
  have hη : ∀ s j l, η s j l ∈ observableTerms E l univ 1 := fun s j l => by
    refine Submodule.sub_mem _ (hdef s j l) ?_
    rcases eq_or_ne j i with rfl | hj
    · rcases eq_or_ne l m with rfl | hl
      · simpa using hdef 0 j l
      · simp [hl]
    · simp [hj]
  have hlow : ∀ s j l, seriesRank (j, l) < seriesRank (i, m) →
      η s j l = masterDefect Q (K - s • qP) (γ' s) j l := fun s j l h => by
    rcases eq_or_ne j i with rfl | hj
    · have hl : l ≠ m := fun hl => by simp [hl] at h
      simp [η, hl]
    · simp [η, hj]
  have hlast : ∀ s, η s i m =
      masterDefect Q (K - s • qP) (γ' s) i m - masterDefect Q K (γ' 0) i m := fun s => by simp [η]
  have hstart : ∀ {j l}, 0 < l → 2 * j + l ≤ 2 * i + m →
      EqOver F₁ (masterDefect Q K (γ 0) j l) (masterDefect Q K (γ' 0) j l) := fun hl hb =>
    hloc₀ hl hA hA' (fun j l hjl => (hconf₀ ⟨(j, l), hs₀ _ (hjl.trans hb)⟩).mono
      (subset_iUnion G _)) fun j l _ => hover subset_union_left (j, l)
  suffices h : η t i m w = 0 by
    rw [hlast, Pi.sub_apply, sub_eq_zero] at h
    rw [hloc hm (hγ.isInteraction t) (hγ' t) (fun j l hjl => (hconf ⟨(j, l), hs₀ _ hjl⟩ γ hγ
        (fun _ => subset_rfl) t).mono (subset_iUnion L _)) (fun j l hjl =>
      hline ⟨(j, l), hs₀ _ hjl⟩ γ γ' hγ ⟨hγ', hdγ'⟩ (fun _ => subset_rfl) (fun b _ =>
        hover ((subset_iUnion D _).trans subset_union_right) b) t) w hw hwC, h]
    exact (hstart hm le_rfl w hw fun x hx => (hwC x hx).imp fun _ hp =>
      interior_subset (hFF₁ (.inr hp))).symm
  refine (hη t i m).1.apply_eq_zero_of_disjoint (disjoint_left.2 fun z hz hzF => ?_)
  obtain ⟨p, hp⟩ := hwC z hz
  refine havoid P subset_rfl γ' η (fun b => hAs b.1 b.2) hγ' hdγ' (fun s j l => (hη s j l).1)
    (fun j l hjl hl v hv s => ?_) (fun b hb x hx q hq => ?_) t z hzF p hp
  · have h := (hasDerivAt_masterDefect hP hγ' hγc hdγ' hQ hK hKp hKe j hl hv s).sub_const
      ((Pi.single i (Pi.single m (masterDefect Q K (γ' 0) i m)) : Series E) j l v)
    rw [← flowOperator_congr (hγ' s) fun j' l' h => hlow s j' l' (h.trans_le hjl), flowOperator,
      onSmooth_apply _ hv.1] at h
    exact h
  rcases hb.lt_or_eq with hb | hb
  · rw [hlow 0 b.1 b.2 hb] at hx
    refine notMem_distSupport (W := (fun z : Fin b.2 → M => z q) ⁻¹' interior F₁)
      (isOpen_interior.preimage (continuous_apply q)) (hFF₁ (.inl hq)) (fun v hv hvF => ?_) hx
    rw [zero_smul, sub_zero, ← hstart (Fin.pos q) (weight_le_of_seriesRank_lt hb) v hv fun z hz =>
      ⟨q, interior_subset (hvF hz)⟩, h0 b.1 b.2 hb (Fin.pos q) v hv]
  · obtain rfl := seriesRank_injective hb
    rw [hlast, zero_smul, sub_zero, sub_self, distSupport_zero] at hx
    exact hx

/-- **The flow keeps the master equation**: on a line of the flow of interactions with kernel `P`
that starts at a solution for the kernel `K` the interaction at the time `t` is a solution for
`K - t Q P`. -/
theorem IsInteractionLine.masterDefect_eq_zero {γ : ℝ → Series E} (hγ : IsInteractionLine P γ)
    (hQ : IsFieldOperator 1 Q) (hP : IsContractionKernel P) (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
    (h0 : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → masterDefect Q K (γ 0) i m w = 0)
    (t : ℝ) (i : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel E m} (hw : IsTestKernel w) :
    masterDefect Q (K - t • ∑ b, applyAt 1 Q b P) (γ t) i m w = 0 :=
  (hγ.masterDefect_eq hQ hP hK hKp hKe hm (fun j l _ hl v hv => h0 j l hl v hv) t hw).trans
    (h0 i m hm w hw)

end BVTheory
