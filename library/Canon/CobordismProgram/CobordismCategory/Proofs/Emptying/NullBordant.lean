import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.NearbyFibres
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.RegularPoints
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Reverse
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Turn

/-!
# Regular fibres of members joined to the empty one

Any two regular fibres of a member are bordant, and along a path of members the class of a regular
fibre is locally constant.  So all regular fibres of a member joined to the empty one are bordant
to the empty member.

## Main results

* `CobordismProgram.Emptying.isBordant_flatten`, `isBordant_flatten_emptyMember`.
* `CobordismProgram.Emptying.IsSliced.exists_isBordant_empty_near`: for families.
-/

open Set Filter Metric
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η τ : E} {m : Member D}

/-- Any two regular fibres of a member are bordant. -/
theorem isBordant_flatten (hm : IsSliced D d Y fun _ : PUnit ↦ m) (hηY : η ∈ Y) (hη : ‖η‖ = 1)
    (hτY : τ ∈ Y) (hτ : ‖τ‖ = 1) (hτη : ⟪τ, η⟫_ℝ = 0) {z z' : E} (hz : z ∈ Y) (hz' : z' ∈ Y)
    (hreg : IsRegular Y z m) (hreg' : IsRegular Y z' m) :
    IsBordant D d Y η (fun _ : PUnit ↦ flatten Y z m) fun _ ↦ flatten Y z' m := by
  have hητ : ⟪η, τ⟫_ℝ = 0 := by rw [real_inner_comm, hτη]
  let v : ({0} : Set ℝ) → Member D := fun _ ↦ m
  have hv : IsSliced D d Y v := hm.comp (ContinuousMap.const _ PUnit.unit)
  let o : ({0} : Set ℝ) := ⟨0, rfl⟩
  obtain ⟨ε, hε, hnear⟩ :=
    hv.exists_isBordant_flatten_near (convex_singleton 0) hηY hη o hz hreg
  obtain ⟨ε', hε', hnear'⟩ :=
    hv.exists_isBordant_flatten_near (convex_singleton 0) hηY hη o hz' hreg'
  obtain ⟨z₁, hz₁, z₁', hz₁', hd₁, hd₁', hΔ, hseg⟩ :=
    exists_segment hm.isFamily PUnit.unit hηY hη hz hz' (lt_min hε hε')
  obtain ⟨hr₁, hb₁⟩ := hnear z₁ hz₁ (hd₁.trans_le (min_le_left _ _))
  obtain ⟨hr₁', hb₁'⟩ := hnear' z₁' hz₁' (hd₁'.trans_le (min_le_right _ _))
  have h₁ : IsBordant D d Y η (fun _ : PUnit ↦ flatten Y z₁ m) fun _ ↦ flatten Y z m :=
    hb₁ (ContinuousMap.const _ o) fun _ ↦ by simpa using hε
  have h₁' : IsBordant D d Y η (fun _ : PUnit ↦ flatten Y z₁' m) fun _ ↦ flatten Y z' m :=
    hb₁' (ContinuousMap.const _ o) fun _ ↦ by simpa using hε'
  have hR : IsRegular Y z₁ m := hr₁ o (by simpa using hε)
  have hR' : IsRegular Y z₁' m := hr₁' o (by simpa using hε')
  have h₂ : IsBordant D d Y η (fun _ : PUnit ↦ flatten Y z₁ m) fun _ ↦ flatten Y z₁' m := by
    rcases lt_or_gt_of_ne hΔ with h | h
    · refine (IsBordant.segment hm hηY hη hz₁' hz₁ ?_ (fun _ ↦ hR') (fun _ ↦ hR)
        fun _ e he hs ↦ ?_).symm hηY hη hτY hτ hητ
      · rw [inner_sub_right] at h ⊢
        linarith
      · have h := hseg e he (segment_symm ℝ z₁' z₁ ▸ hs)
        rwa [← neg_sub z₁, ← neg_one_smul ℝ (z₁ - z₁'), Submodule.span_singleton_smul_eq
          (isUnit_one.neg)] at h
    · exact IsBordant.segment hm hηY hη hz₁ hz₁' h (fun _ ↦ hR) (fun _ ↦ hR')
        fun _ e he hs ↦ hseg e he hs
  exact (h₁.symm hηY hη hτY hτ hητ).trans (h₂.trans h₁' hηY hη) hηY hη

/-- The empty members form a sliced family. -/
theorem isSliced_emptyMember {P : Type} [TopologicalSpace P] :
    IsSliced D d Y fun _ : P ↦ emptyMember D :=
  ⟨IsFamily.empty, fun _ _ ↦ ⟨0, Eventually.of_forall fun _ e he ↦ by
    simp [carrier_emptyMember] at he⟩⟩

/-- The regular fibres of a member joined to the empty one are bordant to the empty member. -/
theorem isBordant_flatten_emptyMember {γ : unitInterval → Member D} (hγ : IsSliced D d Y γ)
    (hγ₁ : γ 1 = emptyMember D) (hηY : η ∈ Y) (hη : ‖η‖ = 1) (hτY : τ ∈ Y) (hτ : ‖τ‖ = 1)
    (hτη : ⟪τ, η⟫_ℝ = 0) {z : E} (hz : z ∈ Y) (hreg : IsRegular Y z (γ 0)) :
    IsBordant D d Y η (fun _ : PUnit ↦ flatten Y z (γ 0)) fun _ ↦ emptyMember D := by
  have hητ : ⟪η, τ⟫_ℝ = 0 := by rw [real_inner_comm, hτη]
  let A : Set unitInterval := {t | ∀ w ∈ Y, IsRegular Y w (γ t) →
    IsBordant D d Y η (fun _ : PUnit ↦ flatten Y w (γ t)) fun _ ↦ emptyMember D}
  have hloc : ∀ t₀, ∀ᶠ t in 𝓝 t₀, (t ∈ A ↔ t₀ ∈ A) := fun t₀ ↦ by
    obtain ⟨z₀, hz₀, -, hreg₀⟩ :=
      exists_isRegular_dist_lt hγ.isFamily t₀ Y Y.zero_mem one_pos
    obtain ⟨ε, hε, hnear⟩ := hγ.exists_isBordant_flatten_near (C := Set.Icc (0 : ℝ) 1)
      (convex_Icc _ _) hηY hη t₀ hz₀ hreg₀
    obtain ⟨hr, hb⟩ := hnear z₀ hz₀ (by simpa using hε)
    have hmem : ∀ t, IsSliced D d Y fun _ : PUnit ↦ γ t :=
      fun t ↦ hγ.comp (ContinuousMap.const _ t)
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    have hb' : IsBordant D d Y η (fun _ : PUnit ↦ flatten Y z₀ (γ t))
        fun _ ↦ flatten Y z₀ (γ t₀) := hb (ContinuousMap.const _ t) fun _ ↦ ht
    refine ⟨fun h w hw hwr ↦ ?_, fun h w hw hwr ↦ ?_⟩
    · exact ((isBordant_flatten (hmem t₀) hηY hη hτY hτ hτη hw hz₀ hwr hreg₀).trans
        (hb'.symm hηY hη hτY hτ hητ) hηY hη).trans (h z₀ hz₀ (hr t ht)) hηY hη
    · exact ((isBordant_flatten (hmem t) hηY hη hτY hτ hτη hw hz₀ hwr (hr t ht)).trans
        hb' hηY hη).trans (h z₀ hz₀ hreg₀) hηY hη
  have hone : (1 : unitInterval) ∈ A := fun w _ _ ↦ by
    simp only [hγ₁, flatten_emptyMember]
    exact IsBordant.refl isSliced_emptyMember fun _ _ _ _ ↦ rfl
  have hA : IsClopen A :=
    ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t₀ h₀ ↦
      (hloc t₀).mono fun t ht h ↦ h₀ (ht.1 h)),
    isOpen_iff_mem_nhds.2 fun t₀ h₀ ↦ (hloc t₀).mono fun t ht ↦ ht.2 h₀⟩
  have h := hA.eq_univ ⟨1, hone⟩
  exact (h.ge (mem_univ 0)) z hz hreg

/-- Near a regular point and a parameter of a family whose member there is joined to the empty
one the fibres are regular and, as a family of parameters, bordant to the empty member. -/
theorem IsSliced.exists_isBordant_empty_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set F} {v : C → Member D} (hv : IsSliced D d Y v) (hC : Convex ℝ C) (hηY : η ∈ Y)
    (hη : ‖η‖ = 1) (hτY : τ ∈ Y) (hτ : ‖τ‖ = 1) (hτη : ⟪τ, η⟫_ℝ = 0) (s₀ : C)
    {γ : unitInterval → Member D} (hγ : IsSliced D d Y γ) (hγ₀ : γ 0 = v s₀)
    (hγ₁ : γ 1 = emptyMember D) {z₀ : E} (hz₀ : z₀ ∈ Y) (hreg : IsRegular Y z₀ (v s₀)) :
    ∃ ε > 0, ∀ z ∈ Y, dist z z₀ < ε → (∀ s, dist s s₀ < ε → IsRegular Y z (v s)) ∧
      ∀ {P' : Type} [TopologicalSpace P'] (φ : C(P', C)), (∀ x, dist (φ x) s₀ < ε) →
        IsBordant D d Y η (fun x ↦ Emptying.flatten Y z (v (φ x))) fun _ ↦ emptyMember D := by
  obtain ⟨ε, hε, hnear⟩ := hv.exists_isBordant_flatten_near hC hηY hη s₀ hz₀ hreg
  refine ⟨ε, hε, fun z hz hd ↦ ⟨(hnear z hz hd).1, fun {P'} _ φ hφ ↦ ?_⟩⟩
  have h₀ := isBordant_flatten_emptyMember hγ hγ₁ hηY hη hτY hτ hτη hz₀ (hγ₀ ▸ hreg)
  rw [hγ₀] at h₀
  exact ((hnear z hz hd).2 φ hφ).trans (h₀.comp (ContinuousMap.const P' PUnit.unit)) hηY hη

end CobordismProgram.Emptying
