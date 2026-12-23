/-
The directions of the segments between pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Layout
import Canon.Lemmas.DefectTQFT.FRS.Existence.Sides

/-!
# Directions of segments

On the boundary the slots of the pieces go forwards, so the two ends of a segment there are one
slot going out and one coming in, and its colours agree by the label of the segment.

## Main results

* `DefectTQFT.FRS.exists_directions`: the directions.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- The segments between pieces can be directed as the slots ask, if those inside lead from a slot
going out to one coming in. -/
theorem exists_directions {c : BoundaryCollar X.carrier} {G P : Set X.carrier} {ι : Type}
    {n : ι → ℕ} {D' : ι → Net.Disc X.carrier} {θ' : ∀ i, Fin (n i) → ℝ → ℝ}
    {U : ι → Set X.carrier} {B : ι → Set X.Bulk} {q : ι → X.carrier}
    (F' : ∀ i, Piece c G (U i) (B i) (q i) (D' i) (θ' i))
    (hstar' : ∀ i, Net.IsStar G (D' i) (θ' i))
    (hline : ∀ x ∈ G \ P, ∃ (W : Net.Disc X.carrier) (t : ℝ), W.centrePt = x ∧
      Net.IsStar G W ![fun _ => t, fun _ => t + π])
    (hP : range X.bdryPt ⊆ P)
    {S : Type} {γ₀ : S → ℝ → X.carrier} {slot : S × Bool → Σ i, Fin (n i)}
    (hcuts : Net.IsCuts G P D' θ' (fun i => (F' i).a) γ₀ slot)
    (hinside : ∀ σ, (∀ s ∈ Icc (0 : ℝ) 1, γ₀ σ s ∉ (𝓡∂ 2).boundary X.carrier) →
      (F' (slot (σ, true)).1).out (slot (σ, true)).2 =
        !(F' (slot (σ, false)).1).out (slot (σ, false)).2) :
    ∃ f : S → Bool, (∀ σ e, (F' (slot (σ, xor e (f σ))).1).out (slot (σ, xor e (f σ))).2 = !e) ∧
      (∀ σ, (∀ s ∈ Icc (0 : ℝ) 1, γ₀ σ (if f σ then 1 - s else s) ∈
          (𝓡∂ 2).boundary X.carrier \ range X.bdryPt) ∨
        ∀ s ∈ Icc (0 : ℝ) 1, γ₀ σ (if f σ then 1 - s else s) ∉ (𝓡∂ 2).boundary X.carrier) ∧
      ∀ σ e e', (F' (slot (σ, e)).1).col (slot (σ, e)).2 =
        (F' (slot (σ, e')).1).col (slot (σ, e')).2 := by
  classical
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hsides : ∀ σ, (∀ s ∈ Icc (0 : ℝ) 1,
      γ₀ σ s ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt) ∨
        ∀ s ∈ Icc (0 : ℝ) 1, γ₀ σ s ∉ (𝓡∂ 2).boundary X.carrier := by
    intro σ
    have hin : γ₀ σ '' Icc 0 1 ⊆ G \ P := image_subset_iff.2 fun s hs =>
      (connectedComponentIn_subset _ _ (hcuts.subset σ s hs) :)
    by_cases h : (γ₀ σ '' Icc 0 1 ∩ (𝓡∂ 2).boundary X.carrier).Nonempty
    · refine Or.inl fun s hs => ⟨Net.subset_boundary_of_isPreconnected hline
        (isPreconnected_Icc.image _ (hcuts.smooth σ).continuousOn) hin h (mem_image_of_mem _ hs),
        fun hq => (hin (mem_image_of_mem _ hs)).2 (hP hq)⟩
    · exact Or.inr fun s hs hb => h ⟨_, mem_image_of_mem _ hs, hb⟩
  have hone : ∀ σ, (F' (slot (σ, true)).1).out (slot (σ, true)).2 =
      !(F' (slot (σ, false)).1).out (slot (σ, false)).2 := by
    intro σ
    rcases hsides σ with hb | hi
    · refine (Bool.eq_not_iff).2 fun heq => ?_
      have hfor : ∀ e, ∃ t > (0 : ℝ), c.IsForward X.orientation (c.push (γ₀ σ (level e)))
          (((if (F' (slot (σ, e)).1).out (slot (σ, e)).2 then (1 : ℝ) else -1) *
            (-outward e / t)) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ₀ σ) (Icc 0 1) (level e)
              (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) := by
        intro e
        obtain ⟨t, ht, hv⟩ := exists_velocity_slot F' hstar' hcuts σ e
        refine ⟨t, ht, ?_⟩
        have hp : (F' (slot (σ, e)).1).pt (slot (σ, e)).2 = c.push (γ₀ σ (level e)) := by
          rw [(F' _).pt_eq, hcuts.point σ e]
        have hfw := (F' (slot (σ, e)).1).out_boundary (slot (σ, e)).2
          (hcuts.point σ e ▸ (hb _ (hlev e)).1)
        have hw : ∀ a : ℝ, (a * (-outward e / t)) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ₀ σ)
            (Icc 0 1) (level e) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
            a • (F' (slot (σ, e)).1).vec (slot (σ, e)).2 := fun a => by
          erw [mul_smul, div_eq_inv_mul, mul_smul, hv, inv_smul_smul₀ ht.ne']
          rfl
        rw [hw]
        revert hfw
        generalize (F' (slot (σ, e)).1).pt (slot (σ, e)).2 = y at hp ⊢
        subst hp
        exact id
      obtain ⟨t, ht, h0⟩ := hfor false
      obtain ⟨t', ht', h1⟩ := hfor true
      rw [heq] at h1
      refine c.not_forward_ends X.orientation (hcuts.smooth σ) (hcuts.regular σ)
        (fun s hs => (hb s hs).1) ?_ h0 h1
      have h01 : -outward false / t * (-outward true / t') < 0 := by
        rw [div_mul_div_comm]
        exact div_neg_of_neg_of_pos (by simp [outward]) (mul_pos ht ht')
      generalize (F' (slot (σ, false)).1).out (slot (σ, false)).2 = o at *
      cases o <;> simpa using h01
    · exact hinside σ hi
  set f : S → Bool := fun σ => !(F' (slot (σ, false)).1).out (slot (σ, false)).2 with hf
  have hI : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, (if f σ then 1 - s else s) ∈ Icc (0 : ℝ) 1 := fun σ s hs => by
    split_ifs
    exacts [⟨by linarith [hs.2], by linarith [hs.1]⟩, hs]
  refine ⟨f, fun σ e => ?_, fun σ => (hsides σ).imp (fun h s hs => h _ (hI σ s hs))
    fun h s hs => h _ (hI σ s hs), fun σ e e' => ?_⟩
  · have key : ∀ b, (F' (slot (σ, b)).1).out (slot (σ, b)).2 =
        xor b ((F' (slot (σ, false)).1).out (slot (σ, false)).2) := fun b => by
      cases b
      · simp
      · simpa using hone σ
    rw [key, hf]
    cases e <;> simp
  · rcases hsides σ with hb | hi
    · set g : ℝ → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) := fun s =>
        if h : s ∈ Icc (0 : ℝ) 1 then ⟨γ₀ σ s, hb s h⟩ else ⟨γ₀ σ 0, hb 0 (by simp)⟩ with hg
      have hgI : ∀ s, ∀ h : s ∈ Icc (0 : ℝ) 1, g s = ⟨γ₀ σ s, hb s h⟩ := fun s h => dif_pos h
      have hgc : ContinuousOn g (Icc 0 1) :=
        Topology.IsInducing.subtypeVal.continuousOn_iff.2 <| (hcuts.smooth σ).continuousOn.congr
          fun s hs => congrArg Subtype.val (hgI s hs)
      have hconst : X.segmentLabel (g (level e)) = X.segmentLabel (g (level e')) :=
        X.isLocallyConstant_segmentLabel.apply_eq_of_isPreconnected
          (isPreconnected_Icc.image g hgc) (mem_image_of_mem _ (hlev e))
          (mem_image_of_mem _ (hlev e'))
      rw [hgI _ (hlev e), hgI _ (hlev e')] at hconst
      rw [(F' _).col_boundary _ ⟨_, hb _ (hlev e)⟩ (hcuts.point σ e),
        (F' _).col_boundary _ ⟨_, hb _ (hlev e')⟩ (hcuts.point σ e'), hconst]
    · rw [(F' _).col_interior _ fun h => hi _ (hlev e) (hcuts.point σ e ▸ h),
        (F' _).col_interior _ fun h => hi _ (hlev e') (hcuts.point σ e' ▸ h)]

end DefectTQFT.FRS

end
