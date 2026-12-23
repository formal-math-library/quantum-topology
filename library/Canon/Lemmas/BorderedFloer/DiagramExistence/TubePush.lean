/-
Pushing a cone in a tube onto the part above a level.
-/
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pushing a cone onto the part above a level

A tube in a space with a height is a family of vertical lines over a compact base.  Add to the
part above the level `c` what lies in the tube above a floor which is `c` off the open core of
the base.  Pushing linearly along the lines carries this body onto the part above the level, the
floor and the rest of the level onto the level, and moves no point outside the tube.

## Main definitions

* `BorderedFloer.IsHeightTube`: tubes.
* `BorderedFloer.tubeBody`, `BorderedFloer.tubeFace`: the body and its face.

## Main results

* `BorderedFloer.IsHeightTube.exists_homeomorph_tubeBody`
* `BorderedFloer.IsHeightTube.isCompact_tubeBody`
-/

open Set Function

noncomputable section

namespace BorderedFloer

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {f : X → ℝ} {g : ℝ × E → X}
  {K B : Set E} {τ : E → ℝ} {c c' : ℝ}

/-- Lines over the compact base `K` up to the height `c'`, open over the core `B`. -/
structure IsHeightTube (f : X → ℝ) (g : ℝ × E → X) (K B : Set E) (c c' : ℝ) : Prop where
  /-- The level is inside. -/
  mem : c ∈ Ioo 0 c'
  /-- The base is compact. -/
  isCompact : IsCompact K
  /-- The core is in the base. -/
  subset : B ⊆ K
  /-- The lines are continuous. -/
  continuousOn : ContinuousOn g (Icc 0 c' ×ˢ K)
  /-- The lines are disjoint. -/
  injOn : InjOn g (Icc 0 c' ×ˢ K)
  /-- The parameter is the height. -/
  height : ∀ y ∈ Icc 0 c' ×ˢ K, f (g y) = y.1
  /-- The inside of the core is open. -/
  isOpen : IsOpen (g '' (Ioo 0 c' ×ˢ B))

/-- What lies above the level, with the part of the tube above the floor `τ`. -/
def tubeBody (f : X → ℝ) (g : ℝ × E → X) (K : Set E) (τ : E → ℝ) (c : ℝ) : Set X :=
  {q | c ≤ f q} ∪ g '' {y | y.2 ∈ K ∧ y.1 ∈ Icc (τ y.2) c}

/-- The floor with the rest of the level. -/
def tubeFace (f : X → ℝ) (g : ℝ × E → X) (K B : Set E) (τ : E → ℝ) (c : ℝ) : Set X :=
  ({q | f q = c} \ g '' ({c} ×ˢ B)) ∪ g '' {y | y.2 ∈ K ∧ y.1 = τ y.2}

namespace IsHeightTube

variable [T2Space E] (h : IsHeightTube f g K B c c') (hτc : ContinuousOn τ K)
  (hτ : ∀ z ∈ K, τ z ∈ Icc 0 c) (hτB : ∀ z ∈ K, z ∉ B → τ z = c)

include h hτc hτ in
/-- The body is compact. -/
theorem isCompact_tubeBody [CompactSpace X] (hf : Continuous f) :
    IsCompact (tubeBody f g K τ c) := by
  refine (isClosed_le continuous_const hf).isCompact.union
    (IsCompact.image_of_continuousOn ?_ (h.continuousOn.mono fun y hy =>
      ⟨⟨(hτ _ hy.1).1.trans hy.2.1, hy.2.2.trans h.mem.2.le⟩, hy.1⟩))
  have h1 : IsClosed ((Icc 0 c ×ˢ K) ∩ (fun y => y.1 - τ y.2) ⁻¹' Ici (0 : ℝ)) :=
    (continuousOn_fst.sub (hτc.comp continuousOn_snd fun _ hy => hy.2)).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod h.isCompact.isClosed) isClosed_Ici
  refine (isCompact_Icc.prod h.isCompact).of_isClosed_subset (s := Icc 0 c ×ˢ K) ?_ fun y hy =>
    ⟨⟨(hτ _ hy.1).1.trans hy.2.1, hy.2.2⟩, hy.1⟩
  convert h1 using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, mem_preimage, mem_Ici, sub_nonneg]
  exact ⟨fun hy => ⟨⟨⟨(hτ _ hy.1).1.trans hy.2.1, hy.2.2⟩, hy.1⟩, hy.2.1⟩,
    fun hy => ⟨hy.1.2, hy.2, hy.1.1.2⟩⟩

include h hτc hτ hτB in
/-- **The body is carried onto the part above the level, its face onto the level**, and nothing
outside the tube moves. -/
theorem exists_homeomorph_tubeBody [T2Space X] [CompactSpace X] (hf : Continuous f) :
    ∃ P : tubeBody f g K τ c ≃ₜ {q | c ≤ f q},
      (∀ x : tubeBody f g K τ c, (x : X) ∈ tubeFace f g K B τ c ↔ f (P x) = c) ∧
      ∀ x : tubeBody f g K τ c, (x : X) ∉ g '' (Icc 0 c' ×ˢ K) → (P x : X) = x := by
  classical
  obtain ⟨h0, hcc⟩ := h.mem
  set T : Set (ℝ × E) := Icc 0 c' ×ˢ K
  set A : Set (ℝ × E) := T ∩ (fun y => y.1 - τ y.2) ⁻¹' Ici (0 : ℝ)
  have hA : ∀ {y : ℝ × E}, y ∈ A ↔ (y.2 ∈ K ∧ y.1 ∈ Icc (τ y.2) c') := fun {y} => by
    simp only [A, T, mem_inter_iff, mem_prod, mem_Icc, mem_preimage, mem_Ici, sub_nonneg]
    exact ⟨fun hy => ⟨hy.1.2, hy.2, hy.1.1.2⟩,
      fun hy => ⟨⟨⟨(hτ _ hy.1).1.trans hy.2.1, hy.2.2⟩, hy.1⟩, hy.2.1⟩⟩
  have hAc : IsCompact A := by
    refine (isCompact_Icc.prod h.isCompact).of_isClosed_subset ?_ inter_subset_left
    exact (continuousOn_fst.sub
      (hτc.comp continuousOn_snd fun _ hy => hy.2)).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod h.isCompact.isClosed) isClosed_Ici
  have hden : ∀ z ∈ K, 0 < c' - τ z := fun z hz => by linarith [(hτ z hz).2]
  set lift : ℝ × E → ℝ × E := fun y =>
    (c + (y.1 - τ y.2) * ((c' - c) / (c' - τ y.2)), y.2)
  have hlift : ∀ y ∈ A, lift y ∈ Icc c c' ×ˢ K := fun y hy => by
    obtain ⟨hz, h1, h2⟩ := hA.1 hy
    have hd := hden _ hz
    refine ⟨⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h1)
      (div_nonneg (by linarith) hd.le)), ?_⟩, hz⟩
    calc c + (y.1 - τ y.2) * ((c' - c) / (c' - τ y.2))
        ≤ c + (c' - τ y.2) * ((c' - c) / (c' - τ y.2)) := by
          gcongr
      _ = c' := by field_simp; ring
  have hsubT : Icc c c' ×ˢ K ⊆ T := prod_mono (Icc_subset_Icc_left h0.le) Subset.rfl
  have hsubA : Icc c c' ×ˢ K ⊆ A := fun y hy =>
    hA.2 ⟨hy.2, (hτ _ hy.2).2.trans hy.1.1, hy.1.2⟩
  set P : X → X := fun q =>
    if hq : q ∈ g '' A then g (lift hq.choose) else q
  have hP : ∀ y ∈ A, P (g y) = g (lift y) := fun y hy => by
    have hq : g y ∈ g '' A := mem_image_of_mem g hy
    simp only [P, dif_pos hq]
    exact congrArg (g ∘ lift) (h.injOn hq.choose_spec.1.1 hy.1 hq.choose_spec.2)
  set U := g '' (Ioo 0 c' ×ˢ B)
  set K₀ : Set X := {q | c ≤ f q} \ U
  have hK₀ : IsClosed K₀ := (isClosed_le continuous_const hf).sdiff h.isOpen
  have hid : ∀ q ∈ K₀, P q = q := by
    rintro q ⟨hq, hqU⟩
    by_cases hm : q ∈ g '' A
    · obtain ⟨y, hy, rfl⟩ := hm
      obtain ⟨hz, h1, h2⟩ := hA.1 hy
      have hfy : c ≤ y.1 := h.height y hy.1 ▸ hq
      rw [hP y hy]
      refine congrArg g (Prod.ext ?_ rfl)
      show c + (y.1 - τ y.2) * ((c' - c) / (c' - τ y.2)) = y.1
      rcases h2.lt_or_eq with h2 | h2
      · have hB : y.2 ∉ B := fun hB => hqU ⟨y, ⟨⟨h0.trans_le hfy, h2⟩, hB⟩, rfl⟩
        have hc : c' - c ≠ 0 := by linarith
        rw [hτB _ hz hB, div_self hc]
        ring
      · have hd := (hden _ hz).ne'
        rw [h2]
        field_simp
        ring
    · simp only [P, dif_neg hm]
  have hbody : tubeBody f g K τ c = K₀ ∪ g '' A := by
    ext q
    constructor
    · rintro (hq | ⟨y, ⟨hz, h1, h2⟩, rfl⟩)
      · by_cases hU : q ∈ U
        · obtain ⟨y, ⟨⟨h1, h2⟩, hB⟩, rfl⟩ := hU
          have hz := h.subset hB
          have hfy : c ≤ y.1 := h.height y ⟨⟨h1.le, h2.le⟩, hz⟩ ▸ hq
          exact .inr ⟨y, hA.2 ⟨hz, (hτ _ hz).2.trans hfy, h2.le⟩, rfl⟩
        · exact .inl ⟨hq, hU⟩
      · exact .inr ⟨y, hA.2 ⟨hz, h1, h2.trans hcc.le⟩, rfl⟩
    · rintro (hq | ⟨y, hy, rfl⟩)
      · exact .inl hq.1
      · obtain ⟨hz, h1, -⟩ := hA.1 hy
        rcases le_total y.1 c with h2 | h2
        · exact .inr ⟨y, ⟨hz, h1, h2⟩, rfl⟩
        · exact .inl (show c ≤ f (g y) from (h.height y hy.1).symm ▸ h2)
  have hliftc : ContinuousOn lift A := by
    have h1 : ContinuousOn (fun y : ℝ × E => τ y.2) A :=
      hτc.comp continuousOn_snd fun y hy => hy.1.2
    exact (continuousOn_const.add ((continuousOn_fst.sub h1).mul
      (continuousOn_const.div (continuousOn_const.sub h1)
        fun y hy => (hden _ hy.1.2).ne'))).prodMk continuousOn_snd
  have hgA : ContinuousOn P (g '' A) := by
    have hcomp : ContinuousOn (P ∘ g) A :=
      (h.continuousOn.comp hliftc fun y hy => hsubT (hlift y hy)).congr hP
    refine continuousOn_iff_isClosed.2 fun t ht => ?_
    refine ⟨g '' (A ∩ (P ∘ g) ⁻¹' t), ?_, ?_⟩
    · exact ((hAc.of_isClosed_subset (hcomp.preimage_isClosed_of_isClosed hAc.isClosed ht)
        inter_subset_left).image_of_continuousOn
          (h.continuousOn.mono fun y hy => hy.1.1)).isClosed
    · ext q
      constructor
      · rintro ⟨hq, y, hy, rfl⟩
        exact ⟨⟨y, ⟨hy, hq⟩, rfl⟩, y, hy, rfl⟩
      · rintro ⟨⟨y, ⟨hy, hyt⟩, rfl⟩, -⟩
        exact ⟨hyt, y, hy, rfl⟩
  have hPc : ContinuousOn P (tubeBody f g K τ c) := hbody ▸
    (continuousOn_id.congr hid).union_of_isClosed hgA hK₀
      (hAc.image_of_continuousOn (h.continuousOn.mono fun y hy => hy.1)).isClosed
  have hmem : ∀ y ∈ A, c ≤ f (P (g y)) := fun y hy => by
    rw [hP y hy, h.height _ (hsubT (hlift y hy))]
    exact (hlift y hy).1.1
  have hmaps : MapsTo P (tubeBody f g K τ c) {q | c ≤ f q} := fun q hq => by
    rw [hbody] at hq
    rcases hq with hq | ⟨y, hy, rfl⟩
    · rw [hid q hq]
      exact hq.1
    · exact hmem y hy
  have hinj : InjOn P (tubeBody f g K τ c) := by
    intro q hq q' hq' e
    rw [hbody] at hq hq'
    by_cases hm : q ∈ g '' A <;> by_cases hm' : q' ∈ g '' A
    · obtain ⟨y, hy, rfl⟩ := hm
      obtain ⟨y', hy', rfl⟩ := hm'
      rw [hP y hy, hP y' hy'] at e
      have e' := h.injOn (hsubT (hlift y hy)) (hsubT (hlift y' hy')) e
      have hz : y.2 = y'.2 := (congrArg Prod.snd e' :)
      have h1 : (y.1 - τ y.2) * ((c' - c) / (c' - τ y.2)) =
          (y'.1 - τ y'.2) * ((c' - c) / (c' - τ y'.2)) :=
        add_left_cancel (congrArg Prod.fst e' :)
      have hne : (c' - c) / (c' - τ y.2) ≠ 0 :=
        div_ne_zero (by linarith) (hden _ hy.1.2).ne'
      rw [← hz] at h1
      exact congrArg g (Prod.ext (sub_left_inj.1 (mul_right_cancel₀ hne h1)) hz)
    · obtain ⟨y, hy, rfl⟩ := hm
      rw [hP y hy, hid q' (hq'.resolve_right hm')] at e
      exact absurd (e ▸ mem_image_of_mem g (hsubA (hlift y hy))) hm'
    · obtain ⟨y, hy, rfl⟩ := hm'
      rw [hP y hy, hid q (hq.resolve_right hm)] at e
      exact absurd (e ▸ mem_image_of_mem g (hsubA (hlift y hy))) hm
    · rwa [hid q (hq.resolve_right hm), hid q' (hq'.resolve_right hm')] at e
  have hsurj : SurjOn P (tubeBody f g K τ c) {q | c ≤ f q} := by
    intro q hq
    by_cases hU : q ∈ U
    · obtain ⟨y, ⟨⟨h1, h2⟩, hB⟩, rfl⟩ := hU
      have hz := h.subset hB
      have hfy : c ≤ y.1 := h.height y ⟨⟨h1.le, h2.le⟩, hz⟩ ▸ hq
      have hd := hden _ hz
      have hc : c' - c ≠ 0 := by linarith
      set w : ℝ × E := (τ y.2 + (y.1 - c) * ((c' - τ y.2) / (c' - c)), y.2)
      have hw : w ∈ A := hA.2 ⟨hz, le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hfy)
        (div_nonneg hd.le (by linarith))), by
          calc τ y.2 + (y.1 - c) * ((c' - τ y.2) / (c' - c))
              ≤ τ y.2 + (c' - c) * ((c' - τ y.2) / (c' - c)) := by
                gcongr
            _ = c' := by field_simp; ring⟩
      refine ⟨g w, hbody ▸ Or.inr ⟨w, hw, rfl⟩, ?_⟩
      rw [hP w hw]
      refine congrArg g (Prod.ext ?_ rfl)
      show c + (w.1 - τ y.2) * ((c' - c) / (c' - τ y.2)) = y.1
      simp only [w]
      field_simp
      ring
    · exact ⟨q, .inl hq, hid q ⟨hq, hU⟩⟩
  have : CompactSpace (tubeBody f g K τ c) :=
    isCompact_iff_compactSpace.1 (h.isCompact_tubeBody hτc hτ hf)
  let e : tubeBody f g K τ c ≃ {q | c ≤ f q} := BijOn.equiv P ⟨hmaps, hinj, hsurj⟩
  have he : Continuous e := (hPc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) he, fun x => ?_, fun x hx => ?_⟩
  · show _ ↔ f (P x) = c
    obtain ⟨q, hq⟩ := x
    simp only
    by_cases hm : q ∈ g '' A
    · obtain ⟨y, hy, rfl⟩ := hm
      rw [hP y hy, h.height _ (hsubT (hlift y hy))]
      obtain ⟨hz, h1, h2⟩ := hA.1 hy
      have hne : (c' - c) / (c' - τ y.2) ≠ 0 :=
        div_ne_zero (by linarith) (hden _ hz).ne'
      simp only [lift, add_eq_left, mul_eq_zero, hne, or_false, sub_eq_zero]
      constructor
      · rintro (⟨hfy, hnB⟩ | ⟨w, ⟨hw, hw1⟩, e⟩)
        · rw [mem_ofPred_eq, h.height y hy.1] at hfy
          rw [hfy, hτB _ hz fun hB => hnB ⟨y, ⟨mem_singleton_iff.2 hfy, hB⟩, rfl⟩]
        · have hwT : w ∈ T := ⟨⟨hw1.symm ▸ (hτ _ hw).1,
            hw1.symm ▸ (hτ _ hw).2.trans hcc.le⟩, hw⟩
          obtain rfl := h.injOn hwT hy.1 e
          exact hw1
      · exact fun hy1 => Or.inr ⟨y, ⟨hz, hy1⟩, rfl⟩
    · have hq' := (hbody ▸ hq : q ∈ K₀ ∪ g '' A).resolve_right hm
      rw [hid q hq']
      constructor
      · rintro (hfq | ⟨w, ⟨hw, hw1⟩, e⟩)
        · exact hfq.1
        · exact absurd ⟨w, hA.2 ⟨hw, hw1.ge, hw1.trans_le ((hτ _ hw).2.trans hcc.le)⟩, e⟩ hm
      · intro hfq
        refine Or.inl ⟨hfq, ?_⟩
        rintro ⟨y, ⟨hy1, hB⟩, e⟩
        exact hq'.2 ⟨y, ⟨mem_singleton_iff.1 hy1 ▸ ⟨h0, hcc⟩, hB⟩, e⟩
  · show P x = x
    exact hid _ (((hbody ▸ x.2 : (x : X) ∈ K₀ ∪ g '' A)).resolve_right
      fun hm => hx (image_mono inter_subset_left hm))

end IsHeightTube

end BorderedFloer
