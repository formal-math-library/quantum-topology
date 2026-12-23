/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxChart
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxGraphs
import Canon.Lemmas.FurtherProofs.Manifold.BoxPush

/-!
# A ribbon graph moved off thick boxes

The boxes of one ribbon graph are pushed off the spine of another: the middle lines of its arcs
and, on every coupon, the two bases and the middle segment.  The squares of the other graph are
then squeezed across themselves into a neighbourhood of the spine that misses the boxes.  Both
moves fix everything outside a given neighbourhood.

## Main definitions

* `ShortProofs.SurgeryHQFT.spine`: the spine.

## Main results

* `ShortProofs.SurgeryHQFT.exists_push_boxes`: boxes pushed off curves, with given support.
* `ShortProofs.SurgeryHQFT.exists_squeeze_squares`: the squares squeezed towards the spine.
* `ShortProofs.SurgeryHQFT.exists_move_off`: a graph moved off boxes.
-/

open Set Filter Function FieldTheoryResults.SurgeryHQFT RibbonGraphB DefectTQFT HQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2}

/-- The boxes form a compact set. -/
theorem isCompact_boxSet (Γ : RibbonGraph W) : IsCompact (boxSet Γ) := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h : ∀ e, IsBoxEmbedding W e → IsCompact (e '' box) := fun e he => by
    obtain ⟨U, -, hbU, hs, -⟩ := he
    exact hb.image_of_continuousOn (hs.continuousOn.mono hbU)
  exact (isCompact_iUnion fun c => h _ (Γ.isBoxEmbedding_coupon c)).union
    (isCompact_iUnion fun a => h _ (Γ.isBoxEmbedding_arc a))

/-- The boxes lie in the interior. -/
theorem boxSet_subset_interior (Γ : RibbonGraph W) : boxSet Γ ⊆ (𝓡∂ (2 + 1)).interior W.W := by
  rintro _ (h | h) <;> simp only [mem_iUnion, mem_image] at h <;> obtain ⟨i, p, hp, rfl⟩ := h
  exacts [IsBoxEmbedding.mem_interior (Γ.isBoxEmbedding_coupon i) hp,
    IsBoxEmbedding.mem_interior (Γ.isBoxEmbedding_arc i) hp]

/-- **Boxes pushed off curves inside a neighbourhood.**  An orientation preserving diffeomorphism
that fixes what is outside an open set about the boxes moves all boxes off a closed set of
countably many curves. -/
theorem exists_push_boxes (Γ : RibbonGraph W) {O : Set W.W} (hO : IsOpen O) (hΓO : boxSet Γ ⊆ O)
    {ι : Type*} [Countable ι] {Z : Set W.W} (hZ : IsClosed Z) {κ : ι → ℝ → W.W}
    (hκ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (κ i)) (hZκ : Z ⊆ ⋃ i, range (κ i)) :
    ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      W.orientation.toOrientation.Preserves W.orientation.toOrientation Φ ∧
      (∀ x ∉ O, Φ x = x) ∧ ∀ x ∈ boxSet Γ, Φ x ∉ Z := by
  classical
  set o := W.orientation.toOrientation
  have hboxc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  choose Uc hUc hbUc hic hlc using fun c =>
    IsBoxEmbedding.exists_localDiffeomorph (Γ.isBoxEmbedding_coupon c)
  choose Ua hUa hbUa hia hla using fun a =>
    IsBoxEmbedding.exists_localDiffeomorph (Γ.isBoxEmbedding_arc a)
  have hcK : ∀ c, IsCompact (Γ.coupon c '' box) := fun c => hboxc.image_of_continuousOn
    fun q hq => (hlc c q (hbUc c hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have haK : ∀ a, IsCompact (Γ.arc a '' box) := fun a => hboxc.image_of_continuousOn
    fun q hq => (hla a q (hbUa a hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have hpull : ∀ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      Φ ⁻¹' Z ⊆ ⋃ i, range (Φ.symm ∘ κ i) := fun Φ y hy => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hZκ hy)
    exact mem_iUnion.2 ⟨i, t, show Φ.symm (κ i t) = y by rw [ht]; exact Φ.symm_apply_apply y⟩
  -- first the coupons
  have hcoupons : ∀ A : Finset (Fin Γ.coupons), ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      o.Preserves o Φ ∧ (∀ x ∉ O, Φ x = x) ∧ ∀ c ∈ A, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl _ _ ∞, Manifold.Orientation.preserves_diffeomorph_refl o,
        fun x _ => rfl, by simp⟩
    | @insert c A hcA ih =>
      obtain ⟨Φ, hΦo, hΦO, hΦ⟩ := ih
      obtain ⟨Ψ, hΨo, hΨK, hΨB, -⟩ := exists_diffeomorph_boxPush o (hUc c)
        (fun q hq => (hlc c q hq).1) (hic c) zero_le_one (hbUc c) (hZ.preimage Φ.continuous)
        (fun i => Φ.symm.contMDiff.comp (hκ i)) (hpull Φ)
        (hO.isClosed_compl.union (A.finite_toSet.isCompact_biUnion fun c' _ => hcK c').isClosed)
        fun q hq hmem => by
          rcases hmem with hm | hm
          · exact hm (hΓO (coupon_mem_boxSet c hq))
          · obtain ⟨c', hc', hqc⟩ := mem_iUnion₂.1 hm
            exact (Γ.coupon_disjoint c c' fun e => hcA (e ▸ hc')).notMem_of_mem_left
              (mem_image_of_mem _ hq) hqc
      refine ⟨Ψ.trans Φ, hΦo.comp hΨo (Φ.mdifferentiable (by simp))
        (Ψ.mdifferentiable (by simp)), fun x hx => ?_, fun c' hc' q hq => ?_⟩
      · show Φ (Ψ x) = x
        rw [hΨK x (Or.inl hx), hΦO x hx]
      rcases Finset.mem_insert.1 hc' with rfl | hc'
      · exact hΨB q hq
      · show Φ (Ψ (Γ.coupon c' q)) ∉ Z
        rw [hΨK _ (Or.inr (mem_iUnion₂.2 ⟨c', hc', mem_image_of_mem _ hq⟩))]
        exact hΦ c' hc' q hq
  -- then the arcs
  have harcs : ∀ A : Finset Γ.Arc, ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      o.Preserves o Φ ∧ (∀ x ∉ O, Φ x = x) ∧ (∀ c, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z) ∧
        ∀ a ∈ A, ∀ q ∈ box, Φ (Γ.arc a q) ∉ Z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      obtain ⟨Φ, hΦo, hΦO, hΦ⟩ := hcoupons Finset.univ
      exact ⟨Φ, hΦo, hΦO, fun c => hΦ c (Finset.mem_univ c), by simp⟩
    | @insert a A haA ih =>
      obtain ⟨Φ, hΦo, hΦO, hΦc, hΦa⟩ := ih
      -- the ends of the arc are free
      set K₀ : Set (ℝ × ℝ × ℝ) := box ∩ Γ.arc a ⁻¹' (Φ ⁻¹' Z) with hK₀
      have hK₀c : IsCompact K₀ := hboxc.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed
          (fun q hq => (hla a q (hbUa a hq)).1.contMDiffAt.continuousAt.continuousWithinAt)
          hboxc.isClosed (hZ.preimage Φ.continuous)) inter_subset_left
      have hends : ∀ q ∈ K₀, 0 < min q.2.1 (1 - q.2.1) := by
        rintro ⟨s, t, z⟩ ⟨⟨hs, ht, hz⟩, hq⟩
        refine lt_min (ht.1.lt_of_ne' fun e => ?_) (sub_pos.2 (ht.2.lt_of_ne fun e => ?_))
        · obtain ⟨δ, hδ, hd⟩ := Γ.arc_end a
          have e' := hd s hs z hz 0 (by simpa using hδ)
          rw [mul_zero, add_zero] at e'
          subst e
          exact hΦc _ (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 s, 1, z)
            ⟨portPlace_mem_unit (Γ.perm a).2 hs, by norm_num, hz⟩
            ((congrArg (fun y => Φ y ∈ Z) e').mp hq)
        · obtain ⟨δ, hδ, hd⟩ := Γ.arc_start a
          have e' := hd s hs z hz 0 (by simpa using hδ)
          rw [mul_zero, add_zero] at e'
          subst e
          exact hΦc _ (portPlace (Γ.size a.1) a.2 s, 0, z)
            ⟨portPlace_mem_unit a.2 hs, by norm_num, hz⟩
            ((congrArg (fun y => Φ y ∈ Z) e').mp hq)
      obtain ⟨δ, hδ, hδK⟩ := hK₀c.exists_forall_le' (f := fun q => min q.2.1 (1 - q.2.1))
        (a := (0 : ℝ)) (by fun_prop) hends
      set ε := min (δ / 2) (1 / 4) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
      have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
      have hε4 : ε ≤ 1 / 4 := min_le_right _ _
      have hsub : Icc (0 : ℝ) 1 ×ˢ Icc ε (1 - ε) ×ˢ Icc (-1 : ℝ) 1 ⊆ box := fun q hq =>
        ⟨hq.1, ⟨hε0.le.trans hq.2.1.1, hq.2.1.2.trans (by linarith)⟩, hq.2.2⟩
      obtain ⟨Ψ, hΨo, hΨK, hΨB, hΨS⟩ := exists_diffeomorph_boxPush o (hUa a)
        (fun q hq => (hla a q hq).1) (hia a)
        (show ε ≤ 1 - ε by linarith) (hsub.trans (hbUa a)) (hZ.preimage Φ.continuous)
        (fun i => Φ.symm.contMDiff.comp (hκ i)) (hpull Φ)
        (hO.isClosed_compl.union ((isCompact_iUnion hcK).union
          (A.finite_toSet.isCompact_biUnion fun a' _ => haK a')).isClosed)
        fun q hq hmem => by
          rcases hmem with hm | hm | hm
          · exact hm (hΓO (arc_mem_boxSet a (hsub hq)))
          · obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 hm
            rcases Γ.arc_coupon a c q (hsub hq) p hp e.symm with ⟨h1, -⟩ | ⟨h0, -⟩
            · linarith [hq.2.1.2]
            · linarith [hq.2.1.1]
          · obtain ⟨a', ha', hqa⟩ := mem_iUnion₂.1 hm
            exact (Γ.arc_disjoint a a' fun e => haA (e ▸ ha')).notMem_of_mem_left
              (mem_image_of_mem _ (hsub hq)) hqa
      refine ⟨Ψ.trans Φ, hΦo.comp hΨo (Φ.mdifferentiable (by simp))
        (Ψ.mdifferentiable (by simp)), fun x hx => ?_, fun c q hq => ?_, fun a' ha' q hq => ?_⟩
      · show Φ (Ψ x) = x
        rw [hΨK x (Or.inl hx), hΦO x hx]
      · show Φ (Ψ (Γ.coupon c q)) ∉ Z
        rw [hΨK _ (Or.inr (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)))]
        exact hΦc c q hq
      rcases Finset.mem_insert.1 ha' with rfl | ha'
      · by_cases hmid : q.2.1 ∈ Icc ε (1 - ε)
        · exact hΨB q ⟨hq.1, hmid, hq.2.2⟩
        obtain ⟨q', -, h1, h2, h3, e⟩ := hΨS q (hbUa a' hq) hq.1 hq.2.2
        show Φ (Ψ (Γ.arc a' q)) ∉ Z
        rw [e]
        intro hZ'
        have hd := le_min_iff.1 (hδK q' ⟨⟨h1, h2 ▸ hq.2.1, h3⟩, hZ'⟩)
        rw [h2] at hd
        exact hmid ⟨by linarith [hd.1], by linarith [hd.2]⟩
      · show Φ (Ψ (Γ.arc a' q)) ∉ Z
        rw [hΨK _ (Or.inr (Or.inr (mem_iUnion₂.2 ⟨a', ha', mem_image_of_mem _ hq⟩)))]
        exact hΦa a' ha' q hq
  obtain ⟨Φ, hΦo, hΦO, hΦc, hΦa⟩ := harcs Finset.univ
  refine ⟨Φ, hΦo, hΦO, ?_⟩
  rintro _ (h | h) <;> simp only [mem_iUnion, mem_image] at h <;> obtain ⟨i, p, hp, rfl⟩ := h
  exacts [hΦc i p hp, hΦa i (Finset.mem_univ i) p hp]

/-- The segments of a coupon in the spine: the two bases and the middle. -/
def spineSegment : Fin 3 → ℝ → ℝ × ℝ × ℝ :=
  ![fun u => (u, 0, 0), fun u => (u, 1, 0), fun u => (1 / 2, u, 0)]

/-- The spine of a ribbon graph: the middle lines and, on every coupon, three segments. -/
def spine (Γ : RibbonGraph W) : Set W.W :=
  (⋃ a, (fun u => Γ.arc a (1 / 2, u, 0)) '' Icc (0 : ℝ) 1) ∪
    ⋃ cj : Fin Γ.coupons × Fin 3,
      (fun u => Γ.coupon cj.1 (spineSegment cj.2 u)) '' Icc (0 : ℝ) 1

/-- The segments are smooth. -/
theorem contDiff_spineSegment (j : Fin 3) : ContDiff ℝ ∞ (spineSegment j) := by
  fin_cases j <;> simp [spineSegment] <;> fun_prop

/-- The segments lie in the square. -/
theorem spineSegment_mem (j : Fin 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    spineSegment j u ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)) := by
  fin_cases j <;> simp [spineSegment, mem_Icc] <;> norm_num [hu.1, hu.2]

/-- The spine is compact and lies on finitely many smooth curves. -/
theorem exists_spineCurves (Γ : RibbonGraph W) :
    IsClosed (spine Γ) ∧ ∃ κ : Γ.Arc ⊕ Fin Γ.coupons × Fin 3 → ℝ → W.W,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (κ i)) ∧ spine Γ ⊆ ⋃ i, range (κ i) := by
  have hst : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsurj : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v, Real.smoothTransition v = u := fun u hu => by
    obtain ⟨v, -, hv⟩ := intermediate_value_Icc (f := Real.smoothTransition) zero_le_one
      (Real.smoothTransition.contDiff (n := 0)).continuous.continuousOn
      (show u ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
        rwa [Real.smoothTransition.zero, Real.smoothTransition.one])
    exact ⟨v, hv⟩
  have hsq : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, spineSegment j u ∈ box := fun j u hu => by
    obtain ⟨h1, h2, h3⟩ := spineSegment_mem j hu
    exact ⟨h1, h2, by rw [h3]; norm_num⟩
  have hmid : ∀ u ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), u, (0 : ℝ)) ∈ box := fun u hu =>
    midline_mem_box hu
  refine ⟨((isCompact_iUnion fun a => isCompact_Icc.image_of_continuousOn ?_).union
    (isCompact_iUnion fun cj : Fin Γ.coupons × Fin 3 =>
      isCompact_Icc.image_of_continuousOn ?_)).isClosed,
    fun i => Sum.elim (fun a u => Γ.arc a (1 / 2, Real.smoothTransition u, 0))
      (fun cj u => Γ.coupon cj.1 (spineSegment cj.2 (Real.smoothTransition u))) i,
    fun i => ?_, ?_⟩
  · obtain ⟨U, -, hbU, hs, -⟩ := Γ.isBoxEmbedding_arc a
    exact hs.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu => hbU (hmid u hu)
  · obtain ⟨U, -, hbU, hs, -⟩ := Γ.isBoxEmbedding_coupon cj.1
    exact hs.continuousOn.comp (contDiff_spineSegment cj.2).continuous.continuousOn
      fun u hu => hbU (hsq cj.2 u hu)
  · rcases i with a | ⟨c, j⟩ <;> intro u
    · have h : ContDiff ℝ ∞ fun v : ℝ => ((1 / 2 : ℝ), Real.smoothTransition v, (0 : ℝ)) :=
        contDiff_const.prodMk (Real.smoothTransition.contDiff.prodMk contDiff_const)
      exact (IsBoxEmbedding.contMDiffAt (Γ.isBoxEmbedding_arc a) (hmid _ (hst u))).comp u
        h.contMDiff.contMDiffAt
    · exact (IsBoxEmbedding.contMDiffAt (Γ.isBoxEmbedding_coupon c) (hsq j _ (hst u))).comp u
        ((contDiff_spineSegment j).comp Real.smoothTransition.contDiff).contMDiff.contMDiffAt
  · rintro _ (h | h) <;> simp only [mem_iUnion, mem_image] at h <;>
      obtain ⟨i, u, hu, rfl⟩ := h <;> obtain ⟨v, rfl⟩ := hsurj u hu
    exacts [mem_iUnion.2 ⟨Sum.inl i, v, rfl⟩, mem_iUnion.2 ⟨Sum.inr i, v, rfl⟩]

/-- **One square squeezed.**  In a parametrised open set, an orientation preserving diffeomorphism
with compact support off a closed set `F` carries the square off a closed set `K` that misses its
two bases and its middle segment, and carries off `K` what it moves of a closed set `M` that
meets the square at the bases only. -/
theorem exists_squeeze_square (o : Manifold.Orientation (𝓡∂ (2 + 1)) W.W)
    {e : ℝ × ℝ × ℝ → W.W} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hi : InjOn e U)
    (hl : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e p)
    (hsU : Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} ⊆ U) {K M F : Set W.W} (hK : IsClosed K) (hM : IsClosed M)
    (hF : IsClosed F) (hKs : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, e (spineSegment j u) ∉ K)
    (hMs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, e (s, t, 0) ∉ M)
    (hFs : ∀ p ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)), e p ∉ F) :
    ∃ (Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) (S : Set W.W),
      o.Preserves o Φ ∧ IsCompact S ∧ Disjoint S F ∧ (∀ x ∉ S, Φ x = x) ∧
      (∀ p ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)), e p ∈ S ∧ Φ (e p) ∉ K) ∧
      ∀ x ∈ M ∩ S, Φ x ∉ K := by
  set Sq : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} with hSq
  have hSqc : IsCompact Sq := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hec : ContinuousOn e U := fun p hp => (hl p hp).contMDiffAt.continuousAt.continuousWithinAt
  have hpre : ∀ T : Set W.W, IsClosed T → IsOpen (U ∩ e ⁻¹' Tᶜ) := fun T hT =>
    hec.isOpen_inter_preimage hU hT.isOpen_compl
  obtain ⟨η₀, hη₀, hη₀K⟩ := (isCompact_iUnion fun j =>
    isCompact_Icc.image (contDiff_spineSegment j).continuous).exists_cthickening_subset_open
    (hpre K hK) (iUnion_subset fun j => image_subset_iff.2 fun u hu =>
      ⟨hsU (spineSegment_mem j hu), hKs j u hu⟩)
  set η := min η₀ (1 / 4) with hηdef
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r₁, hr₁, hr₁M⟩ := (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_singleton (x := (0 : ℝ))))).exists_cthickening_subset_open (hpre M hM)
    (s := Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η) ×ˢ ({0} : Set ℝ))
    fun p hp => ⟨hsU ⟨hp.1, ⟨hη.le.trans hp.2.1.1, hp.2.1.2.trans (by linarith)⟩, hp.2.2⟩,
      by
        obtain ⟨hs, ht, hz : p.2.2 = 0⟩ := hp
        show e p ∉ M
        rw [show p = (p.1, p.2.1, (0 : ℝ)) from Prod.ext rfl (Prod.ext rfl hz)]
        exact hMs _ hs _ ⟨hη.trans_le ht.1, ht.2.trans_lt (by linarith)⟩⟩
  obtain ⟨r₂, hr₂, hr₂F⟩ := hSqc.exists_cthickening_subset_open (hpre F hF) fun p hp =>
    ⟨hsU hp, hFs p hp⟩
  set r := min η (min r₁ r₂) with hrdef
  have hr : 0 < r := lt_min hη (lt_min hr₁ hr₂)
  have hrη : r ≤ η := min_le_left _ _
  set C : Set (ℝ × ℝ × ℝ) := Icc (0 - r) (1 + r) ×ˢ Icc (0 - r) (1 + r) ×ˢ Icc (-r) r with hC
  have hCc : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hclamp : ∀ {lo hi t : ℝ}, lo ≤ hi → t ∈ Icc (lo - r) (hi + r) →
      ∃ t' ∈ Icc lo hi, |t - t'| ≤ r := fun {lo hi t} h ht => by
    refine ⟨max lo (min t hi), ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩, abs_le.2 ?_⟩
    rcases le_total t lo with h1 | h1
    · rw [min_eq_left (h1.trans h), max_eq_left h1]
      constructor <;> linarith [ht.1]
    rcases le_total t hi with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self]
      constructor <;> linarith
    · rw [min_eq_right h2, max_eq_right h]
      constructor <;> linarith [ht.2]
  have hdist : ∀ {a b z a' b' d : ℝ}, |a - a'| ≤ d → |b - b'| ≤ d → |z| ≤ d →
      dist ((a, b, z) : ℝ × ℝ × ℝ) (a', b', 0) ≤ d := fun h₁ h₂ h₃ =>
    max_le h₁ (max_le h₂ ((Real.dist_eq _ _).trans_le (by rwa [sub_zero])))
  have hCF : C ⊆ U ∩ e ⁻¹' Fᶜ := by
    rintro ⟨x, t, z⟩ ⟨hx, ht, hz⟩
    obtain ⟨x', hx', hxd⟩ := hclamp zero_le_one hx
    obtain ⟨t', ht', htd⟩ := hclamp zero_le_one ht
    exact hr₂F (Metric.mem_cthickening_of_dist_le _ (x', t', 0) r₂ _ ⟨hx', ht', rfl⟩
      ((hdist hxd htd (abs_le.2 hz)).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCU : C ⊆ U := fun p hp => (hCF hp).1
  -- the squeeze across the square
  set s : ℝ := 1 - η with hsdef
  set a : ℝ × ℝ × ℝ := (0, 0, 0) with ha
  set b : ℝ × ℝ × ℝ := (1, 1, 0) with hb
  set c : ℝ × ℝ × ℝ := (1 / 2, 0, 0) with hc
  set h : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun w =>
    squeezeFirst r a b c (s * Real.smoothTransition w.1) w.2 with hh
  have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhs : ContDiff ℝ ∞ h := by
    have hw : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => s * Real.smoothTransition w.1 :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
    have h3 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => w.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => w.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have h1 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ × ℝ) => w.2.1 := contDiff_fst.comp contDiff_snd
    exact ((contDiff_squeezeLine r a.1 b.1 c.1).comp
      (((hw.mul ((contDiff_plateau r a.2.1 b.2.1).comp h2)).mul
        ((contDiff_plateau r a.2.2 b.2.2).comp h3)).prodMk h1)).prodMk (h2.prodMk h3)
  have hsw : ∀ w, s * Real.smoothTransition w ∈ Ico (0 : ℝ) 1 := fun w =>
    ⟨mul_nonneg hs.1 (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right hs.1 (Real.smoothTransition.le_one _)).trans_lt hs.2⟩
  choose D hD using fun w => exists_diffeomorph_squeezeFirst (r := r)
    (s := s * Real.smoothTransition w) (a := a) (b := b) (c := c) hr
    (by simp only [ha, hc]; norm_num) (by simp only [hb, hc]; norm_num) (hsw w)
  have hDh : ∀ w, ⇑(D w) = fun z => h (w, z) := fun w => hD w
  have hid : ∀ w, ∀ z ∉ C, h (w, z) = z := fun w z hz => by
    simp only [hC, mem_prod, mem_Icc, not_and_or, not_le] at hz
    rcases hz with e' | e' | e'
    · refine Prod.ext ?_ rfl
      exact squeezeLine_eq_self hr (e'.imp le_of_lt le_of_lt)
    · simp [hh, squeezeFirst, squeezeLine, ha, hb, plateau_eq_zero hr (e'.imp le_of_lt le_of_lt)]
    · simp [hh, squeezeFirst, squeezeLine, ha, hb,
        plateau_eq_zero hr (a := (0 : ℝ)) (b := 0)
          (e'.imp (fun h => by linarith) (fun h => by linarith))]
  have hbij : ∀ w, Bijective fun z => h (w, z) := fun w => hDh w ▸ (D w).bijective
  have hmapsC : ∀ w, ∀ z ∈ C, h (w, z) ∈ C := fun w z hz => by
    by_contra hn
    have e : h (w, z) = z := (hbij w).1 (hid w _ hn)
    exact hn (by rwa [e])
  have hmaps : ∀ w, ∀ z ∈ U, h (w, z) ∈ U := fun w z hz => by
    by_cases hzC : z ∈ C
    · exact hCU (hmapsC w z hzC)
    · rwa [hid w z hzC]
  set G : ℝ → W.W → W.W := fun w => Manifold.implantOn e U fun z => h (w, z) with hG
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) ∞
      (fun x : ℝ × W.W => G x.1 x.2) :=
    Manifold.contMDiff_implantOn hU hl hi hCc hCU hhs hid hmaps
  have hloc : ∀ w, IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (G w) := fun w x =>
    Manifold.isLocalDiffeomorphAt_implantOn hU hl hi hCc hCU
      (fun z => hDh w ▸ (D w).isLocalDiffeomorph z) (hid w) (fun z => hmaps w z) x
  have hGbij : ∀ w, Bijective (G w) := fun w =>
    Manifold.bijective_implantOn hi (hbij w) (fun z => hmaps w z) fun z hz =>
      hid w z fun hc => hz (hCU hc)
  set T : ℝ → W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W :=
    fun w => (hloc w).diffeomorphOfBijective (hGbij w) with hT
  have hT0 : T 0 = Diffeomorph.refl (𝓡∂ (2 + 1)) W.W ∞ := Diffeomorph.ext fun x => by
    show G 0 x = x
    have e' : (fun z => h ((0 : ℝ), z)) = fun z => z := funext fun z => by
      simp [hh, squeezeFirst, squeezeLine]
    rw [hG]
    exact (congrArg (fun g => Manifold.implantOn e U g x) e').trans (Manifold.implantOn_id hi x)
  have hTe : ∀ z ∈ U, T 1 (e z) = e (h (1, z)) := fun z hz =>
    Manifold.implantOn_apply hi (fun z => h ((1 : ℝ), z)) hz
  have hnear : ∀ q : ℝ × ℝ × ℝ, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, dist q (spineSegment j u) ≤ η →
      e q ∉ K := fun q j u hu hd =>
    (hη₀K (Metric.mem_cthickening_of_dist_le _ _ η₀ _
      (mem_iUnion.2 ⟨j, u, hu, rfl⟩) (hd.trans (min_le_left _ _)))).2
  refine ⟨T 1, e '' C, o.preserves_of_diffeomorph_family T hGs hT0 1,
    hCc.image_of_continuousOn (hec.mono hCU), disjoint_left.2 ?_,
    fun x hx => Manifold.implantOn_of_notMem_image hi (hid 1) hx, fun p hp => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hCF hp).2
  · obtain ⟨x, t, z⟩ := p
    obtain ⟨hx, ht, rfl : z = 0⟩ := hp
    refine ⟨⟨_, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by linarith, hr.le⟩, rfl⟩, ?_⟩
    rw [hTe _ (hsU ⟨hx, ht, rfl⟩)]
    have e' : h (1, (x, t, (0 : ℝ))) = (1 / 2 + η * (x - 1 / 2), t, 0) := by
      simp only [hh, squeezeFirst, ha, hb, hc, Real.smoothTransition.one, mul_one,
        plateau_eq_one hr ht.1 ht.2, plateau_eq_one hr (le_refl (0 : ℝ)) le_rfl,
        squeezeLine_eq hr hx.1 hx.2, hsdef, sub_sub_cancel]
    rw [e']
    refine hnear _ 2 t ht ?_
    show dist _ ((1 / 2 : ℝ), t, (0 : ℝ)) ≤ η
    refine hdist ?_ (by rw [sub_self, abs_zero]; exact hη.le) (by rw [abs_zero]; exact hη.le)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · rintro _ ⟨hxM, p, hp, rfl⟩
    rw [hTe p (hCU hp)]
    obtain ⟨x, t, z⟩ := p
    obtain ⟨x', hx', hxd⟩ := hclamp zero_le_one hp.1
    have hz : |z| ≤ r := abs_le.2 hp.2.2
    by_cases ht : t ∈ Icc η (1 - η)
    · exact absurd hxM (hr₁M (Metric.mem_cthickening_of_dist_le _ (x', t, 0) r₁ _
        ⟨hx', ht, rfl⟩ ((hdist hxd (by rw [sub_self, abs_zero]; exact hr.le) hz).trans
          ((min_le_right _ _).trans (min_le_left _ _))))).2
    obtain ⟨⟨hq₁, hq₂, hq₃⟩, hq2, hq3⟩ :
        h (1, (x, t, z)) ∈ C ∧ (h (1, (x, t, z))).2.1 = t ∧ (h (1, (x, t, z))).2.2 = z :=
      ⟨hmapsC 1 _ hp, rfl, rfl⟩
    obtain ⟨u, hu, hud⟩ := hclamp zero_le_one hq₁
    obtain ⟨ht₀, ht₁⟩ := hp.2.1
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · refine hnear _ 0 u hu (hdist (hud.trans hrη) ?_ ?_)
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact hz.trans hrη
    · refine hnear _ 1 u hu (hdist (hud.trans hrη) ?_ ?_)
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact hz.trans hrη

/-- **The squares squeezed towards the spine.**  A closed set that misses the spine of a graph is
missed by the whole graph after a diffeomorphism that fixes what is outside an open set about
it. -/
theorem exists_squeeze_squares (Γ : RibbonGraph W) {O : Set W.W} (hO : IsOpen O)
    (hΓO : boxSet Γ ⊆ O) {K : Set W.W} (hK : IsClosed K) (hKs : Disjoint (spine Γ) K) :
    ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      W.orientation.toOrientation.Preserves W.orientation.toOrientation Φ ∧
      (∀ x ∉ O, Φ x = x) ∧ ∀ x ∈ Γ.support, Φ x ∉ K := by
  classical
  set o := W.orientation.toOrientation
  set Sq : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}
  have hSq : Sq ⊆ box := fun p hp => ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩
  have hmid : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, Γ.arc a (1 / 2, u, 0) ∉ K := fun a u hu =>
    disjoint_left.1 hKs (Or.inl (mem_iUnion.2 ⟨a, u, hu, rfl⟩))
  set M : Set W.W := ⋃ a, (fun u => Γ.arc a (1 / 2, u, 0)) '' Icc (0 : ℝ) 1 with hMdef
  have hM : IsClosed M := (isCompact_iUnion fun a => isCompact_Icc.image_of_continuousOn (by
    obtain ⟨U, -, hbU, hs, -⟩ := Γ.isBoxEmbedding_arc a
    exact hs.continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu => hbU (midline_mem_box hu))).isClosed
  have hMK : ∀ x ∈ M, x ∉ K := fun x hx => disjoint_left.1 hKs (Or.inl hx)
  have hSqK : ∀ c, IsCompact (Γ.coupon c '' Sq) := fun c => by
    obtain ⟨U, -, hbU, hs, -⟩ := Γ.isBoxEmbedding_coupon c
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)).image_of_continuousOn
      (hs.continuousOn.mono (hSq.trans hbU))
  have hall : ∀ A : Finset (Fin Γ.coupons), ∃ (Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W)
      (Ω : Set W.W), o.Preserves o Φ ∧ IsClosed Ω ∧ Ω ⊆ O ∧ (∀ x ∉ Ω, Φ x = x) ∧
      (∀ c ∉ A, Disjoint (Γ.coupon c '' Sq) Ω) ∧
      (∀ c ∈ A, ∀ p ∈ Sq, Φ (Γ.coupon c p) ∉ K) ∧ ∀ x ∈ M, Φ x ∉ K := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl _ _ ∞, ∅, Manifold.Orientation.preserves_diffeomorph_refl o,
        isClosed_empty, empty_subset _, fun x _ => rfl, fun c _ => disjoint_empty _, by simp, hMK⟩
    | @insert c A hcA ih =>
      obtain ⟨Φ, Ω, hΦo, hΩc, hΩO, hΦΩ, hΩ, hΦA, hΦM⟩ := ih
      obtain ⟨U, hU, hbU, hi, hl⟩ :=
        IsBoxEmbedding.exists_localDiffeomorph (Γ.isBoxEmbedding_coupon c)
      obtain ⟨h, S, hho, hSc, hSF, hhS, hhsq, hhM⟩ := exists_squeeze_square o hU hi
        (fun p hp => (hl p hp).1) (hSq.trans hbU) hK hM
        (F := Oᶜ ∪ Ω ∪ ⋃ c' ∈ ({c}ᶜ : Finset (Fin Γ.coupons)), Γ.coupon c' '' Sq)
        ((hO.isClosed_compl.union hΩc).union
          (isClosed_biUnion_finset fun c' _ => (hSqK c').isClosed))
        (fun j u hu => disjoint_left.1 hKs (Or.inr (mem_iUnion.2 ⟨(c, j), u, hu, rfl⟩)))
        (fun s hs t ht hmem => by
          obtain ⟨a, u, hu, e⟩ := mem_iUnion.1 hmem
          have hp : ((s, t, 0) : ℝ × ℝ × ℝ) ∈ box := hSq ⟨hs, ⟨ht.1.le, ht.2.le⟩, rfl⟩
          rcases Γ.arc_coupon a c _ (midline_mem_box hu) _ hp e with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
          · obtain rfl : u = 1 := h1
            have := IsBoxEmbedding.injOn (Γ.isBoxEmbedding_coupon a.1)
              (by simpa [level] using port_mem_box a.2 false) hp
              ((arc_start_apply Γ a).symm.trans e)
            exact ht.1.ne (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) this)
          · obtain rfl : u = 0 := h0
            have := IsBoxEmbedding.injOn (Γ.isBoxEmbedding_coupon (Γ.perm a).1)
              (by simpa [level] using port_mem_box (Γ.perm a).2 true) hp
              ((arc_end_apply Γ a).symm.trans e)
            exact ht.2.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) this))
        (fun p hp hm => by
          rcases hm with (hm | hm) | hm
          · exact hm (hΓO (coupon_mem_boxSet c (hSq hp)))
          · exact (hΩ c hcA).notMem_of_mem_left ⟨p, hp, rfl⟩ hm
          · obtain ⟨c', hc', hm⟩ := mem_iUnion₂.1 hm
            exact (Γ.coupon_disjoint c c' (Ne.symm (by simpa using hc'))).notMem_of_mem_left
              ⟨p, hSq hp, rfl⟩ (image_mono hSq hm))
      have hSΩ : ∀ x ∈ S, Φ x = x := fun x hx =>
        hΦΩ x fun hxΩ => hSF.notMem_of_mem_left hx (Or.inl (Or.inr hxΩ))
      have hstay : ∀ x ∈ S, h x ∈ S := fun x hx => by
        by_contra hn
        have e : h x = x := h.injective (hhS _ hn)
        exact hn (by rwa [e])
      refine ⟨h.trans Φ, Ω ∪ S, hΦo.comp hho (Φ.mdifferentiable (by simp))
        (h.mdifferentiable (by simp)), hΩc.union hSc.isClosed,
        union_subset hΩO fun x hx =>
          by_contra fun hn => hSF.notMem_of_mem_left hx (Or.inl (Or.inl hn)),
        fun x hx => ?_, fun c' hc' => ?_, fun c' hc' p hp => ?_, fun x hx => ?_⟩
      · show Φ (h x) = x
        rw [hhS x fun h' => hx (Or.inr h'), hΦΩ x fun h' => hx (Or.inl h')]
      · rw [Finset.mem_insert, not_or] at hc'
        refine disjoint_union_right.2 ⟨hΩ c' hc'.2, disjoint_left.2 fun x hx hxS => ?_⟩
        exact hSF.notMem_of_mem_left hxS
          (Or.inr (mem_iUnion₂.2 ⟨c', by simpa using hc'.1, hx⟩))
      · show Φ (h (Γ.coupon c' p)) ∉ K
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · rw [hSΩ _ (hstay _ (hhsq p hp).1)]
          exact (hhsq p hp).2
        · rw [hhS _ fun hS => hSF.notMem_of_mem_left hS (Or.inr (mem_iUnion₂.2
            ⟨c', by simpa using fun e : c' = c => hcA (e ▸ hc'), p, hp, rfl⟩))]
          exact hΦA c' hc' p hp
      · show Φ (h x) ∉ K
        by_cases hxS : x ∈ S
        · rw [hSΩ _ (hstay x hxS)]
          exact hhM x ⟨hx, hxS⟩
        · rw [hhS x hxS]
          exact hΦM x hx
  obtain ⟨Φ, Ω, hΦo, -, hΩO, hΦΩ, -, hΦc, hΦM⟩ := hall Finset.univ
  refine ⟨Φ, hΦo, fun x hx => hΦΩ x fun h' => hx (hΩO h'), ?_⟩
  rintro _ (hx | hx) <;> simp only [mem_iUnion, mem_image] at hx <;>
    obtain ⟨i, ⟨s, t, z⟩, hp, rfl⟩ := hx
  · exact hΦc i (Finset.mem_univ i) _ hp
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    exact hΦM _ (mem_iUnion.2 ⟨i, t, ht, rfl⟩)

/-- **A graph moved off thick boxes.**  An orientation preserving diffeomorphism that fixes what
is outside a compact set of the interior moves the points of one graph off the boxes of
another. -/
theorem exists_move_off (Γ₀ Γ : RibbonGraph W) :
    ∃ (Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) (L : Set W.W),
      W.orientation.toOrientation.Preserves W.orientation.toOrientation Φ ∧
      IsCompact L ∧ L ⊆ (𝓡∂ (2 + 1)).interior W.W ∧ (∀ x ∉ L, Φ x = x) ∧
      ∀ x ∈ Γ.support, Φ x ∉ boxSet Γ₀ := by
  obtain ⟨O, hO, hbO, hcl⟩ : ∃ O, IsOpen O ∧ boxSet Γ₀ ∪ boxSet Γ ⊆ O ∧
      IsCompact (closure O) ∧ closure O ⊆ (𝓡∂ (2 + 1)).interior W.W := by
    obtain ⟨O, hO, hbO, hclO, hcl⟩ := exists_open_between_and_isCompact_closure
      ((isCompact_boxSet Γ₀).union (isCompact_boxSet Γ))
      (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
      (union_subset (boxSet_subset_interior Γ₀) (boxSet_subset_interior Γ))
    exact ⟨O, hO, hbO, hcl, hclO⟩
  obtain ⟨hsp, κ, hκ, hspκ⟩ := exists_spineCurves Γ
  obtain ⟨Φ₁, h₁o, h₁O, h₁⟩ := exists_push_boxes Γ₀ hO (subset_union_left.trans hbO) hsp hκ hspκ
  have hK : IsClosed (Φ₁ '' boxSet Γ₀) :=
    ((isCompact_boxSet Γ₀).image Φ₁.continuous).isClosed
  obtain ⟨Φ₂, h₂o, h₂O, h₂⟩ := exists_squeeze_squares Γ hO (subset_union_right.trans hbO) hK
    (disjoint_left.2 fun x hx ⟨y, hy, e⟩ => h₁ y hy (e ▸ hx))
  refine ⟨Φ₂.trans Φ₁.symm, closure O, (h₁o.diffeomorph_symm).comp h₂o
    (Φ₁.symm.mdifferentiable (by simp)) (Φ₂.mdifferentiable (by simp)), hcl.1, hcl.2,
    fun x hx => ?_, fun x hx hm => h₂ x hx ⟨_, hm, Φ₁.apply_symm_apply _⟩⟩
  have hxO : x ∉ O := fun h => hx (subset_closure h)
  show Φ₁.symm (Φ₂ x) = x
  rw [h₂O x hxO]
  exact Φ₁.injective ((Φ₁.apply_symm_apply x).trans (h₁O x hxO).symm)

end ShortProofs.SurgeryHQFT

end
