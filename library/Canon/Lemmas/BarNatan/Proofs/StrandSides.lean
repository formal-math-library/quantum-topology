/-
A handle on a strand does not depend on its place.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Sides
import Canon.Lemmas.BarNatan.Proofs.StrandMerge

/-!
# Handles on a strand

A circle that splits off a strand and merges with it again leaves a handle on the curtain over the
strand.  Modulo the local relations the handle does not depend on the circle, which may also lie on
the other side of the strand.

## Main results

* `BarNatan.DiskCob3l.split_merge`
-/

open Set Metric Topology CategoryTheory

namespace BarNatan.DiskCob3l

open DiskCob3

variable {B : Set ℂ} {S T T' : DiskCob3 B} {D D' : Set ℂ} {g : ℂ ≃ₜ ℂ}

/-- A handle does not depend on the circle, for circles above the strand. -/
theorem split_merge_of_im_pos (hg : IsStrand S g) (h : AddsDisc S T D)
    (h' : AddsDisc S T' D') (hD : D ⊆ g '' ball 0 1) (hD' : D' ⊆ g '' ball 0 1)
    (hup : ∀ z, g z ∈ D → 0 < z.im) (hup' : ∀ z, g z ∈ D' → 0 < z.im) :
    split g h ≫ merge g h = split g h' ≫ merge g h' := by
  obtain ⟨f, hf⟩ := h.isDisc
  obtain ⟨f', hf'⟩ := h'.isDisc
  have hcD : IsCompact D := hf ▸ (isCompact_closedBall 0 1).image f.continuous
  have hcD' : IsCompact D' := hf' ▸ (isCompact_closedBall 0 1).image f'.continuous
  have hf0 : g (g.symm (f 0)) ∈ D ∪ D' := by
    rw [g.apply_symm_apply, ← hf]
    exact Or.inl (mem_image_of_mem f (mem_closedBall_self zero_le_one))
  -- both circles lie in the interior of a disc above the strand
  obtain ⟨δ, hδ, hK⟩ : ∃ δ > 0, ∀ z, g z ∈ D ∪ D' → δ < z.im ∧ ‖z‖ < 1 - δ := by
    obtain ⟨z, hz, hmin⟩ := (g.isCompact_preimage.2 (hcD.union hcD')).exists_isMinOn ⟨_, hf0⟩
      (f := fun z => min z.im (1 - ‖z‖)) (by fun_prop)
    have h1 : 0 < min z.im (1 - ‖z‖) := lt_min (hz.elim (hup z) (hup' z)) (sub_pos.2
      (mem_ball_zero_iff.1 (g.injective.mem_set_image.1 (union_subset hD hD' hz))))
    refine ⟨min z.im (1 - ‖z‖) / 2, half_pos h1, fun w hw => ?_⟩
    have h2 : min z.im (1 - ‖z‖) ≤ min w.im (1 - ‖w‖) := hmin hw
    have h3 := le_min_iff.1 h2
    constructor <;> linarith [h3.1, h3.2]
  have hKU : D ∪ D' ⊆ g '' ({z : ℂ | δ < z.im} ∩ ball 0 (1 - δ)) := fun w hw => by
    have h1 := hK (g.symm w) (by rwa [g.apply_symm_apply])
    exact ⟨g.symm w, ⟨h1.1, mem_ball_zero_iff.2 h1.2⟩, g.apply_symm_apply w⟩
  have h0 := g.injective.mem_set_image.1 (hKU hf0)
  have hopen : IsOpen ({z : ℂ | δ < z.im} ∩ ball 0 (1 - δ)) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hconv : Convex ℝ ({z : ℂ | δ < z.im} ∩ ball 0 (1 - δ)) :=
    (convex_halfSpace_im_gt δ).inter (convex_ball 0 (1 - δ))
  have hsub : {z : ℂ | δ < z.im} ∩ ball 0 (1 - δ) ⊆ {z : ℂ | δ ≤ z.im} ∩ closedBall 0 (1 - δ) :=
    inter_subset_inter (ofPred_subset_ofPred.2 fun z hz => hz.le) ball_subset_closedBall
  have hclosed : IsClosed ({z : ℂ | δ ≤ z.im} ∩ closedBall 0 (1 - δ)) :=
    (isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall
  obtain ⟨n, -, hn, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := {z : ℂ | δ ≤ z.im} ∩ closedBall 0 (1 - δ))
    ((convex_halfSpace_im_ge δ).inter (convex_closedBall 0 (1 - δ)))
    ⟨_, interior_maximal hsub hopen h0⟩ (isBounded_closedBall.subset inter_subset_right)
  rw [hclosed.closure_eq] at hn
  have hN : n.symm.trans g '' closedBall 0 1 =
      g '' ({z : ℂ | δ ≤ z.im} ∩ closedBall 0 (1 - δ)) := by
    rw [← hn, ← image_comp]
    exact image_congr fun z _ => congrArg g (n.symm_apply_apply z)
  obtain ⟨k, hk, hkD⟩ := Jordan.exists_homeomorph_image_disc_eq (g.isOpenMap _ hopen)
    (hconv.isPreconnected.image g g.continuous.continuousOn) f.continuous.continuousOn
    f.injective.injOn (hf.trans_subset (subset_union_left.trans hKU)) f'.continuous.continuousOn
    f'.injective.injOn (hf'.trans_subset (subset_union_right.trans hKU))
  rw [hf, hf'] at hkD
  subst hkD
  set N := g '' ({z : ℂ | δ ≤ z.im} ∩ closedBall 0 (1 - δ))
  have hNg : N ⊆ g '' ball 0 1 := image_mono fun z hz => closedBall_subset_ball (by linarith) hz.2
  have hk' : ∀ z ∉ N, k z = z := fun z hz => hk z fun h1 => hz (image_mono hsub h1)
  have hNS : Disjoint S.curve N := by
    rw [disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ h1
    have h2 := (hg.mem_iff z (closedBall_subset_closedBall (by linarith) hz.2)).1 h1
    exact (hδ.trans_le hz.1).ne' h2
  have hki : IsInner k := by
    obtain ⟨r, hr, hNr⟩ := exists_lt_subset_ball (g.isClosedMap _ hclosed)
      (hNg.trans ((image_mono ball_subset_closedBall).trans hg.image_subset))
    exact ⟨r, hr, fun z hz => hk' z fun h1 => (mem_ball_zero_iff.1 (hNr h1)).not_gt hz⟩
  have hT : Carries k T T' := ⟨hki, by
    rw [h.curve_eq, image_union, (carries_of_disjoint hki hNS hk').image_eq, k.image_frontier,
      h'.curve_eq]⟩
  obtain ⟨-, -, h1, h2⟩ := trace_merge h hg hD hN hNg hNS hk' hT h'
  rw [← h1, ← Category.assoc, h2]

/-- The other side of the right line of a window is the other side of the strand. -/
theorem im_neg_of_two_lt_re (hg : IsStrand S g) {φ : ℂ → ℂ} (hφ : IsWindow S.curve D φ)
    (hφg : range φ ⊆ g '' ball 0 1) (hup : ∀ z, g z ∈ D → 0 < z.im) {w : ℂ} (hw : 2 < w.re) :
    (g.symm (φ w)).im < 0 := by
  have hF : IsOpenEmbedding (g.symm ∘ φ) := g.symm.isOpenEmbedding.comp hφ.isOpenEmbedding
  have h0 : ∀ w, (g.symm (φ w)).im = 0 ↔ |w.re| = 2 := fun w => by
    obtain ⟨z, hz, h1⟩ := hφg (mem_range_self w)
    rw [← hφ.mem_iff, ← h1, g.symm_apply_apply, hg.mem_iff z (ball_subset_closedBall hz)]
  -- the sign is constant on connected sets off the two lines
  have hsign : ∀ A : Set ℂ, _root_.IsPreconnected A → (∀ w ∈ A, |w.re| ≠ 2) → ∀ v ∈ A,
      0 < (g.symm (φ v)).im → ∀ w ∈ A, 0 < (g.symm (φ w)).im := fun A hA hA2 v hv hv0 w hw => by
    by_contra! hw0
    obtain ⟨u, hu, hu0⟩ := (hA.image _ (Complex.continuous_im.comp
      hF.continuous).continuousOn).ordConnected.out (mem_image_of_mem _ hw) (mem_image_of_mem _ hv)
        ⟨hw0, hv0.le⟩
    exact hA2 u hu ((h0 u).1 hu0)
  by_contra! hw0
  have hw1 := lt_of_le_of_ne hw0 fun h1 => by
    have h2 := (h0 w).1 h1.symm
    rw [abs_of_pos (two_pos.trans hw)] at h2
    exact hw.ne' h2
  have h1 : ∀ v : ℂ, 2 < v.re → 0 < (g.symm (φ v)).im :=
    hsign {v | 2 < v.re} (convex_halfSpace_re_gt 2).isPreconnected (fun v hv h1 => by
      rw [abs_of_pos (two_pos.trans hv)] at h1
      exact (ne_of_gt hv) h1) w hw hw1
  have h2 : ∀ v : ℂ, v.re ∈ Ioo (-2 : ℝ) 2 → 0 < (g.symm (φ v)).im :=
    hsign {v | v.re ∈ Ioo (-2 : ℝ) 2}
      ((convex_Ioo (-2 : ℝ) 2).linear_preimage Complex.reLm).isPreconnected
      (fun v hv h1 => (abs_lt.2 hv).ne h1) 0 (by simp) (hup _ (by
        rw [g.apply_symm_apply, hφ.apply_mem_iff]
        constructor <;> simp))
  have h3 : (g.symm ∘ φ) '' ball 2 1 ⊆ {z | 0 ≤ z.im} := by
    rintro _ ⟨v, hv, rfl⟩
    have h4 : |v.re - 2| < 1 := (Complex.abs_re_le_norm (v - 2)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [abs_lt] at h4
    rcases lt_trichotomy v.re 2 with h5 | h5 | h5
    · exact (h2 v ⟨by linarith, h5⟩).le
    · exact ((h0 v).2 (by rw [h5, abs_two])).ge
    · exact (h1 v h5).le
  have h4 := interior_maximal h3 (hF.isOpenMap _ isOpen_ball)
    (mem_image_of_mem _ (mem_ball_self one_pos))
  rw [Complex.interior_setOfPred_le_im] at h4
  exact (ne_of_gt h4) ((h0 2).2 (by simp))

/-- A handle does not depend on the side of the circle. -/
theorem exists_opposite (hg : IsStrand S g) (h : AddsDisc S T D) (hD : D ⊆ g '' ball 0 1)
    (hup : ∀ z, g z ∈ D → 0 < z.im) : ∃ (T' : DiskCob3 B) (D' : Set ℂ) (h' : AddsDisc S T' D'),
      D' ⊆ g '' ball 0 1 ∧ (∀ z, g z ∈ D' → z.im < 0) ∧
        split g h ≫ merge g h = split g h' ≫ merge g h' := by
  obtain ⟨φ, hφ, hφg⟩ := hg.exists_isWindow h hD
  obtain ⟨T', D', φ', h', hφ', hr, hD', e⟩ := h.exists_map_split_comp_map_merge_eq hφ
  refine ⟨T', D', h', hD'.trans ((image_subset_range _ _).trans hφg), fun z hz => ?_, ?_⟩
  · obtain ⟨w, hw, h1⟩ := hD' hz
    have h2 := im_neg_of_two_lt_re hg hφ hφg hup hw
    rwa [h1, g.symm_apply_apply] at h2
  · rw [split_eq_map h hg hφ fun z _ => hφg (mem_range_self z), (merge_eq_map h hg hφ.mirror
      (image_subset_iff.2 fun z _ => hφg (mem_range_self _))).1, e,
      split_eq_map h' hg hφ' fun z _ => hφg (hr (mem_range_self z)), (merge_eq_map h' hg hφ'
      (image_subset_iff.2 fun z _ => hφg (hr (mem_range_self z)))).1]

/-- **A handle on a strand does not depend on its place**: circles in a window with one strand,
which may also lie on different sides of the strand, split off the strand and merge with it again in
the same way. -/
theorem split_merge (hg : IsStrand S g) (h : AddsDisc S T D) (h' : AddsDisc S T' D')
    (hD : D ⊆ g '' ball 0 1) (hD' : D' ⊆ g '' ball 0 1) :
    split g h ≫ merge g h = split g h' ≫ merge g h' := by
  obtain ⟨g', hg', hgg', hg'c⟩ := hg.exists_comp_conj
  -- circles below the strand
  have hdn : ∀ {T T' : DiskCob3 B} {D D' : Set ℂ} (h : AddsDisc S T D) (h' : AddsDisc S T' D'),
      D ⊆ g '' ball 0 1 → D' ⊆ g '' ball 0 1 → (∀ z, g z ∈ D → z.im < 0) →
        (∀ z, g z ∈ D' → z.im < 0) → split g h ≫ merge g h = split g h' ≫ merge g h' := by
    intro T T' D D' h h' hD hD' hdn hdn'
    obtain ⟨h1, h2⟩ := merge_eq_merge h hg hg' hgg'.subset (hgg' ▸ hD)
    obtain ⟨h3, h4⟩ := merge_eq_merge h' hg hg' hgg'.subset (hgg' ▸ hD')
    rw [← h1, ← h2, ← h3, ← h4]
    exact split_merge_of_im_pos hg' h h' (hgg' ▸ hD) (hgg' ▸ hD')
      (fun z hz => neg_neg_iff_pos.1 (hdn _ (hg'c z ▸ hz)))
      fun z hz => neg_neg_iff_pos.1 (hdn' _ (hg'c z ▸ hz))
  rcases hg.im_pos_or h hD with hup | hup <;> rcases hg.im_pos_or h' hD' with hup' | hup'
  · exact split_merge_of_im_pos hg h h' hD hD' hup hup'
  · obtain ⟨T₁, D₁, h₁, hD₁, hdn₁, e⟩ := exists_opposite hg h hD hup
    exact e.trans (hdn h₁ h' hD₁ hD' hdn₁ hup')
  · obtain ⟨T₁, D₁, h₁, hD₁, hdn₁, e⟩ := exists_opposite hg h' hD' hup'
    exact (hdn h h₁ hD hD₁ hup hdn₁).trans e.symm
  · exact hdn h h' hD hD' hup hup'

end BarNatan.DiskCob3l
