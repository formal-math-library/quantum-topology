/-
Circles that merge with a strand and split off it.
-/
import Canon.Lemmas.BarNatan.DiskCob3.MovedDisc
import Canon.Lemmas.BarNatan.DiskCob3.PlugInterchange
import Canon.Lemmas.BarNatan.DiskCob3.Strand
import Canon.Lemmas.BarNatan.DiskCob3l.MergeWindow
import Canon.Lemmas.BarNatan.Proofs.RigidCircle
import Canon.Lemmas.Jordan.DiameterGerm

/-!
# Circles that merge with a strand

Let a disc `g` meet a smoothing in one strand, and let a circle be added inside `g`, off the strand.
Modulo the local relations there is one way in which the circle merges with the strand inside `g`,
and one way in which it splits off the strand.

## Main definitions

* `BarNatan.DiskCob3l.merge g h`, `BarNatan.DiskCob3l.split g h`: the circle merges with the strand,
  and it splits off the strand.

## Main results

* `BarNatan.DiskCob3.AddsDisc.map_merge_eq`: merging does not depend on the window.
* `BarNatan.DiskCob3l.birth_merge`, `BarNatan.DiskCob3l.split_death`: a circle that is born and
  merges, or splits off and dies, leaves nothing.
* `BarNatan.DiskCob3l.trace_merge_trace`: merging is natural for homeomorphisms of the disc.
* `BarNatan.DiskCob3l.exists_square`: merging is natural for cobordisms off the disc `g`.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open DiskCob3l (proj)

variable {B : Set ℂ} {S T S' T' : DiskCob3 B} {D : Set ℂ} {g k : ℂ ≃ₜ ℂ} {φ φ' : ℂ → ℂ}

/-! ### Windows in a window with one strand -/

/-- A circle in a window with one strand is seen, with the strand, through a smaller window. -/
theorem IsStrand.exists_isWindow (hg : IsStrand S g) (h : AddsDisc S T D)
    (hD : D ⊆ g '' ball 0 1) : ∃ φ, IsWindow S.curve D φ ∧ range φ ⊆ g '' ball 0 1 := by
  obtain ⟨f, hf⟩ := h.isDisc
  have hn : f.trans g.symm '' closedBall 0 1 = g ⁻¹' D := by
    rw [← g.image_symm, ← hf, ← image_comp]
    rfl
  have hD' : g ⁻¹' D ⊆ ball 0 1 := fun z hz => g.injective.mem_set_image.1 (hD hz)
  obtain ⟨T₀, hT₀⟩ := exists_addsDisc diameter (f.trans g.symm) (hn.trans_subset hD') (by
    rw [hn]
    exact disjoint_left.2 fun z hz hz' => disjoint_left.1 h.disjoint
      ((hg.mem_iff z (mem_closedBall_zero_iff.2 hz.1)).2 hz.2) hz')
  rw [hn] at hT₀
  obtain ⟨φ, hφ⟩ := hT₀.exists_isWindow ⟨0, mem_diameter.2 (by simp)⟩
  have hr : range (g ∘ φ) ⊆ g '' ball 0 1 := by
    rw [range_comp]
    exact image_mono hφ.range_subset
  refine ⟨g ∘ φ, ⟨g.isOpenEmbedding.comp hφ.isOpenEmbedding,
    hr.trans ((image_mono ball_subset_closedBall).trans hg.image_subset), ?_, fun z => ?_⟩, hr⟩
  · rw [image_comp, hφ.image_square, image_preimage_eq D g.surjective]
  · have h1 := hφ.range_subset (mem_range_self z)
    rw [Function.comp_apply, hg.mem_iff _ (ball_subset_closedBall h1), ← hφ.mem_iff, mem_diameter,
      and_iff_right (mem_ball_zero_iff.1 h1).le]

/-- A circle in a window with one strand lies on one side of the strand. -/
theorem IsStrand.im_pos_or (hg : IsStrand S g) (h : AddsDisc S T D) (hD : D ⊆ g '' ball 0 1) :
    (∀ z, g z ∈ D → 0 < z.im) ∨ ∀ z, g z ∈ D → z.im < 0 := by
  have h1 : _root_.IsPreconnected (Complex.im '' (g ⁻¹' D)) := by
    obtain ⟨f, rfl⟩ := h.isDisc
    rw [← g.image_symm]
    exact (((convex_closedBall 0 1).isPreconnected.image f f.continuous.continuousOn).image g.symm
      g.symm.continuous.continuousOn).image _ Complex.continuous_im.continuousOn
  have h0 : (0 : ℝ) ∉ Complex.im '' (g ⁻¹' D) := by
    rintro ⟨z, hz, hz0⟩
    have hz1 := g.injective.mem_set_image.1 (hD hz)
    exact disjoint_left.1 h.disjoint ((hg.mem_iff z (ball_subset_closedBall hz1)).2 hz0) hz
  by_contra! h2
  obtain ⟨⟨z, hz, hz'⟩, w, hw, hw'⟩ := h2
  exact h0 (h1.ordConnected.out (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) ⟨hz', hw'⟩)

/-- A window whose left part lies in a window with one strand, above the strand. -/
theorem IsWindow.germ (hφ : IsWindow S.curve D φ) (hg : IsStrand S g)
    (hup : ∀ z, g z ∈ D → 0 < z.im) (hφg : φ '' leftPart ⊆ g '' ball 0 1) :
    (g.symm ∘ φ ∘ leftMap).Injective ∧ Continuous (g.symm ∘ φ ∘ leftMap) ∧
      MapsTo (g.symm ∘ φ ∘ leftMap) (closedBall 0 1) (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ((g.symm ∘ φ ∘ leftMap) z).im = 0 ↔ z.im = 0) ∧
      0 < ((g.symm ∘ φ ∘ leftMap) (4 / 7 * Complex.I)).im := by
  have hm : MapsTo (g.symm ∘ φ ∘ leftMap) (closedBall 0 1) (ball 0 1) := fun z hz => by
    obtain ⟨w, hw, h⟩ := hφg (mem_image_of_mem φ (mem_image_of_mem leftMap hz))
    rw [Function.comp_apply, Function.comp_apply, ← h, g.symm_apply_apply]
    exact hw
  refine ⟨g.symm.injective.comp (hφ.injective.comp injective_leftMap),
    g.symm.continuous.comp (hφ.isOpenEmbedding.continuous.comp continuous_leftMap), hm,
    fun z hz => ?_, hup _ ?_⟩
  · rw [← hg.mem_iff _ (ball_subset_closedBall (hm hz)), Function.comp_apply, g.apply_symm_apply,
      Function.comp_apply, hφ.mem_iff]
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)))
    have h2 : (leftMap z).re = -2 + 7 / 2 * z.im := rfl
    rw [h2, abs_eq (by norm_num)]
    constructor
    · rintro (h3 | h3) <;> linarith
    · intro h3
      right
      rw [h3]
      ring
  · rw [Function.comp_apply, g.apply_symm_apply, Function.comp_apply, hφ.apply_mem_iff]
    have h3 : leftMap (4 / 7 * Complex.I) = 0 := by
      refine Complex.ext ?_ ?_ <;> norm_num [leftMap]
    rw [h3]
    constructor <;> simp

/-- Two windows whose left parts lie in a window with one strand, above the strand and in its
direction, are carried to each other. -/
theorem AddsDisc.exists_carries_of_isStrand (h : AddsDisc S T D) (hg : IsStrand S g)
    (hup : ∀ z, g z ∈ D → 0 < z.im) (hφ : IsWindow S.curve D φ) (hφ' : IsWindow S.curve D φ')
    (hφg : φ '' leftPart ⊆ g '' ball 0 1) (hφg' : φ' '' leftPart ⊆ g '' ball 0 1)
    (hdir : ((g.symm ∘ φ ∘ leftMap) (-1)).re < ((g.symm ∘ φ ∘ leftMap) 1).re)
    (hdir' : ((g.symm ∘ φ' ∘ leftMap) (-1)).re < ((g.symm ∘ φ' ∘ leftMap) 1).re) :
    ∃ (k : ℂ ≃ₜ ℂ) (hS : Carries k S S) (hT : Carries k T T), EqOn (k ∘ φ) φ' leftPart ∧
      (proj B).map (traceIso hS).hom = 𝟙 _ ∧ (proj B).map (traceIso hT).hom = 𝟙 _ := by
  have hD : D ⊆ g '' ball 0 1 := by
    rw [← hφ.image_square]
    exact (image_mono square_subset_leftPart).trans hφg
  obtain ⟨hi, hc, hm, hline, ha⟩ := hφ.germ hg hup hφg
  obtain ⟨hi', hc', hm', hline', ha'⟩ := hφ'.germ hg hup hφg'
  obtain ⟨k, hk, him, hkφ⟩ := Jordan.exists_homeomorph_comp_eq hc.continuousOn hi.injOn hm hline
    hc'.continuousOn hi'.injOn hm' hline' (a := 4 / 7 * Complex.I) (by
      rw [mem_closedBall_zero_iff]
      norm_num) (by norm_num) ha ha' hdir hdir'
  have hkS : Carries k diameter diameter := by
    refine ⟨hk, ?_⟩
    ext z
    obtain ⟨z, rfl⟩ := k.surjective z
    rw [k.injective.mem_set_image, mem_diameter, mem_diameter]
    refine and_congr ⟨IsInner.norm_le_one hk, fun h => ?_⟩ (him z).symm
    exact k.symm_apply_apply z ▸ IsInner.norm_le_one (IsInner.symm hk) h
  have hP := plugs_diameter hg.image_subset hg.mem_iff
  have hS := hkS.plug hP hP
  have hkφ' : EqOn (conj g k ∘ φ) φ' leftPart := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : k (g.symm (φ (leftMap w))) = g.symm (φ' (leftMap w)) := hkφ w hw
    rw [Function.comp_apply, conj_apply, h1, g.apply_symm_apply]
  have hkD : conj g k '' D = D := by
    conv_lhs => rw [← hφ.image_square, ← image_comp,
      (hkφ'.mono square_subset_leftPart).image_eq, hφ'.image_square]
  have hT : Carries (conj g k) T T :=
    ⟨hS.isInner, by rw [h.curve_eq, image_union, hS.image_eq, Homeomorph.image_frontier, hkD]⟩
  refine ⟨conj g k, hS, hT, hkφ', ?_, ?_⟩
  · rw [← plug_traceIso_hom hP hkS hP, (isCircleFree_of_isArc isArc_diameter).trace_self_hom,
      plug_id, CategoryTheory.Functor.map_id]
  · obtain ⟨r, hr, hk⟩ := hk
    refine h.map_traceIso_eq_id hg.image_subset hg.mem_iff hD ⟨r, hr, fun z hz => ?_⟩ hT hkD
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [g.injective.mem_set_image, mem_closedBall_zero_iff, not_le] at hz
    rw [conj_apply, g.symm_apply_apply, hk w hz]

theorem image_conjCLE_leftPart : Complex.conjCLE '' leftPart = leftPart := by
  have h : ∀ z ∈ leftPart, Complex.conjCLE z ∈ leftPart := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨mirror w, ?_, Complex.ext ?_ ?_⟩
    · rw [mem_closedBall_zero_iff] at hw ⊢
      rwa [show mirror w = -Complex.conjCLE w from rfl, norm_neg, Complex.conjCLE_apply,
        Complex.norm_conj]
    · rw [leftMap, im_mirror]
      rfl
    · rw [leftMap, re_mirror]
      exact mul_neg 2 w.re
  exact Subset.antisymm (image_subset_iff.2 h) fun z hz => ⟨_, h z hz, Complex.conj_conj z⟩

/-- **Merging does not depend on the window**, for a circle above the strand. -/
theorem AddsDisc.map_merge_eq_of_im_pos (h : AddsDisc S T D) (hg : IsStrand S g)
    (hup : ∀ z, g z ∈ D → 0 < z.im) (hφ : IsWindow S.curve D φ) (hφ' : IsWindow S.curve D φ')
    (hφg : φ '' leftPart ⊆ g '' ball 0 1) (hφg' : φ' '' leftPart ⊆ g '' ball 0 1) :
    (proj B).map (h.merge hφ) = (proj B).map (h.merge hφ') ∧
      (proj B).map (reverse (h.merge hφ)) = (proj B).map (reverse (h.merge hφ')) := by
  -- the windows are turned in the direction of the strand
  have hdir : ∀ {φ : ℂ → ℂ} (hφ : IsWindow S.curve D φ), φ '' leftPart ⊆ g '' ball 0 1 →
      ∃ (φ₁ : ℂ → ℂ) (hφ₁ : IsWindow S.curve D φ₁), φ₁ '' leftPart ⊆ g '' ball 0 1 ∧
        ((g.symm ∘ φ₁ ∘ leftMap) (-1)).re < ((g.symm ∘ φ₁ ∘ leftMap) 1).re ∧
          h.merge hφ₁ = h.merge hφ := by
    intro φ hφ hφg
    obtain ⟨hi, -, -, hline, -⟩ := hφ.germ hg hup hφg
    have h1 : ((g.symm ∘ φ ∘ leftMap) (-1)).re ≠ ((g.symm ∘ φ ∘ leftMap) 1).re := fun h1 => by
      have h2 := hi (Complex.ext h1 (((hline (-1) (by simp)).2 (by simp)).trans
        ((hline 1 (by simp)).2 (by simp)).symm))
      norm_num [Complex.ext_iff] at h2
    rcases h1.lt_or_gt with h1 | h1
    · exact ⟨φ, hφ, hφg, h1, rfl⟩
    · have h2 : ∀ x : ℝ, Complex.conjCLE (leftMap x) = leftMap (-x) := fun x => by
        refine Complex.ext ?_ ?_ <;> simp [leftMap]
      refine ⟨_, hφ.comp_conj, ?_, ?_, h.merge_comp_conj hφ⟩
      · rwa [image_comp, image_conjCLE_leftPart]
      · have h3 := h2 1
        have h4 := h2 (-1)
        rw [Complex.ofReal_one] at h3
        rw [Complex.ofReal_neg, Complex.ofReal_one, neg_neg] at h4
        simp only [Function.comp_apply, h3, h4]
        exact h1
  obtain ⟨φ₁, hφ₁, h1, h2, h3⟩ := hdir hφ hφg
  obtain ⟨φ₁', hφ₁', h1', h2', h3'⟩ := hdir hφ' hφg'
  obtain ⟨k, hS, hT, hk, hkS, hkT⟩ := h.exists_carries_of_isStrand hg hup hφ₁ hφ₁' h1 h1' h2 h2'
  have h4 : move hT hS (h.merge hφ₁) = h.merge hφ₁' :=
    (h.move_merge hφ₁ hS hT).trans ((h.image hS hT).merge_congr (hφ₁.image hS) h hφ₁' hk)
  rw [← h3, ← h3', ← h4, reverse_move]
  have h5 := congrArg (proj B).map (traceIso_hom_comp_move hT hS (h.merge hφ₁))
  have h6 := congrArg (proj B).map (traceIso_hom_comp_move hS hT (reverse (h.merge hφ₁)))
  rw [Functor.map_comp, Functor.map_comp, hkS, hkT, Category.id_comp, Category.comp_id] at h5 h6
  exact ⟨h5.symm, h6.symm⟩

/-- The window with one strand, turned over. -/
theorem IsStrand.exists_comp_conj (hg : IsStrand S g) : ∃ g' : ℂ ≃ₜ ℂ, IsStrand S g' ∧
    g' '' ball 0 1 = g '' ball 0 1 ∧ ∀ z, g' z = g (Complex.conjCLE z) := by
  have h1 : Complex.conjCLE '' ball 0 1 = ball 0 1 :=
    (Complex.conjLIE.image_ball 0 1).trans (by rw [map_zero])
  have h2 : Complex.conjCLE '' closedBall 0 1 = closedBall 0 1 :=
    (Complex.conjLIE.image_closedBall 0 1).trans (by rw [map_zero])
  have h3 : ∀ A, Complex.conjCLE.toHomeomorph.trans g '' A = g '' (Complex.conjCLE '' A) :=
    image_comp g Complex.conjCLE
  refine ⟨Complex.conjCLE.toHomeomorph.trans g, ⟨?_, fun z hz => ?_⟩, ?_, fun _ => rfl⟩
  · rw [h3, h2]
    exact hg.image_subset
  · exact (hg.mem_iff _ (h2.subset (mem_image_of_mem _ hz))).trans neg_eq_zero
  · rw [h3, h1]

/-- **Merging does not depend on the window**: all windows whose left part lies in a window with
one strand give the same morphisms modulo the local relations. -/
theorem AddsDisc.map_merge_eq (h : AddsDisc S T D) (hg : IsStrand S g) (hφ : IsWindow S.curve D φ)
    (hφ' : IsWindow S.curve D φ') (hφg : φ '' leftPart ⊆ g '' ball 0 1)
    (hφg' : φ' '' leftPart ⊆ g '' ball 0 1) :
    (proj B).map (h.merge hφ) = (proj B).map (h.merge hφ') ∧
      (proj B).map (reverse (h.merge hφ)) = (proj B).map (reverse (h.merge hφ')) := by
  have hD : D ⊆ g '' ball 0 1 := by
    rw [← hφ.image_square]
    exact (image_mono square_subset_leftPart).trans hφg
  rcases hg.im_pos_or h hD with hup | hdn
  · exact h.map_merge_eq_of_im_pos hg hup hφ hφ' hφg hφg'
  · obtain ⟨g', hg', hgg', hg'c⟩ := hg.exists_comp_conj
    rw [← hgg'] at hφg hφg'
    refine h.map_merge_eq_of_im_pos hg' (fun z hz => ?_) hφ hφ' hφg hφg'
    rw [hg'c] at hz
    have := hdn _ hz
    rw [show (Complex.conjCLE z).im = -z.im from rfl] at this
    linarith

end BarNatan.DiskCob3

namespace BarNatan.DiskCob3l

open DiskCob3

variable {B : Set ℂ} {S T S' T' : DiskCob3 B} {D : Set ℂ} {g g' k : ℂ ≃ₜ ℂ} {φ : ℂ → ℂ}

open Classical in
/-- The circle that bounds the disc `D` merges with the strand in the window `g`. -/
def merge (g : ℂ ≃ₜ ℂ) (h : AddsDisc S T D) : (proj B).obj T ⟶ (proj B).obj S :=
  if H : ∃ φ, IsWindow S.curve D φ ∧ φ '' leftPart ⊆ g '' ball 0 1 then
    (proj B).map (h.merge H.choose_spec.1)
  else 0

open Classical in
/-- The circle that bounds the disc `D` splits off the strand in the window `g`. -/
def split (g : ℂ ≃ₜ ℂ) (h : AddsDisc S T D) : (proj B).obj S ⟶ (proj B).obj T :=
  if H : ∃ φ, IsWindow S.curve D φ ∧ φ '' leftPart ⊆ g '' ball 0 1 then
    (proj B).map (reverse (h.merge H.choose_spec.1))
  else 0

variable (h : AddsDisc S T D) (hg : IsStrand S g)

include hg

/-- Merging and splitting are given by every window whose left part lies in the window `g`. -/
theorem merge_eq_map (hφ : IsWindow S.curve D φ) (hφg : φ '' leftPart ⊆ g '' ball 0 1) :
    merge g h = (proj B).map (h.merge hφ) ∧ split g h = (proj B).map (reverse (h.merge hφ)) := by
  have H : ∃ φ, IsWindow S.curve D φ ∧ φ '' leftPart ⊆ g '' ball 0 1 := ⟨φ, hφ, hφg⟩
  rw [merge, split, dif_pos H, dif_pos H]
  exact h.map_merge_eq hg _ hφ H.choose_spec.2 hφg

/-- Splitting is given by every window whose right part lies in the window `g`. -/
theorem split_eq_map (hφ : IsWindow S.curve D φ)
    (hφg : ∀ z, mirror z ∈ leftPart → φ z ∈ g '' ball 0 1) :
    split g h = (proj B).map (h.split hφ) := by
  have h1 := (merge_eq_map h hg hφ.mirror (image_subset_iff.2 fun z hz =>
    hφg _ ((mirror_mirror z).symm ▸ hz))).2
  rw [h1, h.reverse_merge]
  have h2 : ∀ {ψ : ℂ → ℂ} (hψ : IsWindow S.curve D ψ), ψ = φ → h.split hψ = h.split hφ := by
    rintro _ _ rfl
    rfl
  rw [h2 _ (funext fun z => congrArg φ (mirror_mirror z))]

variable (hD : D ⊆ g '' ball 0 1)

include hD

/-- Merging and splitting are given by a window inside the disc `g`. -/
theorem exists_merge_eq_map : ∃ (φ : ℂ → ℂ) (hφ : IsWindow S.curve D φ), range φ ⊆ g '' ball 0 1 ∧
    merge g h = (proj B).map (h.merge hφ) ∧ split g h = (proj B).map (reverse (h.merge hφ)) := by
  obtain ⟨φ, hφ, hφg⟩ := hg.exists_isWindow h hD
  exact ⟨φ, hφ, hφg, merge_eq_map h hg hφ ((image_subset_range _ _).trans hφg)⟩

/-- A circle that is born and merges with the strand leaves nothing. -/
theorem birth_merge : (proj B).map h.birth ≫ merge g h = 𝟙 _ := by
  obtain ⟨φ, hφ, -, h1, -⟩ := exists_merge_eq_map h hg hD
  rw [h1, h.map_birth_comp_map_merge]

/-- A circle that splits off the strand and dies leaves nothing. -/
theorem split_death : split g h ≫ (proj B).map h.death = 𝟙 _ := by
  obtain ⟨φ, hφ, -, -, h1⟩ := exists_merge_eq_map h hg hD
  rw [h1, h.reverse_merge, h.map_split_comp_map_death]

/-- Merging is a cobordism which is vertical off the disc `g`. -/
theorem exists_homMk_eq_merge : ∃ (C : Set (ℂ × ℝ)) (hC : IsCobordism T S C),
    IsVerticalOff (g '' closedBall 0 1) C ∧ (proj B).map (DiskCob3.homMk C hC) = merge g h := by
  obtain ⟨φ, hφ, hφg, h1, -⟩ := exists_merge_eq_map h hg hD
  refine ⟨_, h.isCobordism_merge hφ, fun z hz => hφ.isVerticalOff_mergeSolid z fun hz' => hz ?_,
    h1.symm⟩
  exact image_mono ball_subset_closedBall (hφg (image_subset_range _ _ hz'))

omit hD in
/-- A smaller disc gives the same morphisms. -/
theorem merge_eq_merge (hg' : IsStrand S g') (hgg' : g' '' ball 0 1 ⊆ g '' ball 0 1)
    (hD : D ⊆ g' '' ball 0 1) : merge g' h = merge g h ∧ split g' h = split g h := by
  obtain ⟨φ, hφ, hφg, h1, h2⟩ := exists_merge_eq_map h hg' hD
  obtain ⟨h3, h4⟩ := merge_eq_map h hg hφ ((image_subset_range _ _).trans (hφg.trans hgg'))
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- Merging and splitting are natural for homeomorphisms of the disc. -/
theorem trace_merge_trace (hS : Carries k S S') (hT : Carries k T T')
    (h' : AddsDisc S' T' (k '' D)) :
    (traceIso hT).hom ≫ h'.death = h.death ≫ (traceIso hS).hom ∧
      h.birth ≫ (traceIso hT).hom = (traceIso hS).hom ≫ h'.birth ∧
      (proj B).map (traceIso hT).hom ≫ merge (g.trans k) h' =
        merge g h ≫ (proj B).map (traceIso hS).hom ∧
      split g h ≫ (proj B).map (traceIso hT).hom =
        (proj B).map (traceIso hS).hom ≫ split (g.trans k) h' := by
  obtain ⟨φ, hφ, hφg, h1, h2⟩ := exists_merge_eq_map h hg hD
  obtain ⟨h3, h4⟩ := merge_eq_map h' (hg.image hS) (hφ.image hS) (by
    rw [image_comp, image_trans]
    exact image_mono ((image_subset_range _ _).trans hφg))
  have h5 : move hT hS (h.merge hφ) = h'.merge (hφ.image hS) := h.move_merge hφ hS hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← traceIso_hom_comp_move hT hS h.death, h.move_death hS hT]
  · rw [← traceIso_hom_comp_move hS hT h.birth, h.move_birth hS hT]
  · rw [h1, h3, ← Functor.map_comp, ← Functor.map_comp, ← traceIso_hom_comp_move hT hS, h5]
  · rw [h2, h4, ← Functor.map_comp, ← Functor.map_comp, ← traceIso_hom_comp_move hS hT,
      ← reverse_move, h5]

/-- The circle may be moved in a disc inside `g` that the smoothing does not meet. -/
theorem trace_merge {N : Set ℂ} {n : ℂ ≃ₜ ℂ} (hn : n '' closedBall 0 1 = N)
    (hN : N ⊆ g '' ball 0 1) (hNS : Disjoint S.curve N) (hk : ∀ z ∉ N, k z = z)
    (hT : Carries k T T') (h' : AddsDisc S T' (k '' D)) :
    (traceIso hT).hom ≫ h'.death = h.death ∧ h.birth ≫ (traceIso hT).hom = h'.birth ∧
      (proj B).map (traceIso hT).hom ≫ merge g h' = merge g h ∧
        split g h ≫ (proj B).map (traceIso hT).hom = split g h' := by
  subst hn
  have hnb : n '' closedBall 0 1 ⊆ ball 0 1 :=
    hN.trans ((image_mono ball_subset_closedBall).trans hg.image_subset)
  have hS := carries_of_disjoint hT.isInner hNS hk
  have hS1 := traceIso_hom_eq_id_of_disjoint hnb hNS hk hS
  obtain ⟨h1, h2, h3, h4⟩ := trace_merge_trace h hg hD hS hT h'
  have hkg : g.trans k '' ball 0 1 = g '' ball 0 1 := by
    rw [image_trans]
    have h5 : ∀ z ∈ g '' ball 0 1, k z ∈ g '' ball 0 1 := fun z hz => by
      by_cases hkz : k z ∈ n '' closedBall 0 1
      · exact hN hkz
      · rwa [k.injective (hk _ hkz)]
    refine Subset.antisymm (image_subset_iff.2 h5) fun z hz => ?_
    by_cases hz' : z ∈ n '' closedBall 0 1
    · refine ⟨k.symm z, hN ?_, k.apply_symm_apply z⟩
      by_contra h6
      have h7 := hk _ h6
      rw [k.apply_symm_apply] at h7
      exact h6 (h7 ▸ hz')
    · exact ⟨z, hz, hk z hz'⟩
  have hD' : k '' D ⊆ g '' ball 0 1 := by
    rw [← hkg, image_trans]
    exact image_mono hD
  obtain ⟨h8, h9⟩ := merge_eq_merge h' hg (hg.image hS) hkg.subset (hkg ▸ hD')
  rw [hS1] at h1 h2 h3 h4
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  rw [CategoryTheory.Functor.map_id, Category.comp_id, h8] at h3
  rw [CategoryTheory.Functor.map_id, Category.id_comp, h9] at h4
  exact ⟨h1, h2, h3, h4⟩

omit hg hD in
/-- Merging and splitting are natural for cobordisms that are vertical off a closed set which the
disc `g` does not meet. -/
theorem exists_square {W : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) (hW : IsClosed W)
    (vC : IsVerticalOff W C) (hD : Disjoint W D) :
    ∃ (T' : DiskCob3 B) (h' : AddsDisc S' T' D) (f : T ⟶ T'),
      h.death ≫ DiskCob3.homMk C hC = f ≫ h'.death ∧
      h.birth ≫ f = DiskCob3.homMk C hC ≫ h'.birth ∧
      ∀ g, IsStrand S g → Disjoint W (g '' closedBall 0 1) → D ⊆ g '' ball 0 1 →
        merge g h ≫ (proj B).map (DiskCob3.homMk C hC) = (proj B).map f ≫ merge g h' ∧
          split g h ≫ (proj B).map f = (proj B).map (DiskCob3.homMk C hC) ≫ split g h' := by
  obtain ⟨T', h', E, hE, vE, hCE, h1, h2⟩ := h.exists_square hC hW vC hD
  refine ⟨T', h', DiskCob3.homMk E hE, h1, h2, fun g hg hWg hDg => ?_⟩
  have hSS' : ∀ z ∈ g '' closedBall 0 1, z ∈ S.curve ↔ z ∈ S'.curve := fun z hz =>
    hC.mem_curve_iff_of_isVerticalOff vC (disjoint_right.1 hWg hz)
  have hg' : IsStrand S' g :=
    ⟨hg.image_subset, fun z hz => by rw [← hSS' _ (mem_image_of_mem g hz), hg.mem_iff z hz]⟩
  obtain ⟨φ, hφ, hφg, h3, h4⟩ := exists_merge_eq_map h hg hDg
  have hφg' := hφg.trans (image_mono ball_subset_closedBall)
  have hφ' : IsWindow S'.curve D φ := ⟨hφ.isOpenEmbedding, hφ.range_subset, hφ.image_square,
    fun z => by rw [← hSS' _ (hφg' (mem_range_self z)), hφ.mem_iff]⟩
  obtain ⟨h5, h6⟩ := merge_eq_map h' hg' hφ' ((image_subset_range _ _).trans hφg)
  have hgc : IsClosed (g '' closedBall 0 1) := g.isClosedMap _ isClosed_closedBall
  have v₁ := hφ.isVerticalOff_mergeSolid.mono ((image_subset_range _ _).trans hφg')
  have v₂ := hφ'.isVerticalOff_mergeSolid.mono ((image_subset_range _ _).trans hφg')
  have e : ∀ z ∈ g '' closedBall 0 1, ∀ t, (z, t) ∈ windowSurface S.curve φ mergeSolid ↔
      (z, t) ∈ windowSurface S'.curve φ mergeSolid := fun z hz t =>
    and_congr_right' (or_congr_left (and_congr_right' (hSS' z hz)))
  have h7 : h.merge hφ ≫ DiskCob3.homMk C hC = DiskCob3.homMk E hE ≫ h'.merge hφ' :=
    homMk_comp_homMk_comm hgc hW hWg.symm (h.isCobordism_merge hφ) hC hE (h'.isCobordism_merge hφ')
      v₁ v₂ vC vE e hCE
  have h8 : reverse (h.merge hφ) ≫ DiskCob3.homMk E hE =
      DiskCob3.homMk C hC ≫ reverse (h'.merge hφ') :=
    homMk_comp_homMk_comm hgc hW hWg.symm (h.isCobordism_merge hφ).reverse hE hC
      (h'.isCobordism_merge hφ').reverse v₁.reverse v₂.reverse vE vC (fun z hz t => e z hz (1 - t))
      fun z hz t => (hCE z hz t).symm
  rw [h3, h4, h5, h6, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, h7, h8]
  exact ⟨rfl, rfl⟩

end BarNatan.DiskCob3l
