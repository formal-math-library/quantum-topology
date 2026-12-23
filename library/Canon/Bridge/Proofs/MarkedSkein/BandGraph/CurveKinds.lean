/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionKinds
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopKinds

/-!
# Every connected irreducible curve has a kind

A connected irreducible curve is isotopic to a curve of a smooth model, so it is a simple path
between marked points or a simple closed curve.  The closed curve is essential, and the path is
an arc or, if it cuts out an unpunctured digon, a curve parallel to a boundary segment.

## Main results

* `MarkedSurface.Realisation.exists_isCurveOf_of_isIrreducible`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace MarkedSurface

/-- The point of a half of the unit circle at a time in the unit interval, with the height scaled
into the disc. -/
private def chord (s t : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨⟨Real.cos (Real.pi * t), max (-1) (min 1 s) * Real.sin (Real.pi * t)⟩, by
    have hs : (max (-1) (min 1 s)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), sq_nonneg (Real.sin (Real.pi * t))]⟩

private theorem continuous_chord : Continuous fun q : ℝ × ℝ => chord q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  have : (fun q : ℝ × ℝ => (⟨Real.cos (Real.pi * q.2),
      max (-1) (min 1 q.1) * Real.sin (Real.pi * q.2)⟩ : ℂ)) = fun q =>
      (Real.cos (Real.pi * q.2) : ℂ) +
        ((max (-1) (min 1 q.1) * Real.sin (Real.pi * q.2) : ℝ) : ℂ) * Complex.I :=
    funext fun q => (Complex.mk_eq_add_mul_I _ _)
  rw [this]
  fun_prop

/-- A connected set in the union of two closed sets that meet in `N` only is in one of them. -/
private theorem subset_or_of_inter_subset {X : Type*} [TopologicalSpace X] {J A B N : Set X}
    (hJ : IsPreconnected J) (hA : IsClosed A) (hB : IsClosed B) (hAB : J ⊆ A ∪ B)
    (hJN : Disjoint J N) (h : A ∩ B ⊆ N) : J ⊆ A ∨ J ⊆ B := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hxA⟩ := not_subset.1 hne.1
  obtain ⟨y, hy, hyB⟩ := not_subset.1 hne.2
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hJ A B hA hB hAB
    ⟨y, hy, (hAB hy).resolve_right hyB⟩ ⟨x, hx, (hAB hx).resolve_left hxA⟩
  exact disjoint_left.1 hJN hz (h hz')

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}

namespace Realisation

variable [Finite ι] {R : Realisation o T}

/-- A simple path that cuts out an unpunctured digon is parallel to a boundary segment. -/
theorem exists_isSegmentCurve_of_cutsOutUnpuncturedPolygon (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (m : TriangulatedModel R) {γ : unitInterval → S} (hγ : Continuous γ) (h0 : γ 0 ∈ M)
    (h1 : γ 1 ∈ M) (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S)
    (hirr : IsIrreducible (↑M : Set S) (range γ)) (hconn : IsConnected (range γ \ ↑M))
    (hpoly : CutsOutUnpuncturedPolygon (𝓡∂ 2) M (range γ)) :
    ∃ s, R.IsSegmentCurve s (range γ) := by
  obtain ⟨e, hec, hinj, hsub, hsup, hv⟩ := hpoly
  have hcurve : ∀ {x}, x ∈ range γ → x ∉ M → x ∉ (𝓡∂ 2).boundary S := by
    rintro _ ⟨t, rfl⟩ hM
    exact (hint t (fun h => hM (h ▸ h0)) fun h => hM (h ▸ h1)).2
  have hproper : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → ((chord s t : ℂ) ≠ 1 ∧ (chord s t : ℂ) ≠ -1) := by
    intro s t ht
    have hp : Real.pi * t ∈ Ioo 0 Real.pi :=
      ⟨mul_pos Real.pi_pos ht.1, by nlinarith [Real.pi_pos, ht.2]⟩
    have hlt : Real.cos (Real.pi * t) < 1 := by
      simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) (Ioo_subset_Icc_self hp) hp.1
    have hgt : -1 < Real.cos (Real.pi * t) := by
      simpa using Real.strictAntiOn_cos (Ioo_subset_Icc_self hp) (right_mem_Icc.2 Real.pi_pos.le) hp.2
    exact ⟨fun h => hlt.ne (congrArg Complex.re h), fun h => hgt.ne' (congrArg Complex.re h)⟩
  have hoff : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → e (chord s t) ∉ M := fun s t ht hM =>
    (hv _ hM).1.elim (hproper s t ht).1 (hproper s t ht).2
  let side : Bool → ℝ := fun b => cond b 1 (-1)
  let G : Bool → ℝ → S := fun b t => e (chord (side b) t)
  have hGc : ∀ b, Continuous (G b) := fun b =>
    hec.comp (continuous_chord.comp (continuous_const.prodMk continuous_id))
  have hside : ∀ b, max (-1) (min 1 (side b)) = side b := fun b => by
    cases b <;> simp [side]
  have hGi : ∀ b c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, G b s = G c t → s = t ∧ b = c := by
    intro b c s hs t ht h
    have hz : chord (side b) s = chord (side c) t := by
      rcases hinj _ _ h with h' | ⟨-, h'⟩
      · exact h'
      · rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
        exacts [absurd h' (hproper _ t ht).2, absurd h' (hproper _ t ht).1]
    have hre := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) hz
    obtain rfl : s = t := mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
      ⟨mul_nonneg Real.pi_pos.le ht.1.le, mul_le_of_le_one_right Real.pi_pos.le ht.2.le⟩ hre)
    have him := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im) hz
    simp only [chord, hside] at him
    have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by nlinarith [Real.pi_pos, ht.2] : Real.pi * s < Real.pi)
    refine ⟨rfl, ?_⟩
    have := mul_right_cancel₀ hp.ne' him
    cases b <;> cases c <;> first | rfl | (norm_num [side] at this)
  -- the rim is the union of the two halves
  have hrim : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ sphere (0 : ℂ) 1 →
      ∃ b, ∃ t ∈ Icc (0 : ℝ) 1, chord (side b) t = z := by
    intro z hz
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm] at hz
      have h := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [hz, Complex.normSq_apply] at h
      nlinarith
    have hre : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg (z : ℂ).im], by nlinarith [sq_nonneg (z : ℂ).im]⟩
    set t := Real.arccos (z : ℂ).re / Real.pi
    have ht : Real.pi * t = Real.arccos (z : ℂ).re := by
      simp only [t]; field_simp [Real.pi_ne_zero]
    have hcos : Real.cos (Real.pi * t) = (z : ℂ).re := by
      rw [ht, Real.cos_arccos hre.1 hre.2]
    have hsin : Real.sin (Real.pi * t) = |(z : ℂ).im| := by
      rw [ht, Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    refine ⟨decide (0 ≤ (z : ℂ).im), t, ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, Subtype.ext (Complex.ext hcos ?_)⟩
    simp only [chord, hside, hsin]
    by_cases h : 0 ≤ (z : ℂ).im
    · simp [side, h, abs_of_nonneg h]
    · simp [side, h, abs_of_neg (lt_of_not_ge h)]
  have hrimG : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, G b t ∈ range γ ∪ (𝓡∂ 2).boundary S := fun b t _ => by
    refine hsup ⟨_, ?_, rfl⟩
    show ((chord (side b) t : ℂ)) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [chord, hside]
    cases b <;> simp [side] <;> nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hend : ∀ b, G b 0 = G true 0 ∧ G b 1 = G true 1 := fun b => by
    constructor <;> exact congrArg e (Subtype.ext (Complex.ext (by simp [chord]) (by simp [chord])))
  have hmarked : ∀ {x}, x ∈ range γ → x ∈ M → x = γ 0 ∨ x = γ 1 := by
    rintro _ ⟨t, rfl⟩ hM
    by_contra h
    push Not at h
    exact (hint t (fun e' => h.1 (e' ▸ rfl)) fun e' => h.2 (e' ▸ rfl)).1 hM
  have hcover : ∀ {x}, x ∈ range γ → x ∈ G true '' Icc 0 1 ∪ G false '' Icc 0 1 := fun hx => by
    obtain ⟨z, hz, rfl⟩ := hsub hx
    obtain ⟨b, t, ht, rfl⟩ := hrim z hz
    cases b
    exacts [Or.inr ⟨t, ht, rfl⟩, Or.inl ⟨t, ht, rfl⟩]
  have hends : ∀ {x}, x ∈ range γ → x ∈ M → x = G true 0 ∨ x = G true 1 := fun hx hM => by
    rcases hcover hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    all_goals first | exact absurd hM (hoff _ _ h) | exact Or.inl (hend _).1 | exact Or.inr (hend _).2
  have hγc : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hBc : IsClosed ((𝓡∂ 2).boundary S) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hdich : ∀ {J : Set S}, IsPreconnected J → Disjoint J ↑M →
      J ⊆ range γ ∪ (𝓡∂ 2).boundary S → J ⊆ range γ ∨ J ⊆ (𝓡∂ 2).boundary S :=
    fun hJ hJM hJs => subset_or_of_inter_subset hJ hγc hBc hJs hJM fun x hx => by
      by_contra hM
      exact hcurve hx.1 hM hx.2
  -- both corners are marked, as there is no monogon
  have hcorner : G true 0 ∈ M ∧ G true 1 ∈ M := by
    by_contra hnot
    obtain ⟨I, hI, hIs, hIM, hIall, hIe⟩ : ∃ I : Set ℝ, IsPreconnected I ∧
        (Ioo 0 1 ⊆ I ∧ I ⊆ Icc 0 1) ∧ (∀ b, ∀ t ∈ I, G b t ∉ M) ∧
        (∀ b, ∀ t ∈ Icc (0 : ℝ) 1, G b t ∉ M → t ∈ I) ∧
        ∃ q ∈ I, G true q = G false q := by
      rcases not_and_or.1 hnot with h | h
      · refine ⟨Ico 0 1, isPreconnected_Ico, ⟨Ioo_subset_Ico_self, Ico_subset_Icc_self⟩,
          fun b t ht => ?_, fun b t ht hM => ⟨ht.1, lt_of_le_of_ne ht.2 fun e' => hM ?_⟩,
          0, left_mem_Ico.2 one_pos, (hend false).1.symm⟩
        · rcases ht.1.eq_or_lt with rfl | h'
          exacts [(hend b).1.symm ▸ h, hoff _ t ⟨h', ht.2⟩]
        · rcases hends (mem_range_self 0) h0 with h' | h'
          exacts [absurd (h' ▸ h0) h, by rw [e', (hend b).2, ← h']; exact h0]
      · refine ⟨Ioc 0 1, isPreconnected_Ioc, ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩,
          fun b t ht => ?_, fun b t ht hM => ⟨lt_of_le_of_ne ht.1 fun e' => hM ?_, ht.2⟩,
          1, right_mem_Ioc.2 one_pos, (hend false).2.symm⟩
        · rcases ht.2.eq_or_lt with rfl | h'
          exacts [(hend b).2.symm ▸ h, hoff _ t ⟨ht.1, h'⟩]
        · rcases hends (mem_range_self 0) h0 with h' | h'
          exacts [by rw [← e', (hend b).1, ← h']; exact h0, absurd (h' ▸ h0) h]
    obtain ⟨q, hq, hqe⟩ := hIe
    have hJ : IsPreconnected (G true '' I ∪ G false '' I) :=
      IsPreconnected.union (G true q) (mem_image_of_mem _ hq) ⟨q, hq, hqe.symm⟩
        (hI.image _ (hGc _).continuousOn) (hI.image _ (hGc _).continuousOn)
    have hJγ : G true '' I ∪ G false '' I ⊆ range γ := by
      refine (hdich hJ (disjoint_left.2 ?_) ?_).resolve_right fun hJB => ?_
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact hIM _ t ht
      · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact hrimG _ t (hIs.2 ht)
      · obtain ⟨x, hx, hxM⟩ := hconn.nonempty
        refine hcurve hx hxM (hJB ?_)
        rcases hcover hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        exacts [Or.inl ⟨t, hIall _ t ht hxM, rfl⟩, Or.inr ⟨t, hIall _ t ht hxM, rfl⟩]
    have hinj' : Function.Injective e := fun z w h => by
      rcases hinj z w h with h' | ⟨hM, h'⟩
      · exact h'
      · have hcs : ∀ u : closedBall (0 : ℂ) 1, ((u : ℂ) = 1 → e u = G true 0) ∧
            ((u : ℂ) = -1 → e u = G true 1) := fun u =>
          ⟨fun hu => congrArg e (Subtype.ext (by rw [hu]; exact Complex.ext (by simp [chord]) (by simp [chord]))),
           fun hu => congrArg e (Subtype.ext (by rw [hu]; exact Complex.ext (by simp [chord]) (by simp [chord])))⟩
        rcases h' with ⟨hz, hw⟩ | ⟨hz, hw⟩
        · exact absurd ⟨(hcs z).1 hz ▸ hM, (hcs w).2 hw ▸ h ▸ hM⟩ hnot
        · exact absurd ⟨(hcs w).1 hw ▸ h ▸ hM, (hcs z).2 hz ▸ hM⟩ hnot
    have hone : ∀ {x}, x ∈ range γ → x ∈ M → x = γ 0 := fun {x} hx hM => by
      rcases hends hx hM with rfl | rfl <;> rcases hends (mem_range_self 0) h0 with h' | h'
      exacts [h'.symm, absurd ⟨hM, h' ▸ h0⟩ hnot, absurd ⟨h' ▸ h0, hM⟩ hnot, h'.symm]
    have himg : e '' {z | ‖(z : ℂ)‖ = 1} = range γ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨b, t, ht, rfl⟩ := hrim z (mem_sphere_zero_iff_norm.2 hz)
        have hmem : G b '' I ⊆ range γ := fun x hx => hJγ (by cases b <;> simp [hx])
        refine hγc.closure_subset (closure_mono ((image_mono hIs.1).trans hmem) ?_)
        exact image_closure_subset_closure_image (hGc b)
          (by rw [closure_Ioo zero_ne_one]; exact mem_image_of_mem _ ht)
      · obtain ⟨z, hz, rfl⟩ := hsub hx
        exact ⟨z, mem_sphere_zero_iff_norm.1 hz, rfl⟩
    refine hirr.2.2.2.2 ⟨range e, range γ, ∅, γ 0,
      ⟨e, (hec.isClosedEmbedding hinj').isEmbedding, rfl, himg⟩, isClosed_empty,
      (empty_union _).symm, by simp, Subset.antisymm ?_ ?_, mem_range_self _⟩
    · rintro _ ⟨⟨z, rfl⟩, hM⟩
      exact hone (hv z hM).2 hM
    · rintro x rfl
      obtain ⟨z, -, hz⟩ := hsub (mem_range_self (0 : unitInterval))
      exact ⟨⟨z, hz⟩, h0⟩
  have hcM : ∀ b, G b 0 ∈ M ∧ G b 1 ∈ M := fun b =>
    ⟨(hend b).1.symm ▸ hcorner.1, (hend b).2.symm ▸ hcorner.2⟩
  have hcl : ∀ {b} {F : Set S}, IsClosed F → G b '' Ioo 0 1 ⊆ F → G b '' Icc 0 1 ⊆ F :=
    fun {b F} hF h => (image_subset_iff.2 fun t ht => closure_minimal h hF
      (image_closure_subset_closure_image (hGc b)
        (by rw [closure_Ioo zero_ne_one]; exact mem_image_of_mem _ ht)))
  -- the curve is one of the halves
  obtain ⟨b, hb'⟩ : ∃ b, range γ \ ↑M ⊆ G b '' Icc 0 1 := by
    rcases subset_or_of_inter_subset (N := ↑M) hconn.isPreconnected
      (isCompact_Icc.image (hGc true)).isClosed (isCompact_Icc.image (hGc false)).isClosed
      (fun x hx => hcover hx.1) disjoint_sdiff_self_left (by
        rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
        · exact h ▸ (hcM false).1
        · exact h ▸ (hcM false).2
        · exact absurd (hGi true false s hs t h' h.symm).2 (by simp)) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  have hJ : ∀ c, G c '' Ioo 0 1 ⊆ range γ ∨ G c '' Ioo 0 1 ⊆ (𝓡∂ 2).boundary S := fun c =>
    hdich (isPreconnected_Ioo.image _ (hGc c).continuousOn)
      (disjoint_left.2 fun _ ⟨t, ht, ht'⟩ => ht' ▸ hoff _ t ht)
      (image_subset_iff.2 fun t ht => hrimG c t (Ioo_subset_Icc_self ht))
  have hbγ : G b '' Ioo 0 1 ⊆ range γ := (hJ b).resolve_right fun h => by
    obtain ⟨x, hx, hxM⟩ := hconn.nonempty
    exact hcurve hx hxM (hcl hBc h (hb' ⟨hx, hxM⟩))
  have hbeq : G b '' Icc 0 1 = range γ := by
    refine Subset.antisymm (hcl hγc hbγ) fun x hx => ?_
    by_cases hM : x ∈ M
    · rcases hends hx hM with rfl | rfl
      exacts [⟨0, left_mem_Icc.2 zero_le_one, (hend b).1⟩, ⟨1, right_mem_Icc.2 zero_le_one, (hend b).2⟩]
    · exact hb' ⟨hx, hM⟩
  have hcB : G (!b) '' Ioo 0 1 ⊆ (𝓡∂ 2).boundary S := (hJ _).resolve_left fun h => by
    obtain ⟨t, ht⟩ : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.2 one_pos
    obtain ⟨s, hs, hst⟩ := hb' ⟨h (mem_image_of_mem _ ht), hoff _ t ht⟩
    exact absurd (hGi b (!b) s hs t ht hst).2 (by cases b <;> simp)
  -- the segment of the other half
  let F : Fin R.segmentCount → Set S := fun s =>
    closure (Subtype.val '' R.triangulation.edgeSet (Sum.inr s))
  have hF : ∀ {s x}, x ∈ F s → ∀ hx : x ∉ M,
      (⟨x, hx⟩ : {y : S // y ∉ M}) ∈ R.triangulation.edgeSet (Sum.inr s) := fun {s x} h hx => by
    rw [← (R.triangulation.isClosed_edgeSet _).closure_eq]
    exact closure_subtype.2 h
  have hFcov : ∀ x ∈ G (!b) '' Ioo 0 1, ∃ s, x ∈ F s := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := (R.mem_boundary_iff_exists_segment hb (hoff _ t ht)).1
      (hcB (mem_image_of_mem _ ht))
    exact ⟨s, subset_closure ⟨_, hs, rfl⟩⟩
  obtain ⟨x₀, hx₀⟩ : (G (!b) '' Ioo 0 1).Nonempty := (nonempty_Ioo.2 one_pos).image _
  obtain ⟨s, hs⟩ := hFcov x₀ hx₀
  have hnotM : Disjoint (G (!b) '' Ioo 0 1) (↑M : Set S) :=
    disjoint_left.2 fun _ ⟨t, ht, ht'⟩ => ht' ▸ hoff _ t ht
  have hcF : G (!b) '' Icc 0 1 ⊆ F s := by
    refine hcl isClosed_closure ((subset_or_of_inter_subset (N := ↑M)
      (isPreconnected_Ioo.image _ (hGc _).continuousOn) isClosed_closure
      (isClosed_iUnion_of_finite fun t : {t // t ≠ s} => isClosed_closure (s := Subtype.val ''
        R.triangulation.edgeSet (Sum.inr t.1)))
      (fun x hx => ?_) hnotM fun x hx => ?_).resolve_right fun h => ?_)
    · obtain ⟨t, ht⟩ := hFcov x hx
      by_cases hts : t = s
      exacts [Or.inl (hts ▸ ht), Or.inr (mem_iUnion.2 ⟨⟨t, hts⟩, ht⟩)]
    · by_contra hM
      obtain ⟨t, ht⟩ := mem_iUnion.1 hx.2
      exact disjoint_left.1 (R.triangulation.edgeSet_disjoint fun e => t.2 (Sum.inr_injective e))
        (hF ht hM) (hF hx.1 hM)
    · obtain ⟨t, ht⟩ := mem_iUnion.1 (h hx₀)
      have hM := disjoint_left.1 hnotM hx₀
      exact disjoint_left.1 (R.triangulation.edgeSet_disjoint fun e => t.2 (Sum.inr_injective e))
        (hF ht hM) (hF hs hM)
  have hFeq : G (!b) '' Icc 0 1 = F s := by
    set A := m.U.edge (m.edgeEquiv (Sum.inr s))
    have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
      rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
    let E : ℝ → S := fun t => m.h (A t)
    have hEF : E '' Icc 0 1 = F s := by
      rw [← image_image m.h]
      exact Canon.IdealTriangulation.image_edge_eq_closure (m.image_inner _)
    refine Subset.antisymm hcF (hEF ▸ ?_)
    rintro _ ⟨t₀, ht₀, rfl⟩
    by_contra hout
    have hEc : ContinuousOn E (Icc 0 1) := m.h.continuous.comp_continuousOn A.continuousOn
    have hEM : ∀ t ∈ Ioo (0 : ℝ) 1, E t ∉ M := fun t ht h => A.notMem_marked t ht ((hmem _).2 h)
    have hE01 : E 0 ∈ M ∧ E 1 ∈ M := ⟨(hmem _).1 A.zero_mem, (hmem _).1 A.one_mem⟩
    have hKc : IsClosed (G (!b) '' Icc 0 1) := (isCompact_Icc.image (hGc _)).isClosed
    -- a point of the open segment outside the half
    obtain ⟨t₁, ht₁, hout₁⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, E t ∉ G (!b) '' Icc 0 1 := by
      by_contra hall
      push Not at hall
      refine hout (hKc.closure_subset (closure_mono
        (show E '' Ioo 0 1 ⊆ G (!b) '' Icc 0 1 from image_subset_iff.2 hall)
        ((hEc.mono (closure_Ioo (zero_ne_one' ℝ)).subset).image_closure ?_)))
      rw [closure_Ioo (zero_ne_one' ℝ)]
      exact mem_image_of_mem _ ht₀
    obtain ⟨I, hIc, hI01, hIi, q, hq, hqM, hIK⟩ : ∃ I : Set ℝ, IsCompact I ∧
        I ⊆ Icc (0 : ℝ) 1 ∧ InjOn E I ∧
        ∃ q ∈ I, (∀ t ∈ I, E t ∈ M → t = q) ∧ G (!b) '' Icc 0 1 ⊆ E '' I := by
      have key : ∀ {a c : ℝ}, a ≤ c → Icc a c ⊆ Icc (0 : ℝ) 1 → IsCompact (E '' Icc a c) :=
        fun _ h => isCompact_Icc.image_of_continuousOn (hEc.mono h)
      have h₀ : Icc 0 t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht₁.2.le
      have h₁ : Icc t₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht₁.1.le
      have hi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, E u = E v → E u ∉ M → u = v :=
        fun u hu v hv he hM => A.injOn
          ((eq_endpoints_or_mem_Ioo_of_mem_Icc hu).resolve_left (fun h => hM (h ▸ hE01.1))
            |>.resolve_left (fun h => hM (h ▸ hE01.2)))
          ((eq_endpoints_or_mem_Ioo_of_mem_Icc hv).resolve_left (fun h => hM (he ▸ h ▸ hE01.1))
            |>.resolve_left (fun h => hM (he ▸ h ▸ hE01.2))) (m.h.injective he)
      have hq₀ : ∀ u ∈ Icc 0 t₁, E u ∈ M → u = 0 := fun u hu hM => by
        by_contra h
        exact hEM u ⟨lt_of_le_of_ne hu.1 (Ne.symm h), hu.2.trans_lt ht₁.2⟩ hM
      have hq₁ : ∀ u ∈ Icc t₁ 1, E u ∈ M → u = 1 := fun u hu hM => by
        by_contra h
        exact hEM u ⟨ht₁.1.trans_le hu.1, lt_of_le_of_ne hu.2 h⟩ hM
      rcases subset_or_of_inter_subset (N := ↑M ∪ {E t₁})
        (isPreconnected_Ioo.image _ (hGc (!b)).continuousOn) (key ht₁.1.le h₀).isClosed
        (key ht₁.2.le h₁).isClosed
        (by
          rw [← image_union, Icc_union_Icc_eq_Icc ht₁.1.le ht₁.2.le, hEF]
          exact (image_mono Ioo_subset_Icc_self).trans hcF)
        (hnotM.union_right (disjoint_singleton_right.2 fun h =>
          hout₁ (image_mono Ioo_subset_Icc_self h)))
        (by
          rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
          by_cases hM : E u ∈ M
          · exact Or.inl hM
          · have := hi u (h₀ hu) v (h₁ hv) he.symm hM
            exact Or.inr (congrArg E (le_antisymm hu.2 (this ▸ hv.1)))) with h | h
      · refine ⟨_, isCompact_Icc, h₀, fun u hu v hv he => ?_, 0, left_mem_Icc.2 ht₁.1.le, hq₀,
          hcl (key ht₁.1.le h₀).isClosed h⟩
        by_cases hM : E u ∈ M
        exacts [(hq₀ u hu hM).trans (hq₀ v hv (he ▸ hM)).symm, hi u (h₀ hu) v (h₀ hv) he hM]
      · refine ⟨_, isCompact_Icc, h₁, fun u hu v hv he => ?_, 1, right_mem_Icc.2 ht₁.2.le, hq₁,
          hcl (key ht₁.2.le h₁).isClosed h⟩
        by_cases hM : E u ∈ M
        exacts [(hq₁ u hu hM).trans (hq₁ v hv (he ▸ hM)).symm, hi u (h₁ hu) v (h₁ hv) he hM]
    have : CompactSpace I := isCompact_iff_compactSpace.1 hIc
    have hψ := ((continuousOn_iff_continuous_domRestrict.1 (hEc.mono hI01)).isClosedEmbedding
      (injOn_iff_injective.1 hIi)).isEmbedding
    let ψ := hψ.toHomeomorph
    have hψr : ∀ x : unitInterval, G (!b) x ∈ range (I.domRestrict E) := fun x =>
      (range_domRestrict E I).symm ▸ hIK (mem_image_of_mem _ x.2)
    let τ : ℝ → ℝ :=
      IccExtend zero_le_one fun x : unitInterval => (ψ.symm ⟨G (!b) x, hψr x⟩ : ℝ)
    have hτc : ContinuousOn τ (Icc 0 1) := (continuous_subtype_val.comp (ψ.symm.continuous.comp
      (((hGc _).comp continuous_subtype_val).subtype_mk _))).Icc_extend'.continuousOn
    have hτ : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ I ∧ E (τ t) = G (!b) t := fun t ht => by
      simp only [τ, IccExtend_of_mem zero_le_one _ ht]
      exact ⟨Subtype.prop _, congrArg Subtype.val (ψ.apply_symm_apply ⟨_, hψr ⟨t, ht⟩⟩)⟩
    have hend₀ : τ 0 = q ∧ τ 1 = q :=
      ⟨hqM _ (hτ 0 (left_mem_Icc.2 zero_le_one)).1
          ((hτ 0 (left_mem_Icc.2 zero_le_one)).2 ▸ (hcM _).1),
        hqM _ (hτ 1 (right_mem_Icc.2 zero_le_one)).1
          ((hτ 1 (right_mem_Icc.2 zero_le_one)).2 ▸ (hcM _).2)⟩
    have hτi : InjOn τ (Ioo 0 1) := fun u hu v hv he =>
      (hGi _ _ u (Ioo_subset_Icc_self hu) v hv
        (((hτ u (Ioo_subset_Icc_self hu)).2.symm.trans (congrArg E he)).trans
          (hτ v (Ioo_subset_Icc_self hv)).2)).1
    have hne : τ (1 / 2) ≠ q := fun h => hoff _ (1 / 2) (by norm_num)
      (show G (!b) (1 / 2) ∈ M by
        rw [← (hτ (1 / 2) (by norm_num)).2, h, ← hend₀.1, (hτ 0 (left_mem_Icc.2 zero_le_one)).2]
        exact (hcM _).1)
    obtain ⟨v, hv⟩ : ∃ v, v ∈ uIoo q (τ (1 / 2)) := nonempty_uIoo.2 hne.symm
    obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc
      (hτc.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Icc_subset_Icc_right (by norm_num)))
      (show v ∈ uIcc (τ 0) (τ (1 / 2)) by rw [hend₀.1]; exact uIoo_subset_uIcc_self hv)
    obtain ⟨w, hw, hw'⟩ := intermediate_value_uIcc
      (hτc.mono (by rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; exact Icc_subset_Icc_left (by norm_num)))
      (show v ∈ uIcc (τ (1 / 2)) (τ 1) by rw [hend₀.2, uIcc_comm]; exact uIoo_subset_uIcc_self hv)
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hw
    have hu1 : u ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_of_le_of_ne hu.1 fun h => by
          rw [← h, hend₀.1] at hu'; exact left_notMem_uIoo (hu' ▸ hv),
        lt_of_le_of_ne hu.2 fun h => by rw [h] at hu'; exact right_notMem_uIoo (hu' ▸ hv)⟩
    have hw1 : w ∈ Ioo (1 / 2 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hw.1 fun h => by
          rw [← h] at hw'; exact right_notMem_uIoo (hw' ▸ hv),
        lt_of_le_of_ne hw.2 fun h => by rw [h, hend₀.2] at hw'; exact left_notMem_uIoo (hw' ▸ hv)⟩
    linarith [hτi ⟨hu1.1, by linarith [hu1.2]⟩ ⟨by linarith [hw1.1], hw1.2⟩ (hu'.trans hw'.symm),
      hu1.2, hw1.1]
  -- the homotopy across the disc
  refine ⟨s, hirr, hconn, fun q => e (chord ((1 - q.1) * side b + q.1 * side (!b)) q.2),
    (hec.comp (continuous_chord.comp (Continuous.prodMk
      (f := fun q : ℝ × ℝ => (1 - q.1) * side b + q.1 * side (!b)) (by fun_prop)
      continuous_snd))).continuousOn, ?_, ?_, fun u _ => ?_,
    fun u _ t ht => hoff _ t ht, ?_, ?_, ?_, ?_⟩
  · simpa [G] using (hcM b).1
  · simpa [G] using (hcM b).2
  · constructor <;> exact congrArg e (Subtype.ext (Complex.ext (by simp [chord]) (by simp [chord])))
  · intro u hu v hv h
    exact (hGi b b u (Ioo_subset_Icc_self hu) v hv (by simpa [G] using h)).1
  · simpa [G] using hbeq
  · intro u hu v hv h
    exact (hGi (!b) (!b) u (Ioo_subset_Icc_self hu) v hv (by simpa [G] using h)).1
  · simpa [G] using hFeq

/-- **Every connected irreducible curve has a kind.** -/
theorem exists_isCurveOf_of_isIrreducible (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {C : Set S}
    (hC : IsIrreducible (↑M : Set S) C) (hC' : IsConnected (C \ ↑M)) :
    ∃ k, R.IsCurveOf k C := by
  obtain ⟨m, C', hiso, -, hD⟩ := exists_triangulatedModel_of_groups R hb (k := 1)
    (n := fun _ => 1) (fun _ _ => C) (fun _ _ => ⟨hC, hC'⟩)
    fun _ i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨D, hn, hD, hDi⟩ := hD 0 0
  have hback : AmbientIsotopic (↑M) (m.h '' D.image) C :=
    hDi ▸ exists_isotopy_symm (hiso 0 0)
  have hirr : IsIrreducible (↑M : Set S) (m.h '' D.image) :=
    AmbientIsotopic.isIrreducible (exists_isotopy_symm hback) hC
  suffices ∃ k, R.IsCurveOf k (m.h '' D.image) from
    this.imp fun k h => h.of_ambientIsotopic hback
  let i : Fin D.numCurves := ⟨0, by omega⟩
  cases hi : D.isArc i
  · exact ⟨Sum.inl (Sum.inr (Quot.mk _ ⟨_,
      m.isEssentialLoopCurve_of_isIrreducible hb hn hD i hi hirr⟩)), ⟨_, rfl⟩⟩
  have hdom : Canon.MarkedSurface.paramDomain (D.isArc i) = Icc (0 : ℝ) 1 := by rw [hi]; rfl
  have hinn : Canon.MarkedSurface.innerDomain (D.isArc i) = Ioo (0 : ℝ) 1 := by rw [hi]; rfl
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  let γ : unitInterval → S := fun t => m.h (D.curve i t)
  have hγc : Continuous γ := m.h.continuous.comp
    (continuousOn_iff_continuous_domRestrict.1 ((D.isTransverse.continuousOn i).mono hdom.ge))
  have hγr : range γ = m.h '' D.image := by
    rw [show D.image = D.component i from Subset.antisymm (iUnion_subset fun k => by
        rw [show k = i from Fin.ext (by omega)]) (subset_iUnion D.component i),
      Canon.MarkedSurface.CurveDiagram.component, hdom, image_image, image_eq_range]
  have hmid : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 =>
    ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
  have hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S := fun t h0 h1 => by
    obtain ⟨hI, hM⟩ := D.isTransverse.2.2.2.2.1 i t (hinn ▸ hmid t h0 h1)
    refine ⟨fun h => hM ((hmem _).2 h), fun h => ?_⟩
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
      m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at h
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hI h
  have h0 : γ 0 ∈ M := (hmem _).1 (D.isTransverse.2.2.2.1 i hi false).1
  have h1 : γ 1 ∈ M := (hmem _).1 (D.isTransverse.2.2.2.1 i hi true).1
  have hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun s t e => by
    have hM : ∀ {u v : unitInterval}, γ u = γ v → u ≠ 0 → u ≠ 1 → v ≠ 0 ∧ v ≠ 1 := fun e hu hu' =>
      ⟨fun hv => (hint _ hu hu').1 (e ▸ hv ▸ h0), fun hv => (hint _ hu hu').1 (e ▸ hv ▸ h1)⟩
    by_cases hs : s ≠ 0 ∧ s ≠ 1
    · obtain ⟨ht0, ht1⟩ := hM e hs.1 hs.2
      obtain ⟨-, k, hk⟩ := hD i i s (hinn ▸ hmid s hs.1 hs.2) t (hinn ▸ hmid t ht0 ht1)
        (m.h.injective e)
      have a := hmid s hs.1 hs.2
      have b := hmid t ht0 ht1
      have h₁ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [b.2, a.1]
      have h₂ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [a.2, b.1]
      rw [Int.cast_lt] at h₁ h₂
      rw [show k = 0 by omega] at hk
      exact Or.inl (Subtype.ext (by simpa using hk.symm))
    · by_cases ht : t ≠ 0 ∧ t ≠ 1
      · exact absurd (hM e.symm ht.1 ht.2) hs
      · grind
  by_cases hpoly : CutsOutUnpuncturedPolygon (𝓡∂ 2) M (range γ)
  · obtain ⟨s, hs⟩ := exists_isSegmentCurve_of_cutsOutUnpuncturedPolygon hb m hγc h0 h1 hint
      (hγr ▸ hirr) (hγr ▸ by
        rw [show D.image = D.component i from Subset.antisymm (iUnion_subset fun k => by
          rw [show k = i from Fin.ext (by omega)]) (subset_iUnion D.component i),
          ← m.image_marked, ← image_sdiff m.h.injective]
        exact (D.isConnected_component_diff i).image _ m.h.continuous.continuousOn) hpoly
    exact ⟨Sum.inr s, hγr ▸ hs⟩
  · exact ⟨Sum.inl (Sum.inl (Arc.mk _ ⟨⟨γ, hγc, hγr, h0, h1, hinj, hint⟩, hγr ▸ hpoly⟩)), ⟨_, rfl⟩⟩

end Realisation

end MarkedSurface

end
