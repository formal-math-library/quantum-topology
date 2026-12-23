/-
Arcs of a cylinder as graphs over the height near a level they cross.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Arcs as graphs over the height

An arc in `S × [0, 1]` that rises from the bottom is, at small heights, the graph of a smooth
function of the height in a window at its end point; so it is at great heights if it rises to the
top.  An immersed arc that crosses a middle level once and is such a graph on both sides of it
crosses transversally, so the two functions fit together smoothly.

## Main results

* `Clasper.exists_graph_zero`, `Clasper.exists_graph_one`: the two ends.
* `Clasper.exists_graph_middle`: the middle level.
* `Clasper.exists_contDiffOn_cutoff`: extension of such a function to all heights.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- A smooth function on the interval that vanishes only at the lower end and has positive
derivative there has a smooth inverse near that end. -/
theorem exists_inverse_near_zero {h : ℝ → ℝ} (hs : ContDiffOn ℝ ∞ h (Icc 0 1)) (h0 : h 0 = 0)
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < h t) (hd : 0 < derivWithin h (Icc 0 1) 0) :
    ∃ ε > 0, ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc 0 ε) ∧ g 0 = 0 ∧ MapsTo g (Icc 0 ε) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t ≤ ε → g (h t) = t := by
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, 0 < derivWithin h (Icc 0 1) t :=
    ((hs.continuousOn_derivWithin hu (by simp)) 0 (by simp)).eventually (lt_mem_nhds hd)
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set a := min (b / 2) 1 with ha
  have ha0 : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have hsub : Icc 0 a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ha1
  have hpos' : ∀ t ∈ Icc 0 a, 0 < derivWithin h (Icc 0 1) t := fun t ht =>
    hb' ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            linarith [ht.2.trans (min_le_left (b / 2) 1)], hsub ht⟩
  have hmono : StrictMonoOn h (Icc 0 a) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 a) (hs.continuousOn.mono hsub) fun t ht => by
      rw [interior_Icc] at ht
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le ha1))]
      exact hpos' t (Ioo_subset_Icc_self ht)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ha1)
    (hs.continuousOn.mono (Icc_subset_Icc ha0.le le_rfl))
  set ε := h t₀ / 2 with hε
  have hε0 : 0 < ε := half_pos (hpos t₀ ⟨ha0.trans_le ht₀.1, ht₀.2⟩)
  have hhigh : ∀ t ∈ Icc a 1, ε < h t := fun t ht =>
    (half_lt_self (hpos t₀ ⟨ha0.trans_le ht₀.1, ht₀.2⟩)).trans_le (isMinOn_iff.1 hmin t ht)
  have hεa : ε ≤ h a := (hhigh a ⟨le_rfl, ha1⟩).le
  have hex : ∀ s ∈ Icc 0 ε, ∃ t ∈ Icc 0 a, h t = s := fun s hs' =>
    intermediate_value_Icc ha0.le (hs.continuousOn.mono hsub)
      ⟨by rw [h0]; exact hs'.1, hs'.2.trans hεa⟩
  set g : ℝ → ℝ := fun s => invFunOn h (Icc 0 a) s with hgdef
  have hgm : ∀ s ∈ Icc 0 ε, g s ∈ Icc 0 a ∧ h (g s) = s := fun s hs' =>
    ⟨invFunOn_mem (hex s hs'), invFunOn_eq (hex s hs')⟩
  have hgl : ∀ t ∈ Icc 0 a, g (h t) = t := fun t ht => hmono.injOn.leftInvOn_invFunOn ht
  have hgc : ContinuousOn g (Icc 0 ε) := by
    have hcl : IsCompact (Icc (0 : ℝ) a) := isCompact_Icc
    have : CompactSpace (Icc (0 : ℝ) a) := isCompact_iff_compactSpace.1 hcl
    have hc : Continuous fun s : Icc (0 : ℝ) ε => (⟨g s, (hgm s s.2).1⟩ : Icc (0 : ℝ) a) := by
      have hemb : Topology.IsEmbedding ((Icc (0 : ℝ) a).domRestrict h) :=
        ((hs.continuousOn.mono hsub).domRestrict.isClosedEmbedding fun x y e =>
          Subtype.ext (hmono.injOn x.2 y.2 e)).isEmbedding
      rw [hemb.continuous_iff]
      exact continuous_subtype_val.congr fun s => ((hgm s s.2).2).symm
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)
  refine ⟨ε, hε0, g, fun s hs' => ?_, ?_, fun s hs' => hsub (hgm s hs').1, fun t ht hle => ?_⟩
  · refine Canon.contDiffWithinAt_of_rightInvOn (f := h) (uniqueDiffOn_Icc ha0)
      (uniqueDiffOn_Icc hε0) (hs.mono hsub) hgc (fun z hz => (hgm z hz).1)
      (fun z hz => (hgm z hz).2) hs' ?_
    have hz := (hgm s hs').1
    have hne : fderivWithin ℝ h (Icc 0 a) (g s) 1 ≠ 0 := by
      have hd' : HasDerivWithinAt h (derivWithin h (Icc 0 1) (g s)) (Icc 0 a) (g s) :=
        ((hs.differentiableOn (by simp) _ (hsub hz)).hasDerivWithinAt).mono hsub
      rw [← derivWithin, hd'.derivWithin (uniqueDiffOn_Icc ha0 _ hz)]
      exact (hpos' _ hz).ne'
    have hinj : Injective (fderivWithin ℝ h (Icc 0 a) (g s)) := fun u v huv => by
      have e : ∀ w : ℝ, fderivWithin ℝ h (Icc 0 a) (g s) w =
          w * fderivWithin ℝ h (Icc 0 a) (g s) 1 := fun w => by
        conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul]
        rfl
      rw [e u, e v] at huv
      exact mul_right_cancel₀ hne huv
    exact ⟨hinj, LinearMap.injective_iff_surjective.1
      (show Injective (fderivWithin ℝ h (Icc 0 a) (g s)).toLinearMap from hinj)⟩
  · conv_lhs => rw [← h0]
    exact hgl 0 ⟨le_rfl, ha0.le⟩
  · rcases le_or_gt t a with hta | hta
    · exact hgl t ⟨ht.1, hta⟩
    · exact absurd hle (not_le.2 (hhigh t ⟨hta.le, ht.2⟩))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {φ : V → S} (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
  (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) I φ q))

include hφ hemb hbij in
/-- An arc that rises from the bottom at the centre of a window is, at small heights, a graph over
the height in the window. -/
theorem exists_graph_zero {p : ℝ → S} {h : ℝ → ℝ} (hp : ContMDiffOn 𝓘(ℝ) I ∞ p (Icc 0 1))
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (h0 : h 0 = 0) (hp0 : p 0 = φ 0)
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < h t) (hd : 0 < derivWithin h (Icc 0 1) 0) :
    ∃ ε > 0, ∃ f : ℝ → V, ContDiffOn ℝ ∞ f (Icc 0 ε) ∧ f 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t ≤ ε → p t = φ (f (h t)) := by
  obtain ⟨ε₀, hε₀, g, hg, hg0, hgm, hgl⟩ := exists_inverse_near_zero hh h0 hpos hd
  have hq : ContMDiffOn 𝓘(ℝ) I ∞ (fun s => p (g s)) (Icc 0 ε₀) := hp.comp hg.contMDiffOn hgm
  have hev : ∀ᶠ s in 𝓝[Icc 0 ε₀] (0 : ℝ), p (g s) ∈ range φ := by
    refine (hq.continuousOn 0 ⟨le_rfl, hε₀.le⟩).eventually_mem (hemb.isOpen_range.mem_nhds ?_)
    show p (g 0) ∈ range φ
    rw [hg0, hp0]
    exact ⟨0, rfl⟩
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min (b / 2) ε₀ with hε
  have hε' : 0 < ε := lt_min (by linarith) hε₀
  have hmem : ∀ s ∈ Icc 0 ε, p (g s) ∈ range φ := fun s hs => hb'
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2.trans (min_le_left (b / 2) ε₀)], hs.1, hs.2.trans (min_le_right _ _)⟩
  refine ⟨ε, hε', fun s => invFun φ (p (g s)), fun s hs => ?_, ?_, fun t ht hle => ?_⟩
  · obtain ⟨q, hq'⟩ := hmem s hs
    have hi : ContMDiffAt I 𝓘(ℝ, V) ∞ (invFun φ) (p (g s)) :=
      hq' ▸ Canon.contMDiffAt_invFun hφ hemb (hbij q)
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1
      (hi.comp_contMDiffWithinAt s (hq s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩))).mono
      (Icc_subset_Icc le_rfl (min_le_right _ _))
  · show invFun φ (p (g 0)) = 0
    rw [hg0, hp0]
    exact leftInverse_invFun hemb.injective 0
  · have hmt : h t ∈ Icc 0 ε := ⟨by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact h0.ge
      · exact (hpos t ⟨hlt, ht.2⟩).le, hle⟩
    obtain ⟨q, hq'⟩ := hmem _ hmt
    rw [hgl t ht (hle.trans (min_le_right _ _))] at hq'
    show p t = φ (invFun φ (p (g (h t))))
    rw [hgl t ht (hle.trans (min_le_right _ _)), invFun_eq ⟨q, hq'⟩]

include hφ hemb hbij in
/-- An arc that rises to the top at the centre of a window is, at great heights, a graph over the
height in the window. -/
theorem exists_graph_one {p : ℝ → S} {h : ℝ → ℝ} (hp : ContMDiffOn 𝓘(ℝ) I ∞ p (Icc 0 1))
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (h1 : h 1 = 1) (hp1 : p 1 = φ 0)
    (hlt : ∀ t ∈ Ico (0 : ℝ) 1, h t < 1) (hd : derivWithin h (Icc 0 1) 1 ≠ 0) :
    ∃ ε > 0, ∃ f : ℝ → V, ContDiffOn ℝ ∞ f (Icc (1 - ε) 1) ∧ f 1 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - ε ≤ h t → p t = φ (f (h t)) := by
  have hr : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set h' : ℝ → ℝ := fun t => 1 - h (1 - t) with hh'
  have hhs : ContDiffOn ℝ ∞ h' (Icc 0 1) :=
    contDiffOn_const.sub (hh.comp hr.contDiffOn hm)
  have hd' : HasDerivWithinAt h' (derivWithin h (Icc 0 1) 1) (Icc 0 1) 0 := by
    have e : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc 0 1) (0 : ℝ) :=
      ((hasDerivAt_id' (0 : ℝ)).const_sub 1).hasDerivWithinAt
    have h2 : HasDerivWithinAt h (derivWithin h (Icc 0 1) 1) (Icc 0 1) (1 - 0) := by
      rw [sub_zero]
      exact (hh.differentiableOn (by simp) 1 (by simp)).hasDerivWithinAt
    exact ((h2.comp (0 : ℝ) e hm).const_sub 1).congr_deriv (by ring)
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < h' t := fun t ht => by
    simp only [hh', sub_pos]
    exact hlt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd0 : 0 < derivWithin h' (Icc 0 1) 0 := by
    rw [hd'.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp))]
    refine lt_of_le_of_ne ?_ hd.symm
    have hmin : IsLocalMinOn h' (Icc 0 1) 0 := eventually_nhdsWithin_of_forall fun t ht => by
      rcases eq_or_lt_of_le ht.1 with e | e
      · subst e
        exact le_rfl
      · show h' 0 ≤ h' t
        rw [show h' 0 = 0 by simp [hh', h1]]
        exact (hpos t ⟨e, ht.2⟩).le
    have h1' : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
      refine mem_posTangentConeAt_of_segment_subset ?_
      rw [zero_add, segment_eq_Icc zero_le_one]
    simpa using hmin.hasFDerivWithinAt_nonneg hd'.hasFDerivWithinAt h1'
  obtain ⟨ε, hε, f, hf, hf0, hfe⟩ := exists_graph_zero hφ hemb hbij (p := fun t => p (1 - t))
    (hp.comp hr.contMDiff.contMDiffOn hm) hhs (by simp [hh', h1]) (by simpa using hp1) hpos hd0
  refine ⟨ε, hε, fun s => f (1 - s), hf.comp hr.contDiffOn fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simpa using hf0, fun t ht hle => ?_⟩
  have := hfe (1 - t) (hm ht) (by simp only [hh', sub_sub_cancel]; linarith)
  simpa [hh'] using this

include hφ hemb in
/-- An immersed arc that crosses the middle level once, at the centre of a window, and is on each
side a graph over the height in the window crosses transversally: it is a graph near the level. -/
theorem exists_graph_middle {p : ℝ → S} {h : ℝ → ℝ} (hp : ContMDiffOn 𝓘(ℝ) I ∞ p (Icc 0 1))
    (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hvel : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin h (Icc 0 1) t ≠ 0 ∨
      mfderivWithin 𝓘(ℝ) I p (Icc 0 1) t (1 : ℝ) ≠ 0)
    (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) I φ q)) {ε : ℝ} (hε : 0 < ε) {f₁ f₂ : ℝ → V}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (Icc (1 / 2 - ε) (1 / 2))) (hf₁0 : f₁ (1 / 2) = 0)
    (hf₂ : ContDiffOn ℝ ∞ f₂ (Icc (1 / 2) (1 / 2 + ε))) (hf₂0 : f₂ (1 / 2) = 0)
    (he₁ : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (1 / 2 - ε) (1 / 2) → p t = φ (f₁ (h t)))
    (he₂ : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (1 / 2) (1 / 2 + ε) → p t = φ (f₂ (h t))) :
    ∃ δ > 0, ∃ f : ℝ → V, ContDiffOn ℝ ∞ f (Icc (1 / 2 - δ) (1 / 2 + δ)) ∧ f (1 / 2) = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (1 / 2 - δ) (1 / 2 + δ) → p t = φ (f (h t)) := by
  classical
  obtain ⟨τ, hτ, hτh⟩ := intermediate_value_Icc zero_le_one hh.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (h 0) (h 1) by rw [h0, h1]; norm_num)
  have hτi : τ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hτ.1 fun e => ?_, lt_of_le_of_ne hτ.2 fun e => ?_⟩
    · rw [← e, h0] at hτh
      norm_num at hτh
    · rw [e, h1] at hτh
      norm_num at hτh
  set f : ℝ → V := fun s => if s ≤ 1 / 2 then f₁ s else f₂ s with hf
  have hfe : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (1 / 2 - ε) (1 / 2 + ε) → p t = φ (f (h t)) :=
    fun t ht hb => by
      by_cases hle : h t ≤ 1 / 2
      · simp only [hf, hle, if_true]
        exact he₁ t ht ⟨hb.1, hle⟩
      · simp only [hf, hle, if_false]
        exact he₂ t ht ⟨(not_le.1 hle).le, hb.2⟩
  have hf0 : f (1 / 2) = 0 := (if_pos le_rfl).trans hf₁0
  have hmid : Icc (1 / 2 - ε) (1 / 2 + ε) ∈ 𝓝 (1 / 2 : ℝ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 τ := Icc_mem_nhds hτi.1 hτi.2
  have hhat : ContDiffAt ℝ ∞ h τ := hh.contDiffAt hI
  have hnear : ∀ᶠ t in 𝓝 τ, t ∈ Icc (0 : ℝ) 1 ∧ h t ∈ Icc (1 / 2 - ε) (1 / 2 + ε) :=
    (eventually_of_mem hI fun t ht => ht).and
      (hhat.continuousAt.eventually (hτh.symm ▸ hmid))
  -- the crossing is transversal
  have hd : deriv h τ ≠ 0 := by
    intro h0'
    obtain ⟨L₁, hL₁⟩ := hf₁.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
    obtain ⟨L₂, hL₂⟩ := hf₂.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
    set L := max (L₁ : ℝ) L₂
    have hbd : ∀ s ∈ Icc (1 / 2 - ε) (1 / 2 + ε), ‖f s‖ ≤ L * ‖s - 1 / 2‖ := fun s hs => by
      by_cases hle : s ≤ 1 / 2
      · simp only [hf, hle, if_true]
        have := hL₁.norm_sub_le (x := s) ⟨hs.1, hle⟩ (y := 1 / 2) ⟨by linarith, le_rfl⟩
        rw [hf₁0, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · simp only [hf, hle, if_false]
        have := hL₂.norm_sub_le (x := s) ⟨(not_le.1 hle).le, hs.2⟩ (y := 1 / 2)
          ⟨le_rfl, by linarith⟩
        rw [hf₂0, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hsmall : (fun t => h t - 1 / 2) =o[𝓝 τ] fun t => t - τ := by
      have := hasDerivAt_iff_isLittleO.1 ((hhat.differentiableAt (by simp)).hasDerivAt)
      simpa [h0', hτh] using this
    have hbig : (fun t => f (h t)) =O[𝓝 τ] fun t => h t - 1 / 2 :=
      Asymptotics.IsBigO.of_bound L (hnear.mono fun t ht => hbd _ ht.2)
    have hc : HasDerivAt (fun t => f (h t)) (0 : V) τ := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [hτh, hf0, sub_zero, smul_zero]
      exact hbig.trans_isLittleO hsmall
    have heq : p =ᶠ[𝓝 τ] φ ∘ fun t => f (h t) := hnear.mono fun t ht => hfe t ht.1 ht.2
    rcases hvel τ hτ with hv | hv
    · exact hv ((derivWithin_of_mem_nhds hI).trans h0')
    · refine hv ?_
      rw [mfderivWithin_of_mem_nhds hI, heq.mfderiv_eq]
      have hc' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, V) (fun t => f (h t)) τ
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : V)) := hc.hasFDerivAt.hasMFDerivAt
      rw [mfderiv_comp τ (hφ.mdifferentiableAt (by simp)) hc'.mdifferentiableAt, hc'.mfderiv]
      show mfderiv 𝓘(ℝ, V) I φ (f (h τ)) ((1 : ℝ) • (0 : V)) = 0
      rw [smul_zero]
      exact map_zero _
  -- the inverse of the height near the level
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (deriv h τ) hd)
  have hL : HasFDerivAt h (L : ℝ →L[ℝ] ℝ) τ :=
    ((hhat.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).congr_fderiv (by ext; simp [L])
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hhat.localInverse hL hn with hg
  have hgs : ContDiffAt ℝ ∞ g (1 / 2) := hτh ▸ hhat.to_localInverse hL hn
  have hgτ : g (1 / 2) = τ := hτh ▸ hhat.localInverse_apply_image hL hn
  have hright : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), h (g s) = s :=
    hτh ▸ (hhat.hasStrictFDerivAt' hL hn).eventually_right_inverse
  have hfat : ContDiffAt ℝ ∞ f (1 / 2) := by
    have hpat : ContMDiffAt 𝓘(ℝ) I ∞ p (g (1 / 2)) := hgτ.symm ▸ hp.contMDiffAt hI
    have hpτ : p τ = φ 0 := by rw [hfe τ hτ (by rw [hτh]; exact mem_of_mem_nhds hmid), hτh, hf0]
    have hiv : ContMDiffAt I 𝓘(ℝ, V) ∞ (invFun φ) (p (g (1 / 2))) := by
      rw [hgτ, hpτ]
      exact Canon.contMDiffAt_invFun hφ hemb (hbij 0)
    refine (contMDiffAt_iff_contDiffAt.1 (hiv.comp (1 / 2)
      (hpat.comp (1 / 2) hgs.contMDiffAt))).congr_of_eventuallyEq ?_
    have htd : Tendsto g (𝓝 (1 / 2)) (𝓝 τ) := hgτ ▸ hgs.continuousAt
    filter_upwards [hright, htd.eventually hnear] with s hs hs'
    show f s = invFun φ (p (g s))
    rw [hfe _ hs'.1 hs'.2, hs, leftInverse_invFun hemb.injective]
  refine ⟨ε / 2, by linarith, f, fun s hs => ?_, hf0,
    fun t ht hb => hfe t ht ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
  · refine ((hf₁.contDiffAt (Icc_mem_nhds (by linarith [hs.1]) hlt)).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [gt_mem_nhds hlt] with r hr using if_pos hr.le
  · exact hfat.contDiffWithinAt
  · refine ((hf₂.contDiffAt (Icc_mem_nhds hgt (by linarith [hs.2]))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [lt_mem_nhds hgt] with r hr using if_neg (not_le.2 hr)

omit [FiniteDimensional ℝ V] in
/-- A function smooth near one level of the interval is near it the restriction of one smooth on
the interval and zero away from it. -/
theorem exists_contDiffOn_cutoff {f : ℝ → V} {ℓ ε : ℝ} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (Icc (ℓ - ε) (ℓ + ε) ∩ Icc 0 1)) :
    ∃ F : ℝ → V, ContDiffOn ℝ ∞ F (Icc 0 1) ∧ (∀ s, |s - ℓ| ≤ ε / 3 → F s = f s) ∧
      ∀ s, ε ≤ |s - ℓ| → F s = 0 := by
  let b : ContDiffBump ℓ := ⟨ε / 3, 2 * ε / 3, by linarith, by linarith⟩
  have hz : ∀ s, 2 * ε / 3 ≤ |s - ℓ| → b s = 0 := fun s hs =>
    b.zero_of_le_dist (by rwa [Real.dist_eq])
  refine ⟨fun s => b s • f s, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · by_cases h : |s - ℓ| < ε
    · refine b.contDiff.contDiffAt.contDiffWithinAt.smul ((hf s ⟨⟨by linarith [(abs_lt.1 h).1],
        by linarith [(abs_lt.1 h).2]⟩, hs⟩).mono_of_mem_nhdsWithin ?_)
      exact inter_mem (mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith [(abs_lt.1 h).1]) (by linarith [(abs_lt.1 h).2])))
        self_mem_nhdsWithin
    · refine ((contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := s)).eventually
        (lt_mem_nhds (show 2 * ε / 3 < |s - ℓ| by linarith [not_lt.1 h]))] with r hr
      simp [hz r hr.le]
  · simp [b.one_of_mem_closedBall (x := s) (by rwa [Metric.mem_closedBall, Real.dist_eq])]
  · simp [hz s (by linarith)]

end Clasper
