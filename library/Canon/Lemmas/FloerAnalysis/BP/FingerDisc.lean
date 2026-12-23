/-
The pair of circles in a disc that may cross lower circles.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.AddPair
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Finger discs

A finger disc of a pointed diagram with further points `R` is a disc whose part of radius two
meets neither upper circles, nor basepoints, nor points of `R`, and whose part around the left of
the two round circles about `± 1 / 2` meets no lower circle.  The two circles then form an added
pair: the left one is a small circle, the right one may cross lower circles on its way to the
point at `1`.  The centre is the new basepoint and the points at `± 1` are the further points that
go with it.  A straight finger disc is one in which the lower circles are vertical lines.

## Main results

* `FloerAnalysis.BP.IsFingerDisc`, `FloerAnalysis.BP.IsFingerDisc.stabilised`: the diagram.
* `FloerAnalysis.BP.IsStraightFinger.isFingerDisc`: straight finger discs.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- Removing the circle of a disc from the complement of a set gives one more component, the open
disc, and the others keep their marked points. -/
theorem existsUnique_mem_component_disc {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ψ : ℂ → S} {O : Set ℂ} (hψ : IsDisc ψ O)
    {c : ℂ} {R : ℝ} (hR : 1 < R) (hcO : ball c R ⊆ O) {L : Set S}
    (hL : Disjoint (ψ '' ball c R) L) {k : ℕ} {w : Fin k → S}
    (hw : ∀ m, w m ∉ ψ '' closedBall c 1) {p₀ : S} (hp₀ : p₀ ∈ ψ '' ball c 1)
    (hex : ∀ q ∉ L, ∃! m, w m ∈ connectedComponentIn Lᶜ q) :
    ∀ q ∉ range (discCircle ψ c) ∪ L,
      ∃! m, (Fin.cons p₀ w : Fin (k + 1) → S) m ∈
        connectedComponentIn (range (discCircle ψ c) ∪ L)ᶜ q := by
  intro q hq
  set T : Set S := (range (discCircle ψ c) ∪ L)ᶜ
  have h1R : closedBall c 1 ⊆ ball c R := closedBall_subset_ball hR
  set B : Set S := ψ '' ball c 1
  set K : Set S := ψ '' closedBall c 1
  have hK : IsClosed K := ((isCompact_closedBall c 1).image_of_continuousOn
    (hψ.contMDiffOn.continuousOn.mono (h1R.trans hcO))).isClosed
  have hB : IsOpen B := hψ.isOpen_image isOpen_ball
    ((ball_subset_ball hR.le).trans hcO)
  have hBK : B ⊆ K := image_mono ball_subset_closedBall
  have hcov : T ⊆ B ∪ Kᶜ := by
    intro x hx
    by_cases h : x ∈ K
    · obtain ⟨z, hz, rfl⟩ := h
      rw [← ball_union_sphere] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact absurd (Or.inl (range_discCircle ψ c ▸ mem_image_of_mem ψ hz)) hx
    · exact Or.inr h
  have hBT : B ⊆ T := by
    rintro x ⟨z, hz, rfl⟩ (h | h)
    · rw [range_discCircle] at h
      obtain ⟨z', hz', he⟩ := h
      obtain rfl := hψ.injOn (hcO (h1R (sphere_subset_closedBall hz')))
        (hcO (ball_subset_ball hR.le hz)) he
      exact (mem_ball.1 hz).ne hz'
    · exact disjoint_left.1 hL (mem_image_of_mem ψ (ball_subset_ball hR.le hz)) h
  have hBc : IsPreconnected B := (convex_ball c 1).isPreconnected.image _
    (hψ.contMDiffOn.continuousOn.mono ((ball_subset_ball hR.le).trans hcO))
  have hCc : IsPreconnected (connectedComponentIn T q) := isPreconnected_connectedComponentIn
  have hdis : Disjoint B Kᶜ := disjoint_left.2 fun x hx hx' => hx' (hBK hx)
  have hqC : q ∈ connectedComponentIn T q := mem_connectedComponentIn hq
  rcases hcov hq with hqB | hqK
  · -- the component is the open disc
    have hsub : connectedComponentIn T q ⊆ B :=
      hCc.subset_left_of_subset_union hB hK.isOpen_compl hdis
        ((connectedComponentIn_subset _ _).trans hcov) ⟨q, hqC, hqB⟩
    refine ⟨0, hBc.subset_connectedComponentIn hqB hBT hp₀, fun m hm => ?_⟩
    induction m using Fin.cases with
    | zero => rfl
    | succ m => exact absurd (hBK (hsub (by simpa using hm))) (hw m)
  · -- the component is an old one without the closed disc
    have hsub : connectedComponentIn T q ⊆ Kᶜ :=
      hCc.subset_right_of_subset_union hB hK.isOpen_compl hdis
        ((connectedComponentIn_subset _ _).trans hcov) ⟨q, hqC, hqK⟩
    have hqL : q ∉ L := fun h => hq (Or.inr h)
    set V : Set S := connectedComponentIn Lᶜ q
    have hiff : ∀ x ∈ Kᶜ, x ∈ V → x ∈ connectedComponentIn T q := by
      have hVT : V \ K ⊆ T := by
        rintro x ⟨hxV, hxK⟩ (h | h)
        · rw [range_discCircle] at h
          obtain ⟨z, hz, rfl⟩ := h
          exact hxK ⟨z, sphere_subset_closedBall hz, rfl⟩
        · exact connectedComponentIn_subset _ _ hxV h
      have hVK : IsPreconnected (V \ K) := by
        by_cases hmeet : (V ∩ K).Nonempty
        · obtain ⟨x, hxV, hxK⟩ := hmeet
          refine hψ.isPreconnected_diff_image_closedBall zero_le_one hR hcO
            isPreconnected_connectedComponentIn ?_
          rw [show V = connectedComponentIn Lᶜ x from connectedComponentIn_eq hxV]
          exact ((convex_ball c R).isPreconnected.image _
            (hψ.contMDiffOn.continuousOn.mono hcO)).subset_connectedComponentIn
            (image_mono h1R hxK) (fun y hy => disjoint_left.1 hL hy)
        · rw [show V \ K = V from sdiff_eq_left.2 (disjoint_left.2
            fun x h h' => hmeet ⟨x, h, h'⟩)]
          exact isPreconnected_connectedComponentIn
      exact fun x hxK hxV => hVK.subset_connectedComponentIn
        ⟨mem_connectedComponentIn hqL, hqK⟩ hVT ⟨hxV, hxK⟩
    obtain ⟨m, hm, hu⟩ := hex q hqL
    refine ⟨m.succ, by simpa using hiff _ (hw m) hm, fun m' hm' => ?_⟩
    induction m' using Fin.cases with
    | zero => exact absurd (hBK hp₀) (hsub (by simpa using hm'))
    | succ m' =>
      exact congrArg Fin.succ (hu m' (connectedComponentIn_mono q
        (show T ⊆ Lᶜ from compl_subset_compl.2 subset_union_right) (by simpa using hm')))

/-- The round circles about `± 1 / 2` lie in the part of radius two. -/
theorem ball_half_subset {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    ball c (7 / 5) ⊆ closedBall (0 : ℂ) 2 ∧ sphere c 1 ⊆ closedBall (0 : ℂ) 2 ∧
      closedBall c 1 ⊆ closedBall (0 : ℂ) 2 := by
  have h : closedBall c (7 / 5) ⊆ closedBall (0 : ℂ) 2 :=
    closedBall_subset_closedBall' (by rw [dist_zero_right, hc]; norm_num)
  exact ⟨ball_subset_closedBall.trans h,
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans h,
    (closedBall_subset_closedBall (by norm_num)).trans h⟩

/-- A finger disc of the diagram with the further points `R`: its part of radius two misses the
upper circles, the basepoints and `R`, its part about `-1 / 2` misses the lower circles, these
miss the point at `1` and cross the circle about `1 / 2` transversally. -/
structure IsFingerDisc (D : PointedDiagram) (R : Set D.Surface) (φ : ℂ → D.Surface) (O : Set ℂ) :
    Prop where
  finite : R.Finite
  isDisc : IsDisc φ O
  subset : closedBall (0 : ℂ) 2 ⊆ O
  avoids : Disjoint (φ '' closedBall (0 : ℂ) 2)
    ((⋃ j, range (D.upper j)) ∪ range D.w ∪ R)
  avoids_lower : Disjoint (φ '' closedBall (-(1 / 2)) (7 / 5)) (⋃ i, range (D.lower i))
  tip : φ 1 ∉ ⋃ i, range (D.lower i)
  transverse : ∀ i s t, D.lower i s = discCircle φ (1 / 2) t →
    ((starRingEnd ℂ) (HeegaardFloer.velocity (D.lower i) s) *
      HeegaardFloer.velocity (discCircle φ (1 / 2)) t).im ≠ 0

namespace IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- The circle about `-1 / 2` and its disc lie in the part that misses the lower circles. -/
theorem left_subset : closedBall (-(1 / 2) : ℂ) 1 ⊆ closedBall (-(1 / 2)) (7 / 5) :=
  closedBall_subset_closedBall (by norm_num)

/-- The two round circles miss the upper circles, the basepoints and the further points. -/
theorem disjoint_range (h : IsFingerDisc D R φ O) {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    Disjoint (range (discCircle φ c)) ((⋃ j, range (D.upper j)) ∪ range D.w ∪ R) := by
  rw [range_discCircle]
  exact h.avoids.mono_left (image_mono (ball_half_subset hc).2.1)

/-- The centre lies on neither of the two circles. -/
theorem centre_notMem_range (h : IsFingerDisc D R φ O) {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    φ 0 ∉ range (discCircle φ c) := by
  rw [range_discCircle]
  rintro ⟨z, hz, he⟩
  obtain rfl := h.isDisc.injOn (h.subset ((ball_half_subset hc).2.1 hz))
    (h.subset (mem_closedBall_self zero_le_two)) he
  rw [mem_sphere, dist_comm, dist_zero_right, hc] at hz
  norm_num at hz

/-- The two circles and the new basepoint in a finger disc. -/
def pairData (h : IsFingerDisc D R φ O) : PairData D where
  a := discCircle φ (-(1 / 2))
  b := discCircle φ (1 / 2)
  p := φ 0
  a_isSmoothEmbedding := h.isDisc.isSmoothEmbedding_discCircle
    ((ball_half_subset (by simp)).2.1.trans h.subset)
  b_isSmoothEmbedding := h.isDisc.isSmoothEmbedding_discCircle
    ((ball_half_subset (by simp)).2.1.trans h.subset)
  a_disjoint i := by
    rw [range_discCircle]
    exact (h.avoids_lower.mono_left (image_mono (sphere_subset_closedBall.trans left_subset)))
      |>.mono_right fun x hx => mem_iUnion.2 ⟨i, hx⟩
  b_disjoint j := (h.disjoint_range (by simp)).mono_right fun x hx =>
    Or.inl (Or.inl (mem_iUnion.2 ⟨j, hx⟩))
  a_disjoint_upper j := (h.disjoint_range (by simp)).mono_right fun x hx =>
    Or.inl (Or.inl (mem_iUnion.2 ⟨j, hx⟩))
  transverse s t hst := h.isDisc.transverse_discCircle
    ((ball_half_subset (by simp)).2.1.trans h.subset)
    ((ball_half_subset (by simp)).2.1.trans h.subset) (by norm_num) hst
  lower_transverse := h.transverse
  p_notMem := by
    rintro ((hp | hp) | hp | hp)
    · exact h.centre_notMem_range (by simp) hp
    · exact h.centre_notMem_range (by simp) hp
    · exact disjoint_left.1 h.avoids_lower (mem_image_of_mem φ (by simp; norm_num)) hp
    · exact disjoint_left.1 h.avoids (mem_image_of_mem φ (mem_closedBall_self zero_le_two))
        (Or.inl (Or.inl hp))
  w_notMem m := by
    rintro (hm | hm)
    · exact disjoint_left.1 (h.disjoint_range (c := -(1 / 2)) (by simp)) hm
        (Or.inl (Or.inr ⟨m, rfl⟩))
    · exact disjoint_left.1 (h.disjoint_range (c := 1 / 2) (by simp)) hm
        (Or.inl (Or.inr ⟨m, rfl⟩))
  p_ne m hm := disjoint_left.1 h.avoids (mem_image_of_mem φ (mem_closedBall_self zero_le_two))
    (Or.inl (Or.inr ⟨m, hm.symm⟩))
  lower_component := by
    obtain ⟨hb, -, hcb⟩ := ball_half_subset (c := -(1 / 2)) (by simp)
    refine existsUnique_mem_component_disc h.isDisc (by norm_num : (1 : ℝ) < 7 / 5)
      (hb.trans h.subset) (h.avoids_lower.mono_left (image_mono ball_subset_closedBall))
      (fun m hm => disjoint_left.1 h.avoids (image_mono hcb hm) (Or.inl (Or.inr ⟨m, rfl⟩)))
      ⟨0, ?_, rfl⟩ D.lower_component
    rw [mem_ball, dist_comm, dist_zero_right]
    norm_num
  upper_component := by
    obtain ⟨hb, -, hcb⟩ := ball_half_subset (c := 1 / 2) (by simp)
    refine existsUnique_mem_component_disc h.isDisc (by norm_num : (1 : ℝ) < 7 / 5)
      (hb.trans h.subset) ((h.avoids.mono_left (image_mono hb)).mono_right
        fun x hx => Or.inl (Or.inl hx))
      (fun m hm => disjoint_left.1 h.avoids (image_mono hcb hm) (Or.inl (Or.inr ⟨m, rfl⟩)))
      ⟨0, ?_, rfl⟩ D.upper_component
    rw [mem_ball, dist_comm, dist_zero_right]
    norm_num

/-- The diagram with the two circles and the new basepoint of a finger disc. -/
abbrev stabilised (h : IsFingerDisc D R φ O) : PointedDiagram :=
  h.pairData.addPair

/-- The further points of the diagram of a finger disc. -/
def points (_h : IsFingerDisc D R φ O) : Set D.Surface :=
  {φ 1, φ (-1)} ∪ R

end IsFingerDisc

/-- The open rectangle on which straight finger discs are defined. -/
def fingerBox : Set ℂ :=
  Ioo (-(11 / 5)) 3 ×ℂ Ioo (-3) 3

/-- The rectangle is open. -/
theorem isOpen_fingerBox : IsOpen fingerBox :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The rectangle holds the closed disc of radius two. -/
theorem closedBall_subset_fingerBox : closedBall (0 : ℂ) 2 ⊆ fingerBox := fun z hz => by
  rw [mem_closedBall_zero_iff] at hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

/-- A straight finger disc: on the rectangle it misses the upper circles, the basepoints and `R`,
and the lower circles are the verticals with real parts in the finite set `C`, all to the right of
`9 / 10` and none at `1` or `3 / 2`. -/
structure IsStraightFinger (D : PointedDiagram) (R : Set D.Surface) (φ : ℂ → D.Surface)
    (C : Finset ℝ) : Prop where
  finite : R.Finite
  isDisc : IsDisc φ fingerBox
  avoids : Disjoint (φ '' fingerBox) ((⋃ j, range (D.upper j)) ∪ range D.w ∪ R)
  mem_lower : ∀ z ∈ fingerBox, φ z ∈ (⋃ i, range (D.lower i)) ↔ z.re ∈ C
  lt : ∀ c ∈ C, 9 / 10 < c
  one_notMem : (1 : ℝ) ∉ C
  three_halves_notMem : (3 / 2 : ℝ) ∉ C

/-- The velocity of a circle that near one of its points is the image of a curve in a disc. -/
theorem IsDisc.velocity_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ψ : ℂ → S} {O : Set ℂ} (h : IsDisc ψ O) {c : Circle → S} {s : Circle} {σ : ℝ → ℂ} {v : ℂ}
    (hσO : σ 0 ∈ O) (hσ : HasDerivAt σ v 0)
    (heq : (fun θ => c (s * Circle.exp θ)) =ᶠ[𝓝 0] ψ ∘ σ) :
    HeegaardFloer.velocity c s = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (σ 0) : ℂ →L[ℝ] ℂ) v := by
  have h0 : c s = ψ (σ 0) := by simpa using heq.self_of_nhds
  have hd := (h.mdifferentiableAt hσO).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id,
    id_comp] at hd
  have hd' := (hd.hasFDerivAt Filter.univ_mem).comp_hasDerivAt_of_eq (0 : ℝ) hσ (by simp)
  rw [HeegaardFloer.velocity, h0]
  exact (hd'.congr_of_eventuallyEq (heq.fun_comp (chartAt ℂ (ψ (σ 0))))).deriv

/-- A straight finger disc is a finger disc. -/
theorem IsStraightFinger.isFingerDisc {D : PointedDiagram} {R : Set D.Surface}
    {φ : ℂ → D.Surface} {C : Finset ℝ} (h : IsStraightFinger D R φ C) :
    IsFingerDisc D R φ fingerBox where
  finite := h.finite
  isDisc := h.isDisc
  subset := closedBall_subset_fingerBox
  avoids := h.avoids.mono_left (image_mono closedBall_subset_fingerBox)
  avoids_lower := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hl
    have hz2 : z ∈ closedBall (0 : ℂ) 2 :=
      closedBall_subset_closedBall' (by simp; norm_num) hz
    have := h.lt _ ((h.mem_lower z (closedBall_subset_fingerBox hz2)).1 hl)
    rw [mem_closedBall_iff_norm] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
    simp at h1
    linarith
  tip := fun hl => h.one_notMem (by
    simpa using (h.mem_lower 1 (closedBall_subset_fingerBox (by simp))).1 hl)
  transverse i s t hst := by
    set z : ℂ := 1 / 2 + t with hz_def
    have hz2 : z ∈ closedBall (0 : ℂ) 2 :=
      (ball_half_subset (c := 1 / 2) (by simp)).2.1 (by simp [hz_def, Circle.norm_coe])
    have hz : z ∈ fingerBox := closedBall_subset_fingerBox hz2
    have hst' : D.lower i s = φ z := hst
    have hzC : z.re ∈ C := (h.mem_lower z hz).1 (mem_iUnion.2 ⟨i, s, hst'⟩)
    -- a lift of the lower circle to the disc
    set hloc := h.isDisc.isLocalDiffeomorphAt hz
    set σ : ℝ → ℂ := fun θ => hloc.localInverse (D.lower i (s * Circle.exp θ)) with hσ_def
    have hcurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.lower i (s * Circle.exp θ) :=
      (D.lower_isSmoothEmbedding i).contMDiff.comp
        ((contMDiff_const (c := s)).mul contMDiff_circleExp)
    have h0 : D.lower i (s * Circle.exp 0) = φ z := by simpa using hst'
    have hsrc : φ z ∈ hloc.localInverse.source := hloc.localInverse_mem_source
    have hσs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ σ 0 :=
      ContMDiffAt.comp (0 : ℝ) (g := hloc.localInverse)
        (hloc.localInverse_contMDiffOn.contMDiffAt
          (hloc.localInverse_open_source.mem_nhds (h0 ▸ hsrc))) (hcurve 0)
    have hσ0 : σ 0 = z := by
      rw [hσ_def]
      simp only [h0]
      exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hev : (fun θ => D.lower i (s * Circle.exp θ)) =ᶠ[𝓝 0] φ ∘ σ := by
      filter_upwards [hcurve.continuous.continuousAt.preimage_mem_nhds
        (hloc.localInverse_open_source.mem_nhds (h0 ▸ hsrc))] with θ hθ
      exact (hloc.localInverse_right_inv hθ).symm
    have hσd : HasDerivAt σ (deriv σ 0) 0 :=
      ((contMDiffAt_iff_contDiffAt.1 hσs).differentiableAt (by simp)).hasDerivAt
    -- its real part stays in `C`
    have hre : deriv (fun θ => (σ θ).re) 0 = 0 := by
      have hC : ∀ᶠ θ in 𝓝 (0 : ℝ), (σ θ).re ∈ C := by
        filter_upwards [hev, hσs.continuousAt.preimage_mem_nhds
          (by rw [hσ0]; exact isOpen_fingerBox.mem_nhds hz)] with θ hθ hbox
        exact (h.mem_lower _ hbox).1 (mem_iUnion.2 ⟨i, _, hθ⟩)
      have hconst : ∀ᶠ θ in 𝓝 (0 : ℝ), (σ θ).re = z.re := by
        have hne : (↑(C.erase z.re) : Set ℝ)ᶜ ∈ 𝓝 z.re :=
          (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
        have hc : ContinuousAt (fun θ => (σ θ).re) 0 :=
          Complex.continuous_re.continuousAt.comp hσs.continuousAt
        filter_upwards [hC, hc.preimage_mem_nhds (by rw [hσ0]; exact hne)] with θ hθ hθ'
        by_contra hne'
        exact hθ' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', hθ⟩))
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => z.re) hconst, deriv_const]
    have hre' : (deriv σ 0).re = 0 :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hσd).deriv).symm.trans hre
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z with hL
    set v : ℂ := deriv σ 0
    have hv : HeegaardFloer.velocity (D.lower i) s = L v := by
      rw [h.isDisc.velocity_eq (hσ0.symm ▸ hz) hσd hev, hL, ← hσ0]
      rfl
    have hv' : HeegaardFloer.velocity (discCircle φ (1 / 2)) t = L ((t : ℂ) * Complex.I) :=
      h.isDisc.velocity_discCircle hz
    have hne : v ≠ 0 := fun h' =>
      D.isCurveFamily_lower.velocity_ne_zero i s (hv.trans (h' ▸ map_zero L))
    rw [hv, hv', im_conj_map_mul_map]
    refine mul_ne_zero (h.isDisc.det_pos z hz).ne' ?_
    have him : v.im ≠ 0 := fun h' => hne (Complex.ext hre' h')
    have ht : (t : ℂ).im ≠ 0 := by
      intro ht0
      have h1 : (t : ℂ).re ^ 2 = 1 := by
        have := Circle.normSq_coe t
        rw [Complex.normSq_apply, ht0] at this
        linarith
      rcases sq_eq_one_iff.1 h1 with h2 | h2
      · exact h.three_halves_notMem (by
          have : z.re = 3 / 2 := by simp [hz_def, h2]; norm_num
          rwa [this] at hzC)
      · have := h.lt _ hzC
        simp [hz_def, h2] at this
        linarith
    simp [hre', him, ht]

end FloerAnalysis.BP
