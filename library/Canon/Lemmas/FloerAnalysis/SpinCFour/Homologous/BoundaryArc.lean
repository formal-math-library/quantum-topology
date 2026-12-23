import Canon.Lemmas.Checks.SpinCFour.Arc
import Canon.Lemmas.EulerStructure.Correspondence.EmbeddedBall
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.JoinedOff
import Canon.Lemmas.Manifold.ChartMix
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Punctures joined to the boundary

Let finitely many interior points and a boundary point lie in a connected open set of a
four-manifold.  An arc that starts at the boundary passes through the interior points.  The manifold
can be pushed off this arc, so that maps without zeros off the points are joined off the arc to maps
without zeros.

## Main results

* `FloerAnalysis.exists_arc_push`: an arc that starts at the boundary, and the push.
* `FloerAnalysis.exists_arc_of_boundary`: maps without zeros off finitely many points.
-/

open scoped Quaternion Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {O : Set X} {b : X}

/-- Near a boundary point an arc starts at the boundary, and the manifold can be pushed off it by
maps that keep the complement of the arc. -/
theorem exists_arc_push (hO : O ∈ 𝓝 b) (hb : (𝓡∂ 4).IsBoundaryPoint b) :
    ∃ γ : Icc (0 : ℝ) 1 → X, ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ γ ∧ Injective γ ∧
      (∀ t, mfderiv (𝓡∂ 1) (𝓡∂ 4) γ t 1 ≠ 0) ∧
      (∀ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 4).IsInteriorPoint (γ t)) ∧
      ∃ (K : Set X) (r : ℝ × X → X), IsCompact K ∧ range γ ⊆ K ∧ K ⊆ O ∧ Continuous r ∧
        (∀ x, r (0, x) = x) ∧ (∀ x, r (1, x) ∉ range γ) ∧
        ∀ t x, (x ∉ range γ → r (t, x) ∉ range γ) ∧ (x ∉ K → r (t, x) = x) := by
  obtain ⟨f, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡∂ 4) hO).ex_mem
  let e := extChartAt (𝓡∂ 4) b
  let c := e b
  let a := f.rIn
  let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have ha : 0 < a := f.rIn_pos
  have hc : c 0 = 0 := by
    have h := (𝓡∂ 4).isBoundaryPoint_iff.1 hb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hR (y : EuclideanSpace ℝ (Fin 4)) : y ∈ range (𝓡∂ 4) ↔ 0 ≤ y 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hu : ‖u‖ = 1 := by simp [u]
  -- the region that is moved
  let B := Metric.closedBall c a ∩ range (𝓡∂ 4)
  have hB : B ⊆ e.target := fun y hy ↦
    f.closedBall_subset ⟨Metric.closedBall_subset_closedBall f.rIn_lt_rOut.le hy.1, hy.2⟩
  have hBc : IsCompact B := (isCompact_closedBall c a).inter_right (𝓡∂ 4).isClosed_range
  have hf₁ (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ B) : f (e.symm y) = 1 := by
    refine f.one_of_dist_le ?_ ?_
    · rw [← extChartAt_source (𝓡∂ 4)]
      exact e.map_target (hB hy)
    · rw [show extChartAt (𝓡∂ 4) b (e.symm y) = y from e.right_inv (hB hy)]
      exact hy.1
  -- the arc
  let p : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 4) := fun t ↦ c + ((t : ℝ) * (a / 2)) • u
  have hp₀ (t : Icc (0 : ℝ) 1) : p t 0 = t * (a / 2) := by simp [p, u, hc]
  have hp (t : Icc (0 : ℝ) 1) : p t ∈ B := by
    have h₀ := mul_nonneg t.2.1 (half_pos ha).le
    refine ⟨?_, (hR _).2 ((hp₀ t).symm ▸ h₀)⟩
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg h₀]
    nlinarith [t.2.2]
  have hγe (t : Icc (0 : ℝ) 1) : e (e.symm (p t)) = p t := e.right_inv (hB (hp t))
  have hγ : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ fun t ↦ e.symm (p t) := by
    refine (contMDiffOn_extChartAt_symm b).comp_contMDiff ?_ fun t ↦ hB (hp t)
    have h₁ : ContDiff ℝ ∞ fun t : ℝ ↦ c + (t * (a / 2)) • u := by fun_prop
    exact h₁.contMDiff.comp contMDiff_subtypeVal_Icc
  have hseg := Checks.SpinCFour.injective_and_mfderiv_ne_zero_of_segment (v := (a / 2) • u) (w := c)
    (f.contMDiff_smul (contMDiffOn_extChartAt (I := 𝓡∂ 4) (x := b))) hγ
    (smul_ne_zero (half_pos ha).ne' (norm_ne_zero_iff.1 (hu ▸ one_ne_zero))) fun t ↦ by
      rw [hf₁ _ (hp t), one_smul]
      exact (hγe t).trans (by rw [add_comm, smul_smul])
  refine ⟨fun t ↦ e.symm (p t), hγ, hseg.1, hseg.2, fun t ht ↦ ?_, e.symm '' B, ?_⟩
  · rw [Manifold.isInteriorPoint_iff_extChartAt (q₀ := b) (e.map_target (hB (hp t))),
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact (mul_pos ht.1 (half_pos ha)).trans_eq ((hp₀ t).symm.trans (congrArg (· 0) (hγe t).symm))
  -- the push
  classical
  let k : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun s y ↦
    projIcc 0 1 zero_le_one s * max 0 (a - ‖y - c‖)
  have hk (s : ℝ) (y) : 0 ≤ k s y := mul_nonneg (projIcc _ _ _ s).2.1 (le_max_left _ _)
  let q : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z ↦ z.2 + k z.1 z.2 • u
  have hqB (s : ℝ) {y} (hy : y ∈ B) : q (s, y) ∈ B := by
    obtain ⟨h₁, h₂⟩ := hy
    rw [mem_closedBall_iff_norm] at h₁
    have h₃ : k s y ≤ a - ‖y - c‖ := by
      simp only [k]
      rw [max_eq_right (sub_nonneg.2 h₁)]
      exact mul_le_of_le_one_left (sub_nonneg.2 h₁) (projIcc _ _ _ s).2.2
    refine ⟨?_, (hR _).2 ?_⟩
    · rw [mem_closedBall_iff_norm, show q (s, y) - c = y - c + k s y • u by simp only [q]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hk s y)]
      linarith
    · simpa [q, u] using add_nonneg ((hR y).1 h₂) (hk s y)
  have hqe (s : ℝ) {y} (hy : y ∉ B) (hyR : y ∈ range (𝓡∂ 4)) : q (s, y) = y := by
    have h₁ : a < ‖y - c‖ := not_le.1 fun h ↦ hy ⟨mem_closedBall_iff_norm.2 h, hyR⟩
    simp [q, k, max_eq_left (sub_nonpos.2 h₁.le)]
  have hqt (s : ℝ) {y} (hy : y ∈ e.target) : q (s, y) ∈ e.target := by
    by_cases h : y ∈ B
    · exact hB (hqB s h)
    · rwa [hqe s h (extChartAt_target_subset_range b hy)]
  have hqc : Continuous q := by
    have h₁ : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    fun_prop
  let r : ℝ × X → X := fun z ↦ if z.2 ∈ e.source then e.symm (q (z.1, e z.2)) else z.2
  have hr (s : ℝ) {x : X} (hx : x ∉ e.symm '' B) : r (s, x) = x := by
    by_cases h : x ∈ e.source
    · have h₁ : e x ∉ B := fun h₁ ↦ hx ⟨_, h₁, e.left_inv h⟩
      simp only [r, if_pos h]
      rw [hqe s h₁ (extChartAt_target_subset_range b (e.map_source h)), e.left_inv h]
    · exact if_neg h
  have hBK : IsCompact (e.symm '' B) :=
    hBc.image_of_continuousOn ((continuousOn_extChartAt_symm b).mono hB)
  have hγB : range (fun t ↦ e.symm (p t)) ⊆ e.symm '' B :=
    range_subset_iff.2 fun t ↦ mem_image_of_mem _ (hp t)
  have key (s : ℝ) (x : X) (t : Icc (0 : ℝ) 1) (h : r (s, x) = e.symm (p t)) :
      ∃ t' : Icc (0 : ℝ) 1, x = e.symm (p t') ∧ t * (a / 2) = t' * (a / 2) + k s (p t') := by
    have hx : x ∈ e.source := by
      by_contra hx
      rw [show r (s, x) = x from if_neg hx] at h
      exact hx (h ▸ e.map_target (hB (hp t)))
    have hx' := e.map_source hx
    rw [show r (s, x) = e.symm (q (s, e x)) from if_pos hx] at h
    have h₁ : e x + k s (e x) • u = p t := e.symm.injOn (hqt s hx') (hB (hp t)) h
    have h₂ : e x 0 + k s (e x) = t * (a / 2) := by
      rw [← hp₀, ← h₁]
      simp [u]
    have h₃ := (hR _).1 (extChartAt_target_subset_range b hx')
    have h₄ := hk s (e x)
    let t' : Icc (0 : ℝ) 1 := ⟨e x 0 / (a / 2), div_nonneg h₃ (half_pos ha).le,
      (div_le_one (half_pos ha)).2 (by nlinarith [t.2.2])⟩
    have h₅ : (t' : ℝ) * (a / 2) = e x 0 := div_mul_cancel₀ _ (half_pos ha).ne'
    have h₆ : e x = p t' := by
      rw [← add_left_inj (k s (e x) • u), h₁]
      simp only [p]
      rw [h₅, add_assoc, ← add_smul, h₂]
    exact ⟨t', h₆ ▸ (e.left_inv hx).symm, by rw [h₅, ← h₆, h₂]⟩
  refine ⟨r, hBK, hγB, ?_, ?_, fun x ↦ ?_, fun x ↦ ?_, fun s x ↦ ⟨fun hx ↦ ?_, hr s⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hf (subset_tsupport _ (by rw [mem_support, hf₁ y hy]; exact one_ne_zero))
  · refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z.2 ∈ e.source
    · have h₁ : ContinuousOn (fun z : ℝ × X ↦ e.symm (q (z.1, e z.2))) (univ ×ˢ e.source) :=
        (continuousOn_extChartAt_symm b).comp (hqc.comp_continuousOn (continuousOn_fst.prodMk
          ((continuousOn_extChartAt b).comp continuousOn_snd fun _ h ↦ h.2)))
            fun z h ↦ hqt _ (e.map_source h.2)
      refine (h₁.congr fun z h ↦ if_pos h.2).continuousAt
        ((isOpen_univ.prod (isOpen_extChartAt_source b)).mem_nhds ⟨trivial, hz⟩)
    · have h₁ : z.2 ∉ e.symm '' B := by
        rintro ⟨y, hy, h₁⟩
        exact hz (h₁ ▸ e.map_target (hB hy))
      have h₂ : ContinuousOn r (univ ×ˢ (e.symm '' B)ᶜ) :=
        continuousOn_snd.congr fun z h ↦ hr z.1 h.2
      exact h₂.continuousAt ((isOpen_univ.prod hBK.isClosed.isOpen_compl).mem_nhds ⟨trivial, h₁⟩)
  · by_cases h : x ∈ e.source
    · simp [r, h, q, k, e.left_inv h]
    · exact if_neg h
  · rintro ⟨t, ht⟩
    obtain ⟨t', -, h₂⟩ := key 1 x t ht.symm
    have h₃ : ‖p t' - c‖ = t' * (a / 2) := by
      rw [add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (mul_nonneg t'.2.1 (half_pos ha).le)]
    simp only [k, projIcc_right, one_mul, h₃] at h₂
    nlinarith [t.2.2, le_max_right 0 (a - t' * (a / 2))]
  · rintro ⟨t, ht⟩
    obtain ⟨t', h₁, -⟩ := key s x t ht.symm
    exact hx ⟨t', h₁.symm⟩

/-- **Punctures joined to the boundary**: a map without zeros off finitely many interior points of a
connected open set `O` that meets the boundary is joined, off a compact one-manifold in `O` through
these points, to a map without zeros. -/
theorem exists_arc_of_boundary (hO : IsOpen O) (hOc : IsPreconnected O) (hbO : b ∈ O)
    (hb : (𝓡∂ 4).IsBoundaryPoint b) {P : Finset X} (hPO : ↑P ⊆ O)
    (hPi : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) {w : X → ℍ[ℝ]} (hw : ContinuousOn w (P : Set X)ᶜ)
    (h0 : ∀ x ∉ P, w x ≠ 0) :
    ∃ A ⊆ O, IsEmbeddedOneManifold A ∧ ↑P ⊆ A ∧ ∃ w', Continuous w' ∧ (∀ x, w' x ≠ 0) ∧
      JoinedOff O A w w' := by
  obtain ⟨γ, hγ, hinj, hvel, hint, K, r, hK, hγK, hKO, hr, h₀, h₁, h₂⟩ :=
    exists_arc_push (hO.mem_nhds hbO) hb
  obtain ⟨φ, hA, hPA, hφ⟩ := Checks.SpinCFour.exists_isEmbeddedOneManifold_preimage hγ hinj hvel
    (hO.inter ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)))
    (EulerVect.isPreconnected_inter_interior hO hOc) (fun _ hx ↦ hx.2)
    (fun t ht ↦ ⟨hKO (hγK (mem_range_self t)), hint t ht⟩) P fun p hp ↦ ⟨hPO hp, hPi p hp⟩
  have hφO {x : X} (hx : φ x ∈ O) : x ∈ O := by
    by_contra h
    exact h (hφ x (fun h' ↦ h h'.1) ▸ hx)
  have hφP {x : X} (hx : x ∉ range γ) : φ.symm x ∉ P := fun h ↦
    hx (φ.apply_symm_apply x ▸ hPA h)
  have hc : Continuous fun z : ℝ × X ↦ φ.symm (r (z.1, φ z.2)) :=
    φ.symm.continuous.comp (hr.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
  refine ⟨φ ⁻¹' range γ, fun x hx ↦ hφO (hKO (hγK hx)), hA, hPA, fun x ↦ w (φ.symm (r (1, φ x))),
    hw.comp_continuous (hc.comp (continuous_const.prodMk continuous_id)) fun x ↦ hφP (h₁ _),
    fun x ↦ h0 _ (hφP (h₁ _)), φ ⁻¹' K, fun z ↦ w (φ.symm (r (z.1, φ z.2))), ?_,
    fun x hx ↦ hφO (hKO hx), hw.comp hc.continuousOn fun z hz ↦ hφP ((h₂ _ _).1 hz.2),
    fun x hx ↦ ⟨?_, rfl, fun t _ ↦ ⟨h0 _ (hφP ((h₂ _ _).1 hx)), fun hxK ↦ ?_⟩⟩⟩
  · exact φ.toHomeomorph.isCompact_preimage.2 hK
  · simp [h₀]
  · simp [(h₂ t (φ x)).2 hxK]

end FloerAnalysis
