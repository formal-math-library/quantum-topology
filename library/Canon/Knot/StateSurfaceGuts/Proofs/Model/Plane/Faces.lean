/-
The faces of the plane system are discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Figure
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The faces of the plane system are discs

For a connected diagram there are finitely many faces off the state curves and the strips.  The
frontier of each is near each of its points an arc, a state curve or the end of a strip with the
state curves beside it, so it is finitely many Jordan curves; as the curves and strips are
connected, it is one curve and the face is one of its sides.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.finite_faces`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.exists_homeomorph`
-/

open Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}

/-- The frontier of a face lies in the graph. -/
theorem IsFace.frontier_subset (hK : X.IsFace K) : frontier K ⊆ X.faceGraph := by
  rw [hK.isOpen.frontier_eq]
  rintro z ⟨hz, hzK⟩
  by_contra hzG
  obtain ⟨W, hW, hWo, hzW, hWc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance z X.faceGraphᶜ (X.isCompact_faceGraph.isClosed.isOpen_compl.mem_nhds hzG)
  exact hzK (hK.subset_of_meets hWc.isPreconnected hW (mem_closure_iff.1 hz W hWo hzW) hzW)

/-- Two faces that share a point are one. -/
theorem IsFace.eq_of_mem {K' : Set (EuclideanSpace ℝ (Fin 2))} (hK : X.IsFace K)
    (hK' : X.IsFace K') {q : EuclideanSpace ℝ (Fin 2)} (h : q ∈ K) (h' : q ∈ K') : K = K' :=
  Subset.antisymm (hK'.subset_of_meets hK.isConnected.isPreconnected hK.subset_compl ⟨q, h, h'⟩)
    (hK.subset_of_meets hK'.isConnected.isPreconnected hK'.subset_compl ⟨q, h', h⟩)

/-- The image of a region about a strip is off the graph. -/
theorem image_region_subset_compl (x : D.crossings) (k : Bool × Bool) :
    X.stripPlane x '' StripFigure.region k ⊆ X.faceGraphᶜ := by
  rintro _ ⟨P, hP, rfl⟩ h
  exact StripFigure.notMem_figure_of_mem_region hP
    ((X.stripPlane_mem_faceGraph_iff x (StripFigure.region_subset_window k hP)).1 h)

/-- A face with a point of a region about a strip contains the region. -/
theorem IsFace.region_subset (hK : X.IsFace K) {x : D.crossings} {k : Bool × Bool} {P : ℝ × ℝ}
    (hP : P ∈ StripFigure.region k) (h : X.stripPlane x P ∈ K) :
    X.stripPlane x '' StripFigure.region k ⊆ K :=
  hK.subset_of_meets
    ((StripFigure.isPreconnected_region k).image _ (X.continuous_stripPlane x).continuousOn)
    (image_region_subset_compl x k) ⟨_, mem_image_of_mem _ hP, h⟩

/-- A face holds no collar and outer region of one strip. -/
theorem IsFace.not_collar_and_outer (hK : X.IsFace K) (S : X.StateDiscs) {x : D.crossings}
    {e e' : Bool} (h : X.stripPlane x '' StripFigure.region (true, e) ⊆ K)
    (h' : X.stripPlane x '' StripFigure.region (false, e') ⊆ K) : False := by
  have h2 : ((0 : ℝ), StripFigure.sign e * 2) ∈ StripFigure.region (true, e) := by
    cases e <;> norm_num [StripFigure.region, StripFigure.window, StripFigure.sign]
  have h1 : (StripFigure.sign e' * (11 / 10), (0 : ℝ)) ∈ StripFigure.region (false, e') := by
    cases e' <;> norm_num [StripFigure.region, StripFigure.window, StripFigure.sign]
  exact hK.not_across S
    ⟨0, by norm_num, _, by cases e <;> norm_num [StripFigure.sign, BoxLeaf.reach],
      h (mem_image_of_mem _ h2)⟩
    (by cases e' <;> norm_num [StripFigure.sign]) (by cases e' <;> norm_num [StripFigure.sign])
    (by norm_num) (h' (mem_image_of_mem _ h1))

/-- In the strip coordinates the frontier of a face is made of the arcs of the regions in it. -/
theorem IsFace.stripPlane_mem_frontier_iff (hK : X.IsFace K) {x : D.crossings} {P : ℝ × ℝ}
    (hP : P ∈ StripFigure.window) :
    X.stripPlane x P ∈ frontier K ↔ P ∈ StripFigure.figure ∧
      ∃ k, X.stripPlane x '' StripFigure.region k ⊆ K ∧ P ∈ closure (StripFigure.region k) := by
  constructor
  · intro h
    refine ⟨(X.stripPlane_mem_faceGraph_iff x hP).1 (hK.frontier_subset h), ?_⟩
    by_contra hno
    push Not at hno
    have hVo : IsOpen (StripFigure.window \
        ⋃ k ∈ {k | X.stripPlane x '' StripFigure.region k ⊆ K}, closure (StripFigure.region k)) :=
      StripFigure.isOpen_window.sdiff
        ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure)
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQK⟩ := mem_closure_iff.1 h.1 _
      (X.isOpen_image_stripPlane x hVo sdiff_subset)
      (mem_image_of_mem _ ⟨hP, fun hc => by
        obtain ⟨k, hk, hkc⟩ := mem_iUnion₂.1 hc
        exact hno k hk hkc⟩)
    obtain ⟨k, hk⟩ := StripFigure.exists_mem_region hQ.1 fun hF =>
      hK.subset_compl hQK ((X.stripPlane_mem_faceGraph_iff x hQ.1).2 hF)
    exact hQ.2 (mem_biUnion (hK.region_subset hk hQK) (subset_closure hk))
  · rintro ⟨hF, k, hk, hc⟩
    rw [hK.isOpen.frontier_eq]
    exact ⟨closure_mono hk (image_closure_subset_closure_image (X.continuous_stripPlane x)
      (mem_image_of_mem _ hc)), fun h =>
        hK.subset_compl h ((X.stripPlane_mem_faceGraph_iff x hP).2 hF)⟩

/-- **The frontier of a face is made of arcs.** -/
theorem IsFace.hasArcs_frontier (hK : X.IsFace K) (S : X.StateDiscs) :
    Canon.HasArcs ↥(frontier K) := by
  refine hasArcs_of_local fun y hy => ?_
  by_cases hin : ∃ x, y ∈ X.stripPlane x '' StripFigure.window
  · obtain ⟨x, P, hP, rfl⟩ := hin
    obtain ⟨hF, k, hk, hPk⟩ := (hK.stripPlane_mem_frontier_iff hP).1 hy
    have huniq : ∀ {k'}, X.stripPlane x '' StripFigure.region k' ⊆ K → k'.1 = k.1 := by
      rintro ⟨c, e'⟩ hk'
      obtain ⟨c₀, e⟩ := k
      cases c <;> cases c₀
      · rfl
      · exact (hK.not_collar_and_outer S hk hk').elim
      · exact (hK.not_collar_and_outer S hk' hk).elim
      · rfl
    have harc : StripFigure.arc k (StripFigure.arcParam k P) = P :=
      (StripFigure.mem_closure_region_iff hP hF).1 hPk
    set τ := StripFigure.arcParam k P with hτ
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      ((StripFigure.continuous_arc k).continuousAt.preimage_mem_nhds
        (x := τ) (StripFigure.isOpen_window.mem_nhds (harc.symm ▸ hP)))
    have hI : ∀ σ ∈ Icc (τ - η / 2) (τ + η / 2), StripFigure.arc k σ ∈ StripFigure.window :=
      fun σ hσ => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hσ.1, hσ.2])
    set W : Set (ℝ × ℝ) := (StripFigure.window ∩
        StripFigure.arcParam k ⁻¹' Ioo (τ - η / 2) (τ + η / 2)) \
      ⋃ k' ∈ {k' | X.stripPlane x '' StripFigure.region k' ⊆ K ∧ k' ≠ k},
        closure (StripFigure.region k') with hW
    have hWo : IsOpen W := (StripFigure.isOpen_window.inter
      (isOpen_Ioo.preimage (StripFigure.continuous_arcParam k))).sdiff
        ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure)
    refine ⟨fun σ => X.stripPlane x (StripFigure.arc k σ), τ - η / 2, τ + η / 2, τ,
      ⟨by linarith, by linarith⟩,
      ((X.continuous_stripPlane x).comp (StripFigure.continuous_arc k)).continuousOn,
      fun a ha b hb e => ?_, fun σ hσ => ?_, by simp only [harc],
      X.stripPlane x '' W, (X.isOpen_image_stripPlane x hWo ?_).mem_nhds
        (mem_image_of_mem _ ⟨⟨hP, by constructor <;> linarith⟩, ?_⟩), ?_⟩
    · have := X.injOn_stripPlane_domain x
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hI a ha))
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hI b hb)) e
      simpa [StripFigure.arcParam_arc] using congrArg (StripFigure.arcParam k) this
    · exact (hK.stripPlane_mem_frontier_iff (hI σ hσ)).2
        ⟨StripFigure.arc_mem_figure k σ, k, hk, StripFigure.arc_mem_closure (hI σ hσ)⟩
    · exact fun Q hQ => hQ.1.1
    · intro hc
      obtain ⟨k', ⟨hk', hne⟩, hPk'⟩ := mem_iUnion₂.1 hc
      exact hne (StripFigure.eq_of_mem_closure hP hPk' hPk (huniq hk'))
    · rintro _ ⟨⟨Q, hQ, rfl⟩, hQf⟩
      obtain ⟨hQF, k', hk', hQk'⟩ := (hK.stripPlane_mem_frontier_iff hQ.1.1).1 hQf
      obtain rfl : k' = k := by
        by_contra hne
        exact hQ.2 (mem_iUnion₂.2 ⟨k', ⟨hk', hne⟩, hQk'⟩)
      exact ⟨StripFigure.arcParam k' Q, hQ.1.2,
        congrArg (X.stripPlane x) ((StripFigure.mem_closure_region_iff hQ.1.1 hQF).1 hQk')⟩
  · push Not at hin
    obtain ⟨j, w, N, hw, hwy, hNo, hwN, hNF, hT⟩ := X.exists_sides S (hK.frontier_subset hy) hin
    set h := S.param j
    obtain ⟨b, hb⟩ : ∃ b, K ⊆ h '' circleSide b := by
      have hsub : K ⊆ h '' circleSide true ∪ h '' circleSide false := fun q hq => by
        obtain ⟨v, rfl⟩ := h.surjective q
        rcases (circleSide_union true).ge (mem_univ v) with hv | hv | hv
        · exact .inl (mem_image_of_mem _ hv)
        · exact .inr (mem_image_of_mem _ hv)
        · exact absurd (Or.inl (S.iUnion_eq ▸ mem_iUnion.2 ⟨j, v, hv, rfl⟩))
            (hK.subset_compl hq)
      exact (hK.isConnected.isPreconnected.subset_or_subset (h.isOpenMap _ (isOpen_circleSide _))
        (h.isOpenMap _ (isOpen_circleSide _))
        ((disjoint_image_iff h.injective).2 (disjoint_circleSide true)) hsub).elim
        (fun h1 => ⟨true, h1⟩) fun h1 => ⟨false, h1⟩
    obtain ⟨T, hTc, hTb, hTG, hNT⟩ := hT b
    have hTK : h '' T ⊆ K := by
      refine hK.subset_of_meets (hTc.image _ h.continuous.continuousOn) hTG ?_
      obtain ⟨q, hqN, hqK⟩ := mem_closure_iff.1 (frontier_subset_closure hy) (h '' N)
        (h.isOpenMap _ hNo) ⟨w, hwN, hwy⟩
      obtain ⟨v, hv, rfl⟩ := hqN
      obtain ⟨v', hv', e⟩ := hb hqK
      exact ⟨_, mem_image_of_mem _ (hNT ⟨hv, h.injective e ▸ hv'⟩), hqK⟩
    have hfr : ∀ v ∈ N, ‖v‖ = 1 → h v ∈ frontier K := by
      intro v hv hv1
      rw [hK.isOpen.frontier_eq]
      refine ⟨closure_mono hTK (image_closure_subset_closure_image h.continuous
        (mem_image_of_mem _ ?_)), fun hc => hK.subset_compl hc ((hNF v hv).2 hv1)⟩
      refine closure_mono hNT (hNo.inter_closure ⟨hv, ?_⟩)
      cases b
      · simp only [circleSide, Bool.false_eq_true, if_false, closure_compl,
          interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, hv1, lt_irrefl,
          not_false_eq_true]
      · simp only [circleSide, if_true, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hv1,
          le_refl]
    set g : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) * w with hg
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    have hgc : Continuous g := by fun_prop
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (hgc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (hNo.mem_nhds (by simpa [hg] using hwN)))
    set a := min (η / 2) 1 with ha
    have ha0 : 0 < a := lt_min (by linarith) one_pos
    have haN : ∀ θ ∈ Icc (-a) a, g θ ∈ N := fun θ hθ => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, min_le_left (η / 2) 1])
    have harg : ∀ θ ∈ Icc (-a) a, Complex.arg (g θ / w) = θ := fun θ hθ => by
      rw [hg, mul_div_cancel_right₀ _ hw0, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
      constructor <;> linarith [hθ.1, hθ.2, min_le_right (η / 2) 1, Real.pi_gt_three]
    refine ⟨fun θ => h (g θ), -a, a, 0, ⟨by linarith, ha0⟩,
      (h.continuous.comp hgc).continuousOn,
      fun θ hθ θ' hθ' e => by rw [← harg θ hθ, h.injective e, harg θ' hθ'],
      fun θ hθ => hfr _ (haN θ hθ) (by simp [hg, hw, Complex.norm_exp_ofReal_mul_I]),
      by simp [hg, hwy], h '' (N ∩ {v | |Complex.arg (v / w)| < a}), ?_, ?_⟩
    · rw [← hwy]
      refine h.isOpenMap.image_mem_nhds (Filter.inter_mem (hNo.mem_nhds hwN) ?_)
      have h1 : ContinuousAt (fun v => Complex.arg (v / w)) w :=
        (Complex.continuousAt_arg (by simp [div_self hw0])).comp
          (f := fun v => v / w) (continuous_id.div_const w).continuousAt
      exact h1.abs.preimage_mem_nhds (Iio_mem_nhds (by simpa [div_self hw0] using ha0))
    · rintro _ ⟨⟨v, ⟨hvN, hva⟩, rfl⟩, hvf⟩
      have hv1 := (hNF v hvN).1 (hK.frontier_subset hvf)
      refine ⟨Complex.arg (v / w), abs_lt.1 hva, congrArg h ?_⟩
      have h4 := Complex.norm_mul_exp_arg_mul_I (v / w)
      rw [norm_div, hw, hv1, div_one, Complex.ofReal_one, one_mul] at h4
      simp only [hg]
      rw [h4, div_mul_cancel₀ _ hw0]

variable (X)

/-- **There are finitely many faces.** -/
theorem finite_faces : {K | X.IsFace K}.Finite := by
  classical
  rcases X.faceGraph.eq_empty_or_nonempty with h0 | hne
  · refine Set.Subsingleton.finite fun K hK K' hK' => ?_
    have hu : ∀ {L}, X.IsFace L → L = univ := fun {L} hL => by
      refine univ_subset_iff.1 (hL.subset_of_meets isPreconnected_univ (by simp [h0]) ?_)
      simpa using hL.isConnected.nonempty
    rw [hu hK, hu hK']
  obtain ⟨S⟩ := X.nonempty_stateDiscs
  -- a point of each of finitely many sets off the graph names all faces near a point of it
  have hloc : ∀ y ∈ X.faceGraph, ∃ W ∈ 𝓝 y, {K | X.IsFace K ∧ (W ∩ K).Nonempty}.Finite := by
    intro y hy
    have key : ∀ (W : Set (EuclideanSpace ℝ (Fin 2))) (T : Bool × Bool → Set _),
        (∀ k, IsPreconnected (T k)) → (∀ k, T k ⊆ X.faceGraphᶜ) →
        W \ X.faceGraph ⊆ ⋃ k, T k → {K | X.IsFace K ∧ (W ∩ K).Nonempty}.Finite := by
      intro W T hTc hTG hWT
      have hsub : ∀ k, {K | X.IsFace K ∧ (T k ∩ K).Nonempty}.Subsingleton := by
        rintro k K ⟨hK, hne⟩ K' ⟨hK', hne'⟩
        obtain ⟨t, ht, htK⟩ := hne
        exact hK.eq_of_mem hK' htK (hK'.subset_of_meets (hTc k) (hTG k) hne' ht)
      refine (finite_iUnion fun k => (hsub k).finite).subset fun K hK => ?_
      obtain ⟨q, hqW, hqK⟩ := hK.2
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hWT ⟨hqW, hK.1.subset_compl hqK⟩)
      exact mem_iUnion.2 ⟨k, hK.1, q, hk, hqK⟩
    by_cases hin : ∃ x, y ∈ X.stripPlane x '' StripFigure.window
    · obtain ⟨x, hx⟩ := hin
      refine ⟨_, (X.isOpen_image_stripPlane x StripFigure.isOpen_window subset_rfl).mem_nhds hx,
        key _ (fun k => X.stripPlane x '' StripFigure.region k)
          (fun k => (StripFigure.isPreconnected_region k).image _
            (X.continuous_stripPlane x).continuousOn)
          (fun k => image_region_subset_compl x k) ?_⟩
      rintro _ ⟨⟨Q, hQ, rfl⟩, hQG⟩
      obtain ⟨k, hk⟩ := StripFigure.exists_mem_region hQ fun hF =>
        hQG ((X.stripPlane_mem_faceGraph_iff x hQ).2 hF)
      exact mem_iUnion.2 ⟨k, Q, hk, rfl⟩
    · push Not at hin
      obtain ⟨j, w, N, hw, hwy, hNo, hwN, hNF, hT⟩ := X.exists_sides S hy hin
      choose T hTc hTb hTG hNT using hT
      refine ⟨S.param j '' N, ((S.param j).isOpenMap _ hNo).mem_nhds ⟨w, hwN, hwy⟩,
        key _ (fun k => S.param j '' T k.1)
          (fun k => (hTc k.1).image _ (S.param j).continuous.continuousOn) (fun k => hTG k.1) ?_⟩
      rintro _ ⟨⟨v, hv, rfl⟩, hvG⟩
      rcases (circleSide_union true).ge (mem_univ v) with hv' | hv' | hv'
      · exact mem_iUnion.2 ⟨(true, true), mem_image_of_mem _ (hNT true ⟨hv, hv'⟩)⟩
      · exact mem_iUnion.2 ⟨(false, true), mem_image_of_mem _ (hNT false ⟨hv, hv'⟩)⟩
      · exact absurd ((hNF v hv).2 (mem_sphere_zero_iff_norm.1 hv')) hvG
  choose! W hW hWfin using hloc
  obtain ⟨F, hF, hcov⟩ := X.isCompact_faceGraph.elim_nhds_subcover (fun y => interior (W y))
    fun y hy => interior_mem_nhds.2 (hW y hy)
  refine (F.finite_toSet.biUnion fun y hy => hWfin y (hF y hy)).subset fun K hK => ?_
  obtain ⟨z, hz⟩ : (frontier K).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨hK.isConnected.nonempty, fun hu => ?_⟩
    obtain ⟨q, hq⟩ := hne
    exact hK.subset_compl (hu.ge (mem_univ q)) hq
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov (hK.frontier_subset hz))
  obtain ⟨O, hOW, hOo, hzO⟩ : ∃ O ⊆ W y, IsOpen O ∧ z ∈ O := by
    exact ⟨interior (W y), interior_subset, isOpen_interior, hzy⟩
  obtain ⟨q, hqO, hqK⟩ := mem_closure_iff.1 (frontier_subset_closure hz) O hOo hzO
  exact mem_biUnion hy ⟨hK, q, hOW hqO, hqK⟩

variable {X}

/-- **A face of a connected diagram is a disc**: one side of a Jordan curve, which is its
frontier. -/
theorem IsFace.exists_homeomorph (hK : X.IsFace K) {P : Diagram.PD} {o : P.Orientation}
    (h : P.Presents o D) (hc : P.IsConnected) :
    ∃ (H : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)) (b : Bool),
      K = H '' circleSide b ∧ frontier K = H '' sphere 0 1 := by
  obtain ⟨S⟩ := X.nonempty_stateDiscs
  set ι : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  obtain ⟨m, g, hgd, hgu⟩ := exists_circles_of_hasArcs
    (X.isCompact_faceGraph.of_isClosed_subset isClosed_frontier hK.frontier_subset)
    (hK.hasArcs_frontier S)
  have hne : ι ⁻¹' K ≠ univ := fun hu => by
    obtain ⟨q, hq⟩ := X.faceGraph_nonempty h hc
    refine hK.subset_compl ?_ hq
    have := hu.ge (mem_univ (ι.symm q))
    simpa using this
  obtain ⟨H, b, hH, hHf⟩ := exists_homeomorph_face (fun i => (g i).trans ι.symm)
    (fun i k hik => by
      show Disjoint ((ι.symm ∘ g i) '' _) ((ι.symm ∘ g k) '' _)
      rw [image_comp, image_comp]
      exact (disjoint_image_iff ι.symm.injective).2 (hgd hik))
    (hK.isOpen.preimage ι.continuous) ((ι.isConnected_preimage).2 hK.isConnected) hne
    (by rw [← ι.preimage_frontier, ← hgu, preimage_iUnion]
        exact iUnion_congr fun i => by rw [← ι.image_symm, image_image]; rfl)
    ((ι.isPreconnected_preimage).2 (X.isPreconnected_faceGraph h hc))
    (by rw [← ι.preimage_frontier]; exact preimage_mono hK.frontier_subset)
    (Disjoint.preimage _ (disjoint_left.2 fun q hq hqK => hK.subset_compl hqK hq))
  refine ⟨H.trans ι, b, ?_, ?_⟩
  · rw [show ⇑(H.trans ι) = ι ∘ H from rfl, image_comp, ← hH, ι.image_preimage]
  · rw [show ⇑(H.trans ι) = ι ∘ H from rfl, image_comp, ← hHf, ← ι.preimage_frontier,
      ι.image_preimage]

end SkeinStructure.StateSurface.BoxSystem

end
