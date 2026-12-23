/-
The curves with a band at a node as a pinching.
-/
import Canon.Lemmas.BareCurves.Neck.BandSections

/-!
# Curves with a band as a pinching

## Main results

* `BareCurves.Band.Turns.exists_pinching`: **the curves with a band are a pinching**.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}
  {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {e : ℂ → Fin 3 → ℂ} {B : Band J' i t₀ u}

namespace Band

/-- Functions on a half disc that are real on the real line but for zero are real there. -/
private theorem im_eq_zero_of_forall_ne {ρ : ℝ} {h : ℂ → Fin 3 → ℂ}
    (hh : ContinuousOn h (halfDisc ρ)) {k : Fin 3}
    (h0 : ∀ a ∈ halfDisc ρ, a.im = 0 → a ≠ 0 → (h a k).im = 0) {a : ℂ} (ha : a ∈ halfDisc ρ)
    (ha0 : a.im = 0) : (h a k).im = 0 := by
  by_cases h1 : a = 0
  · subst h1
    have hρ : 0 < ρ := by simpa using ha.2
    have h2 (x : ℝ) (hx : x ∈ ball 0 ρ) : (x : ℂ) ∈ halfDisc ρ := ⟨by simp, by simpa using hx⟩
    have h3 : ContinuousAt (fun x : ℝ => (h x k).im) 0 := by
      have h4 : ContinuousOn (fun x : ℝ => h x) (ball 0 ρ) :=
        hh.comp Complex.continuous_ofReal.continuousOn h2
      exact Complex.continuous_im.continuousAt.comp
        ((continuous_apply k).continuousAt.comp (h4.continuousAt (ball_mem_nhds 0 hρ)))
    have h5 : ∀ᶠ x : ℝ in 𝓝[≠] 0, (h x k).im = 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hρ)]
        with x hx hx' using h0 x (h2 x hx') (by simp) (by simpa using hx)
    simpa using tendsto_nhds_unique_of_frequently_eq h3 tendsto_const_nhds
      (h5.frequently.filter_mono nhdsWithin_le_nhds)
  · exact h0 a ha ha0 h1

omit [FiniteDimensional ℝ E] in
/-- At the boundary the regular parts of fields with poles are real. -/
theorem IsPolar.im_eq_zero {n : u.carrier → E} {h h' : ℂ → Fin 3 → ℂ} (H : B.IsPolar n h h')
    (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i) {a : ℂ} (ha : a ∈ halfDisc B.radius) (ha0 : a.im = 0)
    (k : Fin 3) : (h a k).im = 0 ∧ (h' a k).im = 0 := by
  have h1 (p : u.carrier) (hp : (0, u.toFun p) ∈ B.region) (hpb : p ∈ (𝓡∂ 2).boundary u.carrier)
      (h2 : p ≠ B.left 0) (h3 : p ≠ B.right 0) :
      (chartVector (E := E) (B.chart 0) (u.toFun p) (n p) k).im = 0 := by
    obtain ⟨m, v, hm, hv⟩ := H.boundary p hpb h2 h3
    rw [hv]
    rw [← hm] at hp ⊢
    exact B.isFlatChart.im_apply_mfderiv hp
      ((B.isFlatChart.contMDiffAt hp).mdifferentiableAt (by simp)).hasMFDerivAt (hi m) v k
  have h00 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  have h4 {a : ℂ} (ha : a.im = 0) : (a⁻¹).im = 0 := by simp [Complex.inv_im, ha]
  constructor
  · refine im_eq_zero_of_forall_ne H.contDiffOn_left.continuousOn (fun a ha h2 h3 => ?_) ha ha0
    have h5 := h1 _ (B.chart_left ha).1 ((B.isEdgeDisc_left.mem_boundary_iff a ha).2 h2)
      (fun h => h3 (B.isEdgeDisc_left.injOn ha h00 h))
      fun h => disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨0, h00, h.symm⟩
    rw [H.left a ha h3] at h5
    fin_cases k <;> simpa [h4 h2] using h5
  · refine im_eq_zero_of_forall_ne H.contDiffOn_right.continuousOn (fun a ha h2 h3 => ?_) ha ha0
    have h5 := h1 _ (B.chart_right ha).1 ((B.isEdgeDisc_right.mem_boundary_iff a ha).2 h2)
      (fun h => disjoint_right.1 B.disjoint ⟨a, ha, rfl⟩ ⟨0, h00, h.symm⟩)
      fun h => h3 (B.isEdgeDisc_right.injOn ha h00 h)
    rw [H.right a ha h3] at h5
    fin_cases k <;> simpa [h4 h2] using h5

/-- **The curves with a band are a pinching**; the jump of the section with the image `pole` is read
off from a solution with poles at the node. -/
theorem Turns.exists_pinching (T : B.Turns N W) (hJ : IsSmoothFamily J' t₀)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
      threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hN : IsBandModel N W e) (hW : SplitsBand W) :
    ∃ P : Pinching (fun e => J' (B.time (e ^ 2))) i u.toFun T.limit fun e => B.curve (e ^ 2),
      P.turn = T.turn ∧ ∀ n h h', B.IsPolar n h h' → ∃ z ∈ normalSections u.toFun i T.limit,
        (∀ p, normalOperator (J' t₀) u.toFun T.limit 0 z p = P.pole p) ∧
          P.jump z = (h 0 2).re - (h' 0 2).re := by
  have := u.borderedRiemannSurface.toT2Space
  have hI := T.isBoundaryRotation_limit
  have hs := T.size_pos
  have hsR := T.size_lt
  obtain ⟨ρ, hρ0, hρ⟩ := exists_between hs
  have hflat := T.isFlatPart
  have hρR := hρ.trans hsR
  have hbc := B.eventually_isBorderedCurve hJ hu hr hB
  -- the cutoff
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2)
    (B.isClosed_parts (s := ρ / 2) (by linarith))
    (B.isOpen_parts (O := ball 0 (5 / 8 * ρ)) isOpen_ball)
    (B.parts_mono (closedBall_subset_ball (by linarith)))
  have h0 : J' (B.time (0 ^ 2)) = J' t₀ := by
    simp [B.time_zero]
  obtain ⟨ψ, hψ⟩ := B.exists_inverse (δ := ρ / 4) ⟨by linarith, by linarith⟩
  have hoff (p) (hp : p ∈ (interior (B.parts (closedBall 0 (5 / 8 * ρ))))ᶜ) :
      ∀ a ∈ halfDisc (5 / 8 * ρ), p ≠ B.left a ∧ p ≠ B.right a :=
    (B.notMem_parts_iff (by linarith)).1 fun h => hp (interior_maximal
      (B.parts_mono ball_subset_closedBall) (B.isOpen_parts isOpen_ball) h)
  have hcl : closure (B.parts (ball 0 ρ)) ⊆ B.parts (closedBall 0 ρ) :=
    closure_minimal (B.parts_mono ball_subset_closedBall) (B.isClosed_parts hρR)
  have hne (p) : (connectedComponent p ∩ (closure (B.parts (ball 0 ρ)))ᶜ).Nonempty :=
    (B.connectedComponent_inter_nonempty hρR hρ0.le p).mono
      (inter_subset_inter_right _ (compl_subset_compl.2 hcl))
  have h00 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  have hβ0 (p) (hp : p ∉ B.parts (closedBall 0 (5 / 8 * ρ))) : β =ᶠ[𝓝 p] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hp (B.parts_mono ball_subset_closedBall (hβs h))
  replace hβ1 (p) (hp : p ∈ B.parts (closedBall 0 (ρ / 2))) : β =ᶠ[𝓝 p] 1 :=
    eventually_nhdsSet_iff_forall.1 hβ1 p hp
  have hleft : β =ᶠ[𝓝 (B.left 0)] 1 :=
    hβ1 _ ((B.left_mem_parts h00).2 (mem_closedBall_self (by linarith)))
  have hright : β =ᶠ[𝓝 (B.right 0)] 1 :=
    hβ1 _ ((B.right_mem_parts h00).2 (mem_closedBall_self (by linarith)))
  -- forms where `β` is not constant
  have hform (F : u.carrier → Fin 3 → ℂ) (hF : ∀ p ∈ B.parts (ball 0 (5 / 8 * ρ)),
      p ∉ B.parts (closedBall 0 (ρ / 2)) → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ F p ∧
        ∃ c d : ℂ, F p = c • ![-1, 1, 0] + d • ![0, 0, 1]) :
      flatForm (B.chart 0) u.toFun β F ∈
          bundleForms (J' t₀) u.toFun (fun p => -(T.limit p).comp (T.limit p)) ∧
        ∀ p ∉ B.parts (closedBall 0 (5 / 8 * ρ)),
          flatForm (E := E) (B.chart 0) u.toFun β F p = 0 := by
    refine ⟨hflat.flatForm_mem hu hβ fun p => ?_, fun p hp => ?_⟩
    · by_cases hp : p ∈ B.parts (closedBall 0 (ρ / 2))
      · exact .inl ⟨1, hβ1 p hp⟩
      by_cases hp' : p ∈ tsupport β
      · exact .inr ⟨B.parts_mono (ball_subset_ball (by linarith)) (hβs hp'), hF p (hβs hp') hp⟩
      · exact .inl ⟨0, notMem_tsupport_iff_eventuallyEq.1 hp'⟩
    · simp [flatForm, gradTerm_eq_zero (hβ0 p hp)]
  let P : Pinching (fun e => J' (B.time (e ^ 2))) i u.toFun T.limit fun e => B.curve (e ^ 2) :=
    { path := fun e => B.path (e ^ 2)
      map := fun e => B.map (e ^ 2)
      inv := fun e => ψ (e ^ 2)
      disc := B.parts (closedBall 0 (5 / 8 * ρ))
      largeDisc := B.parts (ball 0 ρ)
      transport := T.transport
      transportInv := T.transportInv
      turn := T.turn
      term := T.term
      ratio := fun e => e⁻¹
      residue := fun e w => (e * (B.thinField (e ^ 2) w e 1 - B.thinField (e ^ 2) w e 0)).re
      jump := fun z => (chartVector (E := E) (B.chart 0) (u.toFun (B.left 0)) (z (B.left 0)) 2).re -
        (chartVector (E := E) (B.chart 0) (u.toFun (B.right 0)) (z (B.right 0)) 2).re
      pole := flatForm (B.chart 0) u.toFun β fun p => B.poleFactor p • ![-1, 1, 0]
      isClosed_disc := B.isClosed_parts (by linarith)
      disc_subset := by
        rw [(B.isOpen_parts isOpen_ball).interior_eq]
        exact B.parts_mono (closedBall_subset_ball (by linarith))
      nonempty_inter := hne
      path_zero := by simp [B.path_zero]
      contMDiffAt_path := by
        intro p hp
        have h1 := (B.eventually_contMDiffAt_path p (hoff p hp 0 ⟨le_rfl, by simp [hρ0]⟩).1
          (hoff p hp 0 ⟨le_rfl, by simp [hρ0]⟩).2).self_of_nhds
        have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
            (fun q : ℝ × u.carrier => (q.1 ^ 2, q.2)) (0, p) :=
          ((contDiff_id.pow 2).contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
        exact ContMDiffAt.comp (0, p) (by simpa using h1) h2
      isTransport := (T.isTransport (5 / 8 * ρ) (by linarith)).mono hoff
      isBorderedCurve := hbc
      contMDiffAt_map := by
        filter_upwards [tendsto_sq_nhdsGT (Ioo_mem_nhdsGT (pow_pos (by linarith : 0 < ρ / 4) 2))]
          with e he p hp
        refine hψ _ he p fun a ha ha' => hoff p hp a ⟨ha.1, ?_⟩
        linarith [le_of_mul_le_mul_left ha' B.radius_pos]
      isBoundaryRotation := T.isBoundaryRotation
      turn_map := (T.turn_map (5 / 8 * ρ) (by linarith)).mono fun e he p hp => (he p (hoff p hp)).1
      term_mem := T.term_mem
      term_map := (T.turn_map (5 / 8 * ρ) (by linarith)).mono fun e he p hp => (he p (hoff p hp)).2
      commute := by
        rw [B.parts_ball hρR.le]
        exact (T.eventually_commute hN hbc ⟨hρ0, hρ.le⟩).mono fun e he w hw => he w hw.1
      normalOperator_one := by
        rw [h0]
        exact fun z hz p hp => hflat.normalOperator_one hz.1
          (B.parts_mono (ball_subset_ball hρ.le) hp) hu hI.1
      eq_zero := by
        rw [h0]
        exact fun z hz => eq_zero_of_normalOperator_eq_zero hu hI.1 hne hz
      exists_jump := by
        rw [h0]
        let F : u.carrier → Fin 3 → ℂ := B.glue (fun _ => ![0, 0, 1]) fun _ => 0
        have h1 (p) (hp : p ∈ B.parts (ball 0 T.size)) :
            ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ F p ∧
              (∃ c d : ℂ, F p = c • ![-1, 1, 0] + d • ![0, 0, 1]) ∧
                (p ∈ (𝓡∂ 2).boundary u.carrier → ∀ k, (F p k).im = 0) := by
          refine ⟨contMDiffAt_glue hu.contMDiff hp contDiffWithinAt_const contDiffWithinAt_const,
            ?_⟩
          rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
          · rw [show F _ = _ from B.glue_left _ _ ha.1]
            exact ⟨⟨0, 1, by simp⟩, fun _ k => by fin_cases k <;> simp⟩
          · rw [show F _ = _ from B.glue_right _ _ ha.1]
            exact ⟨⟨0, 0, by simp⟩, fun _ k => by simp⟩
        obtain ⟨z, hz, h2⟩ := hflat.exists_solution (hcl.trans (B.parts_mono
          (closedBall_subset_ball hρ))) hu (B.isOpen_parts isOpen_ball) h1
          fun p hp => T.dbar_glue_eq_zero hu (B.parts_mono (ball_subset_ball hρ.le) hp)
            (differentiableAt_const _) (differentiableAt_const _)
        refine ⟨z, hz, fun p hp => (h2 p hp).1, ?_⟩
        rw [(h2 _ ((B.left_mem_parts h00).2 (mem_ball_self hρ0))).2,
          (h2 _ ((B.right_mem_parts h00).2 (mem_ball_self hρ0))).2,
          show F (B.left 0) = _ from B.glue_left _ _ h00,
          show F (B.right 0) = _ from B.glue_right _ _ h00]
        simp
      jump_eq := ⟨_, ⟨B.left 0, Complex.reCLM.comp ((ContinuousLinearMap.proj 2).comp
          (chartVector (B.chart 0) (u.toFun (B.left 0)))), rfl⟩, _, ⟨B.right 0,
        Complex.reCLM.comp ((ContinuousLinearMap.proj 2).comp
          (chartVector (B.chart 0) (u.toFun (B.right 0)))), rfl⟩, rfl⟩
      residue_mem := .of_forall fun e => ⟨_, Complex.reCLM.comp ((((e : ℂ) •
        (.proj 1 - .proj 0 : (Fin 3 → ℂ) →L[ℂ] ℂ)).restrictScalars ℝ).comp
          (chartVector (B.chart (e ^ 2)) _)), rfl⟩
      tendsto_ratio := tendsto_inv_nhdsGT_zero
      pole_mem := by
        rw [h0]
        refine hform _ fun p hp hp' => ⟨contMDiffAt_poleFactor_smul hu.contMDiff _ hp fun h1 => hp'
          (mem_parts_of_coord_mem hp ?_), B.poleFactor p, 0, by simp⟩
        rw [h1]
        exact mem_closedBall_self (by linarith)
      splits := by
        rw [h0]
        have hclV := hcl.trans (B.parts_mono (closedBall_subset_ball hρ))
        obtain ⟨L, hL, hL'⟩ := hflat.exists_forms hclV
        obtain ⟨ψ', hC⟩ := T.exists_isCommonPart hu hbc (δ := ρ / 4) ⟨by linarith, by linarith⟩
        obtain ⟨D, hD⟩ := T.exists_forall_near hN hW hu hbc ⟨hρ0, hρ⟩ (δ := ρ / 4)
          ⟨by linarith, by linarith⟩ hC
        refine ⟨4, 4, fun j => flatForm (B.chart 0) u.toFun β fun _ => flatFrame ![-1, 1, 0] j, L,
          2 * D, fun j => hform _ fun p hp hp' => ⟨contMDiffAt_const, ?_⟩, hL, fun η hη => ?_⟩
        · fin_cases j
          exacts [⟨1, 0, by simp [flatFrame]⟩, ⟨Complex.I, 0, by simp [flatFrame]⟩,
            ⟨0, 1, by simp [flatFrame]⟩, ⟨0, Complex.I, by simp [flatFrame]⟩]
        filter_upwards [hC, hD, T.eventually_dbar_carriedField_eq_zero hN hu hbc ⟨hρ0, hρ.le⟩
          (δ := ρ / 4) ⟨by linarith, by linarith⟩ hC, Ioo_mem_nhdsGT
            (div_pos hη (by positivity : 0 < 2 * |D| + 1))] with ε hC hD hdb hε t ht w hw hw0
        obtain ⟨hw1, x, H, H', hH, hest⟩ := hD t ht w hw hw0
        have hK {p} (hp : p ∉ B.parts (closedBall 0 (ρ / 2))) : p ∈ (B.parts (ball 0 (ρ / 4)))ᶜ :=
          fun h => hp (B.parts_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall
            (by linarith))) h)
        have hA {p} (hp : p ∈ B.parts (ball 0 ρ)) (hp' : p ∉ B.parts (closedBall 0 (ρ / 2))) :
            p ∈ B.parts (ball 0 ρ \ closedBall 0 (ρ / 2)) :=
          mem_parts_of_coord_mem hp ⟨(chart_mem hp).2.2, fun h => hp' (mem_parts_of_coord_mem hp h)⟩
        have hA' {p} (hp : p ∈ B.parts (ball 0 ρ \ closedBall 0 (ρ / 2))) :
            p ∉ B.parts (closedBall 0 (ρ / 2)) := fun h => (chart_mem hp).2.2.2 (chart_mem h).2.2
        have hz := hC.smul_mem_normalSections hu hw (χ := fun p => 1 - β p)
          (contMDiff_const.sub hβ) fun p hp => hK fun hp' => notMem_tsupport_iff_eventuallyEq.2
            ((hβ1 p hp').mono fun q hq => by simp [hq]) hp
        have hG (p) (hp : p ∈ B.parts (ball 0 ρ)) :
            ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (B.glue H H') p ∧
              (∃ c d : ℂ, B.glue H H' p = c • ![-1, 1, 0] + d • ![0, 0, 1]) ∧
                (p ∈ (𝓡∂ 2).boundary u.carrier → ∀ k, (B.glue H H' p k).im = 0) := by
          have h1 {K : ℂ → Fin 3 → ℂ} (hK : K ∈ ({H, H'} : Set (ℂ → Fin 3 → ℂ))) :
              ContDiffWithinAt ℝ ∞ K (halfDisc B.radius) (B.coord p) := by
            have h2 : DifferentiableOn ℂ K (ball 0 ρ) := fun a ha =>
              (hH K hK a ha).1.differentiableWithinAt
            exact ((h2.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds
              (chart_mem hp).2.2)).restrict_scalars ℝ |>.contDiffWithinAt
          refine ⟨contMDiffAt_glue hu.contMDiff hp (h1 (by simp)) (h1 (by simp)), ?_⟩
          rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
          · rw [B.glue_left _ _ ha.1, B.isEdgeDisc_left.mem_boundary_iff a ha.1]
            exact (hH H (by simp) a ha.2).2
          · rw [B.glue_right _ _ ha.1, B.isEdgeDisc_right.mem_boundary_iff a ha.1]
            exact (hH H' (by simp) a ha.2).2
        obtain ⟨z, hz, a, h1, h2, h3, h4⟩ := (hflat.mono (B.parts_mono (ball_subset_ball hρ.le))
          (B.isOpen_parts isOpen_ball)).exists_near_section hu hβ
          (hβs.trans (B.parts_mono (ball_subset_ball (by linarith)))) hz hG
          (fun p hp => T.dbar_glue_eq_zero hu (B.parts_mono (ball_subset_ball hρ.le) hp)
            (hH H (by simp) _ (chart_mem hp).2.2).1 (hH H' (by simp) _ (chart_mem hp).2.2).1)
          (A := B.parts (ball 0 ρ \ closedBall 0 (ρ / 2))) (B.parts_mono sdiff_subset)
          (fun p hp => ⟨1, hβ1 p (not_not.1 fun h => hp.2 (hA hp.1 h))⟩)
          (fun p hp => by
            rw [← hC.symm_turn (hK (hA' hp)), ← hC.symm_turn (hK (hA' hp)), hw.2.1, map_neg])
          (fun p hp => (em _).imp (hβ1 p) fun h => by
            have h1 := hdb t w hw hw0 p (B.parts_mono (sdiff_subset_sdiff_right
              (closedBall_subset_closedBall (by linarith))) (hA hp h))
            exact ⟨h1.1.mdifferentiableAt (by simp), h1.2⟩) B.poleFactor x
        have h5 (p) (hp : p ∉ B.parts (closedBall 0 (5 / 8 * ρ))) :
            z p = T.transportInv ε p (w (B.map (ε ^ 2) p)) := h1 p (hβ0 p hp).self_of_nhds
        refine ⟨z, hz, x, a, h5, h3, fun h6 => hw1 fun p hp => ?_, fun c hc => ?_⟩
        · rw [← h5 p hp, h6]
          rfl
        obtain ⟨h6, h7, h8, h9⟩ := hest (2 * c) fun p hp => by
          have h6 := hL' p hp.1 (z p) c fun k => hc k p hp
          rwa [h5 p hp.2] at h6
        have hc0 : 0 ≤ c := by
          have h10 : ‖((3 / 4 * ρ : ℝ) : ℂ)‖ = 3 / 4 * ρ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have h11 : ((3 / 4 * ρ : ℝ) : ℂ) ∈ halfDisc B.radius := ⟨by simp, by linarith⟩
          refine (abs_nonneg _).trans (hc 0 (B.left (3 / 4 * ρ : ℝ)) ⟨(B.left_mem_parts h11).2
            (mem_ball_zero_iff.2 (by linarith)), fun h => ?_⟩)
          linarith [mem_closedBall_zero_iff.1 ((B.left_mem_parts h11).1 h)]
        have hDη : 2 * D * ε ≤ η := by
          have h10 := (lt_div_iff₀ (by positivity)).1 hε.2
          nlinarith [le_abs_self D, hε.1]
        have h10 : D * ε * (2 * c) ≤ η * c := by
          linarith [mul_le_mul_of_nonneg_right hDη hc0]
        refine ⟨fun j p => ?_, by linarith, ?_, h9.trans h10⟩
        · rcases h4 j p with h11 | ⟨hp, h11⟩
          · rw [h11, abs_zero]
            exact mul_nonneg hη.le hc0
          · exact h11.trans (max_le ((h6 p hp).1.trans h10) ((h6 p hp).2.trans h10))
        · have h11 := h2 (B.left 0) ((B.left_mem_parts h00).2 (mem_ball_self hρ0))
            hleft.self_of_nhds
          have h12 := h2 (B.right 0) ((B.right_mem_parts h00).2 (mem_ball_self hρ0))
            hright.self_of_nhds
          rw [B.glue_left _ _ h00] at h11
          rw [B.glue_right _ _ h00] at h12
          rw [h11, h12]
          refine h7.trans ?_
          have h13 : D * t * (2 * c) = 2 * D * ε * (t * ε⁻¹) * c := by
            field_simp [hε.1.ne']
          have h14 : 0 ≤ t * ε⁻¹ := mul_nonneg ht.1 (inv_nonneg.2 hε.1.le)
          rw [h13]
          refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hDη h14).trans ?_) hc0
          exact mul_le_mul_of_nonneg_left (by linarith) hη.le }
  refine ⟨P, rfl, fun n h h' H => ?_⟩
  have hi := hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp)
  have h3 (p) (hp : p ∈ B.parts (ball 0 T.size)) (hpb : p ∈ (𝓡∂ 2).boundary u.carrier) :
      (B.normalForm p (B.glue h h' p)).im = 0 ∧ (B.glue h h' p 2).im = 0 := by
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have h4 := H.im_eq_zero hi ha.1 ((B.isEdgeDisc_left.mem_boundary_iff a ha.1).1 hpb)
      rw [B.normalForm_left ha.1, B.glue_left _ _ ha.1]
      exact ⟨(h4 1).1, (h4 2).1⟩
    · have h4 := H.im_eq_zero hi ha.1 ((B.isEdgeDisc_right.mem_boundary_iff a ha.1).1 hpb)
      rw [B.normalForm_right ha.1, B.glue_right _ _ ha.1]
      exact ⟨neg_eq_zero.2 (h4 0).2, (h4 2).2⟩
  have h4 (p) (hp : p ∈ B.parts (ball 0 T.size) \ {B.left 0, B.right 0}) : B.coord p ≠ 0 := by
    obtain ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, h4⟩ := hp
    · rw [B.coord_left ha.1]
      rintro rfl
      exact h4 (.inl rfl)
    · rw [B.coord_right ha.1]
      rintro rfl
      exact h4 (.inr rfl)
  have h5 (p) (hp : p ∈ B.parts (ball 0 T.size) \ {B.left 0, B.right 0}) :
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ)
          (fun q => B.poleFactor q • (![-1, 1, 0] : Fin 3 → ℂ)) p ∧
        dbar (fun q => B.poleFactor q • (![-1, 1, 0] : Fin 3 → ℂ)) p = 0 := by
    refine ⟨(contMDiffAt_poleFactor_smul hu.contMDiff _ hp.1 (h4 p hp)).mdifferentiableAt (by simp),
      ?_⟩
    rw [B.poleFactor_smul]
    have h6 := differentiableAt_inv (𝕜 := ℂ) (h4 p hp)
    exact T.dbar_glue_eq_zero hu hp.1 (h6.smul (differentiableAt_const _))
      (h6.neg.smul (differentiableAt_const _))
  have h6 (p) (hp : p ∈ B.parts (ball 0 T.size) \ {B.left 0, B.right 0}) :
      B.normalForm p (chartVector (E := E) (B.chart 0) (u.toFun p) (n p)) =
          B.normalForm p (B.glue h h' p) - B.poleFactor p ∧
        chartVector (E := E) (B.chart 0) (u.toFun p) (n p) 2 = B.glue h h' p 2 := by
    have h7 := h4 p hp
    obtain ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, -⟩ := hp
    · rw [B.coord_left ha.1] at h7
      rw [H.left a ha.1 h7, B.normalForm_left ha.1, B.glue_left _ _ ha.1, poleFactor,
        B.glue_left _ _ ha.1]
      change h a 1 - a⁻¹ * 1 = h a 1 - a⁻¹ ∧ h a 2 - a⁻¹ * 0 = h a 2
      rw [mul_one, mul_zero, sub_zero]
      exact ⟨rfl, rfl⟩
    · rw [B.coord_right ha.1] at h7
      rw [H.right a ha.1 h7, B.normalForm_right ha.1, B.glue_right _ _ ha.1, poleFactor,
        B.glue_right _ _ ha.1]
      change -(h' a 0 - a⁻¹ * 1) = -h' a 0 - -a⁻¹ ∧ h' a 2 - a⁻¹ * 0 = h' a 2
      rw [mul_one, mul_zero, sub_zero]
      exact ⟨by ring, rfl⟩
  obtain ⟨z, hz, h1, h2⟩ := hflat.exists_polar_section hu hI.1 hβ
    (hβs.trans (B.parts_mono (ball_subset_ball (by linarith)))) (P := {B.left 0, B.right 0})
    (by simp) (by simp [hleft, hright]) (n := n)
    (fun p hp => H.contMDiffAt p (fun h => hp (.inl h)) fun h => hp (.inr h))
    (fun p hp hp' => H.boundary p hp (fun h => hp' (.inl h)) fun h => hp' (.inr h))
    (fun p hp => H.equation p (fun h => hp (.inl h)) fun h => hp (.inr h)) (H := B.glue h h')
    (fun p hp => contMDiffAt_glue hu.contMDiff hp (H.contDiffOn_left _ (chart_mem hp).2.1)
      (H.contDiffOn_right _ (chart_mem hp).2.1)) h3 (σ := B.poleFactor) h5 h6
  refine ⟨z, hz, h1, ?_⟩
  change (chartVector (E := E) (B.chart 0) (u.toFun (B.left 0)) (z (B.left 0)) 2).re -
    (chartVector (E := E) (B.chart 0) (u.toFun (B.right 0)) (z (B.right 0)) 2).re = _
  rw [h2 _ (.inl rfl), h2 _ (.inr rfl), B.glue_left _ _ h00, B.glue_right _ _ h00]
  simp

end Band

end BareCurves

end
