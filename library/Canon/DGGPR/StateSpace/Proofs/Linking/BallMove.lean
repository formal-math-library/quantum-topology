/-
A piece of a finger moved to the middle of the window of a second site.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Straight
import Canon.DGGPR.StateSpace.Proofs.Linking.Windows
import Canon.DGGPR.StateSpace.Proofs.Linking.CleanMoves
import Canon.Lemmas.Manifold.ComplementCurves

/-!
# A piece of a finger moved to a second site

A short piece of the arch of a finger off the core is carried, by a move with compact support
away from the core, from the coupons and from a given curve, to the middle of the arch in the
window of a second site of the same colour in the same component.  There the moved graph is the
band of that arch.

## Main results

* `FieldTheoryResults.DGGPR.eq_zero_of_arch_mem_core`: the core meets the arch in its middle.
* `FieldTheoryResults.DGGPR.exists_ballMove`: the move.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- The middle of the arch. -/
theorem arch_zero : arch 0 = !₂[0, 0, 2 / 3] := by
  obtain ⟨T, hT, harch, -⟩ := exists_axisCoordinates
  rw [← harch 0, axis_eq_core hT le_rfl, rise_of_mem ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The core meets the arch only in its middle. -/
theorem eq_zero_of_arch_mem_core {b : ℝ} (h : arch b ∈ core) : b = 0 := by
  obtain ⟨t, ⟨-, ht⟩, e⟩ := h
  replace e : (!₂[0, 0, t] : E3) = arch b := e
  obtain ⟨T, hT, harch, -⟩ := exists_axisCoordinates
  have hw : rise.symm t - 1 / 2 ≤ 0 := by
    refine sub_nonpos.2 (strictMono_rise.le_iff_le.1 ?_)
    rw [rise.apply_symm_apply, rise_of_mem ⟨by norm_num, by norm_num⟩]
    linarith
  have h := axis_eq_core hT hw
  rw [add_sub_cancel, rise.apply_symm_apply, e, ← harch b] at h
  simpa using (congrArg (fun q : E3 => q 1) (T.injective h)).symm

/-- Sliding space along the axis of the arch. -/
theorem exists_axisSlide (c : ℝ) :
    ∃ (T P : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), T 0 = arch 0 ∧ (∀ p, 0 < (fderiv ℝ T p).det) ∧
      (∀ p, 0 < (fderiv ℝ P p).det) ∧ (∀ b, P (arch b) = arch (b + c)) ∧
      ∀ b, fderiv ℝ P.symm (arch b) acrossDir = acrossDir := by
  obtain ⟨T, hT, harch, hacross⟩ := exists_axisCoordinates
  set v : E3 := !₂[0, c, 0]
  let tr : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have hd : ∀ (f : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (x : E3), DifferentiableAt ℝ f x := fun f x =>
    f.contDiff.differentiable (by simp) x
  have htr : ∀ x, fderiv ℝ tr x = ContinuousLinearMap.id ℝ E3 := fun x => by
    show fderiv ℝ (fun y : E3 => y + v) x = _
    rw [fderiv_add_const, fderiv_fun_id]
  have hTs : ∀ b, T.symm (arch b) = !₂[0, b, 0] := fun b => by
    rw [← harch b, T.symm_apply_apply]
  have hP : ∀ b, ((T.symm.trans tr).trans T) (arch b) = arch (b + c) := fun b => by
    show T (T.symm (arch b) + v) = _
    rw [hTs, ← harch (b + c)]
    congr 1
    ext i; fin_cases i <;> simp [v]
  refine ⟨T, (T.symm.trans tr).trans T, ?_, det_fderiv_axisCoordinates_pos hT, fun p => ?_, hP,
    fun b => ?_⟩
  · rw [← harch 0]
    congr 1
    ext i; fin_cases i <;> simp
  · have h : fderiv ℝ ((T.symm.trans tr).trans T) p =
        (fderiv ℝ T (T.symm p + v)).comp (fderiv ℝ T.symm p) := by
      show fderiv ℝ (⇑T ∘ (⇑tr ∘ ⇑T.symm)) p = _
      rw [fderiv_comp p (hd T _) ((hd tr _).comp p (hd T.symm p)),
        fderiv_comp p (hd tr _) (hd T.symm p), htr, ContinuousLinearMap.id_comp]
      rfl
    have h' : (fderiv ℝ T (T.symm p)).comp (fderiv ℝ T.symm p) = ContinuousLinearMap.id ℝ E3 := by
      rw [← fderiv_comp p (hd T _) (hd T.symm p),
        show ⇑T ∘ ⇑T.symm = id from funext T.apply_symm_apply, fderiv_id]
    rw [h]
    have hpos : 0 < (fderiv ℝ T.symm p).det := by
      have e : (fderiv ℝ T (T.symm p)).det * (fderiv ℝ T.symm p).det = 1 :=
        (LinearMap.det_comp _ _).symm.trans
          ((congrArg (fun L : E3 →L[ℝ] E3 => L.det) h').trans LinearMap.det_id)
      exact pos_of_mul_pos_right (e ▸ one_pos) (det_fderiv_axisCoordinates_pos hT _).le
    exact (mul_pos (det_fderiv_axisCoordinates_pos hT _) hpos).trans_eq
      (LinearMap.det_comp _ _).symm
  · have hback : fderiv ℝ T.symm (arch b) acrossDir = acrossDir := by
      have h := fderiv_comp (!₂[0, b, 0] : E3) (hd T.symm _) (hd T _)
      rw [show ⇑T.symm ∘ ⇑T = id from funext T.symm_apply_apply, fderiv_id, harch] at h
      have h' := DFunLike.congr_fun h acrossDir
      simp only [ContinuousLinearMap.comp_apply, hacross b, ContinuousLinearMap.id_apply] at h'
      exact h'.symm
    show fderiv ℝ (⇑T ∘ ((fun x => x + -v) ∘ ⇑T.symm)) (arch b) acrossDir = acrossDir
    have hs : ∀ x, DifferentiableAt ℝ (fun x : E3 => x + -v) x := fun x => by fun_prop
    rw [fderiv_comp _ (hd T _) ((hs _).comp _ (hd T.symm _)), fderiv_comp _ (hs _) (hd T.symm _),
      fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply, hback, Function.comp_apply, hTs,
      show (!₂[0, b, 0] : E3) + -v = !₂[0, b - c, 0] by
        ext i; fin_cases i <;> simp [v, sub_eq_add_neg]]
    exact hacross _

variable {C : Type u} {R S : DecoratedSurface C}

/-- The window at positive heights consists of interior points. -/
theorem outWindow_mem_interior (σ : Site S) (W : BordismB R.surface S.surface) {p : E3}
    (hp : 0 < p 2) : σ.outWindow W p ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
  obtain ⟨hl, A, hA, -⟩ := σ.isLocalDiffeomorphAt_outWindow W hp
  refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
    (hl.mdifferentiableAt (by simp)) ?_ BoundarylessManifold.isInteriorPoint
  rw [show ⇑(mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) p) = A from funext fun v => (hA v).symm]
  exact A.surjective

/-- Windows of sites in one component lie in one component. -/
theorem outWindow_mem_connectedComponent (σ τ : Site S)
    (hc : τ.spot.pt ∈ connectedComponent σ.spot.pt) (W : BordismB R.surface S.surface)
    (p q : E3) : τ.outWindow W p ∈ connectedComponent (σ.outWindow W q) := by
  set f : ℝ × S.surface.carrier → W.carrier := fun x => W.outCollar (halfLineMk x.1, x.2)
  have hf : Continuous f := W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  refine ((isPreconnected_univ.prod isPreconnected_connectedComponent).image f
    hf.continuousOn).subset_connectedComponent
    ⟨(q 2, σ.plane (planePart q)), ⟨mem_univ _, σ.plane_mem_component _⟩, rfl⟩
    ⟨(p 2, τ.plane (planePart p)), ⟨mem_univ _, ?_⟩, rfl⟩
  rw [connectedComponent_eq hc]
  exact τ.plane_mem_component _

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A piece of a finger moved to a second site.** -/
theorem exists_ballMove (σ τ : Site S) (hd : ∀ a a', σ.plane a ≠ τ.plane a')
    (hcol : τ.spot.colour = σ.spot.colour) (hc : τ.spot.pt ∈ connectedComponent σ.spot.pt)
    {W : BordismB R.surface S.surface} (X : CobordismGraph (S := R) (S' := S) W)
    (hX : MatchesBelow W X.figure longTop (cleanRibbons σ W longTop)) {Γ : Set W.carrier}
    (hΓc : IsClosed Γ) {D : Set ℝ} (hD : IsOpen D) {c : ℝ → W.carrier}
    (hcD : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) 1 c D)
    (hΓ : Γ ∩ (𝓡∂ (2 + 1)).interior W.carrier ⊆ c '' D)
    (hΓτ : τ.outWindow W (arch 0) ∉ Γ)
    (hΓσ : ∀ b b', arch b 2 < longTop → arch b' 2 < longTop → σ.outWindow W (arch b) ∈ Γ →
      σ.outWindow W (arch b') ∈ Γ → b = b') :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (K : Set W.carrier) (B : Set E3),
      CGP.IsBordismEquiv W W ψ ∧ IsCompact K ∧ K ⊆ (𝓡∂ (2 + 1)).interior W.carrier ∧
      (∀ x ∉ K, ψ x = x) ∧ (∀ p ∈ core, σ.outWindow W p ∉ K) ∧ Disjoint K Γ ∧
      (∀ w ∈ X.figure.2, Disjoint (range w.1) K) ∧
      IsOpen B ∧ (!₂[0, 0, 2 / 3] : E3) ∈ B ∧
      (∀ p ∈ B, 0 < p 2 ∧ p 2 < shortTop ∧ ‖planePart p‖ < 2) ∧
      ∀ z, z.1 ∈ τ.outWindow W '' B → (z ∈ (X.figure.map ψ).1 ↔
        z ∈ archBand (τ.outWindow W) τ.spot.colour {b | arch b ∈ B}) := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  have hml := moveTop_lt_longTop
  have hcz : Continuous fun p : E3 => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have harch0 : arch 0 2 = 2 / 3 := by rw [arch_zero]; simp
  have hlong : ∀ b : ℝ, b ^ 2 ≤ 1 / 4 → arch b 2 < longTop := fun b hb => by
    rw [arch_apply_two]
    exact strictMono_rise (by linarith)
  -- the parameter of the piece
  obtain ⟨b₀, hb₀, hb₀0, hb₀Γ⟩ : ∃ b₀ : ℝ, b₀ ^ 2 ≤ 1 / 4 ∧ b₀ ≠ 0 ∧
      σ.outWindow W (arch b₀) ∉ Γ := by
    by_cases h : σ.outWindow W (arch (1 / 4)) ∈ Γ
    · refine ⟨1 / 2, by norm_num, by norm_num, fun h' => ?_⟩
      have := hΓσ _ _ (hlong _ (by norm_num)) (hlong _ (by norm_num)) h h'
      norm_num at this
    · exact ⟨1 / 4, by norm_num, by norm_num, h⟩
  set x := σ.outWindow W (arch b₀)
  have hpos : ∀ b : ℝ, 0 < arch b 2 := fun b =>
    lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b)
  obtain ⟨z₀, hz₀, hz₀x⟩ : ∃ z ∈ X.figure.1, z.1 = x :=
    ⟨_, (hX.1.ge (Or.inr (show (⟨x, _⟩ : Σ y : W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈ _ from
        ⟨b₀, hlong b₀ hb₀, 1, one_pos, 1, one_pos, 0, rfl⟩))).1, rfl⟩
  obtain ⟨hne, -⟩ := (X.mem_figure_fst_iff _).1 hz₀
  obtain ⟨V₀, hV₀o, hV₀c, hV₀i, hV₀p, hV₀m⟩ :=
    X.exists_interior_domain hne (outWindow_mem_interior σ W (hpos b₀))
  have hV₀low : ∀ y ∈ (𝓡∂ (2 + 1)).interior W.carrier, y ∈ connectedComponent x →
      y ∈ collarBelow W longTop → y ∈ V₀ := fun y hy hyc hyl => by
    refine hV₀m y hy hyc fun cp q hq e => ?_
    have hw : ((fun a : unitSquare => X.chart hne (X.diagram.plaque cp a.1)),
        _) ∈ X.figure.2 :=
      (X.mem_figure_snd_iff _).2 ⟨hne, _, ⟨cp, rfl⟩, rfl, Homeomorph.refl _, fun _ => rfl,
        fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩
    refine disjoint_left.1 (hX.2 _ hw) ⟨⟨q, hq⟩, rfl⟩ ?_
    show X.chart hne (X.diagram.plaque cp q) ∈ _
    rwa [e]
  -- the domain
  set cσ : ℝ → W.carrier := fun t => σ.outWindow W !₂[0, 0, t]
  set G := σ.outWindow W '' core ∪ Γ
  have hGc : IsClosed G :=
    ((isCompact_core.image (σ.continuous_outWindow W)).isClosed).union hΓc
  have hVc : IsPreconnected (V₀ \ G) := by
    refine isPreconnected_sdiff_of_curves (by simp) hV₀o hV₀c (fun y hy => hV₀i hy)
      (ι := Bool) (c := fun i => if i then cσ else c) (D := fun i => if i then Ioi 0 else D)
      (fun i => by cases i <;> simp [hD, isOpen_Ioi]) (fun i => ?_) ?_
    · cases i
      · exact hcD
      · intro t (ht : 0 < t)
        refine ((((σ.isLocalDiffeomorphAt_outWindow W (p := !₂[0, 0, t]) (by simpa using ht)).1
          ).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).comp t ?_).contMDiffWithinAt
        exact (show ContDiff ℝ 1 fun t : ℝ => (!₂[0, 0, t] : E3) by
          refine contDiff_euclidean.2 fun i => ?_
          fin_cases i <;> simp <;> fun_prop).contMDiff.contMDiffAt
    · rintro y ⟨⟨p, hp, rfl⟩ | hy, hyV⟩
      · obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hp
        refine mem_iUnion.2 ⟨true, t, show t ∈ Ioi (0 : ℝ) from lt_of_le_of_ne ht0 ?_, rfl⟩
        intro e
        have hi := hV₀i hyV
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi ?_
        show σ.outWindow W !₂[0, 0, t] ∈ (𝓡∂ (2 + 1)).boundary W.carrier
        exact W.boundary_eq.symm ▸ Or.inr ⟨_, by
          show halfLineCoord (halfLineMk ((!₂[0, 0, t] : E3) 2)) = 0
          rw [show (!₂[0, 0, t] : E3) 2 = 0 by simpa using e.symm]
          exact halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      · exact mem_iUnion.2 ⟨false, hΓ ⟨hy, hV₀i hyV⟩⟩
  set V := V₀ \ G
  have hVo : IsOpen V := hV₀o.sdiff hGc
  have hmem : ∀ (ρ : Site S), ρ.spot.pt ∈ connectedComponent σ.spot.pt → ∀ p : E3, 0 < p 2 →
      p 2 < longTop → ρ.outWindow W p ∈ V₀ := fun ρ hρ p h1 h2 =>
    hV₀low _ (outWindow_mem_interior ρ W h1) (outWindow_mem_connectedComponent σ ρ hρ W p _)
      ((ρ.outWindow_mem_iff h1.le).2 h2)
  have hxV : x ∈ V := ⟨hmem σ mem_connectedComponent _ (hpos b₀) (hlong b₀ hb₀), by
    rintro (⟨p, hp, e⟩ | h)
    · obtain ⟨t, ht, rfl⟩ := hp
      have e' : (!₂[0, 0, t] : E3) = arch b₀ :=
        σ.injOn_outWindow W (by simpa using ht.1) (hpos b₀).le e
      exact hb₀0 (eq_zero_of_arch_mem_core ⟨t, ht, e'⟩)
    · exact hb₀Γ h⟩
  have hx'V : τ.outWindow W (arch 0) ∈ V := ⟨hmem τ hc _ (hpos 0) (by linarith), by
    rintro (⟨p, -, e⟩ | h)
    · exact hd _ _ (congrArg Prod.snd (W.injective_outCollar e))
    · exact hΓτ h⟩
  -- the two balls
  obtain ⟨T, P, hT0, hTd, hPd, hP, hPa⟩ := exists_axisSlide b₀
  have hPT0 : P (T 0) = arch b₀ := by rw [hT0, hP, zero_add]
  have hgood : ∀ᶠ q in 𝓝 (0 : E3), (0 < T q 2 ∧ T q 2 < shortTop ∧ ‖planePart (T q)‖ < 2 ∧
      τ.outWindow W (T q) ∈ V) ∧ 0 < P (T q) 2 ∧ P (T q) 2 < longTop ∧
      σ.outWindow W (P (T q)) ∈ V := by
    have hT' : Tendsto T (𝓝 0) (𝓝 (arch 0)) := hT0 ▸ T.continuous.continuousAt
    have hPT : Tendsto (fun q => P (T q)) (𝓝 0) (𝓝 (arch b₀)) :=
      hPT0 ▸ (P.continuous.comp T.continuous).continuousAt
    have hpl : planePart (arch 0) = 0 := by
      rw [arch_zero]; ext i; fin_cases i <;> simp
    filter_upwards [hT'.eventually ((hcz.continuousAt.eventually_mem (Ioi_mem_nhds (hpos 0))).and
        ((hcz.continuousAt.eventually_mem (Iio_mem_nhds (show arch 0 2 < shortTop by linarith))).and
        ((planePart.continuous.norm.continuousAt.eventually_mem
          (Iio_mem_nhds (show ‖planePart (arch 0)‖ < 2 by simp [hpl]))).and
        ((τ.continuous_outWindow W).continuousAt.eventually_mem (hVo.mem_nhds hx'V))))),
      hPT.eventually ((hcz.continuousAt.eventually_mem (Ioi_mem_nhds (hpos b₀))).and
        ((hcz.continuousAt.eventually_mem (Iio_mem_nhds (hlong b₀ hb₀))).and
        ((σ.continuous_outWindow W).continuousAt.eventually_mem (hVo.mem_nhds hxV))))]
      with q h h'
    exact ⟨h, h'⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  obtain ⟨β, hβ, hβinj, hβo, hβr, -, hβimg⟩ := exists_ballParam hr
  have key : ∀ (ρ : Site S) (Q : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), (∀ p, 0 < (fderiv ℝ Q p).det) →
      (∀ v, 0 < Q (T (β v)) 2) →
      IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (ρ.outWindow W ∘ (⇑Q ∘ ⇑T ∘ β)) ∧
        Function.Injective (ρ.outWindow W ∘ (⇑Q ∘ ⇑T ∘ β)) ∧
        (Manifold.Orientation.euclidean 3).Preserves (-W.orientation)
          (ρ.outWindow W ∘ (⇑Q ∘ ⇑T ∘ β)) := fun ρ Q hQ hh => by
    have h3 : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (⇑Q ∘ ⇑T ∘ β) v := fun v =>
      ((hβ v).comp (hg := T.isLocalDiffeomorph _)).comp (hg := Q.isLocalDiffeomorph _)
    refine ⟨fun v => (h3 v).comp (hg := (ρ.isLocalDiffeomorphAt_outWindow W (hh v)).1),
      fun a b e => hβinj (T.injective (Q.injective
        (ρ.injOn_outWindow W (hh a).le (hh b).le e))),
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => ?_⟩
    refine Manifold.Orientation.PreservesAt.comp (f := ⇑Q ∘ ⇑T ∘ β)
      (ρ.isLocalDiffeomorphAt_outWindow W (hh v)).2 ?_
      ((ρ.isLocalDiffeomorphAt_outWindow W (hh v)).1.mdifferentiableAt (by simp))
      ((h3 v).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.comp (f := ⇑T ∘ β)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hQ _)) ?_
      (Q.mdifferentiable (by simp) _)
      (((hβ v).comp (hg := T.isLocalDiffeomorph _)).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hTd _)).comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hβo v)
      (T.mdifferentiable (by simp) _) ((hβ v).mdifferentiableAt (by simp))
  have hid : ∀ p : E3, 0 < (fderiv ℝ (Diffeomorph.refl (𝓡 3) E3 ∞) p).det := fun p => by
    rw [show (Diffeomorph.refl (𝓡 3) E3 ∞ : E3 → E3) = id from rfl, fderiv_id]
    exact one_pos.trans_eq LinearMap.det_id.symm
  obtain ⟨hi, hinj, hio⟩ := key σ P hPd fun v => (hball _ (hβr v)).2.1
  obtain ⟨hi', hinj', hio'⟩ :=
    key τ (Diffeomorph.refl (𝓡 3) E3 ∞) hid fun v => (hball _ (hβr v)).1.1
  obtain ⟨ψ, hψo, ⟨K, hK, hKV, hψK⟩, hψ⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    (-W.orientation) hVo hVc (fun y hy => hV₀i hy.1) hi hinj hio
    (fun v => (hball _ (hβr v)).2.2.2) hi' hinj' hio' (fun v => (hball _ (hβr v)).1.2.2.2)
  have hKi : K ⊆ (𝓡∂ (2 + 1)).interior W.carrier := fun y hy => hV₀i (hKV hy).1
  obtain ⟨O, hOsub, hOo, hO0⟩ := mem_nhds_iff.1 hβimg
  set B : Set E3 := T '' O
  have hB : ∀ p ∈ B, 0 < p 2 ∧ p 2 < shortTop ∧ ‖planePart p‖ < 2 ∧ 0 < P p 2 ∧
      P p 2 < longTop ∧ ψ (σ.outWindow W (P p)) = τ.outWindow W p := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hOsub hq
    obtain ⟨⟨h1, h2, h3, -⟩, h4, h5', -⟩ := hball _ (hβr v)
    exact ⟨h1, h2, h3, h4, h5', hψ v hv⟩
  have hBo : IsOpen B := T.toHomeomorph.isOpenMap _ hOo
  refine ⟨ψ, K, B, isBordismEquiv_of_eq_off ψ (hψo _) hK hKi hψK, hK, hKi, hψK,
    fun p hp h => (hKV h).2 (Or.inl ⟨p, hp, rfl⟩),
    disjoint_left.2 fun y hy hy' => (hKV hy).2 (Or.inr hy'), fun w hw => ?_, hBo,
    arch_zero ▸ ⟨0, hO0, hT0⟩, fun p hp => ⟨(hB p hp).1, (hB p hp).2.1, (hB p hp).2.2.1⟩, ?_⟩
  · obtain ⟨_, _, ⟨cp, rfl⟩, -, ρ, hρ, -⟩ := (X.mem_figure_snd_iff _).1 hw
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ h
    rw [hρ] at h
    exact hV₀p cp _ (ρ q).2 (hKV h).1
  -- what comes to the box
  set I : Set ℝ := {b | arch (b - b₀) ∈ B}
  have hPsymm : ∀ b, P.symm (arch b) = arch (b - b₀) := fun b => by
    rw [show arch b = P (arch (b - b₀)) by rw [hP, sub_add_cancel], P.symm_apply_apply]
  have hIlow : ∀ b ∈ I, arch b 2 < longTop := fun b hb => by
    have h := (hB _ hb).2.2.2.2.1
    rwa [hP, sub_add_cancel] at h
  have hmove : pointMap ψ '' archBand (σ.outWindow W) σ.spot.colour I =
      archBand (τ.outWindow W) τ.spot.colour {b | arch b ∈ B} := by
    refine (image_archBand (Ψ' := τ.outWindow W ∘ P.symm) _
      (fun b _ => (σ.isLocalDiffeomorphAt_outWindow W (hpos b)).1.mdifferentiableAt (by simp))
      (fun b _ => ψ.mdifferentiable (by simp) _) fun b hb => ?_).trans ?_
    · have hbB : arch b ∈ P '' B := ⟨_, hb, by rw [hP, sub_add_cancel]⟩
      filter_upwards [(P.toHomeomorph.isOpenMap _ hBo).mem_nhds hbB] with y hy
      obtain ⟨p, hp, rfl⟩ := hy
      show ψ (σ.outWindow W (P p)) = τ.outWindow W (P.symm (P p))
      rw [(hB p hp).2.2.2.2.2, P.symm_apply_apply]
    · rw [archBand_comp _ _ (fun b => b - b₀) _ hPsymm (by fun_prop)
        (fun b _ => by simp) (fun b _ => P.symm.contDiff.differentiable (by simp) _)
        (fun b _ => hPa b) fun b _ =>
          (τ.isLocalDiffeomorphAt_outWindow W (hpos _)).1.mdifferentiableAt (by simp), hcol]
      refine congrArg (archBand _ σ.spot.colour) (Set.ext fun b => ?_)
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hb => ⟨b + b₀, by
        show arch (b + b₀ - b₀) ∈ B
        rwa [add_sub_cancel_right], add_sub_cancel_right _ _⟩⟩
  intro z hz
  constructor
  · rintro ⟨z₁, hz₁, rfl⟩
    obtain ⟨p, hp, e⟩ := hz
    obtain ⟨hp1, -, -, hp4, hp5, hp6⟩ := hB p hp
    have e' : z₁.1 = σ.outWindow W (P p) := ψ.injective (e.symm.trans hp6.symm)
    have hclean := hX.1.subset ⟨hz₁, e' ▸ (σ.outWindow_mem_iff hp4.le).2 hp5⟩
    rcases hclean with h | h
    · obtain ⟨m, hm, t, -, ht⟩ := fst_of_mem_straightRibbons h
      exact absurd (congrArg Prod.snd (W.injective_outCollar (e'.symm.trans ht)))
        (σ.plane_ne hm _)
    · refine hmove.subset ⟨z₁, ?_, rfl⟩
      obtain ⟨b, -, r⟩ := h
      refine ⟨b, ?_, r⟩
      obtain ⟨α, -, β', -, γ, rfl⟩ := r
      have eb : arch b = P p := σ.injOn_outWindow W (hpos b).le hp4.le e'
      show arch (b - b₀) ∈ B
      rwa [← hPsymm, eb, P.symm_apply_apply]
  · intro hz'
    obtain ⟨z₁, ⟨b, hb, r⟩, rfl⟩ := hmove.ge hz'
    exact ⟨z₁, (hX.1.ge (Or.inr ⟨b, hIlow b hb, r⟩)).1, rfl⟩

end FieldTheoryResults.DGGPR

end
