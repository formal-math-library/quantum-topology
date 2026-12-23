/-
A birth inserted at a regular point stabilises a splitting.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Birth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MeaningNode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise

/-!
# One more handle

A birth of different signs inserted near a regular point of a Morse function of a node gives a node
of genus one up to which a stabilisation of the node is moved.  So every presenting word has
settings of every higher genus.

## Main results

* `ConjectureProofs.Semiclassical.exists_flatChart`;
* `ConjectureProofs.Semiclassical.exists_stabilisedNode`.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon Canon.BirthModel

variable {M : Canon.ClosedOrientedManifold 3}

/-- A smooth function has a chart about each regular point in which it is the affine function of
the first coordinate. -/
theorem exists_firstCoordChart {G : M.carrier → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    {p : M.carrier} (hp : ¬IsCriticalPoint (𝓡 3) G p) :
    ∃ Φ : OpenPartialHomeomorph M.carrier BirthModel.Space,
      Φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧ p ∈ Φ.source ∧ Φ p = 0 ∧
      ∀ y ∈ Φ.source, Φ y 0 = G y - G p := by
  let D : BirthModel.Space →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G p
  have hD : D ≠ 0 := fun h => hp ⟨hG.mdifferentiableAt (by simp), h⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, D (EuclideanSpace.single l 1) ≠ 0 := by
    by_contra! h
    exact hD (ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by simpa using h i))
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) p
  let j : Fin 3 → Fin 3 := Equiv.swap 0 l
  let Λ : ℝ × BirthModel.Space →L[ℝ] BirthModel.Space :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[v.1, v.2 (j 1), v.2 (j 2)]
        map_add' := fun v w => by ext i; fin_cases i <;> simp
        map_smul' := fun r v => by ext i; fin_cases i <;> simp }
  let T : M.carrier → BirthModel.Space := fun y => Λ (G y - G p, c y - c p)
  have hT : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T c.source :=
    Λ.contMDiff.comp_contMDiffOn
      (((hG.sub contMDiff_const).contMDiffOn).prodMk_space
        (contMDiffOn_chart.sub contMDiffOn_const))
  let L : BirthModel.Space →L[ℝ] BirthModel.Space := Λ.comp (D.prod (ContinuousLinearMap.id ℝ _))
  have hTd : HasMFDerivAt (𝓡 3) (𝓡 3) T p L := by
    have hc : HasMFDerivAt (𝓡 3) (𝓡 3) c p (ContinuousLinearMap.id ℝ _) := by
      have h := (mdifferentiableAt_extChartAt (I := 𝓡 3) (mem_chart_source _ p)).hasMFDerivAt
      rw [mfderiv_extChartAt_self] at h
      simpa [c] using h
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G y - G p) p D :=
      ((hasFDerivAt_id (G p)).sub_const (G p)).hasMFDerivAt.comp p
        ((hG.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun y => c y - c p) p (ContinuousLinearMap.id ℝ _) :=
      ((hasFDerivAt_id (c p)).sub_const (c p)).hasMFDerivAt.comp p hc
    exact (Λ.hasFDerivAt.hasMFDerivAt).comp p
      (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × BirthModel.Space) (fun y => (G y - G p, c y - c p)) p
        (D.prod (ContinuousLinearMap.id ℝ _)) from ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩)
  have hbij : Bijective L := by
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h0 : D v = 0 := congrArg (fun w : BirthModel.Space => w 0) hv
      have h1 : v (j 1) = 0 := congrArg (fun w : BirthModel.Space => w 1) hv
      have h2 : v (j 2) = 0 := congrArg (fun w : BirthModel.Space => w 2) hv
      have hv' : ∀ i, i ≠ l → v i = 0 := by
        intro i hi
        obtain ⟨i', rfl⟩ := (Equiv.swap 0 l).surjective i
        fin_cases i'
        · simp at hi
        · exact h1
        · exact h2
      have hvs : v = v l • EuclideanSpace.single l 1 := PiLp.ext fun i => by
        rcases eq_or_ne i l with rfl | h <;> simp [*]
      rw [hvs, map_smul, smul_eq_mul, mul_eq_zero] at h0
      rw [hvs, h0.resolve_right hl, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  obtain ⟨Ψ, hpΨ, hΨ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv c.open_source hT
    (mem_chart_source _ p) (by rw [hTd.mfderiv]; exact hbij)
  refine ⟨Ψ.toOpenPartialHomeomorph,
    Ψ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Ψ.contMDiffOn_toFun
      Ψ.contMDiffOn_invFun, hpΨ, ?_, fun y hy => ?_⟩
  · refine (hΨ hpΨ).symm.trans ?_
    ext i; fin_cases i <;> simp [T, Λ]
  · refine (congrArg (fun w : BirthModel.Space => w 0) (hΨ hy).symm).trans ?_
    simp [T, Λ]

/-- About a regular point a function is, in some chart onto a large ball, a positive multiple of
the function without critical points, plus its value. -/
theorem exists_flatChart {G : M.carrier → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    {p : M.carrier} (hp : ¬IsCriticalPoint (𝓡 3) G p) (s s' : ℝ) :
    ∃ (ψ : OpenPartialHomeomorph M.carrier BirthModel.Space) (a : ℝ),
      0 < a ∧ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧
      closedBall 0 128 ⊆ ψ.target ∧ ∀ x ∈ ψ.source, G x = a * flat s s' (ψ x) + G p := by
  obtain ⟨Φ, hΦ, hpΦ, hΦp, hΦG⟩ := exists_firstCoordChart hG hp
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.isOpen_iff.1 Φ.open_target 0 (hΦp ▸ Φ.map_source hpΦ)
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : BirthModel.Space) 128).image
    (flatCoord s s').continuous).isBounded.exists_norm_le
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  set a := δ / R'
  have ha : 0 < a := by positivity
  set S : BirthModel.Space ≃ₜ BirthModel.Space := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  set T := S.trans (flatCoord s s').symm
  refine ⟨Φ.transHomeomorph T, a, ha, ?_, fun w hw => ?_, fun x hx => ?_⟩
  · refine transHomeomorph_mem_maximalAtlas_of_contDiff hΦ T
      ((contDiff_flatCoord_symm s s').comp (contDiff_const_smul a⁻¹)) ?_
    have : (T.symm : BirthModel.Space → BirthModel.Space) =
        fun v => (a⁻¹)⁻¹ • flatCoord s s' v := rfl
    rw [this]
    exact (contDiff_flatCoord s s').const_smul _
  · show T.symm w ∈ Φ.target
    refine hδΦ (mem_ball_zero_iff.2 ?_)
    show ‖(a⁻¹)⁻¹ • flatCoord s s' w‖ < δ
    rw [inv_inv, norm_smul, Real.norm_of_nonneg ha.le]
    calc a * ‖flatCoord s s' w‖ ≤ a * max R 0 := by
          gcongr; exact (hR _ ⟨w, hw, rfl⟩).trans (le_max_left _ _)
      _ < a * R' := by gcongr; exact lt_add_one _
      _ = δ := div_mul_cancel₀ δ hR'.ne'
  · show G x = a * flat s s' ((flatCoord s s').symm (a⁻¹ • Φ x)) + G p
    rw [← flatCoord_apply_zero, Homeomorph.apply_symm_apply, PiLp.smul_apply, smul_eq_mul,
      hΦG x hx, mul_inv_cancel_left₀ ha.ne', sub_add_cancel]

/-- A node has a node of genus one up to which a stabilisation of it is moved. -/
theorem exists_stabilisedNode [ConnectedSpace M.carrier] (N : SplittingNode M) :
    ∃ (N' : SplittingNode M) (V : Set M.carrier), N'.genus = N.genus + 1 ∧
      IsStabilisationSet N.middle.lowSide V ∧ IsFlowMovable 3 V N'.middle.lowSide := by
  obtain ⟨f, hf, U₀, hU₀, hUN, hgen⟩ := N.exists_isMiddleOf
  obtain ⟨p, hp⟩ : ∃ p, ¬IsCriticalPoint (𝓡 3) f p := by
    by_contra! h
    obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
    set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.1 c.open_target _ (c.map_source (mem_chart_source _ x))
    have hfin : (univ : Set M.carrier).Finite :=
      hf.finite_setOf_isCriticalPoint.subset fun y _ => h y
    have : (ball (c x) δ).Finite :=
      (hfin.image c).subset fun z hz => ⟨c.symm z, trivial, c.right_inv (hball hz)⟩
    exact infinite_of_mem_nhds (c x) (ball_mem_nhds _ hδ) this
  obtain ⟨ψ, a, ha, hψ, hball, hflat⟩ := exists_flatChart hf.1 hp (1 : ℝ) (-1)
  set X : ℝ × BirthModel.Space → ℝ :=
    fun z => a * (height 1 (-1) 0 z.2 - flat 1 (-1) z.2) with hX
  set G' : M.carrier → ℝ := fun x => f x + ψ.source.indicator (fun x => X (0, ψ x)) x with hG'
  have hXs : ContDiff ℝ ∞ X := contDiff_const.mul
    (((contDiff_height _ _ _).comp contDiff_snd).sub ((contDiff_flat _ _).comp contDiff_snd))
  have hXz : ∀ m, ∀ z ∈ ψ.target, z ∉ closedBall (0 : BirthModel.Space) 46 → X (m, z) = 0 :=
    fun m z _ hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      simp [hX, height_zero_eq_flat (p := z) (1 : ℝ) (-1) (by nlinarith)]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G' :=
    hf.1.add ((contMDiff_indicator_chart hψ hXs.contDiffOn (isCompact_closedBall 0 46)
      ((closedBall_subset_closedBall (by norm_num)).trans hball) hXz).comp
      (contMDiff_const.prodMk contMDiff_id))
  have hb : IsBirth f G' 1 (-1) a (f p) ψ := by
    refine ⟨one_pow 2, by norm_num, ha, hψ, hball, hflat, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [hG', indicator_of_mem hx, hX, hflat x hx]
      ring
    · simp [hG', indicator_of_notMem hx]
  have hm : IsMorseFunction (𝓡 3) G' :=
    isMorseFunction_of_height (g := f) (one_pow 2) (by norm_num) ha.ne' hψ hsm hf hb.eq_height
      fun x hx => hb.eventuallyEq fun ⟨z, hz, hzx⟩ => hx (hzx ▸ ψ.map_target
        (hball (closedBall_subset_closedBall (by norm_num) hz)))
  have hgen' : splittingGenus G' = splittingGenus f + 1 := by
    rw [hb.splittingGenus_eq hf.1 hm.1 hf, if_neg (by norm_num : (1 : ℝ) ≠ -1)]
  obtain ⟨U, V, hU, hV, hstep⟩ := hb.isSplittingStep hf hm
  rcases hstep with ⟨-, h⟩ | ⟨U', V', hUU, hVV, hst, -⟩
  · omega
  obtain ⟨N', V₀, hV₀, hN', hgN'⟩ := hm.exists_isMiddleOf
  have hNU : IsFlowMovable 3 N.middle.lowSide U' :=
    (hUN.symm.trans (hf.isFlowMovable_of_isSplittingSet hU₀ hU)).trans hUU
  obtain ⟨W, hW, hmove⟩ := hst.exists_of_isFlowMovable hNU.symm
  exact ⟨N', W, by omega, hW,
    hmove.symm.trans (hVV.symm.trans ((hm.isFlowMovable_of_isSplittingSet hV hV₀).trans hN'))⟩

/-- A word presenting a manifold has, for every number of further handles, a setting of that
genus and a word presenting it. -/
theorem exists_layeredWord_stabilised [ConnectedSpace M.carrier] {g : ℕ} {s : LayeredSetting g}
    {w : List (SignedBand s.surface.carrier)} (hw : s.IsGoodWord w)
    (hM : (s.collar.layeredLink w).IsSurgeryPresentation M.orientation) :
    ∀ n : ℕ, ∃ (N : SplittingNode M) (s' : LayeredSetting (g + n))
      (w' : List (SignedBand s'.surface.carrier)), N.IsPresentedBy s' w' ∧
        (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w')
  | 0 => by
    obtain ⟨N, hN⟩ := LayeredSetting.exists_splittingNode_isPresentedBy g s w M hw hM
    exact ⟨N, s, w, hN, .refl _⟩
  | n + 1 => by
    obtain ⟨N, s', w', hN, hk⟩ := exists_layeredWord_stabilised hw hM n
    obtain ⟨N', V, hg, hV, hmove⟩ := exists_stabilisedNode N
    obtain ⟨s'', w'', hN', hk'⟩ := SplittingNode.exists_isPresentedBy_of_stabilisation M (g + n)
      s' w' N N' V hN (by have := hN.1; omega) hV hmove
    exact ⟨N', s'', w'', hN', hk.trans _ _ _ hk'⟩

end ConjectureProofs.Semiclassical

end
