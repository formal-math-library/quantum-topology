import Canon.DGGPR.Proofs.Local.RowMove
import Canon.DGGPR.StateSpace.Proofs.Bichrome.CapInFront
import Canon.DGGPR.StateSpace.Proofs.Bichrome.GuideChart
import Canon.DGGPR.StateSpace.Proofs.Bichrome.GuideExpression
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget

/-!
# The cap of a site before a cobordism

A graph in the outside of the handlebody, glued to the cap of a site, has one more piece: two long
strands, which stand on the marks of the site, with a cap.  The cap can be put at any height of the
column about the strands below which the graph does not meet the column.

## Main results

* `FieldTheoryResults.DGGPR.exists_isGluing_guide`: the glued graph is the graph with two long strands under
  a cap.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger DGGPR.Spanning
open CGP (tubeWidth)
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (cubePlace handleSurface)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### The place of two strands -/

variable (g : ℕ) {δ : ℝ}

/-- The width of the place of two strands. -/
def guideWidth : ℝ :=
  4 / (5 * (3 * g + 6))

theorem guideWidth_pos : 0 < guideWidth g := by
  unfold guideWidth
  positivity

theorem guidePlace_eq (p : ℝ × ℝ × ℝ) : guidePlace g δ p =
    (1 / 2 - δ / 2 + δ * p.1, 1 / 2 + 3 / (10 * (3 * g + 6)) + guideWidth g * p.2.1,
      9 / 16 + 1 / 32 * p.2.2) := by
  have hg : (3 * g + 6 : ℝ) ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [guidePlace, wordPlace, cubePlace, Handlebody.xinv, guideWidth]
  · ring
  · field_simp
    ring
  · ring

theorem contDiff_guidePlace : ContDiff ℝ ∞ (guidePlace g δ) := by
  rw [show guidePlace g δ = _ from funext (guidePlace_eq g)]
  fun_prop

theorem injective_guidePlace (hδ : 0 < δ) : Function.Injective (guidePlace g δ) := fun p q h => by
  rw [guidePlace_eq, guidePlace_eq] at h
  simp only [Prod.mk.injEq, add_right_inj, mul_right_inj' hδ.ne',
    mul_right_inj' (guideWidth_pos g).ne'] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (by linarith [h.2.2]))

theorem preservesAt_guidePlace (hδ : 0 < δ) (p : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (guidePlace g δ) p := by
  have h : HasFDerivAt (guidePlace g δ) ((δ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((guideWidth g • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((1 / 32 : ℝ) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    rw [show guidePlace g δ = _ from funext (guidePlace_eq g)]
    exact (hasFDerivAt_fst.const_mul δ).const_add _ |>.prodMk
      ((((hasFDerivAt_snd (p := p)).fst.const_mul (guideWidth g)).const_add _).prodMk
        (((hasFDerivAt_snd (p := p)).snd.const_mul (1 / 32 : ℝ)).const_add _))
  refine preservesAt_space_of_det3_pos ?_
  rw [h.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  have := mul_pos hδ (guideWidth_pos g)
  linarith

/-! ### The figures -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two strands with their cap are two long strands with a cap in the right half of the word. -/
theorem map_guideFigure {A : C} (E : RibbonDiagramB C (archRow A) .unit) {h : ℝ} (hh : 0 < h)
    (r : ℝ) :
    (guideFigure A E h r).map (wordPlace g δ) = (longGuide E h r).map (guidePlace g δ) := by
  have e : guideFigure A E h r = (longGuide E h r).map (boxPlace (1 / 2) (1 / 2) 0 1) := by
    have hrods : ∀ J : Set ℝ, rods (RibbonDiagramB.boundary (archRow A)) J =
        Spanning.rowLines (archRow A) (fun a _ => a) J := fun J => Set.ext fun z =>
      (mem_rowLines_straight (X := archRow A)).symm
    have hcyl : (RibbonDiagramB.boundary (archRow A)).cylinder.map
        (fun p => (p.1, 1 / 2 + p.2.1 / 2, (h + 18) * p.2.2 - 18)) =
          Figure.map (boxPlace (1 / 2) (1 / 2) 0 1)
            (rods (RibbonDiagramB.boundary (archRow A)) (Icc (-18) h), ∅) := by
      have h1 : (fun t => -18 + (h + 18) * t) '' Icc (0 : ℝ) 1 = Icc (-18) h := by
        have h18 : 0 < h + 18 := by linarith
        ext t
        exact ⟨by rintro ⟨u, hu, rfl⟩; constructor <;> nlinarith [hu.1, hu.2],
          fun ht => ⟨(t + 18) / (h + 18), ⟨div_nonneg (by linarith [ht.1]) h18.le,
            (div_le_one h18).2 (by linarith [ht.2])⟩, by simp only; field_simp; ring⟩⟩
      rw [← h1, ← map_rods _ _ (by linarith),
        Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _),
        boxPlace_comp]
      refine congrArg (fun f => Figure.map f _) (funext fun p => ?_)
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace] <;> ring
    rw [guideFigure, longGuide, Figure.map_sup, hcyl, ← hrods,
      Figure.map_map (differentiable_boxPlace _ _ _ _) (differentiable_boxPlace _ _ _ _)]
    refine congrArg₂ (· ⊔ ·) (Prod.ext (Set.ext fun z => ?_) (image_empty _).symm)
      (congrArg (fun f => Figure.map f _) (funext fun p => ?_))
    · constructor
      · rintro ⟨⟨_, ⟨a, ha, t, ht, h'⟩, rfl⟩, hz⟩
        refine ⟨_, ⟨a, ha, t, ⟨?_, ht.2⟩, h'⟩, rfl⟩
        obtain ⟨x, -, y, -, w, rfl⟩ := h'
        simpa [boxPlace] using hz
      · rintro ⟨_, ⟨a, ha, t, ht, h'⟩, rfl⟩
        refine ⟨⟨_, ⟨a, ha, t, Ioc_subset_Icc_self ht, h'⟩, rfl⟩, ?_⟩
        obtain ⟨x, -, y, -, w, rfl⟩ := h'
        simpa [boxPlace] using ht.1
    · refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [boxPlace, Function.comp_apply] <;> ring
  rw [e, Figure.map_map (differentiable_boxPlace _ _ _ _) ?_]
  · refine congrArg (fun f => Figure.map f _) (funext fun p => ?_)
    simp only [guidePlace, Function.comp_apply, boxPlace]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · have hw : wordPlace g δ =
        guidePlace g δ ∘ fun p : ℝ × ℝ × ℝ => (p.1, 2 * p.2.1 - 1, p.2.2) := funext fun p =>
      (congrArg (wordPlace g δ) (Prod.ext rfl (Prod.ext
        (by change p.2.1 = 1 / 2 + (2 * p.2.1 - 1) / 2; ring) rfl)) :
          wordPlace g δ p = wordPlace g δ (p.1, 1 / 2 + (2 * p.2.1 - 1) / 2, p.2.2))
    rw [hw]
    exact ((contDiff_guidePlace g).differentiable (by simp)).comp (by fun_prop)

/-- A graph without marked points at the incoming end misses a low part of the collar. -/
theorem exists_inCollar_notMem_support {S T : DecoratedSurface C}
    {W : BordismB S.surface T.surface} (hS : S.marks = ∅)
    (G : CobordismGraph (S := S) (S' := T) W) :
    ∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 < ε →
      W.inCollar p ∉ G.support := by
  have hc : Continuous fun q : ℝ × S.surface.carrier => W.inCollar (halfLineMk q.1, q.2) :=
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  have h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set S.surface.carrier),
      W.inCollar (halfLineMk u, y) ∉ G.support :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      hc.continuousAt.eventually_mem (G.isClosed_support.isOpen_compl.mem_nhds fun hy => by
        obtain ⟨m, hm, -⟩ := (G.inEnd_mem_support_iff y).1 hy
        exact (hS ▸ hm : m ∈ (∅ : Set _)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε, hε, fun p hp hG => ?_⟩
  have := hball (show halfLineCoord p.1 ∈ Metric.ball (0 : ℝ) ε by
    rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]) p.2
      (mem_univ _)
  rw [halfLineMk_coord] at this
  exact this hG

/-! ### The gluing -/

theorem guideHeight_neg {ε : ℝ} (hε : 0 < ε) (hε' : cofillingTime g ε ≤ 1 / 8) (u : ℝ) :
    guideHeight g ε u < 0 := by
  have h : cofillingTime g (SmoothReparam.shrink ε (1 - u)) ≤ cofillingTime g ε := by
    unfold cofillingTime
    have := (strictAnti_collarHeightAt g).antitone
      (neg_le_neg (SmoothReparam.shrink_lt hε (1 - u)).le)
    linarith
  rw [guideHeight]
  linarith

theorem exists_cofillingTime_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε > (0 : ℝ), ε ≤ ε₁ ∧ cofillingTime g ε ≤ 1 / 8 := by
  have hc : Continuous (cofillingTime g) := by
    have := (contDiff_collarHeightAt g).continuous
    unfold cofillingTime
    fun_prop
  have h0 : cofillingTime g 0 < 1 / 8 := by simp [cofillingTime]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.eventually_lt_const h0)
  refine ⟨min (ε / 2) ε₁, lt_min (half_pos hε) hε₁, min_le_right _ _, le_of_lt (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (lt_min (half_pos hε) hε₁)]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The cap of a site before a cobordism** is a cap on two long strands. -/
theorem exists_isGluing_guide (hθ : TensorCat.IsRibbon θ) (g : ℕ) (b : Bool) (A : C) {δ : ℝ}
    (hδ : 0 < δ)
    (hδ' : ∀ p ∈ guideBlock 1, wordPlace g δ p ∈ cofillingNhd g (Shrink.half (!b))) :
    ∃ cap : RibbonDiagramB C (guideRow (.of (A, true)) (.of (A, false))) .unit,
      RibbonDiagramB.eval θ cap =
        ((λ_ A).hom ▷ ((Aᘁ : C))) ≫ ModifiedTrace.twistedEvaluation θ A ∧
      (∀ z ∈ cap.figure.1, z.2.2.2 = A) ∧ cap.figure.2 = ∅ ∧
      ∀ (N : CobordismGraph (S := handleSurface g) (S' := DecoratedSurface.empty)
          (Complement.bordism g)) (Γ : Figure C), N.figure = closingImage g (Shrink.half (!b)) Γ →
        (∀ z ∈ Γ.1, z.1 ∈ cofillingNhd g (Shrink.half (!b))) →
        (∀ κ ∈ Γ.2, ∀ q, κ.1 q ∈ cofillingNhd g (Shrink.half (!b))) →
        ∀ h r : ℝ, 0 < h → 0 < r → h + r < 1 →
        (∀ z ∈ Γ.1, z.1 ∉ wordPlace g δ '' guideBlock (h + r)) →
        (∀ κ ∈ Γ.2, ∀ q, κ.1 q ∉ wordPlace g δ '' guideBlock (h + r)) →
        ∃ G : CobordismGraph (S := ((rowSitePair g).site b A).surface)
            (S' := DecoratedSurface.empty) (Complement.bordism g),
          G.figure = closingImage g (Shrink.half (!b))
            (Γ ⊔ (guideFigure A cap h r).map (wordPlace g δ)) ∧
          ((rowSitePair g).site b A).cap.IsGluing
            (⟨Complement.bordism g, N, 0⟩ :
              DecoratedCobordism (handleSurface g) DecoratedSurface.empty)
            ⟨Complement.bordism g, G, 0⟩ := by
  obtain ⟨cap, hcap, H⟩ := exists_guideCarry hθ A
  obtain ⟨ε₀, hε₀, -, hε₀'⟩ := exists_cofillingTime_le g one_pos
  obtain ⟨φ₀, -, -, -, hφ₀⟩ := H g (!b) 1 1 1 (guideHeight g ε₀) one_pos one_pos one_pos
    (contDiff_guideHeight g ε₀) (deriv_guideHeight_neg g hε₀) (guideHeight_one g hε₀)
    (guideHeight_neg g hε₀ hε₀')
  refine ⟨cap, hcap, fun z hz => ?_, eq_empty_of_forall_notMem fun w hw => ?_,
    fun N Γ hN hΓ₁ hΓ₂ h r hh hr hhr hoff₁ hoff₂ => ?_⟩
  · obtain ⟨_, ⟨t, -, a, -, b, -, c, rfl⟩, e⟩ := hφ₀.ge.1 (.inr ⟨z, hz, rfl⟩)
    exact (congrArg (fun z => z.2.2.2) e).symm
  · obtain ⟨_, h, -⟩ := hφ₀.ge.2 (.inr ⟨w, hw, rfl⟩)
    exact h
  set s := Shrink.half (!b) with hs
  obtain ⟨ε₁, hε₁, hclear⟩ := exists_inCollar_notMem_support (S := handleSurface g) rfl N
  obtain ⟨ε, hε, hεε₁, hε8⟩ := exists_cofillingTime_le g hε₁
  obtain ⟨X, hX, hXg⟩ := exists_isGluing_cap ((rowSitePair g).site b A) rfl
    (⟨Complement.bordism g, N, 0⟩ : DecoratedCobordism (handleSurface g) DecoratedSurface.empty)
    hε fun p hp => hclear p (hp.trans_le hεε₁)
  obtain ⟨φ, K, ⟨hK, hKr, hfix⟩, hφo, hφ⟩ := H g (!b) δ h r (guideHeight g ε) hδ hh hr
    (contDiff_guideHeight g ε) (deriv_guideHeight_neg g hε) (guideHeight_one g hε)
    (guideHeight_neg g hε hε8)
  set χ := cofillingChart g s ∘ guidePlace g δ with hχdef
  have hU : IsOpen (guideRoom 1) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hblock : ∀ h, ∀ p ∈ guideRoom h, (p.1, 1 / 2 + p.2.1 / 2, p.2.2) ∈ guideBlock h :=
    fun h p hp => ⟨Ioo_subset_Icc_self hp.1, ⟨by simp only; linarith [hp.2.1.1],
      by simp only; linarith [hp.2.1.2]⟩, Ioo_subset_Ioc_self hp.2.2⟩
  have hmem : ∀ p ∈ guideRoom 1, guidePlace g δ p ∈ cofillingNhd g s := fun p hp =>
    hδ' _ (hblock 1 p hp)
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (guideRoom 1) :=
    (contMDiffOn_cofillingChart g s).comp (contDiff_guidePlace g).contMDiff.contMDiffOn hmem
  have hKU : K ⊆ guideRoom 1 := fun p hp =>
    ⟨(hKr hp).1, (hKr hp).2.1, (hKr hp).2.2.1, (hKr hp).2.2.2.trans hhr⟩
  obtain ⟨Ψ, hΨ, hΨχ, hφU, hout⟩ := exists_chartDiffeo hU hχ
    ((injOn_cofillingChart g s).comp (injective_guidePlace g hδ).injOn hmem) (fun p hp =>
      (preservesAt_cofillingChart g s (hmem p hp)).comp (preservesAt_guidePlace g hδ p)
        (((contMDiffOn_cofillingChart g s).contMDiffAt ((isOpen_cofillingNhd g s).mem_nhds
          (hmem p hp))).mdifferentiableAt (by simp))
        ((contDiff_guidePlace g).differentiable (by simp) p).mdifferentiableAt) φ
          (fun x => det3_pos_of_preservesAt (hφo x)) hK hKU hfix
  refine ⟨X.map Ψ hΨ, ?_, StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hXg
    (DecoratedCobordism.isDiffeomorphic_map ⟨_, X, 0⟩ Ψ hΨ)⟩
  have hKa : StrictAnti (guideHeight g ε) :=
    strictAnti_of_deriv_neg (deriv_guideHeight_neg g hε)
  set T : Figure C := (cubeBand (guideWindow g (!b) δ (guideHeight g ε)) A {t | t ^ 2 < 1 / 2}, ∅)
    with hT
  have hTU : ∀ z ∈ T.1, z.1 ∈ guideRoom 1 := by
    rintro _ ⟨t, ht, α, -, β, -, γ, rfl⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_legOffset_lt (arch t 1))
    rw [guideWindow_arch]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by simp only; linarith, by simp only; linarith⟩, ?_, ?_⟩
    · rw [← guideHeight_one g hε]
      exact hKa ((arch_height_lt_one_iff t).2 ht)
    · exact (guideHeight_neg g hε hε8 _).trans one_pos
  have hχd : ∀ p ∈ guideRoom 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p := fun p hp =>
    (hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hband : ((archBand (inWindow (T := (DecoratedSurface.empty : DecoratedSurface C))
      ((rowSitePair g).site b A) (Complement.bordism g) ε) A {b | b ^ 2 < 1 / 2}, ∅) :
        BordismFigure C (Complement.bordism g).carrier) =
        Figure.image (𝓡∂ (2 + 1)) χ T := by
    refine Prod.ext (image_pushPoint_cubeBand A (fun t _ => ?_) (fun t ht => ?_)
      fun t ht => ?_).symm ?_
    · exact (contDiff_guideWindow g (!b) δ (contDiff_guideHeight g ε)).differentiable (by simp) _
    · exact hχd _ (hTU _ ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩)
    · exact (eventually_cofillingChart_guideWindow g (!b) hδ hε hε8 ht).mono fun p hp => hp.2
    · exact Set.ext fun w => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
  have hLU : ∀ z ∈ (longGuide cap h r).1, z.1 ∈ guideRoom 1 := by
    rw [← hφ]
    rintro _ ⟨z, hz, rfl⟩
    exact hφU _ (hTU z hz)
  have hoff : ∀ p ∈ cofillingNhd g s, p ∉ wordPlace g δ '' guideBlock (h + r) →
      cofillingChart g s p ∉ χ '' K := by
    rintro p hp hp' ⟨q, hq, e⟩
    exact hp' ⟨_, hblock _ q (hKr hq), injOn_cofillingChart g s (hmem q (hKU hq)) hp e⟩
  refine (X.figure_map Ψ hΨ).trans ((congrArg (BordismFigure.map Ψ) (hX.trans
    (congrArg (N.figure ⊔ ·) hband))).trans ?_)
  refine (map_sup_figureImage hU hχ (φ.contMDiff.contDiff.differentiable (by simp)) hφU hK hKU Ψ
    hΨχ hout N.figure ?_ ?_ T hTU fun w hw => hw.elim).trans ?_
  · rw [hN]
    rintro _ ⟨z, hz, rfl⟩
    exact hoff _ (hΓ₁ z hz) (hoff₁ z hz)
  · rw [hN]
    rintro w ⟨κ, hκ, -, hw⟩ q
    obtain ⟨q', hq'⟩ := hw.range_eq.le ⟨q, rfl⟩
    exact hq' ▸ hoff _ (hΓ₂ κ hκ q') (hoff₂ κ hκ q')
  · rw [hφ, closingImage, Figure.image_sup, map_guideFigure g cap hh r]
    exact congrArg₂ (· ⊔ ·) hN (figureImage_map (fun z hz => ((contMDiffOn_cofillingChart g s
      ).contMDiffAt ((isOpen_cofillingNhd g s).mem_nhds (hmem _ (hLU z hz)))).mdifferentiableAt
        (by simp)) ((contDiff_guidePlace g).differentiable (by simp))).symm

end FieldTheoryResults.DGGPR

end
