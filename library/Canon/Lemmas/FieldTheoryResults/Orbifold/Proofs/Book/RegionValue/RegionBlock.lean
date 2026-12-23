/-
A leaf moved from the reference to its region in the fan coordinate.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockBoundary
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionMotion

/-!
# A region in the fan coordinate

A diagram between the strands of the reference, made of a figure of the slab of the reference
scene and the lines over the slots, moves to a diagram between the strands of the region in the fan
coordinate: its figure is that of the slab of the region moved by the motion at every height, it
stays in the strip of the region, and its value is the operator of the leaf.

## Main definitions

* `FieldTheoryResults.Orbifold.fanBox`: the slab of a row in the fan coordinate.
* `FieldTheoryResults.Orbifold.fanStrip`: the strip of a region there.

## Main results

* `FieldTheoryResults.Orbifold.exists_regionBlock`: the moved diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology Autonomous RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath rowTable slots)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open Canon.HandlebodyProfile (edge edge_pos)
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- The slab between the times `t₂` and `m` of a row in the fan coordinate of a path. -/
def fanBox (n : ℕ) (Pf : ℝ → ℝ × ℝ → ℝ × ℝ) (t₂ m : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((Pf 1 (pagePlace n (straightPoint p))).1, (Pf 1 (pagePlace n (straightPoint p))).2,
    (m - p.2.2) / (m - t₂))

/-- The strip of the region of `g` slots from the slot `a` in the fan coordinate. -/
def fanStrip (n a g : ℕ) : Set ℝ :=
  Ioo (fanHeight n ((a : ℝ) - 1 + 1 / 100 - 1 / 1000))
    (fanHeight n ((a : ℝ) + g - 1 / 100 + 1 / 1000))

variable {C : Type u} [Category.{v} C]

/-- Two maps one after the other move a figure as their composite, where they are differentiable
at it. -/
theorem map_map_of_differentiableAt {f f' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (T : Figure C)
    (h : ∀ z ∈ T.1, DifferentiableAt ℝ f z.1 ∧ DifferentiableAt ℝ f' (f z.1)) :
    (T.map f).map f' = T.map (f' ∘ f) := by
  refine Prod.ext ((image_image _ _ _).trans (image_congr fun z hz => ?_)) (image_image _ _ _)
  simp only [fderiv_comp z.1 (h z hz).2 (h z hz).1, ContinuousLinearMap.comp_apply,
    Function.comp_apply]

/-- The lines over the slots of a region in the fan coordinate. -/
def fanSlots {n g a : ℕ} (h : a + g ≤ n) (sl : Fin g → C) : Figure C :=
  ⨆ k : Fin g, curveFigureOn (Icc (0 : ℝ) 1)
    (fun u => ((1 / 2 : ℝ), fanPlace n (regionEmb h (.inr k)), u)) (fun _ => (1, 0, 0))
    (outward false) (sl k)

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The leaf in the fan coordinate of its region.** -/
theorem exists_regionBlock (hθ : TensorCat.IsRibbon θ) {h₀ : 1 + g ≤ g + 2}
    {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} (hδ : IsRegionPattern g δ)
    {K₀ : ℝ × ℝ × ℝ → ℂ} (hK : IsRegionChart h₀ δ K₀) (h : a + g ≤ n) (ha : 1 ≤ a)
    (hn : a + g < n) {W : ℝ → ℂ × ℝ → ℂ} (hW : IsRegionMotion (h₀ := h₀) h δ K₀ W)
    {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀} {slack₀ : ℝ}
    {C₀ : BookChoices s₀ slack₀} (E₀ : BookScene C₀) {t₀ : ℝ} (ht₀ : t₀ < E₀.margin)
    {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)
    (hfan : ∀ x, pagePlace n (restPath n x) ∈ fanDomain ∧
      (∀ t, (fderiv ℝ (Pf t) (pagePlace n (restPath n x)) (1, frameSlope n x)).1 = 1) ∧
      Pf 1 (pagePlace n (restPath n x)) = (1 / 2, fanHeight n (fanAcross n (restPath n x))) ∧
      fderiv ℝ (Pf 1) (pagePlace n (restPath n x)) (1, frameSlope n x) = (1, 0))
    (hlay : ∀ t x x', x ≠ x' →
      (Pf t (pagePlace n (restPath n x))).2 = (Pf t (pagePlace n (restPath n x'))).2 →
      segDepth n x ≠ segDepth n x' ∧ (segDepth n x < segDepth n x' →
        (Pf t (pagePlace n (restPath n x))).1 < (Pf t (pagePlace n (restPath n x'))).1))
    (hnear : ∀ z ∈ openHexagon n, ∃ u, (Pf 1 (pagePlace n z)).2 = fanHeight n u ∧
      |u - fanAcross n z| ≤ 1 / 1000)
    (X : C) (slN : Fin n → C) {sl : Fin g → C} (hsl : ∀ k : Fin g, slN ⟨a + k, by omega⟩ = sl k)
    (F₀ : Figure C) {K' : Set (ℝ × ℝ × ℝ)} (hK'c : IsCompact K') (hF₀ : LiesIn F₀ K')
    (hK' : ∀ p ∈ K', p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
      straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
        p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ))
    (D₀ : Diagram (blockBoundary X sl) (blockBoundary X sl))
    (hD₀ : D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl) {t₂ m : ℝ} (ht : t₂ < m) :
    ∃ D : Diagram (fanBoundary (pageFactor X slN) (regionEmb h))
        (fanBoundary (pageFactor X slN) (regionEmb h)),
      D.figure = (F₀.map (regionMove W t₀ E₀.margin t₂ m)).map (fanBox n Pf t₂ m) ⊔
        fanSlots h sl ∧
      LiesIn (F₀.map (regionMove W t₀ E₀.margin t₂ m)) {p | straightPoint p ∈ openHexagon n} ∧
      (∀ p ∈ D.support, (∃ z ∈ openHexagon n, ((p.1, p.2.1) : ℝ × ℝ) = Pf 1 (pagePlace n z)) ∧
        p.2.1 ∈ fanStrip n a g) ∧
      ∀ e₁ : (fanBoundary (pageFactor X slN) (regionEmb h)).colWord.map signedObj =
          (regionWord X sl).map sweepObj,
        (Boundary.evalObjIso _ ≪≫ signedIso sweepObj e₁).inv ≫
            D.presentedVal hθ (isCentred_fanBoundary _ _) (isCentred_fanBoundary _ _) ≫
            (Boundary.evalObjIso _ ≪≫ signedIso sweepObj e₁).hom =
          regionValue hθ X sl D₀ := by
  classical
  set m₀ := E₀.margin
  have hne : m₀ - t₀ ≠ 0 := (sub_pos.2 ht₀).ne'
  have hne' : m - t₂ ≠ 0 := (sub_pos.2 ht).ne'
  have hsp : Continuous straightPoint :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  -- the figure in straight coordinates and fractions of the thickness
  set Tm : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, (m₀ - p.2.2) / (m₀ - t₀))
  have hTm : ContDiff ℝ ∞ Tm := by
    simp only [Tm]
    fun_prop
  have hTsp : ∀ p, straightPoint (Tm p) = straightPoint p := fun _ => rfl
  have hu : IsCompact (Tm '' K') := hK'c.image hTm.continuous
  have huI : ∀ p ∈ Tm '' K',
      (straightPoint p, heightOf p.2.2) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g ∨
        ∃ x, straightPoint p = restPath (g + 2) (.inl (regionTri h₀ x)) := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hK' p hp with ⟨q, hq, rfl⟩ | ⟨x, hx, -⟩
    · refine Or.inl ⟨q, hq, Prod.ext (Complex.ext rfl rfl) ?_⟩
      simp only [Tm, lensPlace, slabTime, heightOf]
      have : (√edge : ℝ) ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
      field_simp
      ring
    · exact Or.inr ⟨x, hx⟩
  obtain ⟨O, V, hO, hVs, hOV, hVl, hV1, hVslot, hVset⟩ :=
    exists_blockLevels hδ hK h hW.chart hW.smooth hW.middle hW.compatible hu huI
  set K₁ := straightPoint '' (Tm '' K')
  have hK₁I : ∀ w ∈ K₁, (w, (0 : ℝ)) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g := by
    rintro _ ⟨p, hp, rfl⟩
    rcases huI p hp with hI | ⟨x, hx⟩
    · exact hK.mem_image_scale hI (by simp)
    · exact hx ▸ hK.middle_zeroHeight hδ x
  obtain ⟨U, P, hP, hPK, hPslot, hPy, hPlay⟩ := exists_blockPath hδ hK E₀ h ha hn hW.chart hW.zero
    hW.smooth hW.middle hW.compatible hPf hfan hlay (hu.image hsp) hK₁I
  -- the points of the diagram
  have hslotPlace : ∀ k : Fin g, seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩) =
      seamRead E₀ ((1 + k : ℕ) : ℂ) := fun k => by
    rw [← seamRead_restPath E₀]
    congr 1
  have hpts : ∀ y ∈ D₀.support, (∃ p ∈ K', y = seamBox E₀ t₀ p) ∨
      ∃ k : Fin g, ∃ u, y = ((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
        (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, u) := by
    intro y hy
    rw [Diagram.mem_support_iff_figure, hD₀] at hy
    rcases hy with ⟨z, hz | hz, rfl⟩ | ⟨q, hq | hq, e, rfl⟩
    · obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact Or.inl ⟨_, hF₀.1 _ hz₀, rfl⟩
    · rw [blockSlots, Prod.fst_iSup, iSup_eq_iUnion] at hz
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      obtain ⟨u, -, _, -, _, -, _, rfl⟩ := hk
      exact Or.inr ⟨k, u, rfl⟩
    · obtain ⟨q₀, hq₀, rfl⟩ := hq
      exact Or.inl ⟨_, hF₀.2 _ hq₀ e, rfl⟩
    · rw [blockSlots, Prod.snd_iSup, iSup_eq_iUnion] at hq
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      exact absurd hk (notMem_empty _)
  have hD₀U : ∀ y ∈ D₀.support, ((y.1, y.2.1) : ℝ × ℝ) ∈ U := fun y hy => by
    rcases hpts y hy with ⟨p, hp, rfl⟩ | ⟨k, u, rfl⟩
    · exact (hPK _ ⟨_, mem_image_of_mem _ hp, rfl⟩).self_of_nhds.1
    · show ((_, _) : ℝ × ℝ) ∈ U
      rw [Prod.mk.eta, hslotPlace k]
      exact (hPslot k).self_of_nhds.1
  -- the move in the plane
  obtain ⟨hl, hlm, hp⟩ := (exists_seamOrder (g := g) (by omega)).choose_spec
  obtain ⟨D₁, hD₁, hval⟩ := exists_blockMoved hθ h hP hPy hPlay X slN hsl
    (isCentred_blockBoundary X sl) rfl D₀ hD₀U hl hlm hp (colWord_blockBoundary X sl)
  -- the move of the heights
  obtain ⟨hR, S, hS, hSB, hSdet⟩ := exists_seamCoordinates E₀ ht₀
  set S' := Tm ∘ S
  have hS'B : ∀ p, S' (seamBox E₀ t₀ p) = Tm p := fun p => by simp [S', hSB]
  have hBS : ∀ y ∈ range (seamBox E₀ t₀),
      seamRead E₀ (straightPoint (S' y)) = (y.1, y.2.1) ∧ (S' y).2.2 = y.2.2 := by
    rintro _ ⟨p, rfl⟩
    rw [hS'B]
    exact ⟨rfl, rfl⟩
  set O' := range (seamBox E₀ t₀) ∩ S' ⁻¹' O
  have hO' : IsOpen O' := ((hTm.continuous.comp_continuousOn hS.continuousOn).isOpen_inter_preimage
    hR hO)
  set F : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun l y =>
    ((Pf 1 (pagePlace n (V l (S' y)))).1, (Pf 1 (pagePlace n (V l (S' y)))).2, (S' y).2.2)
  have hplace : ContDiff ℝ ∞ (pagePlace n) := by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_pagePlace (n := n) 0
    rw [show pagePlace n = fun w => pagePlace n 0 + L w from funext fun w => by
      rw [hL, ← pagePlace_add, zero_add]]
    fun_prop
  have hPf1 : ∀ z ∈ openHexagon n, ContDiffAt ℝ ∞ (fun w => Pf 1 (pagePlace n w)) z := fun z hz =>
    (hPf.contDiffAt 1 (pagePlace_mem_fanDomain hz)).comp z hplace.contDiffAt
  have hG : ∀ l, ∀ p ∈ O, ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ × ℝ =>
      (((Pf 1 (pagePlace n (V r.1 r.2))).1, (Pf 1 (pagePlace n (V r.1 r.2))).2, r.2.2.2) :
        ℝ × ℝ × ℝ)) (l, p) := fun l p hp => by
    have h₁ : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ × ℝ => Pf 1 (pagePlace n (V r.1 r.2))) (l, p) :=
      (hPf1 _ ((hOV p hp).2 l)).comp (f := uncurry V) (l, p)
        (hVs.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ l, hp⟩))
    exact h₁.fst.prodMk (h₁.snd.prodMk contDiffAt_snd.snd.snd)
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ O') := fun r hr =>
    ((hG r.1 _ hr.2.2).comp (f := fun r : ℝ × ℝ × ℝ × ℝ => (r.1, S' r.2)) r
      (contDiffAt_fst.prodMk ((hTm.contDiffAt.comp _ (hS.contDiffAt (hR.mem_nhds hr.2.1))).comp r
        contDiffAt_snd))).contDiffWithinAt
  have hlev : ∀ l, ∀ y ∈ O', (F l y).2.2 = y.2.2 := fun l y hy => (hBS y hy.1).2
  have hinj : ∀ l, InjOn (F l) O' := by
    intro l y hy y' hy' e
    simp only [F, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have e₄ := hPf.injOn 1 (right_mem_Icc.2 zero_le_one)
      (pagePlace_mem_fanDomain ((hOV _ hy.2).2 l)) (pagePlace_mem_fanDomain ((hOV _ hy'.2).2 l))
      (Prod.ext e₁ e₂)
    have e₅ : V l (S' y) = V l (S' y') := by
      have := congrArg (pageInv n) e₄
      rw [pageInv_pagePlace, pageInv_pagePlace, Prod.mk.injEq] at this
      exact Complex.ext this.1 this.2
    obtain ⟨hy₁, hy₃⟩ := hBS y hy.1
    obtain ⟨hy₁', hy₃'⟩ := hBS y' hy'.1
    have e₆ : S' y = S' y' := (hVl l).1 hy.2 hy'.2 (Prod.ext e₅ e₃)
    rw [e₆, hy₁'] at hy₁
    rw [e₆, hy₃'] at hy₃
    exact Prod.ext (congrArg Prod.fst hy₁).symm (Prod.ext (congrArg Prod.snd hy₁).symm hy₃.symm)
  have hdet : ∀ l, ∀ y ∈ O', det3 (fderiv ℝ (F l) y (1, 0, 0)) (fderiv ℝ (F l) y (0, 1, 0))
      (fderiv ℝ (F l) y (0, 0, 1)) ≠ 0 := by
    intro l y hy
    rw [← clm_det_eq_det3]
    set p := S' y
    have hp : ((l, p) : ℝ × ℝ × ℝ × ℝ) ∈ univ ×ˢ O := ⟨mem_univ l, hy.2⟩
    have hVd : DifferentiableAt ℝ (V l) p :=
      ((hVs.contDiffAt ((isOpen_univ.prod hO).mem_nhds hp)).comp (f := fun p => (l, p)) p
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hSd : DifferentiableAt ℝ S' y :=
      (hTm.contDiffAt.comp _ (hS.contDiffAt (hR.mem_nhds hy.1))).differentiableAt (by simp)
    have hinjS : Function.Injective (fderiv ℝ S' y) := by
      let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      have hB : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ =>
          (seamRead E₀ (straightPoint q), q.2.2)) p :=
        (((contDiff_seamRead_pair E₀).comp (contDiff_fst.prodMk contDiff_snd.fst)).differentiable
          (by simp) p).prodMk (differentiableAt_snd.snd)
      have hev : (fun y' => (seamRead E₀ (straightPoint (S' y')), (S' y').2.2)) =ᶠ[𝓝 y] L :=
        eventually_of_mem (hR.mem_nhds hy.1) fun y' hy' =>
          Prod.ext (hBS y' hy').1 (hBS y' hy').2
      have e := (hB.hasFDerivAt.comp y hSd.hasFDerivAt).unique
        (L.hasFDerivAt.congr_of_eventuallyEq
          (show (fun q : ℝ × ℝ × ℝ => (seamRead E₀ (straightPoint q), q.2.2)) ∘ S' =ᶠ[𝓝 y] L
            from hev))
      intro v v' hv
      have h₁ : L v = L v' := by
        simp only [← e, ContinuousLinearMap.comp_apply, hv]
      simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq] at h₁
      exact Prod.ext h₁.1.1 (Prod.ext h₁.1.2 h₁.2)
    let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
      ((Pf 1 (pagePlace n (V l p))).1, (Pf 1 (pagePlace n (V l p))).2, p.2.2)
    obtain ⟨LP, hLP, hLPd⟩ := hasFDerivAt_pagePlace (n := n) (V l p)
    set LQ := fderiv ℝ (Pf 1) (pagePlace n (V l p))
    have hQd : HasFDerivAt (Pf 1) LQ (pagePlace n (V l p)) :=
      ((hPf.contDiffAt 1 (pagePlace_mem_fanDomain ((hOV p hy.2).2 l))).differentiableAt
        (by simp)).hasFDerivAt
    have hGd : HasFDerivAt G ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (LQ.comp (LP.comp (fderiv ℝ (V l) p))))).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (LQ.comp (LP.comp (fderiv ℝ (V l) p)))).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
      have h₁ := hQd.comp p (hLPd.comp p hVd.hasFDerivAt)
      exact h₁.fst.prodMk (h₁.snd.prodMk (hasFDerivAt_snd.snd))
    have hFd := hGd.comp y hSd.hasFDerivAt
    have hplane : Function.Injective (fderiv ℝ (fun w => V l (w.re, w.im, p.2.2))
        (straightPoint p)) := by
      have hd := ((hVl l).2 p hy.2).ne'
      exact ((Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 hd.isUnit)).injective
    have hLPi : Function.Injective LP := (injective_iff_map_eq_zero LP).2 fun v hv => by
      rw [hLP, pageVec, Prod.mk_eq_zero] at hv
      exact Complex.ext (by simpa [(Coordinates.straightScale_pos n).ne'] using hv.2)
        (by simpa [(Coordinates.straightScale_pos n).ne'] using hv.1)
    have hLQi : Function.Injective LQ := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (hPf.det_pos 1 (right_mem_Icc.2 zero_le_one) _
        (pagePlace_mem_fanDomain ((hOV p hy.2).2 l))).ne'.isUnit)).injective
    rw [show F l = G ∘ S' from rfl, hFd.fderiv]
    set LG := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (LQ.comp (LP.comp (fderiv ℝ (V l) p))))).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (LQ.comp (LP.comp (fderiv ℝ (V l) p)))).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have hGi : Function.Injective LG := (injective_iff_map_eq_zero LG).2 fun v hv => by
      simp only [LG, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hv
      obtain ⟨h₁, h₂, h₃⟩ := hv
      have h₄ : fderiv ℝ (V l) p v = 0 := hLPi ((hLQi
        ((Prod.ext h₁ h₂).trans (map_zero LQ).symm)).trans (map_zero LP).symm)
      have hi : HasFDerivAt (fun w : ℂ => ((w.re, w.im, p.2.2) : ℝ × ℝ × ℝ))
          (Complex.reCLM.prod (Complex.imCLM.prod 0)) (straightPoint p) :=
        Complex.reCLM.hasFDerivAt.prodMk (Complex.imCLM.hasFDerivAt.prodMk (hasFDerivAt_const _ _))
      have h₅ := ((show HasFDerivAt (V l) (fderiv ℝ (V l) p) ((straightPoint p).re,
        (straightPoint p).im, p.2.2) from hVd.hasFDerivAt).comp (straightPoint p) hi).fderiv
      rw [show (fun w : ℂ => V l (w.re, w.im, p.2.2)) = V l ∘ fun w : ℂ => (w.re, w.im, p.2.2)
        from rfl, h₅] at hplane
      have hv' : (Complex.reCLM.prod (Complex.imCLM.prod (0 : ℂ →L[ℝ] ℝ))) ⟨v.1, v.2.1⟩ = v :=
        Prod.ext rfl (Prod.ext rfl h₃.symm)
      have h₆ : (⟨v.1, v.2.1⟩ : ℂ) = 0 := hplane (by
        rw [map_zero, ContinuousLinearMap.comp_apply, hv', h₄])
      exact Prod.ext (congrArg Complex.re h₆) (Prod.ext (congrArg Complex.im h₆) h₃)
    have hi : Function.Injective (LG.comp (fderiv ℝ S' y)) := hGi.comp hinjS
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff _).2
      ⟨hi, LinearMap.surjective_of_injective hi⟩)).ne_zero
  set K := D₀.support
  have hKO : K ⊆ O' := by
    intro y hy
    rcases hpts y hy with ⟨p, hp', rfl⟩ | ⟨k, u, rfl⟩
    · exact ⟨mem_range_self _, show S' _ ∈ O from (hS'B p).symm ▸ (hV1 _ ⟨p, hp', rfl⟩).1⟩
    · obtain ⟨t, ht'⟩ : ∃ t, (m₀ - t) / (m₀ - t₀) = u :=
        ⟨m₀ - u * (m₀ - t₀), by field_simp; ring⟩
      have e : seamBox E₀ t₀ (((1 + k : ℕ) : ℝ), 0, t) =
          ((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
            (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, u) := by
        rw [hslotPlace k, ← ht']
        rfl
      refine ⟨⟨_, e⟩, show S' _ ∈ O from ?_⟩
      rw [← e, hS'B]
      show ((_, _, _) : ℝ × ℝ × ℝ) ∈ O
      exact (hVslot k _).1
  have hzero : ∀ y ∈ K, F 0 =ᶠ[𝓝 y] planeLift (P 1) := by
    intro y hy
    have hS't : Tendsto S' (𝓝 y) (𝓝 (S' y)) :=
      (hTm.continuous.continuousAt.comp (hS.contDiffAt (hR.mem_nhds (hKO hy).1)).continuousAt)
    have hw : Tendsto (fun y' => straightPoint (S' y')) (𝓝 y) (𝓝 (straightPoint (S' y))) :=
      (hsp.tendsto _).comp hS't
    have key : ∀ᶠ p in 𝓝 (S' y), Pf 1 (pagePlace n (V 0 p)) =
        P 1 (seamRead E₀ (straightPoint p)) := by
      rcases hpts y hy with ⟨p, hp', rfl⟩ | ⟨k, u, rfl⟩
      · rw [hS'B]
        filter_upwards [(hV1 _ (mem_image_of_mem _ hp')).2, (hsp.tendsto (Tm p)).eventually
          (hPK _ ⟨_, mem_image_of_mem _ hp', rfl⟩)] with p' h₁ h₂
        rw [h₁.1, h₂.2]
      · have e : straightPoint (S' ((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
            (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, u)) = ((1 + k : ℕ) : ℂ) := by
          exact seamRead_injective E₀
            ((hBS _ (hKO hy).1).1.trans ((Prod.mk.eta).trans (hslotPlace k)))
        set q := S' ((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
            (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, u)
        have eq' : q = (((1 + k : ℕ) : ℝ), (0 : ℝ), q.2.2) :=
          Prod.ext (by simpa [straightPoint] using congrArg Complex.re e)
            (Prod.ext (by simpa [straightPoint] using congrArg Complex.im e) rfl)
        have h₁ := (hVslot k q.2.2).2
        rw [← eq'] at h₁
        filter_upwards [h₁, (hsp.tendsto q).eventually (e.symm ▸ hPslot k)] with p' h₁ h₂
        rw [h₁ 0, h₂.2]
    filter_upwards [hS't.eventually key, hR.mem_nhds (hKO hy).1] with y' hy' hy''
    obtain ⟨hb, hb₃⟩ := hBS y' hy''
    simp only [F, planeLift, hy', hb, hb₃]
  refine (exists_levelMoved hθ (isCentred_fanBoundary _ _)
    (isCentred_fanBoundary _ _) D₁ hO' hF (fun l _ y hy => (hlev l y hy).trans (hlev 0 y hy).symm)
    (fun l _ => hinj l) (fun l _ => hdet l) (T := D₀.figure) D₀.isCompact_support hKO
    ⟨fun z hz => Diagram.fst_mem_support_of_mem_figure _ hz,
      fun q hq e => Diagram.apply_mem_support_of_mem_figure _ hq e⟩
    (hD₁.trans (Figure.map_congr
      (fun z hz => (hzero _ (Diagram.fst_mem_support_of_mem_figure _ hz)).symm) fun q hq e =>
        (hzero _ (Diagram.apply_mem_support_of_mem_figure _ hq e)).self_of_nhds.symm))
    ?_ ?_).elim fun D₂ hD => ?_
  · intro l _ y hy hy0
    refine ⟨hPf.mem 1 (right_mem_Icc.2 zero_le_one) _
      (pagePlace_mem_fanDomain ((hOV _ (hKO hy).2).2 l)), ?_⟩
    rw [hlev l y (hKO hy), ← hlev 0 y (hKO hy)]
    exact hy0.2
  · intro top _ _ e he e'
    have h3 : e.2.2 = level top :=
      (hlev 0 e (hKO he)).symm.trans (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e')
    obtain ⟨b, hb, eb⟩ := D₀.exists_pt_of_mem_support top he h3
    obtain ⟨y, rfl⟩ : b ∈ range fun y : RegionStrand g =>
        (seamPlace (g + 2) (regionEmb (show 1 + g ≤ g + 2 by omega) y), ((1 : ℝ), (0 : ℝ)),
          regionFactor X sl y) := by cases top <;> exact hb
    have hrest : straightPoint (S' e) = restPath (g + 2) (regionEmb h₀ y) := by
      refine seamRead_injective E₀ ((hBS e (hKO he).1).1.trans ?_)
      rw [seamRead_restPath, eb]
    have hlim : Tendsto S' (𝓝 e) (𝓝 (S' e)) :=
      hTm.continuous.continuousAt.comp (hS.contDiffAt (hR.mem_nhds (hKO he).1)).continuousAt
    have key : ∀ᶠ p in 𝓝 (S' e), ∀ l, V l p = V 0 p := by
      rcases y with x | k
      · rcases hpts e he with ⟨p, hp', rfl⟩ | ⟨k, u, rfl⟩
        · rw [hS'B] at hrest ⊢
          exact ((hV1 _ (mem_image_of_mem _ hp')).2).mono fun p' hp'' => hp''.2.2 ⟨x, hrest⟩
        · have e₂ : regionEmb h₀ (.inr k) = regionEmb h₀ (.inl x) :=
            seamPlace_injective _ (congrArg (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) eb)
          exact absurd (regionEmb_injective h₀ e₂) (by simp)
      · have hc : straightPoint (S' e) = ((1 + k : ℕ) : ℂ) := hrest.trans (by
          apply Complex.ext <;> simp [regionEmb, restPath, slots])
        have e₂ : S' e = (((1 + k : ℕ) : ℝ), (0 : ℝ), (S' e).2.2) :=
          Prod.ext (by simpa [straightPoint] using congrArg Complex.re hc)
            (Prod.ext (by simpa [straightPoint] using congrArg Complex.im hc) rfl)
        rw [e₂]
        exact ((hVslot k _).2).mono fun p hp l => by rw [hp l, hp 0]
    filter_upwards [hlim.eventually key] with x hx l _
    simp only [F, hx l]
  obtain ⟨hD₂, hval₂⟩ := hD
  -- the figure
  have hbox : ∀ p ∈ K', seamBox E₀ t₀ p ∈ O' := fun p hp =>
    ⟨mem_range_self _, show S' _ ∈ O from (hS'B p).symm ▸ (hV1 _ (mem_image_of_mem _ hp)).1⟩
  have hmove : ∀ p ∈ K', regionMove W t₀ m₀ t₂ m =ᶠ[𝓝 p] fun p' =>
      ((V 1 (Tm p')).re, (V 1 (Tm p')).im, m - (m₀ - p'.2.2) / (m₀ - t₀) * (m - t₂)) := by
    intro p hp
    filter_upwards [(hTm.continuous.tendsto p).eventually
      (hV1 _ (mem_image_of_mem _ hp)).2] with p' hp'
    simp only [regionMove, hp'.2.1, hTsp]
    rfl
  have hhex : ∀ p ∈ K', straightPoint (regionMove W t₀ m₀ t₂ m p) ∈ openHexagon n :=
      fun p hp => by
    rw [(hmove p hp).self_of_nhds]
    exact (hOV _ (hV1 _ (mem_image_of_mem _ hp)).1).2 1
  have hfirst : (F₀.map (seamBox E₀ t₀)).map (F 1) =
      (F₀.map (regionMove W t₀ m₀ t₂ m)).map (fanBox n Pf t₂ m) := by
    have hF1 : ∀ y ∈ O', DifferentiableAt ℝ (F 1) y := fun y hy =>
      ((hF.contDiffAt ((isOpen_univ.prod hO').mem_nhds ⟨mem_univ 1, hy⟩)).comp (f := fun y =>
        ((1 : ℝ), y)) y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hfan' : ∀ q : ℝ × ℝ × ℝ, straightPoint q ∈ openHexagon n →
        DifferentiableAt ℝ (fanBox n Pf t₂ m) q := fun q hq => by
      have h₁ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => Pf 1 (pagePlace n (straightPoint q))) q :=
        (hPf1 _ hq).comp q (Complex.equivRealProdCLM.symm.contDiff.comp
          (contDiff_fst.prodMk contDiff_snd.fst)).contDiffAt
      exact (h₁.fst.prodMk (h₁.snd.prodMk (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (m - q.2.2) / (m - t₂)) q by fun_prop))).differentiableAt (by simp)
    have hR' : ∀ p ∈ K', DifferentiableAt ℝ (regionMove W t₀ m₀ t₂ m) p := fun p hp => by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ (hmove p hp)
      have h₁ : ContDiffAt ℝ ∞ (fun p' => V 1 (Tm p')) p :=
        (hVs.contDiffAt ((isOpen_univ.prod hO).mem_nhds
          ⟨mem_univ 1, (hV1 _ (mem_image_of_mem _ hp)).1⟩)).comp (f := fun p' => ((1 : ℝ), Tm p'))
          p (contDiffAt_const.prodMk hTm.contDiffAt)
      exact ((Complex.reCLM.contDiff.contDiffAt.comp p h₁).prodMk
        ((Complex.imCLM.contDiff.contDiffAt.comp p h₁).prodMk (show ContDiffAt ℝ ∞
          (fun p' : ℝ × ℝ × ℝ => m - (m₀ - p'.2.2) / (m₀ - t₀) * (m - t₂)) p by fun_prop)))
        |>.differentiableAt (by simp)
    have heq : ∀ p ∈ K', F 1 ∘ seamBox E₀ t₀ =ᶠ[𝓝 p]
        fanBox n Pf t₂ m ∘ regionMove W t₀ m₀ t₂ m := fun p hp => by
      filter_upwards [hmove p hp] with p' hp'
      simp only [Function.comp_apply, F, hS'B, hp', fanBox, sub_sub_cancel]
      rw [mul_div_assoc, div_self hne', mul_one]
      rfl
    rw [map_map_of_differentiableAt F₀ fun z hz =>
        ⟨differentiable_seamBox E₀ t₀ _, hF1 _ (hbox _ (hF₀.1 z hz))⟩,
      map_map_of_differentiableAt F₀ fun z hz =>
        ⟨hR' _ (hF₀.1 z hz), hfan' _ (hhex _ (hF₀.1 z hz))⟩]
    exact Figure.map_congr (fun z hz => heq _ (hF₀.1 z hz))
      fun q hq e => (heq _ (hF₀.2 q hq e)).self_of_nhds
  have hsecond : (blockSlots sl).map (F 1) = fanSlots h sl := by
    rw [blockSlots, fanSlots, Figure.map_iSup]
    refine iSup_congr fun k => ?_
    obtain ⟨hkU, hkp, hk1, hk2⟩ := hPy (.inr k)
    set q := seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩) with hq
    have hmemK : ∀ u ∈ Icc (0 : ℝ) 1, (q.1, q.2, u) ∈ K := fun u hu => by
      refine (Diagram.mem_support_iff_figure _).2 (Or.inl ?_)
      rw [hD₀]
      have hz : ∃ z ∈ (blockSlots sl).1, z.1 = (q.1, q.2, u) := by
        simp only [blockSlots, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
        exact ⟨_, ⟨k, u, hu, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
      obtain ⟨z, hz, e⟩ := hz
      exact ⟨z, Or.inr hz, e⟩
    have hev : ∀ u ∈ Icc (0 : ℝ) 1, F 1 =ᶠ[𝓝 (q.1, q.2, u)] planeLift (P 1) := by
      intro u hu'
      have hy := hmemK u hu'
      have hS't : Tendsto S' (𝓝 (q.1, q.2, u)) (𝓝 (S' (q.1, q.2, u))) :=
        hTm.continuous.continuousAt.comp (hS.contDiffAt (hR.mem_nhds (hKO hy).1)).continuousAt
      have e : straightPoint (S' (q.1, q.2, u)) = ((1 + k : ℕ) : ℂ) :=
        seamRead_injective E₀ ((hBS _ (hKO hy).1).1.trans ((Prod.mk.eta).trans (hslotPlace k)))
      have eq' : S' (q.1, q.2, u) = (((1 + k : ℕ) : ℝ), (0 : ℝ), (S' (q.1, q.2, u)).2.2) :=
        Prod.ext (by simpa [straightPoint] using congrArg Complex.re e)
          (Prod.ext (by simpa [straightPoint] using congrArg Complex.im e) rfl)
      have h₁ := (hVslot k (S' (q.1, q.2, u)).2.2).2
      rw [← eq'] at h₁
      filter_upwards [hS't.eventually h₁, ((hsp.tendsto _).comp hS't).eventually
        (e.symm ▸ hPslot k), hR.mem_nhds (hKO hy).1] with y' h₁ h₂ hy''
      obtain ⟨hb, hb₃⟩ := hBS y' hy''
      have h₂' := h₂.2
      simp only [Function.comp_apply, hb] at h₂'
      simp only [F, planeLift, h₁ 1, hb₃, h₂']
    have hd := (hP.contDiffAt 1 hkU).differentiableAt (by simp)
    refine map_curveFigureOn_eqOn zero_lt_one (by fun_prop) (by fun_prop)
      (fun u hu' => ?_) (fun u hu' => ?_) (fun u hu' => ?_) _ _
    · exact ((hF.contDiffAt ((isOpen_univ.prod hO').mem_nhds
        ⟨mem_univ 1, hKO (hmemK u hu')⟩)).comp (f := fun y => ((1 : ℝ), y)) _
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    · simp only [Function.comp_apply, (hev u hu').self_of_nhds, planeLift, Prod.mk.eta]
      rw [show P 1 q = _ from hk1]
    · refine ⟨(fderiv ℝ (P 1) q (1, 0)).1, hkp 1, 0, ?_⟩
      have hpl : HasFDerivAt (planeLift (P 1))
          ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ (P 1) q).comp
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))).prod
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ (P 1) q).comp
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
          (q.1, q.2, u) := by
        have h₁ := (show HasFDerivAt (P 1) (fderiv ℝ (P 1) q) (q.1, q.2) from hd.hasFDerivAt).comp
          (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) (q.1, q.2, u)
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
        exact h₁.fst.prodMk (h₁.snd.prodMk hasFDerivAt_snd.snd)
      rw [(hev u hu').fderiv_eq, hpl.fderiv, zero_smul, add_zero]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul,
        mul_one, mul_zero]
      rw [show (fderiv ℝ (P 1) q (1, 0)).2 = 0 from hk2]
  refine ⟨D₂, ?_, (hF₀.map _).mono (image_subset_iff.2 hhex), fun p hp' => ?_, fun e₁ => ?_⟩
  · rw [hD₂, hD₀, Figure.map_sup, hfirst, hsecond]
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ K, F 1 y = p := by
      rw [Diagram.mem_support_iff_figure, hD₂] at hp'
      rcases hp' with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩
      · exact ⟨_, Diagram.fst_mem_support_of_mem_figure _ hz, rfl⟩
      · exact ⟨_, Diagram.apply_mem_support_of_mem_figure _ hw q, rfl⟩
    have hz := (hOV _ (hKO hy).2).2 1
    refine ⟨⟨_, hz, rfl⟩, ?_⟩
    obtain ⟨u, hu₁, hu₂⟩ := hnear _ hz
    show (Pf 1 (pagePlace n (V 1 (S' y)))).2 ∈ fanStrip n a g
    rw [hu₁]
    obtain ⟨l₁, l₂⟩ := abs_le.1 hu₂
    suffices hA : fanAcross n (V 1 (S' y)) ∈
        Ioo ((a : ℝ) - 1 + 1 / 100) ((a : ℝ) + g - 1 / 100) from
      ⟨strictMono_fanHeight (by linarith [hA.1]), strictMono_fanHeight (by linarith [hA.2])⟩
    rcases hpts y hy with ⟨p, hp'', rfl⟩ | ⟨k, v, rfl⟩
    · rw [hS'B] at hz ⊢
      exact fanAcross_mem_strip ha hn (hVset _ (mem_image_of_mem _ hp'')) hz
    · set y := (((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
        (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, v) : ℝ × ℝ × ℝ)
      have e : straightPoint (S' y) = ((1 + k : ℕ) : ℂ) :=
        seamRead_injective E₀ ((hBS _ (hKO hy).1).1.trans ((Prod.mk.eta).trans (hslotPlace k)))
      have eq' : S' y = (((1 + k : ℕ) : ℝ), (0 : ℝ), (S' y).2.2) :=
        Prod.ext (by simpa [straightPoint] using congrArg Complex.re e)
          (Prod.ext (by simpa [straightPoint] using congrArg Complex.im e) rfl)
      have hv : V 1 (S' y) = restPath n (regionEmb h (.inr k)) := by
        have h₁ := (hVslot k (S' y).2.2).2.self_of_nhds 1
        rw [← eq'] at h₁
        rw [h₁, e]
        apply Complex.ext <;> simp [regionEmb, restPath, slots]
        ring
      rw [hv]
      obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_fanAcross_restPath_le (regionEmb h (.inr k)))
      have hs : segPlace n (regionEmb h (.inr k)) = ((a + k : ℕ) : ℝ) := rfl
      have : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [hs] at b₁ b₂
      push_cast at b₁ b₂
      constructor <;> linarith
  · have e₁' : (fanBoundary (pageFactor X slN) (regionEmb h)).colWord.map signedObj =
        (regionOrder g).map (labelLetter (regionFactor X sl)) := by
      have hm := map_regionOrder X sl (zero_add g).le
      simp only [zero_add, Fin.eta] at hm
      rw [e₁, ← hm, List.map_map]
      rfl
    have hv := hval e₁'
    rw [← hval₂] at hv
    have fin : ∀ {Z a a₁ b : C} (i : Z ≅ a) (j : Z ≅ a₁) (p : a = a₁) (f : Z ⟶ Z)
        (L : b ⟶ a) [IsIso L] (v : b ⟶ b), j.hom = i.hom ≫ eqToHom p →
        v ≫ L = L ≫ i.inv ≫ f ≫ i.hom →
        j.inv ≫ f ≫ j.hom = eqToHom p.symm ≫ inv L ≫ v ≫ L ≫ eqToHom p := by
      intro Z a a₁ b i j p f L _ v hj h
      subst p
      obtain rfl : j = i := Iso.ext (by simpa using hj)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, IsIso.eq_inv_comp]
      exact h.symm
    rw [regionValue]
    refine fin _ _ (regionObj_eq X sl) _ _ _ ?_ hv
    simp [signedIso]

end FieldTheoryResults.Orbifold

end
