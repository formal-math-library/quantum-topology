import Canon.Bridge.Proofs.Skein.Ribbon.CouponFigure
import Canon.Bridge.Proofs.Skein.Ribbon.CouponShift
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective

/-!
# Slices with coupons show their figures

A straight slice with a coupon whose legs end at ports at equal distances is moved, by shifts of the
middle square, to one that shows the figure of the coupon between any rows with the same ends, with
strands beside it. The colour of the figure's coupon is that of the graph's.

## Main results

* `RibbonSkein.OtherBridge.exists_showsFigure_coupon`.
-/

noncomputable section

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour CouponLabel ManifoldOrientation
  SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint IsPositiveEmbedding columnBox)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)
open RibbonDiagramB (ends)
open RibbonDiagramB.OtherBridge (nest)
open RibbonGraphB (level unitSquare shear)

universe u v w

/-- The middle square in the coordinates of the slab. -/
theorem slabChart_middle (a b w t : ℝ) :
    slabChart a b (1 / 2, 1 / 2 + 1 / 4 * w, 1 / 2 + t / 4) = squareChart a b (w, t) := by
  ext j
  fin_cases j <;> simp [slabChart, squareChart] <;> ring

/-- The coupon of the middle square. -/
theorem slabChart_middlePlaque (a b : ℝ) (q : ℝ × ℝ) :
    slabChart a b (middlePlaque q) = squareChart a b (couponPoint q) := by
  rw [← slabChart_middle]
  simp only [middlePlaque, couponPoint]
  congr 3
  ring

/-- Where a point of the slab is in the middle square. -/
theorem of_slabChart_mem_squareBox {a b : ℝ} (hab : a < b) {p : ℝ × ℝ × ℝ}
    (h : slabChart a b p ∈ squareBox a b) :
    p.2.1 ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧ p.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨-, ⟨h0, h1⟩, h2, h3⟩ := h
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have e : squareCoords a b (slabChart a b p) = (2 * (2 * p.2.1 - 1), 4 * p.2.2 - 2) := by
    simp [squareCoords, slabChart]
    field_simp
  simp only [e, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h1 h2 h3
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- **A straight slice with a coupon shows the figure** of a coupon between rows with these ends,
after a move inside the column, when its legs end at ports at equal distances. -/
theorem exists_showsFigure_coupon [T2Space M] (hab : a < b) (hφ : IsPositiveEmbedding o φ)
    (l r : List (TangleEnd V)) {X Y : FreeMonoidalCategory (V × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) (box : CouponColour V (ends X) (ends Y))
    (harrow : labelArrow (⟨ends X, ends Y, box⟩ : CouponLabel V (CouponColour V)) =
      Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv))
    (σ : nest (l ++ (ends X ++ r)) ⟶ (nest l).tensor (X.tensor (nest r)))
    (τ : (nest l).tensor (Y.tensor (nest r)) ⟶ nest (l ++ (ends Y ++ r)))
    (hT : IsStraightSlice φ T ⟨l, .coupon box, r⟩ a b)
    (hcol : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) :
    let x : SlicedTangle.Slice V (CouponColour V) := ⟨l, .coupon box, r⟩
    let c₀ := legCurves l.length (rowPorts X Y) fun top => evenPort (rowLines X Y top).length
    let J := fun p : Σ top, Fin (rowLines X Y top).length => legInterval p.1
    let K : Set ((Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) ×
        CouponLabel V (CouponColour V)) :=
      {((fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)),
        (⟨ends X, ends Y, box⟩ : CouponLabel V (CouponColour V)))}
    (slabPicture φ T a b).ribbonSet = (arcPicture (fun i => slabChart a b ∘ sliceCurves x c₀ i)
      (sliceParams x J) (sliceSigns x (legSigns (rowLines X Y)))
      (sliceColours x (legColours (rowLines X Y))) K).ribbonSet →
    (slabPicture φ T a b).coupons = K →
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
      ShowsFigure φ a b T' (couponExpression l r X Y f σ τ).figure := by
  intro x c₀ J K hset hcoupons
  set y := rowPorts X Y
  set u : ∀ top, Fin (rowLines X Y top).length → ℝ :=
    fun top => evenPort (rowLines X Y top).length
  have hy : IsPorts y := isPorts_rowPorts X Y
  have hu : IsPorts u := isPorts_evenPort _
  obtain ⟨g, G, hg, hg01, hgpos, hG, hGq, hGport⟩ := exists_baseShift hu hy
  choose hGv k hk hGd using hGport
  obtain ⟨F, hF, hFt, hFport⟩ := exists_legShift hy hu hy k hk
  have hM : IsMiddle x a b c₀ J (legSigns (rowLines X Y)) (legColours (rowLines X Y)) K :=
    isMiddle_legs (e := rowLines X Y) hab hy l r box
  obtain ⟨hshow, hset', hdet⟩ := (hM.isSliceTarget hab).showsArcs hφ hT hset
  set γ₀ := fun i => slabChart a b ∘ sliceCurves x c₀ i
  set γ₁ := fun i => slabChart a b ∘ sliceCurves x (legCurves l.length y y) i
  set P := sliceParams x J
  have hstrand : ∀ {q}, q ∈ strandSet φ T → q ∈ columnBox a b → ∃ i, ∃ t ∈ P i, γ₀ i t = q := by
    intro q hq hb
    have hmem : q ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbonSet := by
      rw [restrict_ribbonSet, ribbonSet_spacePicture hφ]
      exact ⟨hq, hb⟩
    rw [hset'] at hmem
    exact mem_iUnion.1 hmem
  have hleg : ∀ (top : Bool) (i : Fin (rowLines X Y top).length) (z : ℝ),
      z ∈ Icc (1 / 2 : ℝ) (3 / 4) → z ∈ legInterval top → ∀ v : ℝ,
      4 * z - 2 ∈ legTimes top ∧ slabChart a b (1 / 2, legY (l.length + i) top (y top i) v z, z) =
        squareChart a b (portPath top (y top i) v (4 * z - 2), 4 * z - 2) := by
    intro top i z hz hzJ v
    refine ⟨?_, ?_⟩
    · cases top <;> simp only [legInterval, legTimes, mem_Icc] at hzJ ⊢ <;>
        constructor <;> linarith [hz.1, hz.2, hzJ.1, hzJ.2]
    · rw [← slabChart_middle, legY_of_mem _ _ _ _ hz]
      congr 3
      ring
  have hin : ∀ i, ∀ t ∈ P i, γ₀ i t ∈ squareBox a b → ∃ p : Σ top, Fin (rowLines X Y top).length,
      i = Sum.inl (Sum.inr p) ∧ t ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
    intro i t ht hb
    obtain ⟨hY, hZ⟩ := of_slabChart_mem_squareBox hab hb
    rcases i with (i | p) | i
    · simp only [sliceCurves, Sum.elim_inl, sideCurve, graphCurve] at hY hZ
      rw [sideY, wrapPath_of_mem hZ] at hY
      linarith [hY.1, (rowPos_mem i).2]
    · exact ⟨p, rfl, hZ⟩
    · simp only [sliceCurves, Sum.elim_inr, sideCurve, graphCurve] at hY hZ
      rw [sideY, wrapPath_of_mem hZ] at hY
      linarith [hY.2, (rowPos_mem i).1]
  have hS : strandSet φ T ∩ squareBox a b ⊆ squareChart a b '' legPoints y u := by
    rintro q ⟨hq, hb⟩
    obtain ⟨i, t, ht, rfl⟩ := hstrand hq (squareBox_subset hab hb)
    obtain ⟨⟨top, j⟩, rfl, hz⟩ := hin i t ht hb
    obtain ⟨h1, h2⟩ := hleg top j t hz ht (u top j)
    exact ⟨_, ⟨top, j, h1, rfl⟩, h2.symm⟩
  have hcpn : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ squareBox a b, T.1.coupon c p = φ q →
      T.1.label c = (⟨ends X, ends Y, box⟩ : CouponLabel V (CouponColour V)) ∧
        q = squareChart a b (couponPoint p) := by
    intro c p hp q hq he
    have hcol' : ∀ p' : Icc (0 : ℝ × ℝ) 1, ∃ q' ∈ columnBox a b, φ q' = T.1.coupon c p' := fun p' =>
      hcol c ⟨p, hp, he ▸ mem_image_of_mem φ (squareBox_subset hab hq)⟩ p' p'.2
    choose c' hc'C hc' using hcol'
    have hmem : (c', T.1.label c) ∈ (slabPicture φ T a b).coupons :=
      ⟨⟨c, Prod.ext (funext fun p' => (hc' p').symm) rfl⟩, ⟨p, hp⟩, hc'C _⟩
    rw [hcoupons] at hmem
    obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_singleton_iff.1 hmem)
    refine ⟨h2, hφ.1.injective ?_⟩
    rw [← he, ← hc' ⟨p, hp⟩, h1]
    exact congrArg φ (slabChart_middlePlaque a b p)
  have hW : couponSet φ T ∩ squareBox a b ⊆ squareChart a b '' couponSquare := by
    rintro q ⟨hq, hb⟩
    obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hq
    refine ⟨couponPoint p, ?_, (hcpn c p hp q hb he).2.symm⟩
    rw [couponSquare_eq]
    exact mem_image_of_mem _ ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
  have hports : ∀ top i,
      F (couponPoint (u top i, level top)) = G (couponPoint (u top i, level top)) ∧
      fderiv ℝ F (couponPoint (u top i, level top)) =
        fderiv ℝ G (couponPoint (u top i, level top)) := fun top i =>
    ⟨(hFport top i).1.trans (hGv top i).symm, (hFport top i).2.trans (hGd top i).symm⟩
  obtain ⟨T', hmove, hpic⟩ := exists_isMovedIn_shift hφ hab hF hG hS hW hcol
    (fun s hs z hz z' hz' he => by
      obtain ⟨top, i, ht, hz1⟩ := hz
      have ht' : z.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
        rw [show z.2 = z'.2 from
          (congrArg Prod.snd he : (shiftPoint F s z).2 = (shiftPoint G s z').2)]
        exact hz'.2
      have hzp : z = couponPoint (u top i, level top) := by
        have e : z.2 = 1 / 3 + level top / 3 := by
          cases top <;> simp [legTimes, level] at ht ⊢ <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
        rw [← portPath_port top (y top i), ← e, ← hz1]
      subst hzp
      refine hG.injOn s hs ?_ hz' ?_
      · rw [couponSquare_eq]
        exact mem_image_of_mem _ ⟨Ioo_subset_Icc_self ((hu top).2 i), by
          cases top <;> norm_num [level]⟩
      · rwa [shiftPoint, ← (hports top i).1])
    (fun c p z hz he => by
      obtain ⟨hl, hzq⟩ :=
        hcpn c _ (CouponLabel.portPoint_mem _ p) _ (squareChart_mem hab hz) he.symm
      obtain rfl := squareChart_injective hab hzq
      revert p
      rw [hl]
      rintro (j | j) - - -
      · have := hports false j
        simpa [CouponLabel.portPoint, u, evenPort, level, rowLines] using this
      · have := hports true j
        simpa [CouponLabel.portPoint, u, evenPort, level, rowLines] using this)
  have hmap : ∀ i, EqOn (planeShift a b F 1 ∘ γ₀ i) (γ₁ i) (P i) := by
    intro i t ht
    by_cases hb : γ₀ i t ∈ squareBox a b
    · obtain ⟨⟨top, j⟩, rfl, hz⟩ := hin i t ht hb
      obtain ⟨h1, h2⟩ := hleg top j t hz ht (u top j)
      show planeShift a b F 1
        (slabChart a b (1 / 2, legY (l.length + j) top (y top j) (u top j) t, t)) = _
      rw [h2, planeShift_squareChart hab, ← shiftPoint, hFt 1 top j _ h1]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact (hleg top j t hz ht (y top j)).2.symm
    · rw [Function.comp_apply, planeShift_of_notMem hF.eq_zero 1 hb]
      rcases i with (i | ⟨top, j⟩) | i
      · rfl
      · have hT' : t ∈ legInterval top := ht
        show slabChart a b (1 / 2, legY (l.length + j) top (y top j) (u top j) t, t) =
          slabChart a b (1 / 2, legY (l.length + j) top (y top j) (y top j) t, t)
        congr 3
        rcases le_or_gt t (1 / 2) with h | h
        · cases top
          · rw [legY, wrapPath_of_le (isFlatPath_legMiddle ..) h, legY,
              wrapPath_of_le (isFlatPath_legMiddle ..) h]
            simp only [portPath, portStep_false.1 (show (0 : ℝ) ≤ 1 / 9 by norm_num), zero_mul]
          · linarith [hT'.1]
        rcases le_or_gt (3 / 4) t with h' | h'
        · cases top
          · linarith [hT'.2]
          · rw [legY, wrapPath_of_ge (isFlatPath_legMiddle ..) h', legY,
              wrapPath_of_ge (isFlatPath_legMiddle ..) h']
            simp only [portPath, portStep_true.1 (show (8 / 9 : ℝ) ≤ 1 by norm_num), zero_mul]
        · refine absurd ?_ hb
          obtain ⟨h1, h2⟩ := hleg top j t ⟨h.le, h'.le⟩ hT' (u top j)
          show slabChart a b (1 / 2, legY (l.length + j) top (y top j) (u top j) t, t) ∈ _
          rw [h2]
          have := portPath_mem top ((hy top).2 j) ((hu top).2 j) (4 * t - 2)
          exact squareChart_mem hab ⟨⟨this.1.le, (legTimes_subset top h1).1⟩, this.2.le,
            (legTimes_subset top h1).2⟩
      · rfl
  have hcd : ∀ i, Differentiable ℝ (sliceCurves x (legCurves l.length y y) i) := by
    rintro ((i | p) | i)
    exacts [(contDiff_sideCurve ..).differentiable (by simp),
      (contDiff_legCurves _ _).differentiable (by simp),
      (contDiff_sideCurve ..).differentiable (by simp)]
  have harc : IsArcFamily γ₀ P (sliceSigns x (legSigns (rowLines X Y))) :=
    (hM.isSliceTarget hab).arcs
  have hribbons : ((spacePicture φ T').restrict (columnBox a b)).ribbons =
      movePoint (planeShift a b F 1) '' ((spacePicture φ T).restrict (columnBox a b)).ribbons :=
    congrArg Prod.fst hpic
  have hset'' : ((spacePicture φ T').restrict (columnBox a b)).ribbonSet = ⋃ i, γ₁ i '' P i := by
    rw [RibbonPicture.ribbonSet, hribbons, image_image]
    show (fun d : RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
      planeShift a b F 1 d.framed.proj) '' _ = _
    rw [← image_image (planeShift a b F 1)
      (fun d : RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => d.framed.proj)]
    show planeShift a b F 1 '' ((spacePicture φ T).restrict (columnBox a b)).ribbonSet = _
    rw [hset', image_iUnion]
    exact iUnion_congr fun i => (image_comp ..).symm.trans (hmap i).image_eq
  have hdir : ∀ d ∈ (spacePicture φ T).ribbons, d.direction.proj = d.framed.proj := fun d hd =>
    hφ.1.injective (RibbonPicture.direction_proj T.1 _ hd)
  have hshow' : ShowsArcs φ T' γ₁ P (sliceSigns x (legSigns (rowLines X Y)))
      (sliceColours x (legColours (rowLines X Y))) := by
    intro d hd i t ht he
    have hdC : d ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbons := by
      refine ⟨hd, ?_⟩
      have : γ₁ i t ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbonSet :=
        hset''.symm ▸ mem_iUnion.2 ⟨i, t, ht, rfl⟩
      rw [restrict_ribbonSet] at this
      exact he ▸ this.2
    rw [hribbons] at hdC
    obtain ⟨d₀, hd₀, rfl⟩ := hdC
    have hγ₀ : γ₀ i t ∈ strandSet φ T := by
      have : γ₀ i t ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbonSet :=
        hset'.symm ▸ mem_iUnion.2 ⟨i, t, ht, rfl⟩
      rw [restrict_ribbonSet, ribbonSet_spacePicture hφ] at this
      exact this.1
    have hq : d₀.framed.proj = γ₀ i t := by
      refine hF.injOn_planeShift hab hS (right_mem_Icc.2 zero_le_one) ?_ hγ₀
        (he.trans (hmap i ht).symm)
      rw [← ribbonSet_spacePicture hφ]
      exact mem_image_of_mem _ hd₀.1
    obtain ⟨hcolour, w, hw, hdw⟩ := hshow d₀ hd₀.1 i t ht hq
    refine ⟨hcolour, w, hw, ?_⟩
    obtain ⟨lo, hi, hlh, hJ⟩ := harc.interval i
    have hsmooth : Differentiable ℝ (planeShift a b F 1) :=
      ((contDiff_planeShift hF.contDiff).comp
        (contDiff_const.prodMk contDiff_id :
          ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ((1 : ℝ), q))).differentiable
        (by simp)
    have hd1 : HasDerivWithinAt (γ₁ i) (fderiv ℝ (planeShift a b F 1) (γ₀ i t) (deriv (γ₀ i) t))
        (P i) t :=
      (((hsmooth _).hasFDerivAt.comp_hasDerivAt t
        (((harc.contDiff i).differentiable (by simp) t).hasDerivAt)).hasDerivWithinAt).congr
        (fun s hs => (hmap i hs).symm) (hmap i ht).symm
    have hU : UniqueDiffWithinAt ℝ (P i) t := hJ ▸ (uniqueDiffOn_Icc hlh) t (hJ ▸ ht)
    have hd2 : DifferentiableAt ℝ (γ₁ i) t :=
      (contDiff_slabChart.differentiable (by simp) _).comp t (hcd i t)
    rw [hU.eq_deriv _ hd2.hasDerivAt.hasDerivWithinAt hd1, ← map_smul, ← hdw]
    show (mfderiv (𝓡 3) (𝓡 3) (planeShift a b F 1) d₀.direction.proj d₀.direction.2 :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [mfderiv_eq_fderiv, hdir d₀ hd₀.1, hq]
    rfl
  have hdet' : ∀ d ∈ ((spacePicture φ T').restrict (columnBox a b)).ribbons, 0 < planeDet d := by
    intro d hd
    rw [hribbons] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    by_cases hb : d₀.framed.proj ∈ squareBox a b
    · obtain ⟨z, hz, hzq⟩ := hS ⟨ribbonSet_spacePicture hφ ▸ mem_image_of_mem _ hd₀.1, hb⟩
      rw [planeDet_movePoint (hdir d₀ hd₀.1) (a := 1 + fderiv ℝ F z (1, 0))
        (b := 2 / (b - a) * fderiv ℝ F z (0, 1)) (c := 1) (e := 0) fun v => ?_]
      · simpa using mul_pos (by simpa using hF.pos 1 (right_mem_Icc.2 zero_le_one) z hz)
          (hdet d₀ hd₀)
      · rw [← hzq, fderiv_planeShift hab hF.contDiff,
          show (2 * v 0, 4 * v 1 / (b - a)) = (2 * v 0) • ((1 : ℝ), (0 : ℝ)) +
            (4 * v 1 / (b - a)) • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul]
        constructor <;> simp
        ring
    · rw [planeDet_movePoint (hdir d₀ hd₀.1) (a := 1) (b := 0) (c := 1) (e := 0) fun v => by
        rw [fderiv_planeShift_of_notMem hF.eq_zero 1 hb]; simp]
      simpa using hdet d₀ hd₀
  obtain ⟨hcores, hframed, hfig⟩ := figureCores_couponExpression l r X Y f σ τ box
  have hsame : RibbonGraphB.IsSameCoupon (fun q : unitSquare => slabChart a b (middlePlaque q))
      ((planeShift a b G 1 ∘ fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)) ∘
        squarePoint) := by
    have e : ((planeShift a b G 1 ∘ fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)) ∘
        squarePoint) = fun q : unitSquare => slabChart a b (middlePlaque (shear g q)) := by
      funext q
      simp only [Function.comp_apply, squarePoint, slabChart_middlePlaque]
      rw [planeShift_squareChart hab, ← shiftPoint, hGq q q.2]
    rw [e]
    exact RibbonGraphB.Diagram.isSameCoupon_shear hg hg01 hgpos fun q =>
      slabChart a b (middlePlaque q)
  have hcoupons' : ((spacePicture φ T').restrict (columnBox a b)).coupons =
      {((planeShift a b G 1 ∘ fun q : Icc (0 : ℝ × ℝ) 1 => slabChart a b (middlePlaque q)),
        (⟨ends X, ends Y, box⟩ : CouponLabel V (CouponColour V)))} := by
    rw [show ((spacePicture φ T').restrict (columnBox a b)).coupons = _ from congrArg Prod.snd hpic,
      show ((spacePicture φ T).restrict (columnBox a b)).coupons = K from hcoupons, image_singleton]
  refine ⟨T', hmove, showsFigure_of_showsArcs hcd hcores hset'' hshow' ?_ ?_ ?_⟩
  · rintro d hd z hz - ⟨s, -, hs⟩
    obtain ⟨c, hc, v, hv⟩ := hframed z hz
    exact det_pos_of_planeDet (hdet' d hd) hc hv hs
  · intro e he
    rw [hcoupons', mem_singleton_iff] at he
    subst he
    exact ⟨_, hfig.symm.subset rfl, harrow.symm, hsame⟩
  · intro w hw
    rw [hfig, mem_singleton_iff] at hw
    subst hw
    exact ⟨_, hcoupons'.symm.subset rfl, harrow.symm, hsame⟩

end RibbonSkein.OtherBridge
