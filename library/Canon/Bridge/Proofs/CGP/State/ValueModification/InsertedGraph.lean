/-
The ribbon graph of a graph with two coupons in the box.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertPicture
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.DrawnNormal
import Canon.Bridge.Proofs.Skein.Ribbon.PictureNormals

/-!
# The ribbon graph of a modification

A closed graph that covers in the box what the two coupons draw, and off the box what a drawn
ribbon graph with one vertical ribbon in the cube covers, is pictured by a ribbon graph that is
the bigon in the cube and the first ribbon graph off it: its normals are the first vector of the
cube inside and those of the first graph outside.

## Main results

* `CGP.ModelBox.exists_inserted`: the modified ribbon graph.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge (SpaceChart IsPictureOf IsUprightIn frame3 labelArrow curve_mem_image)
open RibbonGraphB (det3 unitSquare IsSameCoupon)
open Canon (ClosedEmbeddedRibbonGraph CouponColour CouponLabel IsPositiveFrame differential)

universe v u

noncomputable section

namespace CGP.ModelBox

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A leg that comes near the bottom or the top of the cube is the one on the axis there. -/
private theorem eq_or_eq_of_height {i : Fin 6} {z : ℝ}
    (hz : z ∈ Icc (legBase i) (legBase i + 1 / 3)) (h : z / 2 ∉ Icc (1 / 3 : ℝ) (2 / 3)) :
    i = 0 ∨ i = 5 := by
  obtain ⟨h1, h2⟩ := hz
  fin_cases i <;> simp only [legBase] at h1 h2 <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact absurd ⟨by simp at h1; linarith, by simp at h2; linarith⟩ h

/-- The squares of the bigon lie in the cube. -/
private theorem squeeze_square_mem (top : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    RibbonGraphB.squeeze top (RibbonDiagramB.square q) ∈ cube := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  rw [cube_eq]
  cases top <;>
    (simp only [RibbonGraphB.squeeze, RibbonDiagramB.square, RibbonGraphB.level, mem_prod, mem_Icc,
      Bool.false_eq_true, if_false, if_true]
     refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {hH : o.Preserves o H} (ψ : SpaceChart o) {ε : ℝ} (hε : 0 < ε) (hmem : ∀ p, map ε p ∈ ψ.nhd)
  {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P) {T : RibbonGraphB.InManifold C o}
  {S₁ S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}

/-- **The ribbon graph of a modification.** -/
theorem exists_inserted (P₀ : RibbonGraphB.InManifold.Drawing C o) (hP₀ : P₀.graph = T)
    (hcube : cube ⊆ ψ.nhd) (hid : ∀ x, x ∉ ψ.chart '' cube → H x = x)
    (hT : RibbonGraphB.ManifoldFigure.part T.figure (ψ.chart '' cube) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure)
    (hS₁ : IsPictureOf S₁ (T.mapDiffeomorph H hH)) {a b : CouponLabel C (CouponColour C)}
    (ha : labelArrow a = Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫
      f ≫ (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).inv))
    (hb : labelArrow b = Arrow.mk ((RibbonDiagramB.rowIso
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))).hom ≫
        g ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).inv))
    (hin : S.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox) =
      Canon.placeStrand (spaceMap (boxChart ψ hε hmem)) ''
        {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
          q = (![P, V, W, V, W, P] i, legPoint (legSide i) z,
            Canon.directionOf (legVelocity (legSide i) z))})
    (hout : S.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox)ᶜ =
      S₁.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox)ᶜ)
    (hcoup : S.1.couponsAlong id = S₁.1.couponsAlong id ∪
      {(a, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          spaceMap (boxChart ψ hε hmem) (Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ))),
       (b, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          spaceMap (boxChart ψ hε hmem) (Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ)))}) :
    ∃ T' : RibbonGraphB.InManifold C o, IsPictureOf S T' ∧
      RibbonGraphB.ManifoldFigure.part T'.figure (ψ.chart '' cube) =
        RibbonGraphB.Figure.image (𝓡 3) ψ.chart (RibbonDiagramB.bigon f g).figure ∧
      RibbonGraphB.ManifoldFigure.part T.figure (ψ.chart '' cube)ᶜ =
        RibbonGraphB.ManifoldFigure.part T'.figure (ψ.chart '' cube)ᶜ := by
  classical
  set φ := spaceMap (boxChart ψ hε hmem)
  have hB : φ '' Canon.ColouredTriple.modificationBox = ψ.chart '' cube := image_boxMap ψ hε hmem
  rw [hB] at hin hout
  set B := ψ.chart '' cube with hBdef
  have hcc : IsCompact cube := cube_eq ▸ isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hBc : IsClosed B :=
    (hcc.image_of_continuousOn (ψ.contMDiffOn.continuousOn.mono hcube)).isClosed
  set mid := ψ.chart '' (cube ∩ {p | p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)})
  have hmidc : IsClosed mid :=
    ((hcc.inter_right (isClosed_Icc.preimage (by fun_prop))).image_of_continuousOn
      (ψ.contMDiffOn.continuousOn.mono (inter_subset_left.trans hcube))).isClosed
  have hnhd : ∀ (i : Fin 6) (z : ℝ), z ∈ Icc (0 : ℝ) 2 →
      ((1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2) : ℝ × ℝ × ℝ) ∈ ψ.nhd :=
    fun i z hz => map_leg hε (legSide_eq i) hz ▸ hmem _
  have hid' : ∀ (x : M) (v : E3), (differential (𝓡 3) (𝓡 3) id x v : E3) = v := fun x v => by
    rw [differential, mfderiv_id]
    rfl
  have : Nonempty M := ⟨ψ.chart 0⟩
  obtain ⟨χ, hχ⟩ := RibbonSkein.OtherBridge.exists_isUprightIn o S
  obtain ⟨χ₁, hχ₁⟩ := RibbonSkein.OtherBridge.exists_isUprightIn o S₁
  obtain ⟨L₁⟩ := RibbonSkein.OtherBridge.exists_lift hχ₁.subset_image
  -- off the box: the normals of the first graph
  have hoffT : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∉ B → ∃ n : E3,
      (⟨S.1.curve e t, S.1.velocity e t, n, S.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
    intro e t ht hx
    obtain ⟨e₁, t₁, ht₁, -, hq⟩ := hout.subset ⟨e, t, ht, hx, rfl⟩
    have hc : S.1.curve e t = S₁.1.curve e₁ t₁ := (congrArg (fun q => q.2.1.proj) hq :)
    obtain ⟨ρ, hρ, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq)
    rw [hid', hid'] at hvel
    obtain ⟨n, hn⟩ := hS₁.strand_mem e₁ t₁ ht₁ ρ hρ
    refine ⟨n, (mem_strands_mapDiffeomorph_iff (hH := hH) T hBc hid hx _).1 (Eq.mp ?_ hn)⟩
    refine congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
      z ∈ (T.mapDiffeomorph H hH).strands) ?_
    exact RibbonGraphB.sigma_tangent_ext hc.symm
      (Prod.ext hvel.symm (Prod.ext rfl (congrArg Prod.fst hq :).symm))
  have hframeT : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∉ B → ∀ n : E3,
      (⟨S.1.curve e t, S.1.velocity e t, n, S.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands →
      IsPositiveFrame (o.toFun (S.1.curve e t))
        (frame3 (x := S.1.curve e t) (S.1.velocity e t) (S.1.band e t).2 n) := by
    intro e t ht hx n hn
    obtain ⟨e₁, t₁, ht₁, -, hq⟩ := hout.subset ⟨e, t, ht, hx, rfl⟩
    have hc : S.1.curve e t = S₁.1.curve e₁ t₁ := (congrArg (fun q => q.2.1.proj) hq :)
    have hband : ((S.1.band e t).2 : E3) = (S₁.1.band e₁ t₁).2 :=
      ((hid' _ _).symm.trans
        (congrArg (fun q : C × TangentBundle (𝓡 3) M × Set E3 => (q.2.1.2 : E3)) hq :)).trans
          (hid' _ _)
    obtain ⟨e₂, t₂, ht₂, r, -, hc₂, -, -, hpos⟩ :=
      hS₁.exists_strand _ ((mem_strands_mapDiffeomorph_iff T hBc hid hx _).2 hn)
    obtain ⟨-, hb₂, -⟩ := L₁.eq_of_curve_eq ht₂ ht₁ (hc₂.symm.trans hc)
    exact Eq.mp (congrArg (fun v : E3 => IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) v n))
      ((congrArg (fun q : TangentBundle (𝓡 3) M => (q.2 : E3)) hb₂).trans hband.symm)) hpos
  -- in the box: the six legs
  have hbox : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ B → ∃ (i : Fin 6) (z : ℝ),
      z ∈ Icc (legBase i) (legBase i + 1 / 3) ∧
      S.1.curve e t = ψ.chart (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2) ∧
        S.1.strandColour e = ![P, V, W, V, W, P] i ∧
        ∃ ρ > (0 : ℝ), (S.1.velocity e t : E3) =
            ρ • ψ.push (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
              ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ)) ∧
          ∀ (σ κ c : ℝ), 0 < σ → 0 < κ → IsPositiveFrame (o.toFun (S.1.curve e t))
            (frame3 (x := S.1.curve e t)
              (ψ.push (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
                (σ • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))))
              (S.1.band e t).2
              (ψ.push (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
                (κ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
                  c • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))))) := by
    intro e t ht hx
    obtain ⟨_, ⟨i, z, hz, rfl⟩, hq⟩ := hin.subset ⟨e, t, ht, hx, rfl⟩
    exact ⟨i, z, hz, exists_leg ψ hε hmem (leg_height_mem hz) hq⟩
  -- the field of normals
  set nor : M → E3 → C → E3 := fun x v X =>
    if x ∈ B then ψ.push (ψ.inv x) (1, 0, 0)
    else if h : ∃ n : E3, (⟨x, v, n, X⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands then h.choose else 0
    with hnor
  set N : S.1.Strand → ℝ → E3 := fun e t =>
    nor (S.1.curve e t) (S.1.velocity e t) (S.1.strandColour e) with hN
  have hNin : ∀ {e t}, S.1.curve e t ∈ B → ∀ {y : ℝ × ℝ × ℝ}, y ∈ ψ.nhd →
      S.1.curve e t = ψ.chart y → N e t = ψ.push y (1, 0, 0) := fun {e t} hx {y} hy hxy => by
    simp only [hN, hnor, if_pos hx]
    exact congrArg (fun p => (ψ.push p (1, 0, 0) : E3)) (hxy ▸ ψ.inv_chart hy)
  have hNout : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∉ B →
      (⟨S.1.curve e t, S.1.velocity e t, N e t, S.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands :=
    fun e t ht hx => by
    simp only [hN, hnor, if_neg hx]
    rw [dif_pos (hoffT e t ht hx)]
    exact (hoffT e t ht hx).choose_spec
  have hnear : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∉ mid →
      (⟨S.1.curve e t, S.1.velocity e t, N e t, S.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
    intro e t ht hx
    by_cases hxB : S.1.curve e t ∈ B
    swap
    · exact hNout e t ht hxB
    obtain ⟨i, z, hz, hcurve, hcol, ρ, hρ, hvel, -⟩ := hbox e t ht hxB
    have hy := hnhd i z (leg_height_mem hz)
    have hout' : z / 2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun h => by
      refine hx ⟨_, ⟨?_, h⟩, hcurve.symm⟩
      obtain ⟨y, hy', hyx⟩ := hxB
      exact ψ.injOn (hcube hy') hy (hyx.trans hcurve) ▸ hy'
    have hs : legSide i = 0 ∧ ![P, V, W, V, W, P] i = P := by
      rcases eq_or_eq_of_height hz hout' with rfl | rfl <;> simp [legSide]
    rw [hs.2] at hcol
    have hzI : z / 2 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := leg_height_mem hz
      exact ⟨by linarith, by linarith⟩
    rw [figure_id_of_true] at hT
    refine ((congrArg Prod.fst hT).superset
      ⟨_, ⟨z / 2, hzI, ρ, hρ, 1, one_pos, 0, rfl⟩, ?_⟩).1
    rw [hs.1] at hcurve hvel hy
    refine RibbonGraphB.sigma_tangent_ext hcurve.symm (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
    · exact (map_smul (ψ.push _) ρ _).trans hvel.symm
    · exact (congrArg (ψ.push _) (by simp)).trans (hNin hxB hy hcurve).symm
  have hpos : ∀ e, ∀ t ∈ S.1.domain e, IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) (S.1.band e t).2 (N e t)) := by
    intro e t ht
    by_cases hx : S.1.curve e t ∈ B
    · obtain ⟨i, z, hz, hcurve, -, ρ, hρ, hvel, hframe⟩ := hbox e t ht hx
      have h := hframe ρ 1 0 hρ one_pos
      rw [one_smul, zero_smul, add_zero, map_smul,
        ← hNin hx (hnhd i z (leg_height_mem hz)) hcurve, ← hvel] at h
      exact h
    · exact hframeT e t ht hx _ (hNout e t ht hx)
  have hper : ∀ i, Function.Periodic (N (Sum.inl i)) 1 := fun i t => by
    have hv := RibbonSkein.OtherBridge.velocity_periodic hχ.subset_image i t
    have hc : S.1.curve (Sum.inl i) (t + 1) = S.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj (S.1.isFramedLinkBand.periodic i t)
    show nor _ _ _ = nor _ _ _
    exact congrArg₂ (fun x v => nor x v (S.1.strandColour (Sum.inl i))) hc hv
  have hsm : ∀ e, ContDiffOn ℝ ∞ (RibbonSkein.OtherBridge.readNormal χ S N e) (S.1.domain e) := by
    intro e t ht
    have hcomb := RibbonSkein.OtherBridge.contDiffWithinAt_readNormal_of_combination
      hχ.subset_image N hpos e ht
    have hcont := (RibbonSkein.OtherBridge.contMDiffOn_curve e t ht).continuousWithinAt
    by_cases hx : S.1.curve e t ∈ mid
    · obtain ⟨y, ⟨hy, hy2⟩, hyx⟩ := hx
      obtain ⟨i, z, hz, hcurve, -⟩ := hbox e t ht ⟨y, hy, hyx⟩
      obtain rfl := ψ.injOn (hcube hy) (hnhd i z (leg_height_mem hz)) (hyx.trans hcurve)
      set U : Set (ℝ × ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
      have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
      have hyU : ((1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2) : ℝ × ℝ × ℝ) ∈ U := by
        have hw := bigonWidth_mem (z / 2)
        obtain ⟨h3, h4⟩ := hy2
        refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩ <;>
          rcases legSide_eq i with h | h | h <;> rw [h] <;> linarith [hw.1, hw.2]
      have hxi : S.1.curve e t ∈ ψ.image := ⟨_, hcube hy, hyx⟩
      refine hcomb _ (RibbonSkein.OtherBridge.contDiffWithinAt_push hχ.subset_image e ht hxi
        (contDiffWithinAt_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))) ?_
      filter_upwards [RibbonSkein.OtherBridge.eventually_curve_mem_image ψ e ht hxi,
        (RibbonSkein.OtherBridge.contDiffWithinAt_inv_curve ψ e ht
          hxi).continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds (by
            rw [← hyx, ψ.inv_chart (hcube hy)]
            exact hyU))] with s hs hsU
      have hsB : S.1.curve e s ∈ B := by
        refine ⟨_, ?_, ψ.chart_inv hs⟩
        rw [cube_eq]
        exact ⟨Ioo_subset_Icc_self hsU.1, Ioo_subset_Icc_self hsU.2.1,
          Ioo_subset_Icc_self hsU.2.2⟩
      refine ⟨1, one_pos, 0, ?_⟩
      rw [hNin hsB (ψ.inv_mem hs) (ψ.chart_inv hs).symm, one_smul, zero_smul, add_zero]
    · have h₀ := hnear e t ht hx
      rw [← hP₀] at h₀
      obtain ⟨Wf, hWf, hev⟩ := RibbonSkein.OtherBridge.exists_smooth_drawn_normal P₀
        hχ.subset_image e ht h₀
      refine hcomb Wf hWf ?_
      filter_upwards [hev, self_mem_nhdsWithin,
        hcont.preimage_mem_nhdsWithin (hmidc.isOpen_compl.mem_nhds hx)] with s hs hsd hsx
      exact hs _ _ (hP₀.symm ▸ hnear e s hsd hsx)
  obtain ⟨T', hpic, hstr⟩ :=
    RibbonSkein.OtherBridge.exists_isPictureOf_of_normals hχ N hpos hper hsm
  refine ⟨T', hpic, ?_, ?_⟩
  · refine Prod.ext (Subset.antisymm ?_ ?_) ?_
    · rintro z₀ ⟨hz₀, hx⟩
      obtain ⟨e, t, ht, α, hα, β, hβ, c, rfl⟩ := (hstr z₀).1 hz₀
      obtain ⟨i, z, hz, hcurve, hcol, ρ, hρ, hvel, -⟩ := hbox e t ht hx
      have hz2 : z / 2 ∈ Icc (legBase i / 2) (legBase i / 2 + 1 / 6) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine ⟨_, (figure_bigon_fst_eq f g).superset (mem_iUnion.2 ⟨i, z / 2, hz2, α * ρ,
        mul_pos hα hρ, β, hβ, c * ρ, rfl⟩), ?_⟩
      refine RibbonGraphB.sigma_tangent_ext hcurve.symm (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
      · refine (map_smul (ψ.push _) (α * ρ) _).trans ?_
        exact (smul_smul α ρ _).symm.trans (congrArg (α • ·) hvel.symm)
      · exact (map_add (ψ.push _) _ _).trans (congrArg₂ (· + ·)
          ((map_smul _ β _).trans (congrArg (β • ·)
            (hNin hx (hnhd i z (leg_height_mem hz)) hcurve).symm))
          ((map_smul _ (c * ρ) _).trans ((smul_smul c ρ _).symm.trans
            (congrArg (c • ·) hvel.symm))))
    · rintro _ ⟨z₀, hz₀, rfl⟩
      obtain ⟨i, t, ht, σ, hσ, κ, hκ, c, rfl⟩ :=
        mem_iUnion.1 ((figure_bigon_fst_eq f g).subset hz₀) |>.imp fun _ => id
      have hz : 2 * t ∈ Icc (legBase i) (legBase i + 1 / 3) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨e, t', ht', hxB, hq⟩ := hin.superset ⟨_, ⟨i, 2 * t, hz, rfl⟩, rfl⟩
      obtain ⟨hcurve, hcol, ρ, hρ, hvel, -⟩ := exists_leg ψ hε hmem (leg_height_mem hz) hq
      have hy := hnhd i (2 * t) (leg_height_mem hz)
      rw [show 2 * t / 2 = t by ring] at hcurve hvel hy
      refine ⟨(hstr _).2 ⟨e, t', ht', σ / ρ, div_pos hσ hρ, κ, hκ, c / ρ, ?_⟩, 
        Eq.mp (congrArg (· ∈ B) hcurve) hxB⟩
      refine RibbonGraphB.sigma_tangent_ext hcurve.symm (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
      · refine (map_smul (ψ.push _) σ _).trans ?_
        rw [hvel, smul_smul, div_mul_cancel₀ _ hρ.ne']
      · exact (map_add (ψ.push _) _ _).trans (congrArg₂ (· + ·)
          ((map_smul _ κ _).trans (congrArg (κ • ·) (hNin hxB hy hcurve).symm))
          ((map_smul _ c _).trans (Eq.symm ((congrArg ((c / ρ) • ·) hvel).trans
            ((smul_smul (c / ρ) ρ _).trans (by rw [div_mul_cancel₀ _ hρ.ne']))))))
    · ext w
      rw [figure_id_of_true] at hT
      constructor
      · rintro ⟨hw, x, hxw, hxB⟩
        obtain ⟨c, hw2, hsame⟩ := hpic.coupons_eq.subset hw
        obtain ⟨q, rfl⟩ := (hsame.range_eq.subset hxw :)
        rcases hcoup.subset ⟨c, rfl⟩ with ⟨c₁, hc₁⟩ | hc₁ | hc₁
        · exfalso
          have hm : (⟨fun q : unitSquare => S₁.1.coupon c₁ q, labelArrow (S₁.1.label c₁)⟩ :
              (unitSquare → M) × Arrow C) ∈ (T.mapDiffeomorph H hH).coupons :=
            hS₁.coupons_eq.superset ⟨c₁, rfl, IsSameCoupon.refl _⟩
          obtain ⟨w₁, hw₁, he⟩ := hm
          have hq' : H (w₁.1 q) = S.1.coupon c q :=
            (congrFun (congrArg Prod.fst he) q).trans (congrFun (congrArg Prod.snd hc₁)
              ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩)
          have hB₁ : w₁.1 q ∈ B := by
            by_contra h
            exact h ((hid _ h).symm.trans hq' ▸ hxB)
          obtain ⟨w₀, hw₀, -⟩ :=
            (congrArg Prod.snd hT).subset ⟨hw₁, ⟨_, ⟨q, rfl⟩, hB₁⟩⟩
          exact hw₀
        · refine ⟨_, (figure_bigon_snd f g).superset (Or.inl rfl),
            hw2.trans ((congrArg labelArrow (congrArg Prod.fst hc₁ :)).trans ha), ?_⟩
          refine IsSameCoupon.trans (isSameCoupon_couponBox ψ hε hmem (k := 0) zero_le_one) ?_
          refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
          exact congrFun (congrArg Prod.snd hc₁ :) ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩
        · refine ⟨_, (figure_bigon_snd f g).superset (Or.inr rfl),
            hw2.trans ((congrArg labelArrow (congrArg Prod.fst hc₁ :)).trans hb), ?_⟩
          refine IsSameCoupon.trans (isSameCoupon_couponBox ψ hε hmem (k := 1) le_rfl) ?_
          refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
          exact congrFun (congrArg Prod.snd hc₁ :) ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩
      · rintro ⟨w₀, hw₀, hw2, hsame⟩
        have hq₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
        rw [figure_bigon_snd] at hw₀
        rcases hw₀ with rfl | rfl
        · obtain ⟨c, hc⟩ := hcoup.superset (Or.inr (Or.inl rfl))
          refine ⟨hpic.coupons_eq.superset ⟨c,
            hw2.trans ((congrArg labelArrow (congrArg Prod.fst hc :)).trans ha).symm,
            IsSameCoupon.trans ?_ hsame⟩, _,
            hsame.range_eq.superset ⟨⟨_, hq₀⟩, rfl⟩,
            mem_image_of_mem _ (squeeze_square_mem false hq₀)⟩
          refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl)
            (isSameCoupon_couponBox ψ hε hmem (k := 0) zero_le_one).symm
          exact (congrFun (congrArg Prod.snd hc :)
            ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩).symm
        · obtain ⟨c, hc⟩ := hcoup.superset (Or.inr (Or.inr rfl))
          refine ⟨hpic.coupons_eq.superset ⟨c,
            hw2.trans ((congrArg labelArrow (congrArg Prod.fst hc :)).trans hb).symm,
            IsSameCoupon.trans ?_ hsame⟩, _,
            hsame.range_eq.superset ⟨⟨_, hq₀⟩, rfl⟩,
            mem_image_of_mem _ (squeeze_square_mem true hq₀)⟩
          refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl)
            (isSameCoupon_couponBox ψ hε hmem (k := 1) le_rfl).symm
          exact (congrFun (congrArg Prod.snd hc :)
            ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩).symm
  · refine Prod.ext (Subset.antisymm ?_ ?_) ?_
    · rintro ⟨x, τ, n, X⟩ ⟨hz, hx⟩
      obtain ⟨e₁, t₁, ht₁, r, hr, hx₁, hτ, hX, -⟩ :=
        hS₁.exists_strand _ ((mem_strands_mapDiffeomorph_iff T hBc hid hx _).2 hz)
      obtain rfl : x = S₁.1.curve e₁ t₁ := hx₁
      obtain ⟨e, t, ht, hxB, hq⟩ := hout.superset ⟨e₁, t₁, ht₁, hx, rfl⟩
      have hc : S₁.1.curve e₁ t₁ = S.1.curve e t := (congrArg (fun q => q.2.1.proj) hq :)
      obtain ⟨ρ, hρ, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq)
      rw [hid', hid'] at hvel
      have hτ' : (τ : E3) = (r * ρ) • S.1.velocity e t :=
        hτ.trans ((congrArg (r • ·) hvel).trans (smul_smul r ρ _))
      have hX' : X = S.1.strandColour e := hX.trans (congrArg Prod.fst hq :)
      have hz' : (⟨S.1.curve e t, τ, n, S.1.strandColour e⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
        refine Eq.mp (congrArg (· ∈ T.strands) ?_) hz
        exact RibbonGraphB.sigma_tangent_ext hc (Prod.ext rfl (Prod.ext rfl hX'))
      have hNs := T.smul_tangent_mem_strands (hNout e t ht hxB) (mul_pos hr hρ)
      rw [hτ'] at hz'
      obtain ⟨β, hβ, c, hn⟩ := RibbonSkein.OtherBridge.exists_framing_eq hNs hz'
      refine ⟨(hstr _).2 ⟨e, t, ht, r * ρ, mul_pos hr hρ, β, hβ, c * (r * ρ), ?_⟩, hx⟩
      refine RibbonGraphB.sigma_tangent_ext hc (Prod.ext hτ' (Prod.ext ?_ hX'))
      exact hn.trans (congrArg (β • N e t + ·) (smul_smul c (r * ρ) _))
    · rintro z₀ ⟨hz₀, hx⟩
      obtain ⟨e, t, ht, α, hα, β, hβ, c, rfl⟩ := (hstr z₀).1 hz₀
      exact ⟨T.smul_tangent_mem_strands
        (T.add_framing_mem_strands (hNout e t ht hx) hβ c) hα, hx⟩
    · have hne : ∀ w ∈ T.coupons, Disjoint (range w.1) B := fun w hw => by
        refine disjoint_left.2 fun x hxw hxB => ?_
        rw [figure_id_of_true] at hT
        obtain ⟨w₀, hw₀, -⟩ := (congrArg Prod.snd hT).subset ⟨hw, ⟨x, hxw, hxB⟩⟩
        exact hw₀
      have hfix : ∀ w ∈ T.coupons, ((H : M → M) ∘ w.1, w.2) = w := fun w hw =>
        Prod.ext (funext fun q => hid _ fun hB' =>
          disjoint_left.1 (hne w hw) ⟨q, rfl⟩ hB') rfl
      ext w
      constructor
      · rintro ⟨hw, hx⟩
        obtain ⟨c₁, hw2, hsame⟩ := hS₁.coupons_eq.subset
          (⟨w, hw, hfix w hw⟩ : w ∈ (T.mapDiffeomorph H hH).coupons)
        obtain ⟨c, hc⟩ := hcoup.superset (Or.inl ⟨c₁, rfl⟩)
        refine ⟨hpic.coupons_eq.superset ⟨c,
          hw2.trans (congrArg labelArrow (congrArg Prod.fst hc :)).symm, ?_⟩, hx⟩
        refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
        exact (congrFun (congrArg Prod.snd hc :)
          ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩).symm
      · rintro ⟨hw, x, hxw, hxB⟩
        obtain ⟨c, hw2, hsame⟩ := hpic.coupons_eq.subset hw
        rcases hcoup.subset ⟨c, rfl⟩ with ⟨c₁, hc₁⟩ | hc₁ | hc₁
        · obtain ⟨w₁, hw₁, he⟩ : w ∈ (T.mapDiffeomorph H hH).coupons := by
            refine hS₁.coupons_eq.superset
              ⟨c₁, hw2.trans (congrArg labelArrow (congrArg Prod.fst hc₁ :)).symm, ?_⟩
            refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
            exact (congrFun (congrArg Prod.snd hc₁ :)
              ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩).symm
          exact ⟨(hfix w₁ hw₁).symm.trans he ▸ hw₁, x, hxw, hxB⟩
        all_goals
          exfalso
          obtain ⟨q, rfl⟩ := (hsame.range_eq.subset hxw :)
          refine hxB ?_
          have hc' : S.1.coupon c q = _ :=
            congrFun (congrArg Prod.snd hc₁ :) ⟨q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2⟩
          show S.1.coupon c q ∈ B
          rw [hc', ← hB]
          refine mem_image_of_mem _ ?_
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
          simp only [Canon.ColouredTriple.modificationBox, Canon.SlicedTangle.couponBox,
            mem_ofPred_eq]
          simp
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end CGP.ModelBox

end
