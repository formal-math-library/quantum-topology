/-
Drawings in the stretched cube as cofillings of the surfaces with rows.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Stretch
import Canon.DGGPR.StateSpace.Proofs.Model.RowFilling

/-!
# Cofillings of surfaces with rows

The second frame of a closing meets the bottom face of its cube vertically over the row and above
the top sheet, where the collar of the outside of the handlebody is vertical too.  So a drawing in
this cube off the handlebody, with bottom points at the places of a row, is a cofilling of the
surface with the row.

## Main definitions

* `FieldTheoryResults.DGGPR.cofillingNhd`, `FieldTheoryResults.DGGPR.cofillingChart`: the chart.
* `FieldTheoryResults.DGGPR.rowPoints`: the points of a row on a face of the cube.
* `FieldTheoryResults.DGGPR.rowCofilling`: **the cofillings**.

## Main results

* `FieldTheoryResults.DGGPR.isProductEnd_cofillingMark`: the bottom is a product at the marks.
* `FieldTheoryResults.DGGPR.figure_rowCofilling`: the drawing shown by the chart.
* `FieldTheoryResults.DGGPR.map_figure_rowCofilling`: the drawing seen in the sphere.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DGGPR.StateSpace.SphereGluing (near far turnInv far_eq_near turnInv_ne_zero turnInv_turnInv)
open DefectTQFT.HandlebodyModel (cubePlace closeMap closeMap_cubePlace isClosed_solid
  contMDiffAt_turnInv preservesAt_turnInv)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (s : Shrink)

/-! ### The chart -/

/-- The part of the cube outside the handlebody in the second frame. -/
def cofillingNhd : Set (ℝ × ℝ × ℝ) :=
  openCube ∩ cofillingFrame g s ⁻¹' (Handlebody.solid g)ᶜ

theorem isOpen_cofillingNhd : IsOpen (cofillingNhd g s) :=
  TailExists.isOpen_openCube'.inter
    ((isClosed_solid g).isOpen_compl.preimage (contDiff_cofillingFrame g s).continuous)

/-- A point of the second frame in the outside. -/
def cofillingChart (p : ℝ × ℝ × ℝ) : (Complement.bordism g).carrier :=
  Complement.ofSpace g (turnInv (cofillingFrame g s p))

variable {g s} in
theorem cofillingFrame_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ cofillingNhd g s) :
    cofillingFrame g s p ≠ 0 := fun e =>
  hp.2 (e ▸ Handlebody.openSolid_subset_solid g (SphereGluing.zero_mem_openSolid g))

theorem toSpace_cofillingChart {p : ℝ × ℝ × ℝ} (hp : p ∈ cofillingNhd g s) :
    Complement.toSpace g (cofillingChart g s p) = turnInv (cofillingFrame g s p) :=
  Complement.toSpace_ofSpace g (Complement.openSolid_subset_solid g
    (Complement.turnInv_mem_openSolid g hp.2))

theorem contMDiffOn_cofillingChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (cofillingChart g s) (cofillingNhd g s) :=
  (Complement.contMDiffOn_ofSpace g).comp
    (fun p hp => ((contMDiffAt_turnInv (cofillingFrame_ne_zero hp)).comp p
      (contMDiff_iff_contDiff.2 (contDiff_cofillingFrame g s)).contMDiffAt).contMDiffWithinAt)
    fun _ hp => Complement.turnInv_mem_openSolid g hp.2

theorem injOn_cofillingChart : InjOn (cofillingChart g s) (cofillingNhd g s) :=
  fun p hp q hq h => by
  have e := congrArg (Complement.toSpace g) h
  rw [toSpace_cofillingChart g s hp, toSpace_cofillingChart g s hq] at e
  exact injective_cofillingFrame g s (by simpa [turnInv_turnInv] using congrArg turnInv e)

theorem preservesAt_cofillingChart {p : ℝ × ℝ × ℝ} (hp : p ∈ cofillingNhd g s) :
    spaceManifoldOrientation.PreservesAt (Complement.bordism g).orientation
      (cofillingChart g s) p := by
  have h0 := cofillingFrame_ne_zero hp
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (cofillingFrame g s) p :=
    ((contDiff_cofillingFrame g s).differentiable (by simp) p).mdifferentiableAt
  have h1 := (contMDiffAt_turnInv h0).mdifferentiableAt (by simp)
  have hopen := Complement.turnInv_mem_openSolid g hp.2
  exact (Complement.preservesAt_ofSpace g hopen).comp (f := turnInv ∘ cofillingFrame g s)
    ((preservesAt_turnInv h0).comp
      (preservesAt_space_of_det3_pos (det_cofillingFrame_pos g s p)) h1 h2)
    (((Complement.contMDiffOn_ofSpace g).contMDiffAt
      ((Complement.isOpen_openSolid g).mem_nhds hopen)).mdifferentiableAt (by simp))
    (h1.comp p h2)

/-- In the sphere the chart is the second frame. -/
theorem far_cofillingChart {p : ℝ × ℝ × ℝ} (hp : p ∈ cofillingNhd g s) :
    far (Complement.toSpace g (cofillingChart g s p)) = near (cofillingFrame g s p) := by
  rw [toSpace_cofillingChart g s hp, far_eq_near (turnInv_ne_zero (cofillingFrame_ne_zero hp)),
    turnInv_turnInv]

/-! ### The bottom face -/

/-- The point of the plane under a point of the bottom face. -/
def cofillingFoot (q : ℝ × ℝ) : ℝ × ℝ :=
  (s.extend (closeMap g (q.1, q.2, 0)).1, 27 / 10 - rowScale g * (q.1 - 1 / 2))

theorem contDiff_cofillingFoot : ContDiff ℝ ∞ (cofillingFoot g s) :=
  (s.contDiff_extend.comp ((DefectTQFT.HandlebodyModel.contDiff_closeMap g).fst.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))).prodMk
      (contDiff_const.sub (contDiff_const.mul (contDiff_fst.sub contDiff_const)))

/-- The part of the bottom face over which the chart is a product with the collar. -/
def cofillingBottomFace : Set (ℝ × ℝ) :=
  openSquare ∩ {q | (closeMap g (q.1, q.2, 0)).1 < 1} ∩ cofillingFoot g s ⁻¹' topRegion

theorem isOpen_cofillingBottomFace : IsOpen (cofillingBottomFace g s) :=
  ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt
    ((DefectTQFT.HandlebodyModel.contDiff_closeMap g).fst.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) continuous_const)).inter
    (isOpen_topRegion.preimage (contDiff_cofillingFoot g s).continuous)

/-- The height in the cube of a depth of the collar of the outside. -/
def cofillingTime (u : ℝ) : ℝ :=
  5 / 2 * (collarHeightAt g (-u) - collarHeightAt g 0)

/-- **Near the bottom face the chart is the collar of the outside.** -/
theorem cofillingChart_cofillingTime {q : ℝ × ℝ} (hq : q ∈ cofillingBottomFace g s) {u : ℝ}
    (hu : 0 < u) (hk : cofillingTime g u ≤ 1 / 8) :
    (q.1, q.2, cofillingTime g u) ∈ cofillingNhd g s ∧
      cofillingChart g s (q.1, q.2, cofillingTime g u) = (Complement.bordism g).inCollar
        (Manifold.halfLineMk u, topPoint g (cofillingFoot g s q)) := by
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  have hlt : collarHeightAt g 0 < collarHeightAt g (-u) :=
    strictAnti_collarHeightAt g (neg_lt_zero.2 hu)
  have h0 : 0 < cofillingTime g u := mul_pos (by norm_num) (sub_pos.2 hlt)
  have hx : |q.1 - 1 / 2| ≤ 1 / 2 := by
    obtain ⟨a, b⟩ := hq1.1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : cofillingFrame g s (q.1, q.2, cofillingTime g u) =
      ((cofillingFoot g s q).1, (cofillingFoot g s q).2, collarHeightAt g (-u)) := by
    rw [cofillingFrame_of_low g s (p := (q.1, q.2, cofillingTime g u)) ⟨h0.le, hk⟩ hx hq2.le]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [cofillingTime]
    ring
  have hm : (q.1, q.2, cofillingTime g u) ∈ cofillingNhd g s :=
    ⟨⟨hq1, h0, by linarith⟩, by
      rw [mem_preimage, e]
      exact notMem_solid_of_above g hq3 hlt⟩
  refine ⟨hm, Complement.injective_toSpace g ?_⟩
  rw [toSpace_cofillingChart g s hm, e, Complement.toSpace_inCollar,
    show -(Manifold.halfLineMk u).1 0 = -u by
      rw [show (Manifold.halfLineMk u).1 0 = u from Manifold.halfLineCoord_mk_of_nonneg hu.le],
    coords3_spaceCollar_topPoint g hq3]

variable {C : Type u}

/-- The points of a row at their places on a face of the cube. -/
def rowPoints (row : List (C × Bool)) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  range fun i : Fin row.length =>
    ((1 / 2, cubePlace g (Handlebody.rowPlace row.length i)), (1, 0), row.get i)

theorem cofillingFoot_rowPlace (n : ℕ) (i : Fin n) :
    cofillingFoot g s (1 / 2, cubePlace g (Handlebody.rowPlace n i)) = rowSpot s n i := by
  simp [cofillingFoot, closeMap_cubePlace, rowSpot, s.extend_of_abs_le (abs_rowPlace_lt n i).le]

theorem rowPlace_mem_cofillingBottomFace (n : ℕ) (i : Fin n) :
    ((1 / 2 : ℝ), cubePlace g (Handlebody.rowPlace n i)) ∈ cofillingBottomFace g s := by
  obtain ⟨a, b⟩ := Handlebody.rowPlace_mem n i
  obtain ⟨c, d⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g
    (q := Handlebody.rowPlace n i) (by linarith) (by linarith [g.cast_nonneg (α := ℝ)])
  refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, by linarith, d⟩, ?_⟩, ?_⟩
  · show (closeMap g _).1 < 1
    rw [closeMap_cubePlace]
    linarith
  · rw [mem_preimage, cofillingFoot_rowPlace]
    exact rowSpot_mem s n i

/-- The foot carries the framing of the bottom face to that of the marks. -/
theorem mfderiv_cofillingFoot (n : ℕ) (i : Fin n) :
    @Eq (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
        (topPoint g ∘ cofillingFoot g s) (1 / 2, cubePlace g (Handlebody.rowPlace n i)) (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (rowSpot s n i) (0, -rowScale g)) := by
  set q : ℝ × ℝ := (1 / 2, cubePlace g (Handlebody.rowPlace n i))
  have hd : DifferentiableAt ℝ (cofillingFoot g s) q :=
    (contDiff_cofillingFoot g s).differentiable (by simp) q
  have hw : topPoint g (cofillingFoot g s q) = topPoint g (rowSpot s n i) :=
    congrArg _ (cofillingFoot_rowPlace g s n i)
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (cofillingFoot g s q) :=
    (contMDiffAt_topPoint g (rowPlace_mem_cofillingBottomFace g s n i).2).mdifferentiableAt
      (by simp)
  have hl : HasDerivAt (fun x : ℝ => cofillingFoot g s (x, q.2)) ((0 : ℝ), -rowScale g) q.1 := by
    refine (hasDerivAt_const q.1 (s.extend (closeMap g (q.1, q.2, 0)).1)).prodMk ?_
    simpa using (((hasDerivAt_id q.1).sub_const (1 / 2 : ℝ)).const_mul (rowScale g)).const_sub
      (27 / 10 : ℝ)
  have he : fderiv ℝ (cofillingFoot g s) q ((1, 0) : ℝ × ℝ) = (0, -rowScale g) :=
    (hd.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, q.2)) q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique hl
  refine (congrArg (fun L => L ((1, 0) : ℝ × ℝ))
    (mfderiv_comp q hm hd.mdifferentiableAt)).trans ?_
  rw [mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (cofillingFoot g s q)
    (fderiv ℝ (cofillingFoot g s) q (1, 0)) = _
  rw [he, cofillingFoot_rowPlace]

/-- **The bottom face is a product at the marks.** -/
theorem isProductEnd_cofillingMark (row : List (C × Bool)) (i : Fin row.length) :
    (cofillingNhd g s).Nonempty ∧
      IsProductEnd (Complement.bordism g).inCollar (cofillingNhd g s) (cofillingChart g s) false
        ((1 / 2, cubePlace g (Handlebody.rowPlace row.length i)), ((1, 0) : ℝ × ℝ), row.get i)
        (rowMark g s row i) := by
  have hc : Continuous (cofillingTime g) :=
    continuous_const.mul (((continuous_collarHeightAt g).comp continuous_neg).sub
      continuous_const)
  have h0 : cofillingTime g 0 = 0 := by simp [cofillingTime]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto 0).eventually (gt_mem_nhds (show cofillingTime g 0 < 1 / 8 by simp [h0])))
  have hk : ∀ u ∈ Ioo (0 : ℝ) δ, cofillingTime g u ≤ 1 / 8 := fun u hu => by
    refine (hball ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2
  have hmem := rowPlace_mem_cofillingBottomFace g s row.length i
  refine ⟨⟨_, (cofillingChart_cofillingTime g s hmem (half_pos hδ)
      (hk _ ⟨half_pos hδ, half_lt_self hδ⟩)).1⟩, isProductEnd_of
    (f := topPoint g ∘ cofillingFoot g s) (k := cofillingTime g) (U := cofillingBottomFace g s)
    rfl rfl (isOpen_cofillingBottomFace g s) hmem hδ hc.continuousOn (fun u hu => ?_) ?_ ?_ ?_
    fun q hq u hu => cofillingChart_cofillingTime g s hq hu.1 (hk u hu)⟩
  · exact ⟨mul_pos (by norm_num) (sub_pos.2
      (strictAnti_collarHeightAt g (neg_lt_zero.2 hu.1))), by linarith [hk u hu]⟩
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa [level, h0] using hc.tendsto 0
  · exact congrArg (topPoint g) (cofillingFoot_rowPlace g s _ i)
  · exact mfderiv_cofillingFoot g s row.length i

/-! ### The cofillings -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A drawing in the second frame off the handlebody as a cofilling.** -/
def rowCofilling (row : List (C × Bool)) {B : Boundary C} (hB : B.pts = rowPoints g row)
    (Γ : Diagram B (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g) :
    DecoratedCobordism (rowSurface g s row) (DecoratedSurface.empty : DecoratedSurface C) where
  toBordismB := Complement.bordism g
  graph :=
    { bottom := B
      top := Boundary.empty
      diagram := Γ
      nhd := cofillingNhd g s
      chart := fun _ => cofillingChart g s
      isOpen_nhd := isOpen_cofillingNhd g s
      support_subset_nhd := fun p hp => ⟨hp.2, hΓ p hp⟩
      contMDiffOn_chart := fun _ => contMDiffOn_cofillingChart g s
      injOn_chart := fun _ => injOn_cofillingChart g s
      preservesAt_chart := fun _ _ hp => preservesAt_cofillingChart g s hp
      bottom_end := fun a ha => by
        obtain ⟨i, rfl⟩ := hB.le ha
        exact ⟨rowMark g s row i, mem_range_self i, isProductEnd_cofillingMark g s row i |>.1,
          (isProductEnd_cofillingMark g s row i).2⟩
      marks_bottom := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, hB.ge ⟨i, rfl⟩, (isProductEnd_cofillingMark g s row i).1,
          (isProductEnd_cofillingMark g s row i).2⟩
      top_end := fun _ ha => False.elim ha
      marks_top := fun _ hp => False.elim hp }
  weight := 0

/-- The points of the open cube on a cofilling's drawing are in the domain of its chart. -/
theorem mem_cofillingNhd_of_mem_figure {B : Boundary C}
    (Γ : Diagram B (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g) :
    (∀ z ∈ Γ.figure.1, z.1 ∈ openCube → z.1 ∈ cofillingNhd g s) ∧
      ∀ w ∈ Γ.figure.2, ∀ q, w.1 q ∈ cofillingNhd g s := by
  refine ⟨fun z hz hc =>
    ⟨hc, hΓ _ ⟨(Γ.support_eq_figure).symm ▸ Or.inl ⟨z, hz, rfl⟩, hc⟩⟩, ?_⟩
  rintro w ⟨c, rfl⟩ q
  exact ⟨Γ.plaque_mem_openCube c _ q.2,
    hΓ _ ⟨Or.inr (mem_iUnion.2 ⟨c, _, q.2, rfl⟩), Γ.plaque_mem_openCube c _ q.2⟩⟩

/-- **The figure of a cofilling**: its drawing in the open cube, shown by the chart. -/
theorem figure_rowCofilling (row : List (C × Bool)) {B : Boundary C}
    (hB : B.pts = rowPoints g row) (Γ : Diagram B (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g) :
    (rowCofilling g s row hB Γ hΓ).graph.figure = Figure.image (𝓡∂ (2 + 1)) (cofillingChart g s)
      ({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2) := by
  obtain ⟨m1, h2⟩ := mem_cofillingNhd_of_mem_figure g s Γ hΓ
  set F : Figure C := ({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2)
  have h1 : ∀ z ∈ F.1, z.1 ∈ cofillingNhd g s := fun z hz => m1 z hz.1 hz.2
  rcases (cofillingNhd g s).eq_empty_or_nonempty with he | hne
  · have e₁ : F.1 = ∅ := eq_empty_of_forall_notMem fun z hz => by simpa [he] using h1 z hz
    have e₂ : F.2 = ∅ := eq_empty_of_forall_notMem fun w hw => by
      simpa [he] using h2 w hw ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
    have : IsEmpty (rowCofilling g s row hB Γ hΓ).graph.nhd.Nonempty :=
      ⟨fun h => (show (cofillingNhd g s).Nonempty from h).ne_empty he⟩
    rw [CobordismGraph.figure, iSup_of_empty]
    refine Prod.ext ?_ ?_
    · simp [Figure.image, e₁]
      rfl
    · simp [Figure.image, e₂]
      rfl
  · exact iSup_pos hne

/-- The drawing of a cofilling seen in the sphere. -/
theorem map_figure_rowCofilling (row : List (C × Bool)) {B : Boundary C}
    (hB : B.pts = rowPoints g row) (Γ : Diagram B (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g) :
    BordismFigure.map (X := (rowCofilling g s row hB Γ hΓ).toBordismB.carrier)
        (far ∘ Complement.toSpace g) (rowCofilling g s row hB Γ hΓ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (near ∘ cofillingFrame g s)
        ({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2) := by
  obtain ⟨m1, h2⟩ := mem_cofillingNhd_of_mem_figure g s Γ hΓ
  set F : Figure C := ({z ∈ Γ.figure.1 | z.1 ∈ openCube}, Γ.figure.2)
  have h1 : ∀ z ∈ F.1, z.1 ∈ cofillingNhd g s := fun z hz => m1 z hz.1 hz.2
  have e := figure_rowCofilling g s row hB Γ hΓ
  have hU := isOpen_cofillingNhd g s
  have hχ := contMDiffOn_cofillingChart g s
  refine (congrArg (BordismFigure.map _) e).trans ?_
  refine (map_figureImage _ _ _
    (fun z hz => (hχ.contMDiffAt (hU.mem_nhds (h1 z hz))).mdifferentiableAt (by simp))
    fun z _ => DefectTQFT.HandlebodyModel.mdifferentiableAt_far_toSpace g _).trans ?_
  refine figureImage_congr (fun z hz => ?_) fun w hw q => far_cofillingChart g s (h2 w hw q)
  filter_upwards [hU.mem_nhds (h1 z hz)] with p hp
  exact far_cofillingChart g s hp

end FieldTheoryResults.DGGPR

end
