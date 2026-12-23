/-
A coloured loop drawn beside the core of a tube.
-/
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.DGGPR.Proofs.Local.ColumnPair
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.Homfly.GraphBasis.Proofs.Manifold.TubeCoords

/-!
# A loop beside a core

The expression cup, two strands, crossing, cap is a loop of one colour; between the heights
`1 / 4` and `1 / 2` it is two vertical strands.  A chart beside the core of a tube draws it off
the core, as a graph without free ends.

## Main definitions

* `SkeinStructure.GraphBasis.loopExpr`, `SkeinStructure.GraphBasis.loopMap`.

## Main results

* `SkeinStructure.GraphBasis.mem_loopExpr_middle`.
* `SkeinStructure.GraphBasis.exists_loopGraph`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function
open DGGPR.Spanning (strandPoints)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

section Expression

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The loop of colour `A`: a cup, two strands, a crossing and a cap. -/
def loopExpr (A : C) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  ((RibbonDiagramB.cup A).comp (RibbonDiagramB.id
    ((FreeMonoidalCategory.of (A, true)).tensor (FreeMonoidalCategory.of (A, false))))).comp
    ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (A, true))
      (FreeMonoidalCategory.of (A, false))).comp (RibbonDiagramB.cap A))

/-- The loop has no coupons. -/
theorem loopExpr_figure_snd (A : C) : (loopExpr A).figure.2 = ∅ := by
  simp [loopExpr, RibbonDiagramB.figure, Figure.map, Boundary.cylinder, Boundary.arcsFigure,
    Boundary.braidFigure, Boundary.tubeFigure, arcFigure, Prod.snd_iSup]

/-- The points of the loop lie in the open cube. -/
theorem loopExpr_mem_openCube (A : C) {w} (hw : w ∈ (loopExpr A).figure.1) : w.1 ∈ openCube := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn (loopExpr A)
  rw [← hD] at hw
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hw
  rcases mem_openCube_or_face D (D.strand_mem_support r hs) with h | ⟨top, p, hp, -⟩
  · exact h
  · cases top <;> exact (notMem_empty p hp).elim

/-- **Between the heights `1 / 4` and `1 / 2` the loop is two vertical strands.** -/
theorem mem_loopExpr_middle (A : C) {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    w ∈ (loopExpr A).figure.1 ∧ w.1.2.2 ∈ Ioo (1 / 4 : ℝ) (1 / 2) ↔
      ∃ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = ((1 / 2, 1 / 4, t), (0, 0, a), (b, 0, c), A) ∨
        w = ((1 / 2, 3 / 4, t), (0, 0, -a), (b, 0, c), A) := by
  set R := (FreeMonoidalCategory.of (A, true)).tensor (FreeMonoidalCategory.of (A, false)) with hR
  have hfig : (loopExpr A).figure.1 =
      ((((RibbonDiagramB.cup A).figure).map (squeeze false)).map (squeeze false)).1 ∪
        (((RibbonDiagramB.id R : RibbonDiagramB C R R).figure.map (squeeze true)).map
          (squeeze false)).1 ∪
        (((RibbonDiagramB.crossing (FreeMonoidalCategory.of (A, true))
          (FreeMonoidalCategory.of (A, false))).figure.map (squeeze false)).map (squeeze true)).1 ∪
        (((RibbonDiagramB.cap A).figure.map (squeeze true)).map (squeeze true)).1 := by
    simp only [loopExpr, RibbonDiagramB.figure, Figure.map, Prod.fst_sup, sup_eq_union, image_union,
      union_assoc, hR]
  have hh : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) (b₁ b₂ : Bool)
      {w}, w ∈ ((E.figure.map (squeeze b₁)).map (squeeze b₂)).1 →
      ∃ t ∈ Icc (0 : ℝ) 1, w.1.2.2 = (level b₂ + (level b₁ + t) / 2) / 2 := by
    rintro X Y E b₁ b₂ _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨η, -, -, hm⟩ := DGGPR.Spanning.exists_margin E
    exact ⟨_, (hm z.1 (Or.inl ⟨z, hz, rfl⟩)).2.2, rfl⟩
  have hcyl : ∀ z, z ∈ (RibbonDiagramB.id R : RibbonDiagramB C R R).figure.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (((1 / 2 : ℝ), (1 / 4 : ℝ), t), (0, 0, a), (b, 0, c), A) ∨
        z = (((1 / 2 : ℝ), (3 / 4 : ℝ), t), (0, 0, -a), (b, 0, c), A) := fun z => by
    constructor
    · rintro ⟨p, hp, t, ht, x, hx, b, hb, c, rfl⟩
      refine ⟨t, ht, x, hx, b, hb, c, ?_⟩
      rcases hp with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · left
        norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, Prod.ext_iff,
          outward]
      · right
        norm_num [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, Prod.ext_iff,
          outward]
    · rintro ⟨t, ht, x, hx, b, hb, c, rfl | rfl⟩
      · exact ⟨_, Or.inl ⟨_, rfl, rfl⟩, t, ht, x, hx, b, hb, c,
          by norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect,
            Prod.ext_iff, outward]⟩
      · exact ⟨_, Or.inr ⟨_, rfl, rfl⟩, t, ht, x, hx, b, hb, c,
          by norm_num [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect,
            Prod.ext_iff, outward]⟩
  constructor
  · rintro ⟨hw, h1, h2⟩
    rw [hfig] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · obtain ⟨t, ⟨-, ht⟩, e⟩ := hh _ _ _ hw
      rw [e] at h1
      norm_num [level] at h1
      linarith
    · obtain ⟨_, ⟨z, hz', rfl⟩, rfl⟩ := hw
      obtain ⟨t, -, a, ha, b, hb, c, rfl | rfl⟩ := (hcyl z).1 hz'
      all_goals refine ⟨_, ⟨h1, h2⟩, a / 4, by positivity, b, hb, c / 4, ?_⟩
      · left
        simp only [fderiv_squeeze, squeezeL_apply]
        norm_num [squeeze, level]
        ring_nf
        simp
      · right
        simp only [fderiv_squeeze, squeezeL_apply]
        norm_num [squeeze, level]
        ring_nf
        simp
    · obtain ⟨t, ⟨ht, -⟩, e⟩ := hh _ _ _ hw
      rw [e] at h2
      norm_num [level] at h2
      linarith
    · obtain ⟨t, ⟨ht, -⟩, e⟩ := hh _ _ _ hw
      rw [e] at h2
      norm_num [level] at h2
      linarith
  · rintro ⟨t, ht, a, ha, b, hb, c, hw⟩
    refine ⟨?_, by rcases hw with rfl | rfl <;> exact ht⟩
    rw [hfig]
    refine Or.inl (Or.inl (Or.inr ?_))
    rcases hw with rfl | rfl
    · refine ⟨_, ⟨_, (hcyl _).2 ⟨4 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 4 * a,
        by positivity, b, hb, 4 * c, Or.inl rfl⟩, rfl⟩, ?_⟩
      simp only [fderiv_squeeze, squeezeL_apply]
      norm_num [squeeze, level]
      ring_nf
      simp
    · refine ⟨_, ⟨_, (hcyl _).2 ⟨4 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 4 * a,
        by positivity, b, hb, 4 * c, Or.inr rfl⟩, rfl⟩, ?_⟩
      simp only [fderiv_squeeze, squeezeL_apply]
      norm_num [squeeze, level]
      ring_nf
      simp

/-- The loop continued to the column is the loop. -/
theorem columnFigure_loopExpr (A : C) :
    DGGPR.Spanning.columnFigure (loopExpr A) = (loopExpr A).figure := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  have he : ∀ a : ℝ, (((RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).cylinder).map
        (DGGPR.Spanning.shift a)).1 = ∅ := fun a => by
    simp [RibbonDiagramB.boundary, Boundary.cylinder, Boundary.empty, Figure.map]
  simp only [DGGPR.Spanning.columnFigure, he, empty_union, union_empty, mem_ofPred_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := loopExpr_mem_openCube A h
  exact ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, by linarith [h3.1], by linarith [h3.2]⟩

/-- The empty row continued to the column is empty. -/
theorem columnFigure_id_unit : DGGPR.Spanning.columnFigure
    (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :
      RibbonDiagramB C _ _) = (∅, ∅) := by
  rw [DGGPR.Spanning.columnFigure_id]
  simp [DGGPR.Spanning.rowLines, RibbonDiagramB.boundary, Boundary.empty]

end Expression

section Chart

variable {M N : ClosedOrientedManifold 2} {V : BordismB M N} {τ : Circle × ℂ → V.toOther.carrier}
  {r : ℝ}

/-- The chart beside the core: the height runs along the core, and the point
`(1 / 2, -1 / 4, t)` lies on it. -/
def loopMap (τ : Circle × ℂ → V.toOther.carrier) (r : ℝ) (p : ℝ × ℝ × ℝ) : V.carrier :=
  tubeCoord τ ((p.2.2 - 1 / 2) / 4, r * (p.1 - 1 / 2) / 3, r * (p.2.1 + 1 / 4) / 3)

variable (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ)
include hτ

/-- The chart beside the core is smooth. -/
theorem contMDiff_loopMap : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopMap τ r) :=
  (contMDiff_tubeCoord hτ).comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
    ((p.2.2 - 1 / 2) / 4, r * (p.1 - 1 / 2) / 3, r * (p.2.1 + 1 / 4) / 3) by fun_prop).contMDiff

/-- The chart beside the core preserves the orientations. -/
theorem preservesAt_loopMap (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation (loopMap τ r) p := by
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ =>
      ((p.2.2 - 1 / 2) * (1 / 4), (p.1 - 1 / 2) * (r / 3), (p.2.1 + 1 / 4) * (r / 3))) _ p :=
    ((Z.hasFDerivAt.sub_const (1 / 2)).mul_const (1 / 4 : ℝ)).prodMk
      (((X.hasFDerivAt.sub_const (1 / 2)).mul_const (r / 3)).prodMk
        ((Y.hasFDerivAt.add_const (1 / 4)).mul_const (r / 3)))
  have hL : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun p : ℝ × ℝ × ℝ =>
        ((p.2.2 - 1 / 2) * (1 / 4), (p.1 - 1 / 2) * (r / 3), (p.2.1 + 1 / 4) * (r / 3))) p := by
    refine preservesAt_space_of_det3_pos ?_
    rw [h.fderiv]
    simp [det3, X, Y, Z]
    nlinarith [mul_self_pos.2 hr]
  have e : loopMap τ r = tubeCoord τ ∘ fun p : ℝ × ℝ × ℝ =>
      ((p.2.2 - 1 / 2) * (1 / 4), (p.1 - 1 / 2) * (r / 3), (p.2.1 + 1 / 4) * (r / 3)) :=
    funext fun q => congrArg (tubeCoord τ)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  rw [e]
  exact (preservesAt_tubeCoord hτ _).comp hL ((contMDiff_tubeCoord hτ).mdifferentiableAt (by simp))
    h.differentiableAt.mdifferentiableAt

/-- On a column less than one turn high the chart is injective. -/
theorem injOn_loopMap (hr : r ≠ 0) :
    InjOn (loopMap τ r) {p | p.2.2 ∈ Ioo (-2 : ℝ) 3} := by
  rintro ⟨x, y, t⟩ ⟨ht, ht'⟩ ⟨x', y', t'⟩ ⟨hs, hs'⟩ e
  obtain ⟨h1, h2⟩ := (tubeCoord_eq_iff hτ).1 e
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  dsimp only at ht ht' hs hs' hm h2
  have hm0 : m = 0 := by
    have h3 := Real.two_le_pi
    have hlt : |2 * Real.pi * m| < 2 * Real.pi := by
      rw [← hm]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast
      (mul_lt_iff_lt_one_right Real.two_pi_pos).1 hlt)
  rw [hm0, Int.cast_zero, mul_zero] at hm
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  dsimp only at h2 h3
  have hx : x = x' := sub_left_inj.1 (mul_left_cancel₀ hr (by linarith))
  have hy : y = y' := add_right_cancel (mul_left_cancel₀ hr (by linarith : r * (y + 1 / 4) = _))
  exact Prod.ext hx (Prod.ext hy (by linarith))

end Chart

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **The loop as a graph without free ends**, drawn by a chart of the cube. -/
theorem exists_loopGraph (A : C) {φ : ℝ × ℝ × ℝ → W.carrier}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ openCube) (hi : InjOn φ openCube)
    (hp : ∀ p ∈ openCube,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation φ p) :
    ∃ T : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W,
      T.figure = Figure.image (𝓡∂ (2 + 1)) φ (loopExpr A).figure ∧
        ∀ h, ∀ p ∈ T.nhd, T.chart h p ∈ φ '' openCube := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn (loopExpr A)
  let T : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) W :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := D
      nhd := openCube
      chart := fun _ => φ
      isOpen_nhd := isOpen_openCube
      support_subset_nhd := inter_subset_right
      contMDiffOn_chart := fun _ => hs
      injOn_chart := fun _ => hi
      preservesAt_chart := fun _ => hp
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => (notMem_empty p hp).elim }
  have hne : T.nhd.Nonempty := ⟨((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)), by
    simp only [T, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]; norm_num⟩
  refine ⟨T, Prod.ext (Set.ext fun z => ?_) ?_, fun _ p hp => ⟨p, hp, rfl⟩⟩
  · rw [CobordismGraph.mem_figure_fst_iff, ← hD]
    constructor
    · rintro ⟨-, w, hw, -, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hne, w, hw, loopExpr_mem_openCube A (by rw [← hD]; exact hw), rfl⟩
  · have hD2 : T.diagram.figure.2 = ∅ := (congrArg Prod.snd hD).trans (loopExpr_figure_snd A)
    refine (eq_empty_iff_forall_notMem.2 fun z hz => ?_).trans
      (eq_empty_iff_forall_notMem.2 fun z hz => ?_).symm
    · obtain ⟨-, w, hw, -⟩ := (T.mem_figure_snd_iff z).1 hz
      exact (notMem_empty w) (hD2 ▸ hw)
    · obtain ⟨w, hw, -⟩ := hz
      exact (notMem_empty w) (loopExpr_figure_snd A ▸ hw)

end SkeinStructure.GraphBasis

end
