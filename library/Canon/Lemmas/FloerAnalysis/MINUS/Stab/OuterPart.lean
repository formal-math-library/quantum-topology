/-
The part outside the neck of a strip with one point inside near the cross.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.CPT.ChartReading
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckSum
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter

/-!
# The outer part of a strip on a long neck

Where one point of a tuple of the model is inside `‖ζ‖ < t ^ 3`, the others outside, and the sum
in the torus is near the cross, the point inside is on the piece of the torus and the split path
is the product of the path of the surface with `i`.  So the tuple of the other points of a disc of
the model solves the equation of the surface there, keeps to its tori and has the old generators
as its limits, and its Dirichlet integral is bounded by the area of the disc with a constant that
depends on neither the parameter nor the disc.

## Main results

* `FloerAnalysis.Stab.mem_points_outerPart_iff`: the points are kept.
* `FloerAnalysis.Stab.IsNeckModel.tendsto_outerPart`: the limits.
* `FloerAnalysis.Stab.IsNeckModel.isStripSolution_outerPart`: the equation.
* `FloerAnalysis.Stab.exists_forall_lintegral_outerPart_le`: the bound.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Stab

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ}
  {K : ℝ≥0} {χ : AngleTorus → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- The outer piece of a neck is holomorphic both ways. -/
theorem contMDiffOn_outerPiece {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (c c₀ : BoundaryCoordinates X 1) (ρ : ℝ) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (outerPiece c c₀ ρ) (outerPiece c c₀ ρ).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (outerPiece c c₀ ρ).symm (outerPiece c c₀ ρ).target :=
  ⟨(contMDiffOn_oldMap c).1.mono inter_subset_left,
    (contMDiffOn_oldMap c).2.mono fun _ hy => (mem_outerPiece_target.1 hy).2⟩

section Geometry

variable (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

/-- The radii of the neck are apart. -/
theorem IsNeckModel.pow_bounds :
    4 * t ^ 20 ≤ t ^ 3 ∧ t ^ 3 < 4 ∧ 2 * t ^ 5 ≤ t ^ 3 ∧ 4 * t ^ 20 ≤ t ^ 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM.radii
  have h6 := hM.four_mul_le
  have h7 := pow_pos hM.pos 5
  exact ⟨by linarith, by linarith, by linarith, h6⟩

/-- A point off the disc of the coordinate is on the outer piece. -/
theorem IsNeckModel.mem_outerPiece_source_of_notMem {x : D.Surface}
    (hx : x ∉ (S.coord.coord 0).source) : x ∈ (outerPiece c S.coord (t ^ 3)).source :=
  (hM.shrunk.mem_outerPiece_source hM.pow_bounds.1 hM.pow_bounds.2.1).2 fun h => hx h.1

/-- The outer piece is outside the disc of radius two of the shrunk coordinate. -/
theorem IsNeckModel.notMem_disc_of_mem_outerPiece {x : D.Surface}
    (hx : x ∈ (outerPiece c S.coord (t ^ 3)).source) : x ∉ (c.coord 0).symm '' ball 0 2 := by
  rintro ⟨w, hw, rfl⟩
  have hwt : w ∈ (c.coord 0).target := hc ▸ ball_subset_ball (by norm_num) hw
  have hs := (c.coord 0).map_target hwt
  refine (hM.shrunk.mem_outerPiece_source hM.pow_bounds.1 hM.pow_bounds.2.1).1 hx
    ⟨((hM.shrunk.mem_source _).1 hs).1, ?_⟩
  rw [hM.shrunk.coord_eq _ hs, (c.coord 0).right_inv hwt, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_pos hM.pos 20).le]
  rw [mem_ball_zero_iff] at hw
  nlinarith [hM.pow_bounds.1, pow_pos hM.pos 20]

/-- The sum of a product tuple is the pinch of the point inside. -/
theorem IsNeckModel.torusSum_eq_pinchMap {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).target) :
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y =
      pinchMap c (neckFunction S.coord β (t ^ 20))
        ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).symm y).2 := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord (t ^ 3))
  nth_rw 1 [← Φ.right_inv hy]
  exact hM.torusSum_split (Φ.map_target hy)

/-- With the sum near the cross the point inside is on the piece of the torus, and the cut-off is
one there when it is one near the cross. -/
theorem IsNeckModel.torusFunction_eq_one (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).target)
    (hs : torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∈ crossNbhd (1 / 2)) :
    ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).symm y).2 ∈ (newMap c).target ∧
      torusFunction c χ
        ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).symm y).2 = 1 := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord (t ^ 3))
  rw [hM.torusSum_eq_pinchMap hy] at hs
  set q := (Φ.symm y).2
  have hq : q ∈ (newMap c).target := by
    by_contra hq
    refine disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) ?_ hs
    rw [pinchMap, if_neg hq]
    refine (torusCoordinates.coord 0).map_target ?_
    rw [torusCoordinates_target, mem_ball_zero_iff]
    exact (hM.shrunk.isPinchFunction hM.cutoff hM.pow_bounds.2.2.2).norm_lt _
      ((oldMap c).map_target ((mem_oldMap_target_or c q).resolve_right hq))
  refine ⟨hq, ?_⟩
  rw [pinchMap, if_pos hq] at hs
  rw [torusFunction, if_pos hq]
  obtain ⟨z, hz, hze⟩ := hs
  exact hχ _ ⟨z, hz.imp (lt_trans · (by norm_num)) (lt_trans · (by norm_num)), hze⟩

/-- A tuple of the surface off the disc and a point of the torus split as they are. -/
theorem IsNeckModel.gluePoint_mem_target {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ a ∈ points x, a ∉ (S.coord.coord 0).source) {e : ModelSurface c}
    (he : e ∈ (newMap c).target) :
    gluePoint (oldPiece c) (x, e) ∈
      (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).target ∧
      (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).symm (gluePoint (oldPiece c) (x, e)) =
            (x, e) := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord (t ^ 3))
  have hp : (x, e) ∈ Φ.source := (mem_splitChart_source _ _ _).2
    ⟨fun a ha => hM.mem_outerPiece_source_of_notMem (hx a ha), Or.inl he⟩
  have h : Φ (x, e) = gluePoint (oldPiece c) (x, e) := rfl
  rw [← h]
  exact ⟨Φ.map_source hp, Φ.left_inv hp⟩

/-- A generator of the model splits into the old one and the crossing. -/
theorem IsNeckModel.modelGenerator_mem_target (x : D.Generator) :
    (modelGenerator hc hdis x).1 ∈
      (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).target ∧
      (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).symm (modelGenerator hc hdis x).1 =
            (x.1, newMap c (AngleTorus.mk 1 1)) := by
  rw [coe_modelGenerator]
  refine hM.gluePoint_mem_target (fun a ha => ?_) ((newMap c).map_source ?_)
  · obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx] at ha
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨s, hs⟩ := hp k
    exact fun h => disjoint_left.1 S.disjoint h (Or.inl (Or.inl (mem_iUnion.2 ⟨k, s, hs⟩)))
  · rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source 1).1

/-- A tuple of a torus of the model splits into a tuple of the old torus and a point of the torus.
  -/
theorem IsNeckModel.symm_mem_torus {γ : Fin D.d → Circle → D.Surface}
    {δ : Circle → AngleTorus} (hγ : ∀ i s, γ i s ∉ (S.coord.coord 0).source)
    (hδ : ∀ s, δ s ∉ (torusCoordinates.coord 0).source)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ torus (fun i => range (modelCircles D c γ δ i))) :
    y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).target ∧
      ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).symm y).1 ∈ torus (range ∘ γ) := by
  rw [torus_modelCircles, torus_cons] at hy
  obtain ⟨⟨x, e⟩, ⟨hx, s, rfl⟩, rfl⟩ := hy
  have hoff : ∀ a ∈ points x, a ∉ (S.coord.coord 0).source := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨r, hr⟩ := hp k
    exact hr ▸ hγ k r
  have h := hM.gluePoint_mem_target hoff (e := newMap c (δ s)) ((newMap c).map_source
    (by rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (hδ s)))
  exact ⟨h.1, (congrArg Prod.fst h.2).symm ▸ hx⟩

omit hM in
/-- **The points** of the outer piece are kept. -/
theorem mem_points_outerPart_iff
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)} (hy : y ∈
      (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).target)
    {q : D.Surface} (hq : q ∈ (outerPiece c S.coord (t ^ 3)).source) :
    oldMap c q ∈ points y ↔ q ∈ points
      ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).symm y).1 := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord (t ^ 3))
  have hp := Φ.map_target hy
  rw [splitChart_source] at hp
  conv_lhs => rw [← Φ.right_inv hy]
  exact mem_points_gluePoint_iff (disjoint_outerPiece_innerSide c S.coord (t ^ 3)) hp hq

/-- **The limits** of the outer part are the old generators. -/
theorem IsNeckModel.tendsto_outerPart {α : Type*} {l : Filter α}
    {v : α → SymmetricProductSpace (ModelSurface c) (D.d + 1)} {x : D.Generator}
    (hv : Tendsto v l (𝓝 (modelGenerator hc hdis x).1)) :
    Tendsto (fun a =>
      ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
        (disjoint_outerPiece_innerSide c S.coord _)).symm (v a)).1) l (𝓝 x.1) := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord (t ^ 3))
  obtain ⟨hm, he⟩ := hM.modelGenerator_mem_target x
  have h := ((Φ.continuousAt_symm hm).tendsto.comp hv).fst_nhds
  rwa [he] at h

/-- **The equation.**  On an open set where one point of the strip is inside and the sum is near
the cross, the outer part is a strip solution of the diagram. -/
theorem IsNeckModel.isStripSolution_outerPart (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1)
    {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1)} {U : Set (ℝ × ℝ)}
    (hv : IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) U v)
    (hmem : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      v z ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).target ∧
        torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (v z) ∈ crossNbhd (1 / 2)) :
    IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (fun z => J z.1) U
      (fun z =>
        ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord _)
          (disjoint_outerPiece_innerSide c S.coord _)).symm (v z)).1) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c S.coord (t ^ 3)
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hoff : ∀ a ∈ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper,
      a ∉ (S.coord.coord 0).source := fun a ha h => disjoint_left.1 S.disjoint h (Or.inl ha)
  exact isStripSolution_split _ _ _ hf hf' hv (fun z hz => (hmem z hz).1)
    (fun s hs y hy => hM.eq_split s hs y hy)
    (fun s hs x => ⟨ContinuousLinearMap.ext fun v : Fin D.d → ℂ => S.good.1.1.1 s hs x v,
      (isUnit_scaling hdiag hg S.good.1 hs (t := 1) ⟨zero_le_one, le_rfl⟩ x).1⟩)
    (fun z hz => by
      have hzS : z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
      exact (hM.torusFunction_eq_one hχ (hmem z hzS).1 (hmem z hzS).2).2)
    (fun y hy _ => (hM.symm_mem_torus (γ := D.upper) (δ := torusUpper)
      (fun i s => hoff _ (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)))
      (fun s => (mk_notMem_torusCoord_source s).2) hy).2)
    (fun y hy _ => (hM.symm_mem_torus (γ := D.lower) (δ := torusLower)
      (fun i s => hoff _ (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)))
      (fun s => (mk_notMem_torusCoord_source s).1) hy).2)

/-- A disc of the path of the model read on the strip is a strip solution. -/
theorem IsNeckModel.isStripSolution_stripForm {x y : (modelDiagram D c hc hdis).Generator}
    {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ) :
    IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ
        (stripForm u) := by
  obtain ⟨-, hW, -, hhol⟩ := hu
  exact FloerAnalysis.isStripSolution_stripForm hM.isPath.1.1 hW hhol
    (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A' hM.isPath hW hhol).1

end Geometry

/-- The tuples with a repeated point on the strip of a disc are few: countably many times. -/
theorem countable_setOf_not_nodup_stripForm {D : PointedDiagram} (A : AnalyticData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) :
    {w : ℂ | Complex.equivRealProdCLM w ∈ Pinch.openStrip ∧
      ¬ (points (stripForm u (Complex.equivRealProdCLM w))).Nodup}.Countable := by
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hfin := finite_diagonalPreimage hV hdiag hJ.2.1 hT hu
  have hre : ∀ w : ℂ, Complex.equivRealProdCLM w ∈ Pinch.openStrip → w.re ∈ Ioo (0 : ℝ) 1 :=
    fun w hw => by simpa using hw.1
  refine MapsTo.countable_of_injOn (f := HeegaardFloer.stripMap) (fun w hw => ?_)
    (fun a ha b hb h => ?_) hfin.countable
  · refine ⟨StripDisc.stripMap_mem_ball (hre w hw.1), ?_⟩
    have h := hw.2
    rwa [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply] at h
  · rw [← stripInv_stripMap (Ioo_subset_Icc_self (hre a ha.1)),
      ← stripInv_stripMap (Ioo_subset_Icc_self (hre b hb.1)), h]

/-- **The Dirichlet integral of the outer part** in a normed space is at most a constant times the
area of the disc of the model; the constant depends on neither the model nor the disc. -/
theorem exists_forall_lintegral_outerPart_le (S : StabSetup D A J) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ)
      (O : Set (SymmetricProductSpace D.Surface D.d)) (t : ℝ)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ → (∀ e ∈ crossNbhd (3 / 2), χ e = 1) →
      ∀ (x y : (modelDiagram D c hc hdis).Generator)
        (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ,
      ∀ U : Set (ℝ × ℝ), IsOpen U →
      (∀ z ∈ U ∩ Pinch.openStrip,
        stripForm u z ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
          (isOpen_innerSide c S.coord (t ^ 3))
          (disjoint_outerPiece_innerSide c S.coord (t ^ 3))).target ∧
        torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z) ∈
          crossNbhd (1 / 2)) →
      ∫⁻ z in U ∩ Pinch.openStrip, ENNReal.ofReal (‖fderiv ℝ (e ∘ fun z =>
          ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
            (isOpen_innerSide c S.coord (t ^ 3))
            (disjoint_outerPiece_innerSide c S.coord (t ^ 3))).symm (stripForm u z)).1) z‖ ^ 2) ≤
        C * ∫⁻ z in Complex.equivRealProdCLM ⁻¹' (U ∩ Pinch.openStrip),
          ENNReal.ofReal (areaDensity A'.metric (stripForm u ∘ Complex.equivRealProdCLM) z) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC0, hC⟩ := exists_forall_sq_norm_fderiv_le G hV hdiag hg S.good.1 he
  refine ⟨C.toNNReal, ?_⟩
  intro B K χ O t c hc hdis β A' J' Θ hM hχ x y φ u hu U hU hmem
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord (t ^ 3))
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c S.coord (t ^ 3)
  set v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1) := stripForm u
  have hv := (hM.isStripSolution_stripForm hu).mono hU (subset_univ _)
  have hR : MeasurableSet (Complex.equivRealProdCLM ⁻¹' (U ∩ Pinch.openStrip)) :=
    ((hU.inter (isOpen_Ioo.prod isOpen_univ)).preimage
      Complex.equivRealProdCLM.continuous).measurableSet
  have hvol : MeasurePreserving Complex.equivRealProdCLM :=
    Complex.volume_preserving_equiv_real_prod
  have hemb : MeasurableEmbedding Complex.equivRealProdCLM :=
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding
  rw [← hvol.setLIntegral_comp_preimage_emb hemb]
  change _ ≤ ENNReal.ofReal C * _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' hR ?_
  filter_upwards [(countable_setOf_not_nodup_stripForm A' hM.isPath hu).ae_notMem volume]
    with w hwn hw
  set z := Complex.equivRealProdCLM w
  have hn : (points (v z)).Nodup := not_not.1 fun h => hwn ⟨hw.2, h⟩
  obtain ⟨hz, hsum⟩ := hmem z hw
  have hre : z.1 = w.re := by simp [z]
  have hwre : w.re ∈ Icc (0 : ℝ) 1 := hre ▸ Ioo_subset_Icc_self hw.2.1
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) v z :=
    hv.mdifferentiableAt hw
  have hdC : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (v ∘ Complex.equivRealProdCLM) w :=
    hd.comp w Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have heq : (show Fin (D.d + 1) → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (v ∘ Complex.equivRealProdCLM) w (1 : ℂ)) +
      (show Fin (D.d + 1) → ℂ from J' z.1 (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (v ∘ Complex.equivRealProdCLM) w Complex.I)) = 0 := by
    rw [mfderiv_comp_equivRealProd_apply hd, mfderiv_comp_equivRealProd_apply hd,
      show Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp,
      show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp]
    exact hv.equation z hw
  obtain ⟨hout, hinn⟩ := split_equation _ _ _ hf hf' hdC hz
    (hM.eq_split z.1 (hre ▸ hwre) _ hz) heq
  have hle := areaDensity_split_le _ _ _ hf hf' (g := A.metric) (g' := A'.metric)
    (fun a ha ξ ζ => hM.metric_eq a (hM.notMem_disc_of_mem_outerPiece ha) ξ ζ) hdC hz hinn
  have hone := (hM.torusFunction_eq_one hχ hz hsum).2
  obtain ⟨h0, hbound⟩ := hC (fun z => (Φ.symm (v z)).1) w
    (torusFunction c χ (Φ.symm (v z)).2) (hone.symm ▸ ⟨zero_le_one, le_rfl⟩) hwre
    (mfderiv_eq_splitDeriv _ _ _ hf hf' hd hz).1 ((nodup_split_iff _ _ _ hz).1 hn) (hre ▸ hout)
  rw [← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_left hle hC0))

end FloerAnalysis.Stab

end
