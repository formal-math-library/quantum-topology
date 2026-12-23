import Canon.Geometry.Manifold.Bordism.OpenClosed.Widening.ExampleSlidSquare


noncomputable section

namespace StackedStripsGluing

open Set Topology Manifold SquareTwoBordism ColouredUnitSquare SlidSquareEquivalence Filter
open scoped ContDiff

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def vertLocal (σ : unitInterval → unitInterval) (φ : ℝ → ℝ) (x : Sq) (w : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![w 0, chartCoord (tc (sqMap id σ x)) (φ (chartCoord (tc x) (w 1)))]

theorem writtenInExtChartAt_vert (σ : unitInterval → unitInterval) (φ : ℝ → ℝ)
    (hσ : ∀ t, (σ t : ℝ) = φ t) (x : Sq) :
    writtenInExtChartAt (𝓠 2) (𝓠 2) x (sqMap id σ) =ᶠ[𝓝[range (𝓠 2)] (extChartAt (𝓠 2) x x)]
      vertLocal σ φ x := by
  have hr : range (𝓠 2) = {y : ℝ² | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  have hopen : IsOpen {w : ℝ² | w 0 < 1 ∧ w 1 < 1} :=
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (𝓠 2) x ∈ {w : ℝ² | w 0 < 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    exact ⟨chartCoord_self_lt_one _, chartCoord_self_lt_one _⟩
  filter_upwards [inter_mem_nhdsWithin (range (𝓠 2)) (hopen.mem_nhds hz),
    self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.1.le hw.2.2.le, extend_chartAt_apply]
  ext i
  fin_cases i
  · simp [vertLocal, sc, pt, sqMap, chartCoord_invol]
  · simp only [vertLocal]
    simp [tc, pt, sqMap, hσ]

def vertSlope (σ : unitInterval → unitInterval) (φ' : ℝ) (x : Sq) : ℝ :=
  sgn (tc (sqMap id σ x)) * (φ' * sgn (tc x))

theorem mfderiv_vert (σ : unitInterval → unitInterval) (φ : ℝ → ℝ) (φ' : ℝ)
    (hσ : ∀ t, (σ t : ℝ) = φ t) (hsm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σ) (x : Sq)
    (hφ : HasDerivAt φ φ' (tc x)) :
    (mfderiv (𝓠 2) (𝓠 2) (sqMap id σ) x : ℝ² →L[ℝ] ℝ²) =
      diagonalMap ![1, vertSlope σ φ' x] := by
  have hmd : MDifferentiableAt (𝓠 2) (𝓠 2) (sqMap id σ) x :=
    (contMDiff_sqMap contMDiff_id hsm).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hc := writtenInExtChartAt_vert σ φ hσ x
  have hz : extChartAt (𝓠 2) x x 1 = chartCoord (tc x) (tc x) := by
    show (chartAt (EuclideanQuadrant 2) x).extend (𝓠 2) x 1 = _
    rw [extend_chartAt_apply]
    simp
  have hr : chartCoord (tc x) (chartCoord (tc x) (tc x)) = tc x := chartCoord_invol _ _
  have hφ' : HasDerivAt φ φ' (chartCoord (tc x) (chartCoord (tc x) (tc x))) := by
    rw [hr]
    exact hφ
  have hd : HasDerivAt (fun r => chartCoord (tc (sqMap id σ x)) (φ (chartCoord (tc x) r)))
      (vertSlope σ φ' x) (extChartAt (𝓠 2) x x 1) := by
    rw [hz]
    have := HasDerivAt.comp _ (hasDerivAt_chartCoord (tc (sqMap id σ x)) _)
      (HasDerivAt.comp _ hφ' (hasDerivAt_chartCoord (tc x) (chartCoord (tc x) (tc x))))
    exact this
  have hf : HasFDerivWithinAt (vertLocal σ φ x) (diagonalMap ![1, vertSlope σ φ' x])
      (range (𝓠 2)) (extChartAt (𝓠 2) x x) := by
    refine hasFDerivWithinAt_euclidean.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine HasFDerivWithinAt.congr_fderiv (f' := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) ?_ ?_
      · exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.hasFDerivWithinAt
      · exact ContinuousLinearMap.ext fun w => by simp [diagonalMap_apply]
    · have := HasDerivAt.comp_hasFDerivAt (extChartAt (𝓠 2) x x) hd
        (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt
      refine HasFDerivWithinAt.congr_fderiv this.hasFDerivWithinAt ?_
      exact ContinuousLinearMap.ext fun w => by simp [diagonalMap_apply]
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((𝓠 2).uniqueDiffOn _ (mem_range_self _))

theorem signs_vert (σ : unitInterval → unitInterval) (φ' : ℝ) (x : Sq) :
    (((∏ i, chartSigns (sqMap id σ x) i)⁻¹ : ℝˣ) : ℝ) * vertSlope σ φ' x =
      (((∏ i, chartSigns x i)⁻¹ : ℝˣ) : ℝ) * φ' := by
  simp only [Fin.prod_univ_two, chartSigns, vertSlope, sgn, chartSign]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  show (((if ((sc x : unitInterval) : ℝ) < 1 then 1 else -1 : ℝˣ) *
      (if ((σ (tc x) : unitInterval) : ℝ) < 1 then 1 else -1 : ℝˣ))⁻¹ : ℝˣ) *
      ((if ((σ (tc x) : unitInterval) : ℝ) < 1 then 1 else -1) *
        (φ' * (if ((tc x : unitInterval) : ℝ) < 1 then 1 else -1))) = _
  split_ifs <;> simp

theorem isPreservedBy_vert (σ : unitInterval → unitInterval) (φ φ' : ℝ → ℝ)
    (hσ : ∀ t, (σ t : ℝ) = φ t) (hsm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σ)
    (hφ : ∀ t : unitInterval, HasDerivAt φ (φ' t) t) (hpos : ∀ t : unitInterval, 0 < φ' t) :
    ColouredUnitSquare.orientation.IsPreservedBy ColouredUnitSquare.orientation
      (sqMap id σ) := by
  intro x b b' hb
  let bb : Module.Basis (Fin 2) ℝ ℝ² := b
  let bb' : Module.Basis (Fin 2) ℝ ℝ² := b'
  change bb.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔
    bb'.orientation = (stdBasis.unitsSMul (chartSigns (sqMap id σ x))).orientation
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, eq_comm,
    Module.Basis.orientation_eq_iff_det_pos]
  have hb' : ⇑bb' = fun i => diagonalMap ![1, vertSlope σ (φ' (tc x)) x] (bb i) :=
    funext fun i => by
      rw [← mfderiv_vert σ φ (φ' (tc x)) hσ hsm x (hφ (tc x))]
      exact hb i
  rw [hb', Module.Basis.det_unitsSMul, Module.Basis.det_unitsSMul, AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, det_diagonalMap, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    signs_vert, mul_comm _ (φ' (tc x)), mul_assoc]
  have hd := hpos (tc x)
  exact ⟨fun h => mul_pos hd h, fun h => pos_of_mul_pos_right h hd.le⟩

theorem isPreservedBy_lowerHalf :
    ColouredUnitSquare.orientation.IsPreservedBy ColouredUnitSquare.orientation lowerHalf :=
  isPreservedBy_vert σLow (fun r => r / 2) (fun _ => 1 / 2) (fun _ => rfl) contMDiff_σLow
    (fun t => (hasDerivAt_id (t : ℝ)).div_const 2) (fun _ => by norm_num)

theorem isPreservedBy_upperHalf :
    ColouredUnitSquare.orientation.IsPreservedBy ColouredUnitSquare.orientation upperHalf :=
  isPreservedBy_vert σUp (fun r => (1 + r) / 2) (fun _ => 1 / 2) (fun _ => rfl) contMDiff_σUp
    (fun t => by simpa using ((hasDerivAt_id (t : ℝ)).const_add 1).div_const 2)
    (fun _ => by norm_num)


theorem mem_interval (p : ℝ²) :
    p ∈ stdOneManifold 0 ![1] ↔ p 1 = 0 ∧ 3 / 4 ≤ p 0 ∧ p 0 ≤ 5 / 4 := by
  simp only [stdOneManifold, mem_iUnion, Fin.exists_fin_one]
  simp
  norm_num
  intro _ _
  constructor <;> intro h <;> linarith

def intervalCoord (p : stdOneManifold 0 ![1]) : unitInterval :=
  projIcc 0 1 zero_le_one (2 * (p.1 0 - 3 / 4))

def topChart (p : stdOneManifold 0 ![1]) : Sq := pt (intervalCoord p) 1

def bottomChart (p : stdOneManifold 0 ![1]) : Sq := pt (intervalCoord p) 0

theorem exists_intervalCoord (s : unitInterval) :
    ∃ p : stdOneManifold 0 ![1], intervalCoord p = s := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hp : (!₂[(s : ℝ) / 2 + 3 / 4, 0] : ℝ²) ∈ stdOneManifold 0 ![1] := by
    rw [mem_interval]
    refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith
  refine ⟨⟨_, hp⟩, Subtype.ext ?_⟩
  simp only [intervalCoord]
  rw [show 2 * ((!₂[(s : ℝ) / 2 + 3 / 4, 0] : ℝ²) 0 - 3 / 4) = s by simp; ring]
  rw [Set.projIcc_of_mem _ s.2]

theorem range_topChart : range topChart = tEdge 1 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro hx
    obtain ⟨p, hp⟩ := exists_intervalCoord (sc x)
    refine ⟨p, ext_coord (by rw [← hp]; rfl) ?_⟩
    show ((1 : unitInterval) : ℝ) = tc x
    rw [show tc x = 1 from hx]

theorem range_bottomChart : range bottomChart = tEdge 0 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro hx
    obtain ⟨p, hp⟩ := exists_intervalCoord (sc x)
    refine ⟨p, ext_coord (by rw [← hp]; rfl) ?_⟩
    show ((0 : unitInterval) : ℝ) = tc x
    rw [show tc x = 0 from hx]

theorem seam : lowerHalf ∘ topChart = upperHalf ∘ bottomChart := by
  funext p
  refine ext_coord rfl ?_
  show ((1 : unitInterval) : ℝ) / 2 = (1 + ((0 : unitInterval) : ℝ)) / 2
  norm_num

theorem range_inter : range lowerHalf ∩ range upperHalf = range (lowerHalf ∘ topChart) := by
  rw [range_lowerHalf_inter_range_upperHalf, range_comp, range_topChart]

theorem face_zero_glued :
    face0 = lowerHalf '' (face0 \ range topChart) ∪ upperHalf '' (face0 \ range bottomChart) := by
  rw [range_topChart, range_bottomChart]
  ext y
  constructor
  · rintro (hy | hy)
    · left
      refine ⟨y, ⟨Or.inl hy, fun h => ?_⟩, ?_⟩
      · have h1 : tc y = 1 := h
        rw [show tc y = 0 from hy] at h1
        exact zero_ne_one h1
      · refine ext_coord rfl ?_
        show (tc y : ℝ) / 2 = tc y
        rw [show tc y = 0 from hy]
        simp
    · right
      refine ⟨y, ⟨Or.inr hy, fun h => ?_⟩, ?_⟩
      · have h0 : tc y = 0 := h
        rw [show tc y = 1 from hy] at h0
        exact zero_ne_one h0.symm
      · refine ext_coord rfl ?_
        show (1 + (tc y : ℝ)) / 2 = tc y
        rw [show tc y = 1 from hy]
        norm_num
  · rintro (⟨x, ⟨hx | hx, hx'⟩, rfl⟩ | ⟨x, ⟨hx | hx, hx'⟩, rfl⟩)
    · left
      show σLow (tc x) = 0
      rw [show tc x = 0 from hx]
      exact σLow_zero
    · exact absurd hx hx'
    · exact absurd hx hx'
    · right
      show σUp (tc x) = 1
      rw [show tc x = 1 from hx]
      exact σUp_one

theorem face_one_glued : face1 = lowerHalf '' face1 ∪ upperHalf '' face1 := by
  ext y
  constructor
  · intro hy
    have h : y ∈ range lowerHalf ∪ range upperHalf := by
      rw [range_lowerHalf_union_range_upperHalf]
      exact mem_univ y
    rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨x, hy, rfl⟩
    · exact Or.inr ⟨x, hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hx
    · exact hx

theorem stacked_gluing_clauses {S : Type} (a b : S) :
    ContMDiff (𝓠 2) (𝓠 2) ∞ lowerHalf ∧ IsClosedEmbedding lowerHalf ∧
      (∀ x, Function.Injective (mfderiv (𝓠 2) (𝓠 2) lowerHalf x)) ∧
    ContMDiff (𝓠 2) (𝓠 2) ∞ upperHalf ∧ IsClosedEmbedding upperHalf ∧
      (∀ x, Function.Injective (mfderiv (𝓠 2) (𝓠 2) upperHalf x)) ∧
    (square a b).orientation.IsPreservedBy (square a b).orientation lowerHalf ∧
      (square a b).orientation.IsPreservedBy (square a b).orientation upperHalf ∧
    range lowerHalf ∪ range upperHalf = univ ∧
      range lowerHalf ∩ range upperHalf = range (lowerHalf ∘ topChart) ∧
      lowerHalf ∘ topChart = upperHalf ∘ bottomChart ∧
    (square a b).faces.face 0 = lowerHalf '' ((square a b).faces.face 0 \ range topChart) ∪
      upperHalf '' ((square a b).faces.face 0 \ range bottomChart) ∧
    (square a b).faces.face 1 =
      lowerHalf '' (square a b).faces.face 1 ∪ upperHalf '' (square a b).faces.face 1 ∧
    (∀ (x : (square a b).faces.face 1) (y : (square a b).faces.face 1), x.1 = lowerHalf y.1 →
      (square a b).colouring (.mk x) = (square a b).colouring (.mk y)) ∧
    ∀ (x : (square a b).faces.face 1) (y : (square a b).faces.face 1), x.1 = upperHalf y.1 →
      (square a b).colouring (.mk x) = (square a b).colouring (.mk y) :=
  ⟨contMDiff_lowerHalf, isClosedEmbedding_lowerHalf, injective_mfderiv_lowerHalf,
    contMDiff_upperHalf, isClosedEmbedding_upperHalf, injective_mfderiv_upperHalf,
    isPreservedBy_lowerHalf, isPreservedBy_upperHalf, range_lowerHalf_union_range_upperHalf,
    range_inter, seam, face_zero_glued, face_one_glued,
    fun x y h => colouring_eq_of_sc a b y x (by rw [h]; rfl),
    fun x y h => colouring_eq_of_sc a b y x (by rw [h]; rfl)⟩


theorem isClopen_face0_tEdge {a b : unitInterval} (hab : a ≠ b)
    (hcov : ∀ x : janichStructure.face 0, tc x.1 = a ∨ tc x.1 = b) :
    IsClopen (((↑) : janichStructure.face 0 → Sq) ⁻¹' tEdge a) := by
  have hc : Continuous fun x : janichStructure.face 0 => tc x.1 :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have he : ((↑) : janichStructure.face 0 → Sq) ⁻¹' tEdge a = {x | tc x.1 = b}ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h h'
      exact hab ((show tc x.1 = a from h).symm.trans h')
    · intro h
      exact (hcov x).resolve_right h
  rw [he]
  exact (isClosed_eq hc continuous_const).isOpen_compl

def inverseChart (x : Sq) : ℝ² := !₂[(sc x : ℝ) / 2 + 3 / 4, 0]

theorem contMDiff_inverseChart : ContMDiff (𝓠 2) (𝓡 2) ∞ inverseChart := by
  have h1 : ContMDiff (𝓠 2) 𝓘(ℝ, ℝ) ∞ (fun x : Sq => (sc x : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp (contMDiff_fst.comp contMDiff_toProd)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => (!₂[r / 2 + 3 / 4, 0] : ℝ²)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using (contDiff_id.div_const (2 : ℝ)).add contDiff_const
    · simp
      exact contDiff_const
  exact h2.contMDiff.comp h1

theorem intervalCoord_val (p : stdOneManifold 0 ![1]) :
    (intervalCoord p : ℝ) = 2 * (p.1 0 - 3 / 4) := by
  have hp := (mem_interval p.1).1 p.2
  have hm : 2 * (p.1 0 - 3 / 4) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  simp only [intervalCoord]
  rw [Set.projIcc_of_mem _ hm]

theorem inverseChart_apply (p : stdOneManifold 0 ![1]) (t : unitInterval) :
    inverseChart (pt (intervalCoord p) t) = p := by
  have hp := (mem_interval p.1).1 p.2
  have hc := intervalCoord_val p
  ext i
  fin_cases i
  · show (!₂[(intervalCoord p : ℝ) / 2 + 3 / 4, 0] : ℝ²) 0 = p.1 0
    rw [hc]
    simp
  · show (!₂[(intervalCoord p : ℝ) / 2 + 3 / 4, 0] : ℝ²) 1 = p.1 1
    simp [hp.1]

theorem topChart_clauses {S : Type} (a b : S) :
    range topChart ⊆ (square a b).faces.face 0 ∧
    IsClopen (((↑) : (square a b).faces.face 0 → (square a b).carrier) ⁻¹' range topChart) ∧
    range topChart = range topChart ∧
    ∃ Ψ : (square a b).carrier → ℝ², ContMDiffOn (𝓠 2) (𝓡 2) ∞ Ψ (range topChart) ∧
      ∀ p, Ψ (topChart p) = p := by
  refine ⟨?_, ?_, rfl, inverseChart, contMDiff_inverseChart.contMDiffOn,
    fun p => inverseChart_apply p 1⟩
  · rw [range_topChart]
    exact fun x hx => Or.inr hx
  · have h := isClopen_face0_tEdge (a := 1) (b := 0) one_ne_zero fun x => x.2.symm
    rw [← range_topChart] at h
    exact h

theorem bottomChart_clauses {S : Type} (a b : S) :
    range bottomChart ⊆ (square a b).faces.face 0 ∧
    IsClopen (((↑) : (square a b).faces.face 0 → (square a b).carrier) ⁻¹' range bottomChart) ∧
    range bottomChart = range bottomChart ∧
    ∃ Ψ : (square a b).carrier → ℝ², ContMDiffOn (𝓠 2) (𝓡 2) ∞ Ψ (range bottomChart) ∧
      ∀ p, Ψ (bottomChart p) = p := by
  refine ⟨?_, ?_, rfl, inverseChart, contMDiff_inverseChart.contMDiffOn,
    fun p => inverseChart_apply p 0⟩
  · rw [range_bottomChart]
    exact fun x hx => Or.inl hx
  · have h := isClopen_face0_tEdge (a := 0) (b := 1) zero_ne_one fun x => x.2
    rw [← range_bottomChart] at h
    exact h


def edgeMap (t : unitInterval) (q : ℝ²) : Sq :=
  pt (projIcc 0 1 zero_le_one (2 * (q 0 - 3 / 4))) t

theorem extend_edge_eq (t : unitInterval) (c : Sq) (q : ℝ²) (hq : q ∈ stdOneManifold 0 ![1]) :
    Function.extend Subtype.val (fun p : stdOneManifold 0 ![1] => pt (intervalCoord p) t)
      (fun _ => c) q = edgeMap t q :=
  Subtype.val_injective.extend_apply (fun p : stdOneManifold 0 ![1] => pt (intervalCoord p) t)
    (fun _ => c) ⟨q, hq⟩

theorem mapsTo_interval :
    MapsTo (fun q : ℝ² => 2 * (q 0 - 3 / 4)) (stdOneManifold 0 ![1]) (Icc 0 1) := by
  intro q hq
  have h := (mem_interval q).1 hq
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

theorem contMDiffWithinAt_edgeMap (t : unitInterval) (q : ℝ²)
    (hq : q ∈ stdOneManifold 0 ![1]) :
    ContMDiffWithinAt (𝓡 2) (𝓠 2) ∞ (edgeMap t) (stdOneManifold 0 ![1]) q := by
  have h0 : ContDiff ℝ ∞ (fun q : ℝ² => q 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  have ha : ContMDiffWithinAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ² => 2 * (q 0 - 3 / 4))
      (stdOneManifold 0 ![1]) q :=
    ((contDiff_const.mul (h0.sub contDiff_const)).contMDiff q).contMDiffWithinAt
  have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1)
      (2 * (q 0 - 3 / 4)) :=
    contMDiffOn_projIcc _ (mapsTo_interval hq)
  have h2 : ContMDiffWithinAt (𝓡 2) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞
      (fun q : ℝ² => (projIcc (0 : ℝ) 1 zero_le_one (2 * (q 0 - 3 / 4)), t))
      (stdOneManifold 0 ![1]) q :=
    (hp.comp q ha mapsTo_interval).prodMk contMDiffWithinAt_const
  exact contMDiff_ofProd.contMDiffAt.comp_contMDiffWithinAt q h2

theorem contMDiffWithinAt_extend_edge (t : unitInterval) (c : Sq)
    (p : stdOneManifold 0 ![1]) :
    ContMDiffWithinAt (𝓡 2) (𝓠 2) ∞
      (Function.extend Subtype.val (fun p : stdOneManifold 0 ![1] => pt (intervalCoord p) t)
        fun _ => c) (stdOneManifold 0 ![1]) p :=
  (contMDiffWithinAt_edgeMap t p.1 p.2).congr (fun q hq => extend_edge_eq t c q hq)
    (extend_edge_eq t c p.1 p.2)

theorem segment_subset_interval (p y : ℝ²) (hp : p ∈ stdOneManifold 0 ![1])
    (hy : y ∈ stdOneManifold 0 ![1]) : segment ℝ p y ⊆ stdOneManifold 0 ![1] := by
  have hpB := (mem_interval p).1 hp
  have hyB := (mem_interval y).1 hy
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_interval]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpB.1, hyB.1, mul_zero, add_zero]
  refine ⟨trivial, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hpB.2.1 ha, mul_le_mul_of_nonneg_left hyB.2.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hpB.2.2 ha, mul_le_mul_of_nonneg_left hyB.2.2 hb]

theorem hasFDerivAt_diagonalMap_add (v x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => diagonalMap ![2, 0] q + v)
      (diagonalMap ![2, 0]) x :=
  (diagonalMap ![2, 0]).hasFDerivAt.add_const v

theorem eqOn_of_hasFDerivWithinAt {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f' g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : HasFDerivWithinAt f f' s x) (h2 : HasFDerivWithinAt f g' s x) :
    EqOn f' g' (tangentConeAt ℝ s x) :=
  h1.unique_on h2

theorem mfderivWithin_edge (t : unitInterval) (F : ℝ² → Sq) (p : ℝ²)
    (hp : p ∈ stdOneManifold 0 ![1]) (hF : ∀ q ∈ stdOneManifold 0 ![1], F q = edgeMap t q)
    (hp1 : 2 * (p 0 - 3 / 4) < 1) (y : ℝ²) (hy : y ∈ stdOneManifold 0 ![1]) (k : ℝ)
    (hk : k ≠ 0) (v : ℝ²) (hyv : y - p = k • v) :
    mfderivWithin (𝓡 2) (𝓠 2) F (stdOneManifold 0 ![1]) p v = diagonalMap ![2, 0] v := by
  have hmd : MDifferentiableWithinAt (𝓡 2) (𝓠 2) F (stdOneManifold 0 ![1]) p :=
    ((contMDiffWithinAt_edgeMap t p hp).congr hF (hF p hp)).mdifferentiableWithinAt (by simp)
  have hD := hmd.hasMFDerivWithinAt.2
  have hset : (extChartAt (𝓡 2) p).symm ⁻¹' stdOneManifold 0 ![1] ∩ range (𝓡 2) =
      stdOneManifold 0 ![1] := by
    simp [chartAt_self_eq]
  rw [hset] at hD
  have hW : ∀ q ∈ stdOneManifold 0 ![1], writtenInExtChartAt (𝓡 2) (𝓠 2) p F q =
      diagonalMap ![2, 0] q + !₂[-3 / 2, chartCoord t t] := by
    intro q hq
    show (chartAt (EuclideanQuadrant 2) (F p)).extend (𝓠 2) (F q) = _
    rw [hF q hq, hF p hp, extend_chartAt_apply, diagonalMap_apply]
    have e1 : chartCoord (sc (edgeMap t p)) (sc (edgeMap t q)) = 2 * (q 0 - 3 / 4) := by
      have h1 : ((sc (edgeMap t p)) : ℝ) < 1 := by
        show ((projIcc (0 : ℝ) 1 zero_le_one (2 * (p 0 - 3 / 4)) : unitInterval) : ℝ) < 1
        rw [Set.projIcc_of_mem _ (mapsTo_interval hp)]
        exact hp1
      rw [chartCoord, if_pos h1]
      show ((projIcc (0 : ℝ) 1 zero_le_one (2 * (q 0 - 3 / 4)) : unitInterval) : ℝ) = _
      rw [Set.projIcc_of_mem _ (mapsTo_interval hq)]
    have e2 : chartCoord (tc (edgeMap t p)) (tc (edgeMap t q)) = chartCoord t t := rfl
    rw [e1, e2]
    ext i
    fin_cases i
    · simp
      ring
    · simp
  have hA : HasFDerivWithinAt (writtenInExtChartAt (𝓡 2) (𝓠 2) p F) (diagonalMap ![2, 0])
      (stdOneManifold 0 ![1]) (extChartAt (𝓡 2) p p) :=
    ((hasFDerivAt_diagonalMap_add _ p).hasFDerivWithinAt).congr hW (hW p hp)
  have hD' : HasFDerivWithinAt (writtenInExtChartAt (𝓡 2) (𝓠 2) p F)
      (mfderivWithin (𝓡 2) (𝓠 2) F (stdOneManifold 0 ![1]) p : ℝ² →L[ℝ] ℝ²)
      (stdOneManifold 0 ![1]) (extChartAt (𝓡 2) p p) := hD
  have hU := eqOn_of_hasFDerivWithinAt hD' hA
  have hcone : k • v ∈ tangentConeAt ℝ (stdOneManifold 0 ![1]) p :=
    hyv ▸ mem_tangentConeAt_of_segment_subset (segment_subset_interval p y hp hy)
  have hkv : (mfderivWithin (𝓡 2) (𝓠 2) F (stdOneManifold 0 ![1]) p : ℝ² →L[ℝ] ℝ²) (k • v) =
      diagonalMap ![2, 0] (k • v) := hU hcone
  have e1 := (mfderivWithin (𝓡 2) (𝓠 2) F (stdOneManifold 0 ![1]) p).map_smul k v
  have e2 := (diagonalMap ![2, 0]).map_smul k v
  have hsm : k • mfderivWithin (𝓡 2) (𝓠 2) F (stdOneManifold 0 ![1]) p v =
      k • diagonalMap ![2, 0] v :=
    e1.symm.trans (hkv.trans e2)
  exact smul_right_injective ℝ² hk hsm

theorem orientation_edge (x : Sq) (hs0 : 0 < (sc x : ℝ)) (hs1 : (sc x : ℝ) < 1)
    (e : Module.Basis (Fin 2) ℝ ℝ²) (d : ℝ) (he : e 0 = !₂[d, 0])
    (hout : EuclideanQuadrant.IsOutward (extChartAt (𝓠 2) x x) (e 1))
    (hsd : ((chartSign (tc x) : ℝˣ) : ℝ) * d < 0) :
    e.orientation = ColouredUnitSquare.orientation.toFun x := by
  have he11 : e 1 1 < 0 := by
    obtain ⟨i, hi, hv⟩ := hout
    have hz : extChartAt (𝓠 2) x x = WithLp.toLp 2 ![chartCoord (sc x) (sc x),
        chartCoord (tc x) (tc x)] := extend_chartAt_apply x x
    rw [hz] at hi
    fin_cases i
    · have h0 : chartCoord (sc x) (sc x) = sc x := by rw [chartCoord, if_pos hs1]
      simp only [Fin.zero_eta, Fin.isValue] at hi
      have h0' : chartCoord (sc x) (sc x) = 0 := hi
      linarith
    · exact hv
  show e.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_unitsSMul,
    AlternatingMap.smul_apply, det_stdBasis, he]
  simp only [Fin.prod_univ_two, chartSigns, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc : chartSign (sc x) = 1 := by simp [chartSign, hs1]
  rw [hsc, one_mul]
  unfold chartSign at hsd ⊢
  split_ifs at hsd ⊢ <;> simp at hsd ⊢ <;> nlinarith

theorem sc_mem_Ioo_of_cornerIndex (p : stdOneManifold 0 ![1]) (t : unitInterval)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (h : ChartedSpace.cornerIndex (m := 2) (pt (intervalCoord p) t) = 1) :
    0 < (intervalCoord p : ℝ) ∧ (intervalCoord p : ℝ) < 1 := by
  have h' : edgeCount (pt (intervalCoord p) t) = 1 :=
    (cornerIndex_eq_edgeCount _).symm.trans h
  rcases (edgeCount_eq_one_iff _).1 h' with ⟨-, h0, h1⟩ | ⟨h0, h1, -⟩
  · change 0 < (t : ℝ) at h0
    change (t : ℝ) < 1 at h1
    rcases ht with ht | ht <;> linarith
  · exact ⟨h0, h1⟩

theorem stdTangent_interval (q : ℝ²) : stdTangent 0 ![1] q = !₂[1, 0] := by
  simp [stdTangent]

theorem topChart_derivative_clauses {S : Type} (a b : S) (p : stdOneManifold 0 ![1]) :
    ContMDiffWithinAt (𝓡 2) (𝓠 2) ∞ (Function.extend Subtype.val topChart fun _ => topChart p)
      (stdOneManifold 0 ![1]) p ∧
    (ChartedSpace.cornerIndex (m := 2) (topChart p) = 1 →
      ∀ e : Module.Basis (Fin 2) ℝ ℝ²,
        e 0 = mfderivWithin (𝓡 2) (𝓠 2) (Function.extend Subtype.val topChart
          fun _ => topChart p) (stdOneManifold 0 ![1]) p (stdTangent 0 ![1] p) →
        EuclideanQuadrant.IsOutward (extChartAt (𝓠 2) (topChart p) (topChart p)) (e 1) →
          e.orientation = (square a b).orientation.toFun (topChart p)) := by
  refine ⟨contMDiffWithinAt_extend_edge 1 (topChart p) p, fun hc e he hout => ?_⟩
  obtain ⟨h0, h1⟩ := sc_mem_Ioo_of_cornerIndex p 1 (Or.inr rfl) hc
  have hpB := (mem_interval p.1).1 p.2
  have hcv := intervalCoord_val p
  have hy : (!₂[(5 : ℝ) / 4, 0] : ℝ²) ∈ stdOneManifold 0 ![1] := by
    rw [mem_interval]
    norm_num
  have hyv : (!₂[(5 : ℝ) / 4, 0] : ℝ²) - p = (5 / 4 - p.1 0) • stdTangent 0 ![1] p := by
    rw [stdTangent_interval]
    ext i
    fin_cases i <;> simp [hpB.1]
  have hd := mfderivWithin_edge 1 (Function.extend Subtype.val topChart fun _ => topChart p)
    p.1 p.2 (fun q hq => extend_edge_eq 1 (topChart p) q hq) (by rw [← hcv]; exact h1)
    _ hy _ (by linarith) _ hyv
  have hL : diagonalMap ![2, 0] (stdTangent 0 ![1] p) = !₂[2, 0] := by
    rw [stdTangent_interval, diagonalMap_apply]
    ext i
    fin_cases i <;> simp
  have he' : e 0 = !₂[2, 0] := he.trans (hd.trans hL)
  refine orientation_edge (topChart p) h0 h1 e 2 he' hout ?_
  simp [chartSign, topChart, tc, pt]

theorem bottomChart_derivative_clauses {S : Type} (a b : S) (p : stdOneManifold 0 ![1]) :
    ContMDiffWithinAt (𝓡 2) (𝓠 2) ∞
      (Function.extend Subtype.val bottomChart fun _ => bottomChart p)
      (stdOneManifold 0 ![1]) p ∧
    (ChartedSpace.cornerIndex (m := 2) (bottomChart p) = 1 →
      ∀ e : Module.Basis (Fin 2) ℝ ℝ²,
        e 0 = mfderivWithin (𝓡 2) (𝓠 2) (Function.extend Subtype.val bottomChart
          fun _ => bottomChart p) (stdOneManifold 0 ![1]) p ((-stdTangent 0 ![1]) p) →
        EuclideanQuadrant.IsOutward (extChartAt (𝓠 2) (bottomChart p) (bottomChart p)) (e 1) →
          e.orientation = (square a b).orientation.toFun (bottomChart p)) := by
  refine ⟨contMDiffWithinAt_extend_edge 0 (bottomChart p) p, fun hc e he hout => ?_⟩
  obtain ⟨h0, h1⟩ := sc_mem_Ioo_of_cornerIndex p 0 (Or.inl rfl) hc
  have hpB := (mem_interval p.1).1 p.2
  have hcv := intervalCoord_val p
  have hy : (!₂[(3 : ℝ) / 4, 0] : ℝ²) ∈ stdOneManifold 0 ![1] := by
    rw [mem_interval]
    norm_num
  have hyv : (!₂[(3 : ℝ) / 4, 0] : ℝ²) - p = (p.1 0 - 3 / 4) • (-stdTangent 0 ![1]) p := by
    rw [Pi.neg_apply, stdTangent_interval]
    ext i
    fin_cases i <;> simp [hpB.1]
  have hd := mfderivWithin_edge 0 (Function.extend Subtype.val bottomChart fun _ => bottomChart p)
    p.1 p.2 (fun q hq => extend_edge_eq 0 (bottomChart p) q hq) (by rw [← hcv]; exact h1)
    _ hy _ (by linarith) _ hyv
  have hL : diagonalMap ![2, 0] ((-stdTangent 0 ![1]) p) = !₂[-2, 0] := by
    rw [Pi.neg_apply, stdTangent_interval, diagonalMap_apply]
    ext i
    fin_cases i <;> simp
  have he' : e 0 = !₂[-2, 0] := he.trans (hd.trans hL)
  refine orientation_edge (bottomChart p) h0 h1 e (-2) he' hout ?_
  simp [chartSign, bottomChart, tc, pt]


theorem tc_lowerHalf_top : (tc (lowerHalf (pt 0 1)) : ℝ) = 1 / 2 := by
  norm_num [lowerHalf, σLow, tc, pt]

end StackedStripsGluing
