import Canon.Lemmas.Bordism.AnnulusManifold

/-!
# The faces of the annulus, end by end, and its two halves

The annulus `S¹ × [0, 1]` of `Canon.Lemmas.Bordism.AnnulusManifold` carries other structures of
a `⟨2⟩`-manifold than the one without black boundary: each of its two boundary circles may lie
in the face `∂₀` or in the face `∂₁`. This file records these structures and the maps of the
annulus that keep the angle and apply an affine map to the radial coordinate, among them the
inclusions of the annulus as its lower and as its upper half. Nothing here mentions open-closed
cobordisms, so the file can be used with any definition of them.

* `WindowAnnulus.endFaces`: the faces, one for each end.
* `WindowAnnulus.vert`: the map `(z, u) ↦ (z, σ u)`; `WindowAnnulus.mfderiv_vert` its
  derivative in the charts and `WindowAnnulus.isPreservedBy_vert` the orientation.
* `WindowAnnulus.lowerHalf`, `WindowAnnulus.upperHalf`: `(z, u) ↦ (z, u / 2)` and
  `(z, u) ↦ (z, (1 + u) / 2)`.
* `WindowAnnulus.orientation_eq_iff`: the sign rule for a basis whose first vector is along a
  boundary circle.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff

noncomputable section

namespace WindowAnnulus

/-- The two ends `0` and `1` of the unit interval are different. -/
theorem zero_ne_one_unitInterval : (0 : unitInterval) ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num at this

/-- The annulus as a `⟨2⟩`-manifold whose circle `{u = 0}` lies in the face `∂_{e₀}` and whose
circle `{u = 1}` lies in the face `∂_{e₁}`. -/
def endFaces (e₀ e₁ : Fin 2) : JanichStructure (m := 2) Ann 2 :=
  JanichStructure.ofNotSubsetInter
    (face := fun k => {p | (rc p = 0 ∧ e₀ = k) ∨ (rc p = 1 ∧ e₁ = k)})
    (encard_connectedFaces := fun x => by rw [connectedFaces_eq, encard_circ x])
    (isFace := fun k => by
      refine ⟨{F | (F = circ 0 ∧ e₀ = k) ∨ (F = circ 1 ∧ e₁ = k)}, ?_, ?_, ?_⟩
      · rw [connectedFaces_eq]
        rintro F (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp
      · rintro F hF G hG hne
        rcases hF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hG with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd rfl hne
        · exact disjoint_circ
        · exact disjoint_circ.symm
        · exact absurd rfl hne
      · ext p
        constructor
        · rintro (⟨h, hk⟩ | ⟨h, hk⟩)
          · exact ⟨circ 0, Or.inl ⟨rfl, hk⟩, h⟩
          · exact ⟨circ 1, Or.inr ⟨rfl, hk⟩, h⟩
        · rintro ⟨F, (⟨rfl, hk⟩ | ⟨rfl, hk⟩), hp⟩
          · exact Or.inl ⟨hp, hk⟩
          · exact Or.inr ⟨hp, hk⟩)
    (iUnion_face := by
      rw [boundary_eq]
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, (⟨h, -⟩ | ⟨h, -⟩)⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨e₀, Or.inl ⟨h, rfl⟩⟩
        · exact ⟨e₁, Or.inr ⟨h, rfl⟩⟩)
    (not_subset_inter := fun i j hij F hF hsub => by
      rw [connectedFaces_eq] at hF
      rcases hF with rfl | rfl
      · have h := hsub (show pt 0 0 ∈ circ 0 from rfl)
        rcases h.1 with ⟨-, hi⟩ | ⟨h1, -⟩
        · rcases h.2 with ⟨-, hj⟩ | ⟨h1, -⟩
          · exact hij (hi.symm.trans hj)
          · exact zero_ne_one_unitInterval h1
        · exact zero_ne_one_unitInterval h1
      · have h := hsub (show pt 0 1 ∈ circ 1 from rfl)
        rcases h.1 with ⟨h0, -⟩ | ⟨-, hi⟩
        · exact zero_ne_one_unitInterval h0.symm
        · rcases h.2 with ⟨h0, -⟩ | ⟨-, hj⟩
          · exact zero_ne_one_unitInterval h0.symm
          · exact hij (hi.symm.trans hj))

/-- With the circle `{u = 0}` in the face `∂₁` and the circle `{u = 1}` in the face `∂₀`, the
face `∂₀` is the circle `{u = 1}`. -/
theorem endFaces_one_zero_face_zero : (endFaces 1 0).face 0 = circ 1 := by
  ext p
  show (rc p = 0 ∧ (1 : Fin 2) = 0) ∨ (rc p = 1 ∧ (0 : Fin 2) = 0) ↔ rc p = 1
  simp

/-- With the circle `{u = 0}` in the face `∂₁` and the circle `{u = 1}` in the face `∂₀`, the
face `∂₁` is the circle `{u = 0}`. -/
theorem endFaces_one_zero_face_one : (endFaces 1 0).face 1 = circ 0 := by
  ext p
  show (rc p = 0 ∧ (1 : Fin 2) = 1) ∨ (rc p = 1 ∧ (0 : Fin 2) = 1) ↔ rc p = 0
  simp

/-- With the circle `{u = 0}` in the face `∂₀` and the circle `{u = 1}` in the face `∂₁`, the
face `∂₀` is the circle `{u = 0}`. -/
theorem endFaces_zero_one_face_zero : (endFaces 0 1).face 0 = circ 0 := by
  ext p
  show (rc p = 0 ∧ (0 : Fin 2) = 0) ∨ (rc p = 1 ∧ (1 : Fin 2) = 0) ↔ rc p = 0
  simp

/-- With the circle `{u = 0}` in the face `∂₀` and the circle `{u = 1}` in the face `∂₁`, the
face `∂₁` is the circle `{u = 1}`. -/
theorem endFaces_zero_one_face_one : (endFaces 0 1).face 1 = circ 1 := by
  ext p
  show (rc p = 0 ∧ (0 : Fin 2) = 1) ∨ (rc p = 1 ∧ (1 : Fin 2) = 1) ↔ rc p = 1
  simp

/-! ### Maps along the radial coordinate -/

/-- The map of the annulus that keeps the angle and applies `σ` to the radial coordinate. -/
def vert (σ : unitInterval → unitInterval) (p : Ann) : Ann := pt (ac p) (σ (rc p))

/-- The radial coordinate of the image under a map along the radial coordinate. -/
theorem rc_vert (σ : unitInterval → unitInterval) (p : Ann) : rc (vert σ p) = σ (rc p) := rfl

/-- A map along the radial coordinate is continuous when `σ` is. -/
theorem continuous_vert {σ : unitInterval → unitInterval} (hσ : Continuous σ) :
    Continuous (vert σ) :=
  continuous_fst.prodMk (hσ.comp continuous_snd)

/-- A map along the radial coordinate is injective when `σ` is. -/
theorem injective_vert {σ : unitInterval → unitInterval} (hσ : Function.Injective σ) :
    Function.Injective (vert σ) := fun p q h => by
  have h1 : ac (vert σ p) = ac (vert σ q) := congrArg ac h
  have h2 : rc (vert σ p) = rc (vert σ q) := congrArg rc h
  exact ext_coord h1 (congrArg Subtype.val (hσ h2))

/-- A continuous injective map along the radial coordinate is a closed embedding. -/
theorem isClosedEmbedding_vert {σ : unitInterval → unitInterval} (hc : Continuous σ)
    (hi : Function.Injective σ) : IsClosedEmbedding (vert σ) :=
  (continuous_vert hc).isClosedEmbedding (injective_vert hi)

/-- The slope of `(z, u) ↦ (z, σ u)`, for `σ` of slope `α`, in the charts at `x` and at its
image: the radial chart is reversed where the radial coordinate is `1`. -/
def vertSlope (σ : unitInterval → unitInterval) (α : ℝ) (x : Ann) : ℝ :=
  ((chartSign (σ (rc x)) : ℝˣ) : ℝ) * α * ((chartSign (rc x) : ℝˣ) : ℝ)

/-- An affine map read in two charts of `[0, 1]` is affine. -/
theorem chartCoord_affine (u v : unitInterval) (α β r : ℝ) :
    chartCoord u (α * chartCoord v r + β) =
      ((chartSign u : ℝˣ) : ℝ) * α * ((chartSign v : ℝˣ) : ℝ) * r +
        chartCoord u (α * chartCoord v 0 + β) := by
  unfold chartCoord chartSign
  split_ifs <;> simp <;> ring

/-- Near the image of `x`, within the quadrant, the map `(z, u) ↦ (z, σ u)` with
`σ u = α u + β` reads in the charts at `x` and at its image as an affine map with linear part
`diagonalMap ![1, vertSlope σ α x]`. -/
theorem writtenInExtChartAt_vert (σ : unitInterval → unitInterval) (α β : ℝ)
    (hσ : ∀ t : unitInterval, (σ t : ℝ) = α * t + β) (x : Ann) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2)
        (modelWithCornersEuclideanQuadrant 2) x (vert σ)
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        (extChartAt (modelWithCornersEuclideanQuadrant 2) x x)]
      fun w => diagonalMap ![1, vertSlope σ α x] w +
        WithLp.toLp 2 ![0, chartCoord (σ (rc x)) (α * chartCoord (rc x) 0 + β)] := by
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  set a := base (ac x) with ha
  have hθ : angle a (ac x) ∈ Ioo a (a + 1) := angle_mem_Ioo (ne_coe_base (ac x))
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | a < w 0 ∧ w 0 < a + 1 ∧ w 1 < 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const))
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x ∈
      {w : EuclideanSpace ℝ (Fin 2) | a < w 0 ∧ w 0 < a + 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    exact ⟨hθ.1, hθ.2, chartCoord_self_lt_one _⟩
  filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
    (hopen.mem_nhds hz), self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.2.2.le, extend_chartAt_apply,
    diagonalMap_apply]
  have hang : angle a ((w 0 : ℝ) : UnitAddCircle) = w 0 := angle_coe ⟨hw.2.1.le, hw.2.2.1⟩
  ext i
  fin_cases i
  · show angle a ((w 0 : ℝ) : UnitAddCircle) = 1 * w 0 + 0
    rw [hang]
    ring
  · show chartCoord (σ (rc x)) ((σ ⟨chartCoord (rc x) (w 1), _⟩ : unitInterval) : ℝ) =
      vertSlope σ α x * w 1 + chartCoord (σ (rc x)) (α * chartCoord (rc x) 0 + β)
    rw [hσ, vertSlope]
    exact chartCoord_affine _ _ _ _ _

/-- The map `(z, u) ↦ (z, σ u)` with `σ u = α u + β` is smooth. -/
theorem contMDiff_vert (σ : unitInterval → unitInterval) (α β : ℝ)
    (hσ : ∀ t : unitInterval, (σ t : ℝ) = α * t + β) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞
      (vert σ) := by
  have hc : Continuous σ := by
    refine Continuous.subtype_mk ?_ _
    have : (fun t : unitInterval => (σ t : ℝ)) = fun t : unitInterval => α * t + β :=
      funext hσ
    rw [this]
    exact (continuous_const.mul continuous_subtype_val).add continuous_const
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_vert hc).continuousAt, ?_⟩
  have hev := writtenInExtChartAt_vert σ α β hσ x
  have haff : ContDiffWithinAt ℝ ∞ (fun w => diagonalMap ![1, vertSlope σ α x] w +
      WithLp.toLp 2 ![0, chartCoord (σ (rc x)) (α * chartCoord (rc x) 0 + β)])
      (range (modelWithCornersEuclideanQuadrant 2))
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) :=
    ((diagonalMap ![1, vertSlope σ α x]).contDiff.add contDiff_const).contDiffWithinAt
  exact haff.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- The derivative of `(z, u) ↦ (z, σ u)` with `σ u = α u + β`, in the charts at `x` and at
its image, is `diagonalMap ![1, vertSlope σ α x]`. -/
theorem mfderiv_vert (σ : unitInterval → unitInterval) (α β : ℝ)
    (hσ : ∀ t : unitInterval, (σ t : ℝ) = α * t + β) (x : Ann) :
    (mfderiv (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2)
      (vert σ) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      diagonalMap ![1, vertSlope σ α x] := by
  have hmd : MDifferentiableAt (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) (vert σ) x :=
    (contMDiff_vert σ α β hσ).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hc := writtenInExtChartAt_vert σ α β hσ x
  have hf : HasFDerivWithinAt (fun w => diagonalMap ![1, vertSlope σ α x] w +
        WithLp.toLp 2 ![0, chartCoord (σ (rc x)) (α * chartCoord (rc x) 0 + β)])
      (diagonalMap ![1, vertSlope σ α x]) (range (modelWithCornersEuclideanQuadrant 2))
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) :=
    ((diagonalMap ![1, vertSlope σ α x]).hasFDerivAt.add_const _).hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- The derivative of `(z, u) ↦ (z, σ u)` with `σ u = α u + β`, `α ≠ 0`, is injective. -/
theorem injective_mfderiv_vert (σ : unitInterval → unitInterval) (α β : ℝ)
    (hσ : ∀ t : unitInterval, (σ t : ℝ) = α * t + β) (hα : α ≠ 0) (x : Ann) :
    Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) (vert σ) x) := by
  have hs : vertSlope σ α x ≠ 0 := by
    unfold vertSlope
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) hα) (Units.ne_zero _)
  intro (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) hvw
  have h := mfderiv_vert σ α β hσ x
  have hv : diagonalMap ![1, vertSlope σ α x] v = diagonalMap ![1, vertSlope σ α x] w := by
    rw [← h]
    exact hvw
  rw [diagonalMap_apply, diagonalMap_apply] at hv
  have h0 := congrFun (congrArg WithLp.ofLp hv) 0
  have h1 := congrFun (congrArg WithLp.ofLp hv) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
  have hvw' : v = w := by
    ext i
    fin_cases i
    · exact h0
    · exact mul_left_cancel₀ hs h1
  exact hvw'

/-- The determinant of the images of two vectors under a diagonal map. -/
theorem det_diagonalMap (d : ℝ) (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    stdBasis.det (fun i => diagonalMap ![1, d] (b i)) = d * stdBasis.det b := by
  rw [det_stdBasis, det_stdBasis]
  simp only [diagonalMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The chart signs at the image of `x` and the slope in the charts multiply to the chart
signs at `x` and the slope `α`. -/
theorem signs_vert (σ : unitInterval → unitInterval) (α : ℝ) (x : Ann) :
    (((∏ i, chartSigns (vert σ x) i)⁻¹ : ℝˣ) : ℝ) * vertSlope σ α x =
      (((∏ i, chartSigns x i)⁻¹ : ℝˣ) : ℝ) * α := by
  simp only [Fin.prod_univ_two, chartSigns, vertSlope, rc_vert, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  unfold chartSign
  split_ifs <;> simp

/-- The map `(z, u) ↦ (z, σ u)` with `σ u = α u + β`, `α > 0`, preserves the orientation of
the annulus. -/
theorem isPreservedBy_vert (σ : unitInterval → unitInterval) (α β : ℝ)
    (hσ : ∀ t : unitInterval, (σ t : ℝ) = α * t + β) (hα : 0 < α) :
    orientation.IsPreservedBy orientation (vert σ) := by
  intro x b b' hb
  let bb : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let bb' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b'
  change bb.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔
    bb'.orientation = (stdBasis.unitsSMul (chartSigns (vert σ x))).orientation
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, eq_comm,
    Module.Basis.orientation_eq_iff_det_pos]
  have hb' : ⇑bb' = fun i => diagonalMap ![1, vertSlope σ α x] (bb i) :=
    funext fun i => by
      rw [← mfderiv_vert σ α β hσ x]
      exact hb i
  rw [hb', Module.Basis.det_unitsSMul, Module.Basis.det_unitsSMul, AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, det_diagonalMap, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    signs_vert, mul_comm _ α, mul_assoc]
  exact ⟨fun h => mul_pos hα h, fun h => pos_of_mul_pos_right h hα.le⟩

/-! ### The two halves -/

/-- The lower half of the unit interval: `t ↦ t / 2`. -/
def σLow (t : unitInterval) : unitInterval where
  val := (t : ℝ) / 2
  property := by have := t.2.1; have := t.2.2; constructor <;> linarith

/-- The upper half of the unit interval: `t ↦ (1 + t) / 2`. -/
def σUp (t : unitInterval) : unitInterval where
  val := (1 + (t : ℝ)) / 2
  property := by have := t.2.1; have := t.2.2; constructor <;> linarith

/-- The lower half is the affine map of slope `1/2` through `0`. -/
theorem coe_σLow (t : unitInterval) : (σLow t : ℝ) = 1 / 2 * t + 0 := by
  show (t : ℝ) / 2 = _
  ring

/-- The upper half is the affine map of slope `1/2` through `1/2`. -/
theorem coe_σUp (t : unitInterval) : (σUp t : ℝ) = 1 / 2 * t + 1 / 2 := by
  show (1 + (t : ℝ)) / 2 = _
  ring

/-- The inclusion of the annulus as its lower half: `(z, u) ↦ (z, u / 2)`. -/
def lowerHalf : Ann → Ann := vert σLow

/-- The inclusion of the annulus as its upper half: `(z, u) ↦ (z, (1 + u) / 2)`. -/
def upperHalf : Ann → Ann := vert σUp

/-- The lower half is injective in the radial coordinate. -/
theorem injective_σLow : Function.Injective σLow := fun s t h => by
  have h' : (s : ℝ) / 2 = (t : ℝ) / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

/-- The upper half is injective in the radial coordinate. -/
theorem injective_σUp : Function.Injective σUp := fun s t h => by
  have h' : (1 + (s : ℝ)) / 2 = (1 + (t : ℝ)) / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

/-- The lower half of the unit interval is continuous. -/
theorem continuous_σLow : Continuous σLow := by
  have hval : Continuous fun s : unitInterval => (σLow s : ℝ) := by
    simp only [coe_σLow]
    exact (continuous_const.mul continuous_subtype_val).add continuous_const
  exact continuous_induced_rng.2 hval

/-- The upper half of the unit interval is continuous. -/
theorem continuous_σUp : Continuous σUp := by
  have hval : Continuous fun s : unitInterval => (σUp s : ℝ) := by
    simp only [coe_σUp]
    exact (continuous_const.mul continuous_subtype_val).add continuous_const
  exact continuous_induced_rng.2 hval

/-- The image of the lower half is the part `{u ≤ 1/2}` of the annulus. -/
theorem range_lowerHalf : range lowerHalf = {p | (rc p : ℝ) ≤ 1 / 2} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have := (rc q).2.2
    show (rc q : ℝ) / 2 ≤ 1 / 2
    linarith
  · intro hp
    have h0 := (rc p).2.1
    have hp' : (rc p : ℝ) ≤ 1 / 2 := hp
    refine ⟨pt (ac p) ⟨2 * (rc p : ℝ), by constructor <;> linarith⟩, ext_coord rfl ?_⟩
    show (2 * (rc p : ℝ)) / 2 = rc p
    ring

/-- The image of the upper half is the part `{1/2 ≤ u}` of the annulus. -/
theorem range_upperHalf : range upperHalf = {p | 1 / 2 ≤ (rc p : ℝ)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have := (rc q).2.1
    show 1 / 2 ≤ (1 + (rc q : ℝ)) / 2
    linarith
  · intro hp
    have h1 := (rc p).2.2
    have hp' : 1 / 2 ≤ (rc p : ℝ) := hp
    refine ⟨pt (ac p) ⟨2 * (rc p : ℝ) - 1, by constructor <;> linarith⟩, ext_coord rfl ?_⟩
    show (1 + (2 * (rc p : ℝ) - 1)) / 2 = rc p
    ring

/-- The top circle of the lower half is the bottom circle of the upper half. -/
theorem lowerHalf_top_eq_upperHalf_bottom (z : UnitAddCircle) :
    lowerHalf (pt z 1) = upperHalf (pt z 0) := by
  refine ext_coord rfl ?_
  show ((1 : unitInterval) : ℝ) / 2 = (1 + ((0 : unitInterval) : ℝ)) / 2
  simp

/-! ### The sign rule at a boundary circle -/

/-- The angle coordinate of a point in its own chart is positive. -/
theorem extChartAt_self_zero_pos (x : Ann) :
    0 < extChartAt (modelWithCornersEuclideanQuadrant 2) x x 0 :=
  chart_self_zero_pos x

/-- The radial coordinate of a boundary point in its own chart is zero. -/
theorem extChartAt_self_one (x : Ann) (hx : rc x = 0 ∨ rc x = 1) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) x x 1 = 0 := by
  show ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) 1 = 0
  rw [extend_chartAt_apply]
  rcases hx with h | h <;> simp [h, chartCoord]

/-- A property of the coordinate of a vector at which the chart coordinate of a boundary point
vanishes is a property of its radial coordinate: the angle coordinate never vanishes. -/
theorem radial_of_exists_coord_eq_zero {x : Ann} {v : EuclideanSpace ℝ (Fin 2)} {P : ℝ → Prop}
    (h : ∃ i, extChartAt (modelWithCornersEuclideanQuadrant 2) x x i = 0 ∧ P (v i)) :
    P (v 1) := by
  obtain ⟨i, hi, hv⟩ := h
  fin_cases i
  · exact absurd hi (extChartAt_self_zero_pos x).ne'
  · exact hv

/-- The sign rule: a basis `(b₀, b₁)` of the tangent plane at `x`, read in the chart at `x`, is
positive exactly when its determinant has the sign of the radial chart at `x`. -/
theorem orientation_eq_iff_det (x : Ann)
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    b.orientation = orientation.toFun x ↔
      0 < ((chartSign (rc x) : ℝˣ) : ℝ) * (b 0 0 * b 1 1 - b 1 0 * b 0 1) := by
  show b.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔ _
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_unitsSMul,
    AlternatingMap.smul_apply, det_stdBasis]
  simp only [Fin.prod_univ_two, chartSigns, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  unfold chartSign
  split_ifs <;> simp

/-- The sign rule for a basis whose first vector is `(d, 0)`, along the circle through `x`: it
is positive exactly when `d` times the radial coordinate of the second vector has the sign of
the radial chart at `x`. -/
theorem orientation_eq_iff (x : Ann)
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (hb : b 0 = !₂[d, 0]) :
    b.orientation = orientation.toFun x ↔ 0 < ((chartSign (rc x) : ℝˣ) : ℝ) * (d * b 1 1) := by
  rw [orientation_eq_iff_det, hb]
  simp

/-- The sign rule for a basis whose second vector is `(d, 0)`, along the circle through `x`:
it is positive exactly when `d` times the radial coordinate of the first vector has the sign
opposite to that of the radial chart at `x`. -/
theorem orientation_eq_iff_of_second (x : Ann)
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (hb : b 1 = !₂[d, 0]) :
    b.orientation = orientation.toFun x ↔
      ((chartSign (rc x) : ℝˣ) : ℝ) * (d * b 0 1) < 0 := by
  rw [orientation_eq_iff_det, hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
  constructor <;> intro h <;> linarith

/-- A basis of the plane with first vector `(d, 0)` and second vector `(0, c)`. -/
theorem exists_basis_along_across {d c : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      b 0 = !₂[d, 0] ∧ b 1 = !₂[0, c] := by
  refine ⟨stdBasis.unitsSMul ![Units.mk0 d hd, Units.mk0 c hc], ?_, ?_⟩
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp [stdBasis, Units.smul_def]
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp [stdBasis, Units.smul_def]

/-- A basis of the plane with first vector `(0, c)` and second vector `(d, 0)`. -/
theorem exists_basis_across_along {d c : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      b 0 = !₂[0, c] ∧ b 1 = !₂[d, 0] := by
  refine ⟨(stdBasis.reindex (Equiv.swap 0 1)).unitsSMul ![Units.mk0 c hc, Units.mk0 d hd],
    ?_, ?_⟩
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp [stdBasis, Units.smul_def]
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp [stdBasis, Units.smul_def]

end WindowAnnulus
