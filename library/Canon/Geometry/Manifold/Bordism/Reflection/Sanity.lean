import Canon.Geometry.Manifold.Bordism.HnStructure.Sanity
import Canon.Geometry.Manifold.Bordism.OppositeHnStructure.Sanity
import Canon.Geometry.Manifold.Bordism.Reflection
import Canon.Lemmas.ComplementaryLemmas.BarTwist.Bordism
import Canon.Lemmas.ComplementaryLemmas.CylinderHeight
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Monoidal
import Canon.Lemmas.ComplementaryLemmas.LineBordism.SignedCount
import Canon.Lemmas.Bordism.EmptyHnBordism
import Canon.Lemmas.Bordism.FlatDevelopmentConnection
import Canon.Lemmas.Bordism.FlatIntervalBordism
import Canon.Lemmas.Manifold.BoundaryInverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for bordisms of `Hₙ`-manifolds

A scaling of flat space respects the structure, but not the metric.  Two stretchings of the flat
plane show that the maps of the topological category do not compose in general.  The dual of the
dual is the object, and a nonempty object differs from its dual in the arrow of time.  A vector
points forward in the dual exactly when it does not in the object; for the positive point of the
line this exchanges `1` and `-1`, so the dual is the negative point.  Flat space is the cylinder
over a hyperplane.  The circle in the flat plane, with the connection of the product, is an object
of the geometric category, and the connection of such an object vanishes at no point of its bundle;
for the rotations of the plane it is determined by the metric.

A geometric bordism keeps the length of vectors at its ends.  The empty manifold is an object.
-/

noncomputable section

open Set Function Manifold MulOpposite
open scoped ContDiff HnManifold Bundle Topology

universe u

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}

namespace BordismReflectionSanity

/-- The dual of the dual is the object itself. -/
theorem dual_dual (Y : Bordism.HnObject.{u} ρ) : Y.dual.dual = Y := by
  obtain ⟨germ, time, hs, hc, hd, ⟨o, ho⟩⟩ := Y
  simp only [Bordism.HnObject.dual]
  congr
  exact funext fun y ↦ neg_neg (o y)

/-- Objects with the same dual are the same, and every object is a dual. -/
theorem dual_bijective : Bijective (Bordism.HnObject.dual (ρ := ρ)) :=
  Function.Involutive.bijective dual_dual

/-- A nonempty object differs from its dual: the arrow of time is reversed. -/
theorem dual_ne_self (Y : Bordism.HnObject.{u} ρ) (y : Y.time ⁻¹' {0}) : Y.dual ≠ Y := by
  intro h
  have : HEq Y.dual.arrow Y.arrow := by rw [h]
  exact Module.Ray.ne_neg_self (Y.arrow.orientation y) (congrArg
    (fun a : Bordism.ArrowOfTime (Y.time ⁻¹' {0}) ↦ a.orientation y) (eq_of_heq this)).symm

/-- A vector points forward in the dual exactly when it does not point forward in the object. -/
theorem dual_pointsForward_iff (Y : Bordism.HnObject.{u} ρ) (y : Y.time ⁻¹' {0})
    (v : TangentSpace (𝓡 n) y.1) : Y.dual.PointsForward y v ↔ ¬ Y.PointsForward y v :=
  ComplementaryLemmas.pointsForward_dual_iff Y y v

/-- A transverse vector points forward in the dual exactly when its opposite does in the
object. -/
theorem dual_pointsForward_iff_neg (Y : Bordism.HnObject.{u} ρ) (y : Y.time ⁻¹' {0})
    (v : TangentSpace (𝓡 n) y.1) (hv : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) Y.time y.1 v ≠ 0) :
    Y.dual.PointsForward y v ↔ Y.PointsForward y (-v) := by
  rw [dual_pointsForward_iff]
  simp only [Bordism.HnObject.PointsForward, map_neg]
  have hpos : (0 : ℝ) < -mfderiv (𝓡 n) 𝓘(ℝ, ℝ) Y.time y.1 v ↔
      ¬ (0 : ℝ) < mfderiv (𝓡 n) 𝓘(ℝ, ℝ) Y.time y.1 v :=
    neg_pos.trans ⟨fun h ↦ h.le.not_gt, fun h ↦ lt_of_le_of_ne (not_lt.1 h) hv⟩
  exact not_iff.trans ((not_iff_comm.trans Iff.comm).trans (iff_congr Iff.rfl hpos.symm))

section Bordisms

open Bordism CategoryTheory MonoidalCategory

variable [NeZero n] {ι κ : Type*} {Y₀ : ι → HnObject.{u} ρ} {Y₁ : κ → HnObject.{u} ρ}

/-- A map between the bases of two principal bundles is covered by a map of the total spaces that
respects the actions; it need not be continuous. -/
theorem exists_equivariant_lift {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    (P : PrincipalBundle.{u} G B) (P' : PrincipalBundle.{u} G B') (f : B → B') :
    ∃ F : P.E → P'.E, (∀ p, P'.proj (F p) = f (P.proj p)) ∧
      ∀ p (g : G), F (op g • p) = op g • F p := by
  choose e he hg using P.exists_trivialization
  choose e' he' _ using P'.exists_trivialization
  refine ⟨fun p ↦ op (e (P.proj p) p).2 •
    (e' (f (P.proj p))).toOpenPartialHomeomorph.symm (f (P.proj p), 1), fun p ↦ ?_, fun p g ↦ ?_⟩
  · exact (P'.proj_smul _ _).trans ((e' _).proj_symm_apply' (he' _))
  · simp only [P.proj_smul]
    rw [hg _ p ((e _).mem_source.2 (he _)) g, op_mul, mul_smul]

end Bordisms

/-- The positive point of the line: the origin of `ℝ` with its flat structure for the group
`SO(1)`, the time function being the coordinate and the arrow of time the standard one. -/
def positivePoint : Bordism.HnObject.{0} (FlatFrame.specialOrthogonalInclusion 1) where
  germ := HnStructureSanity.flatManifold (FlatFrame.specialOrthogonalInclusion 1) 1
  t2Space := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))
  nonempty := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 1)))
  time := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
  contMDiff_time := by exact (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contMDiff
  isCompact_time := by
    refine (Set.Subsingleton.finite fun (a : EuclideanSpace ℝ (Fin 1)) ha b hb ↦ ?_).isCompact
    exact PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact ha.trans hb.symm
  mfderiv_time_ne_zero z _ h := by
    have h' : fderiv ℝ (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
        (show EuclideanSpace ℝ (Fin 1) from z) = 0 := mfderiv_eq_fderiv.symm.trans h
    rw [ContinuousLinearMap.fderiv] at h'
    simpa using DFunLike.congr_fun h' (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  arrow := ⟨fun _ ↦ Bordism.ArrowsOfTime.standard, IsLocallyConstant.const _⟩

/-- The unit vector of the line at the origin points forward for the positive point and backward
for its dual, the negative point, which is another object. -/
theorem positivePoint_dual (y : positivePoint.time ⁻¹' {0}) :
    positivePoint.PointsForward y (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ¬ positivePoint.dual.PointsForward y (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      positivePoint.dual ≠ positivePoint := by
  have h : positivePoint.PointsForward y (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    refine iff_of_true rfl ?_
    have e : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) positivePoint.time y.1 =
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      mfderiv_eq_fderiv.trans (ContinuousLinearMap.fderiv _)
    rw [e]
    exact (show (0 : ℝ) < EuclideanSpace.proj (0 : Fin 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) by simp)
  exact ⟨h, fun h' ↦ (dual_pointsForward_iff _ _ _).1 h' h, dual_ne_self _ y⟩

/-- The positive point has a point, the origin. -/
theorem nonempty_positivePoint : Nonempty (positivePoint.time ⁻¹' {0}) :=
  ⟨⟨(0 : EuclideanSpace ℝ (Fin 1)), map_zero (EuclideanSpace.proj (0 : Fin 1))⟩⟩

/-- Some point of the line has another point as its dual, the dual of which is the first again;
a vector that points forward in the first points backward in the second. -/
theorem exists_dual :
    ∃ Y : Bordism.HnObject.{0} (FlatFrame.specialOrthogonalInclusion 1),
      Y.dual.dual = Y ∧ Y.dual ≠ Y ∧
        ∃ y v, Y.PointsForward y v ∧ ¬ Y.dual.PointsForward y v := by
  obtain ⟨y⟩ := nonempty_positivePoint
  obtain ⟨h₁, h₂, h₃⟩ := positivePoint_dual y
  exact ⟨positivePoint, dual_dual _, h₃, y, _, h₁, h₂⟩

/-- With the standard arrow of time some vector along which time increases points forward. -/
theorem exists_pointsForward :
    ∃ (Y : Bordism.HnObject.{0} (FlatFrame.specialOrthogonalInclusion 1)) (y : Y.time ⁻¹' {0})
      (v : TangentSpace (𝓡 1) y.1),
        Y.arrow.orientation y = (Module.Basis.singleton (Fin 1) ℝ).orientation ∧
          (0 : ℝ) < mfderiv (𝓡 1) 𝓘(ℝ, ℝ) Y.time y.1 v ∧ Y.PointsForward y v := by
  obtain ⟨y⟩ := nonempty_positivePoint
  exact ⟨positivePoint, y, _, rfl, (positivePoint_dual y).1.1 rfl, (positivePoint_dual y).1⟩

section Flat

open HnStructureSanity

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {c : ℝ}

/-- A linear map is its derivative. -/
theorem mfderiv_clm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) 𝓘(ℝ, F) L x v = L v := by
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun L.fderiv v

variable {ρ} in
/-- The points of the bundle of flat space to which a frame belongs. -/
theorem flat_θ_eq_mk_iff {x : (flatManifold ρ 1).carrier}
    {e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x)}
    {p : (flatManifold ρ 1).hnStructure.bundle.E} {k : Matrix.orthogonalGroup (Fin n) ℝ} :
    (flatManifold ρ 1).hnStructure.θ ⟨x, e⟩ = PrincipalBundle.extendGroup.mk ρ (p, k) ↔
      x = p.1 ∧ FlatFrame.toMatrix e = ρ p.2 * k := by
  refine (PrincipalBundle.trivialExtendGroupHomeomorph ρ).injective.eq_iff.symm.trans
    ((Eq.congr (trivialExtendGroupHomeomorph_flatOf_θ ρ 1 _)
      (PrincipalBundle.trivialExtendGroupHomeomorph_mk ρ p.1 p.2 k)).trans ?_)
  rw [one_mul, Prod.mk.injEq]
  exact Iff.rfl

/-- The linear map of flat space with the matrix `A`. -/
abbrev stretch (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A

/-- The composite of two linear maps has the product of their matrices. -/
theorem stretch_comp (A B : Matrix (Fin n) (Fin n) ℝ) :
    (stretch A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘ stretch B =
      stretch (A * B) := by
  funext v
  rw [stretch, stretch, stretch, map_mul]
  rfl

/-- The images of the vectors of a frame under a linear map, in another frame. -/
theorem toMatrix_stretch (A : Matrix (Fin n) (Fin n) ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x))
    (e' : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) y)) :
    (e'.toBasis.toMatrix fun j ↦ (show TangentSpace (𝓡 n) y from
      stretch A (show EuclideanSpace ℝ (Fin n) from e j))) =
      (FlatFrame.toMatrix e').1.transpose * (A * (FlatFrame.toMatrix e).1) := by
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  refine (FlatFrame.inner_tangent _ _).trans ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- A symmetric matrix of size two with positive entry and determinant is positive definite. -/
theorem posDef_fin_two {a b d : ℝ} (ha : 0 < a) (hd : 0 < a * d - b ^ 2) :
    !![a, b; b, d].PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  have h : 0 < (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
    by_cases h₁ : x 1 = 0
    · have h₀ : x 0 ≠ 0 := fun h₀ ↦ hx (by ext i; fin_cases i; exacts [h₀, h₁])
      rw [h₁]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h₁))
  refine pos_of_mul_pos_right (a := a) (h.trans_eq ?_) ha.le
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

variable (n) in
/-- The projection of `ℝⁿ` to the hyperplane on which the first coordinate vanishes. -/
def toHyperplane [NeZero n] : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  .id ℝ _ - (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

/-- The projection is the orthogonal one. -/
theorem inner_sub_toHyperplane [NeZero n] (v w : EuclideanSpace ℝ (Fin n)) (hw : w 0 = 0) :
    inner ℝ (v - toHyperplane n v) w = 0 := by
  simp [toHyperplane, inner_smul_left, EuclideanSpace.inner_single_left, hw]

/-- Flat space is the cylinder over the hyperplane on which the first coordinate vanishes. -/
theorem isCylinderLift_flat [NeZero n] : (flatManifold ρ 1).IsCylinderLift (flatManifold ρ 1)
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ)
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ) (toHyperplane n)
    (fun p : EuclideanSpace ℝ (Fin n) × G ↦ (toHyperplane n p.1, p.2)) := by
  constructor
  · exact (EuclideanSpace.proj (0 : Fin n) (𝕜 := ℝ)).contMDiff
  · exact (EuclideanSpace.proj (0 : Fin n) (𝕜 := ℝ)).contMDiff
  · exact (toHyperplane n).contMDiff
  · exact ((toHyperplane n).continuous.comp continuous_fst).prodMk continuous_snd
  · exact fun _ ↦ rfl
  · exact fun _ _ ↦ rfl
  · intro (x : EuclideanSpace ℝ (Fin n)) e p k h
    let e' := FlatFrame.ofMatrix (toHyperplane n x) (FlatFrame.toMatrix e)
    have he : ∀ j, (e' j : EuclideanSpace ℝ (Fin n)) = e j := fun j ↦ PiLp.ext fun i ↦
      FlatFrame.ofMatrix_apply (toHyperplane n x) (FlatFrame.toMatrix e) i j
    refine ⟨fun j ↦ e' j, e', fun j ↦ ⟨?_, fun w hw ↦ ?_⟩, ?_, ?_⟩
    · exact (mfderiv_clm_apply _ (toHyperplane n x) (e' j)).trans
        ((congrArg _ (he j)).trans (mfderiv_clm_apply _ x (e j)).symm)
    · exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (a - b) w) (he j)
        (mfderiv_clm_apply _ x (e j))).trans (inner_sub_toHyperplane (e j) w
          ((mfderiv_clm_apply _ (toHyperplane n x) w).symm.trans hw))
    · rw [← e'.coe_toBasis]
      exact e'.toBasis.toMatrix_self ▸ Matrix.PosDef.one
    · obtain ⟨h₁, h₂⟩ := flat_θ_eq_mk_iff.1 h
      exact flat_θ_eq_mk_iff.2
        ⟨congrArg (toHyperplane n) h₁, (FlatFrame.toMatrix_ofMatrix _ _).trans h₂⟩

/-- An object is compact: a continuous function is bounded on it. -/
theorem bddAbove_image_time (Y : Bordism.HnObject.{0} (FlatFrame.specialOrthogonalInclusion 2))
    {f : Y.germ.carrier → ℝ} (hf : Continuous f) : BddAbove (f '' (Y.time ⁻¹' {0})) :=
  (Y.isCompact_time.image hf).bddAbove

end Flat

section Circle

open HnStructureSanity
open scoped RealInnerProductSpace

attribute [local instance] PrincipalBundle.trivialChartedSpace

/-- The circle of the plane: the zero set of `‖x‖² - 1` in the flat plane for the group of
rotations, with the arrow of time pointing outwards. -/
def circleObject : Bordism.HnObject.{0} FlatFrame.circleRotation where
  germ := flatManifold FlatFrame.circleRotation 1
  t2Space := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 2)))
  nonempty := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 2)))
  time := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1
  contMDiff_time := by
    exact ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff
  isCompact_time := by
    have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) ⁻¹' {0} =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      ext x
      rw [mem_preimage, mem_singleton_iff, mem_sphere_zero_iff_norm, sub_eq_zero,
        pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]
    have hc := isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [← this] at hc
    exact hc
  mfderiv_time_ne_zero := fun (z : EuclideanSpace ℝ (Fin 2)) (hz : ‖z‖ ^ 2 - 1 = 0) h ↦ by
    have h' : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) z = 0 :=
      mfderiv_eq_fderiv.symm.trans h
    rw [fderiv_sub_const, fderiv_norm_sq] at h'
    have := DFunLike.congr_fun h' z
    simp at this
    rw [this] at hz
    norm_num at hz
  arrow := ⟨fun _ ↦ Bordism.ArrowsOfTime.standard, IsLocallyConstant.const _⟩

/-- The circle with the flat connection around it, an object of the geometric category. -/
def geometricCircle : Bordism.GeometricHnObject.{0} (𝓡 1) FlatFrame.contMDiff_circleRotation where
  toHnObject := circleObject
  chartedSpaceBundle := flatCharts (n := 2) (G := Circle) (ρ := FlatFrame.circleRotation)
    (H_G := EuclideanSpace ℝ (Fin 1)) 1
  isManifoldBundle := flatManifoldStructure (𝓡 1) (ρ := FlatFrame.circleRotation) 1
  isSmooth_bundle := flat_isSmooth (𝓡 1) 1
  differential := planeDifferential

/-- The connection of every geometric object takes a nonzero value at every point of the bundle. -/
theorem geometricObject_connectionForm_ne_zero
    (Y : Bordism.GeometricHnObject.{0} (𝓡 1) FlatFrame.contMDiff_circleRotation)
    (p : Y.germ.hnStructure.bundle.E) : ∃ v, Y.differential.connectionForm p v ≠ 0 := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : GroupLieAlgebra (𝓡 1) Circle, ξ ≠ 0 :=
    exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  exact ⟨_, fun h ↦ hξ ((Y.differential.isConnection.vertical p ξ).symm.trans h)⟩

/-- There is a geometric object with a point: the circle in the flat plane. -/
theorem exists_geometricObject_nonempty :
    ∃ Y : Bordism.GeometricHnObject.{0} (𝓡 1) FlatFrame.contMDiff_circleRotation,
      Nonempty (Y.time ⁻¹' {0}) :=
  ⟨geometricCircle, ⟨⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by
    show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 - 1 ∈ ({0} : Set ℝ)
    simp⟩⟩⟩

/-- The first vector of the standard frame is turned to the point of the circle itself. -/
theorem circleRotation_mulVec (z : Circle) :
    (FlatFrame.circleRotation z : Matrix (Fin 2) (Fin 2) ℝ).mulVec (Pi.single 0 1) =
      ![(z : ℂ).re, (z : ℂ).im] := by
  rw [FlatFrame.coe_circleRotation]
  ext i
  fin_cases i <;> simp

/-- The data of the bar involution for the rotations of the plane: the reflection in the first
coordinate, which inverts the rotations. -/
def circleBar : Bordism.BarData FlatFrame.circleRotation where
  φ := { MulEquiv.inv Circle with
    continuous_toFun := continuous_inv
    continuous_invFun := continuous_inv }
  σ := ⟨Matrix.diagonal fun i ↦ if i = 0 then -1 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  σ_eq_diagonal := rfl
  ρ_φ g := by
    rw [eq_mul_inv_iff_mul_eq]
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    change (!![((g⁻¹ : Circle) : ℂ).re, -((g⁻¹ : Circle) : ℂ).im; ((g⁻¹ : Circle) : ℂ).im,
      ((g⁻¹ : Circle) : ℂ).re] * Matrix.diagonal fun i ↦ if i = 0 then -1 else 1 :
        Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((Matrix.diagonal fun i ↦ if i = 0 then -1 else 1) *
        !![(g : ℂ).re, -(g : ℂ).im; (g : ℂ).im, (g : ℂ).re] : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [Circle.coe_inv_eq_conj]
    fin_cases i <;> fin_cases j <;> simp
  φ_φ := inv_inv
  φ_eq_self g hg := by
    rw [circleRotation_mulVec] at hg
    have h : g = 1 := Circle.ext (Complex.ext (congrFun hg 0) (congrFun hg 1))
    rw [h]
    exact inv_one
  k₀ := 1
  ρ_k₀ := map_one _
  k₀_mul_comm g := by rw [one_mul, mul_one]
  mul_φ_inv_eq_k₀ g hg := by
    rw [circleRotation_mulVec] at hg
    have h₀ : (g : ℂ).re = -1 := congrFun hg 0
    have h₁ : (g : ℂ).im = 0 := by simpa using congrFun hg 1
    have h : g * g = 1 := Circle.ext (Complex.ext (by simp [h₀, h₁]) (by simp [h₀, h₁]))
    exact (congrArg (g * ·) (inv_inv g)).trans h

/-- The bar involution of the plane inverts the rotations. -/
theorem circleBar_φ (z : Circle) : circleBar.φ z = z⁻¹ := rfl

end Circle

section Interval

open Bordism
open FlatFrame.Development hiding refl

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) {a b : ℝ}

/-- The empty manifold is an object. -/
theorem isEmpty_emptyObject : IsEmpty ((FlatFrame.emptyObject ρ).time ⁻¹' {0}) :=
  ⟨fun y ↦ one_ne_zero y.2⟩

/-- The origin of the line for the circle group, which acts trivially on the frames, with the
connection of the product around it. -/
def geometricPoint : GeometricHnObject.{0} (n := 1) (𝓡 1)
    (contMDiff_trivialHom Circle (𝓡 1)) where
  toHnObject := FlatFrame.point 1
  chartedSpaceBundle := (FlatFrame.Development.refl 1).chartedSpaceBundle Circle 1
  isManifoldBundle := (FlatFrame.Development.refl 1).isManifold_bundle Circle (𝓡 1) 1
  isSmooth_bundle := (FlatFrame.Development.refl 1).isSmooth_bundle Circle (𝓡 1) 1
  differential := (FlatFrame.Development.refl 1).differential Circle (𝓡 1)
    (torsion_leviCivita (FlatFrame.Development.refl 1))

/-- The connection of a product with the circle is carried back by a map between the bases. -/
theorem mfderiv_mul_snd_prodMap (a b : ℝ) (p : Icc (0 : ℝ) 1 × Circle)
    (v : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) p) :
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) × Circle ↦ p.2⁻¹ * y.2)
        (Prod.map (FlatFrame.intervalMap a b) id p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
          (Prod.map (FlatFrame.intervalMap a b) id) p v) =
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) (fun y : Icc (0 : ℝ) 1 × Circle ↦ p.2⁻¹ * y.2) p v := by
  have hF : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.map (FlatFrame.intervalMap a b) (id : Circle → Circle)) :=
    (FlatFrame.contMDiff_intervalMap a b).prodMap contMDiff_id
  have hm : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
      (fun y : EuclideanSpace ℝ (Fin 1) × Circle ↦ p.2⁻¹ * y.2) :=
    contMDiff_const.mul contMDiff_snd
  exact (mfderiv_comp_apply p (hm.mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp)) v).symm

end Interval

section Metric

open Bordism HnStructureSanity

/-- The circle with its rotations of the plane is a symmetry type as the source has it: a compact
group whose image contains the special orthogonal group. -/
theorem exists_circleRotation_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    CompactSpace Circle ∧ ∃ z, (FlatFrame.circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) = A := by
  obtain ⟨h₀, h₁, h₂⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.1 hA
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = ⟨A 0 0, A 1 0⟩ := by
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
    rw [h₁, neg_sq] at h₂
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk, ← sq, ← sq, h₂]
  refine ⟨inferInstance, z, ?_⟩
  rw [FlatFrame.coe_circleRotation, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁]

/-- **The connection is that of the metric.**  For the rotations of the plane a Riemannian manifold
with a structure has one connection at most, so that of a geometric object is no further choice. -/
theorem geometricObject_connectionForm_eq
    (Y : GeometricHnObject.{0} (𝓡 1) FlatFrame.contMDiff_circleRotation)
    (D : DifferentialHnStructure (𝓡 1) ((𝓡 2).prod (𝓡 1)) FlatFrame.contMDiff_circleRotation
      Y.germ.hnStructure Y.isSmooth_bundle) :
    D.connectionForm = Y.differential.connectionForm :=
  connectionForm_eq_of_injective derivHom_circleRotation_injective D Y.differential

end Metric

section Bar

open Bordism SymmetryType

/-- The reflection of the bar involution reverses the orientation. -/
theorem det_barData {n : ℕ} [NeZero n] {G : Type u} [Group G] [TopologicalSpace G]
    {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} (B : BarData ρ) :
    (B.σ : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  rw [B.σ_eq_diagonal, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin n)]
  simp

end Bar

section Points

open Bordism ComplementaryLemmas.LineBordism

attribute [local instance] subsingleton_specialOrthogonalGroup

end Points

end BordismReflectionSanity

end
