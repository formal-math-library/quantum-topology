/-
The model of the doubles of handlebodies in the three-sphere.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SphereCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The three-sphere cut by a plane, with circles about an axis

The sphere is read in the coordinates `u = q₀ + i q₃` and `ω = q₁ + i q₂`.  The mirror changes the
sign of `q₂`: in space it is the reflection in the horizontal plane, and the north pole lies on
its mirror plane.  The circle of the real number `c` is given by `u = c`: in space it is the circle
about the first axis in the plane `X = c`, of radius `√(1 - c²)`, cut in halves by the plane.  A
tube about it is `u = c + ε x / √(1 + ‖x‖²)`, with longitudes of linking number zero.

Surgery on such circles gives the double of a handlebody, the two halves of space going to the two
copies.

## Main definitions

* `Canon.DoubleModel.uCoord`, `Canon.DoubleModel.fibreCoord`, `Canon.DoubleModel.ofModel`;
* `Canon.DoubleModel.mirror`, `Canon.DoubleModel.upperHalf`;
* `Canon.DoubleModel.circleTube`.

## Main results

* `Canon.DoubleModel.toSphereThree_mirrorSpace`: the mirror is the reflection in the plane;
* `Canon.DoubleModel.isOpenEmbedding_circleTube`,
  `Canon.DoubleModel.isLocalDiffeomorph_circleTube`.
-/

noncomputable section

open Set Complex Topology Module
open scoped Manifold ContDiff

namespace Canon.DoubleModel

/-- The coordinate of the plane of the handlebody. -/
def uCoord (q : SphereThree) : ℂ := ⟨q.1 0, q.1 3⟩

/-- The coordinate of the fibres. -/
def fibreCoord (q : SphereThree) : ℂ := ⟨q.1 1, q.1 2⟩

/-- The vector of a pair of coordinates. -/
def modelVec (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[p.1.re, p.2.re, p.2.im, p.1.im]

open Classical in
/-- The point of the sphere on the ray of a pair of coordinates. -/
def ofModel (p : ℂ × ℂ) : SphereThree :=
  if h : modelVec p = 0 then SphereThree.northPole
  else ⟨‖modelVec p‖⁻¹ • modelVec p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩

/-- The two complex coordinates of a point of the sphere give back the point. -/
theorem modelVec_coords (q : SphereThree) : modelVec (uCoord q, fibreCoord q) = q.1 := by
  ext i; fin_cases i <;> rfl

/-- The squared norms of the two coordinates add up to one. -/
theorem normSq_coords (q : SphereThree) : normSq (uCoord q) + normSq (fibreCoord q) = 1 := by
  simp only [normSq_apply, uCoord, fibreCoord]
  linarith [SphereThree.sq_sum_eq_one q]

/-- The squared length of a vector of coordinates. -/
theorem norm_modelVec_sq (p : ℂ × ℂ) : ‖modelVec p‖ ^ 2 = normSq p.1 + normSq p.2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [modelVec, normSq_apply]
  ring

/-- Two points with the same coordinates are equal. -/
theorem ext_coords {q q' : SphereThree} (hu : uCoord q = uCoord q')
    (hω : fibreCoord q = fibreCoord q') : q = q' := by
  refine Subtype.ext ?_
  rw [← modelVec_coords q, ← modelVec_coords q', hu, hω]

/-- A pair of unit length gives the point with these coordinates. -/
theorem coe_ofModel {p : ℂ × ℂ} (h : normSq p.1 + normSq p.2 = 1) :
    (ofModel p).1 = modelVec p := by
  have hn : ‖modelVec p‖ = 1 := by
    have := norm_modelVec_sq p
    rw [h] at this
    exact (sq_eq_one_iff.1 this).resolve_right (by linarith [norm_nonneg (modelVec p)])
  have h0 : modelVec p ≠ 0 := fun e => by simp [e] at hn
  simp [ofModel, h0, hn]

/-- The first coordinate of the point with given coordinates is the given one. -/
theorem uCoord_ofModel {p : ℂ × ℂ} (h : normSq p.1 + normSq p.2 = 1) :
    uCoord (ofModel p) = p.1 := by
  rw [uCoord, coe_ofModel h]
  exact Complex.ext (by simp [modelVec]) (by simp [modelVec])

/-- The second coordinate of the point with given coordinates is the given one. -/
theorem fibreCoord_ofModel {p : ℂ × ℂ} (h : normSq p.1 + normSq p.2 = 1) :
    fibreCoord (ofModel p) = p.2 := by
  rw [fibreCoord, coe_ofModel h]
  exact Complex.ext (by simp [modelVec]) (by simp [modelVec])

/-- A point is the one with its own coordinates. -/
theorem ofModel_coords (q : SphereThree) : ofModel (uCoord q, fibreCoord q) = q :=
  ext_coords (uCoord_ofModel (normSq_coords q)) (fibreCoord_ofModel (normSq_coords q))

/-- The vector of a pair of coordinates depends smoothly on them. -/
theorem contDiff_modelVec : ContDiff ℝ ∞ modelVec := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [modelVec]
  exacts [reCLM.contDiff.comp contDiff_fst, reCLM.contDiff.comp contDiff_snd,
    imCLM.contDiff.comp contDiff_snd, imCLM.contDiff.comp contDiff_fst]

/-- The projection on the sphere is smooth where the coordinates do not both vanish. -/
theorem contMDiffOn_ofModel :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ ofModel {p | modelVec p ≠ 0} := by
  have hU : IsOpen {p : ℂ × ℂ | modelVec p ≠ 0} :=
    isOpen_ne_fun contDiff_modelVec.continuous continuous_const
  refine contMDiffOn_toSphere hU (ContDiffOn.contMDiffOn ?_)
  refine ContDiffOn.congr (f := fun p => ‖modelVec p‖⁻¹ • modelVec p) (fun p hp => ?_)
    fun p hp => by simp [ofModel, show modelVec p ≠ 0 from hp]
  exact ((((contDiffAt_norm ℝ hp).comp _ contDiff_modelVec.contDiffAt).inv
    (norm_ne_zero_iff.2 hp)).smul contDiff_modelVec.contDiffAt).contDiffWithinAt

/-- The first coordinate is continuous. -/
theorem continuous_uCoord : Continuous uCoord := by
  have e : uCoord = fun q : SphereThree => ((q.1 0 : ℝ) : ℂ) + ((q.1 3 : ℝ) : ℂ) * I := by
    funext q; simp [uCoord, Complex.ext_iff]
  rw [e]; fun_prop

/-- The second coordinate is continuous. -/
theorem continuous_fibreCoord : Continuous fibreCoord := by
  have e : fibreCoord = fun q : SphereThree => ((q.1 1 : ℝ) : ℂ) + ((q.1 2 : ℝ) : ℂ) * I := by
    funext q; simp [fibreCoord, Complex.ext_iff]
  rw [e]; fun_prop

/-- The first coordinate is smooth. -/
theorem contMDiff_uCoord : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ uCoord := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have e : uCoord = (fun v : EuclideanSpace ℝ (Fin 4) => (v 0 : ℂ) + (v 3 : ℂ) * I) ∘
      Subtype.val := by
    funext q; simp [uCoord, Complex.ext_iff]
  rw [e]
  refine (ContDiff.contMDiff ?_).comp contMDiff_coe_sphere
  have h := fun i : Fin 4 => ofRealCLM.contDiff (n := ∞) |>.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (h 0).add ((h 3).mul contDiff_const)

/-- The second coordinate is smooth. -/
theorem contMDiff_fibreCoord : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fibreCoord := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have e : fibreCoord = (fun v : EuclideanSpace ℝ (Fin 4) => (v 1 : ℂ) + (v 2 : ℂ) * I) ∘
      Subtype.val := by
    funext q; simp [fibreCoord, Complex.ext_iff]
  rw [e]
  refine (ContDiff.contMDiff ?_).comp contMDiff_coe_sphere
  have h := fun i : Fin 4 => ofRealCLM.contDiff (n := ∞) |>.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (h 1).add ((h 2).mul contDiff_const)

/-! ### The mirror -/

/-- The mirror of the sphere. -/
def mirror (q : SphereThree) : SphereThree :=
  SphereThree.mk' !₂[q.1 0, q.1 1, -q.1 2, q.1 3] (by
    simp [SphereThree.sq_sum_eq_one q])

/-- The reflection of space in the horizontal plane. -/
def mirrorSpace (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, -v 2]

/-- The open upper half of the sphere. -/
def upperHalf : Set SphereThree := {q | 0 < q.1 2}

/-- The mirror keeps the first coordinate. -/
@[simp] theorem uCoord_mirror (q : SphereThree) : uCoord (mirror q) = uCoord q :=
  Complex.ext (by simp [uCoord, mirror, SphereThree.mk'])
    (by simp [uCoord, mirror, SphereThree.mk'])

/-- The mirror conjugates the second coordinate. -/
@[simp] theorem fibreCoord_mirror (q : SphereThree) :
    fibreCoord (mirror q) = (starRingEnd ℂ) (fibreCoord q) :=
  Complex.ext (by simp [fibreCoord, mirror, SphereThree.mk'])
    (by simp [fibreCoord, mirror, SphereThree.mk'])

/-- The upper half is where the second coordinate has positive imaginary part. -/
theorem mem_upperHalf {q : SphereThree} : q ∈ upperHalf ↔ 0 < (fibreCoord q).im := Iff.rfl

/-- The mirror is the reflection of space in the horizontal plane. -/
theorem toSphereThree_mirrorSpace (v : EuclideanSpace ℝ (Fin 3)) :
    toSphereThree (mirrorSpace v) = mirror (toSphereThree v) := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [mirror, mirrorSpace, toSphereThree, SphereThree.mk', sqLength, neg_div]

/-- The upper half is the upper half space. -/
theorem toSphereThree_mem_upperHalf {v : EuclideanSpace ℝ (Fin 3)} :
    toSphereThree v ∈ upperHalf ↔ 0 < v 2 := by
  simp [upperHalf, toSphereThree, SphereThree.mk', sqLength_add_one_pos]

/-! ### The tubes about the circles -/

/-- The plane coordinate of a point of a tube. -/
def discPoint (c ε : ℝ) (x : ℂ) : ℂ :=
  (c : ℂ) + ε • OpenPartialHomeomorph.univUnitBall x

/-- The tube about the circle of `c`. -/
def circleTube (c ε : ℝ) (p : Circle × ℂ) : SphereThree :=
  ofModel (discPoint c ε p.2, √(1 - normSq (discPoint c ε p.2)) • (p.1 : ℂ))

variable {c ε : ℝ}

/-- The disc of a tube is within `ε` of its centre. -/
theorem norm_discPoint_sub_lt (hε : 0 < ε) (x : ℂ) : ‖discPoint c ε x - c‖ < ε := by
  have h : OpenPartialHomeomorph.univUnitBall x ∈ Metric.ball (0 : ℂ) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x)
  rw [mem_ball_zero_iff] at h
  rw [discPoint, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_lt_of_lt_one_right hε h

/-- The disc of a tube lies in the open unit disc. -/
theorem normSq_discPoint_lt_one (hε : 0 < ε) (hc : |c| + ε ≤ 1) (x : ℂ) :
    normSq (discPoint c ε x) < 1 := by
  have h := norm_discPoint_sub_lt (c := c) hε x
  have h1 : ‖discPoint c ε x‖ < 1 := by
    have := norm_le_norm_sub_add (discPoint c ε x) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  rw [normSq_eq_norm_sq]
  exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero

/-- The radius of the circle over a point of the disc of a tube is positive. -/
theorem sqrt_discPoint_pos (hε : 0 < ε) (hc : |c| + ε ≤ 1) (x : ℂ) :
    0 < √(1 - normSq (discPoint c ε x)) :=
  Real.sqrt_pos.2 (sub_pos.2 (normSq_discPoint_lt_one hε hc x))

/-- The coordinates of a point of a tube satisfy the equation of the sphere. -/
theorem normSq_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) (p : Circle × ℂ) :
    normSq (discPoint c ε p.2) + normSq (√(1 - normSq (discPoint c ε p.2)) • (p.1 : ℂ)) = 1 := by
  rw [real_smul, normSq_mul, normSq_ofReal, Circle.normSq_coe, mul_one, Real.mul_self_sqrt
    (sub_pos.2 (normSq_discPoint_lt_one hε hc p.2)).le]
  ring

/-- The first coordinate on a tube is the point of the disc. -/
theorem uCoord_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) (p : Circle × ℂ) :
    uCoord (circleTube c ε p) = discPoint c ε p.2 :=
  uCoord_ofModel (normSq_circleTube hε hc p)

/-- The second coordinate on a tube is the point of the circle scaled to the radius over the disc.
-/
theorem fibreCoord_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) (p : Circle × ℂ) :
    fibreCoord (circleTube c ε p) = √(1 - normSq (discPoint c ε p.2)) • (p.1 : ℂ) :=
  fibreCoord_ofModel (normSq_circleTube hε hc p)

/-- The core of a tube is the circle `u = c`. -/
theorem uCoord_circleTube_zero (hε : 0 < ε) (hc : |c| + ε ≤ 1) (z : Circle) :
    uCoord (circleTube c ε (z, 0)) = c := by
  rw [uCoord_circleTube hε hc]
  simp [discPoint]

/-- A tube is a smooth map. -/
theorem contMDiff_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (circleTube c ε) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hd : ContDiff ℝ ∞ (discPoint c ε) :=
    contDiff_const.add ((OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)).const_smul ε)
  have hn : ContDiff ℝ ∞ fun x => √(1 - normSq (discPoint c ε x)) := by
    have h2 : ContDiff ℝ ∞ fun x => normSq (discPoint c ε x) := by
      simp only [normSq_eq_norm_sq]
      exact hd.norm_sq ℝ
    exact (contDiff_const.sub h2).sqrt fun x =>
      (sub_pos.2 (normSq_discPoint_lt_one hε hc x)).ne'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  intro p
  refine (contMDiffOn_ofModel.contMDiffAt
    ((isOpen_ne_fun contDiff_modelVec.continuous continuous_const).mem_nhds ?_)).comp p
    (((hd.contMDiff.comp contMDiff_snd) p).prodMk_space
      (((hn.contMDiff.comp contMDiff_snd).smul (hcoe.comp contMDiff_fst)) p))
  intro h0
  have := norm_modelVec_sq (discPoint c ε p.2,
    √(1 - normSq (discPoint c ε p.2)) • (p.1 : ℂ))
  simp only [normSq_circleTube hε hc] at this
  rw [h0, norm_zero] at this
  norm_num at this

/-- The points of a tube. -/
def tubeRegion (c ε : ℝ) : Set SphereThree := {q | ‖uCoord q - c‖ < ε}

/-- The region of a tube is open. -/
theorem isOpen_tubeRegion (c ε : ℝ) : IsOpen (tubeRegion c ε) :=
  isOpen_lt (continuous_norm.comp (continuous_uCoord.sub continuous_const)) continuous_const

/-- The second coordinate does not vanish on the region of a tube. -/
theorem fibreCoord_ne_zero_of_mem (hc : |c| + ε ≤ 1) {q : SphereThree}
    (hq : q ∈ tubeRegion c ε) : fibreCoord q ≠ 0 := by
  intro h0
  have h1 := normSq_coords q
  rw [h0, map_zero, add_zero, normSq_eq_norm_sq] at h1
  have h2 := norm_le_norm_sub_add (uCoord q) (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 : ‖uCoord q‖ = 1 := (sq_eq_one_iff.1 h1).resolve_right (by
    linarith [norm_nonneg (uCoord q)])
  have : ‖uCoord q - c‖ < ε := hq
  linarith

/-- The points off the axis. -/
def offAxis : TopologicalSpace.Opens SphereThree :=
  ⟨{q | fibreCoord q ≠ 0}, isOpen_ne_fun continuous_fibreCoord continuous_const⟩

/-- The angle of a point off the axis. -/
def fibreAngle (q : offAxis) : Circle :=
  ⟨‖fibreCoord q.1‖⁻¹ • fibreCoord q.1, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm q.2)⟩

/-- The angle off the axis is the second coordinate divided by its norm. -/
theorem coe_fibreAngle (q : offAxis) :
    (fibreAngle q : ℂ) = ‖fibreCoord q.1‖⁻¹ • fibreCoord q.1 := rfl

open Classical in
/-- The inverse of a tube. -/
def circleTubeInv (c ε : ℝ) (q : SphereThree) : Circle × ℂ :=
  (if h : q ∈ offAxis then fibreAngle ⟨q, h⟩ else 1,
    OpenPartialHomeomorph.univUnitBall.symm (ε⁻¹ • (uCoord q - c)))

/-- A tube lands in its region. -/
theorem circleTube_mem (hε : 0 < ε) (hc : |c| + ε ≤ 1) (p : Circle × ℂ) :
    circleTube c ε p ∈ tubeRegion c ε := by
  show ‖uCoord _ - _‖ < ε
  rw [uCoord_circleTube hε hc]
  exact norm_discPoint_sub_lt hε p.2

/-- The inverse of a tube undoes it. -/
theorem circleTubeInv_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) (p : Circle × ℂ) :
    circleTubeInv c ε (circleTube c ε p) = p := by
  have hs := sqrt_discPoint_pos hε hc p.2
  have hne : fibreCoord (circleTube c ε p) ≠ 0 :=
    fibreCoord_ne_zero_of_mem hc (circleTube_mem hε hc p)
  refine Prod.ext ?_ ?_
  · simp only [circleTubeInv]
    rw [dif_pos (show circleTube c ε p ∈ offAxis from hne)]
    refine Circle.ext ?_
    rw [coe_fibreAngle]
    rw [fibreCoord_circleTube hε hc, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hs.le, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  · simp only [circleTubeInv, uCoord_circleTube hε hc, discPoint, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul]
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)

/-- A tube undoes its inverse on its region. -/
theorem circleTube_circleTubeInv (hε : 0 < ε) (hc : |c| + ε ≤ 1) {q : SphereThree}
    (hq : q ∈ tubeRegion c ε) : circleTube c ε (circleTubeInv c ε q) = q := by
  have hne := fibreCoord_ne_zero_of_mem hc hq
  have hball : ε⁻¹ • (uCoord q - c) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε,
      mul_one]
    exact hq
  have hd : discPoint c ε (circleTubeInv c ε q).2 = uCoord q := by
    simp only [circleTubeInv, discPoint]
    rw [OpenPartialHomeomorph.univUnitBall.right_inv
      (show ε⁻¹ • (uCoord q - c) ∈ Metric.ball (0 : ℂ) 1 from hball), smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
  refine ext_coords (by rw [uCoord_circleTube hε hc, hd]) ?_
  rw [fibreCoord_circleTube hε hc, hd]
  have h1 : 1 - normSq (uCoord q) = normSq (fibreCoord q) := by linarith [normSq_coords q]
  rw [h1, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  simp only [circleTubeInv]
  rw [dif_pos (show q ∈ offAxis from hne), coe_fibreAngle]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]

/-- The angle is smooth off the axis. -/
theorem contMDiff_fibreAngle : ContMDiff (𝓡 3) (𝓡 1) ∞ fibreAngle := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine ContMDiff.codRestrict_sphere (n := 1) (fun p => ?_) fun p => (fibreAngle p).2
  refine (contMDiffAt_subtype_iff
    (f := fun x : SphereThree => ‖fibreCoord x‖⁻¹ • fibreCoord x) (U := offAxis)).2 ?_
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) (fibreCoord p.1) :=
    ((contDiffAt_norm ℝ p.2).inv (norm_ne_zero_iff.2 p.2)).smul contDiffAt_id
  exact hinv.contMDiffAt.comp p.1 (contMDiff_fibreCoord p.1)

/-- The inverse of a tube is smooth on its region. -/
theorem contMDiffOn_circleTubeInv (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    ContMDiffOn (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (circleTubeInv c ε) (tubeRegion c ε) := by
  intro q hq
  have hne := fibreCoord_ne_zero_of_mem hc hq
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
  · refine (contMDiffAt_subtype_iff (U := offAxis) (x := ⟨q, hne⟩)).1 ?_
    refine (contMDiff_fibreAngle _).congr_of_eventuallyEq (.of_forall fun p => ?_)
    exact dif_pos p.2
  · have hball : ε⁻¹ • (uCoord q - c) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε,
        mul_one]
      exact hq
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ =>
        OpenPartialHomeomorph.univUnitBall.symm (ε⁻¹ • (z - c))) (uCoord q) :=
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds hball)).comp (f := fun z : ℂ => ε⁻¹ • (z - (c : ℂ)))
        (uCoord q) ((contDiffAt_id.sub contDiffAt_const).const_smul ε⁻¹)
    exact h2.contMDiffAt.comp q (contMDiff_uCoord q)

/-- A tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (circleTube c ε) := fun p => ⟨{
    toFun := circleTube c ε
    invFun := circleTubeInv c ε
    source := univ
    target := tubeRegion c ε
    map_source' := fun q _ => circleTube_mem hε hc q
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun q _ => circleTubeInv_circleTube hε hc q
    right_inv' := fun _ hq => circleTube_circleTubeInv hε hc hq
    open_source := isOpen_univ
    open_target := isOpen_tubeRegion c ε
    contMDiffOn_toFun := (contMDiff_circleTube hε hc).contMDiffOn
    contMDiffOn_invFun := contMDiffOn_circleTubeInv hε hc },
    mem_univ p, fun _ _ => rfl⟩

/-- A tube is an open embedding. -/
theorem isOpenEmbedding_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    IsOpenEmbedding (circleTube c ε) :=
  .of_continuous_injective_isOpenMap (contMDiff_circleTube hε hc).continuous
    (Function.LeftInverse.injective (circleTubeInv_circleTube hε hc))
    (isLocalDiffeomorph_circleTube hε hc).isLocalHomeomorph.isOpenMap

/-- A tube fills its region. -/
theorem range_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    range (circleTube c ε) = tubeRegion c ε :=
  Subset.antisymm (range_subset_iff.2 (circleTube_mem hε hc))
    fun _ hq => ⟨_, circleTube_circleTubeInv hε hc hq⟩

/-- Tubes about circles far enough apart are disjoint. -/
theorem disjoint_tubeRegion {c' ε' : ℝ} (h : ε + ε' ≤ |c - c'|) :
    Disjoint (tubeRegion c ε) (tubeRegion c' ε') := disjoint_left.2 fun q h1 h2 => by
  have h3 := norm_sub_le_norm_sub_add_norm_sub (c : ℂ) (uCoord q) (c' : ℂ)
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (c : ℂ)] at h3
  have h1' : ‖uCoord q - c‖ < ε := h1
  have h2' : ‖uCoord q - c'‖ < ε' := h2
  linarith

/-- A tube misses the north pole. -/
theorem circleTube_ne_northPole (hε : 0 < ε) (hc : |c| + ε ≤ 1) (p : Circle × ℂ) :
    circleTube c ε p ≠ SphereThree.northPole := fun h => by
  have h1 := fibreCoord_ne_zero_of_mem hc (circleTube_mem hε hc p)
  rw [h] at h1
  exact h1 (Complex.ext (by simp [fibreCoord, SphereThree.northPole, SphereThree.mk'])
    (by simp [fibreCoord, SphereThree.northPole, SphereThree.mk']))

end Canon.DoubleModel

end
