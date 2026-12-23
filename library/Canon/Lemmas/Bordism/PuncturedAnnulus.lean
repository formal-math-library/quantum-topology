/-
The cylinder over the circle with a round disc removed, as a planar bordism.
-/
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.PlanarDomain.Elementary

/-!
# The punctured annulus

The cylinder over the circle is, in the plane, the round annulus between the radii `1 / 8` and
`1`.  Removing from it the open disc of radius `1 / 16` about `3 / 8` gives a region with two
holes, the closed unit disc minus the open discs of radius `1 / 16` about `3 / 8` and of radius
`1 / 8` about `0`.  This file makes it a bordism from `S¹ ⊔ S` to `S`, where `S¹` is the unit
circle of the Euclidean plane, which parametrises the boundary of the removed disc, and `S` is
the circle of complex numbers, which parametrises the two ends of the cylinder; and it gives
the map of this bordism into the cylinder and the chart of the cylinder in which the removed
disc is the unit disc.

## Main definitions

* `BordismB.puncturedAnnulus`: the bordism from `S¹ ⊔ S` to `S`.
* `BordismB.puncturedAnnulusMap`: its embedding in the cylinder over `S`.
* `BordismB.puncturedAnnulusChart`: the chart of the cylinder, defined on the open disc of
  radius `2` of the Euclidean plane, which carries the unit disc to the removed disc.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace PlanarDomain

/-- The centres of the two holes of the punctured annulus: `3 / 8` and `0`. -/
def puncturedCentre : Fin 2 → ℂ :=
  ![3 / 8, 0]

/-- The radii of the two holes of the punctured annulus: `1 / 16` and `1 / 8`. -/
def puncturedRadius : Fin 2 → ℝ :=
  ![1 / 16, 1 / 8]

/-- The radii of the two holes are positive. -/
theorem puncturedRadius_pos (i : Fin 2) : 0 < puncturedRadius i := by
  fin_cases i <;> norm_num [puncturedRadius]

/-- Each hole, enlarged by half of its radius, lies in the open disc of radius `1 / 2`. -/
theorem puncturedCentre_lt (i : Fin 2) :
    ‖puncturedCentre i‖ + 3 * puncturedRadius i / 2 < 1 / 2 := by
  fin_cases i <;> norm_num [puncturedCentre, puncturedRadius]

/-- The two holes, each enlarged by half of its radius, are disjoint. -/
theorem puncturedCentre_sep :
    Pairwise fun i j => 3 * puncturedRadius i / 2 + 3 * puncturedRadius j / 2 <
      ‖puncturedCentre i - puncturedCentre j‖ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [puncturedCentre, puncturedRadius]

/-- The punctured annulus in the plane: the closed unit disc with the open discs of radius
`1 / 16` about `3 / 8` and of radius `1 / 8` about `0` removed. -/
abbrev puncturedRegion : Set ℂ :=
  region puncturedCentre puncturedRadius

/-- Membership in the punctured annulus, spelled out. -/
theorem mem_puncturedRegion {z : ℂ} :
    z ∈ puncturedRegion ↔ ‖z‖ ≤ 1 ∧ 1 / 16 ≤ ‖z - 3 / 8‖ ∧ 1 / 8 ≤ ‖z‖ := by
  simp only [puncturedRegion, mem_region, Fin.forall_fin_two, puncturedRadius, puncturedCentre,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]

/-- The collar of the boundary of the punctured annulus, on the half-infinite cylinder over
`(Circle ⊕ Circle) ⊕ Circle`: the collars of the holes about `3 / 8` and `0`, then the collar
of the unit circle. -/
def puncturedCollar : EuclideanHalfSpace 1 × ((Circle ⊕ Circle) ⊕ Circle) → puncturedRegion :=
  BordismB.elimCollar
    (BordismB.elimCollar
      (holeCollar puncturedRadius_pos puncturedCentre_lt puncturedCentre_sep 0)
      (holeCollar puncturedRadius_pos puncturedCentre_lt puncturedCentre_sep 1))
    (outerCollar puncturedRadius_pos puncturedCentre_lt)

/-- The collar of the punctured annulus is a planar collar. -/
theorem isPlanarCollar_puncturedCollar :
    BordismB.IsPlanarCollar puncturedRegion puncturedCollar := by
  refine (((isPlanarCollar_holeCollar puncturedRadius_pos puncturedCentre_lt
    puncturedCentre_sep 0).elim
    (isPlanarCollar_holeCollar puncturedRadius_pos puncturedCentre_lt puncturedCentre_sep 1)
    (disjoint_range_holeCollar _ _ _ (by decide))).elim
    (isPlanarCollar_outerCollar puncturedRadius_pos puncturedCentre_lt) ?_)
  rw [BordismB.range_elimCollar, Set.disjoint_union_left]
  exact ⟨disjoint_range_holeCollar_outerCollar _ _ _ 0,
    disjoint_range_holeCollar_outerCollar _ _ _ 1⟩

/-- The punctured annulus is covered by its interior and the image of its collar. -/
theorem cover_puncturedCollar (z : puncturedRegion) :
    (z : ℂ) ∈ interior puncturedRegion ∨ z ∈ range puncturedCollar := by
  rw [puncturedCollar, BordismB.range_elimCollar, BordismB.range_elimCollar]
  rcases mem_interior_or_mem_range puncturedRadius_pos puncturedCentre_lt puncturedCentre_sep z
    with h | ⟨i, h⟩ | h
  · exact Or.inl h
  · fin_cases i
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

/-- The collar of the punctured annulus preserves orientation on the incoming part. -/
theorem preserves_puncturedCollar_inl :
    (BordismB.halfLine.prod (Surface.circleOrientation.sum Surface.circleOrientation)).Preserves
      planeOrientation (fun p => (puncturedCollar (p.1, Sum.inl p.2) : ℂ)) :=
  (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2
    ⟨preserves_holeCollar puncturedRadius_pos puncturedCentre_lt puncturedCentre_sep 0,
      preserves_holeCollar puncturedRadius_pos puncturedCentre_lt puncturedCentre_sep 1⟩

/-- The collar of the punctured annulus reverses orientation on the outgoing part. -/
theorem reverses_puncturedCollar_inr :
    (BordismB.halfLine.prod Surface.circleOrientation).Reverses planeOrientation
      (fun p => (puncturedCollar (p.1, Sum.inr p.2) : ℂ)) :=
  reverses_outerCollar puncturedRadius_pos puncturedCentre_lt

end PlanarDomain

namespace BordismB

/-- The punctured annulus as a bordism between circles of complex numbers: from two circles,
which parametrise the boundaries of the holes about `3 / 8` and `0`, to one circle. -/
def planarPuncturedAnnulus : BordismB (circle.sum circle) circle :=
  ofPlanarCollar PlanarDomain.puncturedCollar (PlanarDomain.isCompact_region _ _)
    PlanarDomain.isPlanarCollar_puncturedCollar PlanarDomain.cover_puncturedCollar
    PlanarDomain.preserves_puncturedCollar_inl PlanarDomain.reverses_puncturedCollar_inr

/-- The inclusion of the punctured annulus between circles of complex numbers into the
plane. -/
def planarPuncturedAnnulusVal : planarPuncturedAnnulus.carrier → ℂ :=
  ofPlanarCollarVal _ _ _ _ _ _

/-- The inclusion of the punctured annulus between circles of complex numbers is a planar
embedding. -/
theorem isPlanarEmbedding_planarPuncturedAnnulusVal :
    planarPuncturedAnnulus.IsPlanarEmbedding planarPuncturedAnnulusVal :=
  ⟨injective_ofPlanarCollarVal _ _ _ _ _ _, contMDiff_ofPlanarCollarVal _ _ _ _ _ _,
    fun J _ _ _ f x hf => contMDiffAt_of_ofPlanarCollarVal_comp _ _ _ _ _ _ J f x hf,
    preserves_ofPlanarCollarVal _ _ _ _ _ _⟩

/-- The image of the punctured annulus between circles of complex numbers in the plane. -/
theorem range_planarPuncturedAnnulusVal :
    range planarPuncturedAnnulusVal =
      {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 16 ≤ ‖z - 3 / 8‖ ∧ 1 / 8 ≤ ‖z‖} := by
  refine (range_ofPlanarCollarVal _ _ _ _ _ _).trans ?_
  ext z
  exact PlanarDomain.mem_puncturedRegion

/-- The punctured annulus, a bordism from the disjoint union of the unit circle of the
Euclidean plane and the circle of complex numbers to the circle of complex numbers. -/
def puncturedAnnulus :
    BordismB ((ClosedOrientedManifold.sphere 1).sum circle) circle :=
  planarPuncturedAnnulus.relabelIn
    (ClosedOrientedManifold.sumCongr circleSphereDiffeo.symm (Diffeomorph.refl (𝓡 1) _ ∞))
    (ClosedOrientedManifold.preserves_sumCongr preserves_circleSphereDiffeo.diffeomorph_symm
      (Manifold.Orientation.preserves_diffeomorph_refl _))

/-- The inclusion of the punctured annulus into the plane. -/
def puncturedAnnulusVal : puncturedAnnulus.carrier → ℂ :=
  fun x => planarPuncturedAnnulusVal x

/-- The inclusion of the punctured annulus into the plane is a planar embedding. -/
theorem isPlanarEmbedding_puncturedAnnulusVal :
    puncturedAnnulus.IsPlanarEmbedding puncturedAnnulusVal :=
  isPlanarEmbedding_planarPuncturedAnnulusVal

/-- The image of the punctured annulus in the plane. -/
theorem range_puncturedAnnulusVal :
    range puncturedAnnulusVal =
      {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 16 ≤ ‖z - 3 / 8‖ ∧ 1 / 8 ≤ ‖z‖} :=
  range_planarPuncturedAnnulusVal

/-- The circle of the Euclidean plane goes to the circle of radius `1 / 16` about `3 / 8`. -/
theorem puncturedAnnulusVal_inCollar_inl (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    puncturedAnnulusVal (puncturedAnnulus.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
      3 / 8 + (1 / 16 : ℂ) * (spherePointCircle z : ℂ) := by
  change PlanarDomain.polar (PlanarDomain.puncturedCentre 0) (PlanarDomain.puncturedRadius 0)
    (Manifold.halfLineCoord (Manifold.halfLineMk 0), spherePointCircle z) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, PlanarDomain.polar_zero_right]
  simp [PlanarDomain.puncturedCentre, PlanarDomain.puncturedRadius]

/-- The incoming circle of complex numbers goes to the circle of radius `1 / 8` about `0`. -/
theorem puncturedAnnulusVal_inCollar_inr (w : Circle) :
    puncturedAnnulusVal (puncturedAnnulus.inCollar (Manifold.halfLineMk 0, Sum.inr w)) =
      (1 / 8 : ℂ) * (w : ℂ) := by
  change PlanarDomain.polar (PlanarDomain.puncturedCentre 1) (PlanarDomain.puncturedRadius 1)
    (Manifold.halfLineCoord (Manifold.halfLineMk 0), w) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, PlanarDomain.polar_zero_right]
  simp [PlanarDomain.puncturedCentre, PlanarDomain.puncturedRadius]

/-- The outgoing circle goes to the unit circle. -/
theorem puncturedAnnulusVal_outCollar (w : Circle) :
    puncturedAnnulusVal (puncturedAnnulus.outCollar (Manifold.halfLineMk 0, w)) = (w : ℂ) := by
  change PlanarDomain.polar 0 1 (-Manifold.halfLineCoord (Manifold.halfLineMk 0), w) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, neg_zero, PlanarDomain.polar_zero_right]
  simp

end BordismB

namespace BordismB

/-! ### The cylinder as a round annulus -/

/-- The cylinder over the circle has a planar model onto the round annulus between the radii
`1 / 8` and `1`, its incoming circle going to the inner circle by `w ↦ w / 8` and its outgoing
circle to the unit circle by `w ↦ w`. -/
theorem exists_cylinderAnnulusVal :
    ∃ κ : (cylinder circle).carrier → ℂ, (cylinder circle).IsPlanarEmbedding κ ∧
      range κ = {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
      (∀ w : Circle, κ ((cylinder circle).inCollar (Manifold.halfLineMk 0, w)) =
        (1 / 8 : ℂ) * (w : ℂ)) ∧
      ∀ w : Circle, κ ((cylinder circle).outCollar (Manifold.halfLineMk 0, w)) = (w : ℂ) := by
  obtain ⟨κ, hκ, hr, hin, hout⟩ :=
    exists_isPlanarEmbedding_cylinder (ρ₀ := 1 / 8) (by norm_num) (by norm_num)
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine ⟨κ, hκ, hr, fun w => ?_, fun w => ?_⟩
  · refine (hin (Manifold.halfLineMk 0, w) (by rw [h0]; norm_num)).trans ?_
    rw [h0, PlanarDomain.polar_zero_right]
    simp
  · refine (hout (Manifold.halfLineMk 0, w) (by rw [h0]; norm_num)).trans ?_
    rw [h0, neg_zero, PlanarDomain.polar_zero_right]
    simp

/-- A planar model of the cylinder over the circle, onto the round annulus between the radii
`1 / 8` and `1`. -/
def cylinderAnnulusVal : (cylinder circle).carrier → ℂ :=
  Classical.choose exists_cylinderAnnulusVal

/-- The planar model of the cylinder over the circle is a planar embedding. -/
theorem isPlanarEmbedding_cylinderAnnulusVal :
    (cylinder circle).IsPlanarEmbedding cylinderAnnulusVal :=
  (Classical.choose_spec exists_cylinderAnnulusVal).1

/-- The image of the planar model of the cylinder over the circle is the round annulus between
the radii `1 / 8` and `1`. -/
theorem range_cylinderAnnulusVal :
    range cylinderAnnulusVal = {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
  (Classical.choose_spec exists_cylinderAnnulusVal).2.1

/-- The incoming end of the cylinder goes to the circle of radius `1 / 8`. -/
theorem cylinderAnnulusVal_inCollar (w : Circle) :
    cylinderAnnulusVal ((cylinder circle).inCollar (Manifold.halfLineMk 0, w)) =
      (1 / 8 : ℂ) * (w : ℂ) :=
  (Classical.choose_spec exists_cylinderAnnulusVal).2.2.1 w

/-- The outgoing end of the cylinder goes to the unit circle. -/
theorem cylinderAnnulusVal_outCollar (w : Circle) :
    cylinderAnnulusVal ((cylinder circle).outCollar (Manifold.halfLineMk 0, w)) = (w : ℂ) :=
  (Classical.choose_spec exists_cylinderAnnulusVal).2.2.2 w

/-- The cylinder over the circle has a point. -/
instance nonempty_cylinder_circle : Nonempty (cylinder circle).carrier :=
  ⟨(cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle))⟩

/-- The point of the cylinder over a point of the annulus. -/
def cylinderAnnulusInv (z : ℂ) : (cylinder circle).carrier :=
  invFun cylinderAnnulusVal z

/-- The point of the cylinder over a point of the round annulus lies over it. -/
theorem cylinderAnnulusVal_cylinderAnnulusInv {z : ℂ} (h1 : 1 / 8 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) :
    cylinderAnnulusVal (cylinderAnnulusInv z) = z :=
  invFun_eq (by
    have : z ∈ range cylinderAnnulusVal := by
      rw [range_cylinderAnnulusVal]
      exact ⟨h1, h2⟩
    exact this)

/-- A point of the cylinder is the point over its image in the plane. -/
theorem cylinderAnnulusInv_cylinderAnnulusVal (y : (cylinder circle).carrier) :
    cylinderAnnulusInv (cylinderAnnulusVal y) = y :=
  leftInverse_invFun isPlanarEmbedding_cylinderAnnulusVal.1 y

/-- The image of a point of the cylinder has absolute value between `1 / 8` and `1`. -/
theorem norm_cylinderAnnulusVal (y : (cylinder circle).carrier) :
    1 / 8 ≤ ‖cylinderAnnulusVal y‖ ∧ ‖cylinderAnnulusVal y‖ ≤ 1 := by
  have : cylinderAnnulusVal y ∈ range cylinderAnnulusVal := mem_range_self y
  rw [range_cylinderAnnulusVal] at this
  exact this

/-! ### The punctured annulus in the cylinder -/

/-- The image of a point of the punctured annulus lies in the closed unit disc, outside the open
disc of radius `1 / 16` about `3 / 8` and outside the open disc of radius `1 / 8` about `0`. -/
theorem norm_puncturedAnnulusVal (x : puncturedAnnulus.carrier) :
    ‖puncturedAnnulusVal x‖ ≤ 1 ∧ 1 / 16 ≤ ‖puncturedAnnulusVal x - 3 / 8‖ ∧
      1 / 8 ≤ ‖puncturedAnnulusVal x‖ := by
  have : puncturedAnnulusVal x ∈ range puncturedAnnulusVal := mem_range_self x
  rw [range_puncturedAnnulusVal] at this
  exact this

/-- The embedding of the punctured annulus in the cylinder over the circle: the point of the
cylinder over the same point of the plane. -/
def puncturedAnnulusMap (x : puncturedAnnulus.carrier) : (cylinder circle).carrier :=
  cylinderAnnulusInv (puncturedAnnulusVal x)

/-- The embedding of the punctured annulus in the cylinder lies over its inclusion into the
plane. -/
theorem cylinderAnnulusVal_puncturedAnnulusMap (x : puncturedAnnulus.carrier) :
    cylinderAnnulusVal (puncturedAnnulusMap x) = puncturedAnnulusVal x :=
  cylinderAnnulusVal_cylinderAnnulusInv (norm_puncturedAnnulusVal x).2.2
    (norm_puncturedAnnulusVal x).1

/-- The embedding of the punctured annulus in the cylinder is injective. -/
theorem injective_puncturedAnnulusMap : Injective puncturedAnnulusMap := fun x y h =>
  isPlanarEmbedding_puncturedAnnulusVal.1 (by
    rw [← cylinderAnnulusVal_puncturedAnnulusMap, ← cylinderAnnulusVal_puncturedAnnulusMap, h])

/-- The embedding of the punctured annulus in the cylinder is smooth. -/
theorem contMDiff_puncturedAnnulusMap : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ puncturedAnnulusMap := by
  refine isPlanarEmbedding_cylinderAnnulusVal.isSmoothDomain.contMDiff_of_comp ?_
  have h : cylinderAnnulusVal ∘ puncturedAnnulusMap = puncturedAnnulusVal :=
    funext cylinderAnnulusVal_puncturedAnnulusMap
  rw [h]
  exact isPlanarEmbedding_puncturedAnnulusVal.2.1

/-- A map into the punctured annulus is smooth at a point as soon as its composite with the
embedding in the cylinder is. -/
theorem contMDiffAt_of_puncturedAnnulusMap_comp {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] (f : X → puncturedAnnulus.carrier) (x : X)
    (hf : ContMDiffAt J (𝓡∂ 2) ∞ (puncturedAnnulusMap ∘ f) x) : ContMDiffAt J (𝓡∂ 2) ∞ f x := by
  refine isPlanarEmbedding_puncturedAnnulusVal.2.2.1 J f x ?_
  have h : puncturedAnnulusVal ∘ f = cylinderAnnulusVal ∘ (puncturedAnnulusMap ∘ f) := by
    funext y
    exact (cylinderAnnulusVal_puncturedAnnulusMap (f y)).symm
  rw [h]
  exact isPlanarEmbedding_cylinderAnnulusVal.2.1.contMDiffAt.comp x hf

/-- The embedding of the punctured annulus in the cylinder preserves orientation. -/
theorem preserves_puncturedAnnulusMap :
    puncturedAnnulus.orientation.Preserves (cylinder circle).orientation puncturedAnnulusMap := by
  intro x
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := cylinderAnnulusVal)
    (isPlanarEmbedding_cylinderAnnulusVal.preserves _) ?_
    (isPlanarEmbedding_cylinderAnnulusVal.2.1.mdifferentiableAt (by simp))
    (contMDiff_puncturedAnnulusMap.mdifferentiableAt (by simp))
  have h : cylinderAnnulusVal ∘ puncturedAnnulusMap = puncturedAnnulusVal :=
    funext cylinderAnnulusVal_puncturedAnnulusMap
  rw [h]
  exact isPlanarEmbedding_puncturedAnnulusVal.preserves x

/-! ### The chart of the removed disc -/

/-- The affine map of the Euclidean plane onto the complex plane which carries the unit disc
onto the disc of radius `1 / 16` about `3 / 8`. -/
def puncturePlacement (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  3 / 8 + (1 / 16 : ℂ) * Complex.orthonormalBasisOneI.repr.symm x

/-- The placement carries a point at distance `‖x‖` from the origin to a point at distance
`‖x‖ / 16` from `3 / 8`. -/
theorem norm_puncturePlacement_sub (x : EuclideanSpace ℝ (Fin 2)) :
    ‖puncturePlacement x - 3 / 8‖ = ‖x‖ / 16 := by
  rw [puncturePlacement, add_sub_cancel_left, norm_mul, LinearIsometryEquiv.norm_map]
  norm_num
  ring

/-- The placement carries the open disc of radius `2` into the round annulus between the radii
`1 / 8` and `1`. -/
theorem norm_puncturePlacement {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 2) :
    1 / 8 ≤ ‖puncturePlacement x‖ ∧ ‖puncturePlacement x‖ ≤ 1 := by
  have h := norm_puncturePlacement_sub x
  have h1 := norm_sub_norm_le (3 / 8 : ℂ) (3 / 8 - puncturePlacement x)
  have h2 := norm_add_le (3 / 8 : ℂ) (puncturePlacement x - 3 / 8)
  have e1 : (3 / 8 : ℂ) - (3 / 8 - puncturePlacement x) = puncturePlacement x := by ring
  have e2 : (3 / 8 : ℂ) + (puncturePlacement x - 3 / 8) = puncturePlacement x := by ring
  have e3 : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by norm_num
  rw [e1, norm_sub_rev, h, e3] at h1
  rw [e2, h, e3] at h2
  constructor <;> linarith

/-- The placement is smooth. -/
theorem contDiff_puncturePlacement : ContDiff ℝ ∞ puncturePlacement :=
  contDiff_const.add (contDiff_const.mul Complex.orthonormalBasisOneI.repr.symm.contDiff)

/-- The chart of the cylinder over the circle in which the removed disc is the unit disc: a
diffeomorphism from the open disc of radius `2` of the Euclidean plane onto the part of the
cylinder over the open disc of radius `1 / 8` about `3 / 8`. -/
def puncturedAnnulusChart :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (EuclideanSpace ℝ (Fin 2))
      (cylinder circle).carrier ∞ where
  toFun x := cylinderAnnulusInv (puncturePlacement x)
  invFun y := Complex.orthonormalBasisOneI.repr ((16 : ℂ) * (cylinderAnnulusVal y - 3 / 8))
  source := Metric.ball 0 2
  target := cylinderAnnulusVal ⁻¹' Metric.ball (3 / 8) (1 / 8)
  map_source' x hx := by
    have hx' : ‖x‖ < 2 := by simpa using hx
    change cylinderAnnulusVal (cylinderAnnulusInv (puncturePlacement x)) ∈ Metric.ball _ _
    rw [cylinderAnnulusVal_cylinderAnnulusInv (norm_puncturePlacement hx').1
      (norm_puncturePlacement hx').2, mem_ball_iff_norm, norm_puncturePlacement_sub]
    linarith
  map_target' y hy := by
    have hy' : ‖cylinderAnnulusVal y - 3 / 8‖ < 1 / 8 := mem_ball_iff_norm.1 hy
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_mul]
    norm_num
    linarith
  left_inv' x hx := by
    have hx' : ‖x‖ < 2 := by simpa using hx
    change Complex.orthonormalBasisOneI.repr ((16 : ℂ) *
      (cylinderAnnulusVal (cylinderAnnulusInv (puncturePlacement x)) - 3 / 8)) = x
    rw [cylinderAnnulusVal_cylinderAnnulusInv (norm_puncturePlacement hx').1
      (norm_puncturePlacement hx').2, puncturePlacement, add_sub_cancel_left, ← mul_assoc,
      show ((16 : ℂ) * (1 / 16 : ℂ)) = 1 by norm_num, one_mul,
      LinearIsometryEquiv.apply_symm_apply]
  right_inv' y hy := by
    rw [puncturePlacement, LinearIsometryEquiv.symm_apply_apply, ← mul_assoc]
    norm_num
    exact cylinderAnnulusInv_cylinderAnnulusVal y
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball.preimage isPlanarEmbedding_cylinderAnnulusVal.continuous
  contMDiffOn_toFun := by
    refine isPlanarEmbedding_cylinderAnnulusVal.isSmoothDomain.contMDiffOn_of_comp
      Metric.isOpen_ball ?_
    refine (contMDiff_iff_contDiff.mpr contDiff_puncturePlacement).contMDiffOn.congr ?_
    intro x hx
    have hx' : ‖x‖ < 2 := by simpa using hx
    exact cylinderAnnulusVal_cylinderAnnulusInv (norm_puncturePlacement hx').1
      (norm_puncturePlacement hx').2
  contMDiffOn_invFun := by
    have h1 : ContDiff ℝ ∞ (fun z : ℂ =>
        Complex.orthonormalBasisOneI.repr ((16 : ℂ) * (z - 3 / 8))) :=
      Complex.orthonormalBasisOneI.repr.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact ((contMDiff_iff_contDiff.mpr h1).comp
      isPlanarEmbedding_cylinderAnnulusVal.2.1).contMDiffOn

/-- The chart of the removed disc carries a point to the point of the cylinder over its
placement. -/
theorem puncturedAnnulusChart_apply (x : EuclideanSpace ℝ (Fin 2)) :
    puncturedAnnulusChart x = cylinderAnnulusInv (puncturePlacement x) :=
  rfl

/-- The chart of the removed disc is defined on the open disc of radius `2`. -/
theorem puncturedAnnulusChart_source : puncturedAnnulusChart.source = Metric.ball 0 2 :=
  rfl

/-- The image of the punctured annulus in the cylinder is the complement of the image of the
open unit disc under the chart. -/
theorem range_puncturedAnnulusMap :
    range puncturedAnnulusMap = (puncturedAnnulusChart '' Metric.ball 0 1)ᶜ := by
  ext y
  simp only [mem_range, mem_compl_iff, mem_image, not_exists, not_and]
  constructor
  · rintro ⟨x, rfl⟩ v hv h
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hv2 : ‖v‖ < 2 := by linarith
    have e := congrArg cylinderAnnulusVal h
    rw [puncturedAnnulusChart_apply, cylinderAnnulusVal_cylinderAnnulusInv
      (norm_puncturePlacement hv2).1 (norm_puncturePlacement hv2).2,
      cylinderAnnulusVal_puncturedAnnulusMap] at e
    have h1 := (norm_puncturedAnnulusVal x).2.1
    rw [← e, norm_puncturePlacement_sub] at h1
    linarith
  · intro h
    have hy := norm_cylinderAnnulusVal y
    have hmem : cylinderAnnulusVal y ∈ range puncturedAnnulusVal := by
      rw [range_puncturedAnnulusVal]
      refine ⟨hy.2, ?_, hy.1⟩
      by_contra hlt
      rw [not_le] at hlt
      refine h (Complex.orthonormalBasisOneI.repr ((16 : ℂ) * (cylinderAnnulusVal y - 3 / 8)))
        ?_ ?_
      · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_mul]
        norm_num
        linarith
      · rw [puncturedAnnulusChart_apply, puncturePlacement,
          LinearIsometryEquiv.symm_apply_apply, ← mul_assoc]
        norm_num
        exact cylinderAnnulusInv_cylinderAnnulusVal y
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, by rw [puncturedAnnulusMap, hx, cylinderAnnulusInv_cylinderAnnulusVal]⟩

/-- The circle of the Euclidean plane is carried to the boundary of the removed disc by the
chart. -/
theorem puncturedAnnulusMap_inCollar_inl
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    puncturedAnnulusMap (puncturedAnnulus.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
      puncturedAnnulusChart z := by
  rw [puncturedAnnulusChart_apply, puncturedAnnulusMap, puncturedAnnulusVal_inCollar_inl,
    puncturePlacement, coe_spherePointCircle]

/-- The incoming circle of complex numbers is carried to the incoming end of the cylinder. -/
theorem puncturedAnnulusMap_inCollar_inr (w : Circle) :
    puncturedAnnulusMap (puncturedAnnulus.inCollar (Manifold.halfLineMk 0, Sum.inr w)) =
      (cylinder circle).inCollar (Manifold.halfLineMk 0, w) := by
  rw [puncturedAnnulusMap, puncturedAnnulusVal_inCollar_inr, ← cylinderAnnulusVal_inCollar,
    cylinderAnnulusInv_cylinderAnnulusVal]

/-- The outgoing circle is carried to the outgoing end of the cylinder. -/
theorem puncturedAnnulusMap_outCollar (w : Circle) :
    puncturedAnnulusMap (puncturedAnnulus.outCollar (Manifold.halfLineMk 0, w)) =
      (cylinder circle).outCollar (Manifold.halfLineMk 0, w) := by
  rw [puncturedAnnulusMap, puncturedAnnulusVal_outCollar, ← cylinderAnnulusVal_outCollar,
    cylinderAnnulusInv_cylinderAnnulusVal]

end BordismB
