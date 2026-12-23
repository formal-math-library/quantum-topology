import Canon.Lemmas.Bordism.WindowAnnulus
import Canon.Lemmas.Bordism.AnnulusCircleChart

/-!
# The annulus as two cylinders glued along a circle

The lower cylinder, whose circle `{u = 1}` is black, and the upper cylinder, whose circle
`{u = 0}` is black, are included into the annulus as its lower and its upper half; the two
black circles, both parametrised by the standard circle of the plane, go to the seam
`{u = 1/2}`. This file records the facts about this picture that make it a gluing of
open-closed cobordisms along a circle: the two cylinders, the charts of their black circles,
the properties of the two inclusions, the seam, the faces and the colours.

* `WindowAnnulus.lowerCylinder`, `WindowAnnulus.upperCylinder`: the cylinders with the black
  end `{u = 1}`, respectively `{u = 0}`.
* `WindowAnnulus.circleChart`: the chart of the circle `{u = e}` by the standard circle.
* `WindowAnnulus.halves_clauses`: the two inclusions and the seam.
* `WindowAnnulus.face_zero_glued`, `WindowAnnulus.face_one_glued`: the faces of the annulus.
* `WindowAnnulus.colouring_lowerHalf`, `WindowAnnulus.colouring_upperHalf`: the colours.
* `WindowAnnulus.isPreconnected_stdCircle`: the standard circle is connected.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff Real

noncomputable section

namespace WindowAnnulus

/-! ### The two cylinders -/

/-- The lower cylinder: the annulus `S¹ × [0, 1]` whose circle `{u = 0}` is a window of the
colour `a` and whose circle `{u = 1}` is black. -/
def lowerCylinder {S : Type} (a : S) : OpenClosedCobordism.{0} S where
  carrier := Ann
  faces := endFaces 1 0
  orientation := orientation
  colouring _ := a

/-- The upper cylinder: the annulus `S¹ × [0, 1]` whose circle `{u = 0}` is black and whose
circle `{u = 1}` is a window of the colour `b`. -/
def upperCylinder {S : Type} (b : S) : OpenClosedCobordism.{0} S where
  carrier := Ann
  faces := endFaces 0 1
  orientation := orientation
  colouring _ := b

/-- The black boundary of the lower cylinder is its circle `{u = 1}`. -/
theorem lowerCylinder_face_zero {S : Type} (a : S) :
    (lowerCylinder a).faces.face 0 = circ 1 :=
  endFaces_one_zero_face_zero

/-- The coloured boundary of the lower cylinder is its circle `{u = 0}`. -/
theorem lowerCylinder_face_one {S : Type} (a : S) :
    (lowerCylinder a).faces.face 1 = circ 0 :=
  endFaces_one_zero_face_one

/-- The black boundary of the upper cylinder is its circle `{u = 0}`. -/
theorem upperCylinder_face_zero {S : Type} (b : S) :
    (upperCylinder b).faces.face 0 = circ 0 :=
  endFaces_zero_one_face_zero

/-- The coloured boundary of the upper cylinder is its circle `{u = 1}`. -/
theorem upperCylinder_face_one {S : Type} (b : S) :
    (upperCylinder b).faces.face 1 = circ 1 :=
  endFaces_zero_one_face_one

/-! ### The charts of the circles by the standard circle -/

/-- The circle component of the standard one-manifolds is the standard circle of the plane:
radius `1/4`, centre `(1, 0)`. -/
theorem stdOneManifold_eq_stdCircle : stdOneManifold 0 ![0] = stdCircle := by
  ext q
  simp [stdOneManifold, stdCircle]

/-- On the standard circle the unit tangent of the standard one-manifolds is the
counterclockwise unit tangent of the circle. -/
theorem stdTangent_circle {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdOneManifold 0 ![0]) :
    stdTangent 0 ![0] q = stdCircleTangent q := by
  rw [stdOneManifold_eq_stdCircle] at hq
  have hr := round_coord_zero hq
  rw [mem_stdCircle] at hq
  unfold stdTangent stdCircleTangent
  rw [if_pos ⟨0, rfl, by simpa using hq⟩, hr]
  simp

/-- The chart of the circle `{u = e}` of the annulus by the standard circle of the plane. -/
def circleChart (e : unitInterval) (p : stdOneManifold 0 ![0]) : Ann := circleMap e p.1

/-- Extended to the plane by any constant, the chart of a circle is `circleMap` on the
standard circle. -/
theorem extend_circleChart (e : unitInterval) (x : Ann) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ stdOneManifold 0 ![0]) :
    Function.extend Subtype.val (circleChart e) (fun _ => x) q = circleMap e q :=
  Subtype.val_injective.extend_apply (circleChart e) (fun _ => x) ⟨q, hq⟩

/-- The point of a given angle lies on the circle component of the standard one-manifolds. -/
theorem circleInverse_mem_stdOneManifold (x : Ann) : circleInverse x ∈ stdOneManifold 0 ![0] :=
  stdOneManifold_eq_stdCircle ▸ circleInverse_mem x

/-- The chart of the circle `{u = e}` by the standard circle is onto that circle. -/
theorem range_circleChart (e : unitInterval) : range (circleChart e) = circ e := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro hx
    refine ⟨⟨circleInverse x, circleInverse_mem_stdOneManifold x⟩, ?_⟩
    show circleMap e (circleInverse x) = x
    rw [circleMap_circleInverse]
    exact ext_coord rfl (congrArg Subtype.val (show e = rc x from hx.symm))

/-- The chart of the top circle followed by the lower half is the chart of the bottom circle
followed by the upper half. -/
theorem lowerHalf_circleChart (p : stdOneManifold 0 ![0]) :
    lowerHalf (circleChart 1 p) = upperHalf (circleChart 0 p) :=
  lowerHalf_top_eq_upperHalf_bottom _

/-- The two halves of the annulus meet in the seam: the image of the standard circle. -/
theorem range_lowerHalf_inter_range_upperHalf :
    range lowerHalf ∩ range upperHalf = range (lowerHalf ∘ circleChart 1) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    rw [range_lowerHalf] at h1
    rw [range_upperHalf] at h2
    have hx : (rc x : ℝ) = 1 / 2 := le_antisymm h1 h2
    refine ⟨⟨circleInverse x, circleInverse_mem_stdOneManifold x⟩, ?_⟩
    show lowerHalf (circleMap 1 (circleInverse x)) = x
    rw [circleMap_circleInverse]
    refine ext_coord rfl ?_
    show ((1 : unitInterval) : ℝ) / 2 = rc x
    rw [hx]
    simp
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨circleChart 0 p, (lowerHalf_circleChart p).symm⟩⟩

/-- A point of the standard circle, for tests: the point of the angle of `(0, 0)`. -/
def stdCirclePoint : stdOneManifold 0 ![0] :=
  ⟨circleInverse (pt 0 0), circleInverse_mem_stdOneManifold _⟩

/-- The chart of the circle `{u = e}` has a smooth left inverse and is smooth along the
standard circle. -/
theorem circleChart_clauses (e : unitInterval) :
    (∃ Ψ : Ann → EuclideanSpace ℝ (Fin 2),
      ContMDiffOn (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ Ψ (range (circleChart e)) ∧
        ∀ p, Ψ (circleChart e p) = p) ∧
    ∀ p : stdOneManifold 0 ![0],
      ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
        (Function.extend Subtype.val (circleChart e) fun _ => circleChart e p)
        (stdOneManifold 0 ![0]) p :=
  ⟨⟨circleInverse, contMDiff_circleInverse.contMDiffOn,
      fun p => circleInverse_circleMap e (stdOneManifold_eq_stdCircle ▸ p.2)⟩,
    fun p => contMDiffWithinAt_of_eq_circleMap e (fun _ hq => extend_circleChart e _ hq) p.2
      (circleComplex_ne_zero (stdOneManifold_eq_stdCircle ▸ p.2))⟩

/-- In a set that is the circle `{u = e}`, the image of the chart of that circle is open and
closed: it is everything. -/
theorem isClopen_preimage_range_circleChart (e : unitInterval) {A : Set Ann}
    (hA : A = circ e) : IsClopen (((↑) : A → Ann) ⁻¹' range (circleChart e)) := by
  have h : ((↑) : A → Ann) ⁻¹' range (circleChart e) = univ := by
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    rw [range_circleChart, ← hA]
    exact x.2
  rw [h]
  exact isClopen_univ

/-! ### The gluing -/

/-- The inclusions of the annulus as its lower and as its upper half are smooth closed
embeddings with injective derivatives, they preserve the orientation, their images cover the
annulus and meet in the image of the standard circle, where the chart of the top circle
followed by the lower half is the chart of the bottom circle followed by the upper half. -/
theorem halves_clauses :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞
        lowerHalf ∧
      IsClosedEmbedding lowerHalf ∧
      (∀ x, Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 2)
        (modelWithCornersEuclideanQuadrant 2) lowerHalf x)) ∧
      ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞
        upperHalf ∧
      IsClosedEmbedding upperHalf ∧
      (∀ x, Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 2)
        (modelWithCornersEuclideanQuadrant 2) upperHalf x)) ∧
      orientation.IsPreservedBy orientation lowerHalf ∧
      orientation.IsPreservedBy orientation upperHalf ∧
      range lowerHalf ∪ range upperHalf = univ ∧
      range lowerHalf ∩ range upperHalf = range (lowerHalf ∘ circleChart 1) ∧
      lowerHalf ∘ circleChart 1 = upperHalf ∘ circleChart 0 :=
  ⟨contMDiff_vert σLow (1 / 2) 0 coe_σLow,
    isClosedEmbedding_vert continuous_σLow injective_σLow,
    injective_mfderiv_vert σLow (1 / 2) 0 coe_σLow (by norm_num),
    contMDiff_vert σUp (1 / 2) (1 / 2) coe_σUp,
    isClosedEmbedding_vert continuous_σUp injective_σUp,
    injective_mfderiv_vert σUp (1 / 2) (1 / 2) coe_σUp (by norm_num),
    isPreservedBy_vert σLow (1 / 2) 0 coe_σLow (by norm_num),
    isPreservedBy_vert σUp (1 / 2) (1 / 2) coe_σUp (by norm_num),
    range_lowerHalf_union_range_upperHalf, range_lowerHalf_inter_range_upperHalf,
    funext lowerHalf_circleChart⟩

/-- The annulus without black boundary has no black boundary left once the black circles of
the two cylinders are glued. -/
theorem face_zero_glued {S : Type} (a b c d : S) :
    (annulus c d).faces.face 0 =
      lowerHalf '' ((lowerCylinder a).faces.face 0 \ range (circleChart 1)) ∪
        upperHalf '' ((upperCylinder b).faces.face 0 \ range (circleChart 0)) := by
  rw [lowerCylinder_face_zero, upperCylinder_face_zero, range_circleChart, range_circleChart,
    Set.sdiff_self, Set.sdiff_self, image_empty, image_empty, union_empty]
  rfl

/-- The coloured boundary of the annulus is the union of the coloured boundaries of the two
cylinders. -/
theorem face_one_glued {S : Type} (a b c d : S) :
    (annulus c d).faces.face 1 =
      lowerHalf '' (lowerCylinder a).faces.face 1 ∪
        upperHalf '' (upperCylinder b).faces.face 1 := by
  rw [lowerCylinder_face_one, upperCylinder_face_one, image_lowerHalf_circ_zero,
    image_upperHalf_circ_one]
  rfl

/-- A coloured boundary point of the annulus that comes from the coloured boundary of the
lower cylinder has the colour of the circle `{u = 0}`. -/
theorem colouring_lowerHalf {S : Type} (a c d : S) (x : (annulus c d).faces.face 1)
    (y : (lowerCylinder a).faces.face 1) (h : x.1 = lowerHalf y.1) :
    (annulus c d).colouring (.mk x) = c := by
  have hy : rc y.1 = 0 := (Set.ext_iff.1 (lowerCylinder_face_one a) y.1).1 y.2
  refine colouring_of_rc_eq_zero c d x (Subtype.ext ?_)
  rw [h]
  show (rc y.1 : ℝ) / 2 = ((0 : unitInterval) : ℝ)
  rw [hy]
  simp

/-- A coloured boundary point of the annulus that comes from the coloured boundary of the
upper cylinder has the colour of the circle `{u = 1}`. -/
theorem colouring_upperHalf {S : Type} (b c d : S) (x : (annulus c d).faces.face 1)
    (y : (upperCylinder b).faces.face 1) (h : x.1 = upperHalf y.1) :
    (annulus c d).colouring (.mk x) = d := by
  have hy : rc y.1 = 1 := (Set.ext_iff.1 (upperCylinder_face_one b) y.1).1 y.2
  refine colouring_of_rc_eq_one c d x (Subtype.ext ?_)
  rw [h]
  show (1 + (rc y.1 : ℝ)) / 2 = ((1 : unitInterval) : ℝ)
  rw [hy]
  norm_num

/-- The standard circle of the plane is connected: it is the image of the circle `ℝ / ℤ`. -/
theorem isPreconnected_stdCircle : IsPreconnected (stdOneManifold 0 ![0]) := by
  have h : stdOneManifold 0 ![0] = range fun z : UnitAddCircle => circleInverse (pt z 0) := by
    ext q
    constructor
    · intro hq
      exact ⟨circleAngle q, circleInverse_circleMap 0 (stdOneManifold_eq_stdCircle ▸ hq)⟩
    · rintro ⟨z, rfl⟩
      exact circleInverse_mem_stdOneManifold _
  rw [h]
  exact isPreconnected_range (contMDiff_circleInverse.continuous.comp
    (Continuous.prodMk continuous_id continuous_const))

end WindowAnnulus
