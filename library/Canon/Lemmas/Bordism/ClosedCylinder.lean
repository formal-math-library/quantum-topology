import Canon.Lemmas.Bordism.AnnulusBoundaryChart

/-!
# The closed cylinder

The annulus `S¹ × [0, 1]` of `Canon.Lemmas.Bordism.AnnulusManifold` with both boundary circles
in the face `∂₀` is an open-closed cobordism without coloured boundary. Its two circles are
parametrised by the black boundary between one closed string and one closed string: the standard
circle of the plane, run clockwise, goes to the circle `{u = 0}`, and its translate by `(1, 0)`,
run counterclockwise, goes to the circle `{u = 1}`. This makes the annulus a representative of a
morphism from one closed string to one closed string, the cylinder over the circle.

* `WindowAnnulus.mfderivWithin_comp_add_right`: the derivative within a set of a map of the
  plane to the annulus, read through a translation of the plane.
* `WindowAnnulus.circleObject`: the object of one closed string.
* `WindowAnnulus.cylinderMap`, `WindowAnnulus.cylinderInverse`: the chart of the two circles and
  its inverse.
* `WindowAnnulus.isBoundaryChart_cylinderMap`: the chart is a chart of the black boundary.
* `WindowAnnulus.closedCylinder`, `WindowAnnulus.closedCylinderHomRep`: the cobordism and the
  representative.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff Real Pointwise

noncomputable section

namespace WindowAnnulus

/-! ### Translating the plane -/

/-- The derivative within a set of a map of the plane to the annulus does not change under a
translation of the plane: the derivative of `q ↦ F (q + a)` within the translated set at `p` is
the derivative of `F` within the set at `p + a`. -/
theorem mfderivWithin_comp_add_right {F : EuclideanSpace ℝ (Fin 2) → Ann}
    {B : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (a : EuclideanSpace ℝ (Fin 2))
    (h1 : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B (p + a))
    (h2 : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
      (fun q => F (q + a)) {q | q + a ∈ B} p) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) (fun q => F (q + a))
      {q | q + a ∈ B} p v =
    (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B (p + a) v :
      EuclideanSpace ℝ (Fin 2)) := by
  have hset : a +ᵥ {q : EuclideanSpace ℝ (Fin 2) | q + a ∈ B} = B := by
    ext y
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [vadd_eq_add, add_comm]
      exact hq
    · intro hy
      exact ⟨y - a, by simpa using hy, by simp⟩
  have key := fderivWithin_comp_add_right (𝕜 := ℝ)
    (f := extChartAt (modelWithCornersEuclideanQuadrant 2) (F (p + a)) ∘ F)
    (s := {q : EuclideanSpace ℝ (Fin 2) | q + a ∈ B}) (x := p) a
  rw [hset] at key
  have e1 := h1.mfderivWithin
  have e2 := h2.mfderivWithin
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, inter_univ,
    preimage_id, id_eq] at e1 e2
  rw [e1, e2]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) key

/-! ### The two circles of the plane -/

/-- The step from the standard circle to the next one: `(1, 0)`. -/
def circleShift : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- The object `(0)` of one closed string. -/
def circleObject (S : Type) : OpenClosedObject S where
  length := 1
  seq := ![0]
  colourPlus _ := none
  colourMinus _ := none
  isSome_colourPlus j := by simp
  isSome_colourMinus j := by simp

/-- The black boundary between one closed string and one closed string is the standard circle
and its translate by `(1, 0)`. -/
theorem mem_blackBoundary_circleObject (S : Type) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ (circleObject S).blackBoundary (circleObject S) ↔
      q ∈ stdCircle ∨ q - circleShift ∈ stdCircle := by
  have h1 : q ∈ stdOneManifold 0 (circleObject S).seq ↔ q ∈ stdCircle := by
    simp [stdOneManifold, stdCircle, circleObject]
  have h2 : q ∈ stdOneManifold (circleObject S).length (circleObject S).seq ↔
      q - circleShift ∈ stdCircle := by
    simp only [stdOneManifold, stdCircle, circleObject, circleShift]
    simp
    constructor <;> intro h <;> linarith
  exact or_congr h1 h2

/-- A point of the translate of the standard circle has first coordinate at least `7/4`. -/
theorem le_coord_zero_of_sub_mem {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q - circleShift ∈ stdCircle) : 7 / 4 ≤ q 0 := by
  have h := (stdCircle_coord_zero hq).1
  simp [circleShift] at h
  linarith

/-- On the standard circle, the source circle, the black tangent is the clockwise unit
tangent. -/
theorem blackTangent_of_mem (S : Type) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdCircle) :
    (circleObject S).blackTangent (circleObject S) q = (-1 : ℝ) • stdCircleTangent q := by
  have h : q ∈ stdOneManifold 0 ![0] := stdOneManifold_eq_stdCircle ▸ hq
  unfold OpenClosedObject.blackTangent
  rw [if_pos (show q ∈ stdOneManifold 0 (circleObject S).seq from h)]
  show -stdTangent 0 ![0] q = _
  rw [stdTangent_circle h, neg_one_smul]

/-- On the translate of the standard circle, the target circle, the black tangent is the
counterclockwise unit tangent. -/
theorem blackTangent_of_sub_mem (S : Type) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q - circleShift ∈ stdCircle) :
    (circleObject S).blackTangent (circleObject S) q =
      (1 : ℝ) • stdCircleTangent (q - circleShift) := by
  have h7 := le_coord_zero_of_sub_mem hq
  have h9 : q 0 ≤ 9 / 4 := by
    have h := (stdCircle_coord_zero hq).2
    simp [circleShift] at h
    linarith
  have hn : q ∉ stdOneManifold 0 (circleObject S).seq := by
    intro h
    have h' : q ∈ stdCircle := stdOneManifold_eq_stdCircle ▸ (show q ∈ stdOneManifold 0 ![0] from h)
    linarith [(stdCircle_coord_zero h').2]
  have hr : round (q 0) = 2 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hc : (q 0 - ((1 : ℕ) + ((0 : Fin 1) : ℕ) + 1 : ℝ)) ^ 2 + q 1 ^ 2 = (1 / 4) ^ 2 := by
    have h := (mem_stdCircle _).1 hq
    simp [circleShift] at h
    simp
    linarith
  unfold OpenClosedObject.blackTangent
  rw [if_neg hn]
  show stdTangent 1 ![0] q = _
  unfold stdTangent stdCircleTangent
  rw [if_pos ⟨0, rfl, hc⟩, hr, one_smul]
  ext i
  fin_cases i
  · simp [circleShift]
  · simp [circleShift]
    ring

/-! ### The chart of the two boundary circles -/

/-- The chart of the two boundary circles of the annulus, on the whole plane: left of the line
`x = 3/2` the chart of the circle `{u = 0}` by the standard circle, right of it the chart of
the circle `{u = 1}` by the translate of the standard circle. -/
def cylinderMap (q : EuclideanSpace ℝ (Fin 2)) : Ann :=
  if q 0 < 3 / 2 then circleMap 0 q else circleMap 1 (q - circleShift)

/-- On the standard circle the chart is the chart of the circle `{u = 0}`. -/
theorem cylinderMap_of_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdCircle) :
    cylinderMap q = circleMap 0 q :=
  if_pos (by linarith [(stdCircle_coord_zero hq).2])

/-- On the translate of the standard circle the chart is the chart of the circle `{u = 1}`. -/
theorem cylinderMap_of_sub_mem {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q - circleShift ∈ stdCircle) : cylinderMap q = circleMap 1 (q - circleShift) :=
  if_neg (by linarith [le_coord_zero_of_sub_mem hq])

/-- The inverse of the chart of the two circles: a point of the lower half of the annulus goes
to the point of its angle on the standard circle, a point of the upper half to the point of
its angle on the translate. -/
def cylinderInverse (x : Ann) : EuclideanSpace ℝ (Fin 2) :=
  if (rc x : ℝ) < 1 / 2 then circleInverse x else circleInverse x + circleShift

/-- The inverse undoes the chart on the two circles of the plane. -/
theorem cylinderInverse_cylinderMap {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ stdCircle ∨ q - circleShift ∈ stdCircle) :
    cylinderInverse (cylinderMap q) = q := by
  rcases hq with hq | hq
  · rw [cylinderMap_of_mem hq]
    have h : (rc (circleMap 0 q) : ℝ) < 1 / 2 := by
      show ((0 : unitInterval) : ℝ) < 1 / 2
      norm_num
    rw [cylinderInverse, if_pos h, circleInverse_circleMap 0 hq]
  · rw [cylinderMap_of_sub_mem hq]
    have h : ¬ (rc (circleMap 1 (q - circleShift)) : ℝ) < 1 / 2 := by
      show ¬ ((1 : unitInterval) : ℝ) < 1 / 2
      norm_num
    rw [cylinderInverse, if_neg h, circleInverse_circleMap 1 hq, sub_add_cancel]

/-- The inverse of the chart of the two circles is smooth along the two boundary circles of the
annulus. -/
theorem contMDiffOn_cylinderInverse :
    ContMDiffOn (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ cylinderInverse
      (circ 0 ∪ circ 1) := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hx with hx | hx
  · have hev : cylinderInverse =ᶠ[𝓝 x] circleInverse := by
      have hU : {y : Ann | (rc y : ℝ) < 1 / 2} ∈ 𝓝 x :=
        (isOpen_lt continuous_rc continuous_const).mem_nhds (by
          show (rc x : ℝ) < 1 / 2
          rw [show rc x = 0 from hx]
          norm_num)
      filter_upwards [hU] with y hy
      exact if_pos hy
    exact (contMDiff_circleInverse x).congr_of_eventuallyEq hev
  · have hev : cylinderInverse =ᶠ[𝓝 x] fun y => circleInverse y + circleShift := by
      have hU : {y : Ann | (1 / 2 : ℝ) < rc y} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_rc).mem_nhds (by
          show (1 / 2 : ℝ) < rc x
          rw [show rc x = 1 from hx]
          norm_num)
      filter_upwards [hU] with y hy
      exact if_neg (not_lt.2 (le_of_lt hy))
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞
        (fun w : EuclideanSpace ℝ (Fin 2) => w + circleShift) (circleInverse x) :=
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    have hsm : ContMDiffAt (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞
        ((fun w : EuclideanSpace ℝ (Fin 2) => w + circleShift) ∘ circleInverse) x :=
      h1.comp x (contMDiff_circleInverse x)
    exact hsm.congr_of_eventuallyEq hev

/-- The chart of the two circles of the plane is onto the two boundary circles of the
annulus. -/
theorem range_cylinderMap (S : Type) :
    range (fun p : (circleObject S).blackBoundary (circleObject S) => cylinderMap p.1) =
      circ 0 ∪ circ 1 := by
  ext x
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    rcases (mem_blackBoundary_circleObject S q).1 hq with h | h
    · left
      show rc (cylinderMap q) = 0
      rw [cylinderMap_of_mem h]
      rfl
    · right
      show rc (cylinderMap q) = 1
      rw [cylinderMap_of_sub_mem h]
      rfl
  · rintro (hx | hx)
    · refine ⟨⟨circleInverse x,
        (mem_blackBoundary_circleObject S _).2 (Or.inl (circleInverse_mem x))⟩, ?_⟩
      show cylinderMap (circleInverse x) = x
      rw [cylinderMap_of_mem (circleInverse_mem x), circleMap_circleInverse]
      exact ext_coord rfl (congrArg Subtype.val (show (0 : unitInterval) = rc x from hx.symm))
    · have hmem : circleInverse x + circleShift - circleShift ∈ stdCircle := by
        rw [add_sub_cancel_right]
        exact circleInverse_mem x
      refine ⟨⟨circleInverse x + circleShift,
        (mem_blackBoundary_circleObject S _).2 (Or.inr hmem)⟩, ?_⟩
      show cylinderMap (circleInverse x + circleShift) = x
      rw [cylinderMap_of_sub_mem hmem, add_sub_cancel_right, circleMap_circleInverse]
      exact ext_coord rfl (congrArg Subtype.val (show (1 : unitInterval) = rc x from hx.symm))

/-- A map of the plane that agrees with the chart of the two circles on the black boundary is
smooth within the black boundary at each of its points. -/
theorem contMDiffWithinAt_of_eq_cylinderMap (S : Type)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ (circleObject S).blackBoundary (circleObject S), F q = cylinderMap q)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (circleObject S).blackBoundary (circleObject S)) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ F
      ((circleObject S).blackBoundary (circleObject S)) p := by
  rcases (mem_blackBoundary_circleObject S p).1 hp with h | h
  · have hpU : p 0 < 3 / 2 := by linarith [(stdCircle_coord_zero h).2]
    have hU : {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} ∈ 𝓝 p :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hpU
    rw [← contMDiffWithinAt_inter hU]
    exact contMDiffWithinAt_of_eq_circleMap 0
      (fun q hq => (hF q hq.1).trans (if_pos hq.2)) ⟨hp, hpU⟩ (circleComplex_ne_zero h)
  · have hpU : 3 / 2 < p 0 := by linarith [le_coord_zero_of_sub_mem h]
    have hU : {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0} ∈ 𝓝 p :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hpU
    rw [← contMDiffWithinAt_inter hU]
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞
        (fun w : EuclideanSpace ℝ (Fin 2) => w - circleShift) p :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    have hc : ContMDiffAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
        (circleMap 1 ∘ fun w : EuclideanSpace ℝ (Fin 2) => w - circleShift) p :=
      (contMDiffAt_circleMap 1 (circleComplex_ne_zero h)).comp p h1
    exact hc.contMDiffWithinAt.congr
      (fun q hq => (hF q hq.1).trans (if_neg (not_lt.2 (le_of_lt hq.2))))
      ((hF p hp).trans (if_neg (not_lt.2 (le_of_lt hpU))))

/-- The derivative of the chart of the two circles along the standard circle, the source
circle: `ε` times the unit tangent goes to `(2ε/π, 0)` in the chart of the annulus at the
image point, whatever the map is off the black boundary. -/
theorem mfderivWithin_of_eq_cylinderMap (S : Type)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ (circleObject S).blackBoundary (circleObject S), F q = cylinderMap q)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdCircle) (ε : ℝ) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F
      ((circleObject S).blackBoundary (circleObject S)) p (ε • stdCircleTangent p) =
      (!₂[ε * (2 / π), 0] : EuclideanSpace ℝ (Fin 2)) := by
  have hpB := (mem_blackBoundary_circleObject S p).2 (Or.inl hp)
  have hpU : p 0 < 3 / 2 := by linarith [(stdCircle_coord_zero hp).2]
  have hU : {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} ∈ 𝓝 p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hpU
  have hset : (circleObject S).blackBoundary (circleObject S) ∩
      {q : EuclideanSpace ℝ (Fin 2) | q 0 < 3 / 2} = stdCircle := by
    ext q
    constructor
    · rintro ⟨hq, hqU⟩
      rcases (mem_blackBoundary_circleObject S q).1 hq with h | h
      · exact h
      · exact absurd (le_coord_zero_of_sub_mem h) (by
          have hq' : q 0 < 3 / 2 := hqU
          linarith)
    · intro hq
      exact ⟨(mem_blackBoundary_circleObject S q).2 (Or.inl hq),
        show q 0 < 3 / 2 by linarith [(stdCircle_coord_zero hq).2]⟩
  rw [← mfderivWithin_inter hU]
  exact mfderivWithin_smul_of_eq_circleMap 0 hset
    (fun q hq => (hF q hq.1).trans (if_pos hq.2)) ⟨hpB, hpU⟩ ε

/-- The derivative of the chart of the two circles along the translate of the standard circle,
the target circle: `ε` times the unit tangent goes to `(2ε/π, 0)` in the chart of the annulus
at the image point, whatever the map is off the black boundary. -/
theorem mfderivWithin_of_eq_cylinderMap_add (S : Type)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ (circleObject S).blackBoundary (circleObject S), F q = cylinderMap q)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdCircle) (ε : ℝ) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F
      ((circleObject S).blackBoundary (circleObject S)) (p + circleShift)
        (ε • stdCircleTangent p) =
      (!₂[ε * (2 / π), 0] : EuclideanSpace ℝ (Fin 2)) := by
  have hp' : p + circleShift - circleShift ∈ stdCircle := by
    rw [add_sub_cancel_right]
    exact hp
  have hpB := (mem_blackBoundary_circleObject S (p + circleShift)).2 (Or.inr hp')
  have hpU : 3 / 2 < (p + circleShift) 0 := by linarith [le_coord_zero_of_sub_mem hp']
  have hU : {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0} ∈ 𝓝 (p + circleShift) :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hpU
  have hset : {q : EuclideanSpace ℝ (Fin 2) | q + circleShift ∈
      (circleObject S).blackBoundary (circleObject S) ∩
        {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0}} = stdCircle := by
    ext q
    have hq' : q + circleShift - circleShift = q := add_sub_cancel_right _ _
    constructor
    · rintro ⟨hq, hqU⟩
      rcases (mem_blackBoundary_circleObject S _).1 hq with h | h
      · exact absurd (stdCircle_coord_zero h).2 (by
          have hq'' : 3 / 2 < (q + circleShift) 0 := hqU
          linarith)
      · rwa [hq'] at h
    · intro hq
      have h : q + circleShift - circleShift ∈ stdCircle := by rwa [hq']
      exact ⟨(mem_blackBoundary_circleObject S _).2 (Or.inr h),
        show 3 / 2 < (q + circleShift) 0 by linarith [le_coord_zero_of_sub_mem h]⟩
  have hG : ∀ q ∈ {q : EuclideanSpace ℝ (Fin 2) | q + circleShift ∈
      (circleObject S).blackBoundary (circleObject S) ∩
        {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0}},
      F (q + circleShift) = circleMap 1 q := by
    intro q hq
    rw [hF _ hq.1, cylinderMap, if_neg (not_lt.2 (le_of_lt hq.2)), add_sub_cancel_right]
  have h1 : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F
      ((circleObject S).blackBoundary (circleObject S) ∩
        {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0}) (p + circleShift) :=
    ((contMDiffWithinAt_inter hU).2
      (contMDiffWithinAt_of_eq_cylinderMap S hF hpB)).mdifferentiableWithinAt (by simp)
  have h2 : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
      (fun q => F (q + circleShift)) {q : EuclideanSpace ℝ (Fin 2) | q + circleShift ∈
        (circleObject S).blackBoundary (circleObject S) ∩
          {q : EuclideanSpace ℝ (Fin 2) | 3 / 2 < q 0}} p :=
    (contMDiffWithinAt_of_eq_circleMap 1 hG ⟨hpB, hpU⟩
      (circleComplex_ne_zero hp)).mdifferentiableWithinAt (by simp)
  rw [← mfderivWithin_inter hU]
  rw [← mfderivWithin_comp_add_right circleShift h1 h2]
  exact mfderivWithin_smul_of_eq_circleMap 1 hset hG ⟨hpB, hpU⟩ ε

/-! ### The closed cylinder -/

/-- With both boundary circles in the face `∂₀`, the face `∂₀` is the whole boundary. -/
theorem endFaces_zero_zero_face_zero : (endFaces 0 0).face 0 = circ 0 ∪ circ 1 := by
  ext p
  show (rc p = 0 ∧ (0 : Fin 2) = 0) ∨ (rc p = 1 ∧ (0 : Fin 2) = 0) ↔ rc p = 0 ∨ rc p = 1
  simp

/-- With both boundary circles in the face `∂₀`, the face `∂₁` is empty. -/
theorem endFaces_zero_zero_face_one : (endFaces 0 0).face 1 = ∅ := by
  ext p
  show (rc p = 0 ∧ (0 : Fin 2) = 1) ∨ (rc p = 1 ∧ (0 : Fin 2) = 1) ↔ False
  simp

/-- The chart of the two circles is a chart of the black boundary of every cobordism on the
annulus with the reversed orientation whose two boundary circles are black: the standard
circle, run clockwise, goes to the circle `{u = 0}` and its translate, run counterclockwise,
to the circle `{u = 1}`. -/
theorem isBoundaryChart_cylinderMap (S : Type)
    (col : ConnectedComponents ((endFaces 0 0).face 1) → S) :
    OpenClosedCobordism.IsBoundaryChart (S := S)
      { carrier := Ann, faces := endFaces 0 0, orientation := orientation.neg, colouring := col }
      ((circleObject S).blackBoundary (circleObject S))
      ((circleObject S).blackTangent (circleObject S)) (fun p => cylinderMap p.1)
      ((endFaces 0 0).face 0) := by
  have hext : ∀ (x : Ann) (q : EuclideanSpace ℝ (Fin 2)),
      q ∈ (circleObject S).blackBoundary (circleObject S) →
      Function.extend Subtype.val
        (fun p : (circleObject S).blackBoundary (circleObject S) => cylinderMap p.1)
        (fun _ => x) q = cylinderMap q :=
    fun x q hq => Subtype.val_injective.extend_apply _ (fun _ => x) ⟨q, hq⟩
  refine ⟨Subset.rfl, ?_, ?_, ⟨cylinderInverse, ?_, fun p => ?_⟩, fun p => ⟨?_, ?_⟩⟩
  · rw [Subtype.coe_preimage_self]
    exact isClopen_univ
  · rw [endFaces_zero_zero_face_zero]
    exact range_cylinderMap S
  · rw [endFaces_zero_zero_face_zero]
    exact contMDiffOn_cylinderInverse
  · exact cylinderInverse_cylinderMap ((mem_blackBoundary_circleObject S _).1 p.2)
  · exact contMDiffWithinAt_of_eq_cylinderMap S (hext _) p.2
  · obtain ⟨q, hq⟩ := p
    intro _ b hb hout
    have hb11 := radial_of_exists_coord_eq_zero (P := fun r => r < 0) hout
    have hpi : (0 : ℝ) < 2 / π := by positivity
    rcases (mem_blackBoundary_circleObject S q).1 hq with h | h
    · rw [blackTangent_of_mem S h] at hb
      refine (b.orientation_eq_or_eq_neg (orientation.toFun (cylinderMap q))).elim
        (fun e => ?_) fun e => show b.orientation = -orientation.toFun (cylinderMap q) from
          (neg_neg b.orientation).symm.trans (congrArg Neg.neg e).symm
      have hneg := (orientation_eq_iff_of_second (cylinderMap q) b _
        (hb.trans (mfderivWithin_of_eq_cylinderMap S (hext _) h (-1)))).1 e.symm
      revert hneg
      have hrc : rc (cylinderMap q) = 0 := by
        rw [cylinderMap_of_mem h]
        rfl
      rw [hrc]
      have hs : ((chartSign 0 : ℝˣ) : ℝ) = 1 := by simp [chartSign]
      rw [hs]
      have hgoal : ∀ t : ℝ, t < 0 → ¬ 1 * (-1 * (2 / π) * t) < 0 := fun t ht => by
        have h3 := mul_neg_of_pos_of_neg hpi ht
        linarith
      exact fun h0 => absurd h0 (hgoal _ hb11)
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + circleShift := ⟨q - circleShift, (sub_add_cancel _ _).symm⟩
      rw [add_sub_cancel_right] at h
      have h' : q' + circleShift - circleShift ∈ stdCircle := by rwa [add_sub_cancel_right]
      rw [blackTangent_of_sub_mem S h', add_sub_cancel_right] at hb
      refine (b.orientation_eq_or_eq_neg (orientation.toFun (cylinderMap (q' + circleShift)))).elim
        (fun e => ?_) fun e => show b.orientation = -orientation.toFun (cylinderMap (q' + circleShift)) from
          (neg_neg b.orientation).symm.trans (congrArg Neg.neg e).symm
      have hneg := (orientation_eq_iff_of_second (cylinderMap (q' + circleShift)) b _
        (hb.trans (mfderivWithin_of_eq_cylinderMap_add S (hext _) h 1))).1 e.symm
      revert hneg
      have hrc : rc (cylinderMap (q' + circleShift)) = 1 := by
        rw [cylinderMap_of_sub_mem h']
        rfl
      rw [hrc]
      have hs : ((chartSign 1 : ℝˣ) : ℝ) = -1 := by simp [chartSign]
      rw [hs]
      have hgoal : ∀ t : ℝ, t < 0 → ¬ -1 * (1 * (2 / π) * t) < 0 := fun t ht => by
        have h3 := mul_neg_of_pos_of_neg hpi ht
        linarith
      exact fun h0 => absurd h0 (hgoal _ hb11)

/-- The closed cylinder: the annulus `S¹ × [0, 1]` whose two boundary circles are black. It has
no coloured boundary. -/
def closedCylinder (S : Type) : OpenClosedCobordism.{0} S where
  carrier := Ann
  faces := endFaces 0 0
  orientation := orientation.neg
  colouring c := ((Set.isEmpty_coe_sort.2 endFaces_zero_zero_face_one).false c.out).elim

/-- The closed cylinder as a representative of a morphism from one closed string to one closed
string: the circle `{u = 0}` is the source and the circle `{u = 1}` the target. -/
def closedCylinderHomRep (S : Type) :
    OpenClosedObject.HomRep.{0} (circleObject S) (circleObject S) where
  cob := closedCylinder S
  chart p := cylinderMap p.1
  isBoundaryChart := isBoundaryChart_cylinderMap S _
  equips_source := fun (j : Fin 1) (hj : (![0] : Fin 1 → Fin 2) j = 1) => absurd hj (by simp)
  equips_target := fun (j : Fin 1) (hj : (![0] : Fin 1 → Fin 2) j = 1) => absurd hj (by simp)

end WindowAnnulus
