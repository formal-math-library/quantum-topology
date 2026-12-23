/-
Tests for the cube of resolutions of a link diagram.
-/
import Canon.Diagram.ResolutionCube
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Projection.Sanity
import Canon.Knot.CubeOfResolutions.Sanity
import Canon.Knot.Standard.Sanity
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.KinkCube.Ball
import Canon.Lemmas.Diagram.KinkCube.Colouring
import Canon.Lemmas.Diagram.KinkCube.Diagrams
import Canon.Lemmas.Diagram.KinkCube.Twist
import Canon.Lemmas.Diagram.KinkCube.Variants
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Tests for `Diagram.PD.IsResolutionCube` and `Diagram.IsCheckerboardOriented`

* A cube of resolutions of a diagram is a cube of resolutions of links; the code is a diagram of
  the link at the vertex `(2, …, 2)`; the links at different vertices differ; at each crossing the
  three links are an unoriented skein triple.
* For a code without crossings a cube of resolutions is a link with this diagram: the round
  unknot for the code with one loop, and not for the code with two loops.
* The two points of the link over a crossing lie in the ball of that crossing and in no other.
* A cube for the positive kink: the link at `0` is a trivial link with two components, the
  oriented smoothing of a positive crossing, that at `1` and that at `2` are unknots.  It is not a
  cube with `0` and `1` exchanged, nor for the code of the negative kink, nor with a circle added
  to one link only.
* The balls must be seen from above: in a ball twisted by a full turn the kink has the same
  crossing, and its two smoothings twisted by a full turn make a cube of resolutions of links with
  it, but not a cube of resolutions of the diagram.  Nor may they be seen in a mirror, which
  exchanges the two smoothings.
* The third of a turn `(x, y, z) ↦ (y, z, x)` carries the `x`-axis upwards to the vertical axis;
  the identity and `(x, y, z) ↦ (y, z, -x)` do not.  The inscribed cube contains the centre and
  the vertices of the tetrahedron, lies in the unit ball, and does not contain `(1, 0, 0)`.
* The quarter turn takes `(1, 0)` to `(0, 1)`; two quarter turns are a half turn; a vector and
  its quarter turn are a positively oriented pair.
* The round unknot is directed by the colouring with the unit disc black.  What fails: two
  circles side by side run in opposite senses, a cube of resolutions of the diagram without
  crossings.
* The two smoothings of the kink are directed by the colouring with the insides of the lobes
  black; with one lobe reversed, or with the band reversed, they are cubes of resolutions of the
  kink and are not directed; nor are they directed over the diagram of the negative kink.
* Reversing all the links exchanges black and white; links directed by a colouring are nowhere
  vertical outside the balls, and where two of them run along the same line they run in the same
  direction.
-/

namespace Diagram

namespace PD

namespace ResolutionCubeSanity

open Set Metric Example

open scoped Manifold ContDiff

variable {P : PD} {o : P.Orientation} {n : (P.Crossing → ZMod 3) → ℕ}
  {K : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
  {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-! ### The links of a cube -/

/-- The cube of resolutions of a diagram is a cube of resolutions of links of `ℝ³`. -/
theorem isCubeOfResolutions (h : P.IsResolutionCube o K φ) :
    Knot.IsCubeOfResolutions (Manifold.Orientation.euclidean 3) K := by
  obtain ⟨D, comp, par, T, -, -, -, hφ, hdis, hT, hK, hout, -⟩ := h
  exact ⟨φ, T, fun i => (hφ i).1, hdis, hT, hK, hout⟩

/-- The code is a diagram of the link at the vertex `(2, …, 2)` of its cube of resolutions. -/
theorem isDiagramOf (h : P.IsResolutionCube o K φ) : P.IsDiagramOf o (K fun _ => 2) := by
  obtain ⟨D, comp, par, T, hmark, hproj, -⟩ := h
  exact Presents.isDiagramOf ⟨comp, par, hmark⟩ hproj

/-- The links at two different vertices of the cube of resolutions of a diagram are different
subsets of `ℝ³`. -/
theorem carrier_ne (h : P.IsResolutionCube o K φ) {v w : P.Crossing → ZMod 3} (hvw : v ≠ w) :
    (K v).carrier ≠ (K w).carrier :=
  Knot.CubeOfResolutionsSanity.carrier_ne (isCubeOfResolutions h) hvw

/-- At each crossing, the three links of the cube that differ there form an unoriented skein
triple: the crossing, its 1-smoothing and its 0-smoothing, in this order. -/
theorem isUnorientedSkeinTriple (h : P.IsResolutionCube o K φ) (v : P.Crossing → ZMod 3)
    (i : P.Crossing) :
    Knot.IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) (K (Function.update v i 2))
      (K (Function.update v i 1)) (K (Function.update v i 0)) :=
  Knot.CubeOfResolutionsSanity.isUnorientedSkeinTriple (isCubeOfResolutions h) v i

/-- A diagram with at least one crossing has no cube of resolutions all of whose links are the
same. -/
theorem not_const {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i : P.Crossing) :
    ¬ P.IsResolutionCube o (fun _ => L) φ := fun h =>
  carrier_ne h (v := fun _ => 0) (w := fun _ => 1)
    (fun e => absurd (congrFun e i) (by decide)) rfl

/-! ### A diagram without crossings -/

/-- For a code without crossings, a cube of resolutions is one link whose vertical projection is
a plane diagram with this code. -/
theorem iff_of_numCrossings_eq_zero (h0 : P.numCrossings = 0) :
    P.IsResolutionCube o K φ ↔
      ∃ D : PlaneDiagram (n fun _ => 2), P.Presents o D ∧ D.IsProjectionOf (K fun _ => 2) := by
  have he : IsEmpty P.Crossing := by
    unfold PD.Crossing
    rw [h0]
    exact Fin.isEmpty
  constructor
  · rintro ⟨D, comp, par, T, hmark, hproj, -⟩
    exact ⟨D, ⟨comp, par, hmark⟩, hproj⟩
  · rintro ⟨D, ⟨comp, par, hmark⟩, hproj⟩
    refine ⟨D, comp, par, fun i => isEmptyElim i, hmark, hproj, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun v i => isEmptyElim i, fun v w => ?_, fun i => isEmptyElim i⟩
    rw [Subsingleton.elim v w]

/-- The round unknot is the cube of resolutions of the code without crossings and with one
loop. -/
theorem unknot (o : (unlink 1).Orientation)
    (φ : (unlink 1).Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (unlink 1).IsResolutionCube o (fun _ => Knot.unknot) φ :=
  (iff_of_numCrossings_eq_zero (n := fun _ => 1) (K := fun _ => Knot.unknot) rfl).2
    ⟨roundPlane, PresentsSanity.presents_unlink_one_roundPlane o,
      PlaneDiagram.roundPlane_isProjectionOf_unknot⟩

/-- The round unknot is not the cube of resolutions of the code without crossings and with two
loops. -/
theorem not_unknot_unlink_two (o : (unlink 2).Orientation)
    (φ : (unlink 2).Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ (unlink 2).IsResolutionCube o (fun _ => Knot.unknot) φ := fun h =>
  PresentsSanity.not_isDiagramOf_unlink_two o Knot.unknot (isDiagramOf h)

/-! ### The balls around the crossings -/

/-- Over the crossing `i` of the diagram both points of the link at the vertex `(2, …, 2)` lie in
the ball `i` and in no other ball. -/
theorem crossing_mem_ball_iff (h : P.IsResolutionCube o K φ) :
    ∃ (D : PlaneDiagram (n fun _ => 2)) (comp : P.Dart → Fin (n fun _ => 2)) (par : P.Dart → ℝ),
      P.IsMarking o D comp par ∧ D.IsProjectionOf (K fun _ => 2) ∧ ∀ i j,
        ((K fun _ => 2) (comp (i, 0)) (par (i, 0)) ∈ φ j '' closedBall 0 1 ↔ i = j) ∧
        ((K fun _ => 2) (comp (i, 1)) (par (i, 1)) ∈ φ j '' closedBall 0 1 ↔ i = j) := by
  obtain ⟨D, comp, par, T, hmark, hproj, hcube, -, hdis, -, -, -, hball⟩ := h
  refine ⟨D, comp, par, hmark, hproj, fun i j => ?_⟩
  have key : ∀ (c : Fin (n fun _ => 2)) (s : ℝ),
      D c s = D (comp (i, 0)) (par (i, 0)) →
        ((K fun _ => 2) c s ∈ φ j '' closedBall 0 1 ↔ i = j) := by
    intro c s hcs
    have hmem : (K fun _ => 2) c s ∈
        (K fun _ => 2).carrier ∩ vertProj ⁻¹' (vertProj '' (φ i '' tetraCube)) := by
      refine ⟨mem_iUnion.2 ⟨c, s, rfl⟩, ?_⟩
      rw [mem_preimage, ← hproj.1, hcs]
      exact hcube i
    rw [hball i] at hmem
    refine ⟨fun hj => ?_, fun e => e ▸ hmem.2⟩
    by_contra hne
    exact Set.disjoint_left.1 (hdis hne) hmem.2 hj
  exact ⟨key _ _ rfl, key _ _ (hmark.2.1 i).1.symm⟩

/-! ### A diagram with a crossing -/

/-- **A cube of resolutions of the positive kink.**  The three links are the lifted figure-eight
`t ↦ (u, u q, g q)`, the band `t ↦ (-u, g q, -u q)` and the two lobes
`t ↦ (±g, ∓u q, -u q)` at half the angle, where `u = 2 sin t`, `q` is the sign of `cos t` and `g`
is `|u|`, both rounded off near the zero.  The ball is the unit ball, seen through the third of a
turn. -/
theorem kink_cube :
    kink.IsResolutionCube kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) := by
  refine ⟨KinkCube.crossPlane, fun _ => (0 : Fin 1), kinkPar Real.pi 0, fun _ => KinkCube.roundedPicture,
    KinkCube.isMarking_crossPlane, KinkCube.crossPlane_isProjectionOf,
    fun i => KinkCube.crossPlane_mem_shadow, fun i => ⟨KinkCube.isOrientedBall_thirdTurn, ?_⟩,
    fun i j hij => absurd (Fin.ext (Nat.lt_one_iff.1 i.isLt ▸ (Nat.lt_one_iff.1 j.isLt).symm)) hij,
    fun _ => KinkCube.isBallIsotopic_roundedPicture, fun v i => ?_, fun v w => ?_, fun i => ?_⟩
  · intro p h hh
    refine ⟨?_, ?_⟩
    · simp [vertProj, Knot.thirdTurn_apply]
    · simpa [Knot.thirdTurn_apply] using hh
  · have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    exact KinkCube.carrier_ofTriple_inter _
  · have hU : (⋃ _ : kink.Crossing, Knot.thirdTurn '' closedBall 0 1) =
        Knot.thirdTurn '' closedBall 0 1 := iUnion_const (ι := Fin 1) _
    rw [hU]
    exact (KinkCube.carrier_ofTriple_diff _).trans (KinkCube.carrier_ofTriple_diff _).symm
  · exact KinkCube.carrier_crossKnot_inter_column

/-- **The values at the kink.**  The 0-smoothing, the `A`-smoothing of the code, gives two circles,
the trivial link with two components; the 1-smoothing gives one circle, an unknot; and the link of
the diagram is an unknot. -/
theorem kink_cube_values :
    kink.numCircles (fun _ => false) = 2 ∧ kink.numCircles (fun _ => true) = 1 ∧
      KinkCube.zeroLink.IsotopicB (Knot.trivialLink 2) ∧ KinkCube.oneKnot.IsUnknot ∧
      KinkCube.crossKnot.IsUnknot := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · obtain ⟨D, hP, hD⟩ := KinkCube.exists_presents_zeroLink (unlink 2)
      (unlinkOrientation 2 fun _ => true) rfl rfl
    exact ((PresentsSanity.isDiagramOf_unlink_iff 2 _ _).1 (Presents.isDiagramOf hP hD)).trans
      (Knot.unlink_isotopic_trivialLink 2)
  · obtain ⟨D, hP, hD⟩ := KinkCube.exists_presents_oneKnot (unlink 1)
      (unlinkOrientation 1 fun _ => true) rfl rfl
    exact (PresentsSanity.isDiagramOf_unlink_one_iff _ _).1 (Presents.isDiagramOf hP hD)
  · exact PresentsSanity.isotopic_unknot_of_numCrossings_le_two kink kinkOrientation _
      (Presents.isDiagramOf ⟨_, _, KinkCube.isMarking_crossPlane⟩
        KinkCube.crossPlane_isProjectionOf) (by decide)

/-- The index `0` is the 0-smoothing: with the band in the place `0` and the two lobes in the
place `1` the family is not a cube of resolutions of the kink with this ball. -/
theorem not_kink_cube_swap :
    ¬ kink.IsResolutionCube kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.oneKnot KinkCube.zeroLink KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) := by
  rintro ⟨D, comp, par, T, -, -, -, -, -, hT, hK, -, -⟩
  exact absurd (KinkCube.eq_of_inter_eq KinkCube.carrier_oneKnot_inter (hT (0 : Fin 1) 0)
    (hK (fun _ => 0) (0 : Fin 1))) (by decide)

/-- The branch passing over is the higher one: the three links are not a cube of resolutions of
the negative kink, in either direction and with any ball. -/
theorem not_kinkNeg_cube (o : kinkNeg.Orientation)
    (φ : kinkNeg.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ kinkNeg.IsResolutionCube o
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot KinkCube.crossKnot
        (v (0 : Fin 1))) φ := by
  rintro ⟨D, comp, par, T, hmark, hproj, -⟩
  obtain rfl := KinkCube.eq_crossPlane hproj
  exact KinkCube.not_presents_kinkCode_false o ⟨comp, par, hmark⟩

/-- The links differ inside the ball only: with a far circle added to the link at `0` the family is
not a cube of resolutions of the kink with this ball. -/
theorem not_kink_cube_circle :
    ¬ kink.IsResolutionCube kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.lobesWithCircle KinkCube.oneKnot KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) := by
  rintro ⟨D, comp, par, T, -, -, -, -, -, -, -, hout, -⟩
  have h := hout (fun _ => 0) (fun _ => 2)
  have hU : (⋃ _ : kink.Crossing, Knot.thirdTurn '' closedBall 0 1) =
      Knot.thirdTurn '' closedBall 0 1 := iUnion_const (ι := Fin 1) _
  rw [hU] at h
  exact KinkCube.carrier_lobesWithCircle_diff_ne h

/-- With a ball that is twisted by a full turn, the kink and its two smoothings twisted in the
ball are a cube of resolutions of links. -/
theorem twisted_isCubeOfResolutions :
    Knot.IsCubeOfResolutions (Manifold.Orientation.euclidean 3)
      (fun v : kink.Crossing → ZMod 3 => Knot.Link.ofTriple
        (KinkCube.twistInside KinkCube.zeroLink KinkCube.zeroLink_height)
        (KinkCube.twistInside KinkCube.oneKnot KinkCube.oneKnot_height) KinkCube.crossKnot
        (v (0 : Fin 1))) := by
  refine ⟨fun _ p => KinkCube.twistMap (Knot.thirdTurn p), fun _ => KinkCube.roundedPicture,
    fun _ => KinkCube.isOrientedBall_twistMap_thirdTurn,
    fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij,
    fun _ => KinkCube.isBallIsotopic_roundedPicture, fun v i => ?_, fun v w => ?_⟩
  · have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    exact KinkCube.carrier_twistedFamily_inter _
  · have hU : (⋃ _ : kink.Crossing, (fun p => KinkCube.twistMap (Knot.thirdTurn p)) '' closedBall 0 1) =
        (fun p => KinkCube.twistMap (Knot.thirdTurn p)) '' closedBall 0 1 :=
      iUnion_const (ι := Fin 1) _
    rw [hU]
    exact (KinkCube.carrier_twistedFamily_diff _).trans
      (KinkCube.carrier_twistedFamily_diff _).symm

/-- The resolutions are those seen from above: the twisted smoothings with the twisted ball are not
a cube of resolutions of the diagram of the kink. -/
theorem not_twisted_kink_cube :
    ¬ kink.IsResolutionCube kinkOrientation
      (fun v => Knot.Link.ofTriple
        (KinkCube.twistInside KinkCube.zeroLink KinkCube.zeroLink_height)
        (KinkCube.twistInside KinkCube.oneKnot KinkCube.oneKnot_height) KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ p => KinkCube.twistMap (Knot.thirdTurn p)) := by
  rintro ⟨D, comp, par, T, -, -, -, hφ, -⟩
  exact KinkCube.vertProj_twistMap_thirdTurn_ne ((hφ (0 : Fin 1)).2 !₂[0, 1, 0] 1 one_pos).1

/-- The balls have the orientation of space: in the mirror `(x, y, z) ↦ (z, y, x)` the two smoothings
of the kink are exchanged, but in this order they are not a cube of resolutions of it. -/
theorem not_mirror_kink_cube :
    ¬ kink.IsResolutionCube kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.oneKnot KinkCube.zeroLink KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ p => !₂[p 2, p 1, p 0]) := by
  rintro ⟨D, comp, par, T, -, -, -, hφ, -⟩
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv
  have hA : (fun p : EuclideanSpace ℝ (Fin 3) => !₂[p 2, p 1, p 0]) = A := by
    funext p
    ext k
    fin_cases k <;> rfl
  have h := (Manifold.Orientation.euclidean_preservesAt_iff_det_pos (x := 0)).1
    (hA ▸ (hφ (0 : Fin 1)).1.2.1 0)
  rw [ContinuousLinearEquiv.fderiv, Module.Basis.det_apply, Matrix.det_fin_three] at h
  simp (decide := true) [Module.Basis.toMatrix_apply, ← hA] at h
  norm_num at h

end ResolutionCubeSanity

end PD

namespace CheckerboardSanity

open Set Metric Real

open scoped Manifold ContDiff Topology

/-! ### Charts that carry the `x`-axis upwards, the inscribed cube, the quarter turn -/

/-- The third of a turn `(x, y, z) ↦ (y, z, x)` carries the lines parallel to the `x`-axis
upwards into vertical lines. -/
theorem isVerticalChart_thirdTurn : IsVerticalChart Knot.thirdTurn := by
  intro p h hh
  have e : ∀ q : EuclideanSpace ℝ (Fin 3), Knot.thirdTurn q = !₂[q 1, q 2, q 0] := fun q => rfl
  rw [e, e]
  refine ⟨?_, ?_⟩
  · simp [vertProj]
  · simpa using hh

/-- The identity is not such a chart: it keeps the lines parallel to the `x`-axis horizontal. -/
theorem not_isVerticalChart_id : ¬ IsVerticalChart id := by
  intro H
  have h1 := (H 0 1 one_pos).2
  simp at h1

/-- The map `(x, y, z) ↦ (y, z, -x)` is not such a chart: it carries the lines parallel to the
`x`-axis into vertical lines, but downwards. -/
theorem not_isVerticalChart_neg :
    ¬ IsVerticalChart fun p : EuclideanSpace ℝ (Fin 3) => !₂[p 1, p 2, -p 0] := by
  intro H
  have h1 := (H 0 1 one_pos).2
  simp at h1
  linarith

/-- The centre of the ball lies in the inscribed cube. -/
theorem zero_mem_tetraCube : (0 : EuclideanSpace ℝ (Fin 3)) ∈ tetraCube := by
  intro k
  simp

/-- The four vertices of the tetrahedron are corners of the inscribed cube. -/
theorem tetraVertex_mem_tetraCube (k : Fin 4) : Knot.tetraVertex k ∈ tetraCube := by
  intro j
  have h3 : (0 : ℝ) ≤ (√3)⁻¹ := by positivity
  fin_cases k <;> fin_cases j <;> simp [Knot.tetraVertex, abs_of_nonneg h3]

/-- The inscribed cube lies in the closed unit ball. -/
theorem tetraCube_subset_closedBall : tetraCube ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro p hp
  have h3 : ((√3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hk : ∀ k, p k ^ 2 ≤ 1 / 3 := fun k => by
    rw [← h3, ← sq_abs (p k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp k) 2
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hk 0, hk 1, hk 2]

/-- The point `(1, 0, 0)` of the unit sphere does not lie in the inscribed cube. -/
theorem notMem_tetraCube : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ tetraCube := by
  intro h
  have h0 : |(1 : ℝ)| ≤ (√3)⁻¹ := h 0
  rw [abs_one, le_inv_comm₀ one_pos (by positivity), inv_one] at h0
  have h1 : (1 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- The quarter turn takes the first basis vector to the second. -/
theorem leftTurn_single : leftTurn !₂[1, 0] = !₂[0, 1] := by
  simp [leftTurn]

/-- Two quarter turns are a half turn. -/
theorem leftTurn_leftTurn (u : EuclideanSpace ℝ (Fin 2)) : leftTurn (leftTurn u) = -u := by
  ext k
  fin_cases k <;> simp [leftTurn]

/-- A vector followed by its quarter turn is a positively oriented pair: the determinant of the
pair is the square of the length. -/
theorem det_leftTurn (u : EuclideanSpace ℝ (Fin 2)) :
    u 0 * leftTurn u 1 - u 1 * leftTurn u 0 = u 0 ^ 2 + u 1 ^ 2 := by
  simp [leftTurn]
  ring

/-! ### Links directed by a checkerboard colouring -/

/-- The colours on the two sides of a point of the unit circle: the colouring with the unit disc
black has black on the side to which the radius points inwards. -/
theorem decide_disc_sides (s : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    decide (((!₂[cos s, sin s] + r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2))) 0 ^ 2 +
        ((!₂[cos s, sin s] + r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2))) 1 ^ 2 < 1) =
      true ∧
    decide (((!₂[cos s, sin s] - r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2))) 0 ^ 2 +
        ((!₂[cos s, sin s] - r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2))) 1 ^ 2 < 1) =
      false := by
  have h1 : (!₂[cos s, sin s] + r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (!₂[cos s, sin s] + r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 =
      (1 - r) ^ 2 := by
    simp
    nlinarith [sin_sq_add_cos_sq s]
  have h2 : (!₂[cos s, sin s] - r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (!₂[cos s, sin s] - r • !₂[-cos s, -sin s] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 =
      (1 + r) ^ 2 := by
    simp
    nlinarith [sin_sq_add_cos_sq s]
  constructor
  · rw [decide_eq_true_iff, h1]
    nlinarith [hr.1, hr.2]
  · rw [decide_eq_false_iff_not, h2]
    nlinarith [hr.1, hr.2]

/-- The round unknot, a diagram without crossings, is directed by a checkerboard colouring: it
runs counterclockwise, and the colouring with the unit disc black and the rest of the plane
white has black on its left. -/
theorem isCheckerboardOriented_unknot (o : (Example.unlink 1).Orientation)
    (φ : (Example.unlink 1).Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsCheckerboardOriented (Example.unlink 1) o (n := fun _ => 1) (fun _ => Knot.unknot) φ := by
  have hside : ∀ s : ℝ, vertProj (Knot.unknot 0 s) = !₂[cos s, sin s] ∧
      leftTurn (vertProj (deriv (Knot.unknot 0) s)) = !₂[-cos s, -sin s] := fun s => by
    have hd : deriv (Knot.unknot 0) s = !₂[-sin s, cos s, 0] :=
      (Knot.hasDerivAt_unknotCurve s).deriv
    exact ⟨rfl, by rw [hd]; simp [leftTurn, vertProj]⟩
  refine ⟨PD.ResolutionCubeSanity.unknot o φ, fun x => decide (x 0 ^ 2 + x 1 ^ 2 < 1),
    fun x hx => ?_, fun j s _ => ⟨1, one_pos, fun r hr => ?_⟩,
    fun v _ j s _ => ⟨1, one_pos, fun r hr => ?_⟩⟩
  · have hc : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 ^ 2 + y 1 ^ 2 := by fun_prop
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 1 := fun h1 => hx
      ⟨!₂[x 0, x 1, 0], by
        rw [Knot.Standard.Sanity.carrier_unknot]
        exact ⟨h1, rfl⟩, by
        ext k
        fin_cases k <;> rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
      simp [hy, h]
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with y hy
      simp [not_lt.2 hy.le, not_lt.2 h.le]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨e₁, e₂⟩ := decide_disc_sides s hr
    rw [(hside s).1, (hside s).2]
    simp only [e₁, e₂]
    decide
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [(hside s).1, (hside s).2]
    exact decide_disc_sides s hr

/-- Two round circles side by side, of which the second is run clockwise, are not directed by
any checkerboard colouring: the region outside the two circles would have to be white next to
the first circle and black next to the second. -/
theorem not_isCheckerboardOriented_reorient_trivialLink (o : (Example.unlink 2).Orientation)
    (φ : (Example.unlink 2).Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (Example.unlink 2).IsResolutionCube o
        (fun _ => (Knot.trivialLink 2).reorient ![false, true]) φ ∧
      ¬ IsCheckerboardOriented (Example.unlink 2) o (n := fun _ => 2)
        (fun _ => (Knot.trivialLink 2).reorient ![false, true]) φ := by
  have h0 : ∀ i t, ((Knot.trivialLink 2).reorient ![false, true]) i t 2 = 0 := fun i t => rfl
  refine ⟨(PD.ResolutionCubeSanity.iff_of_numCrossings_eq_zero rfl).2
    ⟨PlaneDiagram.ofLinkInjective _ (Knot.vertProj_deriv_ne_zero_of_flat _ h0)
      (Knot.sameParam_of_vertProj_eq_of_flat _ h0),
      PD.PresentsSanity.presents_unlink_of_crossings_eq_empty _
        (PlaneDiagram.crossings_ofLinkInjective _ _ _) o,
      PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _⟩, ?_⟩
  rintro ⟨-, c, hc, -, h⟩
  have hout : ∀ (j : Fin 2) (s : ℝ), (Knot.trivialLink 2).reorient ![false, true] j s ∉
      ⋃ i, φ i '' closedBall 0 1 := fun j s hs => by
    obtain ⟨i, -⟩ := mem_iUnion.1 hs
    exact i.elim0
  -- the first circle at the parameter `0`: white at `(1/4 + r/4, 0)`
  obtain ⟨ε₁, hε₁, h₁⟩ := h (fun _ => 0) (fun i => i.elim0) 0 0 (hout _ _)
  -- the second circle at the parameter `π`: black at `(3/4 - r/4, 0)`
  obtain ⟨ε₂, hε₂, h₂⟩ := h (fun _ => 0) (fun i => i.elim0) 1 π (hout _ _)
  have hd₁ : deriv ((Knot.trivialLink 2).reorient ![false, true] 0) 0 = !₂[0, 1 / 4, 0] := by
    have e : (Knot.trivialLink 2).reorient ![false, true] 0 = Knot.latticeCircle 0 := rfl
    rw [e, (Knot.hasDerivAt_latticeCircle 0 0).deriv]
    ext k
    fin_cases k <;> simp
  have hd₂ : deriv ((Knot.trivialLink 2).reorient ![false, true] 1) π = !₂[0, 1 / 4, 0] := by
    have e : (Knot.trivialLink 2).reorient ![false, true] 1 = fun t => Knot.latticeCircle 1 (-t) :=
      rfl
    rw [e, deriv_comp_neg (Knot.latticeCircle 1) π, (Knot.hasDerivAt_latticeCircle 1 (-π)).deriv]
    ext k
    fin_cases k <;> simp
  have hp₁ : vertProj ((Knot.trivialLink 2).reorient ![false, true] 0 0) = !₂[1 / 4, 0] := by
    show !₂[((0 : ℕ) : ℝ) + cos 0 / 4, sin 0 / 4] = _
    simp
  have hp₂ : vertProj ((Knot.trivialLink 2).reorient ![false, true] 1 π) = !₂[3 / 4, 0] := by
    show !₂[((1 : ℕ) : ℝ) + cos (-π) / 4, sin (-π) / 4] = _
    rw [cos_neg, sin_neg, cos_pi, sin_pi]
    norm_num
  have hl : leftTurn (vertProj !₂[0, 1 / 4, 0]) = !₂[-(1 / 4), 0] := by
    simp [leftTurn, vertProj]
  -- the colour along the segment between the circles
  have hseg : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        vertProj '' ((Knot.trivialLink 2).reorient ![false, true]).carrier := by
    rintro x ⟨hx1, hx2⟩ ⟨p, hp, hpx⟩
    obtain ⟨i, t, rfl⟩ : ∃ (i : Fin 2) (t : ℝ), Knot.latticeCircle i t = p := by
      simp only [Knot.Link.carrier, mem_iUnion, mem_range] at hp
      obtain ⟨i, t, rfl⟩ := hp
      fin_cases i
      · exact ⟨0, t, rfl⟩
      · exact ⟨1, -t, rfl⟩
    have e0 : ((i : ℕ) : ℝ) + cos t / 4 = x := congrFun (congrArg (fun q => q.ofLp) hpx) 0
    have e1 : sin t / 4 = 0 := congrFun (congrArg (fun q => q.ofLp) hpx) 1
    have hs : sin t = 0 := by linarith
    have hcos : cos t = 1 ∨ cos t = -1 := by
      have := sin_sq_add_cos_sq t
      rw [hs] at this
      have h2 : (cos t - 1) * (cos t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    fin_cases i <;> rcases hcos with h3 | h3 <;> simp [h3] at e0 <;> linarith
  have hι : Continuous fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hcont : ContinuousOn (fun x : ℝ => c !₂[x, 0]) (Ioo (1 / 4 : ℝ) (3 / 4)) := fun x hx =>
    ContinuousAt.continuousWithinAt <|
      (continuousAt_const (y := c !₂[x, 0])).congr <|
        ((hι.tendsto x).eventually (hc _ (hseg x hx))).mono fun y hy => hy.symm
  have hr : min (min ε₁ ε₂) 1 / 2 ∈ Ioo 0 ε₁ ∩ Ioo 0 ε₂ ∧ min (min ε₁ ε₂) 1 / 2 < 1 := by
    have h0 : 0 < min (min ε₁ ε₂) 1 := lt_min (lt_min hε₁ hε₂) one_pos
    have h1 : min (min ε₁ ε₂) 1 ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min ε₁ ε₂) 1 ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : min (min ε₁ ε₂) 1 ≤ 1 := min_le_right _ _
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith⟩
  obtain ⟨⟨hr1, hr2⟩, hr3⟩ := hr
  set r := min (min ε₁ ε₂) 1 / 2 with hrdef
  have e₁ := (h₁ r hr1).2
  have e₂ := (h₂ r hr2).1
  rw [hd₁, hp₁, hl] at e₁
  rw [hd₂, hp₂, hl] at e₂
  have q₁ : (!₂[1 / 4, 0] - r • !₂[-(1 / 4), 0] : EuclideanSpace ℝ (Fin 2)) =
      !₂[1 / 4 + r / 4, 0] := by
    ext k
    fin_cases k <;> simp
    ring
  have q₂ : (!₂[3 / 4, 0] + r • !₂[-(1 / 4), 0] : EuclideanSpace ℝ (Fin 2)) =
      !₂[3 / 4 - r / 4, 0] := by
    ext k
    fin_cases k <;> simp
    ring
  rw [q₁] at e₁
  rw [q₂] at e₂
  have hconst := isPreconnected_Ioo.constant hcont
    (x := 1 / 4 + r / 4) (y := 3 / 4 - r / 4)
    ⟨by linarith [hr1.1], by linarith [hr1.1]⟩ ⟨by linarith [hr1.1], by linarith [hr1.1]⟩
  rw [e₁, e₂] at hconst
  exact Bool.false_ne_true hconst

variable {P : PD} {o : P.Orientation} {n : (P.Crossing → ZMod 3) → ℕ}
  {K : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
  {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A family directed by a checkerboard colouring is the cube of resolutions of its diagram: the
vertex `(2, …, 2)` is a link with this diagram. -/
theorem isDiagramOf_of_isCheckerboardOriented (h : IsCheckerboardOriented P o K φ) :
    P.IsDiagramOf o (K fun _ => 2) :=
  PD.ResolutionCubeSanity.isDiagramOf h.1

/-- Black may be exchanged with white: if the links `K v` are directed by a checkerboard
colouring, so are the same links run through backwards, by the opposite colouring, wherever these
are again the cube of resolutions of a diagram, which is one of the same link run backwards.  So
the property does not depend on which colour is called black, nor on the side on which it lies. -/
theorem isCheckerboardOriented_reverse (h : IsCheckerboardOriented P o K φ)
    {o' : P.Orientation} (h' : P.IsResolutionCube o' (fun v => (K v).reverse) φ) :
    IsCheckerboardOriented P o' (fun v => (K v).reverse) φ := by
  obtain ⟨-, c, hc, hside, h⟩ := h
  refine ⟨h', fun x => !c x, fun x hx => ?_, fun j s hs => ?_, fun v hv j s hs => ?_⟩
  · have hcar : (K fun _ => 2).reverse.carrier = (K fun _ => 2).carrier := by
      ext p
      simp only [Knot.Link.carrier, mem_iUnion, mem_range]
      constructor
      · rintro ⟨i, t, rfl⟩
        exact ⟨i, -t, rfl⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨i, -t, by
          show (K fun _ => 2) i (- -t) = _
          rw [neg_neg]⟩
    rw [hcar] at hx
    filter_upwards [hc x hx] with y hy
    rw [hy]
  · obtain ⟨ε, hε, hr⟩ := hside j (-s) fun j' s' he => by
      have e := hs j' (-s') (show vertProj ((K fun _ => 2) j' (- -s')) = _ by rw [neg_neg]; exact he)
      change (K fun _ => 2) j' (- -s') = (K fun _ => 2) j (-s) at e
      rwa [neg_neg] at e
    refine ⟨ε, hε, fun r hr' => ?_⟩
    have hd : deriv ((K fun _ => 2).reverse j) s = -deriv ((K fun _ => 2) j) (-s) :=
      deriv_comp_neg ((K fun _ => 2) j) s
    have hl : leftTurn (vertProj (-deriv ((K fun _ => 2) j) (-s))) =
        -leftTurn (vertProj (deriv ((K fun _ => 2) j) (-s))) := by
      ext k
      fin_cases k <;> simp [leftTurn, vertProj]
    have hp : (K fun _ => 2).reverse j s = (K fun _ => 2) j (-s) := rfl
    rw [hd, hl, hp, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    exact fun e => hr r hr' (Bool.not_inj e).symm
  · obtain ⟨ε, hε, hr⟩ := h v hv j (-s) hs
    refine ⟨ε, hε, fun r hr' => ?_⟩
    have hd : deriv ((K v).reverse j) s = -deriv (K v j) (-s) := deriv_comp_neg (K v j) s
    have hl : leftTurn (vertProj (-deriv (K v j) (-s))) =
        -leftTurn (vertProj (deriv (K v j) (-s))) := by
      ext k
      fin_cases k <;> simp [leftTurn, vertProj]
    have hp : (K v).reverse j s = K v j (-s) := rfl
    rw [hd, hl, hp, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    obtain ⟨h1, h2⟩ := hr r hr'
    refine ⟨?_, ?_⟩
    · show (!c _) = true
      rw [h2]
      rfl
    · show (!c _) = false
      rw [h1]
      rfl

/-- Links directed by a checkerboard colouring are nowhere vertical outside the balls: where the
velocity of `K v` is vertical the two sides of the link are not defined, and no colouring
tells them apart. -/
theorem vertProj_deriv_ne_zero (h : IsCheckerboardOriented P o K φ)
    (v : P.Crossing → ZMod 3) (hv : ∀ i, v i ≠ 2) (j : Fin (n v)) (s : ℝ)
    (hs : K v j s ∉ ⋃ i, φ i '' closedBall 0 1) :
    vertProj (deriv (K v j) s) ≠ 0 := by
  obtain ⟨-, c, -, -, h⟩ := h
  obtain ⟨ε, hε, hr⟩ := h v hv j s hs
  intro h0
  obtain ⟨h1, h2⟩ := hr (ε / 2) ⟨by linarith, by linarith⟩
  have hz : leftTurn 0 = 0 := by
    ext k
    fin_cases k <;> simp [leftTurn]
  rw [h0, hz, smul_zero, add_zero] at h1
  rw [h0, hz, smul_zero, sub_zero, h1] at h2
  exact Bool.noConfusion h2

/-- Where two of the links without crossings run along the same line outside the balls, they run
in the same direction: the links are consistently directed. -/
theorem pos_of_vertProj_deriv_eq_smul (h : IsCheckerboardOriented P o K φ) {v w : P.Crossing → ZMod 3}
    (hv : ∀ i, v i ≠ 2) (hw : ∀ i, w i ≠ 2) {j : Fin (n v)} {j' : Fin (n w)} {s s' : ℝ}
    (hp : vertProj (K w j' s') = vertProj (K v j s))
    (hs : K v j s ∉ ⋃ i, φ i '' closedBall 0 1) (hs' : K w j' s' ∉ ⋃ i, φ i '' closedBall 0 1)
    {μ : ℝ} (hd : vertProj (deriv (K w j') s') = μ • vertProj (deriv (K v j) s)) : 0 < μ := by
  have hne := vertProj_deriv_ne_zero h w hw j' s' hs'
  rcases lt_trichotomy μ 0 with hμ | hμ | hμ
  · obtain ⟨-, c, -, -, h⟩ := h
    obtain ⟨ε, hε, h₁⟩ := h v hv j s hs
    obtain ⟨ε', hε', h₂⟩ := h w hw j' s' hs'
    obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r, 0 < r ∧ r < ε ∧ r < ε' * -μ := by
      refine ⟨min ε (ε' * -μ) / 2, ?_, ?_, ?_⟩
      · exact half_pos (lt_min hε (mul_pos hε' (neg_pos.2 hμ)))
      · linarith [min_le_left ε (ε' * -μ), lt_min hε (mul_pos hε' (neg_pos.2 hμ))]
      · linarith [min_le_right ε (ε' * -μ), lt_min hε (mul_pos hε' (neg_pos.2 hμ))]
    have e₁ := (h₁ r ⟨hr0, hr1⟩).1
    have e₂ := (h₂ (r / -μ) ⟨div_pos hr0 (neg_pos.2 hμ), (div_lt_iff₀ (neg_pos.2 hμ)).2 hr2⟩).2
    have hl : leftTurn (μ • vertProj (deriv (K v j) s)) =
        μ • leftTurn (vertProj (deriv (K v j) s)) := by
      ext k
      fin_cases k <;> simp [leftTurn]
    have hμ0 : μ ≠ 0 := hμ.ne
    have hc : r / -μ * μ = -r := by field_simp
    rw [hp, hd, hl, smul_smul, hc, neg_smul, sub_neg_eq_add, e₁] at e₂
    exact absurd e₂ Bool.noConfusion
  · rw [hμ, zero_smul] at hd
    exact absurd hd hne
  · exact hμ

/-! ### A diagram with a crossing -/

/-- **The two smoothings of the kink are consistently directed.**  Colour the insides of the two
lobes black.  Outside the ball of the crossing both smoothings, the two lobes run counterclockwise
and the band, have black on the left; the link of the diagram is not asked to, and cannot. -/
theorem isCheckerboardOriented_kink :
    IsCheckerboardOriented Example.kink Example.kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot
        KinkCube.crossKnot (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) := by
  have h : ∀ j : ZMod 3, j ≠ 2 →
      ∀ (k : Fin (![2, 1, 1] j)) (s : ℝ),
        (Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot KinkCube.crossKnot j) k s ∉
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε,
          KinkCube.lobeColour
            (vertProj ((Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot
                KinkCube.crossKnot j) k s) +
              r • leftTurn (vertProj (deriv ((Knot.Link.ofTriple KinkCube.zeroLink
                KinkCube.oneKnot KinkCube.crossKnot j) k) s))) = true ∧
          KinkCube.lobeColour
            (vertProj ((Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot
                KinkCube.crossKnot j) k s) -
              r • leftTurn (vertProj (deriv ((Knot.Link.ofTriple KinkCube.zeroLink
                KinkCube.oneKnot KinkCube.crossKnot j) k) s))) = false := by
    intro j hj
    fin_cases j
    · intro k s hs
      exact KinkCube.lobeColour_zeroCurve (show Fin 2 from k) hs
    · intro k s hs
      exact KinkCube.lobeColour_oneCurve hs
    · exact absurd rfl hj
  have hU : (⋃ _ : Example.kink.Crossing, Knot.thirdTurn '' closedBall 0 1) =
      closedBall 0 1 :=
    (iUnion_const (ι := Fin 1) _).trans Knot.image_thirdTurn_closedBall
  refine ⟨PD.ResolutionCubeSanity.kink_cube, KinkCube.lobeColour,
    fun x hx => KinkCube.eventually_lobeColour_eq hx, fun k s hs => ?_,
    fun v hv k s hs => h (v (0 : Fin 1)) (hv (0 : Fin 1)) k s (by rwa [hU] at hs)⟩
  exact KinkCube.lobeColour_crossCurve
    (KinkCube.kinkU_ne_zero_of_unique fun t ht => hs (0 : Fin 1) t ht)

/-- Reparametrising the smoothings of the kink leaves a cube of resolutions of the kink. -/
theorem kink_cube_congr {Z : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    {U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hZ : Z.carrier = KinkCube.zeroLink.carrier) (hU : U.carrier = KinkCube.oneKnot.carrier) :
    Example.kink.IsResolutionCube Example.kinkOrientation
      (fun v => Knot.Link.ofTriple Z U KinkCube.crossKnot (v (0 : Fin 1)))
      (fun _ => Knot.thirdTurn) := by
  have e : ∀ j, (Knot.Link.ofTriple Z U KinkCube.crossKnot j).carrier =
      (Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot KinkCube.crossKnot j).carrier := by
    intro j
    fin_cases j
    · exact hZ
    · exact hU
    · rfl
  obtain ⟨D, comp, par, T, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    PD.ResolutionCubeSanity.kink_cube
  exact ⟨D, comp, par, T, h1, h2, h3, h4, h5, h6, fun v i => (e _).symm ▸ h7 v i,
    fun v w => (e _).symm ▸ (e _).symm ▸ h8 v w, h9⟩

/-- The kink with one lobe reversed, and the kink with the band reversed, are cubes of resolutions
of the diagram of the kink. -/
theorem kink_cube_reorient :
    Example.kink.IsResolutionCube Example.kinkOrientation
      (fun v => Knot.Link.ofTriple (KinkCube.zeroLink.reorient ![true, false]) KinkCube.oneKnot
        KinkCube.crossKnot (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) ∧
    Example.kink.IsResolutionCube Example.kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot.reverse
        KinkCube.crossKnot (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) :=
  ⟨kink_cube_congr (Knot.Link.carrier_reorient _ _) rfl,
    kink_cube_congr rfl (Knot.Link.carrier_reverse _)⟩

/-- The colouring is that of the given diagram: the same family is not a family directed by a
checkerboard colouring of the diagram of the negative kink, in which the other branch passes
over. -/
theorem not_isCheckerboardOriented_kinkNeg (o : Example.kinkNeg.Orientation)
    (φ : Example.kinkNeg.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsCheckerboardOriented Example.kinkNeg o
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot
        KinkCube.crossKnot (v (0 : Fin 1))) φ :=
  fun h => PD.ResolutionCubeSanity.not_kinkNeg_cube o φ h.1

/-- With one of the two lobes reversed the smoothings of the kink are a cube of resolutions of its
diagram, but are not directed by a colouring: at the tip of that lobe the two smoothings would run
in opposite directions. -/
theorem not_isCheckerboardOriented_kink_reorient :
    ¬ IsCheckerboardOriented Example.kink Example.kinkOrientation
      (fun v => Knot.Link.ofTriple (KinkCube.zeroLink.reorient ![true, false]) KinkCube.oneKnot
        KinkCube.crossKnot (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) := by
  intro h
  obtain ⟨hp, hd⟩ := KinkCube.zeroCurve_tip
  obtain ⟨hp', hd'⟩ := KinkCube.oneCurve_tip
  have hout : (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      ⋃ _ : Example.kink.Crossing, Knot.thirdTurn '' closedBall 0 1 := by
    show _ ∉ ⋃ _ : Fin 1, Knot.thirdTurn '' closedBall 0 1
    rw [iUnion_const,
      Knot.image_thirdTurn_closedBall, KinkCube.norm_le_one_iff_sq]
    simp
  have hv0 : ((KinkCube.zeroLink.reorient ![true, false]) 0 (-π)) = !₂[2, 0, 0] := by
    show KinkCube.zeroCurve 0 (- -π) = _
    rw [neg_neg, hp]
  have hd0 : vertProj (deriv ((KinkCube.zeroLink.reorient ![true, false]) 0) (-π)) =
      !₂[0, -3] := by
    have e : (KinkCube.zeroLink.reorient ![true, false]) 0 = fun t => KinkCube.zeroCurve 0 (-t) :=
      rfl
    rw [e, deriv_comp_neg (KinkCube.zeroCurve 0), neg_neg]
    have e3 := congrArg (fun q => q.ofLp) hd
    ext k
    fin_cases k
    · have := congrFun e3 0
      simp [vertProj] at this ⊢
      linarith
    · have := congrFun e3 1
      simp [vertProj] at this ⊢
      linarith
  have hpos := pos_of_vertProj_deriv_eq_smul h (v := fun _ => 0) (w := fun _ => 1)
    (fun _ => by decide) (fun _ => by decide) (j := (0 : Fin 2)) (j' := (0 : Fin 1)) (s := -π)
    (s' := -(π / 2)) (μ := -2)
    (congrArg vertProj (hp'.trans hv0.symm))
    (fun hm => hout (hv0 ▸ hm)) (fun hm => hout (hp' ▸ hm))
    (hd'.trans (by
      show (!₂[0, 6] : EuclideanSpace ℝ (Fin 2)) =
        (-2 : ℝ) • vertProj (deriv ((KinkCube.zeroLink.reorient ![true, false]) 0) (-π))
      rw [hd0]
      ext k
      fin_cases k <;> simp
      norm_num))
  norm_num at hpos

/-- Every smoothing is directed, not only the one at the vertex `(0, …, 0)`: with the band, the
smoothing at the vertex `1`, run backwards the kink's smoothings are not directed by a colouring,
since at the tip of the right lobe the band would run against the lobe. -/
theorem not_isCheckerboardOriented_kink_band_reverse :
    ¬ IsCheckerboardOriented Example.kink Example.kinkOrientation
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot.reverse
        KinkCube.crossKnot (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) := by
  intro h
  obtain ⟨hp, hd⟩ := KinkCube.zeroCurve_tip
  obtain ⟨hp', hd'⟩ := KinkCube.oneCurve_tip
  have hout : (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      ⋃ _ : Example.kink.Crossing, Knot.thirdTurn '' closedBall 0 1 := by
    show _ ∉ ⋃ _ : Fin 1, Knot.thirdTurn '' closedBall 0 1
    rw [iUnion_const,
      Knot.image_thirdTurn_closedBall, KinkCube.norm_le_one_iff_sq]
    simp
  have hv1 : KinkCube.oneKnot.reverse (0 : Fin 1) (π / 2) = !₂[2, 0, 0] := by
    show KinkCube.oneCurve (-(π / 2)) = _
    rw [hp']
  have hd1 : vertProj (deriv (KinkCube.oneKnot.reverse (0 : Fin 1)) (π / 2)) = !₂[0, -6] := by
    have e : KinkCube.oneKnot.reverse (0 : Fin 1) = fun t => KinkCube.oneCurve (-t) := rfl
    rw [e, deriv_comp_neg KinkCube.oneCurve]
    have e3 := congrArg (fun q => q.ofLp) hd'
    ext k
    fin_cases k
    · have := congrFun e3 0
      simp [vertProj] at this ⊢
      linarith
    · have := congrFun e3 1
      simp [vertProj] at this ⊢
      linarith
  have hpos := pos_of_vertProj_deriv_eq_smul h (v := fun _ => 0) (w := fun _ => 1)
    (fun _ => by decide) (fun _ => by decide) (j := (0 : Fin 2)) (j' := (0 : Fin 1)) (s := π)
    (s' := π / 2) (μ := -2)
    (congrArg vertProj (hv1.trans hp.symm))
    (fun hm => hout (hp ▸ hm)) (fun hm => hout (hv1 ▸ hm))
    (hd1.trans (by
      show (!₂[0, -6] : EuclideanSpace ℝ (Fin 2)) =
        (-2 : ℝ) • vertProj (deriv (KinkCube.zeroCurve 0) π)
      rw [hd]
      ext k
      fin_cases k <;> simp
      norm_num))
  norm_num at hpos

end CheckerboardSanity

end Diagram
