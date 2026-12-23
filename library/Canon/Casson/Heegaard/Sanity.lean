/-
Tests for Casson's orientation conventions for a Heegaard splitting.
-/
import Canon.Casson.Heegaard
import Canon.SU2Rep.SymplecticVolume.Sanity
import Canon.SU2Rep.TraceCharts.Sanity
import Canon.SU2Rep.RepSpace.Sanity
import Canon.Manifold.Orientation.Pullback
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Lemmas.Casson.AllMarkings
import Canon.Lemmas.Casson.BallSplitting
import Canon.Lemmas.Casson.ChartOfForms
import Canon.Lemmas.Casson.CliffordSplitting
import Canon.Lemmas.Casson.HeegaardChart
import Canon.Lemmas.Casson.HomologyMatrix
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.Casson.PolygonLoop
import Canon.Lemmas.Casson.PresentationFrame
import Canon.Lemmas.Casson.PresentationOrientation
import Canon.Lemmas.Casson.QuaternionFrame
import Canon.Lemmas.Casson.Sign.ReversedSurface
import Canon.Lemmas.Casson.Sign.SurfaceOrientation
import Canon.Lemmas.Casson.SurfaceGoldman
import Canon.Lemmas.Casson.SurfaceQuaternion
import Canon.Lemmas.Casson.SymplecticOrientation
import Canon.Lemmas.Casson.BasisChange
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Canon.Lemmas.LinearAlgebra.SymplecticPairs
import Canon.Lemmas.Matrix.PairSum
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HexagonSplitting
import Canon.Lemmas.SU2Rep.FoxSumInvariance
import Canon.Lemmas.SU2Rep.FreeTraceCharts
import Canon.Lemmas.SU2Rep.StabilisedFrame
import Canon.Lemmas.SU2Rep.SymplecticVolume

/-!
# Tests for Casson's orientation conventions

The parts of the convention are tested on explicit models: adapted charts on the flat model of a
Heegaard surface (the plane `v 2 = 0` of `ℝ³` between the two half spaces), the punctured surface
in that model, exponent sums in free groups, the homology matrix of the standard genus one
picture (a torus whose two basis curves bound in the one and in the other solid torus), and the
sign of its determinant, and the product of commutators in small genus.

The orientation induced by a presentation is tested next.  Its helpers come first: the basis of
`su(2)`, the orbit directions (which are shown to be the velocities of the conjugates
`g t * ρ * (g t)⁻¹` of a representation, `hasDerivAt_conj_orbitCocycle`), the derivative of a
trace function along a crossed homomorphism (which is shown to be the derivative along a curve
of representations), the coordinates of crossed homomorphisms, the frames.  The induced
orientation is unique, and it exists only for presentations that are regular of the expected
dimension.  The real example is the free group on two generators `a`, `b` with its presentation
without relators.  Its irreducible locus is a manifold of dimension `3` on which the trace
functions of `a`, `b`, `a b` are global coordinates.  At every irreducible representation the
trace functions of `b`, `a`, `a b`, in this order, form a positively oriented system of
coordinates, and those of `a`, `b`, `a b` never do.  Hence there is exactly one induced
orientation: the one for which the chart `(tr a, tr b, tr a b)` reverses orientation.

A presentation with a relator and a non-empty irreducible locus is tested on the same group,
presented by the generators `a`, `b`, `c` and the relator `c`.  It induces the same orientation
as the presentation without relators, which fixes the sign of the normal directions of a
relator; with the relator `c⁻¹` it induces the reverse orientation.  In general, inverting the
single relator of a presentation reverses the induced orientation
(`IsPresentationOrientation.neg_of_inv_relator`).  The induced orientation depends on the free
basis: the basis `b`, `a` of the free group on `a`, `b` induces the reverse of the orientation
induced by the basis `a`, `b` (`isPresentationOrientation_swap_freeGroup_two_iff`).

The changes of a free basis are tested in general.  A transvection, which replaces one generator
`c j` by `c j * c i`, does not change the frame determinant, so it leaves the induced
orientation unchanged, for every presentation (`IsPresentationOrientation.transvection_iff`): on
the free group on `a`, `b` the basis `a`, `b a` induces the orientation of the basis `a`, `b`
(`exists_transvection_freeGroup_two`).  Exchanging two generators of a presentation without
relators reverses the induced orientation, in dimension at least two
(`isPresentationOrientation_reindex_swap_iff`).

The frames are computed once more in even dimension, where the place of the normal directions
of a relator matters: at the representation of the free group on `a`, `b`, `c` by the quaternion
units, the trace functions of `a`, `b`, `c`, `a b`, `b c`, `c a` form a positively oriented
system of six coordinates, for the presentation without relators
(`isPositiveTraceFrame_freeGroup_three`) and for the presentation with a fourth generator and
the relator that kills it (`isPositiveTraceFrame_stabilised_freeGroup_three`).  The frame of
the second presentation has determinant `8` (`det_presentationFrame_quaternionRep`), and `-8`
when the normal directions are listed before the orbit directions
(`det_normal_first_quaternionRep`).

The rule is computed once with the relator of a surface.  The group of the closed surface of
genus two, presented by `a`, `b`, `c`, `d` and the product of commutators `⁅a, b⁆ ⁅c, d⁆`, has
the irreducible representation `a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i` by quaternion units.  There
a crossed homomorphism `f` of the free group has `f (⁅a, b⁆ ⁅c, d⁆)` with coordinates
`2 (f(a)₀ - f(d)₀)`, `2 (f(c)₁ - f(b)₁)`, `2 (f(a)₂ - f(b)₂ + f(c)₂ - f(d)₂)`, so the relator
is regular; six crossed homomorphisms on which this vanishes and three on which it takes the
values `i`, `j`, `k` give, with the orbit directions, a frame of determinant `1`, and the trace
functions of `a b`, `a c`, `b`, `a`, `a b c`, `a b d`, in this order, form a positively oriented
system of six coordinates at the class of the representation
(`exists_isPositiveTraceFrame_surfaceGroup_two`).

The symplectic orientation of the locus of a surface group is tested through its helpers.  The
terms of even and of odd index of a family are computed on four elements, and for a free basis
their images are standard generators exactly when the group is presented by the basis and the
product of commutators (`isStandardGenerators_evenTerms_oddTerms_iff`).  The symplectic matrix
is computed in sizes two, four and six, it is skew, with the even places listed before the odd
ones it is the opposite of Mathlib's matrix `Matrix.J` (`symplecticMatrix_submatrix_eq_neg_J`),
and a matrix that preserves it has determinant `1`
(`det_eq_one_of_transpose_mul_symplecticMatrix_mul`), so the symplectic bases of a symplectic
space all define one orientation.  It is the orientation of the top power of the form: on the
vectors obtained from a symplectic basis by a matrix `P` the top power is `det P` times its
value on the basis (`pairSum_transpose_mul_symplecticMatrix_mul`), and in dimension six this
value is `48` (`pairSum_symplecticMatrix_six`).  The empty family of trace functions is a positive
frame in dimension zero, and no family is one at the trivial representation.  The symplectic
orientation is unique, its reverse is not symplectic when the locus is not empty, a positively
oriented system of trace functions is no longer one after two of its members are exchanged
(`IsSymplecticOrientation.not_isPositiveSymplecticFrame_swap`), and for an empty locus the
predicate only says that the generators are standard.

The sign of the symplectic orientation is computed in genus two, at the representation
`a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i` of the group of the closed surface by quaternion
units, which is irreducible.  In the derivatives `ℓ₁, …, ℓ₆` of the trace functions of
`a 0 * b 0`, `a 0 * a 1`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` the form `ω` is there
`-(ℓ₁ ∧ ℓ₂) / 2 + (ℓ₃ ∧ ℓ₆) / 2 + (ℓ₄ ∧ ℓ₅) / 2`
(`Casson.goldmanForm_quaternion_eq_re_trace`).  So on every symplectic basis of `ω` the derivatives
`ℓ₂, ℓ₁, ℓ₃, ℓ₄, ℓ₅, ℓ₆` have determinant `8` (`det_traceDeriv_of_symplectic_surfaceGroup_two`): the
choice of the symplectic basis does not matter.  Hence the trace functions of `a 0 * a 1`,
`a 0 * b 0`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` form a positively oriented system of
coordinates for the symplectic orientation (`isPositiveSymplecticFrame_surfaceGroup_two`), and with
the first two exchanged they do not (`not_isPositiveSymplecticFrame_surfaceGroup_two`).  For the
presentation of the group by `a`, `b`, `c`, `d` and `⁅a, b⁆ ⁅c, d⁆` it is the other way round
(`exists_isPositiveTraceFrame_surfaceGroup_two`): in genus two the two rules give opposite
orientations.  The locus of the group of the surface of genus two is a smooth manifold of dimension
six in trace coordinates, and it is not empty (`hasTraceCharts_surfaceGroup_two`).  For a symplectic
orientation of it the trace functions in the first order define a map to `ℝ⁶` that preserves
orientation at the class of the representation, and in the second order a map that reverses it
(`IsSymplecticOrientation.preservesAt_surfaceGroup_two`,
`IsSymplecticOrientation.preservesAt_neg_surfaceGroup_two`), and its reverse is not a symplectic
orientation (`IsSymplecticOrientation.not_neg_surfaceGroup_two`).  These statements are about
something: the Goldman pairing is nondegenerate on crossed homomorphisms modulo the principal ones
(`exists_goldmanPairing_ne_zero`), for standard generators in any genus a symplectic orientation
of the irreducible locus exists, and in genus two there is exactly one
(`existsUnique_isSymplecticOrientation_surfaceGroup_two`); it has the value above at the class
of the quaternion representation (`exists_preservesAt_surfaceGroup_two`).

The direction of the boundary circle is tested in the flat model: the outward normal of the
first piece, the outward normal of the punctured surface and the velocity of the boundary loop
form a positive frame (`boundaryLoop_id_frame`), so the loop is the oriented boundary of the
punctured surface.

The product of commutators is read as a loop: in Mathlib's fundamental group `p * q` is the loop
`q` followed by `p`, so the commutator of the classes of two loops `a`, `b` is the loop `b`
backwards, `a` backwards, `b`, `a` (`commutatorWord_fromPath`), and in a marking of genus one
this loop is homotopic to the boundary circle run clockwise in the chart
(`Marking.commutator_loop`).

Neither the sign nor the direction in a marking can make the markings of a splitting run out:
reversing the order of the pairs and exchanging each pair inverts the product of commutators
(`commutatorWord_reverse`), and exchanging two elements of one basis changes the sign of the
homology determinant (`isPositiveBasis_or_reindex_swap`); in genus two the standard bases of
the splitting of the 3-sphere fit, with the second basis of the second piece inverted
(`isPositiveBasis_genus_two`).

The orientation of the homology of the surface is fixed with values.  The polygon of the basis
is read in the order of travel (`polygonLoop_one`, `polygonLoop_two`); its square is, for the
coordinate circles of the torus `ℝ² / ℤ²`, the boundary of the unit square run counterclockwise
(`squareLoop_torus`).  On the punctured torus, oriented by the coordinates `(x, y)`, two coordinate
circles `c 0`, `c 1` are given whose velocities at their crossing form a frame of determinant `+1`
(`intersection_sign_puncturedTorus`), and the boundary circle run clockwise is their polygon run
backwards, not their polygon (`polygonLoop_puncturedTorus`,
`Marking.not_representsLoop_polygonLoop`).  So a pair of a marking crosses with intersection
number `+1`, as the symplectic orientation of `H₁(Σ; ℝ)` asks.  The factor `(-1) ^ g` of Casson's
formula is tied to these signs.  A new handle multiplies the homology determinant by `(-1) ^ g`
(`det_homologyMatrix_stabilised`) and is negative for `ω` on the copy of `SU(2)` of the first
piece followed by that of the second (`exists_symplecticBasis_handle`), so for the surface as the
boundary of the first piece a stabilisation keeps the sign of a meeting point, in every genus
(`exists_symplecticBasis_stabilised`).  For the surface with the opposite orientation, the boundary
of the second piece, the symplectic orientation is multiplied by `(-1) ^ (g - 1)`
(`IsSymplecticOrientation.rev`), so there it is `(-1) ^ g` times the intersection number that does
not depend on the splitting.

A relator of positive genus is computed on a punctured torus, the torus `Circle × Circle` minus
the open disc `x² + y² < 1` in the coordinates given by the tangents of the half angles of the
two factors: its fundamental group is free on the inverse of the class of the second coordinate
circle and the class of the first one, and the commutator of these two elements is the class of
the boundary circle run clockwise (`commutatorWord_puncturedTorus`).  For a free basis of
positive genus the product of commutators is not conjugate to its inverse
(`not_isConj_commutatorWord_inv`), so in a marking of positive genus neither the inverse word
nor the boundary circle run the other way fits (`Marking.not_representsLoop_inv`,
`Marking.not_representsLoop_reversed`).

The notion takes a Heegaard splitting, and with it the three loci are smooth manifolds in
trace coordinates (`hasTraceCharts_of_isHeegaardSplitting`); its three orientation arguments are
orientations for these structures (the types `PieceOrientation`, `SurfaceOrientation`).  For a
marking this smoothness is a theorem as well: the
groups of the two pieces are free (`Marking.hasTraceCharts_pieces`), and the locus of the
surface is smooth when the basis of the marking gives standard generators of its group
(`Marking.hasTraceCharts_surface`).

For the notion itself the general consequences are proved first.  The manifold is an integral
homology sphere (`IsCassonOrientation.isIntegralHomologySphere`) and the two pieces form a
Heegaard splitting of it, so the manifold is compact.  A triple of orientations is tested
against every marking, so in every genus Casson's conventions fix the orientation of the locus
of the surface,
and the orientations of the loci of the two pieces up to reversing both
(`IsCassonOrientation.eq_or_eq_neg`, `IsCassonOrientation.neg_neg`); this ambiguity does not
change the intersection number of two maps from the loci of the pieces to the locus of the
surface (`IsCassonOrientation.intersectionNumber_eq`).  The orientation chosen for `SU(2)` only
enters this ambiguity (`det_presentationFrame_swap_su2`).  For every marking the images of the
terms of even and of odd index of the basis are standard generators of the group of the surface
(`IsCassonOrientation.isStandardGenerators_surface`), so this group is presented by the basis
and the product of commutators (`IsCassonOrientation.exists_presentation`).  In genus zero the
group of the surface is trivial and in genus one it is commutative, as for the sphere and the
torus.  In genus at least two the three loci are not empty (`IsCassonOrientation.nonempty_locus`),
so there the conventions do fix something: a triple that follows them does so no longer when one
of its three orientations alone is reversed (`IsCassonOrientation.not_neg`).

The sign of the symplectic orientation is tested in every genus against the presentation of the
group of the surface by the product of commutators: the orientation that this presentation induces
is the symplectic one in odd genus and its reverse in even genus
(`isPositiveSymplecticFrame_iff_isPositiveTraceFrame`,
`IsCassonOrientation.isPresentationOrientation_surface`), and with this sign the presentation gives
the notion back (`isSymplecticOrientation_iff_isPresentationOrientation`).

The independence of the marking is tested on the changes of a marking that keep its chart.  A
handle twist of the basis of the surface minus the disc, which multiplies one element of a pair
on the right by the other, keeps the product of commutators (`commutatorWord_handleTwist`),
gives a marking again, and its images are standard generators of the group of the surface
exactly when those of the old basis are (`Marking.exists_handleTwist`).  A transvection of the
basis of the first piece gives a marking again and induces the same orientation of its locus
(`Marking.exists_transvection_left`).
Exchanging two elements in each of the bases of the two pieces gives a marking again
(`Marking.isMarking_swap_swap`), which induces the reverse orientations of both loci, while
exchanging them in one basis alone does not give a marking (`Marking.not_isMarking_swap_left`).
So under Casson's conventions in genus at least two both alternatives occur: some marking
induces `o₁`, `o₂` and some marking induces `-o₁`, `-o₂`
(`IsCassonOrientation.exists_marking_induced_and_neg`).  This needs no hypothesis on the
orientations: as soon as a marking of genus at least two exists, no orientation of the locus of
the first piece, and none of the locus of the second, is induced by every marking
(`Marking.not_exists_induced_by_all`), so the alternative of reversing both cannot be left out.
For one marking whose basis gives standard generators of the group of the surface all three
conditions are satisfiable: the free bases of the pieces induce orientations of their loci and
the surface has a symplectic orientation, each of them unique (`Marking.exists_orientations`).

A pair that is not a Heegaard splitting is the closed unit ball of `ℝ³` and the exterior of the
open unit ball, with the unit sphere as surface, the south pole as base point and the chart
`Casson.ballChart`, `ψ (x, y, z) = exp z • s (x, y)`, where `s` is the inverse of the
stereographic projection from the south pole.  There the punctured surface is the closed lower
hemisphere, all fundamental groups are trivial and a marking exists (`exists_marking_ball`),
but no triple of orientations follows Casson's conventions for any pair of subsets of `ℝ³`,
which is not compact (`not_isCassonOrientation_euclidean`).

One instance is given in full, a Heegaard splitting of a homology sphere, the source's setting:
the 3-sphere with its standard orientation is split into the closed hemispheres `x 3 ≤ 0` and
`0 ≤ x 3`, a Heegaard splitting of genus zero, the chart is `Casson.sphereChart`, the inverse
`ψ v = (1 - ‖v‖², 2 v) / (1 + ‖v‖²)` of the stereographic projection from the point
`(-1, 0, 0, 0)` of the equator, and that point is the base point.  The chart is not adapted to
the hemispheres in the other order, nor for the opposite orientation of the sphere; the
punctured surface is the closed half `x 0 ≤ 0` of the equator.  A triple of orientations that
follows Casson's conventions exists there and is unique, the three loci being empty.

The splitting of the 3-sphere by the Clifford torus into two solid tori has a marking, and a
triple of orientations follows Casson's conventions there (`exists_marking_clifford`,
`exists_isCassonOrientation_clifford`).  In every genus a triple follows the conventions as soon
as one marking has standard generators, if adapted charts cover the surface
(`Marking.exists_isCassonOrientation`).  This gives an instance in which the conventions fix
something: a splitting of genus two of the 3-sphere, cut out near every point of the surface by
linear forms, carries a triple that follows them, and its three loci are not empty
(`exists_isCassonOrientation_genus_two`).
-/

namespace Casson
namespace HeegaardSanity

open IsCassonOrientation
open scoped Manifold ContDiff Topology

/-! ### Adapted charts -/

/-- Real example, the flat model: in `ℝ³` with its standard orientation, the identity is a chart
adapted to the lower and the upper half space. -/
theorem isDiscChart_id :
    IsDiscChart (Manifold.Orientation.euclidean 3) {v : EuclideanSpace ℝ (Fin 3) | v 2 ≤ 0}
      {v | 0 ≤ v 2} id :=
  ⟨Topology.IsOpenEmbedding.id, fun _ => Iff.rfl, fun _ => Iff.rfl, fun v _ =>
    ⟨contMDiffAt_id, Manifold.Orientation.preservesAt_id _ v⟩⟩

/-- Non-example: the identity is not adapted to the two half spaces in the other order: the third
coordinate vector must point out of the first piece. -/
theorem not_isDiscChart_id_swap :
    ¬ IsDiscChart (Manifold.Orientation.euclidean 3) {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 2}
      {v | v 2 ≤ 0} id := by
  intro h
  have h1 := (h.2.1 (EuclideanSpace.single 2 1)).1 (by simp)
  simp at h1
  linarith

/-- Example: a chart need not be smooth above the surface.  The shear
`(a, b, c) ↦ (a + max c 0 * |b|, b, c)`, which has corners above the plane `c = 0`, is adapted to
the lower and the upper half space. -/
theorem isDiscChart_shear :
    IsDiscChart (Manifold.Orientation.euclidean 3) {v : EuclideanSpace ℝ (Fin 3) | v 2 ≤ 0}
      {v | 0 ≤ v 2} (fun v => !₂[v 0 + max (v 2) 0 * |v 1|, v 1, v 2]) := by
  refine ⟨isOpenEmbedding_shear, fun v => by simp, fun v => by simp, fun v hv => ?_⟩
  have hev := shear_eventuallyEq_id hv
  refine ⟨contMDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hev.fderiv_eq, fderiv_id]
  have h1 : (fun j : Fin 3 => (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single j (1 : ℝ))) = ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j
    simp
  rw [h1, Module.Basis.det_self]
  exact one_pos

/-! ### The punctured surface -/

/-- Value: in the flat model the punctured surface is the plane `v 2 = 0` minus the open unit
disc. -/
theorem puncturedSurface_id :
    puncturedSurface {v : EuclideanSpace ℝ (Fin 3) | v 2 ≤ 0} {v | 0 ≤ v 2} id =
      {v | v 2 = 0 ∧ 1 ≤ ‖v‖} := by
  ext v
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hv : v 2 = 0 := le_antisymm h1 h2
    exact ⟨hv, not_lt.1 fun hlt => h3 ⟨v, ⟨hv, hlt⟩, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1.le, h1.ge⟩, ?_⟩
    rintro ⟨w, ⟨-, hw⟩, rfl⟩
    exact absurd h2 (not_le.2 hw)

/-- Property: the punctured surface is part of the surface. -/
theorem puncturedSurface_subset {M : Type*} (H₁ H₂ : Set M)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : puncturedSurface H₁ H₂ ψ ⊆ H₁ ∩ H₂ :=
  fun _ h => h.1

/-! ### The boundary circle -/

/-- Value: at the point `exp (i t)` of the unit circle the boundary loop is at
`ψ (cos t, -sin t, 0)`. -/
theorem boundaryLoop_exp {M : Type*} (ψ : EuclideanSpace ℝ (Fin 3) → M) (t : ℝ) :
    boundaryLoop ψ (Circle.exp t) = ψ !₂[Real.cos t, -Real.sin t, 0] := by
  simp [boundaryLoop, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Value, the direction of the boundary circle.  In the flat model `ψ = id` the first piece is
the lower half space, whose outward normal is the third coordinate vector, and the punctured
surface is the plane `v 2 = 0` outside the unit disc, whose outward normal at a point `p` of the
unit circle is `-p`.  The outward normal of the first piece, the outward normal of the punctured
surface and the velocity of the boundary loop form a positive frame of `ℝ³`, of determinant `1`.
So the loop is the oriented boundary of the punctured surface, for the orientation of the
surface as the boundary of the first piece, outward normal first. -/
theorem boundaryLoop_id_frame (t : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun s : ℝ => boundaryLoop (id : EuclideanSpace ℝ (Fin 3) → _) (Circle.exp s))
        v t ∧
      Matrix.det (Matrix.of fun i j : Fin 3 =>
        (![EuclideanSpace.single 2 1, -boundaryLoop id (Circle.exp t), v] i :
          EuclideanSpace ℝ (Fin 3)) j) = 1 := by
  refine ⟨!₂[-Real.sin t, -Real.cos t, 0], ?_, ?_⟩
  · have h : HasDerivAt (fun s : ℝ => ![Real.cos s, -Real.sin s, 0])
        ![-Real.sin t, -Real.cos t, 0] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using Real.hasDerivAt_cos t
      · exact (Real.hasDerivAt_sin t).neg
      · simpa using hasDerivAt_const t (0 : ℝ)
    have h2 := ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h
    have h3 : (fun s : ℝ => boundaryLoop (id : EuclideanSpace ℝ (Fin 3) → _) (Circle.exp s)) =
        ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘
          fun s : ℝ => ![Real.cos s, -Real.sin s, 0] := by
      funext s
      rw [boundaryLoop_exp]
      rfl
    rw [h3]
    exact h2
  · rw [boundaryLoop_exp, Matrix.det_fin_three]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- Non-example, the direction of the boundary circle: the loop run the other way,
`t ↦ (cos t, sin t, 0)`, gives a negative frame, of determinant `-1`, with the outward normal of
the first piece and the outward normal of the punctured surface. -/
theorem det_frame_reversed_loop (t : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 3 =>
      (![EuclideanSpace.single 2 1, -!₂[Real.cos t, Real.sin t, 0],
        !₂[-Real.sin t, Real.cos t, 0]] i : EuclideanSpace ℝ (Fin 3)) j) = -1 := by
  rw [Matrix.det_fin_three]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Property: the boundary loop of an adapted chart runs in the punctured surface, on the unit
circle of the chart. -/
theorem IsDiscChart.boundaryLoop_mem {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsDiscChart o H₁ H₂ ψ) (z : Circle) : boundaryLoop ψ z ∈ puncturedSurface H₁ H₂ ψ := by
  refine ⟨⟨(h.2.1 _).2 (by simp), (h.2.2.1 _).2 (by simp)⟩, ?_⟩
  rintro ⟨w, ⟨-, hw⟩, hwz⟩
  rw [h.1.injective hwz] at hw
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    nlinarith
  have h1 : ‖(!₂[(z : ℂ).re, -(z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    linarith
  nlinarith [norm_nonneg (!₂[(z : ℂ).re, -(z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3))]

/-! ### Exponent sums -/

section ExponentSum

variable {g : ℕ} {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G)

end ExponentSum

section BasisChange

variable {g : ℕ} {G : Type*} [Group G]

end BasisChange

/-- Value: in the free group on `a`, `b` the word `a b³ a⁻¹` has exponent sums `(0, 3)`. -/
theorem exponentSum_word :
    exponentSum (FreeGroupBasis.ofFreeGroup (Fin 2))
      (FreeGroup.of 0 * FreeGroup.of 1 ^ 3 * (FreeGroup.of 0)⁻¹) = ![0, 3] := by
  have h0 := exponentSum_basis (FreeGroupBasis.ofFreeGroup (Fin 2)) 0
  have h1 := exponentSum_basis (FreeGroupBasis.ofFreeGroup (Fin 2)) 1
  rw [FreeGroupBasis.ofFreeGroup_apply] at h0 h1
  rw [exponentSum_mul, exponentSum_mul, exponentSum_inv, pow_succ, pow_succ, pow_one,
    exponentSum_mul, exponentSum_mul, h0, h1]
  ext i
  fin_cases i <;> simp

/-! ### The homology matrix and its sign -/

/-- Value, the standard genus one picture: the group of the punctured torus is free on `a`, `b`;
the curve `a` is a generator of the group of the first solid torus and `b` bounds a disc there,
and the other way round for the second solid torus.  The homology matrix is the identity. -/
theorem homologyMatrix_torus :
    homologyMatrix (g := 1) (⇑(FreeGroupBasis.ofFreeGroup (Fin (2 * 1))))
      (FreeGroupBasis.ofFreeGroup (Fin 1)) (FreeGroupBasis.ofFreeGroup (Fin 1))
      (FreeGroup.lift ![FreeGroup.of 0, 1]) (FreeGroup.lift ![1, FreeGroup.of 0]) = 1 := by
  have h0 := exponentSum_basis (FreeGroupBasis.ofFreeGroup (Fin 1)) 0
  rw [FreeGroupBasis.ofFreeGroup_apply] at h0
  ext q s
  fin_cases q <;> fin_cases s <;>
    simp [homologyMatrix, FreeGroupBasis.ofFreeGroup_apply, h0, exponentSum_one]

/-- Example: in the standard genus one picture the basis `a`, `b` is positively related to the
generators of the two solid tori. -/
theorem isPositiveBasis_torus :
    IsPositiveBasis (g := 1) (⇑(FreeGroupBasis.ofFreeGroup (Fin (2 * 1))))
      (FreeGroupBasis.ofFreeGroup (Fin 1)) (FreeGroupBasis.ofFreeGroup (Fin 1))
      (FreeGroup.lift ![FreeGroup.of 0, 1]) (FreeGroup.lift ![1, FreeGroup.of 0]) := by
  rw [IsPositiveBasis, homologyMatrix_torus, Matrix.det_one]
  exact one_pos

/-- Non-example: with the two solid tori exchanged the same basis is not positively related to
the generators: the homology of the first handlebody comes first. -/
theorem not_isPositiveBasis_torus_swap :
    ¬ IsPositiveBasis (g := 1) (⇑(FreeGroupBasis.ofFreeGroup (Fin (2 * 1))))
      (FreeGroupBasis.ofFreeGroup (Fin 1)) (FreeGroupBasis.ofFreeGroup (Fin 1))
      (FreeGroup.lift ![1, FreeGroup.of 0]) (FreeGroup.lift ![FreeGroup.of 0, 1]) := by
  have h0 := exponentSum_basis (FreeGroupBasis.ofFreeGroup (Fin 1)) 0
  rw [FreeGroupBasis.ofFreeGroup_apply] at h0
  have hm : homologyMatrix (g := 1) (⇑(FreeGroupBasis.ofFreeGroup (Fin (2 * 1))))
      (FreeGroupBasis.ofFreeGroup (Fin 1)) (FreeGroupBasis.ofFreeGroup (Fin 1))
      (FreeGroup.lift ![1, FreeGroup.of 0]) (FreeGroup.lift ![FreeGroup.of 0, 1]) =
      !![0, 1; 1, 0] := by
    ext q s
    fin_cases q <;> fin_cases s <;>
      simp [homologyMatrix, FreeGroupBasis.ofFreeGroup_apply, h0, exponentSum_one]
  rw [IsPositiveBasis, hm, Matrix.det_fin_two_of]
  norm_num

/-- Value, the sign of a stabilisation: a new handle whose first loop goes to a new generator of
the first piece and whose second loop goes to a new generator of the second piece, the old loops
keeping their images, multiplies the determinant of the homology matrix by `(-1) ^ g`: the new
generator of the first piece has to move past the `g` old ones of the second piece, since the
homology of the first piece comes first. -/
theorem det_homologyMatrix_stabilised {g : ℕ} {F G₁ G₂ F' G₁' G₂' : Type*} [Group F] [Group G₁]
    [Group G₂] [Group F'] [Group G₁'] [Group G₂'] (c : Fin (2 * g) → F)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂) (j₁ : F →* G₁)
    (j₂ : F →* G₂) (c' : Fin (2 * g + 2) → F') (x₁' : FreeGroupBasis (Fin (g + 1)) G₁')
    (x₂' : FreeGroupBasis (Fin (g + 1)) G₂') (j₁' : F' →* G₁') (j₂' : F' →* G₂')
    (hold₁ : ∀ s : Fin (2 * g), exponentSum x₁' (j₁' (c' s.castSucc.castSucc)) =
      Fin.snoc (exponentSum x₁ (j₁ (c s))) 0)
    (hold₂ : ∀ s : Fin (2 * g), exponentSum x₂' (j₂' (c' s.castSucc.castSucc)) =
      Fin.snoc (exponentSum x₂ (j₂ (c s))) 0)
    (ha₁ : exponentSum x₁' (j₁' (c' (Fin.last (2 * g)).castSucc)) = Pi.single (Fin.last g) 1)
    (ha₂ : exponentSum x₂' (j₂' (c' (Fin.last (2 * g)).castSucc)) = 0)
    (hb₁ : exponentSum x₁' (j₁' (c' (Fin.last (2 * g + 1)))) = 0)
    (hb₂ : exponentSum x₂' (j₂' (c' (Fin.last (2 * g + 1)))) = Pi.single (Fin.last g) 1) :
    (homologyMatrix (g := g + 1) c' x₁' x₂' j₁' j₂').det =
      (-1) ^ g * (homologyMatrix c x₁ x₂ j₁ j₂).det := by
  set A : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℤ :=
    homologyMatrix (g := g + 1) c' x₁' x₂' j₁' j₂' with hA
  -- the row of a new generator, the first piece before the second
  have e1 : ∀ (q : Fin (2 * g + 2)) (k : Fin (g + 1)), (q : ℕ) = k → ∀ s,
      A q s = exponentSum x₁' (j₁' (c' s)) k := by
    intro q k hk s
    have hq : (q : ℕ) < g + 1 := hk ▸ k.isLt
    simp only [hA, homologyMatrix, Matrix.of_apply, dif_pos hq]
    exact congrArg _ (Fin.ext hk)
  have e2 : ∀ (q : Fin (2 * g + 2)) (k : Fin (g + 1)), (q : ℕ) = g + 1 + k → ∀ s,
      A q s = exponentSum x₂' (j₂' (c' s)) k := by
    intro q k hk s
    have hq : ¬ (q : ℕ) < g + 1 := by omega
    simp only [hA, homologyMatrix, Matrix.of_apply, dif_neg hq]
    exact congrArg _ (Fin.ext (by simp only; omega))
  have hlast : ∀ q, A q (Fin.last _) = (Pi.single (Fin.last (2 * g + 1)) 1 : Fin (2 * g + 2) → ℤ) q := by
    intro q
    by_cases hq : (q : ℕ) < g + 1
    · rw [e1 q ⟨q, hq⟩ rfl, hb₁, Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
      rfl
    · rw [e2 q ⟨q - (g + 1), by omega⟩ (by simp; omega), hb₂]
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_last]
      congr 1
      apply propext
      omega
  let q₀ : Fin (2 * g + 1) := ⟨g, by omega⟩
  have hpen : ∀ q : Fin (2 * g + 1), A q.castSucc (Fin.last (2 * g)).castSucc =
      (Pi.single q₀ 1 : Fin (2 * g + 1) → ℤ) q := by
    intro q
    by_cases hq : (q : ℕ) < g + 1
    · rw [e1 q.castSucc ⟨q, hq⟩ rfl, ha₁]
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_last, q₀]
    · rw [e2 q.castSucc ⟨q - (g + 1), by omega⟩ (by simp; omega), ha₂,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp [q₀]; omega))]
      rfl
  rw [Matrix.det_succ_column A (Fin.last _), Fintype.sum_eq_single (Fin.last _)
    fun q hq => by simp [hlast, hq]]
  rw [Matrix.det_succ_column _ (Fin.last _), Fintype.sum_eq_single q₀
    fun q hq => by simp [Fin.succAbove_last, hpen, hq]]
  simp only [hlast, Fin.succAbove_last, Matrix.submatrix_apply, hpen, Pi.single_eq_same,
    Fin.val_last, mul_one, Matrix.submatrix_submatrix]
  have hsign : (-1 : ℤ) ^ (2 * g + 1 + (2 * g + 1)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
  rw [hsign, one_mul, show (q₀ : ℕ) + 2 * g = 2 * g + g by simp [q₀]; omega, pow_add,
    (even_two_mul g).neg_one_pow, one_mul]
  congr 2
  ext q s
  simp only [Matrix.submatrix_apply, Function.comp_apply]
  by_cases hq : (q : ℕ) < g
  · rw [e1 _ (Fin.castSucc ⟨q, hq⟩) (by simp [Fin.succAbove, q₀, Fin.lt_def, hq]), hold₁,
      Fin.snoc_castSucc]
    simp [homologyMatrix, hq]
  · rw [e2 _ (Fin.castSucc ⟨q - g, by omega⟩) (by simp [Fin.succAbove, q₀, Fin.lt_def, hq]; omega),
      hold₂, Fin.snoc_castSucc]
    simp [homologyMatrix, hq]

/-- Degenerate case: in genus zero the homology matrix is empty and the condition holds. -/
theorem isPositiveBasis_zero {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * 0) → F) (x₁ : FreeGroupBasis (Fin 0) G₁) (x₂ : FreeGroupBasis (Fin 0) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) : IsPositiveBasis c x₁ x₂ j₁ j₂ := by
  have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [IsPositiveBasis, Matrix.det_isEmpty]
  exact one_pos

/-- Property, independence of the bases, in homology: the sign condition on the bases does not
change when an element `c j` of the family `c` is replaced by `c j * c i` with `i ≠ j`: the
column of `c i` is added to the column of `c j` of the homology matrix. -/
theorem isPositiveBasis_transvection_iff {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁]
    [Group G₂] {c c' : Fin (2 * g) → F} (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) (j₁ : F →* G₁) (j₂ : F →* G₂) {i j : Fin (2 * g)}
    (hij : i ≠ j) (hj : c' j = c j * c i) (hk : ∀ k, k ≠ j → c' k = c k) :
    IsPositiveBasis c' x₁ x₂ j₁ j₂ ↔ IsPositiveBasis c x₁ x₂ j₁ j₂ := by
  have hM : homologyMatrix c' x₁ x₂ j₁ j₂ =
      (homologyMatrix c x₁ x₂ j₁ j₂).updateCol j fun q =>
        homologyMatrix c x₁ x₂ j₁ j₂ q j + homologyMatrix c x₁ x₂ j₁ j₂ q i := by
    ext q s
    by_cases hs : s = j
    · subst hs
      rw [Matrix.updateCol_self]
      by_cases hq : (q : ℕ) < g
      · simp [homologyMatrix, hq, hj, exponentSum_mul]
      · simp [homologyMatrix, hq, hj, exponentSum_mul]
    · rw [Matrix.updateCol_ne hs]
      simp [homologyMatrix, hk s hs]
  rw [IsPositiveBasis, IsPositiveBasis, hM, Matrix.det_updateCol_add_self _ hij.symm]

/-- Property, independence of the bases, in homology: the sign condition on the bases does not
change under a transvection of the free basis of the first group: the row of `x₁' j` of the
homology matrix is added to the row of `x₁' i`. -/
theorem isPositiveBasis_transvection_left_iff {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁]
    [Group G₂] (c : Fin (2 * g) → F) {x₁ x₁' : FreeGroupBasis (Fin g) G₁}
    (x₂ : FreeGroupBasis (Fin g) G₂) (j₁ : F →* G₁) (j₂ : F →* G₂) {i j : Fin g}
    (hij : i ≠ j) (hj : x₁' j = x₁ j * x₁ i) (hk : ∀ l, l ≠ j → x₁' l = x₁ l) :
    IsPositiveBasis c x₁' x₂ j₁ j₂ ↔ IsPositiveBasis c x₁ x₂ j₁ j₂ := by
  have hi' : ((Fin.castLE (by omega) i : Fin (2 * g)) : ℕ) = i := rfl
  have hj' : ((Fin.castLE (by omega) j : Fin (2 * g)) : ℕ) = j := rfl
  have hne : (Fin.castLE (by omega) i : Fin (2 * g)) ≠ Fin.castLE (by omega) j := fun h =>
    hij (Fin.ext (by rw [← hi', ← hj', h]))
  have hM : homologyMatrix c x₁ x₂ j₁ j₂ =
      (homologyMatrix c x₁' x₂ j₁ j₂).updateRow (Fin.castLE (by omega) i)
        (homologyMatrix c x₁' x₂ j₁ j₂ (Fin.castLE (by omega) i) +
          homologyMatrix c x₁' x₂ j₁ j₂ (Fin.castLE (by omega) j)) := by
    ext q s
    by_cases hq : q = Fin.castLE (by omega) i
    · subst hq
      rw [Matrix.updateRow_self]
      have hig : (i : ℕ) < g := i.2
      have hjg : (j : ℕ) < g := j.2
      simp only [homologyMatrix, Matrix.of_apply, Pi.add_apply, hi', hj', hig, hjg, dite_true]
      rw [exponentSum_transvection hij hj hk, if_pos (Fin.ext rfl)]
    · rw [Matrix.updateRow_ne hq]
      simp only [homologyMatrix, Matrix.of_apply]
      by_cases hqg : (q : ℕ) < g
      · rw [dif_pos hqg, dif_pos hqg, exponentSum_transvection hij hj hk, if_neg, add_zero]
        intro h
        exact hq (Fin.ext (by rw [hi', ← h]))
      · rw [dif_neg hqg, dif_neg hqg]
  rw [IsPositiveBasis, IsPositiveBasis, hM, Matrix.det_updateRow_add_self _ hne]

/-- Property, the sign can always be met: when `g ≥ 2` and the homology matrix is invertible, as
it is for a splitting of a homology sphere, the bases are positively related either as they
stand or with two elements of the basis of the first group exchanged. -/
theorem isPositiveBasis_or_reindex_swap {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * g) → F) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) {a b : Fin g} (hab : a ≠ b)
    (h : (homologyMatrix c x₁ x₂ j₁ j₂).det ≠ 0) :
    IsPositiveBasis c x₁ x₂ j₁ j₂ ∨ IsPositiveBasis c (x₁.reindex (Equiv.swap a b)) x₂ j₁ j₂ := by
  have hx : x₂.reindex (Equiv.refl (Fin g)) = x₂ :=
    DFunLike.ext _ _ fun l => by simp [FreeGroupBasis.reindex_apply]
  rcases lt_or_gt_of_ne h with h' | h'
  · refine Or.inr ?_
    rw [← hx, IsPositiveBasis, det_homologyMatrix_reindex, Equiv.Perm.sign_swap hab]
    simpa using h'
  · exact Or.inl h'

/-- Example in genus two, a marking in algebra: the standard picture of the splitting of genus two
of the 3-sphere.  The group of the punctured surface is free on `a, b, c, d`; the first piece
keeps `a ↦ x 0`, `c ↦ x 1`, the second `b ↦ y 0`, `d ↦ (y 1)⁻¹`.  The boundary word dies in
both pieces and the homology matrix has determinant `1`; with `d ↦ y 1` it would have `-1`, the
sign `(-1) ^ (g - 1)` of moving the homology of the first piece in front. -/
theorem isPositiveBasis_genus_two :
    let j₁ : FreeGroup (Fin (2 * 2)) →* FreeGroup (Fin 2) :=
      FreeGroup.lift ![FreeGroup.of 0, 1, FreeGroup.of 1, 1]
    let j₂ : FreeGroup (Fin (2 * 2)) →* FreeGroup (Fin 2) :=
      FreeGroup.lift ![1, FreeGroup.of 0, 1, (FreeGroup.of 1)⁻¹]
    let j₂' : FreeGroup (Fin (2 * 2)) →* FreeGroup (Fin 2) :=
      FreeGroup.lift ![1, FreeGroup.of 0, 1, FreeGroup.of 1]
    let c : Fin (2 * 2) → FreeGroup (Fin (2 * 2)) := FreeGroup.of
    let x := FreeGroupBasis.ofFreeGroup (Fin 2)
    j₁ (commutatorWord c) = 1 ∧ j₂ (commutatorWord c) = 1 ∧
      IsPositiveBasis c x x j₁ j₂ ∧ ¬ IsPositiveBasis c x x j₁ j₂' := by
  intro j₁ j₂ j₂' c x
  have h0 := exponentSum_basis x 0
  have h1 := exponentSum_basis x 1
  rw [FreeGroupBasis.ofFreeGroup_apply] at h0 h1
  have hM : homologyMatrix c x x j₁ j₂ = !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, -1] := by
    ext q s
    fin_cases q <;> fin_cases s <;>
      simp [homologyMatrix, c, j₁, j₂, h0, h1, exponentSum_one, exponentSum_inv]
  have hM' : homologyMatrix c x x j₁ j₂' = !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
    ext q s
    fin_cases q <;> fin_cases s <;>
      simp [homologyMatrix, c, j₁, j₂', h0, h1, exponentSum_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [commutatorWord, List.ofFn_succ, c, j₁]
  · simp [commutatorWord, List.ofFn_succ, c, j₂]
  · rw [IsPositiveBasis, hM]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · rw [IsPositiveBasis, hM']
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-! ### The product of commutators -/

/-- Value: in genus zero the product of commutators is empty. -/
theorem commutatorWord_zero {F : Type*} [Group F] (c : Fin (2 * 0) → F) :
    commutatorWord c = 1 := by
  simp [commutatorWord]

/-- Value: in genus one it is the commutator of the two elements. -/
theorem commutatorWord_one {F : Type*} [Group F] (c : Fin (2 * 1) → F) :
    commutatorWord c = c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹ := by
  simp [commutatorWord]

/-- Value: in genus two it is the commutator of the first two elements times the commutator of
the last two. -/
theorem commutatorWord_two {F : Type*} [Group F] (c : Fin (2 * 2) → F) :
    commutatorWord c = c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹ * (c 2 * c 3 * (c 2)⁻¹ * (c 3)⁻¹) := by
  simp [commutatorWord, List.ofFn_succ]

/-- Property, the direction of the loop can always be met: the pairs listed in the reverse order,
each pair exchanged, have the inverse product of commutators.  So if some family fits the boundary
circle run in either direction, some family fits it in the direction of a marking. -/
theorem commutatorWord_reverse {g : ℕ} {F : Type*} [Group F] (c c' : Fin (2 * g) → F)
    (h0 : ∀ i : Fin g, c' ⟨2 * i, by omega⟩ = c ⟨2 * (Fin.rev i : ℕ) + 1, by omega⟩)
    (h1 : ∀ i : Fin g, c' ⟨2 * i + 1, by omega⟩ = c ⟨2 * (Fin.rev i : ℕ), by omega⟩) :
    commutatorWord c' = (commutatorWord c)⁻¹ := by
  rw [commutatorWord, commutatorWord, List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro n hn _
  simp only [List.length_ofFn] at hn
  simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.length_map,
    List.length_ofFn]
  have e : (Fin.rev (⟨n, hn⟩ : Fin g) : ℕ) = g - 1 - n := by
    show g - (n + 1) = g - 1 - n
    omega
  rw [h0 ⟨n, hn⟩, h1 ⟨n, hn⟩]
  simp only [mul_inv_rev, inv_inv, mul_assoc, e]

/-- Property: homomorphisms carry the product of commutators of a family to that of the image
family. -/
theorem map_commutatorWord {g : ℕ} {F G : Type*} [Group F] [Group G] (φ : F →* G)
    (c : Fin (2 * g) → F) : φ (commutatorWord c) = commutatorWord (φ ∘ c) := by
  rw [commutatorWord, commutatorWord, ← List.prod_hom, List.map_ofFn]
  congr 2
  funext i
  simp

/-- Property: in a commutative group the product of commutators is trivial. -/
theorem commutatorWord_of_commGroup {g : ℕ} {A : Type*} [CommGroup A] (c : Fin (2 * g) → A) :
    commutatorWord c = 1 := by
  rw [commutatorWord]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
  show c _ * c _ * (c _)⁻¹ * (c _)⁻¹ = 1
  rw [mul_comm (c _) (c _), mul_inv_cancel_right, mul_inv_cancel]

/-- Property, a handle twist: the product of commutators does not change when, in one pair
`c (2 k)`, `c (2 k + 1)`, one of the two elements is multiplied on the right by the other:
`⁅a, b * a⁆ = ⁅a, b⁆` and `⁅a * b, b⁆ = ⁅a, b⁆`. -/
theorem commutatorWord_handleTwist {g : ℕ} {F : Type*} [Group F] {c c' : Fin (2 * g) → F}
    {i j : Fin (2 * g)} (hij : i ≠ j) (hh : (i : ℕ) / 2 = (j : ℕ) / 2)
    (hj : c' j = c j * c i) (hk : ∀ k, k ≠ j → c' k = c k) :
    commutatorWord c' = commutatorWord c := by
  rw [commutatorWord, commutatorWord]
  congr 2
  funext l
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have key : ∀ A B : Fin (2 * g), (A : ℕ) = 2 * l → (B : ℕ) = 2 * l + 1 →
      c' A * c' B * (c' A)⁻¹ * (c' B)⁻¹ = c A * c B * (c A)⁻¹ * (c B)⁻¹ := by
    intro A B hA hB
    by_cases hjA : j = A
    · subst hjA
      have hiB : i = B := Fin.ext (by omega)
      subst hiB
      rw [hj, hk i hij]
      group
    by_cases hjB : j = B
    · subst hjB
      have hiA : i = A := Fin.ext (by omega)
      subst hiA
      rw [hj, hk i hij]
      group
    · rw [hk A (Ne.symm hjA), hk B (Ne.symm hjB)]
  exact key _ _ rfl rfl

/-- Property: the product of commutators is trivial in homology: all its exponent sums with
respect to a free basis, after any homomorphism, vanish. -/
theorem exponentSum_commutatorWord {g m : ℕ} {F G : Type*} [Group F] [Group G]
    (x : FreeGroupBasis (Fin m) G) (j : F →* G) (c : Fin (2 * g) → F) :
    exponentSum x (j (commutatorWord c)) = 0 := by
  have h := map_commutatorWord
    (((FreeGroup.lift fun i : Fin m => Multiplicative.ofAdd (Pi.single i (1 : ℤ))).comp
      x.repr.toMonoidHom).comp j) c
  rw [commutatorWord_of_commGroup] at h
  rw [exponentSum]
  exact (congrArg Multiplicative.toAdd h).trans toAdd_one

/-- Non-example: for the standard basis `a`, `b` of the free group the commutator
`a b a⁻¹ b⁻¹` is not trivial. -/
theorem commutatorWord_freeGroup_ne_one :
    commutatorWord (g := 1) (⇑(FreeGroupBasis.ofFreeGroup (Fin (2 * 1)))) ≠ 1 := by
  intro h
  have h2 := map_commutatorWord (g := 1)
    (FreeGroup.lift ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2])
    (⇑(FreeGroupBasis.ofFreeGroup (Fin (2 * 1))))
  rw [h, map_one, commutatorWord_one] at h2
  simp only [Function.comp_apply, FreeGroupBasis.ofFreeGroup_apply, FreeGroup.lift_apply_of] at h2
  revert h2
  decide

/-- Convention, the word as a loop: Mathlib's product `p * q` of elements of a fundamental group
is the loop `q` followed by `p`.  So the product of commutators of the classes of two loops `a`,
`b` is the class of the loop that runs `b` backwards, then `a` backwards, then `b`, then `a`. -/
theorem commutatorWord_fromPath {X : Type*} [TopologicalSpace X] {x : X} (a b : Path x x) :
    commutatorWord (g := 1) ![FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)] =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (b.symm.trans (a.symm.trans (b.trans a)))) := by
  simp [commutatorWord]
  rfl

/-- Convention, the word as a loop in genus two: the loop of the second commutator comes first,
followed by the loop of the first commutator. -/
theorem commutatorWord_fromPath_two {X : Type*} [TopologicalSpace X] {x : X}
    (a₁ b₁ a₂ b₂ : Path x x) :
    commutatorWord (g := 2) ![FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a₁),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b₁),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a₂),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b₂)] =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((b₂.symm.trans (a₂.symm.trans (b₂.trans a₂))).trans
          (b₁.symm.trans (a₁.symm.trans (b₁.trans a₁))))) := by
  simp [commutatorWord, List.ofFn_succ]
  rfl

/-- Non-example, the direction of the relator: for a free basis of `2 g` elements, `g` positive,
the product of commutators is not conjugate to its inverse.  (Send the first two basis elements
to the generators `(1, 0, 0)`, `(0, 1, 0)` of the integral Heisenberg group and the others to
`1`: the word goes to the central element `(0, 0, 1)`, its inverse to `(0, 0, -1)`.) -/
theorem not_isConj_commutatorWord_inv {g : ℕ} {F : Type*} [Group F]
    (c : FreeGroupBasis (Fin (2 * (g + 1))) F) :
    ¬ IsConj (commutatorWord c) (commutatorWord c)⁻¹ := by
  intro h
  obtain ⟨a, ha⟩ := isConj_iff.1 h
  let v : Fin (2 * (g + 1)) → HeisenbergInt := fun i =>
    if (i : ℕ) = 0 then ⟨1, 0, 0⟩ else if (i : ℕ) = 1 then ⟨0, 1, 0⟩ else 1
  let φ : F →* HeisenbergInt := c.lift v
  have hφ : ∀ i, φ (c i) = v i := fun i => by
    rw [FreeGroupBasis.lift_apply_apply, FreeGroupBasis.repr_apply_coe, FreeGroup.lift_apply_of]
  have hz : φ (commutatorWord c) = ⟨0, 0, 1⟩ := by
    rw [map_commutatorWord, commutatorWord, List.ofFn_succ, List.prod_cons,
      List.prod_eq_one, mul_one]
    · simp only [Function.comp_apply, hφ]
      have h0 : ∀ h, v ⟨2 * ((0 : Fin (g + 1)) : ℕ), h⟩ = ⟨1, 0, 0⟩ := fun h => by simp [v]
      have h1 : ∀ h, v ⟨2 * ((0 : Fin (g + 1)) : ℕ) + 1, h⟩ = ⟨0, 1, 0⟩ := fun h => by
        simp only [v, Fin.val_zero, mul_zero, zero_add, one_ne_zero, if_false, if_true]
      rw [h0, h1]
      rfl
    · intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      simp only [Function.comp_apply, hφ]
      have h0 : ∀ h, v ⟨2 * ((i.succ : Fin (g + 1)) : ℕ), h⟩ = 1 := fun h => by simp [v]
      have h1 : ∀ h, v ⟨2 * ((i.succ : Fin (g + 1)) : ℕ) + 1, h⟩ = 1 := fun h => by simp [v]
      rw [h0, h1]
      simp
  have h2 := congrArg (fun x => (φ x).c) ha
  simp only [map_mul, map_inv, hz] at h2
  simp only [HeisenbergInt.mul_c, HeisenbergInt.inv_c, HeisenbergInt.mul_a,
    HeisenbergInt.inv_b] at h2
  ring_nf at h2
  omega

/-- Example in genus one, the relator of a punctured torus.  On the torus `Circle × Circle` take
the coordinates `x`, `y`, the tangents of the half angles of the two factors, and remove the open
disc `x² + y² < 1`.  The fundamental group of the rest at the point `(-1, -1)` is free on `c 0`,
the inverse of the class of the second coordinate circle `z ↦ (-1, -z)`, and `c 1`, the class of
the first coordinate circle `z ↦ (-z, -1)`; the product of commutators of `c` is, up to
conjugation, the class of the boundary circle `t ↦ (x, y) = (cos 2πt, -sin 2πt)`, which runs
clockwise, with the punctured torus on its left; its inverse is not. -/
theorem commutatorWord_puncturedTorus :
    ∃ c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup FundamentalGroup.puncturedTorus
        (FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left 1)),
      c 0 = (FundamentalGroup.holedTorusClassSnd FundamentalGroup.mem_puncturedTorus_left
        FundamentalGroup.mem_puncturedTorus_right)⁻¹ ∧
      c 1 = FundamentalGroup.circleClass
        (FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left) ∧
      FundamentalGroup.RepresentsLoop (commutatorWord c)
        FundamentalGroup.puncturedTorusBoundary ∧
      ¬ FundamentalGroup.RepresentsLoop (commutatorWord c)⁻¹
        FundamentalGroup.puncturedTorusBoundary := by
  obtain ⟨c, h0, h1, h2⟩ := FundamentalGroup.exists_freeGroupBasis_puncturedTorus
  have h3 : FundamentalGroup.RepresentsLoop (commutatorWord (g := 1) c)
      FundamentalGroup.puncturedTorusBoundary := by
    rw [commutatorWord_one]
    exact h2
  exact ⟨c, h0, h1, h3, fun h4 => not_isConj_commutatorWord_inv (g := 0) c (h3.isConj h4)⟩

/-- Value, the polygon in genus one, in the order of travel: `a` backwards, `b` backwards, `a`,
`b`. -/
theorem polygonLoop_one {X : Type*} [TopologicalSpace X] {x : X} (a b : Path x x) :
    polygonLoop (g := 1) ![FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)] =
      Path.Homotopic.Quotient.mk (((a.symm.trans b.symm).trans a).trans b) := by
  simp [polygonLoop, squareLoop, List.ofFn_succ, evenTerms, oddTerms]

/-- The image in the torus `Circle × Circle` of the segment from `p` to `q` in the plane, under the
covering `(x, y) ↦ (exp (2 π i x), exp (2 π i y))`. -/
noncomputable def torusSide (p q : ℤ × ℤ) : Path (1 : Circle × Circle) 1 where
  toFun t :=
    (Circle.exp (2 * Real.pi * AffineMap.lineMap (p.1 : ℝ) (q.1 : ℝ) (t : ℝ)),
      Circle.exp (2 * Real.pi * AffineMap.lineMap (p.2 : ℝ) (q.2 : ℝ) (t : ℝ)))
  continuous_toFun := by
    simp only [AffineMap.lineMap_apply]
    fun_prop
  source' := by
    simp [mul_comm (2 * Real.pi)]
  target' := by
    simp [mul_comm (2 * Real.pi)]

/-- Value of the square on the torus `ℝ² / ℤ²`: for the two coordinate circles, the images of the
segments from `(0, 0)` to `(1, 0)` and to `(0, 1)`, it is the image of the boundary of the unit
square, run counterclockwise from `(1, 1)` through `(0, 1)`, `(0, 0)` and `(1, 0)`. -/
theorem squareLoop_torus :
    squareLoop (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusSide (0, 0) (1, 0))))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusSide (0, 0) (0, 1)))) =
      Path.Homotopic.Quotient.mk ((((torusSide (1, 1) (0, 1)).trans (torusSide (0, 1) (0, 0))).trans
        (torusSide (0, 0) (1, 0))).trans (torusSide (1, 0) (1, 1))) := by
  have h1 : torusSide (1, 1) (0, 1) = (torusSide (0, 0) (1, 0)).symm := by
    ext t <;> simp [torusSide, AffineMap.lineMap_apply, sub_eq_neg_add]
  have h2 : torusSide (0, 1) (0, 0) = (torusSide (0, 0) (0, 1)).symm := by
    ext t <;> simp [torusSide, AffineMap.lineMap_apply, sub_eq_neg_add]
  have h3 : torusSide (1, 0) (1, 1) = torusSide (0, 0) (0, 1) := by
    ext t <;> simp [torusSide, AffineMap.lineMap_apply]
  rw [h1, h2, h3]
  simp [squareLoop]

/-- Value, the polygon in genus two, in the order of travel: the square of the first pair comes
before the square of the second pair, so that run backwards it is the product of commutators
`⁅c 0, c 1⁆ ⁅c 2, c 3⁆` of Mathlib's fundamental group, the relator of standard generators. -/
theorem polygonLoop_two {X : Type*} [TopologicalSpace X] {x : X}
    (c : Fin (2 * 2) → FundamentalGroup X x) :
    FundamentalGroup.fromPath (polygonLoop c).symm =
      c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹ * (c 2 * c 3 * (c 2)⁻¹ * (c 3)⁻¹) := by
  rw [fromPath_symm_polygonLoop, commutatorWord_two]

/-- Example in genus one, the orientation of the homology of the surface, with values: on the
punctured torus in the coordinates `(x, y)`, oriented in this order, take `c 0` the second
coordinate circle run downwards and `c 1` the first one run upwards.  The polygon of `c` run
backwards is the boundary circle `t ↦ (cos 2πt, -sin 2πt)` up to conjugation, and the polygon
itself is not: the circle run counterclockwise reads `(c 0)⁻¹`, `(c 1)⁻¹`, `c 0`, `c 1`.  The
velocities of `c 0`, `c 1` at their crossing are computed in
`intersection_sign_puncturedTorus`. -/
theorem polygonLoop_puncturedTorus :
    ∃ c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup FundamentalGroup.puncturedTorus
        (FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left 1)),
      c 0 = (FundamentalGroup.holedTorusClassSnd FundamentalGroup.mem_puncturedTorus_left
        FundamentalGroup.mem_puncturedTorus_right)⁻¹ ∧
      c 1 = FundamentalGroup.circleClass
        (FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left) ∧
      FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (polygonLoop c).symm)
        FundamentalGroup.puncturedTorusBoundary ∧
      ¬ FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (polygonLoop c))
        FundamentalGroup.puncturedTorusBoundary := by
  obtain ⟨c, h0, h1, h3, h4⟩ := commutatorWord_puncturedTorus
  refine ⟨c, h0, h1, by rwa [fromPath_symm_polygonLoop], fun h => h4 ?_⟩
  rw [← fromPath_symm_polygonLoop]
  exact (inv_inv (FundamentalGroup.fromPath (polygonLoop c))).symm ▸ h

/-- Value, the sign of the crossing of the two loops of that example: in the angle coordinates of
the two factors the loop `c 0` is `t ↦ (π, π - t)` and the loop `c 1` is `t ↦ (π + t, π)`; they
cross at `(π, π)`, and the determinant of their velocities there, computed as derivatives, is
`+1`.  The angles are positively oriented on the surface: `Circle.ofTan x` is at angle
`2 arctan x`, and the Clifford chart, which is adapted to the splitting of the 3-sphere by the
Clifford torus with its standard orientation (`exists_marking_clifford`), sends the point
`(x, y, 0)` of its plane to the point of the torus with angles `2 arctan x`, `2 arctan y`.  So
`c 0` meets `c 1` with intersection number `+1` for the orientation of the torus as the boundary
of the first piece. -/
theorem intersection_sign_puncturedTorus (t : ℝ) :
    ((FundamentalGroup.holedTorusLoopSnd FundamentalGroup.mem_puncturedTorus_right
        (Circle.exp t)⁻¹).1 = (Circle.exp Real.pi, Circle.exp (Real.pi - t))) ∧
      ((FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left
        (Circle.exp t)).1 = (Circle.exp (Real.pi + t), Circle.exp Real.pi)) ∧
      (!![deriv (fun _ => Real.pi) t, deriv (fun s => Real.pi - s) t;
          deriv (fun s => Real.pi + s) t, deriv (fun _ => Real.pi) t]).det = 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 →
        Manifold3.cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) v =
          Manifold3.cliffordTorusMap
            (Circle.exp (2 * Real.arctan (v 0)), Circle.exp (2 * Real.arctan (v 1))) := by
  have hx : ∀ x : ℝ, Circle.ofTan x = Circle.exp (2 * Real.arctan x) := fun x => by
    have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
    apply Circle.ext
    rw [Circle.coe_exp]
    apply Complex.ext
    · rw [Circle.re_ofTan, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_sq_arctan]
      field_simp
      ring
    · rw [Circle.im_ofTan, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul, mul_assoc,
        Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, Real.mul_self_sqrt h.le]
      ring
  refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
  · simp [FundamentalGroup.holedTorusLoopSnd, Circle.exp_sub, div_eq_mul_inv]
  · simp [FundamentalGroup.holedTorusLoopFst, Circle.exp_add]
  · simp [Matrix.det_fin_two]
  · rw [Manifold3.cliffordChart_eq_torusMap hv, hx, hx]

/-! ### The orientation induced by a presentation: the helpers -/

section PresentationOrientation

open SU2Rep hiding cocycleCoord
open Matrix

variable {Γ : Type*} [Group Γ] {F : Type*} [Group F]

/-- Property, the choice of the orientation of `SU(2)` is harmless: exchanging two of the three
coordinates of `SU(2)`, and with them two of the orbit directions, multiplies the frame
determinant of `m` generators by `(-1) ^ (m + 1)`.  The two pieces have equally many generators,
so both of their orientations are reversed or neither is, which the conventions allow. -/
theorem det_presentationFrame_swap_su2 {m n k : ℕ} (h : 3 + (n + k * 3) = m * 3) (c : Fin m → F)
    (σ : F →* specialUnitaryGroup (Fin 2) ℂ) (f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ)
    (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (Matrix.of fun q s : Fin (m * 3) =>
        IsCassonOrientation.cocycleCoord c (presentationFrame σ f ν (Fin.cast h.symm
            (Equiv.swap (Fin.cast h (Fin.castAdd (n + k * 3) 0))
              (Fin.cast h (Fin.castAdd (n + k * 3) 1)) q)))
          (finProdFinEquiv.permCongr ((Equiv.refl (Fin m)).prodCongr (Equiv.swap 0 1)) s)) =
      (-1) ^ (m + 1) * Matrix.det (Matrix.of fun q s : Fin (m * 3) =>
        IsCassonOrientation.cocycleCoord c (presentationFrame σ f ν (Fin.cast h.symm q)) s) := by
  set A : Matrix (Fin (m * 3)) (Fin (m * 3)) ℝ := Matrix.of fun q s =>
    IsCassonOrientation.cocycleCoord c (presentationFrame σ f ν (Fin.cast h.symm q)) s
  set π : Equiv.Perm (Fin (m * 3)) :=
    finProdFinEquiv.permCongr ((Equiv.refl (Fin m)).prodCongr (Equiv.swap 0 1))
  have hne : Fin.cast h (Fin.castAdd (n + k * 3) 0) ≠ Fin.cast h (Fin.castAdd (n + k * 3) 1) := by
    simp [Fin.ext_iff]
  have hπ : Equiv.Perm.sign π = (-1) ^ m := by
    have he : (Equiv.refl (Fin m)).prodCongr (Equiv.swap (0 : Fin 3) 1) =
        Equiv.prodCongrRight fun _ : Fin m => Equiv.swap (0 : Fin 3) 1 := rfl
    simp [π, Equiv.Perm.sign_permCongr, he, Equiv.Perm.sign_prodCongrRight]
  change ((A.submatrix (Equiv.swap _ _) id).submatrix id π).det = _
  rw [Matrix.det_permute', Matrix.det_permute, Equiv.Perm.sign_swap hne, hπ]
  simp [pow_succ]

/-- Value: the coordinates of the basis matrices are the standard basis vectors of `ℝ³`. -/
theorem su2Coord_su2Basis (e : Fin 3) : su2Coord (su2Basis e) = Pi.single e 1 := by
  fin_cases e <;> simp [su2Basis, su2Coord_su2Mat] <;> ext t <;> fin_cases t <;> simp

/-- Value: the basis matrices are the quaternion units: they square to `-1`, and the product of
the first two is the third. -/
theorem su2Basis_mul :
    su2Basis 0 * su2Basis 0 = -1 ∧ su2Basis 1 * su2Basis 1 = -1 ∧ su2Basis 2 * su2Basis 2 = -1 ∧
      su2Basis 0 * su2Basis 1 = su2Basis 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Basis, su2Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Property: the orbit directions are principal crossed homomorphisms, in particular tangent
vectors at `ρ`. -/
theorem orbitCocycle_mem_coboundaries (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Fin 3) :
    orbitCocycle ρ e ∈ coboundaries ρ := by
  refine (mem_coboundaries_iff ρ).2 ⟨-su2Basis e, su2.neg_mem (su2Basis_mem e), ?_⟩
  funext γ
  simp only [orbitCocycle, mul_neg, neg_mul, sub_neg_eq_add]
  abel

/-- Property: the orbit directions are crossed homomorphisms. -/
theorem orbitCocycle_mem_cocycles (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Fin 3) :
    orbitCocycle ρ e ∈ cocycles ρ :=
  coboundaries_le_cocycles ρ (orbitCocycle_mem_coboundaries ρ e)

/-- Value: at the trivial representation, which conjugation fixes, the orbit directions
vanish. -/
theorem orbitCocycle_one (e : Fin 3) :
    orbitCocycle (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) e = 0 := by
  funext γ
  simp [orbitCocycle]

/-- Property: trace functions are constant on the orbits of conjugation, so their derivatives
along the orbit directions vanish. -/
theorem traceDeriv_orbitCocycle (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (δ : Γ) (e : Fin 3) :
    traceDeriv ρ δ (orbitCocycle ρ e) = 0 := by
  have h : (orbitCocycle ρ e δ * (ρ δ).1).trace = 0 := by
    rw [orbitCocycle, sub_mul, Matrix.trace_sub, mul_assoc, coe_inv_mul_self, mul_one,
      Matrix.trace_mul_comm, sub_self]
  rw [traceDeriv, h, Complex.zero_re]

/-- Property: the derivative of a trace function is additive in the tangent vector. -/
theorem traceDeriv_add (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (δ : Γ)
    (f g : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    traceDeriv ρ δ (f + g) = traceDeriv ρ δ f + traceDeriv ρ δ g := by
  simp [traceDeriv, add_mul]

/-- Property: `traceDeriv` is a derivative.  A representation `ρ` of a free group and a crossed
homomorphism `f` for `ρ` have a curve of representations `ρ_t` through `ρ_0 = ρ` with velocity
`f`; along this curve the trace function of every element `w` has the derivative
`traceDeriv ρ w f` at `t = 0`. -/
theorem hasDerivAt_trace_deform {ι : Type*} (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)
    {f : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) (w : FreeGroup ι) :
    deform ρ f 0 = ρ ∧
      (∀ i j, HasDerivAt (fun t => (deform ρ f t w).1 i j) ((f w * (ρ w).1) i j) 0) ∧
      HasDerivAt (fun t => RepSpace.trace w (RepSpace.mk (deform ρ f t))) (traceDeriv ρ w f) 0 :=
  ⟨deform_zero ρ f, hasDerivAt_deform hf w, hasDerivAt_re_trace_deform hf w⟩

/-- Property: the orbit directions are the velocities of the conjugates of `ρ`.  For every curve
`g` in `SU(2)` through `g 0 = 1` with velocity `su2Basis e` there, the entries of
`g t * ρ γ * (g t)⁻¹` have the entries of `orbitCocycle ρ e γ * ρ γ` as derivatives at `t = 0`:
the curve of conjugate representations `t ↦ g t * ρ * (g t)⁻¹` has the velocity
`orbitCocycle ρ e`, in the sense in which `hasDerivAt_trace_deform` reads crossed homomorphisms
as velocities. -/
theorem hasDerivAt_conj_orbitCocycle (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Fin 3)
    (γ : Γ) {g : ℝ → specialUnitaryGroup (Fin 2) ℂ} (h0 : g 0 = 1)
    (hg : ∀ i j, HasDerivAt (fun t => (g t).1 i j) (su2Basis e i j) 0) (i j : Fin 2) :
    HasDerivAt (fun t => (g t * ρ γ * (g t)⁻¹).1 i j) ((orbitCocycle ρ e γ * (ρ γ).1) i j) 0 := by
  have hc : ∀ i j, HasDerivAt (fun _ : ℝ => (ρ γ).1 i j) ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 :=
    fun i j => hasDerivAt_const (0 : ℝ) ((ρ γ).1 i j)
  have h1 := hasDerivAt_mul_apply (g := g) (h := fun _ => ρ γ) hg hc
  have h2 := hasDerivAt_mul_apply (g := fun t => g t * ρ γ) (h := fun t => (g t)⁻¹) h1
    (hasDerivAt_inv_apply hg) i j
  have hs : star (su2Basis e) = -su2Basis e := (su2Basis_mem e).1
  have key : (su2Basis e * (ρ γ).1 + (g 0).1 * 0) * ((g 0)⁻¹).1 +
      (g 0 * ρ γ).1 * star (su2Basis e) = orbitCocycle ρ e γ * (ρ γ).1 := by
    rw [h0, hs, orbitCocycle, mul_zero, add_zero, inv_one, one_mul, OneMemClass.coe_one, mul_one,
      mul_neg, sub_mul, mul_assoc _ _ (ρ γ).1, coe_inv_mul_self, mul_one, sub_eq_add_neg]
  exact h2.congr_deriv (by rw [key])

/-- Example: a curve as in `hasDerivAt_conj_orbitCocycle` exists for each basis matrix. -/
theorem exists_curve_su2Basis (e : Fin 3) :
    ∃ g : ℝ → specialUnitaryGroup (Fin 2) ℂ, g 0 = 1 ∧
      ∀ i j, HasDerivAt (fun t => (g t).1 i j) (su2Basis e i j) 0 := by
  refine ⟨su2Curve (Pi.single e 1), su2Curve_zero _, fun i j => ?_⟩
  have h := hasDerivAt_su2Curve (Pi.single e 1) i j
  have hm := su2Mat_su2Coord (su2Basis_mem e)
  rw [su2Coord_su2Basis] at hm
  rwa [hm] at h

omit [Group F] in
/-- Value: the coordinates of a crossed homomorphism are the coordinates of its values on the
given elements, element by element. -/
theorem cocycleCoord_apply {m : ℕ} (c : Fin m → F) (f : F → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin m) (t : Fin 3) :
    cocycleCoord c f (finProdFinEquiv (i, t)) = su2Coord (f (c i)) t := by
  simp [cocycleCoord]

/-- Value: the frame begins with the three orbit directions. -/
theorem presentationFrame_orbit {n k : ℕ} (σ : F →* specialUnitaryGroup (Fin 2) ℂ)
    (f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ)
    (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ) (e : Fin 3) :
    presentationFrame σ f ν (Fin.castAdd (n + k * 3) e) = orbitCocycle σ e := by
  simp [presentationFrame]

/-- Value: the frame continues with the tangent vectors. -/
theorem presentationFrame_tangent {n k : ℕ} (σ : F →* specialUnitaryGroup (Fin 2) ℂ)
    (f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ)
    (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    presentationFrame σ f ν (Fin.natAdd 3 (Fin.castAdd (k * 3) j)) = f j := by
  simp [presentationFrame]

/-- Value: the frame ends with the normal vectors, relator by relator. -/
theorem presentationFrame_normal {n k : ℕ} (σ : F →* specialUnitaryGroup (Fin 2) ℂ)
    (f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ)
    (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin k) (e : Fin 3) :
    presentationFrame σ f ν (Fin.natAdd 3 (Fin.natAdd n (finProdFinEquiv (i, e)))) = ν i e := by
  rw [presentationFrame, Fin.append_right, Fin.append_right, Equiv.symm_apply_apply]

/-! ### Positive trace frames -/

/-- Property: a positive trace frame exists only in the expected dimension: `n + 3 + 3 k = 3 m`
for `m` generators, `k` relators and `n` trace functions. -/
theorem IsPositiveTraceFrame.dim_eq {m k n : ℕ} {c : Fin m → F} {r : Fin k → F} {p : F →* Γ}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {γ : Fin n → Γ}
    (h : IsPositiveTraceFrame c r p ρ γ) : 3 + (n + k * 3) = m * 3 := by
  obtain ⟨h, -⟩ := h
  exact h

/-- Non-example: conjugation fixes the trivial representation, the orbit directions vanish
there, and no trace functions form a positive frame at it. -/
theorem not_isPositiveTraceFrame_one {m k n : ℕ} (c : Fin m → F) (r : Fin k → F) (p : F →* Γ)
    (γ : Fin n → Γ) :
    ¬ IsPositiveTraceFrame c r p (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) γ := by
  rintro ⟨h, f, ν, -, -, -, hdet, -⟩
  have hm : 0 < m * 3 := by omega
  have h0 : Fin.cast h.symm ⟨0, hm⟩ = Fin.castAdd (n + k * 3) (0 : Fin 3) := Fin.ext rfl
  have horb : orbitCocycle ((1 : Γ →* specialUnitaryGroup (Fin 2) ℂ).comp p) 0 = 0 := by
    funext g
    simp [orbitCocycle]
  rw [Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm⟩] at hdet
  · exact lt_irrefl _ hdet
  · intro s
    rw [Matrix.of_apply, h0, presentationFrame_orbit, horb]
    simp [cocycleCoord, su2Coord_zero]

/-- Real example, the frames: for the free group on `a`, `b`, presented without relators, the
trace functions of `b`, `a`, `a b`, in this order, form a positively oriented system of
coordinates at every irreducible representation. -/
theorem isPositiveTraceFrame_freeGroup_two
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus (FreeGroup (Fin 2))) :
    IsPositiveTraceFrame (⇑(FreeGroupBasis.ofFreeGroup (Fin 2)))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) ρ
      ![FreeGroup.of 1, FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1] := by
  have hne := (mk_mem_irreducibleLocus_freeGroup_two_iff ρ).1 hρ
  obtain ⟨f, hf, hneg, hpos⟩ := exists_cocycles_det_trace ρ hne
  refine ⟨rfl, f, fun i => i.elim0, hf, fun i => i.elim0, fun i => i.elim0, ?_, hpos⟩
  have h := det_append_frame_freeGroup_two ρ hne hf rfl (fun i => i.elim0)
  have hlt : 0 < -(Matrix.of fun i j : Fin 3 => (Matrix.trace
      (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i) *
        (ρ (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i)).1)).re).det := by
    linarith
  rw [← h] at hlt
  exact hlt

/-- Non-example, the frames: the trace functions of `a`, `b`, `a b`, in this order, never form a
positively oriented system of coordinates at an irreducible representation of the free group on
`a`, `b`. -/
theorem not_isPositiveTraceFrame_freeGroup_two
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus (FreeGroup (Fin 2))) :
    ¬ IsPositiveTraceFrame (⇑(FreeGroupBasis.ofFreeGroup (Fin 2)))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) ρ
      ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] := by
  have hne := (mk_mem_irreducibleLocus_freeGroup_two_iff ρ).1 hρ
  rintro ⟨h, f, ν, hf, -, -, hdet1, hdet2⟩
  have hframe := det_append_frame_freeGroup_two ρ hne hf h ν
  have h1 : 0 < -(Matrix.of fun i j : Fin 3 => (Matrix.trace
      (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i) *
        (ρ (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i)).1)).re).det := by
    rw [← hframe]
    exact hdet1
  have h2 : 0 < (Matrix.of fun i j : Fin 3 => (Matrix.trace
      (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i) *
        (ρ (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i)).1)).re).det :=
    hdet2
  linarith

/-- Non-example, the frames: a presentation of the free group on `a`, `b` with a superfluous
relator, the trivial word, has no positive trace frame of three trace functions: the relator
would need three normal directions, which the dimension count `3 + 3 + 3 ≠ 6` forbids. -/
theorem not_isPositiveTraceFrame_trivial_relator
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin 3 → FreeGroup (Fin 2)) :
    ¬ IsPositiveTraceFrame (⇑(FreeGroupBasis.ofFreeGroup (Fin 2)))
      (fun _ : Fin 1 => (1 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) ρ γ := by
  intro h
  have := IsPositiveTraceFrame.dim_eq h
  omega

/-- Property, the direction of the relator: for a presentation with one relator `w`, if the
trace functions of `γ` form a positively oriented system of coordinates at `ρ`, then for the
presentation with the inverse relator `w⁻¹` the trace functions of `γ`, with two of them
exchanged, do: the three normal vectors change sign, and with them one tangent vector. -/
theorem IsPositiveTraceFrame.inv_relator {m n : ℕ} {c : Fin m → F} {w : F} {p : F →* Γ}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {γ : Fin n → Γ} (hw : p w = 1) {i j : Fin n}
    (hij : i ≠ j) (h : IsPositiveTraceFrame c (fun _ : Fin 1 => w) p ρ γ) :
    IsPositiveTraceFrame c (fun _ : Fin 1 => w⁻¹) p ρ (γ ∘ Equiv.swap i j) := by
  obtain ⟨hdim, f, ν, hf, hν, hνr, hdet1, hdet2⟩ := h
  refine ⟨hdim, fun b => if b = i then -f b else f b, fun a e => -ν a e, fun b => ?_,
    fun a e => (cocycles (ρ.comp p)).neg_mem (hν a e), fun a e a' => ?_, ?_, ?_⟩
  · show (if b = i then -f b else f b) ∈ cocycles ρ
    by_cases hb : b = i
    · rw [if_pos hb]
      exact (cocycles ρ).neg_mem (hf b)
    · rw [if_neg hb]
      exact hf b
  · show -ν a e w⁻¹ = _
    rw [if_pos (Subsingleton.elim a a'), cocycle_inv (ρ.comp p) (hν a e).2 w, neg_neg]
    have h1 : (ρ.comp p) w⁻¹ = 1 := by
      rw [MonoidHom.comp_apply, map_inv, hw, inv_one, map_one]
    have h2 := hνr a e a
    rw [if_pos rfl] at h2
    rw [h1, h2]
    simp
  · have hM : (Matrix.of fun q s : Fin (m * 3) =>
        cocycleCoord c (presentationFrame (ρ.comp p)
          (fun b => (if b = i then -f b else f b) ∘ p) (fun a e => -ν a e)
          (Fin.cast hdim.symm q)) s) =
        Matrix.of fun q s : Fin (m * 3) =>
          Fin.append (fun _ : Fin 3 => (1 : ℝ))
            (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
              fun _ : Fin (1 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) *
          (Matrix.of fun q s : Fin (m * 3) =>
            cocycleCoord c (presentationFrame (ρ.comp p) (fun b => f b ∘ p) ν
              (Fin.cast hdim.symm q)) s) q s := by
      ext q s
      have hfun : (fun b => (if b = i then -f b else f b) ∘ p) =
          fun b => if b = i then -(f b ∘ p) else f b ∘ p := by
        funext b
        by_cases hb : b = i
        · simp [hb]
          rfl
        · simp [hb]
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, hfun, presentationFrame_neg]
      by_cases hq : Fin.append (fun _ : Fin 3 => (1 : ℝ))
          (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
            fun _ : Fin (1 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) = 1
      · rw [if_pos hq, hq]
        exact (one_mul _).symm
      · have hq' : Fin.append (fun _ : Fin 3 => (1 : ℝ))
            (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
              fun _ : Fin (1 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) = -1 := by
          revert hq
          generalize Fin.cast hdim.symm q = q'
          induction q' using Fin.addCases with
          | left e => simp
          | right q'' =>
            induction q'' using Fin.addCases with
            | left b =>
              by_cases hb : b = i
              · simp [hb]
              · simp [hb]
            | right t => simp
        rw [if_neg hq, hq', cocycleCoord_neg]
        simp
    have hprod : ∏ q : Fin (m * 3), Fin.append (fun _ : Fin 3 => (1 : ℝ))
        (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
          fun _ : Fin (1 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) = 1 := by
      refine (Fintype.prod_equiv (finCongr hdim.symm) _ (Fin.append (fun _ : Fin 3 => (1 : ℝ))
        (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
          fun _ : Fin (1 * 3) => (-1 : ℝ))) (fun q => rfl)).trans ?_
      rw [Fin.prod_univ_add, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul,
        Finset.prod_ite_eq', Finset.mem_univ, if_true, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    rw [hM, Matrix.det_mul_column, hprod, one_mul]
    exact hdet1
  · have hM : (Matrix.of fun a b : Fin n =>
        traceDeriv ρ ((γ ∘ Equiv.swap i j) a) (if b = i then -f b else f b)) =
        Matrix.of fun a b : Fin n => (if b = i then (-1 : ℝ) else 1) *
          ((Matrix.of fun a b : Fin n => traceDeriv ρ (γ a) (f b)).submatrix
            (Equiv.swap i j) id) a b := by
      ext a b
      by_cases hb : b = i
      · simp [hb, traceDeriv_neg]
      · simp [hb]
    rw [hM, Matrix.det_mul_row, Matrix.det_permute, Equiv.Perm.sign_swap hij,
      Finset.prod_ite_eq' Finset.univ i (fun _ => (-1 : ℝ))]
    simp only [Finset.mem_univ, if_true, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, neg_neg]
    exact hdet2

/-- Property: every vector of a frame is a crossed homomorphism, as soon as its tangent and
normal vectors are. -/
theorem presentationFrame_mem_cocycles {n k : ℕ} (σ : F →* specialUnitaryGroup (Fin 2) ℂ)
    {f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ}
    {ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles σ)
    (hν : ∀ i e, ν i e ∈ cocycles σ) (q : Fin (3 + (n + k * 3))) :
    presentationFrame σ f ν q ∈ cocycles σ := by
  induction q using Fin.addCases with
  | left e =>
    rw [presentationFrame_orbit]
    exact orbitCocycle_mem_cocycles σ e
  | right q =>
    induction q using Fin.addCases with
    | left j =>
      rw [presentationFrame_tangent]
      exact hf j
    | right t =>
      obtain ⟨⟨i, e⟩, rfl⟩ := finProdFinEquiv.surjective t
      rw [presentationFrame_normal]
      exact hν i e

/-- Property, independence of the free basis: replace one generator `c j` by `c j * c i`,
`i ≠ j` (a transvection of the basis).  A crossed homomorphism `f` has
`f (c j * c i) = f (c j) + ρ (c j) * f (c i) * (ρ (c j))⁻¹`, so the frame determinant is the same
in the two families, and the same trace functions form positively oriented systems of
coordinates for the two presentations. -/
theorem IsPositiveTraceFrame.transvection_iff {m k n : ℕ} {c c' : Fin m → F} {r : Fin k → F}
    {p : F →* Γ} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {γ : Fin n → Γ} {i j : Fin m}
    (hij : i ≠ j) (hj : c' j = c j * c i) (hk : ∀ l, l ≠ j → c' l = c l) :
    IsPositiveTraceFrame c' r p ρ γ ↔ IsPositiveTraceFrame c r p ρ γ := by
  have key : ∀ (h : 3 + (n + k * 3) = m * 3) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ)
      (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, f b ∈ cocycles ρ) →
      (∀ a e, ν a e ∈ cocycles (ρ.comp p)) →
      (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c'
        (presentationFrame (ρ.comp p) (fun b => f b ∘ p) ν (Fin.cast h.symm q)) s).det =
      (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c
        (presentationFrame (ρ.comp p) (fun b => f b ∘ p) ν (Fin.cast h.symm q)) s).det :=
    fun h f ν hf hν => det_cocycleCoord_transvection (ρ.comp p) hij hj hk _ fun q =>
      presentationFrame_mem_cocycles _
        (fun b => ⟨fun x => (hf b).1 (p x), fun x y => by
          simp only [map_mul, MonoidHom.comp_apply]
          exact (hf b).2 (p x) (p y)⟩) hν _
  constructor
  · rintro ⟨h, f, ν, hf, hν, hνr, hdet1, hdet2⟩
    rw [key h f ν hf hν] at hdet1
    exact ⟨h, f, ν, hf, hν, hνr, hdet1, hdet2⟩
  · rintro ⟨h, f, ν, hf, hν, hνr, hdet1, hdet2⟩
    rw [← key h f ν hf hν] at hdet1
    exact ⟨h, f, ν, hf, hν, hνr, hdet1, hdet2⟩

/-- Property, the order of the generators: for a presentation without relators, if the trace
functions of `γ` form a positively oriented system of coordinates at `ρ` when two generators are
exchanged, then for the generators in their original order the trace functions of `γ`, with two
of them exchanged, do: exchanging two factors of `SU(2)ᵐ` reverses the product orientation. -/
theorem IsPositiveTraceFrame.of_comp_swap {m n : ℕ} {c : Fin m → F} {p : F →* Γ}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {γ : Fin n → Γ} {a b : Fin m} (hab : a ≠ b)
    {i j : Fin n} (hij : i ≠ j)
    (h : IsPositiveTraceFrame (c ∘ Equiv.swap a b) (fun l : Fin 0 => (l.elim0 : F)) p ρ γ) :
    IsPositiveTraceFrame c (fun l : Fin 0 => (l.elim0 : F)) p ρ (γ ∘ Equiv.swap i j) := by
  obtain ⟨hdim, f, ν, hf, hν, hνr, hdet1, hdet2⟩ := h
  refine ⟨hdim, fun b => if b = i then -f b else f b, fun a e => -ν a e, fun b => ?_,
    fun a e => (cocycles (ρ.comp p)).neg_mem (hν a e), fun a => a.elim0, ?_, ?_⟩
  · show (if b = i then -f b else f b) ∈ cocycles ρ
    by_cases hb : b = i
    · rw [if_pos hb]
      exact (cocycles ρ).neg_mem (hf b)
    · rw [if_neg hb]
      exact hf b
  · have hswap : (Matrix.of fun q s : Fin (m * 3) => cocycleCoord (c ∘ Equiv.swap a b)
          (presentationFrame (ρ.comp p) (fun b => f b ∘ p) ν (Fin.cast hdim.symm q)) s).det =
        -(Matrix.of fun q s : Fin (m * 3) => cocycleCoord c
          (presentationFrame (ρ.comp p) (fun b => f b ∘ p) ν (Fin.cast hdim.symm q)) s).det :=
      det_cocycleCoord_comp_swap c hab _
    rw [hswap] at hdet1
    have hM : (Matrix.of fun q s : Fin (m * 3) =>
        cocycleCoord c (presentationFrame (ρ.comp p)
          (fun b => (if b = i then -f b else f b) ∘ p) (fun a e => -ν a e)
          (Fin.cast hdim.symm q)) s) =
        Matrix.of fun q s : Fin (m * 3) =>
          Fin.append (fun _ : Fin 3 => (1 : ℝ))
            (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
              fun _ : Fin (0 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) *
          (Matrix.of fun q s : Fin (m * 3) =>
            cocycleCoord c (presentationFrame (ρ.comp p) (fun b => f b ∘ p) ν
              (Fin.cast hdim.symm q)) s) q s := by
      ext q s
      have hfun : (fun b => (if b = i then -f b else f b) ∘ p) =
          fun b => if b = i then -(f b ∘ p) else f b ∘ p := by
        funext b
        by_cases hb : b = i
        · simp [hb]
          rfl
        · simp [hb]
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, hfun, presentationFrame_neg]
      by_cases hq : Fin.append (fun _ : Fin 3 => (1 : ℝ))
          (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
            fun _ : Fin (0 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) = 1
      · rw [if_pos hq, hq]
        exact (one_mul _).symm
      · have hq' : Fin.append (fun _ : Fin 3 => (1 : ℝ))
            (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
              fun _ : Fin (0 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) = -1 := by
          revert hq
          generalize Fin.cast hdim.symm q = q'
          induction q' using Fin.addCases with
          | left e => simp
          | right q'' =>
            induction q'' using Fin.addCases with
            | left b =>
              rw [Fin.append_right, Fin.append_left]
              by_cases hb : b = i
              · simp [hb]
              · simp [hb]
            | right t => exact (Fin.cast (Nat.zero_mul 3) t).elim0
        rw [if_neg hq, hq', cocycleCoord_neg]
        simp
    have hprod : ∏ q : Fin (m * 3), Fin.append (fun _ : Fin 3 => (1 : ℝ))
        (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
          fun _ : Fin (0 * 3) => (-1 : ℝ)) (Fin.cast hdim.symm q) = -1 := by
      refine (Fintype.prod_equiv (finCongr hdim.symm) _ (Fin.append (fun _ : Fin 3 => (1 : ℝ))
        (Fin.append (fun b : Fin n => if b = i then (-1 : ℝ) else 1)
          fun _ : Fin (0 * 3) => (-1 : ℝ))) (fun q => rfl)).trans ?_
      rw [Fin.prod_univ_add, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul,
        Finset.prod_ite_eq', Finset.mem_univ, if_true, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    rw [hM, Matrix.det_mul_column, hprod]
    linarith
  · have hM : (Matrix.of fun a b : Fin n =>
        traceDeriv ρ ((γ ∘ Equiv.swap i j) a) (if b = i then -f b else f b)) =
        Matrix.of fun a b : Fin n => (if b = i then (-1 : ℝ) else 1) *
          ((Matrix.of fun a b : Fin n => traceDeriv ρ (γ a) (f b)).submatrix
            (Equiv.swap i j) id) a b := by
      ext a b
      by_cases hb : b = i
      · simp [hb, traceDeriv_neg]
      · simp [hb]
    rw [hM, Matrix.det_mul_row, Matrix.det_permute, Equiv.Perm.sign_swap hij,
      Finset.prod_ite_eq' Finset.univ i (fun _ => (-1 : ℝ))]
    simp only [Finset.mem_univ, if_true, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, neg_neg]
    exact hdet2

/-! ### The orientation induced by a presentation -/

section Induced

variable {m k n : ℕ} [HasTraceCharts Γ n] {c : FreeGroupBasis (Fin m) F} {r : Fin k → F}
  {p : F →* Γ} {o o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}

/-- Property: a presentation orientation requires that the group is presented: the map from the
free group is surjective. -/
theorem IsPresentationOrientation.surjective (h : IsPresentationOrientation c r p o) :
    Function.Surjective p :=
  h.1

/-- Property: a presentation orientation requires that the group is presented: the kernel of the
map from the free group is normally generated by the relators. -/
theorem IsPresentationOrientation.ker_eq (h : IsPresentationOrientation c r p o) :
    p.ker = Subgroup.normalClosure (Set.range r) :=
  h.2.1

/-- Property: a presentation that induces an orientation is regular at every class of
irreducible representations, of the expected dimension: some `n` trace functions form a
positively oriented system of coordinates there. -/
theorem IsPresentationOrientation.exists_isPositiveTraceFrame
    (h : IsPresentationOrientation c r p o) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    ∃ γ : Fin n → Γ, IsPositiveTraceFrame c r p ρ γ :=
  (h.2.2 ρ hρ).1

/-- Property: for the orientation induced by a presentation, trace functions that form a
positively oriented system of coordinates at a class define a map to `ℝⁿ` which preserves
orientation there. -/
theorem IsPresentationOrientation.preservesAt (h : IsPresentationOrientation c r p o)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    {γ : Fin n → Γ} (hγ : IsPositiveTraceFrame c r p ρ γ) :
    o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩ :=
  (h.2.2 ρ hρ).2 γ hγ

/-- Property, the dimension: a presentation with `m` generators and `k` relators of a group with
an irreducible representation induces an orientation only in dimension `n = 3 m - 3 k - 3`. -/
theorem IsPresentationOrientation.dim_eq (h : IsPresentationOrientation c r p o)
    (hne : (irreducibleLocus Γ).Nonempty) : n + 3 + 3 * k = 3 * m := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨γ, hγ⟩ := IsPresentationOrientation.exists_isPositiveTraceFrame h ρ hx
  have := IsPositiveTraceFrame.dim_eq hγ
  omega

/-- Property, uniqueness: a presentation induces at most one orientation. -/
theorem IsPresentationOrientation.eq (h : IsPresentationOrientation c r p o)
    (h' : IsPresentationOrientation c r p o') : o = o' := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨γ, hγ⟩ := IsPresentationOrientation.exists_isPositiveTraceFrame h ρ hx
  obtain ⟨A, hA, h1⟩ := IsPresentationOrientation.preservesAt h hx hγ
  obtain ⟨A', hA', h2⟩ := IsPresentationOrientation.preservesAt h' hx hγ
  have hAA : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA
  exact (_root_.Orientation.map _ A).injective
    ((_root_.Orientation.reindex ℝ _ _).injective (h1.trans h2.symm))

/-- Property: the reversed orientation is not induced by the presentation, as soon as the group
has an irreducible representation. -/
theorem IsPresentationOrientation.not_neg (h : IsPresentationOrientation c r p o)
    (hne : (irreducibleLocus Γ).Nonempty) : ¬ IsPresentationOrientation c r p (-o) := by
  intro h'
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨γ, hγ⟩ := IsPresentationOrientation.exists_isPositiveTraceFrame h ρ hx
  have h1 := IsPresentationOrientation.preservesAt h hx hγ
  have h2 := IsPresentationOrientation.preservesAt h' hx hγ
  rw [← Manifold.Orientation.neg_neg (Manifold.Orientation.euclidean n),
    Manifold.Orientation.preservesAt_neg_neg_iff] at h2
  exact h1.not_neg h2

/-- Property, the direction of the relator: if a presentation with one relator `w` induces the
orientation `o` of an irreducible locus of dimension at least two, the presentation with the
same generators and the inverse relator `w⁻¹` induces the reverse orientation `-o`. -/
theorem IsPresentationOrientation.neg_of_inv_relator (hn : 2 ≤ n) {w : F}
    (h : IsPresentationOrientation c (fun _ : Fin 1 => w) p o) :
    IsPresentationOrientation c (fun _ : Fin 1 => w⁻¹) p (-o) := by
  have hw : p w = 1 := by
    have h1 : w ∈ p.ker := by
      rw [h.2.1]
      exact Subgroup.subset_normalClosure ⟨0, rfl⟩
    exact MonoidHom.mem_ker.1 h1
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  refine ⟨h.1, ?_, fun ρ hρ => ⟨?_, fun γ hγ => ?_⟩⟩
  · rw [h.2.1, Set.range_const, Set.range_const, normalClosure_singleton_inv]
  · obtain ⟨γ, hγ⟩ := (h.2.2 ρ hρ).1
    exact ⟨γ ∘ Equiv.swap i j, IsPositiveTraceFrame.inv_relator hw hij hγ⟩
  · have hγ' : IsPositiveTraceFrame c (fun _ : Fin 1 => w) p ρ (γ ∘ Equiv.swap i j) := by
      have h1 := IsPositiveTraceFrame.inv_relator (w := w⁻¹) (by rw [map_inv, hw, inv_one]) hij hγ
      rwa [inv_inv] at h1
    have h1 := (h.2.2 ρ hρ).2 _ hγ'
    have hcomp : traceCoord γ = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ∘
        traceCoord (γ ∘ Equiv.swap i j) := by
      funext x
      ext k
      simp [traceCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    have h2 := (euclidean_preservesAt_neg_swap hij _).comp h1
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap i j)).differentiable.differentiableAt.mdifferentiableAt
      ((TraceChartsSanity.contMDiff_traceCoord _).mdifferentiableAt (by simp))
    rw [← hcomp] at h2
    have h3 := (Manifold.Orientation.preservesAt_neg_neg_iff).2 h2
    rwa [Manifold.Orientation.neg_neg] at h3

/-- Degenerate case: when the group has no irreducible representation the irreducible locus is
the empty manifold, and the predicate only says that the group is presented. -/
theorem isPresentationOrientation_iff_of_isEmpty [IsEmpty (irreducibleLocus Γ)]
    (c : FreeGroupBasis (Fin m) F) (r : Fin k → F) (p : F →* Γ)
    (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)) :
    IsPresentationOrientation c r p o ↔
      Function.Surjective p ∧ p.ker = Subgroup.normalClosure (Set.range r) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ hρ =>
    (IsEmpty.false (⟨_, hρ⟩ : irreducibleLocus Γ)).elim⟩⟩

/-- Non-example: the free group on `a`, `b` without relators does not present the trivial group,
and induces no orientation of its (empty) irreducible locus: the relators must generate the
kernel of the map onto the group. -/
theorem not_isPresentationOrientation_of_not_presented {n : ℕ} [HasTraceCharts PUnit.{1} n]
    (o : Manifold.Orientation (𝓡 n) (irreducibleLocus PUnit.{1})) :
    ¬ IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (1 : FreeGroup (Fin 2) →* PUnit.{1}) o := by
  intro h
  have h1 : (FreeGroup.of 0 : FreeGroup (Fin 2)) ∈ (1 : FreeGroup (Fin 2) →* PUnit.{1}).ker :=
    MonoidHom.mem_ker.2 rfl
  rw [IsPresentationOrientation.ker_eq h, Set.range_eq_empty, Subgroup.normalClosure_empty,
    Subgroup.mem_bot] at h1
  exact FreeGroup.of_ne_one 0 h1

/-- Property, the order of the generators: if a presentation without relators, with two of its
generators exchanged, induces the orientation `o` of an irreducible locus of dimension at least
two, the presentation with the generators in their original order induces the reverse
orientation `-o`. -/
theorem IsPresentationOrientation.neg_of_reindex_swap (hn : 2 ≤ n) {a b : Fin m} (hab : a ≠ b)
    (h : IsPresentationOrientation (c.reindex (Equiv.swap a b))
      (fun l : Fin 0 => (l.elim0 : F)) p o) :
    IsPresentationOrientation c (fun l : Fin 0 => (l.elim0 : F)) p (-o) := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hc : ⇑(c.reindex (Equiv.swap a b)) = ⇑c ∘ Equiv.swap a b :=
    funext fun l => by simp [FreeGroupBasis.reindex_apply]
  have hcc : (⇑c ∘ Equiv.swap a b) ∘ Equiv.swap a b = ⇑c := by
    funext l
    simp
  refine ⟨h.1, h.2.1, fun ρ hρ => ⟨?_, fun γ hγ => ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := (h.2.2 ρ hρ).1
    rw [hc] at hγ
    exact ⟨γ ∘ Equiv.swap i j, IsPositiveTraceFrame.of_comp_swap hab hij hγ⟩
  · have hγ' : IsPositiveTraceFrame (⇑(c.reindex (Equiv.swap a b)))
        (fun l : Fin 0 => (l.elim0 : F)) p ρ (γ ∘ Equiv.swap i j) := by
      rw [hc]
      refine IsPositiveTraceFrame.of_comp_swap (c := ⇑c ∘ Equiv.swap a b) hab hij ?_
      rw [hcc]
      exact hγ
    have h1 := (h.2.2 ρ hρ).2 _ hγ'
    have hcomp : traceCoord γ = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ∘
        traceCoord (γ ∘ Equiv.swap i j) := by
      funext x
      ext k
      simp [traceCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    have h2 := (euclidean_preservesAt_neg_swap hij _).comp h1
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap i j)).differentiable.differentiableAt.mdifferentiableAt
      ((TraceChartsSanity.contMDiff_traceCoord _).mdifferentiableAt (by simp))
    rw [← hcomp] at h2
    have h3 := (Manifold.Orientation.preservesAt_neg_neg_iff).2 h2
    rwa [Manifold.Orientation.neg_neg] at h3

/-- Property, the order of the generators: for an irreducible locus of dimension at least two, a
free basis with two of its elements exchanged induces the orientation `o` exactly when the free
basis itself induces the reverse orientation `-o`. -/
theorem isPresentationOrientation_reindex_swap_iff (hn : 2 ≤ n) {a b : Fin m} (hab : a ≠ b) :
    IsPresentationOrientation (c.reindex (Equiv.swap a b)) (fun l : Fin 0 => (l.elim0 : F)) p o ↔
      IsPresentationOrientation c (fun l : Fin 0 => (l.elim0 : F)) p (-o) := by
  refine ⟨IsPresentationOrientation.neg_of_reindex_swap hn hab, fun h => ?_⟩
  have hcc : (c.reindex (Equiv.swap a b)).reindex (Equiv.swap a b) = c :=
    DFunLike.ext _ _ fun l => by simp [FreeGroupBasis.reindex_apply]
  rw [← hcc] at h
  have h1 := IsPresentationOrientation.neg_of_reindex_swap hn hab h
  rwa [Manifold.Orientation.neg_neg] at h1

/-- Property, independence of the free basis: a presentation and the presentation with the same
relators whose free basis is changed by a transvection (one generator `c j` replaced by
`c j * c i`, `i ≠ j`) induce the same orientation. -/
theorem IsPresentationOrientation.transvection_iff {c' : FreeGroupBasis (Fin m) F} {i j : Fin m}
    (hij : i ≠ j) (hj : c' j = c j * c i) (hk : ∀ l, l ≠ j → c' l = c l) :
    IsPresentationOrientation c' r p o ↔ IsPresentationOrientation c r p o := by
  simp only [IsPresentationOrientation,
    IsPositiveTraceFrame.transvection_iff (c := ⇑c) (c' := ⇑c') hij hj hk]

end Induced

/-- Property, independence of the marking under a handle twist: for a presentation of a surface
group, with free generators `c 0, …, c (2 g - 1)` and the product of commutators as relator,
multiply one element of a pair `c (2 l)`, `c (2 l + 1)` on the right by the other one.  The new
basis has the same product of commutators and induces the same orientation. -/
theorem isPresentationOrientation_handleTwist_iff {g n : ℕ} [HasTraceCharts Γ n]
    {c c' : FreeGroupBasis (Fin (2 * g)) F} {i j : Fin (2 * g)} (hij : i ≠ j)
    (hh : (i : ℕ) / 2 = (j : ℕ) / 2) (hj : c' j = c j * c i) (hk : ∀ l, l ≠ j → c' l = c l)
    (p : F →* Γ) (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)) :
    IsPresentationOrientation c' (fun _ : Fin 1 => commutatorWord c') p o ↔
      IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p o := by
  rw [commutatorWord_handleTwist hij hh hj hk]
  exact IsPresentationOrientation.transvection_iff hij hj hk

/-! ### The real example: the free group on two generators -/

section FreeGroupTwo

attribute [local instance] TraceChartsSanity.hasTraceCharts_freeGroup_two

/-- The words `a`, `b`, `a b` of the free group on `a`, `b`. -/
abbrev abWords : Fin 3 → FreeGroup (Fin 2) :=
  ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]

/-- Real example, the value: an orientation of the irreducible locus of the free group on `a`,
`b` is induced by the presentation without relators exactly when the chart
`(tr a, tr b, tr a b)` reverses orientation. -/
theorem isPresentationOrientation_freeGroup_two_iff
    (o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))) :
    IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
        (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o ↔
      o.Reverses (Manifold.Orientation.euclidean 3)
        (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) := by
  have hback : ∀ {o' : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))},
      o'.Reverses (Manifold.Orientation.euclidean 3)
      (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) →
      IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o' := by
    intro o ho
    refine ⟨Function.surjective_id, ?_, fun ρ hρ =>
      ⟨⟨_, isPositiveTraceFrame_freeGroup_two ρ hρ⟩, fun γ hγ => ?_⟩⟩
    · rw [Set.range_eq_empty, Subgroup.normalClosure_empty]
      exact MonoidHom.ker_id
    · obtain ⟨h, f, ν, hf, -, -, hdet1, hdet2⟩ := hγ
      have hne := (mk_mem_irreducibleLocus_freeGroup_two_iff ρ).1 hρ
      have hframe := det_append_frame_freeGroup_two ρ hne hf h ν
      exact preservesAt_traceCoord_of_reverses_freeGroup_two ho hρ hf
        (neg_pos.1 (lt_of_lt_of_eq hdet1 hframe)) hdet2
  refine ⟨fun h => ?_, hback⟩
  have hφ : ContMDiff (𝓡 3) (𝓡 3) 1 (traceCoord
      ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) :=
    (TraceChartsSanity.contMDiff_traceCoord _).of_le (by simp)
  have ho' := Manifold.Orientation.preserves_comap (-(Manifold.Orientation.euclidean 3)) _ hφ
    TraceChartsSanity.bijective_mfderiv_traceCoord_freeGroup_two
  rw [IsPresentationOrientation.eq h (hback ho')]
  exact ho'

/-- Real example: the irreducible locus of the free group on two generators, a manifold of
dimension `3 · 2 - 3` that is not empty, has exactly one orientation induced by the presentation
with two generators and no relator. -/
theorem existsUnique_isPresentationOrientation_freeGroup_two :
    (irreducibleLocus (FreeGroup (Fin 2))).Nonempty ∧
    ∃! o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2))),
      IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
        (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o := by
  refine ⟨⟨RepSpace.mk (FreeGroup.lift ![diagI, rotJ]),
    (mk_mem_irreducibleLocus_freeGroup_two_iff _).2 ?_⟩, ?_⟩
  · simpa using diagI_mul_rotJ_ne_rotJ_mul_diagI
  have hφ : ContMDiff (𝓡 3) (𝓡 3) 1 (traceCoord
      ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) :=
    (TraceChartsSanity.contMDiff_traceCoord _).of_le (by simp)
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves
    (-(Manifold.Orientation.euclidean 3)) hφ
    TraceChartsSanity.bijective_mfderiv_traceCoord_freeGroup_two
  exact ⟨o, (isPresentationOrientation_freeGroup_two_iff o).2 ho, fun o' ho' =>
    IsPresentationOrientation.eq ho' ((isPresentationOrientation_freeGroup_two_iff o).2 ho)⟩

/-- Real example, a positive chart: for the orientation induced by the presentation of the free
group on `a`, `b` without relators, the chart `(tr b, tr a, tr a b)` preserves orientation. -/
theorem IsPresentationOrientation.preserves_freeGroup_two
    {o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))}
    (h : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o) :
    o.Preserves (Manifold.Orientation.euclidean 3)
      (traceCoord ![FreeGroup.of 1, FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1]) := by
  rintro ⟨x, hx⟩
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  exact IsPresentationOrientation.preservesAt h hx (isPositiveTraceFrame_freeGroup_two ρ hx)

/-- Non-example: the reverse of the orientation induced by the presentation of the free group
on two generators is not induced by it. -/
theorem not_isPresentationOrientation_neg_freeGroup_two
    {o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))}
    (h : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o) :
    ¬ IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) (-o) := by
  obtain ⟨ρ, -, -, hρ⟩ := exists_mk_quaternion_mem_irreducibleLocus
  exact IsPresentationOrientation.not_neg h ⟨_, hρ⟩

/-- Non-example: the generators `a`, `b` with the relator `a` do not present the free group on
`a`, `b`, so no orientation is induced by them. -/
theorem not_isPresentationOrientation_relator_freeGroup_two
    (o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))) :
    ¬ IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun _ : Fin 1 => (FreeGroup.of 0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2)))
      o := by
  intro h
  have h1 : (FreeGroup.of 0 : FreeGroup (Fin 2)) ∈ (MonoidHom.id (FreeGroup (Fin 2))).ker := by
    rw [IsPresentationOrientation.ker_eq h]
    exact Subgroup.subset_normalClosure ⟨0, rfl⟩
  exact FreeGroup.of_ne_one 0 h1

/-- Non-example: the generators `a`, `b` with the trivial word as a superfluous relator do
present the free group on `a`, `b`, but the relator is not independent and no orientation of the
three-dimensional irreducible locus is induced. -/
theorem not_isPresentationOrientation_trivial_relator_freeGroup_two
    (o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))) :
    ¬ IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
      (fun _ : Fin 1 => (1 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o := by
  intro h
  obtain ⟨ρ, -, -, hρ⟩ := exists_mk_quaternion_mem_irreducibleLocus
  obtain ⟨γ, hγ⟩ := IsPresentationOrientation.exists_isPositiveTraceFrame h ρ hρ
  exact not_isPositiveTraceFrame_trivial_relator ρ γ hγ

/-! ### A presentation with a relator: the free group on two generators, stabilised -/

/-- Real example with a relator, the frames: for the presentation of the free group on `a`, `b`
by the generators `a`, `b`, `c` and the relator `c`, the trace functions of `b`, `a`, `a b`, in
this order, form a positively oriented system of coordinates at every irreducible
representation, as for the presentation without relators. -/
theorem isPositiveTraceFrame_stabilised
    (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus (FreeGroup (Fin 2))) :
    IsPositiveTraceFrame (⇑(FreeGroupBasis.ofFreeGroup (Fin 3)))
      (fun _ : Fin 1 => (FreeGroup.of 2 : FreeGroup (Fin 3)))
      (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]) ρ
      ![FreeGroup.of 1, FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1] := by
  have hne := (mk_mem_irreducibleLocus_freeGroup_two_iff ρ).1 hρ
  obtain ⟨f, hf, hneg, hpos⟩ := exists_cocycles_det_trace ρ hne
  have hX : ∀ (e : Fin 3) (i : Fin 3),
      (![0, 0, su2Basis e] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) i ∈ su2 := by
    intro e i
    fin_cases i
    · exact su2.zero_mem
    · exact su2.zero_mem
    · exact su2Basis_mem e
  refine ⟨rfl, f, fun _ e => freeCocycle
    (ρ.comp (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]))
    ![0, 0, su2Basis e], hf, fun _ e => freeCocycle_mem_cocycles _ (hX e), fun a e a' => ?_, ?_,
    hpos⟩
  · rw [if_pos (Subsingleton.elim a a')]
    exact freeCocycle_of _ _ 2
  · have h := det_stabilised_frame_freeGroup_two ρ hne hf rfl (fun _ e => freeCocycle
      (ρ.comp (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]))
      ![0, 0, su2Basis e]) 1 (fun e => by rw [freeCocycle_of, one_smul]; rfl)
    have hlt : 0 < -(1 ^ 3 * (Matrix.of fun i j : Fin 3 => (Matrix.trace
        (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i) *
          (ρ (![FreeGroup.of 0, FreeGroup.of 1,
            FreeGroup.of 0 * FreeGroup.of 1] i)).1)).re).det) := by
      linarith
    rw [← h] at hlt
    exact hlt

/-- Real example with a relator, the value: the presentation of the free group on `a`, `b` with
generators `a`, `b`, `c` and the relator `c` induces an orientation of the irreducible locus
exactly when the chart `(tr a, tr b, tr a b)` reverses orientation.  This fixes the sign of the
normal directions of a relator. -/
theorem isPresentationOrientation_stabilised_iff
    (o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))) :
    IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 3))
        (fun _ : Fin 1 => (FreeGroup.of 2 : FreeGroup (Fin 3)))
        (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]) o ↔
      o.Reverses (Manifold.Orientation.euclidean 3)
        (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) := by
  have hback : ∀ {o' : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))},
      o'.Reverses (Manifold.Orientation.euclidean 3)
      (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) →
      IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 3))
      (fun _ : Fin 1 => (FreeGroup.of 2 : FreeGroup (Fin 3)))
      (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]) o' := by
    intro o ho
    refine ⟨surjective_lift_stabilised, ?_, fun ρ hρ =>
      ⟨⟨_, isPositiveTraceFrame_stabilised ρ hρ⟩, fun γ hγ => ?_⟩⟩
    · rw [Set.range_const]
      exact ker_lift_stabilised
    · obtain ⟨h, f, ν, hf, -, hνr, hdet1, hdet2⟩ := hγ
      have hne := (mk_mem_irreducibleLocus_freeGroup_two_iff ρ).1 hρ
      have hframe := det_stabilised_frame_freeGroup_two ρ hne hf h ν 1 (fun e => by
        have h1 := hνr 0 e 0
        rw [if_pos rfl] at h1
        rw [one_smul]
        exact h1)
      have hstd : (Matrix.of fun i j : Fin 3 => (Matrix.trace
          (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i) *
            (ρ (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] i)).1)).re).det
          < 0 := by
        have h2 := lt_of_lt_of_eq hdet1 hframe
        linarith
      exact preservesAt_traceCoord_of_reverses_freeGroup_two ho hρ hf hstd hdet2
  refine ⟨fun h => ?_, hback⟩
  have hφ : ContMDiff (𝓡 3) (𝓡 3) 1 (traceCoord
      ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) :=
    (TraceChartsSanity.contMDiff_traceCoord _).of_le (by simp)
  have ho' := Manifold.Orientation.preserves_comap (-(Manifold.Orientation.euclidean 3)) _ hφ
    TraceChartsSanity.bijective_mfderiv_traceCoord_freeGroup_two
  rw [IsPresentationOrientation.eq h (hback ho')]
  exact ho'

/-- Real example with a relator, the direction of the relator: the presentation of the free
group on `a`, `b` with generators `a`, `b`, `c` and the relator `c⁻¹` induces the orientation for
which the chart `(tr a, tr b, tr a b)` preserves orientation, the reverse of the one induced with
the relator `c`. -/
theorem isPresentationOrientation_stabilised_inv_iff
    (o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))) :
    IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 3))
        (fun _ : Fin 1 => (FreeGroup.of 2 : FreeGroup (Fin 3))⁻¹)
        (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]) o ↔
      o.Preserves (Manifold.Orientation.euclidean 3)
        (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) := by
  have hiff : ∀ o' : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2))),
      (-o').Reverses (Manifold.Orientation.euclidean 3) (traceCoord
        ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) ↔
      o'.Preserves (Manifold.Orientation.euclidean 3) (traceCoord
        ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) :=
    fun o' => forall_congr' fun x => Manifold.Orientation.preservesAt_neg_neg_iff
  constructor
  · intro h
    have h1 := IsPresentationOrientation.neg_of_inv_relator (by norm_num) h
    rw [inv_inv] at h1
    exact (hiff o).1 ((isPresentationOrientation_stabilised_iff (-o)).1 h1)
  · intro h
    have h1 := IsPresentationOrientation.neg_of_inv_relator (by norm_num)
      ((isPresentationOrientation_stabilised_iff (-o)).2 ((hiff o).2 h))
    rwa [Manifold.Orientation.neg_neg] at h1

/-- Non-example with a relator: the orientation induced by the generators `a`, `b`, `c` and the
relator `c` is not induced by the same generators and the relator `c⁻¹`. -/
theorem not_isPresentationOrientation_stabilised_inv
    {o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))}
    (h : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 3))
      (fun _ : Fin 1 => (FreeGroup.of 2 : FreeGroup (Fin 3)))
      (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]) o) :
    ¬ IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 3))
      (fun _ : Fin 1 => (FreeGroup.of 2 : FreeGroup (Fin 3))⁻¹)
      (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, 1]) o := by
  intro h'
  obtain ⟨ρ, -, -, hρ⟩ := exists_mk_quaternion_mem_irreducibleLocus
  have h1 := IsPresentationOrientation.neg_of_inv_relator (by norm_num) h'
  rw [inv_inv] at h1
  exact IsPresentationOrientation.not_neg h ⟨_, hρ⟩ h1

/-- Real example, the order of the generators: the free basis `b`, `a` of the free group on `a`,
`b` induces the orientation opposite to the one induced by the free basis `a`, `b`.  So the
orientation induced by a presentation depends on the free basis, here through the order of its
elements. -/
theorem isPresentationOrientation_swap_freeGroup_two_iff
    (o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))) :
    IsPresentationOrientation ((FreeGroupBasis.ofFreeGroup (Fin 2)).reindex (Equiv.swap 0 1))
        (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o ↔
      IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
        (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2)))
        (-o) := by
  rw [isPresentationOrientation_freeGroup_two_iff, Manifold.Orientation.neg_reverses_iff]
  have hback : ∀ {o' : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2)))},
      o'.Preserves (Manifold.Orientation.euclidean 3)
      (traceCoord ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) →
      IsPresentationOrientation ((FreeGroupBasis.ofFreeGroup (Fin 2)).reindex (Equiv.swap 0 1))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2))) o' := by
    intro o ho
    refine ⟨Function.surjective_id, ?_, fun ρ hρ => ?_⟩
    · rw [Set.range_eq_empty, Subgroup.normalClosure_empty]
      exact MonoidHom.ker_id
    have hne := (mk_mem_irreducibleLocus_freeGroup_two_iff ρ).1 hρ
    refine ⟨?_, fun γ hγ => ?_⟩
    · obtain ⟨f, hf, hpos⟩ := exists_cocycles_det_trace_pos ρ hne
      refine ⟨![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1], rfl, f,
        fun i => i.elim0, hf, fun i => i.elim0, fun i => i.elim0, ?_, hpos⟩
      exact lt_of_lt_of_eq hpos (det_frame_swap_freeGroup_two hρ hf _).symm
    · obtain ⟨h, f, ν, hf, -, -, hdet1, hdet2⟩ := hγ
      exact preservesAt_traceCoord_of_det_pos ho hρ hf
        (lt_of_lt_of_eq hdet1 (det_frame_swap_freeGroup_two hρ hf ν)) hdet2
  refine ⟨fun h => ?_, hback⟩
  have hφ : ContMDiff (𝓡 3) (𝓡 3) 1 (traceCoord
      ![(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]) :=
    (TraceChartsSanity.contMDiff_traceCoord _).of_le (by simp)
  have ho' := Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 3) _ hφ
    TraceChartsSanity.bijective_mfderiv_traceCoord_freeGroup_two
  rw [IsPresentationOrientation.eq h (hback ho')]
  exact ho'

/-- Real example, independence of the free basis: the free group on `a`, `b` has a free basis
`a`, `b * a`, and this basis induces the same orientation of the irreducible locus as the basis
`a`, `b`, while the basis `b`, `a` induces the reverse orientation
(`isPresentationOrientation_swap_freeGroup_two_iff`). -/
theorem exists_transvection_freeGroup_two :
    ∃ c' : FreeGroupBasis (Fin 2) (FreeGroup (Fin 2)),
      c' 0 = FreeGroup.of 0 ∧ c' 1 = FreeGroup.of 1 * FreeGroup.of 0 ∧
      ∀ o : Manifold.Orientation (𝓡 3) (irreducibleLocus (FreeGroup (Fin 2))),
        IsPresentationOrientation c' (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2)))
            (MonoidHom.id (FreeGroup (Fin 2))) o ↔
          IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin 2))
            (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 2))) (MonoidHom.id (FreeGroup (Fin 2)))
            o := by
  obtain ⟨c', hj, hk⟩ := (FreeGroupBasis.ofFreeGroup (Fin 2)).exists_transvection
    (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨c', ?_, ?_, fun o => IsPresentationOrientation.transvection_iff
    (show (0 : Fin 2) ≠ 1 by decide) hj hk⟩
  · rw [hk 0 (by decide), FreeGroupBasis.ofFreeGroup_apply]
  · rw [hj, FreeGroupBasis.ofFreeGroup_apply, FreeGroupBasis.ofFreeGroup_apply]

end FreeGroupTwo

/-! ### A frame in even dimension: the free group on three generators, stabilised -/

section FreeGroupThree

/-- The values on the generators `a`, `b`, `c` of six crossed homomorphisms at the quaternion
representation: `a ↦ i`, `b ↦ j`, `c ↦ k`, `a ↦ k`, `b ↦ i`, `c ↦ j`, the other generators
going to `0`. -/
def tangentValues : Fin 6 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![![su2Basis 0, 0, 0], ![0, su2Basis 1, 0], ![0, 0, su2Basis 2],
    ![su2Basis 2, 0, 0], ![0, su2Basis 0, 0], ![0, 0, su2Basis 1]]

/-- The values of `tangentValues` lie in `su(2)`. -/
theorem tangentValues_mem (j : Fin 6) (i : Fin 3) : tangentValues j i ∈ su2 := by
  fin_cases j <;> fin_cases i <;> simp [tangentValues, su2Basis_mem]

/-- Value: at the quaternion representation, the matrix of the derivatives of the trace
functions of `a`, `b`, `c`, `a b`, `b c`, `c a` along the six crossed homomorphisms of
`tangentValues` is `-2` times the identity, of determinant `64`. -/
theorem det_traceDeriv_quaternionRep :
    Matrix.det (Matrix.of fun i j : Fin 6 =>
      traceDeriv (FreeGroup.lift ![diagI, rotJ, diagI * rotJ])
        ((![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 2, FreeGroup.of 0 * FreeGroup.of 1,
          FreeGroup.of 1 * FreeGroup.of 2, FreeGroup.of 2 * FreeGroup.of 0] :
            Fin 6 → FreeGroup (Fin 3)) i)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, diagI * rotJ]) (tangentValues j))) = 64 := by
  set ρ : FreeGroup (Fin 3) →* specialUnitaryGroup (Fin 2) ℂ :=
    FreeGroup.lift ![diagI, rotJ, diagI * rotJ] with hρ
  have hV1 : ∀ g : Fin 3, (ρ (FreeGroup.of g)).1 = su2Basis g := quaternionRep_of
  have hV2 : ∀ g : Fin 3, ((ρ (FreeGroup.of g))⁻¹).1 = -su2Basis g := quaternionRep_of_inv
  have hV3 : ∀ e : Fin 3, (su2Basis e).trace = 0 := fun e => (su2Basis_mem e).2
  have hT : (Matrix.of fun i j : Fin 6 =>
      traceDeriv ρ ((![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 2,
        FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 1 * FreeGroup.of 2,
        FreeGroup.of 2 * FreeGroup.of 0] : Fin 6 → FreeGroup (Fin 3)) i)
        (freeCocycle ρ (tangentValues j))) = Matrix.diagonal fun _ => (-2 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceDeriv, freeCocycle_mul, freeCocycle_of, tangentValues, hV1, hV2, hV3,
        su2Basis_mul_mul, re_trace_su2Basis_mul, su2Basis_mul_cyclic.1,
        su2Basis_mul_cyclic.2.1, su2Basis_mul_cyclic.2.2]
  rw [hT, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- Real example in even dimension, the frames: for the free group on `a`, `b`, `c`, presented
without relators, the trace functions of `a`, `b`, `c`, `a b`, `b c`, `c a`, in this order, form
a positively oriented system of six coordinates at the representation `a ↦ i`, `b ↦ j`,
`c ↦ k` by the quaternion units: the frame of the three orbit directions and the six crossed
homomorphisms of `tangentValues` has determinant `8`. -/
theorem isPositiveTraceFrame_freeGroup_three :
    IsPositiveTraceFrame (⇑(FreeGroupBasis.ofFreeGroup (Fin 3)))
      (fun i : Fin 0 => (i.elim0 : FreeGroup (Fin 3))) (MonoidHom.id (FreeGroup (Fin 3)))
      (FreeGroup.lift ![diagI, rotJ, diagI * rotJ])
      ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 2, FreeGroup.of 0 * FreeGroup.of 1,
        FreeGroup.of 1 * FreeGroup.of 2, FreeGroup.of 2 * FreeGroup.of 0] := by
  set ρ : FreeGroup (Fin 3) →* specialUnitaryGroup (Fin 2) ℂ :=
    FreeGroup.lift ![diagI, rotJ, diagI * rotJ] with hρ
  refine ⟨rfl, fun j => freeCocycle ρ (tangentValues j), fun i => i.elim0,
    fun j => freeCocycle_mem_cocycles ρ (tangentValues_mem j), fun i => i.elim0,
    fun i => i.elim0, ?_, by rw [det_traceDeriv_quaternionRep]; norm_num⟩
  have hM : (Matrix.of fun q s : Fin (3 * 3) =>
      cocycleCoord (⇑(FreeGroupBasis.ofFreeGroup (Fin 3)))
        (presentationFrame (ρ.comp (MonoidHom.id (FreeGroup (Fin 3))))
          (fun j => freeCocycle ρ (tangentValues j) ∘ MonoidHom.id (FreeGroup (Fin 3)))
          (fun i : Fin 0 => (i.elim0 : Fin 3 → FreeGroup (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ))
          (Fin.cast (rfl : 3 + (6 + 0 * 3) = 3 * 3).symm q)) s) =
      (Matrix.of quaternionFrameThree).map (fun x : ℤ => (x : ℝ)) := by
    ext q s
    obtain ⟨⟨g, t⟩, rfl⟩ := finProdFinEquiv.surjective s
    obtain ⟨q', rfl⟩ : ∃ q' : Fin (3 + (6 + 0 * 3)), q = Fin.cast rfl q' :=
      ⟨Fin.cast rfl q, rfl⟩
    rw [Matrix.of_apply, cocycleCoord_apply, Matrix.map_apply, Matrix.of_apply]
    induction q' using Fin.addCases with
    | left e =>
      rw [show Fin.cast (rfl : 3 + (6 + 0 * 3) = 3 * 3).symm
          (Fin.cast rfl (Fin.castAdd (6 + 0 * 3) e)) = Fin.castAdd (6 + 0 * 3) e from rfl,
        presentationFrame_orbit]
      rw [show (quaternionFrameThree (Fin.cast rfl (Fin.castAdd (6 + 0 * 3) e))
        (finProdFinEquiv (g, t)) : ℤ) = quaternionOrbitTable e (Fin.castSucc g) t from
          quaternionFrameThree_orbit e g t]
      fin_cases e <;> fin_cases g <;> fin_cases t <;>
        simp [orbitCocycle, FreeGroupBasis.ofFreeGroup_apply, hρ, su2Basis, su2Coord,
          su2Mat, coe_diagI, coe_inv_diagI, coe_rotJ, coe_inv_rotJ, quaternionOrbitTable] <;>
        norm_num
    | right q'' =>
      induction q'' using Fin.addCases with
      | left j =>
        rw [show Fin.cast (rfl : 3 + (6 + 0 * 3) = 3 * 3).symm
            (Fin.cast rfl (Fin.natAdd 3 (Fin.castAdd (0 * 3) j))) =
              Fin.natAdd 3 (Fin.castAdd (0 * 3) j) from rfl,
          presentationFrame_tangent]
        rw [show (quaternionFrameThree (Fin.cast rfl (Fin.natAdd 3 (Fin.castAdd (0 * 3) j)))
            (finProdFinEquiv (g, t)) : ℤ) = quaternionTangentTable j (Fin.castSucc g) t from
              quaternionFrameThree_tangent j g t]
        fin_cases j <;> fin_cases g <;> fin_cases t <;>
          simp [FreeGroupBasis.ofFreeGroup_apply, freeCocycle_of, tangentValues,
            su2Coord_su2Basis, su2Coord_zero, quaternionTangentTable]
      | right r =>
        exact absurd r.2 (by norm_num)
  refine lt_of_lt_of_eq ?_ (congrArg Matrix.det hM).symm
  rw [← Int.cast_det, det_quaternionFrameThree]
  norm_num

/-- Value, the frame with a relator: present the free group on `a`, `b`, `c` by the generators
`a`, `b`, `c`, `d` and the relator `d`.  At the quaternion representation, the frame made of
the three orbit directions, the six crossed homomorphisms of `tangentValues` and the three
normal directions `d ↦ i`, `d ↦ j`, `d ↦ k`, in this order, has determinant `8`. -/
theorem det_presentationFrame_quaternionRep :
    Matrix.det (Matrix.of fun q s : Fin (4 * 3) =>
      cocycleCoord (⇑(FreeGroupBasis.ofFreeGroup (Fin 4)))
        (presentationFrame
          ((FreeGroup.lift ![diagI, rotJ, diagI * rotJ]).comp (FreeGroup.lift
            ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1]))
          (fun j => freeCocycle (FreeGroup.lift ![diagI, rotJ, diagI * rotJ]) (tangentValues j) ∘
            FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1,
              FreeGroup.of 2, 1])
          (fun (_ : Fin 1) e => freeCocycle
            ((FreeGroup.lift ![diagI, rotJ, diagI * rotJ]).comp (FreeGroup.lift
              ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1]))
            ![0, 0, 0, su2Basis e])
          (Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm q)) s) = 8 := by
  set ρ : FreeGroup (Fin 3) →* specialUnitaryGroup (Fin 2) ℂ :=
    FreeGroup.lift ![diagI, rotJ, diagI * rotJ] with hρ
  set p : FreeGroup (Fin 4) →* FreeGroup (Fin 3) :=
    FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1]
    with hp
  have hM : (Matrix.of fun q s : Fin (4 * 3) =>
      cocycleCoord (⇑(FreeGroupBasis.ofFreeGroup (Fin 4)))
        (presentationFrame (ρ.comp p) (fun j => freeCocycle ρ (tangentValues j) ∘ p)
          (fun (_ : Fin 1) e => freeCocycle (ρ.comp p) ![0, 0, 0, su2Basis e])
          (Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm q)) s) =
      (Matrix.of quaternionFrame).map (fun x : ℤ => (x : ℝ)) := by
    ext q s
    obtain ⟨⟨g, t⟩, rfl⟩ := finProdFinEquiv.surjective s
    obtain ⟨q', rfl⟩ : ∃ q' : Fin (3 + (6 + 1 * 3)), q = Fin.cast rfl q' :=
      ⟨Fin.cast rfl q, rfl⟩
    rw [Matrix.of_apply, cocycleCoord_apply, Matrix.map_apply, Matrix.of_apply]
    induction q' using Fin.addCases with
    | left e =>
      rw [show Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm
          (Fin.cast rfl (Fin.castAdd (6 + 1 * 3) e)) = Fin.castAdd (6 + 1 * 3) e from rfl,
        presentationFrame_orbit]
      rw [show (quaternionFrame (Fin.cast rfl (Fin.castAdd (6 + 1 * 3) e))
        (finProdFinEquiv (g, t)) : ℤ) = quaternionOrbitTable e g t from
          quaternionFrame_orbit e g t]
      fin_cases e <;> fin_cases g <;> fin_cases t <;>
        simp [orbitCocycle, FreeGroupBasis.ofFreeGroup_apply, hρ, hp, su2Basis, su2Coord,
          su2Mat, coe_diagI, coe_inv_diagI, coe_rotJ, coe_inv_rotJ, quaternionOrbitTable] <;>
        norm_num
    | right q'' =>
      induction q'' using Fin.addCases with
      | left j =>
        rw [show Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm
            (Fin.cast rfl (Fin.natAdd 3 (Fin.castAdd (1 * 3) j))) =
              Fin.natAdd 3 (Fin.castAdd (1 * 3) j) from rfl,
          presentationFrame_tangent]
        rw [show (quaternionFrame (Fin.cast rfl (Fin.natAdd 3 (Fin.castAdd (1 * 3) j)))
            (finProdFinEquiv (g, t)) : ℤ) = quaternionTangentTable j g t from
              quaternionFrame_tangent j g t]
        fin_cases j <;> fin_cases g <;> fin_cases t <;>
          simp [FreeGroupBasis.ofFreeGroup_apply, hp, freeCocycle_of, freeCocycle_one,
            tangentValues, su2Coord_su2Basis, su2Coord_zero, quaternionTangentTable]
      | right r =>
        obtain ⟨⟨i, e⟩, rfl⟩ := finProdFinEquiv.surjective r
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [show Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm
            (Fin.cast rfl (Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e))))) =
              Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e))) from rfl,
          presentationFrame_normal]
        rw [show (quaternionFrame (Fin.cast rfl (Fin.natAdd 3 (Fin.natAdd 6
            (finProdFinEquiv ((0 : Fin 1), e))))) (finProdFinEquiv (g, t)) : ℤ) =
              quaternionNormalTable e g t from quaternionFrame_normal e g t]
        fin_cases e <;> fin_cases g <;> fin_cases t <;>
          simp [FreeGroupBasis.ofFreeGroup_apply, freeCocycle_of, su2Coord_su2Basis,
            su2Coord_zero, quaternionNormalTable]
  rw [hM, ← Int.cast_det, det_quaternionFrame]
  norm_num

/-- Value, the place of the normal directions: the same twelve vectors listed with the three
normal directions first, then the orbit directions, then the six crossed homomorphisms, form a
frame of determinant `-8`.  So in even dimension the sign of a frame with a relator depends on
the place of the normal directions, which `presentationFrame` puts last. -/
theorem det_normal_first_quaternionRep :
    Matrix.det (Matrix.of fun q s : Fin (4 * 3) =>
      cocycleCoord (⇑(FreeGroupBasis.ofFreeGroup (Fin 4)))
        (Fin.append
          (fun e : Fin 3 => freeCocycle
            ((FreeGroup.lift ![diagI, rotJ, diagI * rotJ]).comp (FreeGroup.lift
              ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1]))
            ![0, 0, 0, su2Basis e])
          (Fin.append
            (orbitCocycle ((FreeGroup.lift ![diagI, rotJ, diagI * rotJ]).comp (FreeGroup.lift
              ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1])))
            (fun j : Fin 6 => freeCocycle (FreeGroup.lift ![diagI, rotJ, diagI * rotJ])
              (tangentValues j) ∘ FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 3)),
                FreeGroup.of 1, FreeGroup.of 2, 1]))
          (Fin.cast (rfl : 3 + (3 + 6) = 4 * 3).symm q)) s) = -8 := by
  have hs : Equiv.Perm.sign quaternionNormalFirstPerm = -1 := by decide
  have h1 := Matrix.det_permute quaternionNormalFirstPerm (Matrix.of fun q s : Fin (4 * 3) =>
      cocycleCoord (⇑(FreeGroupBasis.ofFreeGroup (Fin 4)))
        (presentationFrame
          ((FreeGroup.lift ![diagI, rotJ, diagI * rotJ]).comp (FreeGroup.lift
            ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1]))
          (fun j => freeCocycle (FreeGroup.lift ![diagI, rotJ, diagI * rotJ]) (tangentValues j) ∘
            FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1,
              FreeGroup.of 2, 1])
          (fun (_ : Fin 1) e => freeCocycle
            ((FreeGroup.lift ![diagI, rotJ, diagI * rotJ]).comp (FreeGroup.lift
              ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1]))
            ![0, 0, 0, su2Basis e])
          (Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm q)) s)
  rw [det_presentationFrame_quaternionRep, hs] at h1
  refine Eq.trans (congrArg Matrix.det ?_) (h1.trans (by norm_num))
  ext q s
  rw [Matrix.of_apply, Matrix.submatrix_apply, Matrix.of_apply, id]
  congr 1
  fin_cases q <;> rfl

/-- Real example in even dimension with a relator, the frames: for the presentation of the free
group on `a`, `b`, `c` by the generators `a`, `b`, `c`, `d` and the relator `d`, the trace
functions of `a`, `b`, `c`, `a b`, `b c`, `c a`, in this order, form a positively oriented
system of coordinates at the quaternion representation, as for the presentation without
relators: the normal directions of the relator come after the orbit directions and the tangent
vectors. -/
theorem isPositiveTraceFrame_stabilised_freeGroup_three :
    IsPositiveTraceFrame (⇑(FreeGroupBasis.ofFreeGroup (Fin 4)))
      (fun _ : Fin 1 => (FreeGroup.of 3 : FreeGroup (Fin 4)))
      (FreeGroup.lift ![(FreeGroup.of 0 : FreeGroup (Fin 3)), FreeGroup.of 1, FreeGroup.of 2, 1])
      (FreeGroup.lift ![diagI, rotJ, diagI * rotJ])
      ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 2, FreeGroup.of 0 * FreeGroup.of 1,
        FreeGroup.of 1 * FreeGroup.of 2, FreeGroup.of 2 * FreeGroup.of 0] := by
  have hX : ∀ (e : Fin 3) (i : Fin 4),
      (![0, 0, 0, su2Basis e] : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) i ∈ su2 := by
    intro e i
    fin_cases i
    · exact su2.zero_mem
    · exact su2.zero_mem
    · exact su2.zero_mem
    · exact su2Basis_mem e
  refine ⟨rfl, fun j => freeCocycle _ (tangentValues j),
    fun _ e => freeCocycle _ ![0, 0, 0, su2Basis e],
    fun j => freeCocycle_mem_cocycles _ (tangentValues_mem j),
    fun _ e => freeCocycle_mem_cocycles _ (hX e), fun a e a' => ?_,
    by rw [det_presentationFrame_quaternionRep]; norm_num,
    by rw [det_traceDeriv_quaternionRep]; norm_num⟩
  rw [if_pos (Subsingleton.elim a a')]
  exact freeCocycle_of _ _ 3

end FreeGroupThree

/-! ### A frame for the relator of a surface: genus two -/

section SurfaceGroupTwo

/-- Value, the relator of a surface: the group of the closed surface of genus two, presented by
the generators `a`, `b`, `c`, `d` and the product of commutators `⁅a, b⁆ ⁅c, d⁆`, has the
representation `a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i` by quaternion units; it is irreducible, and
the trace functions of `a b`, `a c`, `b`, `a`, `a b c`, `a b d`, in this order, form a
positively oriented system of six coordinates at its class, for the orientation induced by this
presentation. -/
theorem exists_isPositiveTraceFrame_surfaceGroup_two :
    ∃ ρ : PresentedGroup
        ({commutatorWord (g := 2) fun i : Fin 4 => FreeGroup.of i} : Set (FreeGroup (Fin 4))) →*
          specialUnitaryGroup (Fin 2) ℂ,
      (∀ i, ρ (PresentedGroup.of i) = ![diagI, rotJ, rotJ, diagI] i) ∧
        RepSpace.mk ρ ∈ irreducibleLocus _ ∧
        IsPositiveTraceFrame (fun i : Fin 4 => FreeGroup.of i)
          (fun _ : Fin 1 => commutatorWord (g := 2) fun i : Fin 4 => FreeGroup.of i)
          (PresentedGroup.mk _) ρ
          (fun i => PresentedGroup.mk _
            ((![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 2, FreeGroup.of 1,
              FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2,
              FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 3] : Fin 6 → FreeGroup (Fin 4))
              i)) := by
  obtain ⟨h0, h1, h2, h3⟩ := surfaceQuaternionRep_of
  set R : FreeGroup (Fin 4) := commutatorWord (g := 2) fun i : Fin 4 => FreeGroup.of i with hR
  have hrel : ∀ r ∈ ({R} : Set (FreeGroup (Fin 4))),
      FreeGroup.lift ![diagI, rotJ, rotJ, diagI] r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr, hR, commutatorWord_two]
    simp only [map_mul, map_inv, h0, h1, h2, h3]
    group
  set ρ := PresentedGroup.toGroup hrel with hρ
  have hσ : ρ.comp (PresentedGroup.mk {R}) = FreeGroup.lift ![diagI, rotJ, rotJ, diagI] := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact PresentedGroup.toGroup.of hrel
  refine ⟨ρ, fun i => PresentedGroup.toGroup.of hrel, ?_, ?_⟩
  · rw [mk_mem_irreducibleLocus_iff]
    refine (forall_invariant_iff_exists_not_commute _).2
      ⟨PresentedGroup.of 0, PresentedGroup.of 1, ?_⟩
    rw [hρ, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    exact diagI_mul_rotJ_ne_rotJ_mul_diagI
  -- the tangent and the normal vectors
  set X : Fin 6 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun j g =>
    su2Mat (surfaceTangentTable j g 0) (surfaceTangentTable j g 1) (surfaceTangentTable j g 2)
    with hX
  set N : Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun e g =>
    su2Mat (surfaceNormalTable e g 0 / 2) (surfaceNormalTable e g 1 / 2)
      (surfaceNormalTable e g 2 / 2) with hN
  have hXR : ∀ j, ∀ r ∈ ({R} : Set (FreeGroup (Fin 4))),
      freeCocycle (ρ.comp (PresentedGroup.mk {R})) (X j) r = 0 := by
    intro j r hr
    rw [Set.mem_singleton_iff.1 hr, hσ, hR, hX]
    have h := freeCocycle_surfaceRel fun g t => (surfaceTangentTable j g t : ℝ)
    rw [h, su2Mat_eq_zero_iff]
    fin_cases j <;> simp [surfaceTangentTable]
    norm_num
  choose f hfc hfp using fun j =>
    exists_cocycle_presentedGroup ρ (X := X j) (fun g => su2Mat_mem _ _ _) (hXR j)
  have hNR : ∀ e, freeCocycle (ρ.comp (PresentedGroup.mk {R})) (N e) R = su2Basis e := by
    intro e
    rw [hσ, hR, hN]
    have h := freeCocycle_surfaceRel fun g t => (surfaceNormalTable e g t : ℝ) / 2
    rw [h]
    fin_cases e <;> simp [surfaceNormalTable, su2Basis]
  refine ⟨rfl, f, fun _ e => freeCocycle (ρ.comp (PresentedGroup.mk {R})) (N e), hfc,
    fun _ e => freeCocycle_mem_cocycles _ fun g => su2Mat_mem _ _ _, fun a e a' => ?_, ?_, ?_⟩
  · rw [if_pos (Subsingleton.elim a a')]
    exact hNR e
  · have hM : (Matrix.of fun q s : Fin (4 * 3) =>
        cocycleCoord (fun i : Fin 4 => (FreeGroup.of i : FreeGroup (Fin 4)))
          (presentationFrame (ρ.comp (PresentedGroup.mk {R}))
            (fun j => f j ∘ PresentedGroup.mk {R})
            (fun (_ : Fin 1) e => freeCocycle (ρ.comp (PresentedGroup.mk {R})) (N e))
            (Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm q)) s) =
        Matrix.of fun q s : Fin 12 => (if (q : ℕ) < 9 then (1 : ℝ) else 1 / 2) *
          ((Matrix.of surfaceFrame).map (fun x : ℤ => (x : ℝ))) q s := by
      ext q s
      obtain ⟨⟨g, t⟩, rfl⟩ := finProdFinEquiv.surjective s
      obtain ⟨q', rfl⟩ : ∃ q' : Fin (3 + (6 + 1 * 3)), q = Fin.cast rfl q' :=
        ⟨Fin.cast rfl q, rfl⟩
      rw [Matrix.of_apply, cocycleCoord_apply, Matrix.of_apply, Matrix.map_apply,
        Matrix.of_apply]
      induction q' using Fin.addCases with
      | left e =>
        rw [show Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm
            (Fin.cast rfl (Fin.castAdd (6 + 1 * 3) e)) = Fin.castAdd (6 + 1 * 3) e from rfl,
          presentationFrame_orbit]
        rw [show (surfaceFrame (Fin.cast rfl (Fin.castAdd (6 + 1 * 3) e))
          (finProdFinEquiv (g, t)) : ℤ) = surfaceOrbitTable e g t from
            surfaceFrame_orbit e g t]
        rw [hσ]
        fin_cases e <;> fin_cases g <;> fin_cases t <;>
          simp [orbitCocycle, h0, h1, h2, h3, su2Basis, diagI_conj_su2Mat, rotJ_conj_su2Mat,
            su2Mat_sub, su2Coord_su2Mat, su2Coord_zero, surfaceOrbitTable] <;>
          norm_num
      | right q'' =>
        induction q'' using Fin.addCases with
        | left j =>
          rw [show Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm
              (Fin.cast rfl (Fin.natAdd 3 (Fin.castAdd (1 * 3) j))) =
                Fin.natAdd 3 (Fin.castAdd (1 * 3) j) from rfl,
            presentationFrame_tangent]
          rw [show (surfaceFrame (Fin.cast rfl (Fin.natAdd 3 (Fin.castAdd (1 * 3) j)))
              (finProdFinEquiv (g, t)) : ℤ) = surfaceTangentTable j g t from
                surfaceFrame_tangent j g t]
          rw [hfp j, freeCocycle_of, hX]
          fin_cases j <;> fin_cases t <;> simp [su2Coord_su2Mat]
        | right r =>
          obtain ⟨⟨i, e⟩, rfl⟩ := finProdFinEquiv.surjective r
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rw [show Fin.cast (rfl : 3 + (6 + 1 * 3) = 4 * 3).symm
              (Fin.cast rfl (Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e))))) =
                Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e))) from rfl,
            presentationFrame_normal]
          rw [show (surfaceFrame (Fin.cast rfl (Fin.natAdd 3 (Fin.natAdd 6
              (finProdFinEquiv ((0 : Fin 1), e))))) (finProdFinEquiv (g, t)) : ℤ) =
                surfaceNormalTable e g t from surfaceFrame_normal e g t]
          have hq : ¬ ((Fin.cast (rfl : 3 + (6 + 1 * 3) = 12)
              (Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e)))) : Fin 12) : ℕ) <
                9 := by
            simp only [Fin.val_cast, Fin.val_natAdd]
            omega
          rw [freeCocycle_of, hN, if_neg hq]
          fin_cases e <;> fin_cases t <;> simp [su2Coord_su2Mat] <;> ring
    have hd : ∏ q : Fin 12, (if (q : ℕ) < 9 then (1 : ℝ) else 1 / 2) = 1 / 8 := by
      simp [Fin.prod_univ_succ]
      norm_num
    rw [hM, Matrix.det_mul_column, hd, ← Int.cast_det, det_surfaceFrame]
    norm_num
  · have hT : (Matrix.of fun i j : Fin 6 => traceDeriv ρ
        (PresentedGroup.mk {R}
          ((![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 2, FreeGroup.of 1,
            FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2,
            FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 3] : Fin 6 → FreeGroup (Fin 4)) i))
        (f j)) = Matrix.diagonal ![2, -2, -2, -2, 2, -2] := by
      ext i j
      have hij : ∀ w : FreeGroup (Fin 4), traceDeriv ρ (PresentedGroup.mk {R} w) (f j) =
          traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]) w
            (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]) fun g =>
              su2Mat (surfaceTangentTable j g 0) (surfaceTangentTable j g 1)
                (surfaceTangentTable j g 2)) := by
        intro w
        rw [← hσ]
        have := congrFun (hfp j) w
        simp only [Function.comp_apply] at this
        simp only [traceDeriv, this, MonoidHom.comp_apply, hX]
      obtain ⟨t0, t1, t2, t3, t4, t5⟩ :=
        traceDeriv_surfaceQuaternionRep fun g t => (surfaceTangentTable j g t : ℝ)
      rw [Matrix.of_apply, hij]
      fin_cases i
      · refine t0.trans ?_
        fin_cases j <;> simp [surfaceTangentTable]
        norm_num
      · refine t1.trans ?_
        fin_cases j <;> simp [surfaceTangentTable]
      · refine t2.trans ?_
        fin_cases j <;> simp [surfaceTangentTable]
      · refine t3.trans ?_
        fin_cases j <;> simp [surfaceTangentTable]
      · refine t4.trans ?_
        fin_cases j <;> simp [surfaceTangentTable]
      · refine t5.trans ?_
        fin_cases j <;> simp [surfaceTangentTable]
    rw [hT, Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]

end SurfaceGroupTwo

end PresentationOrientation

/-! ### The symplectic orientation: the helpers -/

section Symplectic

open SU2Rep hiding cocycleCoord
open Matrix

/-- Value: the terms of even index of a family of four elements are the first and the third. -/
theorem evenTerms_four {F : Type*} (x₀ x₁ x₂ x₃ : F) :
    evenTerms (g := 2) ![x₀, x₁, x₂, x₃] = ![x₀, x₂] := by
  funext i
  fin_cases i <;> rfl

/-- Value: the terms of odd index of a family of four elements are the second and the fourth. -/
theorem oddTerms_four {F : Type*} (x₀ x₁ x₂ x₃ : F) :
    oddTerms (g := 2) ![x₀, x₁, x₂, x₃] = ![x₁, x₃] := by
  funext i
  fin_cases i <;> rfl

/-- Property: the product of the commutators of consecutive pairs is the product of the
commutators of the terms of even index with the terms of odd index. -/
theorem commutatorWord_eq_commutatorProd {g : ℕ} {F : Type*} [Group F] (c : Fin (2 * g) → F) :
    commutatorWord c = commutatorProd (evenTerms c) (oddTerms c) g := by
  unfold commutatorProd
  rw [List.take_of_length_le (by simp)]
  rfl

/-- Property, the link with the presentation: for a free basis `c` with `2 g` elements of a
group `F` and a homomorphism `p` from `F` to `Γ`, the images of the terms of even index and of
odd index of `c` are standard generators of `Γ` exactly when `p` is surjective and its kernel is
normally generated by the product of the commutators of consecutive elements of `c`. -/
theorem isStandardGenerators_evenTerms_oddTerms_iff {g : ℕ} {F Γ : Type*} [Group F] [Group Γ]
    (c : FreeGroupBasis (Fin (2 * g)) F) (p : F →* Γ) :
    IsStandardGenerators (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) ↔
      Function.Surjective p ∧ p.ker = Subgroup.normalClosure {commutatorWord c} := by
  set e : Fin (2 * g) ≃ Fin g ⊕ Fin g :=
    (Equiv.ofBijective _ (Matrix.bijective_sumElim_even_odd g)).symm with he
  set φ : FreeGroup (Fin g ⊕ Fin g) ≃* F := (c.reindex e).repr.symm with hφ
  have hφof : ∀ x, φ (FreeGroup.of x) = c (e.symm x) := by
    intro x
    rw [hφ, MulEquiv.symm_apply_eq, ← FreeGroupBasis.reindex_apply, FreeGroupBasis.repr_apply_coe]
  have hφlift : (φ : FreeGroup (Fin g ⊕ Fin g) →* F) =
      FreeGroup.lift (Sum.elim (evenTerms c) (oddTerms c)) := by
    ext (i | i)
    · simp only [MonoidHom.coe_coe, hφof, FreeGroup.lift_apply_of, Sum.elim_inl]
      rfl
    · simp only [MonoidHom.coe_coe, hφof, FreeGroup.lift_apply_of, Sum.elim_inr]
      rfl
  have hL : FreeGroup.lift (Sum.elim (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i))) =
      p.comp (φ : FreeGroup (Fin g ⊕ Fin g) →* F) := by
    ext (i | i)
    · simp only [FreeGroup.lift_apply_of, Sum.elim_inl, MonoidHom.comp_apply, MonoidHom.coe_coe,
        hφof]
      rfl
    · simp only [FreeGroup.lift_apply_of, Sum.elim_inr, MonoidHom.comp_apply, MonoidHom.coe_coe,
        hφof]
      rfl
  have hR : φ (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = commutatorWord c := by
    have h1 := lift_commutatorProd (evenTerms c) (oddTerms c) g
    rw [← hφlift, MonoidHom.coe_coe] at h1
    exact h1.trans (commutatorWord_eq_commutatorProd c).symm
  have hN : Subgroup.normalClosure
      {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g} =
      (Subgroup.normalClosure {commutatorWord c}).comap (φ : FreeGroup (Fin g ⊕ Fin g) →* F) := by
    have h1 := Subgroup.map_normalClosure
      {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g}
      (φ : FreeGroup (Fin g ⊕ Fin g) →* F) φ.surjective
    rw [Set.image_singleton, MonoidHom.coe_coe, hR] at h1
    rw [← h1, Subgroup.comap_map_eq_self_of_injective φ.injective]
  unfold IsStandardGenerators
  rw [hL, hN, MonoidHom.coe_comp, MonoidHom.coe_coe, φ.surjective.of_comp_iff,
    ← MonoidHom.comap_ker]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Subgroup.comap_injective φ.surjective h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩

/-- Value: the symplectic matrix of size two. -/
theorem symplecticMatrix_two : symplecticMatrix 2 = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticMatrix]

/-- Value: the symplectic matrix of size four has two blocks on the diagonal. -/
theorem symplecticMatrix_four :
    symplecticMatrix 4 = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticMatrix]

/-- Property: the symplectic matrix is skew. -/
theorem symplecticMatrix_transpose (n : ℕ) : (symplecticMatrix n)ᵀ = -symplecticMatrix n := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply]
  simp only [symplecticMatrix, of_apply]
  by_cases h1 : (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1
  · have h2 : ¬ ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1) := by omega
    rw [if_neg h2, if_pos h1, if_pos h1]
  · by_cases h2 : (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1
    · rw [if_pos h2, if_neg h1, if_pos h2, neg_neg]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2, neg_zero]

/-- Value: the entries of the symplectic matrix at the places of a pair. -/
theorem symplecticMatrix_pair {n : ℕ} (k : ℕ) (hk : 2 * k + 1 < n) :
    symplecticMatrix n ⟨2 * k, by omega⟩ ⟨2 * k + 1, hk⟩ = 1 ∧
      symplecticMatrix n ⟨2 * k + 1, hk⟩ ⟨2 * k, by omega⟩ = -1 := by
  simp [symplecticMatrix]

/-- Value: the symplectic matrix of size two has determinant `1`; the form is nondegenerate. -/
theorem det_symplecticMatrix_two : (symplecticMatrix 2).det = 1 := by
  rw [symplecticMatrix_two, det_fin_two_of]
  norm_num

/-- Value: in size six the symplectic matrix has three blocks on the diagonal. -/
theorem symplecticMatrix_six :
    symplecticMatrix 6 = !![0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
      0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticMatrix]

/-- Property, the link with Mathlib: with the even places listed before the odd places, the
symplectic matrix of size `2 m` is `-Matrix.J`, the transpose of Mathlib's standard skew matrix:
the pairs have the value `1` here and `-1` there. -/
theorem symplecticMatrix_submatrix_eq_neg_J (m : ℕ) :
    (symplecticMatrix (2 * m)).submatrix
        (Equiv.ofBijective _ (Matrix.bijective_sumElim_even_odd m))
        (Equiv.ofBijective _ (Matrix.bijective_sumElim_even_odd m)) = -Matrix.J (Fin m) ℝ :=
  Matrix.pairs_submatrix_eq_neg_J m

/-- Property, the choice of a symplectic basis is harmless: a matrix `S` that preserves the
symplectic matrix, `Sᵀ J S = J`, has determinant `1`.  So the matrix of a change from one
symplectic basis to another has determinant `1`, and all symplectic bases of a symplectic space
define the same orientation, that of the top power of the form. -/
theorem det_eq_one_of_transpose_mul_symplecticMatrix_mul {m : ℕ}
    (S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (h : Sᵀ * symplecticMatrix (2 * m) * S = symplecticMatrix (2 * m)) : S.det = 1 :=
  Matrix.det_eq_one_of_transpose_mul_pairs_mul S h

/-- Property, the orientation of the top power: when `2 m` vectors are obtained from a symplectic
basis by the matrix `P`, so that the values of the form on them are the entries of `Pᵀ J P`, the
top power of the form on them (`Matrix.pairSum`) is `det P` times its value on the symplectic
basis.  So the top power has one sign on all families that are positively related to a
symplectic basis, and the other sign on the others. -/
theorem pairSum_transpose_mul_symplecticMatrix_mul (m : ℕ)
    (P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix.pairSum (Pᵀ * symplecticMatrix (2 * m) * P) =
      P.det * Matrix.pairSum (symplecticMatrix (2 * m)) :=
  Matrix.pairSum_transpose_mul_mul (even_two_mul m) _ P

variable {Γ : Type*} [Group Γ] {g n : ℕ} {a b : Fin g → Γ}

/-- Degenerate case: in dimension zero the empty family of trace functions is a positive frame
at every representation. -/
theorem isPositiveSymplecticFrame_zero (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin 0 → Γ) :
    IsPositiveSymplecticFrame hab ρ γ :=
  ⟨fun i => i.elim0, Subsingleton.elim _ _, by simp⟩

/-- Non-example: at the trivial representation the derivatives of all trace functions vanish,
and no trace functions form a positive frame, in positive dimension. -/
theorem not_isPositiveSymplecticFrame_one (hab : IsStandardGenerators a b) (hn : 0 < n)
    (γ : Fin n → Γ) :
    ¬ IsPositiveSymplecticFrame hab (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) γ := by
  rintro ⟨f, -, hdet⟩
  rw [Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩] at hdet
  · exact lt_irrefl _ hdet
  · intro j
    have h := ((f j).2.1 (γ ⟨0, hn⟩)).2
    simp only [of_apply, traceDeriv, MonoidHom.one_apply, OneMemClass.coe_one, mul_one]
    rw [h]
    rfl

variable [HasTraceCharts Γ n] {o o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}

omit [HasTraceCharts Γ n] in
/-- Property, nondegeneracy: for standard generators and any representation, a crossed
homomorphism that is not principal has a non-zero pairing with some crossed homomorphism. -/
theorem exists_goldmanPairing_ne_zero (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {u : cocycles ρ}
    (hu : (u : Γ → Matrix (Fin 2) (Fin 2) ℂ) ∉ coboundaries ρ) :
    ∃ v : cocycles ρ, goldmanPairing hab ρ u v ≠ 0 := by
  by_contra! h
  exact hu (Casson.mem_coboundaries_of_forall_goldmanForm_eq_zero hab u.2 fun w hw => h ⟨w, hw⟩)

/-- Property: a symplectic orientation requires standard generators: the group is the group of
a closed surface. -/
theorem IsSymplecticOrientation.isStandardGenerators (h : IsSymplecticOrientation a b o) :
    IsStandardGenerators a b :=
  h.1

/-- Property: for a symplectic orientation the form is nondegenerate at every class of
irreducible representations, in the dimension of the locus: some `n` trace functions form a
positively oriented system of coordinates there. -/
theorem IsSymplecticOrientation.exists_isPositiveSymplecticFrame
    (h : IsSymplecticOrientation a b o) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    ∃ γ : Fin n → Γ, IsPositiveSymplecticFrame h.1 ρ γ :=
  (h.2 ρ hρ).1

/-- Property: for the symplectic orientation, trace functions that form a positively oriented
system of coordinates at a class define a map to `ℝⁿ` which preserves orientation there. -/
theorem IsSymplecticOrientation.preservesAt (h : IsSymplecticOrientation a b o)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    {γ : Fin n → Γ} (hγ : IsPositiveSymplecticFrame h.1 ρ γ) :
    o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩ :=
  (h.2 ρ hρ).2 γ hγ

/-- Property, uniqueness: there is at most one symplectic orientation. -/
theorem IsSymplecticOrientation.eq (h : IsSymplecticOrientation a b o)
    (h' : IsSymplecticOrientation a b o') : o = o' := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨γ, hγ⟩ := IsSymplecticOrientation.exists_isPositiveSymplecticFrame h ρ hx
  obtain ⟨A, hA, h1⟩ := IsSymplecticOrientation.preservesAt h hx hγ
  obtain ⟨A', hA', h2⟩ := IsSymplecticOrientation.preservesAt h' hx hγ
  have hAA : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA
  exact (_root_.Orientation.map _ A).injective
    ((_root_.Orientation.reindex ℝ _ _).injective (h1.trans h2.symm))

/-- Property, independence of the standard generators: let an endomorphism `s` of the free group
on pairs fix the product of the commutators, as the change between the bases of two markings
does, and let `a'`, `b'` be conjugates by `γ` of the images of `a`, `b` under `s`.  If they are
standard generators, they have the symplectic orientation of `a`, `b`: so the orientation of
the locus of the surface that one marking gives is the one that every such marking gives. -/
theorem IsSymplecticOrientation.of_relatorEndomorphism {a' b' : Fin g → Γ}
    (h : IsSymplecticOrientation a b o) (hab' : IsStandardGenerators a' b')
    (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2))
    (hs : s (commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) =
      commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) (γ : Γ)
    (hj : ∀ j, ![a' j.1, b' j.1] j.2 =
      γ * FreeGroup.lift (fun k => ![a k.1, b k.1] k.2) (s (FreeGroup.of j)) * γ⁻¹) :
    IsSymplecticOrientation a' b' o := by
  obtain ⟨hab, hall⟩ := h
  have key : ∀ ρ u v, goldmanPairing hab' ρ u v = goldmanPairing hab ρ u v := fun ρ u v =>
    SU2Rep.goldmanForm_eq_of_relatorEndomorphism hab.commutatorProd_eq_one s hs γ hj u.2 v.2
  have e : ∀ ρ (δ : Fin n → Γ),
      IsPositiveSymplecticFrame hab' ρ δ ↔ IsPositiveSymplecticFrame hab ρ δ := fun ρ δ =>
    ⟨fun ⟨f, h, hd⟩ => ⟨f, (Matrix.ext fun i j => (key ρ (f i) (f j)).symm).trans h, hd⟩,
      fun ⟨f, h, hd⟩ => ⟨f, (Matrix.ext fun i j => key ρ (f i) (f j)).trans h, hd⟩⟩
  refine ⟨hab', fun ρ hρ => ?_⟩
  obtain ⟨⟨δ, hδ⟩, hp⟩ := hall ρ hρ
  exact ⟨⟨δ, (e ρ δ).2 hδ⟩, fun δ hδ => hp δ ((e ρ δ).1 hδ)⟩

/-- Non-example: the reversed orientation is not the symplectic one, as soon as the group has an
irreducible representation. -/
theorem IsSymplecticOrientation.not_neg (h : IsSymplecticOrientation a b o)
    (hne : (irreducibleLocus Γ).Nonempty) : ¬ IsSymplecticOrientation a b (-o) := by
  intro h'
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨γ, hγ⟩ := IsSymplecticOrientation.exists_isPositiveSymplecticFrame h ρ hx
  have h1 := IsSymplecticOrientation.preservesAt h hx hγ
  have h2 := IsSymplecticOrientation.preservesAt h' hx hγ
  rw [← Manifold.Orientation.neg_neg (Manifold.Orientation.euclidean n),
    Manifold.Orientation.preservesAt_neg_neg_iff] at h2
  exact h1.not_neg h2

/-- Property, the choice of the symplectic basis is harmless: when the symplectic orientation
exists, a system of trace functions that is positively oriented at a class, for one symplectic
basis, is not positively oriented there for another one after two of its members are
exchanged. -/
theorem IsSymplecticOrientation.not_isPositiveSymplecticFrame_swap
    (h : IsSymplecticOrientation a b o) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) {γ : Fin n → Γ} {i j : Fin n} (hij : i ≠ j)
    (hγ : IsPositiveSymplecticFrame h.1 ρ γ) :
    ¬ IsPositiveSymplecticFrame h.1 ρ (γ ∘ Equiv.swap i j) := by
  intro hγ'
  have h1 := IsSymplecticOrientation.preservesAt h hρ hγ
  have h1' := IsSymplecticOrientation.preservesAt h hρ hγ'
  have hcomp : traceCoord γ = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ∘
      traceCoord (γ ∘ Equiv.swap i j) := by
    funext x
    ext k
    simp [traceCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have h2 := (euclidean_preservesAt_neg_swap hij _).comp h1'
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap i j)).differentiable.differentiableAt.mdifferentiableAt
    ((TraceChartsSanity.contMDiff_traceCoord _).mdifferentiableAt (by simp))
  rw [← hcomp] at h2
  exact h1.not_neg h2

/-- Property, the orientation of the surface: standard generators in the reverse order, the two
members of each pair exchanged, are standard generators for the surface with the opposite
orientation, and for them the symplectic orientation is the same in odd genus and the reverse one in
even genus.  So it matters in even genus which of the two pieces the surface bounds, and the same
sign `(-1) ^ (g - 1)` would come from the other sign of the cup product. -/
theorem IsSymplecticOrientation.rev (h : IsSymplecticOrientation a b o) (hn : n + 6 = 6 * g) :
    (Odd g → IsSymplecticOrientation (b ∘ Fin.rev) (a ∘ Fin.rev) o) ∧
      (Even g → IsSymplecticOrientation (b ∘ Fin.rev) (a ∘ Fin.rev) (-o)) :=
  HeegaardSign.isSymplecticOrientation_rev hn h

/-- Degenerate case: when the group has no irreducible representation the irreducible locus is
the empty manifold, and the predicate only says that the generators are standard. -/
theorem isSymplecticOrientation_iff_of_isEmpty [IsEmpty (irreducibleLocus Γ)]
    (a b : Fin g → Γ) (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)) :
    IsSymplecticOrientation a b o ↔ IsStandardGenerators a b :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hρ => (IsEmpty.false (⟨_, hρ⟩ : irreducibleLocus Γ)).elim⟩⟩

/-- Property, the orientation of the relator given back: when `p` maps a free basis `c` to the
generators `a`, `b`, an orientation is the symplectic one exactly when it is induced, in odd genus,
or its reverse is induced, in even genus, by the presentation by the product of commutators, that is
by the map `SU(2) ^ (2 g) → SU(2)`. -/
theorem isSymplecticOrientation_iff_isPresentationOrientation {F : Type*} [Group F]
    (hn : n + 6 = 6 * g) (c : FreeGroupBasis (Fin (2 * g)) F) (p : F →* Γ)
    (ha : ∀ i, p (evenTerms c i) = a i) (hb : ∀ i, p (oddTerms c i) = b i) :
    (Odd g → (IsSymplecticOrientation a b o ↔
        IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p o)) ∧
      (Even g → (IsSymplecticOrientation a b o ↔
        IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p (-o))) := by
  have e := isStandardGenerators_evenTerms_oddTerms_iff c p
  rw [funext ha, funext hb] at e
  by_cases hab : IsStandardGenerators a b
  · exact HeegaardSign.isSymplecticOrientation_iff_isPresentationOrientation hn hab c (e.1 hab).1
      (e.1 hab).2 ha hb
  · have h : ∀ o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ),
        ¬ IsPresentationOrientation c (fun _ : Fin 1 => commutatorWord c) p o' := fun o' h =>
      hab (e.2 ⟨h.1, by rw [h.2.1, Set.range_const]⟩)
    exact ⟨fun _ => iff_of_false (fun h => hab h.1) (h o),
      fun _ => iff_of_false (fun h => hab h.1) (h (-o))⟩

open SU2Rep.SymplecticVolumeSanity in
/-- Value, the sign of `ω` on a handle: there are six crossed homomorphisms of the torus group at
the trivial representation that form a symplectic basis of `ω` and have negative determinant
in the coordinates of their values on `a = (1, 0)`, then of those on `b = (0, 1)`.  So on a handle
the symplectic orientation is the opposite of the product orientation of the copy of `SU(2)` of `a`
followed by that of `b`. -/
theorem exists_symplecticBasis_handle :
    ∃ f : Fin 6 → cocycles (1 : Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ),
      (Matrix.of fun i j : Fin 6 =>
          goldmanPairing isStandardGenerators_torus 1 (f i) (f j)) = symplecticMatrix 6 ∧
        (Matrix.of fun i s : Fin (2 * 3) => IsCassonOrientation.cocycleCoord
          ![Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)]
          (f i).1 s).det < 0 := by
  have h : ∀ e : Fin 3, ((1 / 2) : ℝ) • su2Basis e ∈ su2 :=
    fun e => su2.smul_mem _ (su2Basis_mem e)
  have hX : ∀ i, (![su2Basis 0, 0, su2Basis 1, 0, su2Basis 2, 0] :
      Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) i ∈ su2 := fun i => by
    fin_cases i <;> simp [su2Basis_mem]
  have hY : ∀ i, (![0, ((1 / 2) : ℝ) • su2Basis 0, 0, ((1 / 2) : ℝ) • su2Basis 1, 0,
      ((1 / 2) : ℝ) • su2Basis 2] : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ) i ∈ su2 := fun i => by
    fin_cases i <;> first | exact su2.zero_mem | exact h 0 | exact h 1 | exact h 2
  have hrow : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2)
      (s : Fin (3 + 3)),
      IsCassonOrientation.cocycleCoord
        ![Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)]
        (torusCocycle hX hY).1 s = Fin.append (su2Coord X) (su2Coord Y) s := by
    intro X Y hX hY s
    fin_cases s <;>
      simp [IsCassonOrientation.cocycleCoord, finProdFinEquiv, torusCocycle,
        SymplecticVolumeSanity.torusHom, Fin.divNat, Fin.modNat, Fin.append, Fin.addCases]
  have hs : ∀ e, su2Coord ((2 : ℝ)⁻¹ • su2Basis e) = Pi.single e (2 : ℝ)⁻¹ := fun e => by
    ext t
    fin_cases e <;> fin_cases t <;> simp [su2Coord, su2Basis, su2Mat]
  have hz : su2Coord (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext t
    fin_cases t <;> simp [su2Coord]
  refine ⟨fun i => torusCocycle (hX i) (hY i), ?_, ?_⟩
  · rw [symplecticMatrix_six]
    have hω : ∀ {X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2)
        (hX' : X' ∈ su2) (hY' : Y' ∈ su2),
        goldmanPairing isStandardGenerators_torus 1 (torusCocycle hX hY) (torusCocycle hX' hY') =
          (Matrix.trace (Y * X')).re - (Matrix.trace (X * Y')).re := by
      intro X Y X' Y' hX hY hX' hY'
      simp only [goldmanPairing, torusCocycle, goldmanForm_torus]
      ring
    ext i j
    rw [Matrix.of_apply, hω]
    fin_cases i <;> fin_cases j <;>
      simp [re_trace_su2Basis_mul, Matrix.trace_smul]
  · have hM : (Matrix.of fun i s : Fin (2 * 3) => IsCassonOrientation.cocycleCoord
        ![Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)]
        (torusCocycle (hX i) (hY i)).1 s) =
        !![1, 0, 0, 0, 0, 0; 0, 0, 0, 1 / 2, 0, 0; 0, 1, 0, 0, 0, 0;
          0, 0, 0, 0, 1 / 2, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1 / 2] := by
      ext i s
      rw [Matrix.of_apply, hrow (hX i) (hY i)]
      fin_cases i <;> fin_cases s <;> simp [su2Coord_su2Basis, hs, hz, Fin.append, Fin.addCases]
    rw [hM]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

omit [HasTraceCharts Γ n] in
open SU2Rep.SymplecticVolumeSanity in
/-- Property, `ω` under stabilisation, in every genus: at a meeting point let `Q₁`, `Q₂` be the
tangent spaces of the two loci, of dimension `m = 3 g - 3` each, `A`, `B` the copies of `su(2)` of
the new pair of generators, and `M` the matrix whose rows are bases of `Q₁`, `Q₂`, `A`, `B` in the
coordinates of a positive basis of the old locus of the surface followed by a symplectic basis `f`
of `ω` on the handle.  The stabilised loci have the tangent bases `Q₁, A` and `Q₂, (-1) ^ g • B`.
If the old meeting is positive (`M.det` is a positive multiple of the inverse of the determinant of
`f` in the coordinates of `A`, `B`), the stabilised one is positive: for the surface as the boundary
of the first piece the intersection number does not depend on the splitting.  For the surface as the
boundary of the second piece it changes by `(-1) ^ (g - 1)` (`IsSymplecticOrientation.rev`), and
`(-1) ^ g` times it does not depend on the splitting. -/
theorem exists_symplecticBasis_stabilised (g m : ℕ) (hm : m + 3 = 3 * g) :
    ∃ f : Fin 6 → cocycles (1 : Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ),
      (Matrix.of fun i j : Fin 6 =>
          goldmanPairing isStandardGenerators_torus 1 (f i) (f j)) = symplecticMatrix 6 ∧
        ∀ (M : Matrix (Fin m ⊕ (Fin (m + 3) ⊕ Fin 3)) (Fin m ⊕ (Fin (m + 3) ⊕ Fin 3)) ℝ) (D : ℝ),
          0 < D →
          M.det = D * ((Matrix.of fun i s : Fin (2 * 3) => IsCassonOrientation.cocycleCoord
            ![Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)]
            (f i).1 s).det)⁻¹ →
          0 < (Matrix.of fun i j => Sum.elim (fun _ => (1 : ℝ))
              (Sum.elim (fun _ => 1) fun _ => (-1) ^ g) i *
            M.submatrix (Equiv.sumCongr (Equiv.refl _)
              (Equiv.sumCongr (finRotate (m + 3) ^ m) (Equiv.refl _))) id i j).det := by
  obtain ⟨f, hf, hdet⟩ := exists_symplecticBasis_handle
  refine ⟨f, hf, fun M D hD hM => ?_⟩
  rw [Matrix.det_mul_column, Matrix.det_permute, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_sumCongr, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hM' : M.det < 0 := hM ▸ mul_neg_of_pos_of_neg hD (inv_lt_zero.2 hdet)
  have hodd : Odd (g * 3 + (m + 2) * m) := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨k, rfl⟩ := he
      refine Odd.add_even ?_ (Even.mul_left ⟨k, rfl⟩ _)
      exact Nat.odd_iff.2 (by omega)
    · obtain ⟨k, rfl⟩ := ho
      refine Even.add_odd (Nat.even_iff.2 (by omega)) ?_
      exact (Nat.odd_iff.2 (by omega)).mul ⟨k, rfl⟩
  have h := hodd.neg_one_pow (α := ℝ)
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_mul, ← pow_mul, map_pow, sign_finRotate,
    Equiv.Perm.sign_refl, mul_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← pow_add, show m + 3 - 1 = m + 2 by omega, h]
  linarith

end Symplectic

/-! ### The symplectic orientation: the surface of genus two -/

section SymplecticGenusTwo

open SU2Rep hiding cocycleCoord
open Matrix

/-- The matrix `symplecticMatrix 6` is the matrix `Casson.darbouxMatrix` with real entries. -/
theorem symplecticMatrix_six_eq_darbouxMatrix :
    symplecticMatrix 6 = darbouxMatrix.map (Int.castRingHom ℝ) := by
  rw [symplecticMatrix_six]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [darbouxMatrix]

/-- Value, the top power of the form: on a symplectic basis `v 0, …, v 5` of a space of dimension
six the third power `ω ∧ ω ∧ ω`, written as the sum over all permutations `σ` of the signed
products `ω (v (σ 0), v (σ 1)) * ω (v (σ 2), v (σ 3)) * ω (v (σ 4), v (σ 5))`
(`Matrix.pairSum`), has the value `48 = 2 ^ 3 * 3!`: it is positive. -/
theorem pairSum_symplecticMatrix_six : Matrix.pairSum (symplecticMatrix 6) = 48 := by
  rw [symplecticMatrix_six_eq_darbouxMatrix, Matrix.pairSum_map, pairSum_darbouxMatrix]
  simp

variable (ρ : SU2Rep.SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ)

/-- Real example: the group of the closed surface of genus two has the representation
`a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i` by quaternion units, and it is irreducible. -/
theorem exists_quaternionRep_mem_irreducibleLocus :
    ∃ ρ : SU2Rep.SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ,
      (ρ (surfaceA 0) = diagI ∧ ρ (surfaceB 0) = rotJ ∧ ρ (surfaceA 1) = rotJ ∧
        ρ (surfaceB 1) = diagI) ∧ RepSpace.mk ρ ∈ irreducibleLocus (SU2Rep.SurfaceGroup 2) := by
  obtain ⟨ρ, h⟩ := exists_quaternionRep_surfaceGroup_two
  refine ⟨ρ, h, ?_⟩
  rw [mk_mem_irreducibleLocus_iff]
  refine (forall_invariant_iff_exists_not_commute _).2 ⟨surfaceA 0, surfaceB 0, ?_⟩
  rw [h.1, h.2.1]
  exact diagI_mul_rotJ_ne_rotJ_mul_diagI

/-- Value, the choice of the symplectic basis does not matter: at a representation of the group
of the closed surface of genus two with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`, on every
symplectic basis of crossed homomorphisms the derivatives of the trace functions of
`a 0 * a 1`, `a 0 * b 0`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` have determinant
`8`. -/
theorem det_traceDeriv_of_symplectic_surfaceGroup_two
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) (f : Fin 6 → cocycles ρ)
    (hf : (Matrix.of fun i j : Fin 6 =>
      goldmanPairing isStandardGenerators_surface ρ (f i) (f j)) = symplecticMatrix 6) :
    Matrix.det (Matrix.of fun i j : Fin 6 => traceDeriv ρ
      (![surfaceA 0 * surfaceA 1, surfaceA 0 * surfaceB 0, surfaceB 0, surfaceA 0,
        surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1] i)
      (f j)) = 8 := by
  exact (det_re_trace_of_symplectic_quaternion surfaceA surfaceB ρ ha0 hb0 ha1 hb1
    commutatorProd_surfaceA_surfaceB (u := fun j => (f j).1) (fun j => (f j).2)
    (hf.trans symplecticMatrix_six_eq_darbouxMatrix)).2

/-- Value, the sign of the symplectic orientation in genus two: at a representation of the group
of the closed surface of genus two with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`, the trace
functions of `a 0 * a 1`, `a 0 * b 0`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1`, in
this order, form a positively oriented system of coordinates for the symplectic orientation.
For the presentation of the group by its relator they are positively oriented when the first two are
exchanged (`exists_isPositiveTraceFrame_surfaceGroup_two`): in genus two the two orientations are
opposite.
The value depends on the sign of the cup product, on the order of the two members of a pair of
a symplectic basis and on the order of the two generators of a handle: each of these changes
reverses the orientation in dimension six. -/
theorem isPositiveSymplecticFrame_surfaceGroup_two
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) :
    IsPositiveSymplecticFrame isStandardGenerators_surface ρ
      ![surfaceA 0 * surfaceA 1, surfaceA 0 * surfaceB 0, surfaceB 0, surfaceA 0,
        surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1] := by
  obtain ⟨u, hu, hG⟩ := exists_symplectic_frame_surfaceGroup_two ρ ha0 hb0 ha1 hb1
  have hf : (Matrix.of fun i j : Fin 6 => goldmanPairing isStandardGenerators_surface ρ
      (⟨u i, hu i⟩ : cocycles ρ) ⟨u j, hu j⟩) = symplecticMatrix 6 :=
    hG.trans symplecticMatrix_six_eq_darbouxMatrix.symm
  refine ⟨fun j => ⟨u j, hu j⟩, hf, ?_⟩
  rw [det_traceDeriv_of_symplectic_surfaceGroup_two ρ ha0 hb0 ha1 hb1 _ hf]
  norm_num

/-- Non-example, the order of the trace functions: at the same representation the trace
functions of `a 0 * b 0`, `a 0 * a 1`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1`, the
first two exchanged, do not form a positively oriented system of coordinates for the symplectic
orientation: on every symplectic basis their derivatives have determinant `-8`. -/
theorem not_isPositiveSymplecticFrame_surfaceGroup_two
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) :
    ¬ IsPositiveSymplecticFrame isStandardGenerators_surface ρ
      ![surfaceA 0 * surfaceB 0, surfaceA 0 * surfaceA 1, surfaceB 0, surfaceA 0,
        surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1] := by
  rintro ⟨f, hf, hpos⟩
  have h := (det_re_trace_of_symplectic_quaternion surfaceA surfaceB ρ ha0 hb0 ha1 hb1
    commutatorProd_surfaceA_surfaceB (u := fun j => (f j).1) (fun j => (f j).2)
    (hf.trans symplecticMatrix_six_eq_darbouxMatrix)).1
  exact absurd (hpos.trans_eq h) (by norm_num)

/-- Real example: the irreducible locus of the group of the closed surface of genus two is a
smooth manifold of dimension six in trace coordinates, and it is not empty. -/
theorem hasTraceCharts_surfaceGroup_two :
    HasTraceCharts (SU2Rep.SurfaceGroup 2) 6 ∧
      (irreducibleLocus (SU2Rep.SurfaceGroup 2)).Nonempty := by
  obtain ⟨ρ, -, hρ⟩ := exists_quaternionRep_mem_irreducibleLocus
  exact ⟨isStandardGenerators_surface.hasTraceCharts, _, hρ⟩

/-- The manifold structure of the irreducible locus of the group of the closed surface of genus
two, for the statements below. -/
local instance : HasTraceCharts (SU2Rep.SurfaceGroup 2) 6 :=
  hasTraceCharts_surfaceGroup_two.1

variable {o : Manifold.Orientation (𝓡 6) (irreducibleLocus (SU2Rep.SurfaceGroup 2))}

/-- Property, the orientation of the relator, in every genus: at every irreducible representation
trace functions are positively oriented for the symplectic orientation exactly when, after a
permutation of sign `(-1) ^ (g + 1)`, they are so for the locus as the level set of the product of
commutators `SU(2) ^ (2 g) → SU(2)` modulo conjugation. -/
theorem isPositiveSymplecticFrame_iff_isPositiveTraceFrame {Γ F : Type*} [Group Γ] [Group F]
    {g n : ℕ} (hn : n + 6 = 6 * g) {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {σ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hσ : IsIrreducible σ)
    (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ} (ha : ∀ i, p (evenTerms c i) = a i)
    (hb : ∀ i, p (oddTerms c i) = b i) {π : Equiv.Perm (Fin n)}
    (hπ : Equiv.Perm.sign π = (-1) ^ (g + 1)) (γ : Fin n → Γ) :
    IsPositiveSymplecticFrame hab σ γ ↔
      IsPositiveTraceFrame c (fun _ : Fin 1 => commutatorWord c) p σ (γ ∘ π) :=
  HeegaardSign.isPositiveSymplecticFrame_iff_isPositiveTraceFrame hn hab hσ c ha hb hπ γ

/-- Real example, existence in genus two: the irreducible locus of the group of the closed surface
of genus two, a manifold of dimension six that is not empty, has exactly one symplectic
orientation for its standard generators. -/
theorem existsUnique_isSymplecticOrientation_surfaceGroup_two :
    (irreducibleLocus (SU2Rep.SurfaceGroup 2)).Nonempty ∧
      ∃! o : Manifold.Orientation (𝓡 6) (irreducibleLocus (SU2Rep.SurfaceGroup 2)),
        IsSymplecticOrientation surfaceA surfaceB o := by
  refine ⟨hasTraceCharts_surfaceGroup_two.2, ?_⟩
  have : HasTraceCharts (SU2Rep.SurfaceGroup 2) (6 * 2 - 6) := hasTraceCharts_surfaceGroup_two.1
  obtain ⟨o, ho⟩ := Casson.exists_isSymplecticOrientation (g := 2) isStandardGenerators_surface
  exact ⟨o, ho, fun o' ho' => IsSymplecticOrientation.eq ho' ho⟩

/-- Non-example, genus two: on the locus of the group of the closed surface of genus two, a
manifold of dimension six that is not empty, the reverse of a symplectic orientation is not a
symplectic orientation. -/
theorem IsSymplecticOrientation.not_neg_surfaceGroup_two
    (h : IsSymplecticOrientation surfaceA surfaceB o) :
    ¬ IsSymplecticOrientation surfaceA surfaceB (-o) :=
  IsSymplecticOrientation.not_neg h hasTraceCharts_surfaceGroup_two.2

/-- Value, the symplectic orientation in genus two: for a symplectic orientation of the
irreducible locus of the group of the closed surface of genus two, a manifold of dimension six
in trace coordinates, the map to `ℝ⁶` given by the trace functions of `a 0 * a 1`, `a 0 * b 0`,
`b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` preserves orientation at the class of a
representation with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`. -/
theorem IsSymplecticOrientation.preservesAt_surfaceGroup_two
    (h : IsSymplecticOrientation surfaceA surfaceB o)
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) (hρ : RepSpace.mk ρ ∈ irreducibleLocus (SU2Rep.SurfaceGroup 2)) :
    o.PreservesAt (Manifold.Orientation.euclidean 6)
      (traceCoord ![surfaceA 0 * surfaceA 1, surfaceA 0 * surfaceB 0, surfaceB 0, surfaceA 0,
        surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1])
      ⟨RepSpace.mk ρ, hρ⟩ :=
  IsSymplecticOrientation.preservesAt h hρ
    (isPositiveSymplecticFrame_surfaceGroup_two ρ ha0 hb0 ha1 hb1)

/-- Value, the symplectic orientation in genus two: with the first two trace functions
exchanged, the map to `ℝ⁶` given by the trace functions of `a 0 * b 0`, `a 0 * a 1`, `b 0`,
`a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` reverses orientation at the same class. -/
theorem IsSymplecticOrientation.preservesAt_neg_surfaceGroup_two
    (h : IsSymplecticOrientation surfaceA surfaceB o)
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) (hρ : RepSpace.mk ρ ∈ irreducibleLocus (SU2Rep.SurfaceGroup 2)) :
    o.PreservesAt (-Manifold.Orientation.euclidean 6)
      (traceCoord ![surfaceA 0 * surfaceB 0, surfaceA 0 * surfaceA 1, surfaceB 0, surfaceA 0,
        surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1])
      ⟨RepSpace.mk ρ, hρ⟩ := by
  have h1 := IsSymplecticOrientation.preservesAt_surfaceGroup_two ρ h ha0 hb0 ha1 hb1 hρ
  have hγ : (![surfaceA 0 * surfaceA 1, surfaceA 0 * surfaceB 0, surfaceB 0, surfaceA 0,
      surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1] :
      Fin 6 → SU2Rep.SurfaceGroup 2) =
      ![surfaceA 0 * surfaceB 0, surfaceA 0 * surfaceA 1, surfaceB 0, surfaceA 0,
        surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1] ∘
          Equiv.swap (0 : Fin 6) 1 := by
    funext k
    fin_cases k <;> rfl
  have hcomp : ∀ γ : Fin 6 → SU2Rep.SurfaceGroup 2, traceCoord γ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 6) 1)) ∘
        traceCoord (γ ∘ Equiv.swap (0 : Fin 6) 1) := by
    intro γ
    funext x
    ext k
    simp [traceCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [hγ] at h1
  have h2 := (euclidean_preservesAt_neg_swap (by decide : (0 : Fin 6) ≠ 1) _).comp h1
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin 6) 1)).differentiable.differentiableAt.mdifferentiableAt
    ((TraceChartsSanity.contMDiff_traceCoord _).mdifferentiableAt (by simp))
  rwa [← hcomp] at h2

/-- Value, with nothing assumed: some orientation of the locus of the group of the closed surface
of genus two is symplectic, and for it the trace functions of `a 0 * a 1`, `a 0 * b 0`, `b 0`,
`a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` preserve orientation at the class of a representation
by quaternion units. -/
theorem exists_preservesAt_surfaceGroup_two :
    ∃ (o : Manifold.Orientation (𝓡 6) (irreducibleLocus (SU2Rep.SurfaceGroup 2)))
      (σ : SU2Rep.SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ)
      (hσ : RepSpace.mk σ ∈ irreducibleLocus (SU2Rep.SurfaceGroup 2)),
      (σ (surfaceA 0) = diagI ∧ σ (surfaceB 0) = rotJ ∧ σ (surfaceA 1) = rotJ ∧
        σ (surfaceB 1) = diagI) ∧ IsSymplecticOrientation surfaceA surfaceB o ∧
        o.PreservesAt (Manifold.Orientation.euclidean 6)
          (traceCoord ![surfaceA 0 * surfaceA 1, surfaceA 0 * surfaceB 0, surfaceB 0, surfaceA 0,
            surfaceA 0 * surfaceB 0 * surfaceA 1, surfaceA 0 * surfaceB 0 * surfaceB 1])
          ⟨RepSpace.mk σ, hσ⟩ := by
  obtain ⟨-, o, ho, -⟩ := existsUnique_isSymplecticOrientation_surfaceGroup_two
  obtain ⟨σ, ⟨ha0, hb0, ha1, hb1⟩, hσ⟩ := exists_quaternionRep_mem_irreducibleLocus
  exact ⟨o, σ, hσ, ⟨ha0, hb0, ha1, hb1⟩, ho,
    IsSymplecticOrientation.preservesAt_surfaceGroup_two σ ho ha0 hb0 ha1 hb1 hσ⟩

end SymplecticGenusTwo

/-! ### The notion -/

section Notion

/-- The irreducible locus of the `SU(2)`-representation space of the fundamental group of `H` at
the base point `x₀`. -/
abbrev Locus {M : Type*} [TopologicalSpace M] (H : Set M) (x₀ : M) (h : x₀ ∈ H) :
    Set (SU2Rep.RepSpace (FundamentalGroup ↥H ⟨x₀, h⟩)) :=
  SU2Rep.irreducibleLocus (FundamentalGroup ↥H ⟨x₀, h⟩)

/-- The type of the first two orientation arguments of the notion, for a piece `H` of a
splitting of genus `g`: an orientation of the irreducible locus of the fundamental group of `H`
at `x₀`, for its structure of a manifold of dimension `3 g - 3` in trace
coordinates. -/
abbrev PieceOrientation {M : Type*} [TopologicalSpace M] (g : ℕ) (H : Set M) (x₀ : M)
    (h : x₀ ∈ H) [SU2Rep.HasTraceCharts (FundamentalGroup ↥H ⟨x₀, h⟩) (3 * g - 3)] : Type _ :=
    Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus (FundamentalGroup ↥H ⟨x₀, h⟩))

/-- The type of the third orientation argument of the notion, for a surface `S` of genus `g`: an
orientation of the irreducible locus of the fundamental group of `S` at `x₀`, for
its structure of a manifold of dimension `6 g - 6` in trace coordinates. -/
abbrev SurfaceOrientation {M : Type*} [TopologicalSpace M] (g : ℕ) (S : Set M) (x₀ : M)
    (h : x₀ ∈ S) [SU2Rep.HasTraceCharts (FundamentalGroup ↥S ⟨x₀, h⟩) (6 * g - 6)] : Type _ :=
    Manifold.Orientation (𝓡 (6 * g - 6)) (SU2Rep.irreducibleLocus (FundamentalGroup ↥S ⟨x₀, h⟩))

/-- The orientation `o` is induced by the free basis `x`: by the presentation with the
generators `x` and no relator. -/
abbrev IsFreeBasisOrientation {Γ : Type*} [Group Γ] {m n : ℕ} [SU2Rep.HasTraceCharts Γ n]
    (x : FreeGroupBasis (Fin m) Γ) (o : Manifold.Orientation (𝓡 n) (SU2Rep.irreducibleLocus Γ)) :
    Prop :=
  IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id Γ) o

/-- A marking of genus `g` of the pair `(H₁, H₂)` in `M`, oriented by `o`, with base point `x₀`,
bundled: a chart, the boundary circle of its disc on the surface and free bases of the
fundamental groups of the surface minus the disc and of `H₁`, `H₂`, which together form a marking
in the sense of `IsCassonOrientation.IsMarking`. -/
structure Marking {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (g : ℕ) (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M) (x₀ : M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) where
  /-- The chart of the marking. -/
  ψ : EuclideanSpace ℝ (Fin 3) → M
  /-- The base point lies on the surface outside the open unit disc of the chart. -/
  mem : x₀ ∈ puncturedSurface H₁ H₂ ψ
  /-- The boundary circle of the disc. -/
  ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))
  /-- The free basis of the group of the surface minus the disc. -/
  c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, mem⟩)
  /-- The free basis of the group of the first piece. -/
  x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)
  /-- The free basis of the group of the second piece. -/
  x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)
  /-- The data form a marking. -/
  isMarking : IsMarking o H₁ H₂ x₀ hx₀ ψ mem ℓ c x₁ x₂

/-- The map from the group of the surface minus the disc of a marking to the group of the
surface, induced by the inclusion. -/
noncomputable abbrev Marking.toSurface {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂}
    (m : Marking g o H₁ H₂ x₀ hx₀) :
    FundamentalGroup ↥(puncturedSurface H₁ H₂ m.ψ) ⟨x₀, m.mem⟩ →*
      FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩ :=
  FundamentalGroup.map
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, m.mem⟩

/-- The smoothness of the loci of the two pieces, which the notion uses, holds as soon as a
marking exists: the groups of the pieces are free of rank `g`, so their irreducible loci are
smooth manifolds of dimension `3 g - 3` in trace coordinates. -/
theorem Marking.hasTraceCharts_pieces {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂}
    (m : Marking g o H₁ H₂ x₀ hx₀) :
    SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3) ∧
      SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3) :=
  ⟨SU2Rep.hasTraceCharts_of_freeGroupBasis_fin m.x₁,
    SU2Rep.hasTraceCharts_of_freeGroupBasis_fin m.x₂⟩

/-- The smoothness of the locus of the surface, which the notion uses, holds as soon as the
basis of a marking gives standard generators of the group of the surface: its irreducible locus
is then a smooth manifold of dimension `6 g - 6` in trace coordinates. -/
theorem Marking.hasTraceCharts_surface {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂}
    (m : Marking g o H₁ H₂ x₀ hx₀)
    (h : SU2Rep.IsStandardGenerators (fun i => m.toSurface (evenTerms m.c i))
      (fun i => m.toSurface (oddTerms m.c i))) :
    SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6) :=
  h.hasTraceCharts

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ H₁ ∩ H₂}

/-- Property, the smooth structures: for every Heegaard splitting of genus `g` the irreducible
loci of the two pieces are smooth manifolds of dimension `3 g - 3` and that of the surface is one
of dimension `6 g - 6`, in trace coordinates.  These are the structures of the conventions. -/
theorem hasTraceCharts_of_isHeegaardSplitting (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3) ∧
      SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3) ∧
      SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6) :=
  ⟨hs.hasTraceCharts_fst hx₀.1, hs.hasTraceCharts_snd hx₀.2, hs.hasTraceCharts_inter hx₀⟩


variable
  [t₁ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
  [t₂ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
  [tS : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
  {o₁ : PieceOrientation g H₁ x₀ hx₀.1}
  {o₂ : PieceOrientation g H₂ x₀ hx₀.2}
  {oS : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀}
  {hs : Manifold3.IsHeegaardSplitting g H₁ H₂}

/-- Property: Casson's conventions need a marking: an adapted chart with the base point on the
surface outside its disc, the boundary circle of the disc and standard bases of the three
fundamental groups; so the groups of the two pieces are free of rank `g`. -/
theorem IsCassonOrientation.nonempty_marking
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    Nonempty (Marking g o H₁ H₂ x₀ hx₀) := by
  obtain ⟨-, ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩, -⟩ := h
  exact ⟨⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩⟩

/-- Property, the setting: Casson's conventions are conventions for integral homology spheres:
the manifold is closed and connected, and its first homology group is trivial. -/
theorem IsCassonOrientation.isIntegralHomologySphere
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M :=
  h.1

/-- Property: under Casson's conventions the orientation of the locus of the surface is the
symplectic orientation formed with the standard generators of every marking: the images in the
group of the surface of the terms of even index and of the terms of odd index of the basis `c`. -/
theorem IsCassonOrientation.isSymplecticOrientation_surface
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) (m : Marking g o H₁ H₂ x₀ hx₀) :
    IsSymplecticOrientation (fun i => m.toSurface (evenTerms m.c i))
      (fun i => m.toSurface (oddTerms m.c i)) oS := by
  obtain ⟨-, -, hall⟩ := h
  exact (hall m.ψ m.mem m.ℓ m.c m.x₁ m.x₂ m.isMarking).2

/-- Property: under Casson's conventions the basis of every marking gives standard generators
of the group of the surface: the images of `c 0, c 2, …` and of `c 1, c 3, …`. -/
theorem IsCassonOrientation.isStandardGenerators_surface
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) (m : Marking g o H₁ H₂ x₀ hx₀) :
    SU2Rep.IsStandardGenerators (fun i => m.toSurface (evenTerms m.c i))
      (fun i => m.toSurface (oddTerms m.c i)) := by
  exact (IsCassonOrientation.isSymplecticOrientation_surface h m).1

/-- Property, the orientation of the locus of the surface by the relator: for every marking the
presentation of the group of the surface by the basis of the punctured surface and the product of
commutators induces `oS` in odd genus and `-oS` in even genus, so the map `SU(2) ^ (2 g) → SU(2)`
determines it. -/
theorem IsCassonOrientation.isPresentationOrientation_surface (hg : 1 ≤ g)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) (m : Marking g o H₁ H₂ x₀ hx₀) :
    (Odd g →
        IsPresentationOrientation m.c (fun _ : Fin 1 => commutatorWord m.c) m.toSurface oS) ∧
      (Even g →
        IsPresentationOrientation m.c (fun _ : Fin 1 => commutatorWord m.c) m.toSurface (-oS)) := by
  have e := isSymplecticOrientation_iff_isPresentationOrientation (o := oS) (by omega) m.c
    m.toSurface (fun _ => rfl) fun _ => rfl
  have hS := IsCassonOrientation.isSymplecticOrientation_surface h m
  exact ⟨fun hg => (e.1 hg).1 hS, fun hg => (e.2 hg).1 hS⟩

/-- Property: under Casson's conventions the orientations of the loci of the two pieces are
induced by the free bases of every marking, or both their reverses are. -/
theorem IsCassonOrientation.isPresentationOrientation_pieces
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) (m : Marking g o H₁ H₂ x₀ hx₀) :
    IsFreeBasisOrientation m.x₁ o₁ ∧ IsFreeBasisOrientation m.x₂ o₂ ∨
      IsFreeBasisOrientation m.x₁ (-o₁) ∧ IsFreeBasisOrientation m.x₂ (-o₂) := by
  obtain ⟨-, -, hall⟩ := h
  exact (hall m.ψ m.mem m.ℓ m.c m.x₁ m.x₂ m.isMarking).1

/-- Property: under Casson's conventions the group of the surface has the standard presentation
by `2 g` generators and one relator: the group of the surface minus a disc has a free basis `c`
with `2 g` elements, it maps onto the group of the surface, and the kernel is normally generated
by the product of the commutators of consecutive elements of `c`. -/
theorem IsCassonOrientation.exists_presentation
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
      (c : FreeGroupBasis (Fin (2 * g))
        (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)),
      Function.Surjective (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, hψ⟩) ∧
      (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
          ⟨x₀, hψ⟩).ker = Subgroup.normalClosure {commutatorWord c} := by
  obtain ⟨m⟩ := IsCassonOrientation.nonempty_marking h
  exact ⟨m.ψ, m.mem, m.c, (isStandardGenerators_evenTerms_oddTerms_iff m.c m.toSurface).1
    (IsCassonOrientation.isStandardGenerators_surface h m)⟩

/-- Property, the ambiguity of the conventions: if a triple of orientations follows Casson's
conventions, so does the triple with the orientations of the loci of both pieces reversed. -/
theorem IsCassonOrientation.neg_neg (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs (-o₁) (-o₂) oS := by
  obtain ⟨hM, hmark, hall⟩ := h
  refine ⟨hM, hmark,
    fun ψ hψ ℓ c x₁ x₂ hm => ⟨?_, (hall ψ hψ ℓ c x₁ x₂ hm).2⟩⟩
  rcases (hall ψ hψ ℓ c x₁ x₂ hm).1 with h12 | h12
  · refine Or.inr ?_
    rw [Manifold.Orientation.neg_neg, Manifold.Orientation.neg_neg]
    exact h12
  · exact Or.inl h12

/-- Property, uniqueness: Casson's conventions fix the orientation of the locus of the surface,
and they fix the orientations of the loci of the two pieces up to reversing both.  This holds in
every genus: a triple is tested against every marking, so no choice of a marking enters. -/
theorem IsCassonOrientation.eq_or_eq_neg
    {o₁' : PieceOrientation g H₁ x₀ hx₀.1}
    {o₂' : PieceOrientation g H₂ x₀ hx₀.2}
    {oS' : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀}
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (h' : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁' o₂' oS') :
    oS' = oS ∧ (o₁' = o₁ ∧ o₂' = o₂ ∨ o₁' = -o₁ ∧ o₂' = -o₂) := by
  obtain ⟨m⟩ := IsCassonOrientation.nonempty_marking h
  refine ⟨IsSymplecticOrientation.eq
    (IsCassonOrientation.isSymplecticOrientation_surface h' m)
    (IsCassonOrientation.isSymplecticOrientation_surface h m), ?_⟩
  rcases IsCassonOrientation.isPresentationOrientation_pieces h m with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases IsCassonOrientation.isPresentationOrientation_pieces h' m with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
  · exact Or.inl ⟨IsPresentationOrientation.eq b₁ a₁, IsPresentationOrientation.eq b₂ a₂⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← IsPresentationOrientation.eq b₁ a₁, Manifold.Orientation.neg_neg]
    · rw [← IsPresentationOrientation.eq b₂ a₂, Manifold.Orientation.neg_neg]
  · exact Or.inr ⟨IsPresentationOrientation.eq b₁ a₁, IsPresentationOrientation.eq b₂ a₂⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← Manifold.Orientation.neg_neg o₁', IsPresentationOrientation.eq b₁ a₁,
        Manifold.Orientation.neg_neg]
    · rw [← Manifold.Orientation.neg_neg o₂', IsPresentationOrientation.eq b₂ a₂,
        Manifold.Orientation.neg_neg]

/-- Property, the ambiguity is harmless: the intersection number of two maps from the loci of
the two pieces to the locus of the surface is the same for any two triples of orientations that
follow Casson's conventions. -/
theorem IsCassonOrientation.intersectionNumber_eq
    {o₁' : PieceOrientation g H₁ x₀ hx₀.1}
    {o₂' : PieceOrientation g H₂ x₀ hx₀.2}
    {oS' : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀}
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (h' : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁' o₂' oS')
    (f₁ : Locus H₁ x₀ hx₀.1 → Locus (H₁ ∩ H₂) x₀ hx₀)
    (f₂ : Locus H₂ x₀ hx₀.2 → Locus (H₁ ∩ H₂) x₀ hx₀) :
    Manifold.intersectionNumber o₁' o₂' oS' f₁ f₂ = Manifold.intersectionNumber o₁ o₂ oS f₁ f₂ := by
  obtain ⟨eS, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := IsCassonOrientation.eq_or_eq_neg h h'
  · rw [eS, e₁, e₂]
  · rw [eS, e₁, e₂, Manifold.intersectionNumber_neg_left,
      Manifold.intersectionNumber_neg_right, _root_.neg_neg]

/-- Property: a group with a free basis of at least two elements has an irreducible
representation in `SU(2)`: the first two elements of the basis go to the quaternion units `i`
and `j` and the others to `1`. -/
theorem nonempty_irreducibleLocus_of_freeGroupBasis {n : ℕ} {Γ : Type*} [Group Γ]
    (x : FreeGroupBasis (Fin n) Γ) (hn : 2 ≤ n) : (SU2Rep.irreducibleLocus Γ).Nonempty := by
  refine ⟨SU2Rep.RepSpace.mk (x.lift fun k : Fin n => if k.1 = 0 then SU2Rep.diagI else
    if k.1 = 1 then SU2Rep.rotJ else 1), ?_⟩
  rw [SU2Rep.mk_mem_irreducibleLocus_iff]
  refine (SU2Rep.forall_invariant_iff_exists_not_commute _).2
    ⟨x ⟨0, by omega⟩, x ⟨1, by omega⟩, ?_⟩
  have h0 : x.lift (fun k : Fin n => if k.1 = 0 then SU2Rep.diagI else
      if k.1 = 1 then SU2Rep.rotJ else 1) (x ⟨0, by omega⟩) = SU2Rep.diagI := by
    simp [FreeGroupBasis.lift]
  have h1 : x.lift (fun k : Fin n => if k.1 = 0 then SU2Rep.diagI else
      if k.1 = 1 then SU2Rep.rotJ else 1) (x ⟨1, by omega⟩) = SU2Rep.rotJ := by
    simp [FreeGroupBasis.lift]
  rw [h0, h1]
  exact SU2Rep.diagI_mul_rotJ_ne_rotJ_mul_diagI

/-- Value, genus at least two: under Casson's conventions for `g ≥ 2` none of the three loci is
empty.  The groups of the two pieces are free of rank `g`.  The surface group has an irreducible
representation in `SU(2)`, as the group of a closed surface of genus at least two has: in the
presentation of a marking send `c 0` and `c 2` to the quaternion units `i` and `j` and the other
generators to `1`; every commutator of the relator is then trivial. -/
theorem IsCassonOrientation.nonempty_locus (hg : 2 ≤ g)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    (Locus H₁ x₀ hx₀.1).Nonempty ∧ (Locus H₂ x₀ hx₀.2).Nonempty ∧
      (Locus (H₁ ∩ H₂) x₀ hx₀).Nonempty := by
  obtain ⟨m⟩ := IsCassonOrientation.nonempty_marking h
  refine ⟨nonempty_irreducibleLocus_of_freeGroupBasis m.x₁ hg,
    nonempty_irreducibleLocus_of_freeGroupBasis m.x₂ hg, ?_⟩
  obtain ⟨ψ, hψ, c, hsurj, hker⟩ := IsCassonOrientation.exists_presentation h
  set p := FundamentalGroup.map
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
    (⟨x₀, hψ⟩ : ↥(puncturedSurface H₁ H₂ ψ)) with hp
  set f : Fin (2 * g) → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun k =>
    if k.1 = 0 then SU2Rep.diagI else if k.1 = 2 then SU2Rep.rotJ else 1 with hf
  set σ := c.lift f with hσ
  have hσc : ∀ k, σ (c k) = f k := fun k => by simp [σ, FreeGroupBasis.lift]
  have hrel : σ (commutatorWord c) = 1 := by
    rw [map_commutatorWord, commutatorWord]
    apply List.prod_eq_one
    intro a ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    have h1 : (σ ∘ c) ⟨2 * i + 1, by omega⟩ = 1 := by
      rw [Function.comp_apply, hσc, hf]
      have h3 : (2 * (i : ℕ) + 1) ≠ 2 := by omega
      simp [h3]
    show (σ ∘ c) _ * (σ ∘ c) _ * ((σ ∘ c) _)⁻¹ * ((σ ∘ c) _)⁻¹ = 1
    rw [h1]
    simp
  have hle : p.ker ≤ σ.ker := by
    rw [hker]
    exact Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 hrel))
  set ρ := p.liftOfSurjective hsurj ⟨σ, hle⟩ with hρdef
  have hρ : ∀ y, ρ (p y) = σ y := fun y =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨σ, hle⟩ y
  refine ⟨SU2Rep.RepSpace.mk ρ, ?_⟩
  rw [SU2Rep.mk_mem_irreducibleLocus_iff]
  refine (SU2Rep.forall_invariant_iff_exists_not_commute _).2
    ⟨p (c ⟨0, by omega⟩), p (c ⟨2, by omega⟩), ?_⟩
  rw [hρ, hρ, hσc, hσc]
  simp only [hf]
  simpa using SU2Rep.diagI_mul_rotJ_ne_rotJ_mul_diagI

/-- Non-example, genus at least two: the conventions fix the orientation of the locus of the
surface, and those of the loci of the two pieces up to reversing both: a triple that follows them
does so no longer when one of its three orientations alone is reversed. -/
theorem IsCassonOrientation.not_neg (hg : 2 ≤ g)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    ¬ IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs (-o₁) o₂ oS ∧
      ¬ IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ (-o₂) oS ∧
      ¬ IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ (-oS) := by
  obtain ⟨hne₁, hne₂, hneS⟩ := IsCassonOrientation.nonempty_locus hg h
  obtain ⟨m⟩ := IsCassonOrientation.nonempty_marking h
  have key : ¬ IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs (-o₁) o₂ oS := by
    intro h'
    rcases IsCassonOrientation.isPresentationOrientation_pieces h m with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
      rcases IsCassonOrientation.isPresentationOrientation_pieces h' m with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    · exact IsPresentationOrientation.not_neg a₁ hne₁ b₁
    · exact IsPresentationOrientation.not_neg a₂ hne₂ b₂
    · exact IsPresentationOrientation.not_neg b₂ hne₂ a₂
    · rw [Manifold.Orientation.neg_neg] at b₁
      exact IsPresentationOrientation.not_neg b₁ hne₁ a₁
  refine ⟨key, fun h' => ?_, fun h' => IsSymplecticOrientation.not_neg
    (IsCassonOrientation.isSymplecticOrientation_surface h m) hneS
    (IsCassonOrientation.isSymplecticOrientation_surface h' m)⟩
  have h'' := IsCassonOrientation.neg_neg h'
  simp only [Manifold.Orientation.neg_neg] at h''
  exact key h''

omit [T2Space M] t₁ t₂ tS in
/-- Property, change of the marking, the surface: let `i ≠ j` be the two indices of one pair
`2 l`, `2 l + 1`.  The basis `c` of the surface minus the disc of a marking can be changed by the
handle twist that replaces `c j` by `c j * c i`: with the new basis the chart, the loop and the
bases of the two pieces form a marking again, and the new basis gives standard generators of the
group of the surface exactly when the old one does. -/
theorem Marking.exists_handleTwist (m : Marking g o H₁ H₂ x₀ hx₀) {i j : Fin (2 * g)}
    (hij : i ≠ j) (hh : (i : ℕ) / 2 = (j : ℕ) / 2) :
    ∃ c' : FreeGroupBasis (Fin (2 * g))
        (FundamentalGroup ↥(puncturedSurface H₁ H₂ m.ψ) ⟨x₀, m.mem⟩),
      c' j = m.c j * m.c i ∧ (∀ l, l ≠ j → c' l = m.c l) ∧
      IsMarking o H₁ H₂ x₀ hx₀ m.ψ m.mem m.ℓ c' m.x₁ m.x₂ ∧
      (SU2Rep.IsStandardGenerators (fun l => m.toSurface (evenTerms c' l))
          (fun l => m.toSurface (oddTerms c' l)) ↔
        SU2Rep.IsStandardGenerators (fun l => m.toSurface (evenTerms m.c l))
          (fun l => m.toSurface (oddTerms m.c l))) := by
  obtain ⟨c', hj, hk⟩ := m.c.exists_transvection hij
  have hm := m.isMarking
  refine ⟨c', hj, hk, ⟨hm.1, hm.2.1, ?_,
    (isPositiveBasis_transvection_iff m.x₁ m.x₂ _ _ hij hj hk).2 hm.2.2.2⟩, ?_⟩
  · rw [fromPath_symm_polygonLoop, commutatorWord_handleTwist hij hh hj hk]
    exact hm.representsLoop_commutatorWord
  · rw [isStandardGenerators_evenTerms_oddTerms_iff, isStandardGenerators_evenTerms_oddTerms_iff,
      commutatorWord_handleTwist hij hh hj hk]

omit [T2Space M] t₂ tS in
/-- Property, independence of the marking, the first piece: the free basis `x₁` of the group of
the first piece of a marking can be changed by a transvection, which replaces `x₁ j` by
`x₁ j * x₁ i`, `i ≠ j`: with the new basis the data form a marking again, and the new basis
induces the same orientations of the locus of the first piece as the old one. -/
theorem Marking.exists_transvection_left
    (m : Marking g o H₁ H₂ x₀ hx₀) {i j : Fin g} (hij : i ≠ j) :
    ∃ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩),
      x₁' j = m.x₁ j * m.x₁ i ∧ (∀ l, l ≠ j → x₁' l = m.x₁ l) ∧
      IsMarking o H₁ H₂ x₀ hx₀ m.ψ m.mem m.ℓ m.c x₁' m.x₂ ∧
      ∀ o₁ : PieceOrientation g H₁ x₀ hx₀.1,
        IsFreeBasisOrientation x₁' o₁ ↔ IsFreeBasisOrientation m.x₁ o₁ := by
  obtain ⟨x₁', hj, hk⟩ := m.x₁.exists_transvection hij
  have hm := m.isMarking
  exact ⟨x₁', hj, hk, ⟨hm.1, hm.2.1, hm.2.2.1,
    (isPositiveBasis_transvection_left_iff _ m.x₂ _ _ hij hj hk).2 hm.2.2.2⟩,
    fun o₁ => IsPresentationOrientation.transvection_iff hij hj hk⟩

omit [T2Space M] t₁ t₂ tS in
/-- Property, independence of the marking, both pieces: when two elements of the free basis of
the first piece are exchanged, and the two elements with the same indices of the free basis of
the second piece, the data form a marking again: in each half of the homology matrix two rows
are exchanged. -/
theorem Marking.isMarking_swap_swap (m : Marking g o H₁ H₂ x₀ hx₀) {a b : Fin g} (hab : a ≠ b) :
    IsMarking o H₁ H₂ x₀ hx₀ m.ψ m.mem m.ℓ m.c (m.x₁.reindex (Equiv.swap a b))
      (m.x₂.reindex (Equiv.swap a b)) := by
  have hm := m.isMarking
  have h2 := hm.2.2.2
  rw [IsPositiveBasis] at h2
  refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
  rw [IsPositiveBasis, det_homologyMatrix_reindex, Equiv.Perm.sign_swap hab]
  simpa using h2

omit [T2Space M] t₁ t₂ tS in
/-- Non-example: when two elements of the free basis of the first piece alone are exchanged, the
data are no longer a marking: the determinant of the homology matrix changes sign. -/
theorem Marking.not_isMarking_swap_left (m : Marking g o H₁ H₂ x₀ hx₀) {a b : Fin g}
    (hab : a ≠ b) :
    ¬ IsMarking o H₁ H₂ x₀ hx₀ m.ψ m.mem m.ℓ m.c (m.x₁.reindex (Equiv.swap a b)) m.x₂ := by
  intro h
  have h1 := h.2.2.2
  have h2 := m.isMarking.2.2.2
  have hx : m.x₂.reindex (Equiv.refl (Fin g)) = m.x₂ :=
    DFunLike.ext _ _ fun l => by simp [FreeGroupBasis.reindex_apply]
  rw [← hx, IsPositiveBasis, det_homologyMatrix_reindex, Equiv.Perm.sign_swap hab] at h1
  rw [IsPositiveBasis] at h2
  simp only [Equiv.Perm.sign_refl, Units.val_neg, Units.val_one, mul_one, neg_mul, one_mul,
    Left.neg_pos_iff] at h1
  exact lt_asymm h1 h2

/-- Property, both alternatives occur: under Casson's conventions in genus at least two, some
marking induces `o₁` and `o₂`, and some marking induces `-o₁` and `-o₂`: a marking, and the
marking with the first two elements exchanged in each of the bases of the two pieces.  So no
triple of orientations is induced by every marking, and the conventions can fix the orientations
of the loci of the two pieces only up to reversing both. -/
theorem IsCassonOrientation.exists_marking_induced_and_neg
    (hg : 2 ≤ g)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    (∃ m : Marking g o H₁ H₂ x₀ hx₀,
        IsFreeBasisOrientation m.x₁ o₁ ∧ IsFreeBasisOrientation m.x₂ o₂) ∧
      ∃ m : Marking g o H₁ H₂ x₀ hx₀,
        IsFreeBasisOrientation m.x₁ (-o₁) ∧ IsFreeBasisOrientation m.x₂ (-o₂) := by
  obtain ⟨m⟩ := IsCassonOrientation.nonempty_marking h
  have hab : (⟨0, by omega⟩ : Fin g) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hn : 2 ≤ 3 * g - 3 := by omega
  let m' : Marking g o H₁ H₂ x₀ hx₀ :=
    ⟨m.ψ, m.mem, m.ℓ, m.c, m.x₁.reindex (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩),
      m.x₂.reindex (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩), m.isMarking_swap_swap hab⟩
  rcases IsCassonOrientation.isPresentationOrientation_pieces h m with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨m, h1, h2⟩, m', ?_, ?_⟩
    · refine (isPresentationOrientation_reindex_swap_iff hn hab).2 ?_
      rwa [Manifold.Orientation.neg_neg]
    · refine (isPresentationOrientation_reindex_swap_iff hn hab).2 ?_
      rwa [Manifold.Orientation.neg_neg]
  · exact ⟨⟨m', (isPresentationOrientation_reindex_swap_iff hn hab).2 h1,
      (isPresentationOrientation_reindex_swap_iff hn hab).2 h2⟩, m, h1, h2⟩

omit [T2Space M] in
/-- Real example, any genus: for a marking whose basis gives standard generators of the group of
the surface there is exactly one orientation of each locus of a piece induced by the free basis
of that piece, and exactly one symplectic orientation of the locus of the surface. -/
theorem Marking.exists_orientations (m : Marking g o H₁ H₂ x₀ hx₀)
    (h : SU2Rep.IsStandardGenerators (fun i => m.toSurface (evenTerms m.c i))
      (fun i => m.toSurface (oddTerms m.c i))) :
    (∃! o₁ : PieceOrientation g H₁ x₀ hx₀.1, IsFreeBasisOrientation m.x₁ o₁) ∧
      (∃! o₂ : PieceOrientation g H₂ x₀ hx₀.2, IsFreeBasisOrientation m.x₂ o₂) ∧
      ∃! oS : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀,
        IsSymplecticOrientation (fun i => m.toSurface (evenTerms m.c i))
          (fun i => m.toSurface (oddTerms m.c i)) oS := by
  obtain ⟨o₁, h₁⟩ := Casson.exists_isPresentationOrientation m.x₁
  obtain ⟨o₂, h₂⟩ := Casson.exists_isPresentationOrientation m.x₂
  obtain ⟨oS, hS⟩ := Casson.exists_isSymplecticOrientation h
  exact ⟨⟨o₁, h₁, fun _ h' => IsPresentationOrientation.eq h' h₁⟩,
    ⟨o₂, h₂, fun _ h' => IsPresentationOrientation.eq h' h₂⟩,
    oS, hS, fun _ h' => IsSymplecticOrientation.eq h' hS⟩

omit [T2Space M] tS in
/-- Non-example, the alternative is needed: when a marking of genus at least two exists, no
orientation of the locus of the first piece is induced by the free bases of all markings, and
none of the locus of the second piece is.  A convention that asks for this, without the
possibility of reversing both orientations, would be satisfied by no triple. -/
theorem Marking.not_exists_induced_by_all (m : Marking g o H₁ H₂ x₀ hx₀) (hg : 2 ≤ g) :
    (¬ ∃ o₁ : PieceOrientation g H₁ x₀ hx₀.1,
        ∀ m' : Marking g o H₁ H₂ x₀ hx₀, IsFreeBasisOrientation m'.x₁ o₁) ∧
      ¬ ∃ o₂ : PieceOrientation g H₂ x₀ hx₀.2,
        ∀ m' : Marking g o H₁ H₂ x₀ hx₀, IsFreeBasisOrientation m'.x₂ o₂ := by
  have hab : (⟨0, by omega⟩ : Fin g) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hn : 2 ≤ 3 * g - 3 := by omega
  let m' : Marking g o H₁ H₂ x₀ hx₀ :=
    ⟨m.ψ, m.mem, m.ℓ, m.c, m.x₁.reindex (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩),
      m.x₂.reindex (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩), m.isMarking_swap_swap hab⟩
  constructor
  · rintro ⟨o₁, h⟩
    exact IsPresentationOrientation.not_neg (h m)
      (nonempty_irreducibleLocus_of_freeGroupBasis m.x₁ hg)
      ((isPresentationOrientation_reindex_swap_iff hn hab).1 (h m'))
  · rintro ⟨o₂, h⟩
    exact IsPresentationOrientation.not_neg (h m)
      (nonempty_irreducibleLocus_of_freeGroupBasis m.x₂ hg)
      ((isPresentationOrientation_reindex_swap_iff hn hab).1 (h m'))

/-- Property, the quantifier over all markings is satisfiable in every genus: for a splitting of
an integral homology sphere whose surface is covered by adapted charts, one marking with standard
generators gives a triple of orientations that follows the conventions for every marking, whatever
its chart and its three bases. -/
theorem Marking.exists_isCassonOrientation (m : Marking g o H₁ H₂ x₀ hx₀)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hcov : ∀ y ∈ H₁ ∩ H₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o H₁ H₂ χ ∧ y ∈ Set.range χ)
    (h : SU2Rep.IsStandardGenerators (fun i => m.toSurface (evenTerms m.c i))
      (fun i => m.toSurface (oddTerms m.c i))) :
    ∃ (o₁ : PieceOrientation g H₁ x₀ hx₀.1) (o₂ : PieceOrientation g H₂ x₀ hx₀.2)
      (oS : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀),
      IsCassonOrientation g o H₁ H₂ x₀ hx₀ hH o₁ o₂ oS :=
  Casson.exists_isCassonOrientation_of_marking hM hH hcov m.isMarking h

omit [T2Space M] t₁ t₂ tS in
/-- Non-example, the direction of the boundary circle: the loop of a marking is never the
boundary circle of the disc of its chart run the other way, `z ↦ ψ (Re z, Im z, 0)`. -/
theorem Marking.loop_ne_reversed (m : Marking g o H₁ H₂ x₀ hx₀) :
    ¬ ∀ z : Circle, (m.ℓ z : M) = m.ψ !₂[(z : ℂ).re, (z : ℂ).im, 0] := by
  intro hℓ
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h1 := (m.isMarking.2.1 (Circle.exp (Real.pi / 2))).symm.trans
    (hℓ (Circle.exp (Real.pi / 2)))
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1)
    (m.isMarking.1.1.injective h1)
  simp [hI] at h2
  linarith

omit [T2Space M] in
/-- Convention, a marking of genus one in the language of loops: if the basis of the group of
the punctured surface consists of the classes of two loops `a`, `b`, then the loop that runs `b`
backwards, then `a` backwards, then `b`, then `a` is, after a change of base point along a path
`q`, homotopic to the boundary circle of the marking, `t ↦ ψ (cos 2πt, -sin 2πt, 0)`, which runs
clockwise in the first two coordinates of the chart. -/
theorem Marking.commutator_loop (m : Marking 1 o H₁ H₂ x₀ hx₀)
    (a b : Path (⟨x₀, m.mem⟩ : ↥(puncturedSurface H₁ H₂ m.ψ)) ⟨x₀, m.mem⟩)
    (ha : m.c 0 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
    (hb : m.c 1 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)) :
    ∃ q : Path (⟨x₀, m.mem⟩ : ↥(puncturedSurface H₁ H₂ m.ψ)) (m.ℓ 1),
      Path.Homotopic (q.symm.trans ((b.symm.trans (a.symm.trans (b.trans a))).trans q))
        (FundamentalGroup.circleLoop m.ℓ) := by
  obtain ⟨q, hq⟩ := m.isMarking.representsLoop_commutatorWord
  refine ⟨q, ?_⟩
  rw [commutatorWord_one, ha, hb] at hq
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b) *
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))⁻¹ *
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b))⁻¹ =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (b.symm.trans (a.symm.trans (b.trans a)))) := rfl
  rw [h1] at hq
  have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (b.symm.trans (a.symm.trans (b.trans a))))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (q.symm.trans ((b.symm.trans (a.symm.trans (b.trans a))).trans q))) := rfl
  rw [h2] at hq
  exact Quotient.exact hq

omit [T2Space M] t₁ t₂ tS in
/-- Non-example, the direction of the relator: in a marking of positive genus the inverse of the
product of commutators is not the class of the boundary circle, not even up to conjugation. -/
theorem Marking.not_representsLoop_inv (m : Marking (g + 1) o H₁ H₂ x₀ hx₀) :
    ¬ FundamentalGroup.RepresentsLoop (commutatorWord m.c)⁻¹ m.ℓ := fun h =>
  not_isConj_commutatorWord_inv m.c (m.isMarking.representsLoop_commutatorWord.isConj h)

omit [T2Space M] t₁ t₂ tS in
/-- Non-example, the direction of the loop: in a marking of positive genus the product of
commutators is not the class, not even up to conjugation, of the boundary circle run the other
way, a circle map `ℓ'` with `ℓ' z = ℓ z⁻¹`. -/
theorem Marking.not_representsLoop_reversed (m : Marking (g + 1) o H₁ H₂ x₀ hx₀)
    (ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ m.ψ))) (hℓ' : ∀ z, ℓ' z = m.ℓ z⁻¹) :
    ¬ FundamentalGroup.RepresentsLoop (commutatorWord m.c) ℓ' := fun h =>
  m.not_representsLoop_inv (h.inv fun z => by rw [hℓ', inv_inv])

omit [T2Space M] t₁ t₂ tS in
/-- Non-example, the sense of the polygon: in a marking of positive genus the polygon of the
basis, not run backwards, is not the boundary circle run clockwise, not even up to conjugation. -/
theorem Marking.not_representsLoop_polygonLoop (m : Marking (g + 1) o H₁ H₂ x₀ hx₀) :
    ¬ FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (polygonLoop m.c)) m.ℓ := by
  intro h
  refine m.not_representsLoop_inv ?_
  rw [← fromPath_symm_polygonLoop]
  exact (inv_inv (FundamentalGroup.fromPath (polygonLoop m.c))).symm ▸ h

/-- Value, genus zero: under Casson's conventions for `g = 0` the group of the surface is
trivial, as for the sphere. -/
theorem IsCassonOrientation.eq_one_of_genus_zero
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * 0 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * 0 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * 0 - 6)]
    {o₁ : PieceOrientation 0 H₁ x₀ hx₀.1}
    {o₂ : PieceOrientation 0 H₂ x₀ hx₀.2}
    {oS : SurfaceOrientation 0 (H₁ ∩ H₂) x₀ hx₀}
    {hs : Manifold3.IsHeegaardSplitting 0 H₁ H₂}
    (h : IsCassonOrientation 0 o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (a : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) : a = 1 := by
  obtain ⟨ψ, hψ, c, hsurj, -⟩ := IsCassonOrientation.exists_presentation h
  obtain ⟨a', rfl⟩ := hsurj a
  have ha : a' ∈ (⊥ : Subgroup _) := mem_of_forall_basis_mem c ⊥ (fun i => i.elim0) a'
  rw [Subgroup.mem_bot.1 ha, map_one]

/-- Value, genus one: under Casson's conventions for `g = 1` the group of the surface is
commutative, as for the torus: it is generated by two elements whose commutator is trivial. -/
theorem IsCassonOrientation.mul_comm_of_genus_one
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * 1 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * 1 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * 1 - 6)]
    {o₁ : PieceOrientation 1 H₁ x₀ hx₀.1}
    {o₂ : PieceOrientation 1 H₂ x₀ hx₀.2}
    {oS : SurfaceOrientation 1 (H₁ ∩ H₂) x₀ hx₀}
    {hs : Manifold3.IsHeegaardSplitting 1 H₁ H₂}
    (h : IsCassonOrientation 1 o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (a b : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) : a * b = b * a := by
  obtain ⟨ψ, hψ, c, hsurj, hker⟩ := IsCassonOrientation.exists_presentation h
  set p := FundamentalGroup.map
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
    (⟨x₀, hψ⟩ : ↥(puncturedSurface H₁ H₂ ψ)) with hp
  -- the images of the two basis elements commute
  have hrel : p (c 0) * p (c 1) = p (c 1) * p (c 0) := by
    have h1 : commutatorWord c ∈ p.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure rfl
    rw [MonoidHom.mem_ker, commutatorWord_one, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hcomm : ∀ i k : Fin (2 * 1), p (c i) * p (c k) = p (c k) * p (c i) := by
    intro i k
    fin_cases i <;> fin_cases k
    · rfl
    · exact hrel
    · exact hrel.symm
    · rfl
  -- hence they commute with the image of every element, and so do all images
  have hgen : ∀ (i : Fin (2 * 1)) (z : _), p (c i) * p z = p z * p (c i) := by
    intro i z
    have hz : z ∈ (Subgroup.centralizer {p (c i)}).comap p :=
      mem_of_forall_basis_mem c _ (fun k => by
        rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.1 hw]
        exact hcomm i k) z
    exact Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 hz) _ rfl
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  have ha : a' ∈ (Subgroup.centralizer {p b'}).comap p :=
    mem_of_forall_basis_mem c _ (fun k => by
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff.1 hw]
      exact (hgen k b').symm) a'
  exact (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 ha) _ rfl).symm

/-- Value, genus one: under Casson's conventions for `g = 1` the surface group has no
irreducible representation in `SU(2)`, as for the torus, and the irreducible locus of the
surface is empty. -/
theorem IsCassonOrientation.isEmpty_irreducibleLocus_of_genus_one
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * 1 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * 1 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * 1 - 6)]
    {o₁ : PieceOrientation 1 H₁ x₀ hx₀.1}
    {o₂ : PieceOrientation 1 H₂ x₀ hx₀.2}
    {oS : SurfaceOrientation 1 (H₁ ∩ H₂) x₀ hx₀}
    {hs : Manifold3.IsHeegaardSplitting 1 H₁ H₂}
    (h : IsCassonOrientation 1 o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    IsEmpty (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨ρ, -, hirr⟩ := x.2
  obtain ⟨γ, δ, hne⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 hirr
  exact hne (by rw [← map_mul, ← map_mul, IsCassonOrientation.mul_comm_of_genus_one h γ δ])

end Notion

/-! ### The splitting of genus zero of `ℝ³` -/

section Ball

open Metric

/-- Real example: the chart `ψ (x, y, z) = exp z • s (x, y)` of `ℝ³`, with `s` the inverse of the
stereographic projection from the south pole, is adapted to the closed unit ball and the
exterior of the open unit ball, for the standard orientation. -/
theorem isDiscChart_ballChart :
    IsDiscChart (Manifold.Orientation.euclidean 3)
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} ballChart :=
  ⟨isOpenEmbedding_ballChart, ballChart_mem_closedBall_iff, one_le_norm_ballChart_iff,
    fun v _ => ⟨contDiff_ballChart.contMDiff.contMDiffAt, preserves_ballChart v⟩⟩

/-- Non-example: the same chart is not adapted to the two sets in the other order, the third
coordinate vector pointing out of the ball and not into it. -/
theorem not_isDiscChart_ballChart_swap :
    ¬ IsDiscChart (Manifold.Orientation.euclidean 3) {v | 1 ≤ ‖v‖}
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ballChart := by
  rintro ⟨-, h, -, -⟩
  have h1 := (h !₂[0, 0, 1]).1
  rw [Set.mem_ofPred_eq, norm_ballChart] at h1
  have h2 := h1 (by simp)
  simp at h2
  linarith

/-- Value: the punctured surface of the chart of the ball is the closed lower hemisphere of the
unit sphere. -/
theorem puncturedSurface_ballChart :
    puncturedSurface (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} ballChart =
      {w | ‖w‖ = 1 ∧ w 2 ≤ 0} :=
  sphere_diff_image_ballChart

/-- The south pole lies on the punctured surface of the chart of the ball. -/
theorem southPole_mem_puncturedSurface :
    (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈
      puncturedSurface (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} ballChart := by
  rw [puncturedSurface_ballChart]
  refine ⟨?_, by simp⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_three]
  simp

/-- The north pole, the centre of the disc of the chart, does not lie on the punctured
surface. -/
theorem northPole_notMem_puncturedSurface :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉
      puncturedSurface (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} ballChart := by
  rw [puncturedSurface_ballChart]
  rintro ⟨-, h⟩
  simp at h
  linarith

/-- The boundary circle of the disc of the chart, the equator, lies on the punctured surface. -/
theorem ballChart_circle_mem_puncturedSurface (z : Circle) :
    ballChart !₂[(z : ℂ).re, -(z : ℂ).im, 0] ∈
      puncturedSurface (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} ballChart := by
  rw [puncturedSurface_ballChart]
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [norm_ballChart]
    simp
  · rw [ballChart_apply_two]
    have h : 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 := by linarith
    simp [h]

/-- A marking that does not come from a Heegaard splitting: the chart of the ball, the equator
and the empty free bases of the trivial fundamental groups form a marking of the closed unit ball
and the exterior of the open unit ball in `ℝ³`, of genus zero, with the south pole as base
point. -/
theorem exists_marking_ball
    (hx₀ : (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {v | 1 ≤ ‖v‖}) :
    ∃ m : Marking 0 (Manifold.Orientation.euclidean 3)
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} !₂[0, 0, -1] hx₀,
      m.ψ = ballChart := by
  have := simplyConnectedSpace_closedBall
  have := simplyConnectedSpace_setOf_one_le_norm
  have : SimplyConnectedSpace ↥(puncturedSurface
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {v | 1 ≤ ‖v‖} ballChart) :=
    simplyConnectedSpace_sphere_diff
  exact ⟨⟨ballChart, southPole_mem_puncturedSurface,
    ⟨fun z => ⟨ballChart !₂[(z : ℂ).re, -(z : ℂ).im, 0],
      ballChart_circle_mem_puncturedSurface z⟩, by
      refine Continuous.subtype_mk (continuous_ballChart.comp ?_) _
      fun_prop⟩, FreeGroupBasis.ofSubsingleton _,
    FreeGroupBasis.ofSubsingleton _, FreeGroupBasis.ofSubsingleton _, isDiscChart_ballChart,
    fun z => rfl, FundamentalGroup.representsLoop_of_simplyConnectedSpace _ _,
    isPositiveBasis_zero _ _ _ _ _⟩, rfl⟩

/-- Non-example: `ℝ³` is not compact, so for no pair of its subsets does a triple of orientations
follow Casson's conventions. -/
theorem not_isCassonOrientation_euclidean {g : ℕ}
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {H₁ H₂ : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    haveI := hs.hasTraceCharts_fst hx₀.1
    haveI := hs.hasTraceCharts_snd hx₀.2
    haveI := hs.hasTraceCharts_inter hx₀
    ∀ (o₁ : PieceOrientation g H₁ x₀ hx₀.1) (o₂ : PieceOrientation g H₂ x₀ hx₀.2)
      (oS : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀),
      ¬ IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS := fun _ _ _ h => by
  obtain ⟨-, -, hc, -⟩ := h.1
  exact not_compactSpace_iff.2 inferInstance hc

end Ball

/-! ### The splitting of genus zero of the 3-sphere -/

section Sphere

open Metric

/-- The closed hemisphere `x 3 ≤ 0` of the unit sphere of `ℝ⁴`. -/
abbrev lowerHemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0}

/-- The closed hemisphere `0 ≤ x 3` of the unit sphere of `ℝ⁴`. -/
abbrev upperHemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}

/-- The source's setting: the two closed hemispheres `x 3 ≤ 0` and `0 ≤ x 3` of the unit sphere
of `ℝ⁴` form a Heegaard splitting of genus zero of the 3-sphere. -/
theorem isHeegaardSplitting_hemispheres_three :
    Manifold3.IsHeegaardSplitting 0 lowerHemisphere upperHemisphere := by
  have h := Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (-EuclideanSpace.single 3 1) (by simp)
  have h1 : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (-EuclideanSpace.single 3 1)} =
      lowerHemisphere := by
    ext x
    simp [EuclideanSpace.inner_single_right]
  have h2 : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (-EuclideanSpace.single 3 1) ≤ 0} =
      upperHemisphere := by
    ext x
    simp [EuclideanSpace.inner_single_right]
  rwa [h1, h2] at h

/-- Real example: the inverse of the stereographic projection from the point `(-1, 0, 0, 0)`,
`ψ v = (1 - ‖v‖², 2 v) / (1 + ‖v‖²)`, is a chart of the 3-sphere with its standard orientation
adapted to the two closed hemispheres. -/
theorem isDiscChart_sphereChart :
    IsDiscChart (Manifold.sphereOrientation 3) lowerHemisphere upperHemisphere sphereChart :=
  ⟨isOpenEmbedding_sphereChart, sphereChart_apply_three_nonpos_iff,
    sphereChart_apply_three_nonneg_iff,
    fun v _ => ⟨contMDiff_sphereChart.contMDiffAt, preserves_sphereChart v⟩⟩

/-- Non-example: the same chart is not adapted to the two hemispheres in the other order, the
third coordinate vector pointing out of the hemisphere `x 3 ≤ 0`. -/
theorem not_isDiscChart_sphereChart_swap :
    ¬ IsDiscChart (Manifold.sphereOrientation 3) upperHemisphere lowerHemisphere sphereChart := by
  rintro ⟨-, h, -, -⟩
  have h1 := (h !₂[0, 0, 1]).1 ((sphereChart_apply_three_nonneg_iff _).2 (by simp))
  simp at h1
  linarith

/-- Non-example: the same chart is not adapted to the two hemispheres for the opposite
orientation of the sphere. -/
theorem not_isDiscChart_sphereChart_neg :
    ¬ IsDiscChart (-Manifold.sphereOrientation 3) lowerHemisphere upperHemisphere sphereChart := by
  rintro ⟨-, -, -, h⟩
  have h1 := (h !₂[0, 0, -1] (by simp)).2
  have h2 := preserves_sphereChart !₂[0, 0, -1]
  exact Manifold.Orientation.PreservesAt.not_neg h2 h1

/-- Value: the punctured surface of the chart of the sphere is the closed half `x 0 ≤ 0` of the
equator `x 3 = 0`. -/
theorem puncturedSurface_sphereChart :
    puncturedSurface lowerHemisphere upperHemisphere sphereChart =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} :=
  equator_diff_image_sphereChart

/-- The point `(-1, 0, 0, 0)`, from which the chart projects, lies on the punctured surface. -/
theorem spherePole_mem_puncturedSurface :
    spherePole ∈ puncturedSurface lowerHemisphere upperHemisphere sphereChart := by
  rw [puncturedSurface_sphereChart]
  simp [spherePole]

/-- The centre `ψ 0 = (1, 0, 0, 0)` of the disc of the chart does not lie on the punctured
surface. -/
theorem sphereChart_zero_notMem_puncturedSurface :
    sphereChart 0 ∉ puncturedSurface lowerHemisphere upperHemisphere sphereChart := by
  rw [puncturedSurface_sphereChart]
  rintro ⟨-, h⟩
  have h0 : sphereChartVec 0 0 ≤ 0 := h
  rw [sphereChartVec_apply_zero] at h0
  simp at h0
  linarith

/-- The boundary circle of the disc of the chart, a great circle of the equator, lies on the
punctured surface. -/
theorem sphereChart_circle_mem_puncturedSurface (z : Circle) :
    sphereChart !₂[(z : ℂ).re, -(z : ℂ).im, 0] ∈
      puncturedSurface lowerHemisphere upperHemisphere sphereChart := by
  rw [puncturedSurface_sphereChart]
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    nlinarith
  refine ⟨?_, ?_⟩
  · change sphereChartVec _ 3 = 0
    rw [sphereChartVec_apply_three]
    simp
  · change sphereChartVec _ 0 ≤ 0
    rw [sphereChartVec_apply_zero]
    have h : 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 := by linarith
    simp [h]

/-- Real example, a marking: the chart of the 3-sphere, the boundary circle of its disc, a great
circle of the equator, and the empty free bases of the trivial fundamental groups form a marking
of the two closed hemispheres, of genus zero. -/
theorem exists_marking_sphere (hx₀ : spherePole ∈ lowerHemisphere ∩ upperHemisphere) :
    ∃ m : Marking 0 (Manifold.sphereOrientation 3) lowerHemisphere upperHemisphere spherePole hx₀,
      m.ψ = sphereChart := by
  have := simplyConnectedSpace_lowerHemisphere_three
  have := simplyConnectedSpace_upperHemisphere_three
  have : SimplyConnectedSpace ↥(puncturedSurface lowerHemisphere upperHemisphere sphereChart) :=
    simplyConnectedSpace_equator_diff
  exact ⟨⟨sphereChart, spherePole_mem_puncturedSurface,
    ⟨fun z => ⟨sphereChart !₂[(z : ℂ).re, -(z : ℂ).im, 0],
      sphereChart_circle_mem_puncturedSurface z⟩, by
      refine Continuous.subtype_mk (continuous_sphereChart.comp ?_) _
      fun_prop⟩, FreeGroupBasis.ofSubsingleton _,
    FreeGroupBasis.ofSubsingleton _, FreeGroupBasis.ofSubsingleton _, isDiscChart_sphereChart,
    fun z => rfl, FundamentalGroup.representsLoop_of_simplyConnectedSpace _ _,
    isPositiveBasis_zero _ _ _ _ _⟩, rfl⟩

/-- Non-example, a marking: for the opposite orientation of the 3-sphere the same chart belongs
to no marking of the two hemispheres. -/
theorem marking_sphere_neg_ne_sphereChart {g : ℕ}
    (hx₀ : spherePole ∈ lowerHemisphere ∩ upperHemisphere)
    (m : Marking g (-Manifold.sphereOrientation 3) lowerHemisphere upperHemisphere spherePole
      hx₀) :
    m.ψ ≠ sphereChart :=
  fun h => not_isDiscChart_sphereChart_neg (h ▸ m.isMarking.1)

/-- Real example: for the Heegaard splitting of genus zero of the 3-sphere, with its standard
orientation, into the closed hemispheres `x 3 ≤ 0` and `0 ≤ x 3`, with the point `(-1, 0, 0, 0)`
of the equator as base point, every triple of orientations of the irreducible loci follows
Casson's conventions.  The fundamental groups of the two hemispheres, of the equator and of the
closed half of the equator are trivial, so the three loci are empty, the free bases are empty
and the matrix on homology is the empty matrix, of determinant `1`. -/
theorem isCassonOrientation_sphere (hx₀ : spherePole ∈ lowerHemisphere ∩ upperHemisphere)
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥lowerHemisphere ⟨spherePole, hx₀.1⟩) (3 * 0 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥upperHemisphere ⟨spherePole, hx₀.2⟩) (3 * 0 - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥(lowerHemisphere ∩ upperHemisphere) ⟨spherePole, hx₀⟩) (6 * 0 - 6)]
    (o₁ : PieceOrientation 0 lowerHemisphere spherePole hx₀.1)
    (o₂ : PieceOrientation 0 upperHemisphere spherePole hx₀.2)
    (oS : SurfaceOrientation 0 (lowerHemisphere ∩ upperHemisphere) spherePole hx₀) :
    IsCassonOrientation 0 (Manifold.sphereOrientation 3) lowerHemisphere upperHemisphere
      spherePole hx₀ isHeegaardSplitting_hemispheres_three o₁ o₂ oS := by
  have := simplyConnectedSpace_lowerHemisphere_three
  have := simplyConnectedSpace_upperHemisphere_three
  have := simplyConnectedSpace_equator
  obtain ⟨m, -⟩ := exists_marking_sphere hx₀
  refine ⟨Manifold3.isIntegralHomologySphere_sphere, ⟨m.ψ, m.mem, m.ℓ, m.c, m.x₁, m.x₂, m.isMarking⟩,
    fun ψ hψ ℓ c x₁ x₂ _ => ⟨Or.inl ⟨?_, ?_⟩, ?_⟩⟩
  · exact ⟨Function.surjective_id, Subsingleton.elim _ _, fun ρ hρ =>
      ((SU2Rep.isEmpty_irreducibleLocus_of_subsingleton _).false ⟨_, hρ⟩).elim⟩
  · exact ⟨Function.surjective_id, Subsingleton.elim _ _, fun ρ hρ =>
      ((SU2Rep.isEmpty_irreducibleLocus_of_subsingleton _).false ⟨_, hρ⟩).elim⟩
  · have hF : ∀ y : FundamentalGroup ↥(puncturedSurface lowerHemisphere upperHemisphere ψ)
          ⟨spherePole, hψ⟩,
        y = 1 := fun y =>
      Subgroup.mem_bot.1 (mem_of_forall_basis_mem c ⊥ (fun i => i.elim0) y)
    have := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton
      (FundamentalGroup ↥(lowerHemisphere ∩ upperHemisphere) ⟨spherePole, hx₀⟩)
    refine (isSymplecticOrientation_iff_of_isEmpty _ _ _).2
      ((isStandardGenerators_evenTerms_oddTerms_iff c _).2
        ⟨fun a => ⟨1, Subsingleton.elim _ _⟩, ?_⟩)
    ext y
    rw [hF y]
    exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩

/-- Real example: the two closed hemispheres of the 3-sphere form a Heegaard splitting of genus
zero, and for the standard orientation of the sphere and the base point `(-1, 0, 0, 0)` on the
equator there is a triple of orientations of the irreducible loci that follows Casson's
conventions. -/
theorem exists_isCassonOrientation_sphere :
    Manifold3.IsHeegaardSplitting 0 lowerHemisphere upperHemisphere ∧
      ∃ (hx₀ : spherePole ∈ lowerHemisphere ∩ upperHemisphere)
        (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥lowerHemisphere ⟨spherePole, hx₀.1⟩) (3 * 0 - 3))
        (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥upperHemisphere ⟨spherePole, hx₀.2⟩) (3 * 0 - 3))
        (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥(lowerHemisphere ∩ upperHemisphere) ⟨spherePole, hx₀⟩) (6 * 0 - 6))
        (o₁ : PieceOrientation 0 lowerHemisphere spherePole hx₀.1)
        (o₂ : PieceOrientation 0 upperHemisphere spherePole hx₀.2)
        (oS : SurfaceOrientation 0 (lowerHemisphere ∩ upperHemisphere) spherePole hx₀),
        IsCassonOrientation 0 (Manifold.sphereOrientation 3) lowerHemisphere upperHemisphere
          spherePole hx₀ isHeegaardSplitting_hemispheres_three o₁ o₂ oS := by
  refine ⟨isHeegaardSplitting_hemispheres_three, ?_⟩
  have hx₀ : spherePole ∈ lowerHemisphere ∩ upperHemisphere := spherePole_mem_puncturedSurface.1
  have := simplyConnectedSpace_lowerHemisphere_three
  have := simplyConnectedSpace_upperHemisphere_three
  have := simplyConnectedSpace_equator
  have e₁ := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton
    (FundamentalGroup ↥lowerHemisphere ⟨_, hx₀.1⟩)
  have e₂ := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton
    (FundamentalGroup ↥upperHemisphere ⟨_, hx₀.2⟩)
  have eS := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton
    (FundamentalGroup ↥(lowerHemisphere ∩ upperHemisphere) ⟨_, hx₀⟩)
  have h₁ := SU2Rep.hasTraceCharts_of_subsingleton
    (FundamentalGroup ↥lowerHemisphere ⟨_, hx₀.1⟩) (3 * 0 - 3)
  have h₂ := SU2Rep.hasTraceCharts_of_subsingleton
    (FundamentalGroup ↥upperHemisphere ⟨_, hx₀.2⟩) (3 * 0 - 3)
  have hS := SU2Rep.hasTraceCharts_of_subsingleton
    (FundamentalGroup ↥(lowerHemisphere ∩ upperHemisphere) ⟨_, hx₀⟩) (6 * 0 - 6)
  exact ⟨hx₀, h₁, h₂, hS,
    ⟨fun x => (e₁.false x).elim, fun x => (e₁.false x).elim⟩,
    ⟨fun x => (e₂.false x).elim, fun x => (e₂.false x).elim⟩,
    ⟨fun x => (eS.false x).elim, fun x => (eS.false x).elim⟩,
    isCassonOrientation_sphere hx₀ _ _ _⟩

end Sphere

/-! ### The splitting of genus one of the 3-sphere -/

section Clifford

open Manifold3 CliffordSplitting

/-- Real example, a marking of genus one: on the splitting of the 3-sphere, with its standard
orientation, by the Clifford torus, the Clifford chart and the two coordinate circles form a
marking: the boundary loop, the order of the commutator and the sign on homology fit together. -/
theorem exists_marking_clifford :
    Manifold3.IsHeegaardSplitting 1 cliffordLowerSide cliffordUpperSide ∧
      ∃ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hx₀ : x₀ ∈ cliffordLowerSide ∩ cliffordUpperSide)
        (m : Marking 1 (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide x₀ hx₀),
        m.ψ = cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) := by
  obtain ⟨hψ, ℓ, c, x₁, x₂, h⟩ := CliffordSplitting.exists_isMarking
  exact ⟨isHeegaardSplitting_clifford_sphere, _, _, ⟨_, hψ, ℓ, c, x₁, x₂, h⟩, rfl⟩

/-- Real example, genus one: for the splitting of the 3-sphere by the Clifford torus a triple of
orientations follows Casson's conventions.  There every marking, whatever its chart, gives
standard generators of the group of the torus. -/
theorem exists_isCassonOrientation_clifford :
    ∃ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hx₀ : x₀ ∈ cliffordLowerSide ∩ cliffordUpperSide)
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥cliffordLowerSide ⟨x₀, hx₀.1⟩) (3 * 1 - 3))
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥cliffordUpperSide ⟨x₀, hx₀.2⟩) (3 * 1 - 3))
      (_ : SU2Rep.HasTraceCharts
        (FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) ⟨x₀, hx₀⟩) (6 * 1 - 6))
      (o₁ : PieceOrientation 1 cliffordLowerSide x₀ hx₀.1)
      (o₂ : PieceOrientation 1 cliffordUpperSide x₀ hx₀.2)
      (oS : SurfaceOrientation 1 (cliffordLowerSide ∩ cliffordUpperSide) x₀ hx₀),
      IsCassonOrientation 1 (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide
        x₀ hx₀ isHeegaardSplitting_clifford_sphere o₁ o₂ oS :=
  CliffordSplitting.exists_isCassonOrientation

end Clifford

/-! ### A splitting of genus two of the 3-sphere -/

/-- Real example, genus two, where the conventions fix something: the 3-sphere with its standard
orientation has a Heegaard splitting of genus two and a base point on its surface such that the
three loci are smooth in trace coordinates, none of them is empty, and a triple of orientations
follows Casson's conventions, while that triple with the orientation of the locus of the surface
reversed, or with that of one piece alone reversed, does not. -/
theorem exists_isCassonOrientation_genus_two :
    ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx₀ : x₀ ∈ H₁ ∩ H₂)
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * 2 - 3))
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * 2 - 3))
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * 2 - 6))
      (o₁ : PieceOrientation 2 H₁ x₀ hx₀.1) (o₂ : PieceOrientation 2 H₂ x₀ hx₀.2)
      (oS : SurfaceOrientation 2 (H₁ ∩ H₂) x₀ hx₀) (hs : Manifold3.IsHeegaardSplitting 2 H₁ H₂),
      IsCassonOrientation 2 (Manifold.sphereOrientation 3) H₁ H₂ x₀ hx₀ hs o₁ o₂ oS ∧
        ¬ IsCassonOrientation 2 (Manifold.sphereOrientation 3) H₁ H₂ x₀ hx₀ hs o₁ o₂ (-oS) ∧
        ¬ IsCassonOrientation 2 (Manifold.sphereOrientation 3) H₁ H₂ x₀ hx₀ hs (-o₁) o₂ oS ∧
        (Locus (H₁ ∩ H₂) x₀ hx₀).Nonempty ∧
        (Locus H₁ x₀ hx₀.1).Nonempty ∧ (Locus H₂ x₀ hx₀.2).Nonempty := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨H₁, H₂, hH, hforms⟩ := Manifold3.exists_isHeegaardSplitting_two_forms
  have hcov : ∀ y ∈ H₁ ∩ H₂, ∃ χ, IsDiscChart (Manifold.sphereOrientation 3) H₁ H₂ χ ∧
      y ∈ Set.range χ := fun y hy => by
    obtain ⟨W, hW, q₁, q₂, p₁, p₂, e, h11, h21, h12, h22, hy', hW'⟩ := hforms y hy
    exact Casson.exists_isDiscChart_of_forms hW q₁ q₂ p₁ p₂ e h11 h21 h12 h22 hy' hW'
  obtain ⟨y, hy⟩ := hH.isConnected_inter.nonempty
  obtain ⟨ψ, hψ, -⟩ := hcov y hy
  -- a base point on the plane of the chart, outside the unit disc
  have hv : ψ !₂[2, 0, 0] ∈ H₁ ∩ H₂ := ⟨(hψ.2.1 _).2 (by simp), (hψ.2.2.1 _).2 (by simp)⟩
  have hP : ψ !₂[2, 0, 0] ∈ puncturedSurface H₁ H₂ ψ := by
    refine ⟨hv, ?_⟩
    rintro ⟨w, hw, hwv⟩
    rw [hψ.1.injective hwv] at hw
    have := PiLp.norm_apply_le (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0
    simp at this
    linarith [hw.2]
  obtain ⟨ℓ, c, x₁, x₂, hm, hstd⟩ :=
    Casson.exists_isMarking_of_isDiscChart hH (by norm_num) hψ hv hP
  let m : Marking 2 (Manifold.sphereOrientation 3) H₁ H₂ _ hv := ⟨ψ, hP, ℓ, c, x₁, x₂, hm⟩
  have t := m.hasTraceCharts_pieces
  have t₁ := t.1
  have t₂ := t.2
  have tS := m.hasTraceCharts_surface hstd
  obtain ⟨o₁, o₂, oS, h⟩ := m.exists_isCassonOrientation
    HomologySphere.isIntegralHomologySphere_unitSphere hH hcov hstd
  obtain ⟨n₁, -, nS⟩ := IsCassonOrientation.not_neg le_rfl h
  obtain ⟨e₁, e₂, eS⟩ := IsCassonOrientation.nonempty_locus le_rfl h
  exact ⟨H₁, H₂, _, hv, t₁, t₂, tS, o₁, o₂, oS, hH, h, nS, n₁, eS, e₁, e₂⟩

end HeegaardSanity
end Casson
