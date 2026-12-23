/-
Tests of the elementary cobordisms with balls removed.
-/
import Canon.Bordism.BallsRemoved
import Canon.Lemmas.Bordism.BallMinusTwoBalls
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.EuclideanDomain
import Canon.Lemmas.Bordism.PuncturedAnnulus
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Bordism.RoundPants
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.CategoryTheory.Monoidal.ZigzagThroughUnit
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.SphereConnected

/-!
# Tests of `Canon.Bordism.BallsRemoved`

Closed domains of Euclidean space.  For `d = 2` the realisations of a bordism as a closed domain
of the Euclidean plane are the planar embeddings of the two-dimensional theory.  A realisation
followed by a reflection is not one.

The standard ball.  Two bordisms identified with the standard ball are equivalent, so they have
the same class in the bordism category, and so have their reverses: nothing depends on the
bordism chosen.  A standard ball is homeomorphic to the closed unit ball and connected, it
contains the centre, and its points on the unit sphere are the points of the outgoing end, each
over itself.  The identification doubled is not one.  For `d = 2` the round disc, the disc of
the two-dimensional theory read over the unit circle of the Euclidean plane, is a standard
ball, and the round disc together with a closed sphere is not, for any map.

The ball with two balls removed.  Two bordisms identified with it are equivalent.  For `d ≥ 2`
it is connected.  The centre of the ball is a point of it and the centres of the two holes are
not.  The identification followed by `z ↦ -z` has the same image and is not one.  For `d = 2`
the round pair of pants is one.

The cylinder with a ball removed.  The open ball is missing from the bordism and its boundary
sphere is not, and the closed ball meets neither end of the cylinder.  Two bordisms identified
with the complement of the same ball, with the same parametrisation of its boundary sphere, are
equivalent.  For `d = 2` the punctured annulus is the cylinder over the circle with a disc
removed.

The family.  The empty cobordism is not elementary, and no elementary cobordism goes from a
connected manifold to a non-empty one, so that for `d ≥ 2` the cylinder over the sphere is not
elementary.  For `d ≥ 2` the elementary cobordisms from the empty manifold to the sphere, from
the sphere to the empty manifold, from two spheres to the empty manifold and from the empty
manifold to two spheres are unique: they are the class of any standard ball, the class of its
reverse, and the two bent cylinders.  In every dimension the connected sum of two balls and the
sphere with two balls removed are the two halves of a non-degenerate pairing.

Dimension two.  The ball is the disc of the two-dimensional theory and the sphere with a disc
removed is its cap; every standard disc with two discs removed has the class of the pair of
pants; the punctured annulus is elementary.  The round disc, the round pair of pants and the
punctured annulus are a standard ball, a ball with two balls removed and a cylinder with a ball
removed, so their classes are elementary.  The reflection of the circle may be replaced by any
diffeomorphism which reverses its orientation: the sphere with two discs removed and the
connected sum of two discs do not depend on it.  The ball is a unit on both sides for the ball
with two balls removed, which is commutative.  The round disc together with a closed sphere,
the cap together with a closed sphere, and two caps side by side are not elementary.

Dimension three.  The closed unit ball of Euclidean 3-space is a standard ball, so that exactly
one cobordism from the empty surface to the sphere `S²` is elementary, and exactly one from
`S²` to the empty surface.  The closed unit ball minus two open balls is a standard ball with
two balls removed; it is connected and its class is elementary.

For `d = 3` no cylinder with a ball removed is built here, and for `d = 1` and `d ≥ 4` no
standard ball and no ball with two balls removed either: there the tests say what follows once
one is given.  That two balls removed from the same cylinder at different places give the same
class is the disc theorem of Palais and Cerf, which is not proved here.
-/

namespace BordismB.BallsRemovedSanity

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

/-! ### Closed domains of Euclidean space -/

section EuclideanDomain

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- A realisation of a bordism as a closed domain of Euclidean space makes it a smooth domain of
that space. -/
theorem isSmoothDomain_of_isEuclideanDomain (h : W.IsEuclideanDomain ι) :
    Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- For `d = 2` the realisations as closed domains of the Euclidean plane are the planar
embeddings of the two-dimensional theory, read through `z ↦ (Re z, Im z)`. -/
theorem isEuclideanDomain_comp_iff_isPlanarEmbedding {M N : ClosedOrientedManifold 1}
    {W : BordismB M N} {ι : W.carrier → ℂ} :
    W.IsEuclideanDomain (Complex.orthonormalBasisOneI.repr ∘ ι) ↔ W.IsPlanarEmbedding ι := by
  constructor
  · intro h
    have hs := (isSmoothDomain_of_isEuclideanDomain h).comp_continuousLinearEquiv
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
    have he : (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv ∘
        (Complex.orthonormalBasisOneI.repr ∘ ι)) = ι := by
      funext x
      simp
    rw [he] at hs
    refine isPlanarEmbedding_iff.2 ⟨hs, fun x => ?_⟩
    exact Manifold.Orientation.PreservesAt.of_comp_left (preserves_complexToEuclidean _)
      (h.2.2.2 x)
      ((Complex.orthonormalBasisOneI.repr.contDiff (n := ∞)).contMDiff.mdifferentiableAt
        (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp))
  · intro h
    have hs := h.isSmoothDomain.comp_continuousLinearEquiv
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
    refine ⟨hs.injective, hs.contMDiff, hs.lift, fun x => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (preserves_complexToEuclidean _) (h.preserves x)
      ((Complex.orthonormalBasisOneI.repr.contDiff (n := ∞)).contMDiff.mdifferentiableAt
        (by simp))
      (h.2.1.mdifferentiableAt (by simp))

/-- A realisation followed by the reflection `z ↦ (-z₀, z₁, …, z_m)` is not a realisation: it
reverses orientation. -/
theorem not_isEuclideanDomain_firstReflection_comp [Nonempty W.carrier]
    (h : W.IsEuclideanDomain ι) : ¬ W.IsEuclideanDomain (firstReflection m ∘ ι) := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty W.carrier›
  have hR : (Manifold.Orientation.euclidean (m + 1)).Reverses
      (Manifold.Orientation.euclidean (m + 1)) (firstReflection m) :=
    Manifold.Orientation.euclidean_reverses_reflection _ (by simp)
  have h1 : W.orientation.PreservesAt (-(Manifold.Orientation.euclidean (m + 1)))
      (firstReflection m ∘ ι) x :=
    Manifold.Orientation.PreservesAt.comp (hR (ι x)) (h.2.2.2 x)
      (((firstReflection m).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      (h.2.1.mdifferentiableAt (by simp))
  exact (h'.2.2.2 x).not_neg h1

end EuclideanDomain

/-! ### The standard ball -/

section Ball

variable {m : ℕ}
  {W W' : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
  {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
  {ι' : W'.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- Two bordisms identified with the standard ball are equivalent: there is an
orientation-preserving diffeomorphism between them which respects the collars. -/
theorem equiv_of_isStandardBall (h : IsStandardBall W ι) (h' : IsStandardBall W' ι') :
    W.Equiv W' :=
  Equiv.of_isSmoothDomain_euclidean (isSmoothDomain_of_isEuclideanDomain h.1)
    (isSmoothDomain_of_isEuclideanDomain h'.1) h.1.2.2.2 h'.1.2.2.2 (h.2.1.trans h'.2.1.symm)
    (fun x => isEmptyElim x) fun z => (h.2.2 z).trans (h'.2.2 z).symm

/-- Two bordisms identified with the standard ball have the same class in the bordism category:
the class of the ball does not depend on the bordism chosen. -/
theorem mk_eq_mk_of_isStandardBall (h : IsStandardBall W ι) (h' : IsStandardBall W' ι') :
    Hom.mk W = Hom.mk W' :=
  Hom.mk_eq_mk (equiv_of_isStandardBall h h')

/-- The reverses of two bordisms identified with the standard ball have the same class. -/
theorem mk_reverse_eq_mk_reverse_of_isStandardBall (h : IsStandardBall W ι)
    (h' : IsStandardBall W' ι') : Hom.mk W.reverse = Hom.mk W'.reverse :=
  Hom.mk_eq_mk (equiv_of_isStandardBall h h').reverse

/-- The class of a bordism identified with the standard ball, and the class of its reverse, are
elementary cobordisms, and they are the same for all such bordisms, in every dimension: `M₀¹`
and `M₁⁰` are one morphism each. -/
theorem isPuncturedElementary_mk_of_isStandardBall (h : IsStandardBall W ι)
    (h' : IsStandardBall W' ι') :
    Hom.IsPuncturedElementary (Hom.mk W) ∧ Hom.IsPuncturedElementary (Hom.mk W.reverse) ∧
      Hom.mk W = Hom.mk W' ∧ Hom.mk W.reverse = Hom.mk W'.reverse :=
  ⟨.ball W ι h, .sphereMinusBall W ι h, mk_eq_mk_of_isStandardBall h h',
    mk_reverse_eq_mk_reverse_of_isStandardBall h h'⟩

/-- A bordism identified with the standard ball is homeomorphic to the closed unit ball. -/
theorem nonempty_homeomorph_closedBall (h : IsStandardBall W ι) :
    Nonempty (W.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨(isEmbedding_of_isSmoothDomain (isSmoothDomain_of_isEuclideanDomain h.1)).toHomeomorph.trans
    (Homeomorph.setCongr h.2.1)⟩

/-- A bordism identified with the standard ball is connected. -/
theorem connectedSpace_of_isStandardBall (h : IsStandardBall W ι) : ConnectedSpace W.carrier := by
  refine connectedSpace_of_isSmoothDomain (isSmoothDomain_of_isEuclideanDomain h.1) ?_
  rw [h.2.1]
  exact (convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.2 zero_le_one)

/-- The points of a standard ball that lie on the unit sphere are the points of the outgoing
end: the boundary sphere of the ball is the sphere `S^m` itself. -/
theorem mem_sphere_iff (h : IsStandardBall W ι) (x : W.carrier) :
    ι x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↔
      ∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        x = W.outCollar (Manifold.halfLineMk 0, z) := by
  constructor
  · intro hx
    exact ⟨⟨ι x, hx⟩, h.1.1 (h.2.2 ⟨ι x, hx⟩).symm⟩
  · rintro ⟨z, rfl⟩
    rw [h.2.2 z]
    exact z.2

/-- The centre of the ball is a point of every standard ball. -/
theorem zero_mem_range (h : IsStandardBall W ι) : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈
    Set.range ι := by
  rw [h.2.1]
  simp

/-- The map of a standard ball, doubled, is no longer one: the boundary sphere would go to the
sphere of radius `2`. -/
theorem not_isStandardBall_two_smul (h : IsStandardBall W ι) :
    ¬ IsStandardBall W (fun x => (2 : ℝ) • ι x) := by
  intro h'
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨z⟩ := hne
  have h1 := h.2.2 z
  have h2 := h'.2.2 z
  simp only [h1] at h2
  have hz : ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by simp
  have h3 := congrArg norm h2
  rw [norm_smul, hz] at h3
  norm_num at h3

/-- In dimension two the round disc, the disc of the two-dimensional theory with its boundary
circle read as the unit circle of the Euclidean plane, is a standard ball. -/
theorem isStandardBall_roundDisc : IsStandardBall roundDisc roundDiscVal :=
  ⟨⟨isSmoothDomain_roundDiscVal.injective, isSmoothDomain_roundDiscVal.contMDiff,
    isSmoothDomain_roundDiscVal.lift, preserves_roundDiscVal⟩, range_roundDiscVal, fun z => by
    rw [roundDiscVal_outCollar]
    simp [Manifold.halfLineMk]⟩

/-- The round disc together with a closed sphere is not a standard ball, whatever the map to
the plane: it is not connected. -/
theorem not_isStandardBall_roundDiscWithSphere
    (κ : roundDiscWithSphere.carrier → EuclideanSpace ℝ (Fin (1 + 1))) :
    ¬ IsStandardBall roundDiscWithSphere κ := fun h =>
  not_connectedSpace_roundDiscWithSphere (connectedSpace_of_isStandardBall h)

end Ball

/-! ### The ball with two balls removed -/

section BallMinusTwoBalls

variable {m : ℕ}
  {W W' : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
    (ClosedOrientedManifold.sphere m)}
  {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
  {ι' : W'.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- Two bordisms identified with the standard ball with two balls removed are equivalent. -/
theorem equiv_of_isStandardBallMinusTwoBalls (h : IsStandardBallMinusTwoBalls W ι)
    (h' : IsStandardBallMinusTwoBalls W' ι') : W.Equiv W' :=
  Equiv.of_isSmoothDomain_euclidean (isSmoothDomain_of_isEuclideanDomain h.1)
    (isSmoothDomain_of_isEuclideanDomain h'.1) h.1.2.2.2 h'.1.2.2.2 (h.2.1.trans h'.2.1.symm)
    (fun x => by
      rcases x with z | z
      · exact (h.2.2.1 z).trans (h'.2.2.1 z).symm
      · exact (h.2.2.2.1 z).trans (h'.2.2.2.1 z).symm)
    fun z => (h.2.2.2.2 z).trans (h'.2.2.2.2 z).symm

/-- Two bordisms identified with the standard ball with two balls removed have the same class
in the bordism category. -/
theorem mk_eq_mk_of_isStandardBallMinusTwoBalls (h : IsStandardBallMinusTwoBalls W ι)
    (h' : IsStandardBallMinusTwoBalls W' ι') : Hom.mk W = Hom.mk W' :=
  Hom.mk_eq_mk (equiv_of_isStandardBallMinusTwoBalls h h')

/-- The class of a bordism identified with the standard ball with two balls removed is an
elementary cobordism, and it is the same for all such bordisms, in every dimension: `M₂¹` is
one morphism. -/
theorem isPuncturedElementary_mk_of_isStandardBallMinusTwoBalls
    (h : IsStandardBallMinusTwoBalls W ι) (h' : IsStandardBallMinusTwoBalls W' ι') :
    Hom.IsPuncturedElementary (Hom.mk W) ∧ Hom.mk W = Hom.mk W' :=
  ⟨.ballMinusTwoBalls W ι h, mk_eq_mk_of_isStandardBallMinusTwoBalls h h'⟩

/-- For `d ≥ 2` a bordism identified with the standard ball with two balls removed is
connected. -/
theorem connectedSpace_of_isStandardBallMinusTwoBalls [NeZero m]
    (h : IsStandardBallMinusTwoBalls W ι) : ConnectedSpace W.carrier := by
  refine connectedSpace_of_isSmoothDomain (isSmoothDomain_of_isEuclideanDomain h.1) ?_
  rw [h.2.1]
  exact EuclideanSpace.isConnected_closedBall_diff_two_balls NeZero.one_le

/-- The centre of the ball is a point of every standard ball with two balls removed. -/
theorem zero_mem_range_of_isStandardBallMinusTwoBalls (h : IsStandardBallMinusTwoBalls W ι) :
    (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ Set.range ι := by
  rw [h.2.1]
  refine ⟨by simp, ?_⟩
  rintro (h0 | h0)
  · rw [Metric.mem_ball, dist_comm, dist_zero_right, PiLp.norm_single] at h0
    norm_num at h0
  · rw [Metric.mem_ball, dist_comm, dist_zero_right, PiLp.norm_single] at h0
    norm_num at h0

/-- The centres of the two holes are not points of a standard ball with two balls removed. -/
theorem single_notMem_range (h : IsStandardBallMinusTwoBalls W ι) :
    (EuclideanSpace.single 0 (-(1 / 2)) : EuclideanSpace ℝ (Fin (m + 1))) ∉ Set.range ι ∧
      (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin (m + 1))) ∉ Set.range ι := by
  rw [h.2.1]
  exact ⟨fun hc => hc.2 (Or.inl (Metric.mem_ball_self (by norm_num))),
    fun hc => hc.2 (Or.inr (Metric.mem_ball_self (by norm_num)))⟩

/-- The map of a standard ball with two balls removed, followed by `z ↦ -z`, is no longer one,
although its image is the same: the outgoing sphere would be carried to the unit sphere by the
antipodal map. -/
theorem not_isStandardBallMinusTwoBalls_neg (h : IsStandardBallMinusTwoBalls W ι) :
    ¬ IsStandardBallMinusTwoBalls W (fun x => -ι x) := by
  intro h'
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨z⟩ := hne
  have h1 := h.2.2.2.2 z
  have h2 := h'.2.2.2.2 z
  simp only [h1] at h2
  have hz : ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by simp
  have h3 : (z : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
    have h4 : (2 : ℝ) • (z : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [h3] at hz
  simp at hz

/-- In dimension two the round pair of pants, the pair of pants of the two-dimensional theory
with its boundary circles read as the unit circle of the Euclidean plane, is a standard ball
with two balls removed. -/
theorem isStandardBallMinusTwoBalls_roundPantsBordism :
    IsStandardBallMinusTwoBalls roundPantsBordism roundPantsVal :=
  ⟨⟨isSmoothDomain_roundPantsVal.injective, isSmoothDomain_roundPantsVal.contMDiff,
    isSmoothDomain_roundPantsVal.lift, preserves_roundPantsVal⟩, range_roundPantsVal,
    roundPantsVal_inCollar_inl, roundPantsVal_inCollar_inr, roundPantsVal_outCollar⟩

end BallMinusTwoBalls

/-! ### The cylinder with a ball removed -/

section CylinderMinusBall

variable {m : ℕ} {Y : ClosedOrientedManifold m}
  {W W' : BordismB ((ClosedOrientedManifold.sphere m).sum Y) Y}
  {ι : W.carrier → (cylinder Y).carrier} {ι' : W'.carrier → (cylinder Y).carrier}
  {Φ Φ' : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1))
    (EuclideanSpace ℝ (Fin (m + 1))) (cylinder Y).carrier ∞}

/-- The points of the removed open ball are not points of the bordism. -/
theorem apply_notMem_range (h : IsCylinderMinusBall W ι Φ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) : Φ x ∉ Set.range ι := by
  rw [h.2.2.2.2.2.1]
  exact fun hc => hc ⟨x, by simpa using hx, rfl⟩

/-- The points of the boundary sphere of the removed ball are points of the bordism. -/
theorem apply_mem_range (h : IsCylinderMinusBall W ι Φ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ = 1) : Φ x ∈ Set.range ι :=
  ⟨_, h.2.2.2.2.2.2.1 ⟨x, by simp [hx]⟩⟩

/-- The bordism is not the whole cylinder: the centre of the ball is missing. -/
theorem not_surjective (h : IsCylinderMinusBall W ι Φ) : ¬ Function.Surjective ι := fun hs =>
  apply_notMem_range h (x := 0) (by simp) (hs _)

/-- The closed ball which is removed does not meet the end `{0} × Y` of the cylinder. -/
theorem apply_ne_inCollar (h : IsCylinderMinusBall W ι Φ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ ≤ 1) (y : Y.carrier) :
    Φ x ≠ (cylinder Y).inCollar (Manifold.halfLineMk 0, y) := by
  intro e
  rcases hx.lt_or_eq with hlt | heq
  · exact apply_notMem_range h hlt ⟨_, (h.2.2.2.2.2.2.2.1 y).trans e.symm⟩
  · have h1 := h.2.2.2.2.2.2.1 ⟨x, by simp [heq]⟩
    have h2 := h.1 (h1.trans (e.trans (h.2.2.2.2.2.2.2.1 y).symm))
    exact Sum.inl_ne_inr (Prod.mk.inj (W.injective_inCollar h2)).2

/-- The closed ball which is removed does not meet the end `{1} × Y` of the cylinder. -/
theorem apply_ne_outCollar (h : IsCylinderMinusBall W ι Φ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ ≤ 1) (y : Y.carrier) :
    Φ x ≠ (cylinder Y).outCollar (Manifold.halfLineMk 0, y) := by
  intro e
  rcases hx.lt_or_eq with hlt | heq
  · exact apply_notMem_range h hlt ⟨_, (h.2.2.2.2.2.2.2.2 y).trans e.symm⟩
  · have h1 := h.2.2.2.2.2.2.1 ⟨x, by simp [heq]⟩
    have h2 := h.1 (h1.trans (e.trans (h.2.2.2.2.2.2.2.2 y).symm))
    exact Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h2.symm⟩

/-- Two bordisms identified with the complement of the same ball in the cylinder, with the same
parametrisation of its boundary sphere, are equivalent: the class of the cylinder with a ball
removed depends only on the ball which is removed. -/
theorem equiv_of_isCylinderMinusBall (h : IsCylinderMinusBall W ι Φ)
    (h' : IsCylinderMinusBall W' ι' Φ') (hΦ : ∀ x, ‖x‖ ≤ 1 → Φ x = Φ' x) : W.Equiv W' := by
  have hrange : Set.range ι = Set.range ι' := by
    rw [h.2.2.2.2.2.1, h'.2.2.2.2.2.1]
    congr 1
    exact Set.image_congr fun x hx => hΦ x (by simpa using (Metric.mem_ball.1 hx).le)
  have hmem : ∀ x, ∃ y, ι' y = ι x := fun x => by
    have : ι x ∈ Set.range ι' := hrange ▸ Set.mem_range_self x
    exact this
  have hmem' : ∀ y, ∃ x, ι x = ι' y := fun y => by
    have : ι' y ∈ Set.range ι := hrange ▸ Set.mem_range_self y
    exact this
  choose ψ hψ using hmem
  choose φ hφ using hmem'
  have hleft : ∀ x, φ (ψ x) = x := fun x => h.1 ((hφ _).trans (hψ x))
  have hright : ∀ y, ψ (φ y) = y := fun y => h'.1 ((hψ _).trans (hφ y))
  have hψs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ := fun x =>
    h'.2.2.1 (𝓡∂ (m + 1)) ψ x (by
      rw [show ι' ∘ ψ = ι from funext hψ]
      exact h.2.1 x)
  have hφs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ := fun y =>
    h.2.2.1 (𝓡∂ (m + 1)) φ y (by
      rw [show ι ∘ φ = ι' from funext hφ]
      exact h'.2.1 y)
  refine equiv_of_boundary ⟨⟨ψ, φ, hleft, hright⟩, hψs, hφs⟩ (fun x => ?_) (fun x => ?_)
    fun y => ?_
  · have hι : W.orientation.PreservesAt (cylinder Y).orientation (ι' ∘ ψ) x := by
      rw [show ι' ∘ ψ = ι from funext hψ]
      exact h.2.2.2.1 x
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := ι') (h'.2.2.2.1 (ψ x)) hι
      (h'.2.1.mdifferentiableAt (by simp)) (hψs.mdifferentiableAt (by simp))
  · have key : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
          ι' (W'.inCollar (Manifold.halfLineMk 0, Sum.inl z)) := fun z =>
      (h.2.2.2.2.2.2.1 z).trans ((hΦ z (by simp)).trans (h'.2.2.2.2.2.2.1 z).symm)
    refine h'.1 ((hψ _).trans ?_)
    rcases x with z | y
    · exact key z
    · exact (h.2.2.2.2.2.2.2.1 y).trans (h'.2.2.2.2.2.2.2.1 y).symm
  · exact h'.1 ((hψ _).trans ((h.2.2.2.2.2.2.2.2 y).trans (h'.2.2.2.2.2.2.2.2 y).symm))

/-- Two bordisms identified with the complement of the same ball in the cylinder have the same
class in the bordism category. -/
theorem mk_eq_mk_of_isCylinderMinusBall (h : IsCylinderMinusBall W ι Φ)
    (h' : IsCylinderMinusBall W' ι' Φ') (hΦ : ∀ x, ‖x‖ ≤ 1 → Φ x = Φ' x) :
    Hom.mk W = Hom.mk W' :=
  Hom.mk_eq_mk (equiv_of_isCylinderMinusBall h h' hΦ)

/-- The class of a bordism identified with the complement of a ball in the cylinder over a
connected manifold is an elementary cobordism, and it is the same for all bordisms identified
with the complement of the same ball: the class of `M_{1,Y}^Y` depends only on the ball which
is removed and on the parametrisation of its boundary sphere. -/
theorem isPuncturedElementary_mk_of_isCylinderMinusBall (hY : ConnectedSpace Y.carrier)
    (h : IsCylinderMinusBall W ι Φ) (h' : IsCylinderMinusBall W' ι' Φ')
    (hΦ : ∀ x, ‖x‖ ≤ 1 → Φ x = Φ' x) :
    Hom.IsPuncturedElementary (Hom.mk W) ∧ Hom.mk W = Hom.mk W' :=
  ⟨.cylinderMinusBall hY W ι Φ h, mk_eq_mk_of_isCylinderMinusBall h h' hΦ⟩

/-- In dimension two the punctured annulus, the round annulus of the plane between the radii
`1 / 8` and `1` minus the open disc of radius `1 / 16` about `3 / 8`, is the cylinder over the
circle with a ball removed. -/
theorem isCylinderMinusBall_puncturedAnnulus :
    IsCylinderMinusBall puncturedAnnulus puncturedAnnulusMap puncturedAnnulusChart :=
  ⟨injective_puncturedAnnulusMap, contMDiff_puncturedAnnulusMap,
    contMDiffAt_of_puncturedAnnulusMap_comp, preserves_puncturedAnnulusMap, by
      rw [puncturedAnnulusChart_source]
      exact Metric.closedBall_subset_ball (by norm_num),
    range_puncturedAnnulusMap, puncturedAnnulusMap_inCollar_inl,
    puncturedAnnulusMap_inCollar_inr, puncturedAnnulusMap_outCollar⟩

end CylinderMinusBall

/-! ### The family: which morphisms are elementary -/

section Family

variable {m : ℕ}

/-- The reflection of the sphere behind `sphereFlip` changes the sign of the first coordinate of
a point and keeps the others. -/
theorem sphereReflection_apply (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (i : Fin (m + 1)) :
    @Subtype.val (EuclideanSpace ℝ (Fin (m + 1))) _ (sphereReflection m z) i =
      if i = 0 then -(z : EuclideanSpace ℝ (Fin (m + 1))) 0
      else (z : EuclideanSpace ℝ (Fin (m + 1))) i := by
  rw [coe_sphereReflection]
  split_ifs with hi
  · rw [hi, firstReflection_apply_zero]
  · rw [firstReflection_apply_of_ne _ _ hi]

/-- The reflection of the sphere behind `sphereFlip` is not the identity: it moves the point
`(1, 0, …, 0)` to its antipode. -/
theorem sphereReflection_single :
    @Subtype.val (EuclideanSpace ℝ (Fin (m + 1))) _
      (sphereReflection m ⟨EuclideanSpace.single 0 1, by simp⟩) = EuclideanSpace.single 0 (-1) := by
  rw [coe_sphereReflection, firstReflection_apply]
  ext i
  by_cases hi : i = 0
  · simp [hi]
    norm_num
  · simp [hi]

/-- An elementary cobordism has a non-empty end. -/
theorem nonempty_of_isPuncturedElementary {X Y : ClosedOrientedManifold m} {f : X ⟶ Y}
    (hf : Hom.IsPuncturedElementary f) : Nonempty X.carrier ∨ Nonempty Y.carrier := by
  induction hf with
  | ballMinusTwoBalls W ι h => exact Or.inr inferInstance
  | ball W ι h => exact Or.inr inferInstance
  | sphereMinusBall W ι h => exact Or.inl inferInstance
  | sphereMinusTwoBalls => exact Or.inl ⟨Sum.inl (Classical.arbitrary _)⟩
  | sumOfTwoBalls => exact Or.inr ⟨Sum.inl (Classical.arbitrary _)⟩
  | cylinderMinusBall hY W ι Φ h => exact Or.inl ⟨Sum.inl (Classical.arbitrary _)⟩

/-- The identity of the empty manifold, the empty cobordism, is not an elementary cobordism. -/
theorem not_isPuncturedElementary_id_unit :
    ¬ Hom.IsPuncturedElementary (𝟙 (𝟙_ (ClosedOrientedManifold m))) := fun h => by
  rcases nonempty_of_isPuncturedElementary h with ⟨⟨x⟩⟩ | ⟨⟨x⟩⟩ <;>
    exact isEmptyElim (α := Empty) x

/-- No elementary cobordism goes from a connected manifold to a non-empty manifold: when the
target is not empty the source contains the sphere and a further component, or is empty. -/
theorem not_isPuncturedElementary_of_connectedSpace {X Y : ClosedOrientedManifold m}
    (f : X ⟶ Y) (hX : ConnectedSpace X.carrier) (hY : Nonempty Y.carrier) :
    ¬ Hom.IsPuncturedElementary f := by
  intro hf
  induction hf with
  | ballMinusTwoBalls W ι h => exact not_connectedSpace_sum _ _ hX
  | ball W ι h =>
    obtain ⟨x⟩ := hX.toNonempty
    exact isEmptyElim (α := Empty) x
  | sphereMinusBall W ι h =>
    obtain ⟨y⟩ := hY
    exact isEmptyElim (α := Empty) y
  | sphereMinusTwoBalls =>
    obtain ⟨y⟩ := hY
    exact isEmptyElim (α := Empty) y
  | sumOfTwoBalls =>
    obtain ⟨x⟩ := hX.toNonempty
    exact isEmptyElim (α := Empty) x
  | cylinderMinusBall hY' W ι Φ h => exact not_connectedSpace_sum _ _ hX

/-- For `d ≥ 2` the cylinder over the sphere, the identity of the sphere in the bordism
category, is not an elementary cobordism. -/
theorem not_isPuncturedElementary_id_sphere [NeZero m] :
    ¬ Hom.IsPuncturedElementary (𝟙 (ClosedOrientedManifold.sphere m)) :=
  not_isPuncturedElementary_of_connectedSpace _ (Manifold.connectedSpace_sphere m) inferInstance

/-- An elementary cobordism from the empty manifold to a connected manifold is the class of a
standard ball. -/
theorem exists_isStandardBall_of_isEmpty_of_connectedSpace {X Y : ClosedOrientedManifold m}
    {f : X ⟶ Y} (hf : Hom.IsPuncturedElementary f) (hX : IsEmpty X.carrier)
    (hY : ConnectedSpace Y.carrier) :
    ∃ (eX : X = ClosedOrientedManifold.empty m) (eY : Y = ClosedOrientedManifold.sphere m)
      (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBall W ι ∧
        f = eqToHom eX ≫ (Hom.mk W : ClosedOrientedManifold.empty m ⟶
          ClosedOrientedManifold.sphere m) ≫ eqToHom eY.symm := by
  induction hf with
  | ballMinusTwoBalls W ι h => exact (hX.false (Sum.inl (Classical.arbitrary _))).elim
  | ball W ι h =>
    exact ⟨rfl, rfl, W, ι, h, by rw [eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]⟩
  | sphereMinusBall W ι h => exact (hX.false (Classical.arbitrary _)).elim
  | sphereMinusTwoBalls => exact (hX.false (Sum.inl (Classical.arbitrary _))).elim
  | sumOfTwoBalls => exact (not_connectedSpace_sum _ _ hY).elim
  | cylinderMinusBall hY' W ι Φ h => exact (hX.false (Sum.inl (Classical.arbitrary _))).elim

/-- An elementary cobordism from a connected manifold to the empty manifold is the class of a
standard ball with the opposite orientation. -/
theorem exists_isStandardBall_of_connectedSpace_of_isEmpty {X Y : ClosedOrientedManifold m}
    {f : X ⟶ Y} (hf : Hom.IsPuncturedElementary f) (hX : ConnectedSpace X.carrier)
    (hY : IsEmpty Y.carrier) :
    ∃ (eX : X = ClosedOrientedManifold.sphere m) (eY : Y = ClosedOrientedManifold.empty m)
      (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBall W ι ∧
        f = eqToHom eX ≫ (Hom.mk W.reverse : ClosedOrientedManifold.sphere m ⟶
          ClosedOrientedManifold.empty m) ≫ eqToHom eY.symm := by
  induction hf with
  | ballMinusTwoBalls W ι h => exact (hY.false (Classical.arbitrary _)).elim
  | ball W ι h => exact (hY.false (Classical.arbitrary _)).elim
  | sphereMinusBall W ι h =>
    exact ⟨rfl, rfl, W, ι, h, by rw [eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]⟩
  | sphereMinusTwoBalls => exact (not_connectedSpace_sum _ _ hX).elim
  | sumOfTwoBalls => exact (hY.false (Sum.inl (Classical.arbitrary _))).elim
  | cylinderMinusBall hY' W ι Φ h => exact (hY.false hY'.toNonempty.some).elim

/-- When the sphere is connected, an elementary cobordism from a manifold which is not connected
to the empty manifold is the sphere `S^d` with two balls removed: the cylinder over the sphere
with both ends incoming, the first through the reflection. -/
theorem eq_sphereMinusTwoBalls_of_not_connectedSpace_of_isEmpty
    (hS : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier)
    {X Y : ClosedOrientedManifold m} {f : X ⟶ Y} (hf : Hom.IsPuncturedElementary f)
    (hX : ¬ ConnectedSpace X.carrier) (hY : IsEmpty Y.carrier) :
    ∃ (eX : X = ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m)
      (eY : Y = 𝟙_ (ClosedOrientedManifold m)),
        f = eqToHom eX ≫ (((sphereFlip m).hom ▷ ClosedOrientedManifold.sphere m) ≫
          (Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendOut :
            (ClosedOrientedManifold.sphere m).reverse ⊗ ClosedOrientedManifold.sphere m ⟶
              𝟙_ (ClosedOrientedManifold m))) ≫ eqToHom eY.symm := by
  induction hf with
  | ballMinusTwoBalls W ι h => exact (hY.false (Classical.arbitrary _)).elim
  | ball W ι h => exact (hY.false (Classical.arbitrary _)).elim
  | sphereMinusBall W ι h => exact (hX hS).elim
  | sphereMinusTwoBalls =>
    exact ⟨rfl, rfl, by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]⟩
  | sumOfTwoBalls => exact (hY.false (Sum.inl (Classical.arbitrary _))).elim
  | cylinderMinusBall hY' W ι Φ h => exact (hY.false hY'.toNonempty.some).elim

/-- When the sphere is connected, an elementary cobordism from the empty manifold to a manifold
which is not connected is the connected sum of two balls: the cylinder over the sphere with both
ends outgoing, the second through the reflection. -/
theorem eq_sumOfTwoBalls_of_isEmpty_of_not_connectedSpace
    (hS : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier)
    {X Y : ClosedOrientedManifold m} {f : X ⟶ Y} (hf : Hom.IsPuncturedElementary f)
    (hX : IsEmpty X.carrier) (hY : ¬ ConnectedSpace Y.carrier) :
    ∃ (eX : X = 𝟙_ (ClosedOrientedManifold m))
      (eY : Y = ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m),
        f = eqToHom eX ≫ ((Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendIn :
            𝟙_ (ClosedOrientedManifold m) ⟶
              ClosedOrientedManifold.sphere m ⊗ (ClosedOrientedManifold.sphere m).reverse) ≫
          (ClosedOrientedManifold.sphere m ◁ (sphereFlip m).inv)) ≫ eqToHom eY.symm := by
  induction hf with
  | ballMinusTwoBalls W ι h => exact (hX.false (Sum.inl (Classical.arbitrary _))).elim
  | ball W ι h => exact (hY hS).elim
  | sphereMinusBall W ι h => exact (hX.false (Classical.arbitrary _)).elim
  | sphereMinusTwoBalls => exact (hX.false (Sum.inl (Classical.arbitrary _))).elim
  | sumOfTwoBalls =>
    exact ⟨rfl, rfl, by rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]⟩
  | cylinderMinusBall hY' W ι Φ h => exact (hX.false (Sum.inl (Classical.arbitrary _))).elim

section Given

variable [NeZero m]
  {W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
  {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- For `d ≥ 2` and a standard ball `W`, the only elementary cobordism from the empty manifold
to the sphere is the class of `W`: this is `M₀¹`, the `d`-ball. -/
theorem isPuncturedElementary_iff_eq_mk (h : IsStandardBall W ι)
    (f : 𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m) :
    Hom.IsPuncturedElementary f ↔ f = Hom.mk W := by
  constructor
  · intro hf
    obtain ⟨eX, eY, W', ι', h', e⟩ := exists_isStandardBall_of_isEmpty_of_connectedSpace hf
      ⟨fun x => isEmptyElim (α := Empty) x⟩ (Manifold.connectedSpace_sphere m)
    rw [e, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact mk_eq_mk_of_isStandardBall h' h
  · rintro rfl
    exact .ball W ι h

/-- For `d ≥ 2` and a standard ball `W`, the only elementary cobordism from the sphere to the
empty manifold is the class of `W` with the opposite orientation: this is `M₁⁰`, the sphere
`S^d` with a ball removed. -/
theorem isPuncturedElementary_iff_eq_mk_reverse (h : IsStandardBall W ι)
    (f : ClosedOrientedManifold.sphere m ⟶ 𝟙_ (ClosedOrientedManifold m)) :
    Hom.IsPuncturedElementary f ↔ f = Hom.mk W.reverse := by
  constructor
  · intro hf
    obtain ⟨eX, eY, W', ι', h', e⟩ := exists_isStandardBall_of_connectedSpace_of_isEmpty hf
      (Manifold.connectedSpace_sphere m) ⟨fun x => isEmptyElim (α := Empty) x⟩
    rw [e, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact mk_reverse_eq_mk_reverse_of_isStandardBall h' h
  · rintro rfl
    exact .sphereMinusBall W ι h

omit W ι in
/-- For `d ≥ 2` the only elementary cobordism from two spheres to the empty manifold is `M₂⁰`,
the sphere `S^d` with two balls removed. -/
theorem isPuncturedElementary_iff_eq_sphereMinusTwoBalls
    (f : ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m ⟶
      𝟙_ (ClosedOrientedManifold m)) :
    Hom.IsPuncturedElementary f ↔
      f = ((sphereFlip m).hom ▷ ClosedOrientedManifold.sphere m) ≫
        (Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendOut :
          (ClosedOrientedManifold.sphere m).reverse ⊗ ClosedOrientedManifold.sphere m ⟶
            𝟙_ (ClosedOrientedManifold m)) := by
  constructor
  · intro hf
    obtain ⟨eX, eY, e⟩ := eq_sphereMinusTwoBalls_of_not_connectedSpace_of_isEmpty
      (Manifold.connectedSpace_sphere m) hf (not_connectedSpace_sum _ _)
      ⟨fun x => isEmptyElim (α := Empty) x⟩
    rw [e, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  · rintro rfl
    exact .sphereMinusTwoBalls

omit W ι in
/-- For `d ≥ 2` the only elementary cobordism from the empty manifold to two spheres is `M₀²`,
the connected sum of two balls. -/
theorem isPuncturedElementary_iff_eq_sumOfTwoBalls
    (f : 𝟙_ (ClosedOrientedManifold m) ⟶
      ClosedOrientedManifold.sphere m ⊗ ClosedOrientedManifold.sphere m) :
    Hom.IsPuncturedElementary f ↔
      f = (Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendIn :
          𝟙_ (ClosedOrientedManifold m) ⟶
            ClosedOrientedManifold.sphere m ⊗ (ClosedOrientedManifold.sphere m).reverse) ≫
        (ClosedOrientedManifold.sphere m ◁ (sphereFlip m).inv) := by
  constructor
  · intro hf
    obtain ⟨eX, eY, e⟩ := eq_sumOfTwoBalls_of_isEmpty_of_not_connectedSpace
      (Manifold.connectedSpace_sphere m) hf ⟨fun x => isEmptyElim (α := Empty) x⟩
      (not_connectedSpace_sum _ _)
    rw [e, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  · rintro rfl
    exact .sumOfTwoBalls

end Given

/-- The connected sum of two balls and the sphere `S^d` with two balls removed are the two
halves of a non-degenerate pairing on the sphere, in every dimension: the first beside a
cylinder, followed by a cylinder beside the second, is the cylinder over the sphere. -/
theorem sumOfTwoBalls_sphereMinusTwoBalls_zigzag :
    (λ_ (ClosedOrientedManifold.sphere m)).inv ≫
      (((Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendIn :
            𝟙_ (ClosedOrientedManifold m) ⟶
              ClosedOrientedManifold.sphere m ⊗ (ClosedOrientedManifold.sphere m).reverse) ≫
          (ClosedOrientedManifold.sphere m ◁ (sphereFlip m).inv)) ▷
        ClosedOrientedManifold.sphere m) ≫
      (α_ (ClosedOrientedManifold.sphere m) (ClosedOrientedManifold.sphere m)
        (ClosedOrientedManifold.sphere m)).hom ≫
      (ClosedOrientedManifold.sphere m ◁
        (((sphereFlip m).hom ▷ ClosedOrientedManifold.sphere m) ≫
          (Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendOut :
            (ClosedOrientedManifold.sphere m).reverse ⊗ ClosedOrientedManifold.sphere m ⟶
              𝟙_ (ClosedOrientedManifold m)))) ≫
      (ρ_ (ClosedOrientedManifold.sphere m)).hom = 𝟙 (ClosedOrientedManifold.sphere m) := by
  have key : ((Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendIn :
        𝟙_ (ClosedOrientedManifold m) ⟶
          ClosedOrientedManifold.sphere m ⊗ (ClosedOrientedManifold.sphere m).reverse) ▷
      ClosedOrientedManifold.sphere m) ≫
      (α_ (ClosedOrientedManifold.sphere m) (ClosedOrientedManifold.sphere m).reverse
        (ClosedOrientedManifold.sphere m)).hom ≫
      (ClosedOrientedManifold.sphere m ◁
        (Hom.mk (cylinder (ClosedOrientedManifold.sphere m)).bendOut :
          (ClosedOrientedManifold.sphere m).reverse ⊗ ClosedOrientedManifold.sphere m ⟶
            𝟙_ (ClosedOrientedManifold m))) =
      (λ_ (ClosedOrientedManifold.sphere m)).hom ≫ (ρ_ (ClosedOrientedManifold.sphere m)).inv :=
    (ClosedOrientedManifold.exactPairing (ClosedOrientedManifold.sphere m)).evaluation_coevaluation'
  rw [comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, reassoc_of% key]
  simp

end Family

/-! ### Dimension two -/

section TwoDim

/-- For `d = 2` the ball `M₀¹` is the disc of the two-dimensional theory, read over the unit
circle of the Euclidean plane, and nothing else. -/
theorem isPuncturedElementary_iff_eq_mk_disc
    (f : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) :
    Hom.IsPuncturedElementary f ↔
      f = (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ circleSphereIso.hom := by
  rw [isPuncturedElementary_iff_eq_mk isStandardBall_roundDisc, mk_roundDisc]

/-- For `d = 2` the sphere with a disc removed `M₁⁰` is the cap of the two-dimensional theory,
read over the unit circle of the Euclidean plane, and nothing else. -/
theorem isPuncturedElementary_iff_eq_mk_cap
    (f : ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
    Hom.IsPuncturedElementary f ↔
      f = circleSphereIso.inv ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) := by
  rw [isPuncturedElementary_iff_eq_mk_reverse isStandardBall_roundDisc, mk_reverse_roundDisc]

/-- For `d = 2` the class of every standard disc with two discs removed is the class of the
pair of pants of the two-dimensional theory, read over the unit circle of the Euclidean plane. -/
theorem mk_eq_of_isStandardBallMinusTwoBalls
    {W : BordismB ((ClosedOrientedManifold.sphere 1).sum (ClosedOrientedManifold.sphere 1))
      (ClosedOrientedManifold.sphere 1)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (1 + 1))} (h : IsStandardBallMinusTwoBalls W ι) :
    (Hom.mk W : ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
        ClosedOrientedManifold.sphere 1) =
      (circleSphereIso.inv ⊗ₘ circleSphereIso.inv) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ circleSphereIso.hom := by
  rw [mk_eq_mk_of_isStandardBallMinusTwoBalls h isStandardBallMinusTwoBalls_roundPantsBordism]
  exact mk_roundPantsBordism

/-- For `d = 2` the pair of pants, read over the unit circle of the Euclidean plane, is an
elementary cobordism: the disc with two discs removed `M₂¹`. -/
theorem isPuncturedElementary_pants :
    Hom.IsPuncturedElementary ((circleSphereIso.inv ⊗ₘ circleSphereIso.inv) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ circleSphereIso.hom) := by
  rw [← mk_eq_of_isStandardBallMinusTwoBalls isStandardBallMinusTwoBalls_roundPantsBordism]
  exact .ballMinusTwoBalls _ _ isStandardBallMinusTwoBalls_roundPantsBordism

/-- For `d = 2` the class of the punctured annulus is an elementary cobordism: the cylinder
over the circle with a disc removed `M_{1,Y}^Y`, for `Y` the circle of complex numbers. -/
theorem isPuncturedElementary_mk_puncturedAnnulus :
    Hom.IsPuncturedElementary
      (Hom.mk puncturedAnnulus : ClosedOrientedManifold.sphere 1 ⊗ circle ⟶ circle) :=
  .cylinderMinusBall connectedSpace_circle _ _ _ isCylinderMinusBall_puncturedAnnulus

/-- **The ball, for `d = 2`.**  The round disc is identified with the closed unit disc of the
Euclidean plane by its embedding, which preserves orientation and carries its boundary circle
to the unit circle by the inclusion; so its class is an elementary cobordism, and so is the
class of its reverse. -/
theorem isStandardBall_roundDisc_and_isPuncturedElementary :
    IsStandardBall roundDisc roundDiscVal ∧
      Hom.IsPuncturedElementary
        (Hom.mk roundDisc : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) ∧
      Hom.IsPuncturedElementary
        (Hom.mk roundDisc.reverse :
          ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) :=
  ⟨isStandardBall_roundDisc, .ball _ _ isStandardBall_roundDisc,
    .sphereMinusBall _ _ isStandardBall_roundDisc⟩

/-- **The ball with two balls removed, for `d = 2`.**  The round pair of pants is identified
with the closed unit disc minus the open discs of radius `1 / 4` about `(-1 / 2, 0)` and
`(1 / 2, 0)` by its embedding, its first and second incoming circle going about the first and
the second hole; so its class is an elementary cobordism. -/
theorem isStandardBallMinusTwoBalls_roundPantsBordism_and_isPuncturedElementary :
    IsStandardBallMinusTwoBalls roundPantsBordism roundPantsVal ∧
      Hom.IsPuncturedElementary
        (Hom.mk roundPantsBordism :
          ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
            ClosedOrientedManifold.sphere 1) :=
  ⟨isStandardBallMinusTwoBalls_roundPantsBordism,
    .ballMinusTwoBalls _ _ isStandardBallMinusTwoBalls_roundPantsBordism⟩

/-- **The cylinder with a ball removed, for `d = 2`.**  The punctured annulus is identified by
its embedding with the complement, in the cylinder over the circle, of the open disc which the
chart cuts out, its incoming circles going to the boundary of that disc and to the incoming end
of the cylinder; so its class is an elementary cobordism. -/
theorem isCylinderMinusBall_puncturedAnnulus_and_isPuncturedElementary :
    IsCylinderMinusBall puncturedAnnulus puncturedAnnulusMap puncturedAnnulusChart ∧
      Hom.IsPuncturedElementary
        (Hom.mk puncturedAnnulus : ClosedOrientedManifold.sphere 1 ⊗ circle ⟶ circle) :=
  ⟨isCylinderMinusBall_puncturedAnnulus, isPuncturedElementary_mk_puncturedAnnulus⟩

/-- For `d = 2` the isomorphism `sphereFlip` does not depend on the reflection, nor on its being
a reflection: every diffeomorphism of the circle `S¹` which reverses the orientation gives the
same morphism from `S¹` to `S¹` with the opposite orientation. -/
theorem hom_sphereFlip_eq_ofDiffeo
    (r : (ClosedOrientedManifold.sphere 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (ClosedOrientedManifold.sphere 1).reverse.carrier)
    (hr : (ClosedOrientedManifold.sphere 1).orientation.Preserves
      (ClosedOrientedManifold.sphere 1).reverse.orientation r) :
    (sphereFlip 1).hom = Hom.ofDiffeo r hr := by
  have h1 := mk_ofDiffeo_eq_of_circle (circleSphereDiffeo.trans (sphereReflection 1))
    (circleSphereDiffeo.trans r)
    (preserves_circleSphereDiffeo.diffeomorph_trans (preserves_sphereReflection 1))
    (preserves_circleSphereDiffeo.diffeomorph_trans hr)
  have h2 := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq circleSphereDiffeo preserves_circleSphereDiffeo
    (sphereReflection 1) (preserves_sphereReflection 1)
    (preserves_circleSphereDiffeo.diffeomorph_trans (preserves_sphereReflection 1))
  have h3 := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq circleSphereDiffeo preserves_circleSphereDiffeo
    r hr (preserves_circleSphereDiffeo.diffeomorph_trans hr)
  have h4 : circleSphereIso.hom ≫ (sphereFlip 1).hom =
      circleSphereIso.hom ≫ (Hom.ofDiffeo r hr : ClosedOrientedManifold.sphere 1 ⟶
        (ClosedOrientedManifold.sphere 1).reverse) := h2.trans (h1.trans h3.symm)
  exact (cancel_epi circleSphereIso.hom).1 h4

/-- For `d = 2` the sphere with two discs removed does not depend on the reflection chosen: the
cylinder over the circle with both ends incoming, the first read through any diffeomorphism of
the circle which reverses the orientation, is an elementary cobordism. -/
theorem isPuncturedElementary_whiskerRight_ofDiffeo_comp
    (r : (ClosedOrientedManifold.sphere 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (ClosedOrientedManifold.sphere 1).reverse.carrier)
    (hr : (ClosedOrientedManifold.sphere 1).orientation.Preserves
      (ClosedOrientedManifold.sphere 1).reverse.orientation r) :
    Hom.IsPuncturedElementary
      (((Hom.ofDiffeo r hr : ClosedOrientedManifold.sphere 1 ⟶
          (ClosedOrientedManifold.sphere 1).reverse) ▷ ClosedOrientedManifold.sphere 1) ≫
        (Hom.mk (cylinder (ClosedOrientedManifold.sphere 1)).bendOut :
          (ClosedOrientedManifold.sphere 1).reverse ⊗ ClosedOrientedManifold.sphere 1 ⟶
            𝟙_ (ClosedOrientedManifold 1))) := by
  rw [← hom_sphereFlip_eq_ofDiffeo r hr]
  exact .sphereMinusTwoBalls

/-- For `d = 2` the connected sum of two discs does not depend on the reflection chosen. -/
theorem isPuncturedElementary_comp_whiskerLeft_ofDiffeo
    (r : (ClosedOrientedManifold.sphere 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (ClosedOrientedManifold.sphere 1).reverse.carrier)
    (hr : (ClosedOrientedManifold.sphere 1).orientation.Preserves
      (ClosedOrientedManifold.sphere 1).reverse.orientation r) :
    Hom.IsPuncturedElementary
      ((Hom.mk (cylinder (ClosedOrientedManifold.sphere 1)).bendIn :
          𝟙_ (ClosedOrientedManifold 1) ⟶
            ClosedOrientedManifold.sphere 1 ⊗ (ClosedOrientedManifold.sphere 1).reverse) ≫
        (ClosedOrientedManifold.sphere 1 ◁
          (Hom.ofDiffeo r.symm hr.diffeomorph_symm :
            (ClosedOrientedManifold.sphere 1).reverse ⟶ ClosedOrientedManifold.sphere 1))) := by
  have h : (Hom.ofDiffeo r.symm hr.diffeomorph_symm :
      (ClosedOrientedManifold.sphere 1).reverse ⟶ ClosedOrientedManifold.sphere 1) =
      (sphereFlip 1).inv := by
    have e : (ClosedOrientedManifold.isoOfDiffeo r hr).hom = (sphereFlip 1).hom :=
      (hom_sphereFlip_eq_ofDiffeo r hr).symm
    have e' : ClosedOrientedManifold.isoOfDiffeo r hr = sphereFlip 1 := Iso.ext e
    exact congrArg Iso.inv e'
  rw [h]
  exact .sumOfTwoBalls

section Laws

variable {B : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.sphere 1)}
  {β : B.carrier → EuclideanSpace ℝ (Fin (1 + 1))}
  {W : BordismB ((ClosedOrientedManifold.sphere 1).sum (ClosedOrientedManifold.sphere 1))
    (ClosedOrientedManifold.sphere 1)}
  {ι : W.carrier → EuclideanSpace ℝ (Fin (1 + 1))}

/-- For `d = 2` the ball is a left unit for the ball with two balls removed: a disc glued into
the first hole gives the cylinder. -/
theorem mk_whiskerRight_comp_mk (hB : IsStandardBall B β)
    (hW : IsStandardBallMinusTwoBalls W ι) :
    ((Hom.mk B : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) ▷
        ClosedOrientedManifold.sphere 1) ≫
      (Hom.mk W : ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
        ClosedOrientedManifold.sphere 1) = (λ_ (ClosedOrientedManifold.sphere 1)).hom := by
  rw [mk_eq_mk_of_isStandardBall hB isStandardBall_roundDisc,
    mk_eq_mk_of_isStandardBallMinusTwoBalls hW isStandardBallMinusTwoBalls_roundPantsBordism,
    mk_roundPantsBordism]
  exact mk_roundDisc_whiskerRight_comp_roundPants

/-- For `d = 2` the ball is a right unit for the ball with two balls removed: a disc glued into
the second hole gives the cylinder. -/
theorem whiskerLeft_mk_comp_mk (hB : IsStandardBall B β)
    (hW : IsStandardBallMinusTwoBalls W ι) :
    (ClosedOrientedManifold.sphere 1 ◁
        (Hom.mk B : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1)) ≫
      (Hom.mk W : ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
        ClosedOrientedManifold.sphere 1) = (ρ_ (ClosedOrientedManifold.sphere 1)).hom := by
  rw [mk_eq_mk_of_isStandardBall hB isStandardBall_roundDisc,
    mk_eq_mk_of_isStandardBallMinusTwoBalls hW isStandardBallMinusTwoBalls_roundPantsBordism,
    mk_roundPantsBordism]
  exact whiskerLeft_mk_roundDisc_comp_roundPants

omit B β in
/-- For `d = 2` the ball with two balls removed is commutative: exchanging the two holes does
not change its class. -/
theorem braiding_hom_comp_mk (hW : IsStandardBallMinusTwoBalls W ι) :
    (β_ (ClosedOrientedManifold.sphere 1) (ClosedOrientedManifold.sphere 1)).hom ≫
      (Hom.mk W : ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
        ClosedOrientedManifold.sphere 1) = Hom.mk W := by
  rw [mk_eq_mk_of_isStandardBallMinusTwoBalls hW isStandardBallMinusTwoBalls_roundPantsBordism,
    mk_roundPantsBordism]
  exact braiding_hom_comp_roundPants

end Laws

/-- The round disc together with a closed sphere is not an elementary cobordism: it is not
connected. -/
theorem not_isPuncturedElementary_mk_roundDiscWithSphere :
    ¬ Hom.IsPuncturedElementary
      (Hom.mk roundDiscWithSphere :
        𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) := by
  intro hf
  have e := (isPuncturedElementary_iff_eq_mk isStandardBall_roundDisc _).1 hf
  have := connectedSpace_of_isStandardBall isStandardBall_roundDisc
  exact not_connectedSpace_roundDiscWithSphere (Hom.mk_eq_mk_iff.1 e.symm).connectedSpace

/-- The cap together with a closed sphere is not an elementary cobordism: two closed spheres
are not one. -/
theorem not_isPuncturedElementary_mk_reverse_comp :
    ¬ Hom.IsPuncturedElementary
      ((Hom.mk roundDisc.reverse :
          ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫
        (Hom.mk roundDisc : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) ≫
        (Hom.mk roundDisc.reverse :
          ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1))) := by
  intro hf
  have e := (isPuncturedElementary_iff_eq_mk_reverse isStandardBall_roundDisc _).1 hf
  refine mk_roundDisc_comp_mk_reverse_roundDisc_comp_self_ne ?_
  rw [Category.assoc, e]

/-- Two caps side by side are not an elementary cobordism: they are not the sphere with two
discs removed, whose zigzag with the connected sum of two discs is the cylinder, while the
cylinder over the circle is not made of two pieces with one boundary circle each. -/
theorem not_isPuncturedElementary_tensorHom :
    ¬ Hom.IsPuncturedElementary
      (((Hom.mk roundDisc.reverse :
            ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) ⊗ₘ
          (Hom.mk roundDisc.reverse :
            ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1))) ≫
        (λ_ (𝟙_ (ClosedOrientedManifold 1))).hom) := by
  intro hf
  have e := (isPuncturedElementary_iff_eq_sphereMinusTwoBalls _).1 hf
  have hz := sumOfTwoBalls_sphereMinusTwoBalls_zigzag (m := 1)
  rw [← e, zigzag_tensorHom] at hz
  exact comp_ne_id_sphere_one _ _ hz

end TwoDim

/-! ### Dimension three -/

section ThreeDim

/-- **The ball, for `d = 3`.**  There is a standard ball in dimension three, the closed unit
ball of Euclidean 3-space with the unit sphere as its outgoing end; its class and the class of
its reverse are elementary cobordisms. -/
theorem exists_isStandardBall_three :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (2 + 1))),
      IsStandardBall W ι ∧ Hom.IsPuncturedElementary (Hom.mk W) ∧
        Hom.IsPuncturedElementary (Hom.mk W.reverse) := by
  obtain ⟨W, ι, hs, ho, hr, hc⟩ := exists_spaceBall
  have h : IsStandardBall W ι := ⟨⟨hs.injective, hs.contMDiff, hs.lift, ho⟩, hr, hc⟩
  exact ⟨W, ι, h, .ball W ι h, .sphereMinusBall W ι h⟩

/-- For `d = 3` exactly one cobordism from the empty surface to the sphere `S²` is elementary:
the 3-ball `M₀¹`. -/
theorem existsUnique_isPuncturedElementary_unit_sphere_three :
    ∃! f : 𝟙_ (ClosedOrientedManifold 2) ⟶ ClosedOrientedManifold.sphere 2,
      Hom.IsPuncturedElementary f := by
  obtain ⟨W, ι, h, hW, -⟩ := exists_isStandardBall_three
  exact ⟨Hom.mk W, hW, fun f hf => (isPuncturedElementary_iff_eq_mk h f).1 hf⟩

/-- For `d = 3` exactly one cobordism from the sphere `S²` to the empty surface is elementary:
the sphere `S³` with a ball removed `M₁⁰`. -/
theorem existsUnique_isPuncturedElementary_sphere_unit_three :
    ∃! f : ClosedOrientedManifold.sphere 2 ⟶ 𝟙_ (ClosedOrientedManifold 2),
      Hom.IsPuncturedElementary f := by
  obtain ⟨W, ι, h, -, hW⟩ := exists_isStandardBall_three
  exact ⟨Hom.mk W.reverse, hW, fun f hf => (isPuncturedElementary_iff_eq_mk_reverse h f).1 hf⟩

/-- **The ball with two balls removed, for `d = 3`.**  There is a standard ball with two balls
removed in dimension three, the closed unit ball of Euclidean 3-space minus the open balls of
radius `1 / 4` about `(-1 / 2, 0, 0)` and `(1 / 2, 0, 0)`; it is connected and its class is an
elementary cobordism. -/
theorem exists_isStandardBallMinusTwoBalls_three :
    ∃ (W : BordismB ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
        (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → EuclideanSpace ℝ (Fin (2 + 1))),
      IsStandardBallMinusTwoBalls W ι ∧ ConnectedSpace W.carrier ∧
        Hom.IsPuncturedElementary (Hom.mk W) := by
  obtain ⟨W, ι, hs, ho, hr, hl, hr', hc⟩ := exists_spaceBallMinusTwoBalls
  have h : IsStandardBallMinusTwoBalls W ι :=
    ⟨⟨hs.injective, hs.contMDiff, hs.lift, ho⟩, hr, hl, hr', hc⟩
  exact ⟨W, ι, h, connectedSpace_of_isStandardBallMinusTwoBalls h, .ballMinusTwoBalls W ι h⟩

end ThreeDim

end BordismB.BallsRemovedSanity
