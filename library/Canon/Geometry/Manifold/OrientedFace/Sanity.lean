import Canon.Lemmas.ComplementaryLemmas.OrientedFace
import Canon.Manifold.Models.ClosedBallBoundary

namespace ComplementaryLemmas.OrientedFaceSanity

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J 1 W]

/-- An oriented face that is the whole boundary is the same as an oriented boundary. -/
theorem isBoundary_iff_isOrientedFace [IsManifold I 1 N] {oN : Manifold.Orientation I N}
    {oW : Manifold.Orientation J W} {j : N → W} (hj : ContMDiff I J ∞ j) :
    oN.IsBoundary j oW ↔
      IsOrientedFace I oN.toFun univ j oW ∧ IsEmbedding j ∧ range j = J.boundary W :=
  OrientedFace.isBoundary_iff hj

/-- The orientation of a face is determined by that of the manifold. -/
theorem toFun_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {oN oN' : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j : N → W} {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW)
    (h' : IsOrientedFace I oN' A j oW) {x : N} (hx : I.IsInteriorPoint x) (hA : A ∈ 𝓝 x) :
    oN x = oN' x :=
  (OrientedFace.toFun_eq_iff h h' hx hA).2 rfl

end General

section Ball

variable (n : ℕ) [NeZero n]

/-- The unit sphere, with its standard orientation, is an oriented face of the unit ball. -/
theorem isOrientedFace_sphere : IsOrientedFace (𝓡 n) (sphereOrientation n).toFun univ
    (ClosedBall.sphereInclusion n) (ClosedBall.orientation (n + 1)) :=
  ((OrientedFace.isBoundary_iff (ClosedBall.contMDiff_sphereInclusion n)).1
    (ClosedBall.isBoundary_sphereInclusion n)).1

/-- With the opposite orientation the unit sphere is no oriented face of the unit ball. -/
theorem not_isOrientedFace_neg_sphere : ¬ IsOrientedFace (𝓡 n) (-sphereOrientation n).toFun univ
    (ClosedBall.sphereInclusion n) (ClosedBall.orientation (n + 1)) := by
  intro h
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h1 := toFun_eq (isOrientedFace_sphere n) h (x := x)
    BoundarylessManifold.isInteriorPoint Filter.univ_mem
  exact Module.Ray.ne_neg_self _ h1

end Ball

end ComplementaryLemmas.OrientedFaceSanity
