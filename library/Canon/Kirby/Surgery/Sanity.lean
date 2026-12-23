/-
Tests for surgery on framed links in the 3-sphere.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.BentSphere
import Canon.Lemmas.Manifold.LinkingFormHomeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.DehnSurgeryLink
import Canon.Lemmas.Manifold3.LensSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.Manifold3.UnknotSurgeryMirror
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold.LinkingForm.Sanity
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.Models.Standard

/-!
# Tests for surgery on framed links in the 3-sphere

Examples: the link without components gives the 3-sphere, and exactly the oriented manifolds
diffeomorphic to it; the great circle gives the 3-sphere exactly for the framings `1` and `-1`;
with framing `0` it gives `S¹ × S²`; the Hopf link with any framing on one component and the
framing `0` on the other one gives the 3-sphere; the trefoil with framing `1` gives an integral
homology sphere which is not simply connected; these results also exist among the closed
3-manifolds charted over the half-space.

Existence: every framed link in the 3-sphere has a result of surgery, a compact connected
Hausdorff oriented smooth 3-manifold, namely an oriented Dehn surgery with coefficients `0/1` in
a tube adapted to the framing; and an oriented Dehn surgery with integral coefficients `k i / 1`
along any tube is a result of surgery on the link framed by the linking numbers of the components
with the parallels of the tube plus `k i`.

Properties: a result of surgery is a smooth manifold, so that the sphere with a `C¹` atlas that is
not smooth is none; it is compact, connected, Hausdorff, not empty and of dimension 3,
and it has no boundary, being locally homeomorphic to the Euclidean 3-space;
results of surgery are closed under orientation-preserving diffeomorphisms; a result of surgery
is a Dehn surgery on the link, with coefficients `0/1` in a tube adapted to the framing, and in it
the parallels of the tube bound discs.

Surgery on a knot: for a knot with framing `f` the first homology group of a result of surgery is
cyclic of order `|f|`, infinite cyclic for `f = 0`; so the manifold determines the framing up to
sign, the framings `1` and `-1` give integral homology spheres, and a simply connected result
forces them; two results of surgery on the same framed knot have isomorphic fundamental groups;
and a result of surgery on the trefoil has a commutative fundamental group exactly for the
framings `5` and `7`, not for `-5` and `-7`: the result sees the sign of the framing.

Uniqueness: two results of surgery on the same framed link are homeomorphic, whatever the tubes,
the attaching maps and the identifications with the boundary of the trace; so every result of
surgery on the link without components, on the great circle with framing `1` or `-1`, or on the
Hopf link with a framing `0` is homeomorphic to the 3-sphere, and every result on the great circle
with framing `0` to `S¹ × S²`.  The homeomorphism between two results can be chosen to preserve
orientation on a non-empty open set: the result is unique as an oriented manifold, and it
corresponds in this way to every oriented Dehn surgery with coefficients `0/1` along a tube
adapted to the framing.  For manifolds without boundary the homeomorphism is smooth on a
non-empty open set and carries one orientation to the other there; so a manifold which is a
result of surgery with both of its orientations has a homeomorphism that reverses the orientation
on an open set.

Isotopy: the results of surgery depend only on the isotopy class of the framed link, in which the
components are neither numbered nor oriented.

Diffeomorphisms of the sphere and the mirror image: a result of surgery on a framed link is a
result of surgery on the image of the link under an orientation-preserving diffeomorphism of the
sphere, with the same framings; with the opposite orientation it is a result of surgery on the
mirror image of the link, its image under an orientation-reversing diffeomorphism of the sphere,
with the opposite framings.  The great circle is its own mirror image, so reversing the sign of
its framing reverses the orientation of the result.

The trace: a result of surgery is the boundary of the closed 4-ball with handles `D² × D²`
attached along the tube, a compact connected Hausdorff space in which the ball and the handles
are embedded.

The boundary of the trace along any tube: for every tube of a link, whatever the linking numbers
of its parallels, the boundary of the trace is a closed connected topological 3-manifold, whose
part outside the handles is the exterior of the link; two tubes of one link whose parallels have
the same linking numbers give homeomorphic boundaries, by a homeomorphism that is an
orientation-preserving diffeomorphism of the sphere outside the solid tori; for a knot the first
homology group of the boundary is cyclic of order the absolute value of the linking number of the
parallel, so that tubes of knots with homeomorphic boundaries have the same linking number up to
sign, and the tube of the great circle that twists `k` times gives a space with first homology
group `ℤ/k`.

Lens spaces: for `p ≥ 1` the boundary of the trace along the tube of the great circle that twists
`p` times is the lens space `L(p, 1)`, and so is every result of surgery on the great circle with
framing `p`.

The oriented result: surgery on the great circle with framing `-4` gives the lens space
`L(4, 1)`, the orbit space of the unit quaternions under the subgroup `{1, i, -1, -i}`, with the
orientation that comes from the orientation of the 3-sphere as the boundary of the 4-ball, and
not with the opposite orientation; surgery with framing `4` gives it with the opposite
orientation, and not with the one that comes from the sphere.  Unlike the sphere, this manifold
has no homeomorphism onto itself that reverses the orientation at a point where it is
differentiable, since its linking form takes the value `1/4`, and not `-1/4`, on a class of order
four.
-/

namespace Kirby.SurgerySanity

open scoped Manifold ContDiff
open Metric Module

universe u

/-- A framed link in the 3-sphere whose only component is the great circle
`t ↦ (cos t, sin t, 0, 0)` is the great circle of `Knot.SphereTube` with its framing. -/
theorem eq_greatCircle (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    L = ⟨Knot.SphereTube.greatCircle, fun _ => L.framing 0⟩ := by
  obtain ⟨K, f⟩ := L
  have hK : K = Knot.SphereTube.greatCircle := Knot.Link.ext fun i t => Subtype.ext (by
    rw [Fin.fin_one_eq_zero i, Knot.SphereTube.coe_greatCircle]
    exact hL t)
  have hf : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  subst hK
  change (⟨_, f⟩ : Knot.IntFramedLink _ _ 1) = ⟨_, fun _ => f 0⟩
  rw [← hf]

/-! ### Examples -/

/-- Surgery on the framed link without components gives the 3-sphere, with its orientation as the
boundary of the 4-ball. -/
theorem isSurgery_sphere_of_fin_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  Kirby.isSurgery_sphere_of_fin_zero L

/-- The results of surgery on the framed link without components are exactly the oriented
3-manifolds that are diffeomorphic to the 3-sphere by a diffeomorphism preserving the
orientations. -/
theorem isSurgery_fin_zero_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (o : Manifold.Orientation (𝓡 3) N) :
    IsSurgery L N o ↔ (Manifold.sphereOrientation 3).Diffeomorphic o :=
  Kirby.isSurgery_fin_zero_iff L o

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `1` gives the 3-sphere
with its orientation as the boundary of the 4-ball. -/
theorem isSurgery_greatCircle_one
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 1) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  rw [eq_greatCircle L hL, hf]
  exact Kirby.isSurgery_greatCircle_one

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `-1` gives the 3-sphere
with its orientation as the boundary of the 4-ball. -/
theorem isSurgery_greatCircle_neg_one
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = -1) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  rw [eq_greatCircle L hL, hf]
  exact Kirby.isSurgery_greatCircle_neg_one

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `0` gives `S¹ × S²`, with
any orientation. -/
theorem isSurgery_greatCircle_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSurgery L (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o := by
  rw [eq_greatCircle L hL, hf]
  exact Kirby.isSurgery_greatCircle_zero o

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `0` does not give the
3-sphere, whatever the orientation, although surgery with framing `1` or `-1` does: the framing
matters. -/
theorem not_isSurgery_greatCircle_zero_sphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  rw [eq_greatCircle L hL, hf]
  exact Kirby.not_isSurgery_greatCircle_zero_sphere o

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with a framing other than `1` and `-1`
does not give the 3-sphere, whatever the orientation. -/
theorem not_isSurgery_greatCircle_sphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : L.framing 0 ≠ 1) (h2 : L.framing 0 ≠ -1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  intro h
  rw [eq_greatCircle L hL] at h
  obtain ⟨-, T, hT, e, -⟩ := h
  have h0 : (T.corePair 0).sphereLinkingNumber 0 1 = L.framing 0 := hT 0
  exact (Kirby.isEmpty_homeomorph_sphere_boundary_of_sphereLinkingNumber_ne T
    (fun h => h1 (h0.symm.trans h)) (fun h => h2 (h0.symm.trans h))).false e

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` gives the 3-sphere, with its
orientation as the boundary of the 4-ball, exactly if the framing is `1` or `-1`. -/
theorem isSurgery_greatCircle_sphere_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ↔
      L.framing 0 = 1 ∨ L.framing 0 = -1 := by
  constructor
  · intro h
    by_contra hn
    exact not_isSurgery_greatCircle_sphere L hL (fun h1 => hn (Or.inl h1))
      (fun h2 => hn (Or.inr h2)) _ h
  · intro hn
    rw [eq_greatCircle L hL]
    exact Kirby.isSurgery_greatCircle hn

/-- Surgery on the Hopf link formed by the great circles `t ↦ (cos t, sin t, 0, 0)` and
`t ↦ (0, 0, cos t, sin t)`, with any framing on the first circle and the framing `0` on the second
one, gives the 3-sphere with its orientation as the boundary of the 4-ball.  With the first
circle alone this happens only for the framings `1` and `-1`: each component has its own
framing, and the second handle cancels the first one. -/
theorem isSurgery_hopf_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (hf : L.framing 1 = 0) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  obtain ⟨K, f⟩ := L
  obtain rfl : K = complexHopf := eq_complexHopf h0 h1
  obtain ⟨h, g, hg⟩ := Trace.exists_homeomorph_sphere_boundary_hopfTube (f 0)
  refine ⟨inferInstance, hopfTube (f 0), fun i => ?_, h, g, hg⟩
  rw [sphereLinkingNumber_corePair_hopfTube]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [Fin.fin_one_eq_zero j]
    exact hf.symm

/-- Surgery on the trefoil, the torus knot `T(2, 3)`, with framing `1` has a result which is an
integral homology sphere but is not simply connected, so that it is not the 3-sphere, although
surgery on the great circle with framing `1` gives the 3-sphere: the knot matters, not only the
framing. -/
theorem exists_isSurgery_trefoil_not_simplyConnectedSpace (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsSurgery ⟨Knot.torusKnot 2 3 h, fun _ => 1⟩ N oN ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) N ∧ ¬ SimplyConnectedSpace N := by
  obtain ⟨N, _, _, _, _, oN, hs, hH, hsc, -⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h
  obtain ⟨hh, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  refine ⟨N, inferInstance, inferInstance, inferInstance, oN, ?_, hH, hsc⟩
  exact ⟨inferInstance, (Knot.TorusKnotTube.tube 2 3 h (-6)).twist fun _ => 1,
    Knot.Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed
      (Knot.TorusKnotTube.isZeroFramed_tube 2 3 h)
      (Knot.TorusKnotTube.preservesOrientation_tube 2 3 h (-6)) _, hh, g, h1, h2, h3⟩

/-! ### Existence, and the link with Dehn surgery -/

/-- Integral Dehn surgery is surgery on a framed link.  Let `T` be a tube of a link in the
3-sphere, and let the oriented 3-manifold `(M, o)` be obtained from the sphere, oriented as the
boundary of the 4-ball, by the oriented Dehn surgery along `T` with the coefficients `k i / 1`:
the meridian of the `i`-th new solid torus runs once along the `i`-th component, as the parallel
of `T` does, and `k i` times around it.  Then `(M, o)` is a result of surgery on the link, its
`i`-th component framed by its linking number with the parallel of `T` plus `k i`. -/
theorem isSurgery_of_isOrientedDehnSurgery {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube K)
    (k : Fin n → ℤ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T k (fun _ => 1) o) :
    IsSurgery ⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1 + k i⟩ M o := by
  obtain ⟨h, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  exact ⟨inferInstance, T.twist k, fun i =>
    Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 k i, h, g, h1, h2,
    h3⟩

/-- Every framed link in the 3-sphere has a result of surgery: a compact connected Hausdorff
oriented smooth 3-manifold, obtained by an oriented Dehn surgery along a tube whose parallels
have the framings as their linking numbers with the components. -/
theorem exists_isSurgery_framedLink {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ IsSurgery L M o := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  have hdet : ∀ i : Fin n, (fun _ : Fin n => (0 : ℤ)) i * (fun _ : Fin n => (0 : ℤ)) i -
      (fun _ : Fin n => (1 : ℤ)) i * (fun _ : Fin n => (-1 : ℤ)) i = 1 := fun _ => by norm_num
  obtain ⟨oM, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨h, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  have hsur : IsSurgery L _ oM := ⟨inferInstance, T, hlk, h, g, h1, h2, h3⟩
  exact ⟨_, inferInstance, inferInstance, inferInstance, oM, hs.1, hsur.compactSpace,
    hsur.connectedSpace, hsur⟩

/-! ### Closed 3-manifolds charted over the half-space -/

/-- The link without components has a result of surgery among the closed connected oriented
3-manifolds charted over the half-space: the 3-sphere in that form. -/
theorem exists_closed_isSurgery_fin_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M),
      IsSurgery L M o ∧ Nonempty (M ≃ₜ ↥{x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1}) := by
  have hs : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1} := by
    ext x
    simp
  exact ⟨Manifold3.ThreeSphere, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Manifold3.ThreeSphere.connectedSpace,
    Manifold3.ThreeSphere.orientation,
    (Kirby.isSurgery_sphere_of_fin_zero L).of_diffeomorphic
      ⟨Manifold3.ThreeSphere.ofSphere, Manifold3.ThreeSphere.preserves_ofSphere⟩,
    ⟨Manifold3.ThreeSphere.ofSphere.toHomeomorph.symm.trans (Homeomorph.setCongr hs)⟩⟩

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` with framing `1` or `-1` has a result of surgery
among the closed connected oriented 3-manifolds charted over the half-space: the 3-sphere in
that form. -/
theorem exists_closed_isSurgery_greatCircle
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 1 ∨ L.framing 0 = -1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M),
      IsSurgery L M o ∧ Nonempty (M ≃ₜ ↥{x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1}) := by
  have hs : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1} := by
    ext x
    simp
  have h : IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) := by
    rw [eq_greatCircle L hL]
    exact Kirby.isSurgery_greatCircle hf
  exact ⟨Manifold3.ThreeSphere, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Manifold3.ThreeSphere.connectedSpace,
    Manifold3.ThreeSphere.orientation,
    h.of_diffeomorphic ⟨Manifold3.ThreeSphere.ofSphere, Manifold3.ThreeSphere.preserves_ofSphere⟩,
    ⟨Manifold3.ThreeSphere.ofSphere.toHomeomorph.symm.trans (Homeomorph.setCongr hs)⟩⟩

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` with framing `0` has a result of surgery among
the closed connected oriented 3-manifolds charted over the half-space: the product `S¹ × S²` in
that form. -/
theorem exists_closed_isSurgery_greatCircle_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M),
      IsSurgery L M o ∧
        Nonempty (M ≃ₜ Circle × ↥{x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1}) := by
  have hs : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} := by
    ext x
    simp
  have h : IsSurgery L (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)) := by
    rw [eq_greatCircle L hL, hf]
    exact Kirby.isSurgery_greatCircle_zero _
  exact ⟨Manifold3.CircleSphere, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Manifold3.CircleSphere.connectedSpace,
    Manifold3.CircleSphere.orientation,
    h.of_diffeomorphic ⟨Manifold3.CircleSphere.ofProd, Manifold3.CircleSphere.preserves_ofProd⟩,
    ⟨Manifold3.CircleSphere.toProd.trans
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.setCongr hs))⟩⟩

/-- Every framed link in the 3-sphere has a result of surgery among the closed connected oriented
3-manifolds charted over the half-space: a result over the Euclidean 3-space, charted over the
half-space instead. -/
theorem exists_closed_isSurgery_framedLink {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M), IsSurgery L M o := by
  obtain ⟨N, _, _, _, oN, hT2, hC, hConn, hs⟩ := exists_isSurgery_framedLink L
  have h2 : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  exact ⟨Manifold.OverHalfSpace 3 N, inferInstance, hT2, h2, inferInstance, inferInstance, hC,
    inferInstance, hConn, Manifold.OverHalfSpace.orientation 3 oN,
    hs.of_diffeomorphic ⟨Manifold.OverHalfSpace.diffeomorph 3 N ∞,
      Manifold.ModelChange.preserves_equiv _ _ _⟩⟩

/-! ### Properties of the results of surgery -/

/-- A manifold obtained by surgery on a framed link is not empty. -/
theorem nonempty {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : Nonempty M :=
  h.nonempty

/-- A manifold obtained by surgery on a framed link is compact. -/
theorem compactSpace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : CompactSpace M :=
  h.compactSpace

/-- A manifold obtained by surgery on a framed link is connected. -/
theorem connectedSpace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : ConnectedSpace M :=
  h.connectedSpace

/-- A manifold obtained by surgery on a framed link is smooth: its changes of charts are `C^∞`,
although the orientation alone would only need a `C¹` atlas. -/
theorem isManifold {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : IsManifold I ∞ M :=
  h.isManifold

/-- The sphere with one more chart that is `C¹`-compatible and not smoothly compatible with the
stereographic ones is a result of surgery on no framed link, although it is homeomorphic to the
3-sphere, by the identity, which is smooth read in the preferred charts. -/
theorem not_isSurgery_bentSphere {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ¬ IsSurgery L Manifold.BentSphere Manifold.BentSphere.orientation := fun h =>
  Manifold.BentSphere.not_isManifold h.isManifold

/-- A manifold obtained by surgery on a framed link is a Hausdorff space. -/
theorem t2Space {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : T2Space M := by
  obtain ⟨-, T, -, e, -⟩ := h
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  exact e.symm.t2Space

/-- A manifold obtained by surgery on a framed link has dimension 3. -/
theorem finrank_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : finrank ℝ E = 3 :=
  h.finrank_eq

/-- A manifold obtained by surgery on a framed link is locally homeomorphic to the Euclidean
3-space: every point of it has an open neighbourhood homeomorphic to an open subset of `ℝ³`. -/
theorem exists_openPartialHomeomorph {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) (x : M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := by
  obtain ⟨T, -, hT⟩ := h.exists_isDehnSurgery
  exact hT.exists_openPartialHomeomorph x

/-- A manifold obtained by surgery on a framed link is closed: it is compact, and if it is
charted over the half-space, as a manifold that may have a boundary, then its boundary is
empty. -/
theorem compactSpace_and_boundary_eq_empty {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (h : IsSurgery L M o) :
    CompactSpace M ∧ (𝓡∂ 3).boundary M = ∅ := by
  refine ⟨h.compactSpace, ?_⟩
  rw [← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
    exists_openPartialHomeomorph L M o h x

/-- Euclidean 3-space is not obtained by surgery on any framed link: it is not compact. -/
theorem not_isSurgery_euclideanSpace {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSurgery L (EuclideanSpace ℝ (Fin 3)) o :=
  have := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))
  Kirby.not_isSurgery_of_noncompactSpace

/-- Results of surgery are closed under orientation-preserving diffeomorphisms: an oriented
manifold that is diffeomorphic, by a diffeomorphism preserving the orientations, to a result of
surgery on a framed link is a result of surgery on that framed link. -/
theorem of_diffeomorphic {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (M' : Type*) [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I' M') (h : IsSurgery L M o) (hd : o.Diffeomorphic o') :
    IsSurgery L M' o' :=
  h.of_diffeomorphic hd

/-- A manifold obtained by surgery on a framed link is obtained from the 3-sphere by the Dehn
surgery on the link with coefficients `0/1`, measured in a tube whose parallels have the framings
as their linking numbers with the components. -/
theorem exists_isDehnSurgery {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M :=
  h.exists_isDehnSurgery

/-- In a manifold obtained by surgery on a framed link, the parallels of the tube bound discs.
The exterior of the open tube is embedded in the manifold, by the map `g` of the definition, and
for every component and every `b` with `‖b‖ = 1` the image of the parallel `θ ↦ T i (θ, b)` is the
boundary circle of an embedded closed disc. -/
theorem exists_parallel_disc {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        ContinuousOn g T.openTubeᶜ ∧ Set.InjOn g T.openTubeᶜ ∧
        ∀ (i : Fin n) (b : ℂ), ‖b‖ = 1 →
          ∃ d : ℂ → M, ContinuousOn d (closedBall 0 1) ∧ Set.InjOn d (closedBall 0 1) ∧
            ∀ θ : ℝ, d (Circle.exp θ) = g (T i (θ, b)) := by
  classical
  obtain ⟨-, T, hT, e, g, h1, -, -⟩ := h
  have ht := continuous_attachingMap T
  have hinj := attachingMap_injective T
  have hmemB : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∉ T.openTube →
      Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩ ∈
        Trace.surgeredSphere (attachingMap T) := fun x hx => by
    rw [← h1 x hx]
    exact (e (g x)).2
  have hball : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x ∉ T.openTube),
      g x = e.symm ⟨Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩, hmemB x hx⟩ :=
    fun x hx => (Homeomorph.eq_symm_apply e).2 (Subtype.ext (h1 x hx))
  refine ⟨T, hT, g, ?_, ?_, fun i b hb => ?_⟩
  · have hc : Continuous fun x : ↥(T.openTubeᶜ) => g x := by
      have h2 : (fun x : ↥(T.openTubeᶜ) => g x) = fun x : ↥(T.openTubeᶜ) =>
          e.symm ⟨Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.1.2⟩,
            hmemB x x.2⟩ := funext fun x => hball x x.2
      rw [h2]
      exact e.symm.continuous.comp (Continuous.subtype_mk ((Trace.continuous_ball _).comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)) _)
    exact continuousOn_iff_continuous_domRestrict.2 hc
  · intro x hx y hy hxy
    have h2 : Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩ =
        Trace.ball (attachingMap T) ⟨y, sphere_subset_closedBall y.2⟩ := by
      rw [← h1 x hx, ← h1 y hy, hxy]
    have h3 := congrArg Subtype.val (Trace.ball_injective _ h2)
    exact Subtype.ext h3
  · have hb' : b ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hb.le
    have hmem : ∀ a : closedBall (0 : ℂ) 1,
        Trace.handle (attachingMap T) i (a, ⟨b, hb'⟩) ∈
          Trace.surgeredSphere (attachingMap T) :=
      fun a => (Trace.handle_mem_boundary_iff _ hinj).2 hb
    let d₀ : closedBall (0 : ℂ) 1 → M := fun a =>
      e.symm ⟨Trace.handle (attachingMap T) i (a, ⟨b, hb'⟩), hmem a⟩
    have hd₀c : Continuous d₀ :=
      e.symm.continuous.comp (Continuous.subtype_mk ((Trace.continuous_handle _ i).comp
        (continuous_id.prodMk continuous_const)) _)
    have hd₀i : Function.Injective d₀ := fun a a' haa' => by
      have h2 := congrArg Subtype.val (e.symm.injective haa')
      exact congrArg Prod.fst (Trace.handle_injective _ hinj h2).2
    have hd₀v : ∀ θ : ℝ,
        d₀ ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.exp θ).norm_coe.le⟩ =
          g (T i (θ, b)) := fun θ => by
      have hx : T i (θ, b) ∈ T.openTubeᶜ := by
        have h3 := Trace.tube_mem_exterior (attachingMap T) hinj i (Circle.exp θ)
          (b := ⟨b, hb'⟩) hb
        rw [exterior_attachingMap T, attachingMap_exp T i θ ⟨b, hb'⟩] at h3
        exact h3
      rw [hball _ hx]
      refine congrArg e.symm (Subtype.ext ?_)
      refine (Trace.ball_tube (attachingMap T) i (Circle.exp θ) ⟨b, hb'⟩).symm.trans
        (congrArg (Trace.ball (attachingMap T)) (Subtype.ext ?_))
      rw [attachingMap_exp T i θ ⟨b, hb'⟩]
    refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then d₀ ⟨z, hz⟩
      else d₀ ⟨0, mem_closedBall_self zero_le_one⟩, ?_, fun z hz w hw hzw => ?_, fun θ => ?_⟩
    · have hc : Continuous fun z : ↥(closedBall (0 : ℂ) 1) =>
          if hz : (z : ℂ) ∈ closedBall (0 : ℂ) 1 then d₀ ⟨z, hz⟩
          else d₀ ⟨0, mem_closedBall_self zero_le_one⟩ := by
        have h2 : (fun z : ↥(closedBall (0 : ℂ) 1) =>
            if hz : (z : ℂ) ∈ closedBall (0 : ℂ) 1 then d₀ ⟨z, hz⟩
            else d₀ ⟨0, mem_closedBall_self zero_le_one⟩) = d₀ := funext fun z => dif_pos z.2
        rw [h2]
        exact hd₀c
      exact continuousOn_iff_continuous_domRestrict.2 hc
    · have hzw' : d₀ ⟨z, hz⟩ = d₀ ⟨w, hw⟩ := by
        simpa only [dif_pos hz, dif_pos hw] using hzw
      exact congrArg Subtype.val (hd₀i hzw')
    · exact (dif_pos (mem_closedBall_zero_iff.2 (Circle.exp θ).norm_coe.le)).trans (hd₀v θ)

/-! ### Surgery on a knot: homology, the fundamental group and the sign of the framing -/

/-- The first homology of a surgery on a knot, as the abelianised fundamental group: for every
knot of the 3-sphere and every framing `f`, the abelianisation of the fundamental group of a
result of surgery is cyclic of order `|f|`, and infinite cyclic for `f = 0`. -/
theorem nonempty_abelianization_mulEquiv_zmod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod (L.framing 0).natAbs)) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  have h1 := Trace.nonempty_abelianization_mulEquiv_zmod_of_homeomorph T e x
  rwa [hT 0] at h1

/-- The first homology of a surgery on a knot: for every knot of the 3-sphere and every framing
`f`, the first singular homology group of a result of surgery is cyclic of order `|f|`, and
infinite cyclic for `f = 0`. -/
theorem nonempty_homologyOne_addEquiv_zmod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≃+ ZMod (L.framing 0).natAbs) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  have h1 := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T e
  rwa [hT 0] at h1

/-- The manifold determines the framing of a knot up to sign: if surgeries on two framed knots,
whatever the knots are, give the same manifold, the framings have the same absolute value. -/
theorem natAbs_framing_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o o' : Manifold.Orientation I M)
    (h : IsSurgery L M o) (h' : IsSurgery L' M o') :
    (L.framing 0).natAbs = (L'.framing 0).natAbs := by
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨e⟩ := nonempty_abelianization_mulEquiv_zmod L M o h x
  obtain ⟨e'⟩ := nonempty_abelianization_mulEquiv_zmod L' M o' h' x
  have h1 := Nat.card_congr ((Multiplicative.toAdd.symm.trans (e.symm.trans e').toEquiv).trans
    Multiplicative.toAdd)
  rwa [Nat.card_zmod, Nat.card_zmod] at h1

/-- If surgery on a knot of the 3-sphere, whatever the knot is, gives a simply connected
manifold, for instance the 3-sphere, then the framing is `1` or `-1`. -/
theorem framing_eq_one_or_eq_neg_one_of_simplyConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    [SimplyConnectedSpace M] (h : IsSurgery L M o) : L.framing 0 = 1 ∨ L.framing 0 = -1 := by
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨e⟩ := nonempty_abelianization_mulEquiv_zmod L M o h x
  have : Subsingleton (Abelianization (FundamentalGroup M x)) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup M x))).subsingleton
  have h1 : Subsingleton (ZMod (L.framing 0).natAbs) :=
    (e.toEquiv.trans Multiplicative.toAdd).symm.subsingleton
  rw [ZMod.subsingleton_iff, Int.natAbs_eq_iff] at h1
  exact h1

/-- Surgery on a knot with framing `1` or `-1` gives an integral homology sphere, whatever the
knot is, when the result is charted without boundary points.  This is the case of one component
of the admissible framed links, whose framings are `1` or `-1` and whose components do not link
one another. -/
theorem isIntegralHomologySphere_of_framing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) (h : IsSurgery L M o)
    (hf : L.framing 0 = 1 ∨ L.framing 0 = -1) : Manifold3.IsIntegralHomologySphere I M := by
  obtain ⟨e⟩ := nonempty_homologyOne_addEquiv_zmod L M o h
  have h1 : (L.framing 0).natAbs = 1 := by rcases hf with hf | hf <;> rw [hf] <;> rfl
  rw [h1] at e
  exact ⟨h.finrank_eq, t2Space L M o h, h.compactSpace, inferInstance, h.connectedSpace,
    e.toEquiv.subsingleton⟩

/-- The fundamental group of the result does not depend on the choices: two results of surgery
on the same framed knot have isomorphic fundamental groups. -/
theorem exists_fundamentalGroup_mulEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (o' : Manifold.Orientation I' M') (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    ∃ (x : M) (x' : M'), Nonempty (FundamentalGroup M x ≃* FundamentalGroup M' x') := by
  obtain ⟨-, T, hT, e, -⟩ := h
  obtain ⟨-, T', hT', e', -⟩ := h'
  exact Trace.exists_fundamentalGroup_mulEquiv_of_homeomorph T T' ((hT 0).trans (hT' 0).symm)
    e e'

/-- The sign of the framing.  A result of surgery on the trefoil, the torus knot `T(2, 3)` of the
3-sphere, has a commutative fundamental group exactly when the framing is `5` or `7`; with the
framings `-5` and `-7` it has not.  So the result sees the sign of the framing, and the trefoil
`Knot.torusKnot 2 3` is the one of the two mirror images whose surgeries with the positive
framings `5` and `7` have commutative groups. -/
theorem isSurgery_trefoil_mul_comm_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (h23 : Int.gcd 2 3 = 1) (f : Fin 1 → ℤ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery ⟨Knot.torusKnot 2 3 h23, f⟩ M o) :
    (∀ (x : M) (g g' : FundamentalGroup M x), g * g' = g' * g) ↔ f 0 = 5 ∨ f 0 = 7 := by
  obtain ⟨-, T, hT, e, -⟩ := h
  have hT0 : (T.corePair 0).sphereLinkingNumber 0 1 = f 0 := hT 0
  constructor
  · intro hc
    by_contra hn
    rw [not_or] at hn
    obtain ⟨x, g, g', hg⟩ := Trace.exists_mul_ne_mul_of_homeomorph_boundary_trefoil h23 T
      (hT0 ▸ hn.1) (hT0 ▸ hn.2) e
    exact hg (hc x g g')
  · intro hf x g g'
    exact Trace.mul_comm_of_homeomorph_boundary_trefoil h23 T (hT0 ▸ hf) e x g g'

/-- The sign of the framing matters: no manifold is a result of surgery on the trefoil both with
framing `5` and with framing `-5`, whatever the orientations. -/
theorem not_isSurgery_trefoil_five_and_neg_five {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (h23 : Int.gcd 2 3 = 1) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o o' : Manifold.Orientation I M)
    (h : IsSurgery ⟨Knot.torusKnot 2 3 h23, fun _ => 5⟩ M o) :
    ¬ IsSurgery ⟨Knot.torusKnot 2 3 h23, fun _ => -5⟩ M o' := by
  intro h'
  have h1 := (isSurgery_trefoil_mul_comm_iff h23 _ M o h).2 (Or.inl rfl)
  have h2 := (isSurgery_trefoil_mul_comm_iff h23 _ M o' h').1 h1
  norm_num at h2

/-! ### Uniqueness of the result -/

/-- The result of surgery does not depend on the choices made in the definition, the tube, the
attaching maps and the identification with the boundary of the trace: two results of surgery on
the same framed link are homeomorphic. -/
theorem nonempty_homeomorph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (o' : Manifold.Orientation I' M') (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    Nonempty (M ≃ₜ M') :=
  h.nonempty_homeomorph h'

/-- The result of surgery is unique as an oriented manifold.  Two results `(M, o)` and `(M', o')`
of surgery on the same framed link are related by a homeomorphism `e` of `M` onto `M'` that
preserves orientation on a non-empty open set: there is a map `φ` of `ℝ × ℂ` into `M` such that,
at every point of a non-empty open set `V`, the map `φ` carries the standard orientation of
`ℝ × ℂ` to the orientation `o` and the map `e ∘ φ` carries it to the orientation `o'`, both with
invertible differential. -/
theorem exists_homeomorph_preservesAt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (o' : Manifold.Orientation I' M') (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    ∃ (e : M ≃ₜ M') (φ : ℝ × ℂ → M) (V : Set (ℝ × ℂ)), IsOpen V ∧ V.Nonempty ∧
      ∀ p ∈ V,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          o φ p ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          o' (e ∘ φ) p :=
  h.exists_homeomorph_preservesAt h'

/-- Surgery on a framed link gives the oriented Dehn surgery back.  Let `(M, o)` be a result of
surgery on a framed link, and let `(M', o')` be obtained from the sphere, oriented as the boundary
of the 4-ball, by the oriented Dehn surgery with coefficients `0/1` along a tube of the link whose
parallels have the framings as their linking numbers with the components.  Then some
homeomorphism `e` of `M` onto `M'` preserves orientation on a non-empty open set: it carries a
map `φ` of `ℝ × ℂ` into `M` that preserves orientation at the points of a non-empty open set `V`
to a map `e ∘ φ` that preserves orientation at the points of `V`. -/
theorem exists_homeomorph_preservesAt_of_isOrientedDehnSurgery {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) (T : Knot.Tube L.toLink)
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) (M' : Type*)
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    (o' : Manifold.Orientation (𝓡 3) M')
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) o') :
    ∃ (e : M ≃ₜ M') (φ : ℝ × ℂ → M) (V : Set (ℝ × ℂ)), IsOpen V ∧ V.Nonempty ∧
      ∀ p ∈ V,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          o φ p ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          o' (e ∘ φ) p := by
  have h' := SurgerySanity.isSurgery_of_isOrientedDehnSurgery L.toLink T (fun _ => 0) M' o' hs
  have hL : (⟨L.toLink, fun i => (T.corePair i).sphereLinkingNumber 0 1 + (fun _ => (0 : ℤ)) i⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) = L := by
    obtain ⟨K, f⟩ := L
    have hf : (fun i => (T.corePair i).sphereLinkingNumber 0 1 + (fun _ => (0 : ℤ)) i) = f :=
      funext fun i => by simpa using hT i
    rw [hf]
  rw [hL] at h'
  exact h.exists_homeomorph_preservesAt h'

/-- The result of surgery is unique as an oriented manifold, smoothly away from the handles: two
oriented manifolds without boundary `(M, o)` and `(M', o')` obtained by surgery on the same framed
link are related by a homeomorphism of `M` onto `M'` which, on a non-empty open subset of `M`, is
smooth and carries the orientation `o` to the orientation `o'`. -/
theorem exists_homeomorph_contMDiffOn_preservesAt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E']
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : Manifold.Orientation 𝓘(ℝ, E) M) [TopologicalSpace M'] [ChartedSpace E' M']
    [IsManifold 𝓘(ℝ, E') 1 M'] (o' : Manifold.Orientation 𝓘(ℝ, E') M') (h : IsSurgery L M o)
    (h' : IsSurgery L M' o') :
    ∃ (e : M ≃ₜ M') (U : Set M), IsOpen U ∧ U.Nonempty ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e U ∧
      ∀ x ∈ U, o.PreservesAt o' e x :=
  h.exists_homeomorph_contMDiffOn_preservesAt h'

/-- If an oriented manifold without boundary `(M, o)` and the same manifold with the reversed
orientation are both results of surgery on the same framed link, then `M` has a homeomorphism
onto itself which, on a non-empty open subset, is smooth and reverses the orientation.  So a
manifold without such a homeomorphism is a result of surgery on a given framed link with at most
one of the orientations `o` and `-o`. -/
theorem exists_homeomorph_preservesAt_neg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : Manifold.Orientation 𝓘(ℝ, E) M) (h : IsSurgery L M o) (h' : IsSurgery L M (-o)) :
    ∃ (e : M ≃ₜ M) (U : Set M), IsOpen U ∧ U.Nonempty ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e U ∧
      ∀ x ∈ U, o.PreservesAt (-o) e x :=
  h.exists_homeomorph_contMDiffOn_preservesAt h'

/-- Every result of surgery on the framed link without components is homeomorphic to the
3-sphere. -/
theorem nonempty_homeomorph_sphere_of_fin_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  h.nonempty_homeomorph (isSurgery_sphere_of_fin_zero L)

/-- A result of surgery on the great circle `t ↦ (cos t, sin t, 0, 0)`, however it is charted, is
homeomorphic to the 3-sphere exactly if the framing is `1` or `-1`. -/
theorem nonempty_homeomorph_sphere_iff_of_greatCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (h : IsSurgery L M o) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      L.framing 0 = 1 ∨ L.framing 0 = -1 := by
  constructor
  · rintro ⟨e⟩
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have : SimplyConnectedSpace M := e.toHomotopyEquiv.simplyConnectedSpace
    exact framing_eq_one_or_eq_neg_one_of_simplyConnectedSpace L M o h
  · intro hf
    exact h.nonempty_homeomorph ((isSurgery_greatCircle_sphere_iff L hL).2 hf)

/-- Every result of surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `0` is
homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_greatCircle_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (h : IsSurgery L M o) :
    Nonempty (M ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  h.nonempty_homeomorph (isSurgery_greatCircle_zero L hL hf
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)))

/-- Every result of surgery on the Hopf link formed by the great circles
`t ↦ (cos t, sin t, 0, 0)` and `t ↦ (0, 0, cos t, sin t)`, with any framing on the first circle
and the framing `0` on the second one, is homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_of_hopf_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (hf : L.framing 1 = 0) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (h : IsSurgery L M o) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  h.nonempty_homeomorph (isSurgery_hopf_zero L h0 h1 hf)

/-- Adding an unknotted component with framing `1` or `-1` to the link without components does
not change the result of surgery: the results of surgery on the great circle
`t ↦ (cos t, sin t, 0, 0)` with framing `1` or `-1` and on the link without components are
homeomorphic. -/
theorem nonempty_homeomorph_of_greatCircle_of_fin_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 1 ∨ L.framing 0 = -1)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (o' : Manifold.Orientation I' M') (h : IsSurgery L M o) (h' : IsSurgery L₀ M' o') :
    Nonempty (M ≃ₜ M') := by
  obtain ⟨e⟩ := (nonempty_homeomorph_sphere_iff_of_greatCircle L hL M o h).2 hf
  obtain ⟨e'⟩ := nonempty_homeomorph_sphere_of_fin_zero L₀ M' o' h'
  exact ⟨e.trans e'.symm⟩

/-! ### Isotopy of the framed link -/

/-- Surgery does not see an isotopy of the framed link: if the framed link `L'` is isotopic to the
framed link `L`, where the components may be relabelled and some of them reversed, the framings
following the components, then every result of surgery on `L` is a result of surgery on `L'`. -/
theorem of_isotopic {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (hLL' : L.IsotopicB L') (h : IsSurgery L M o) : IsSurgery L' M o := by
  obtain ⟨e, ε, hiso, hfr⟩ := hLL'
  obtain ⟨hM, T, hT, h, g, hg, hsm, hor⟩ := h
  obtain ⟨T', hT', h', g', hg', hsm', hor'⟩ :=
    Trace.exists_tube_of_isotopic T e ε hiso o h g hg hsm hor
  exact ⟨hM, T', fun k => (hT' k).trans ((hT (e k)).trans (hfr k).symm), h', g', hg', hsm', hor'⟩

/-- The result of surgery does not depend on the numbering of the components: the link may be
relabelled by a permutation, the framings following the components. -/
theorem reindex {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (h : IsSurgery L M o) :
    IsSurgery ⟨L.toLink.reindex σ, L.framing ∘ σ⟩ M o :=
  of_isotopic L ⟨L.toLink.reindex σ, L.framing ∘ σ⟩ M o ⟨σ, fun _ => false, by
    have h1 : ((L.toLink.sublink σ.toEmbedding).reorient fun _ => false) =
        L.toLink.reindex σ := by
      ext i t
      rfl
    exact h1 ▸ Knot.Link.IsotopicB.refl _, fun _ => rfl⟩ h

/-- The result of surgery does not depend on the orientations of the components: any of them may
be reversed, with the same framings. -/
theorem reorient {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (h : IsSurgery L M o) :
    IsSurgery ⟨L.toLink.reorient ε, L.framing⟩ M o :=
  of_isotopic L ⟨L.toLink.reorient ε, L.framing⟩ M o ⟨Equiv.refl _, ε, by
    have h1 : ((L.toLink.sublink (Equiv.refl (Fin n)).toEmbedding).reorient ε) =
        L.toLink.reorient ε := by
      ext i t
      rfl
    exact h1 ▸ Knot.Link.IsotopicB.refl _, fun _ => rfl⟩ h

/-- Every framed knot isotopic to the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `1` or
`-1` gives the 3-sphere. -/
theorem isSurgery_sphere_of_isotopic_greatCircle
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL₀ : ∀ t, (L₀.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L₀.framing 0 = 1 ∨ L₀.framing 0 = -1)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : L₀.IsotopicB L) :
    IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  of_isotopic L₀ L _ _ h ((isSurgery_greatCircle_sphere_iff L₀ hL₀).2 hf)

/-- A framed knot isotopic to the great circle `t ↦ (cos t, sin t, 0, 0)` whose framing is not `1`
or `-1` does not give the 3-sphere, whatever the orientation. -/
theorem not_isSurgery_sphere_of_isotopic_greatCircle
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL₀ : ∀ t, (L₀.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : L.IsotopicB L₀) (h1 : L.framing 0 ≠ 1) (h2 : L.framing 0 ≠ -1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  intro hs
  have hfr : L₀.framing 0 = L.framing 0 := by
    obtain ⟨e, -, -, hfr⟩ := h
    rw [hfr 0, Subsingleton.elim (e 0) 0]
  exact not_isSurgery_greatCircle_sphere L₀ hL₀ (hfr ▸ h1) (hfr ▸ h2) o
    (of_isotopic L L₀ _ o h hs)

/-! ### Diffeomorphisms of the sphere and the mirror image -/

/-- Surgery does not see an orientation-preserving diffeomorphism of the sphere: a result of
surgery on a framed link is a result of surgery on the image of the link under a diffeomorphism
of the 3-sphere that preserves the orientation, with the same framings. -/
theorem mapDiffeo {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : IsSurgery ⟨L.toLink.mapDiffeo Φ, L.framing⟩ M o :=
  h.mapDiffeo Φ hΦ

/-- The mirror image.  Let `Φ` be a diffeomorphism of the 3-sphere that reverses the orientation,
a reflection for instance.  If the oriented manifold `(M, o)` is a result of surgery on a framed
link, then `M` with the opposite orientation is a result of surgery on the image of the link
under `Φ` with the opposite framings. -/
theorem mapDiffeo_of_reverses {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) : IsSurgery ⟨L.toLink.mapDiffeo Φ, fun i => -L.framing i⟩ M (-o) :=
  h.mapDiffeo_of_reverses Φ hΦ

/-- The great circle is its own mirror image, so reversing the sign of its framing reverses the
orientation of the result: `(M, o)` is a result of surgery on the great circle with framing `f`
exactly when `M` with the opposite orientation is a result of surgery on the great circle with
framing `-f`. -/
theorem isSurgery_greatCircle_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (f : ℤ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) :
    IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -f⟩ M (-o) ↔
      IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => f⟩ M o := by
  have hfix : Knot.SphereTube.greatCircle.mapDiffeo conjDiffeomorph =
      Knot.SphereTube.greatCircle := Knot.Link.ext fun i t => Subtype.ext (by
    rw [Knot.Link.mapDiffeo_apply, coe_conjDiffeomorph, Knot.SphereTube.coe_greatCircle]
    simp)
  have key : ∀ (f : ℤ) (o : Manifold.Orientation I M),
      IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => f⟩ M o →
        IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -f⟩ M (-o) := fun f o h => by
    have h1 := h.mapDiffeo_of_reverses conjDiffeomorph
      Manifold3.UnknotSurgery.conjDiffeomorph_preserves_neg
    rwa [hfix] at h1
  refine ⟨fun h => ?_, key f o⟩
  have h1 := key (-f) (-o) h
  rwa [neg_neg, Manifold.Orientation.neg_neg] at h1

/-! ### The trace -/

/-- A manifold obtained by surgery on a framed link bounds a trace.  There is a tube of the link,
whose parallels have the framings as their linking numbers with the components, such that the
space obtained from the closed 4-ball by attaching a handle along each solid torus of the tube is
compact, connected and Hausdorff, and the manifold is homeomorphic to the boundary of that space,
which is a closed subset of it. -/
theorem exists_trace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      CompactSpace (Trace (attachingMap T)) ∧ ConnectedSpace (Trace (attachingMap T)) ∧
      T2Space (Trace (attachingMap T)) ∧ IsClosed (Trace.surgeredSphere (attachingMap T)) ∧
      Nonempty (M ≃ₜ ↥(Trace.surgeredSphere (attachingMap T))) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  exact ⟨T, hT, inferInstance, inferInstance, Trace.t2Space _ (continuous_attachingMap T),
    Trace.isClosed_boundary _ (continuous_attachingMap T) (isClosed_exterior_attachingMap T), ⟨e⟩⟩

/-- The trace of a surgery is the closed 4-ball with handles `D² × D²` attached along the tube.
The ball and every handle are embedded in it as closed subsets, and these cover it; two different
handles are disjoint; and a point of the ball lies in a handle exactly if it is a point of the
sphere that lies in the closed tube. -/
theorem exists_trace_gluing {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Nonempty (M ≃ₜ ↥(Trace.surgeredSphere (attachingMap T))) ∧
      Topology.IsClosedEmbedding (Trace.ball (attachingMap T)) ∧
      (∀ i, Topology.IsClosedEmbedding (Trace.handle (attachingMap T) i)) ∧
      (∀ p : Trace (attachingMap T), p ∈ Set.range (Trace.ball (attachingMap T)) ∨
        ∃ i, p ∈ Set.range (Trace.handle (attachingMap T) i)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (Trace.handle (attachingMap T) i))
        (Set.range (Trace.handle (attachingMap T) j))) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ ≤ 1),
        (∃ i, Trace.ball (attachingMap T) ⟨x, mem_closedBall_zero_iff.2 hx⟩ ∈
            Set.range (Trace.handle (attachingMap T) i)) ↔
          ∃ h1 : ‖x‖ = 1,
            (⟨x, mem_sphere_zero_iff_norm.2 h1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
              T.closedTube := by
  obtain ⟨-, T, hT, e, -⟩ := h
  have ht := continuous_attachingMap T
  have hinj := attachingMap_injective T
  have := Trace.t2Space _ ht
  refine ⟨T, hT, ⟨e⟩, Trace.isClosedEmbedding_ball _ ht, fun i =>
    (Trace.continuous_handle _ i).isClosedEmbedding fun _ _ h =>
      (Trace.handle_injective _ hinj h).2, fun p => ?_, fun i j hij => ?_, fun x hx => ?_⟩
  · rcases Trace.exists_ball_or_handle (attachingMap T) p with ⟨x, hx⟩ | ⟨i, q, hq⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨i, q, hq⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (Trace.handle_injective _ hinj hq).1.symm
  · constructor
    · rintro ⟨i, p, hp⟩
      obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff_exists (attachingMap T)).1 hp.symm
      have h2' : x = attachingMap T i (⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩, p.2) := h2
      have hx1 : ‖x‖ = 1 := by
        rw [h2']
        exact mem_sphere_zero_iff_norm.1 (attachingMap T i _).2
      refine ⟨hx1, Set.mem_iUnion.2 ⟨i, (Complex.arg (p.1 : ℂ), (p.2 : ℂ)),
        ⟨Set.mem_univ _, p.2.2⟩, Subtype.ext ?_⟩⟩
      exact h2'.symm
    · rintro ⟨hx1, hmem⟩
      obtain ⟨i, ⟨θ, b⟩, ⟨-, hb⟩, hθ⟩ := Set.mem_iUnion.1 hmem
      refine ⟨i, (⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.exp θ).norm_coe.le⟩,
        ⟨b, hb⟩), ?_⟩
      rw [← Trace.ball_tube (attachingMap T) i (Circle.exp θ) ⟨b, hb⟩]
      congr 1
      apply Subtype.ext
      rw [attachingMap_exp T i θ ⟨b, hb⟩]
      have h3 := congrArg Subtype.val hθ
      exact h3

/-- The boundary of the trace of a surgery is made of the points of the sphere outside the open
tube and of the parts `D² × ∂D²` of the handles: a point of the ball lies in the boundary exactly
if it is a point of the sphere outside the open tube, and a point `(a, b)` of a handle lies in the
boundary exactly if `‖b‖ = 1`. -/
theorem exists_trace_boundary {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Nonempty (M ≃ₜ ↥(Trace.surgeredSphere (attachingMap T))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ ≤ 1),
        Trace.ball (attachingMap T) ⟨x, mem_closedBall_zero_iff.2 hx⟩ ∈
            Trace.surgeredSphere (attachingMap T) ↔
          ∃ h1 : ‖x‖ = 1,
            (⟨x, mem_sphere_zero_iff_norm.2 h1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
              T.openTube) ∧
      ∀ (i : Fin n) (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1),
        Trace.handle (attachingMap T) i
            (⟨a, mem_closedBall_zero_iff.2 ha⟩, ⟨b, mem_closedBall_zero_iff.2 hb⟩) ∈
            Trace.surgeredSphere (attachingMap T) ↔
          ‖b‖ = 1 := by
  obtain ⟨-, T, hT, e, -⟩ := h
  have hinj := attachingMap_injective T
  refine ⟨T, hT, ⟨e⟩, fun x hx0 => ?_, fun i a b ha hb =>
    Trace.handle_mem_boundary_iff _ hinj⟩
  have hext : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      y ∈ Trace.exterior (attachingMap T) ↔ y ∉ T.openTube := fun y => by
    rw [exterior_attachingMap T]
    rfl
  constructor
  · intro hx
    have hx1 : ‖x‖ = 1 := by
      by_contra hne
      exact Trace.ball_notMem_boundary_of_norm_lt (attachingMap T)
        (x := ⟨x, mem_closedBall_zero_iff.2 hx0⟩) (lt_of_le_of_ne hx0 hne) hx
    exact ⟨hx1, (hext _).1
      ((Trace.ball_mem_boundary_iff _ hinj ⟨x, mem_sphere_zero_iff_norm.2 hx1⟩).1 hx)⟩
  · rintro ⟨hx1, hx⟩
    exact (Trace.ball_mem_boundary_iff _ hinj ⟨x, mem_sphere_zero_iff_norm.2 hx1⟩).2
      ((hext _).2 hx)

/-- For the framed link without components the trace is the closed unit ball of `ℝ⁴`, by a
homeomorphism which undoes the canonical map of the ball, and its boundary, hence every manifold
obtained by the surgery, is homeomorphic to the unit sphere. -/
theorem exists_trace_fin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgery L M o) :
    ∃ T : Knot.Tube L.toLink,
      (∃ e : Trace (attachingMap T) ≃ₜ ↥{x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1},
        ∀ x, (e (Trace.ball _ x) : EuclideanSpace ℝ (Fin 4)) = x) ∧
      Nonempty (M ≃ₜ ↥(Trace.surgeredSphere (attachingMap T))) ∧
      Nonempty (M ≃ₜ ↥{x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1}) := by
  obtain ⟨-, T, -, e, -⟩ := h
  have hb : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 =
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1} := by
    ext x
    simp
  have hs : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1} := by
    ext x
    simp
  exact ⟨T, ⟨(Trace.emptyHomeomorph (attachingMap T)).trans (Homeomorph.setCongr hb), fun x =>
      congrArg Subtype.val (Trace.emptyHomeomorph_ball (attachingMap T) x)⟩, ⟨e⟩,
    ⟨e.trans ((Trace.boundaryEmptyHomeomorph (attachingMap T)).trans (Homeomorph.setCongr hs))⟩⟩

/-! ### The boundary of the trace along any tube -/

/-- The points of the sphere that lie in none of the open solid tori of the attaching maps of a
tube are the points of the exterior of the link with respect to the tube. -/
theorem exterior_attachingMap_eq {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K) :
    Trace.exterior (attachingMap T) = T.exterior :=
  exterior_attachingMap T

/-- For every tube of a link in the 3-sphere, whatever the linking numbers of its parallels with
the components are, the boundary of the trace along the tube is a closed connected topological
3-manifold: it is compact, connected and Hausdorff, and each of its points has an open
neighbourhood homeomorphic to an open subset of the Euclidean 3-space. -/
theorem surgeredSphere_attachingMap_closed_manifold {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K) :
    CompactSpace (Trace.surgeredSphere (attachingMap T)) ∧
      ConnectedSpace (Trace.surgeredSphere (attachingMap T)) ∧
      T2Space (Trace.surgeredSphere (attachingMap T)) ∧
      ∀ x : Trace.surgeredSphere (attachingMap T),
        ∃ e : OpenPartialHomeomorph (Trace.surgeredSphere (attachingMap T))
          (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
  ⟨Trace.compactSpace_boundary_attachingMap T, Trace.connectedSpace_boundary_attachingMap T,
    Trace.t2Space_boundary_attachingMap T,
    Trace.exists_openPartialHomeomorph_boundary_attachingMap T⟩

/-- The boundary of the trace does not depend on the tube.  Let two tubes of one link in the
3-sphere have parallels with the same linking numbers with the components.  Then the boundaries
of the two traces are homeomorphic, by a homeomorphism which, on the points that come from the
sphere outside the open solid tori, is an orientation-preserving diffeomorphism of the sphere
that carries the open solid tori of the first tube onto those of the second. -/
theorem exists_homeomorph_surgeredSphere_of_sphereLinkingNumber_eq {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T T' : Knot.Tube K)
    (h : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 =
      (T'.corePair i).sphereLinkingNumber 0 1) :
    ∃ (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (e : Trace.surgeredSphere (attachingMap T) ≃ₜ Trace.surgeredSphere (attachingMap T')),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ x, Ξ x ∈ T'.openTube ↔ x ∈ T.openTube) ∧
      ∀ x, x ∉ T.openTube → ∃ y : Trace.surgeredSphere (attachingMap T),
        (y : Trace (attachingMap T)) =
          Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩ ∧
        (e y : Trace (attachingMap T')) =
          Trace.ball (attachingMap T') ⟨Ξ x, sphere_subset_closedBall (Ξ x).2⟩ :=
  Trace.exists_homeomorph_boundary_of_sphereLinkingNumber_eq T T' h

/-- For a tube of a knot in the 3-sphere, the first singular homology group of the boundary of
the trace is cyclic of order `|f|`, where `f` is the linking number of the knot with the parallel
of the tube, and infinite cyclic for `f = 0`. -/
theorem nonempty_homologyOne_surgeredSphere_addEquiv_zmod
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Trace.surgeredSphere (attachingMap T)))) ≃+
          ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs) :=
  Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T (Homeomorph.refl _)

/-- The linking numbers of the parallels matter: if two tubes of knots in the 3-sphere, whatever
the knots are, give homeomorphic boundaries of their traces, then the linking numbers of the
knots with the parallels of the tubes have the same absolute value. -/
theorem natAbs_sphereLinkingNumber_eq_of_homeomorph_surgeredSphere
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (T' : Knot.Tube K')
    (e : Trace.surgeredSphere (attachingMap T) ≃ₜ Trace.surgeredSphere (attachingMap T')) :
    ((T.corePair 0).sphereLinkingNumber 0 1).natAbs =
      ((T'.corePair 0).sphereLinkingNumber 0 1).natAbs := by
  obtain ⟨E⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T (Homeomorph.refl _)
  obtain ⟨E'⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T' e
  have h1 := Nat.card_congr (E.symm.trans E').toEquiv
  rwa [Nat.card_zmod, Nat.card_zmod] at h1

/-- The tube of the great circle that twists `k` times gives a trace whose boundary has first
homology group `ℤ/k`: the integers for `k = 0`, the trivial group exactly for `k = 1` and
`k = -1`. -/
theorem nonempty_homologyOne_surgeredSphere_greatCircle_tube (k : ℤ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Trace.surgeredSphere (attachingMap (Knot.SphereTube.tube k))))) ≃+
          ZMod k.natAbs) := by
  obtain ⟨E⟩ := nonempty_homologyOne_surgeredSphere_addEquiv_zmod (Knot.SphereTube.tube k)
  rw [Knot.SphereTube.sphereLinkingNumber_corePair_tube k] at E
  exact ⟨E⟩

/-! ### Lens spaces -/

/-- For `p ≥ 1` the tube of the great circle that twists `p` times gives a trace whose boundary is
homeomorphic to the lens space `L(p, 1)`, the quotient of the 3-sphere of `ℂ²` by the rotations
`(z, w) ↦ (ζ z, ζ w)`, `ζᵖ = 1`. -/
theorem nonempty_homeomorph_lensSpace_surgeredSphere_tube (p : ℕ) (hp : 0 < p) :
    Nonempty (Manifold3.LensSpace p 1 ≃ₜ
      Trace.surgeredSphere (attachingMap (Knot.SphereTube.tube (p : ℤ)))) :=
  Trace.nonempty_homeomorph_lensSpace_surgeredSphere_tube p hp

/-- Surgery on the unknot with framing `p ≥ 1` gives the lens space `L(p, 1)`: every result of
surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `p` is homeomorphic to it. -/
theorem nonempty_homeomorph_lensSpace_of_greatCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (p : ℕ)
    (hp : 0 < p) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = p) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (h : IsSurgery L M o) :
    Nonempty (Manifold3.LensSpace p 1 ≃ₜ M) := by
  rw [eq_greatCircle L hL, hf] at h
  exact h.nonempty_homeomorph_lensSpace hp

/-! ### The oriented result: the lens space `L(4, 1)` -/

section Lens

open Manifold3 AlgebraicTopology CategoryTheory

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Surgery on the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `-4` gives the lens space
`L(4, 1)`, the orbit space of the unit quaternions under the subgroup `{1, i, -1, -i}`, with the
orientation that comes from the orientation of the 3-sphere as the boundary of the 4-ball. -/
theorem isSurgery_greatCircle_neg_four_lens :
    IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have h := isSurgery_of_isOrientedDehnSurgery Knot.SphereTube.greatCircle
    (Knot.SphereTube.tube (-4)) (fun _ => 0) _ _ LensSurgery.isOrientedDehnSurgery_lens
  have hf : (fun i : Fin 1 => ((Knot.SphereTube.tube (-4)).corePair i).sphereLinkingNumber 0 1 +
      (fun _ => (0 : ℤ)) i) = fun _ => -4 := funext fun i => by
    rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube (-4), add_zero]
  rwa [hf] at h

/-- The lens space `L(4, 1)` has no homeomorphism onto itself that reverses the orientation at a
point where it is differentiable: such a homeomorphism would change the sign of the linking form,
whose value on a generator of the first homology group is `1/4` and not `-1/4`. -/
theorem not_preservesAt_neg_lens
    (e : SphereQuotient Quaternion.quarterSubgroup ≃ₜ SphereQuotient Quaternion.quarterSubgroup)
    (x : SphereQuotient Quaternion.quarterSubgroup) (hd : MDifferentiableAt (𝓡 3) (𝓡 3) e x) :
    ¬ (SphereQuotient.orientation Quaternion.quarterSubgroup).PreservesAt
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) e x := by
  intro ho
  have : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.quarterSubgroup) :=
    SphereQuotient.boundarylessManifold _
  obtain ⟨g, hg, hval⟩ := Manifold.LinkingFormSanity.exists_isLinkingValue_lens
  have h1 := hval.map_homeomorph e hd ho
  have h2 := Manifold.LinkingFormSanity.isLinkingValue_neg _ _ _ _ h1
  rw [Manifold.Orientation.neg_neg] at h2
  have hback : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨e, e.continuous⟩)).hom g) = g := by
    have h3 : CategoryStruct.comp (TopCat.ofHom (⟨e, e.continuous⟩ : C(_, _)))
        (TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(_, _))) =
          CategoryStruct.id (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)) := by
      ext y
      exact e.symm_apply_apply y
    have h4 := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map f).hom g) h3
    simpa using h4
  have hg' : 2 • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨e, e.continuous⟩)).hom g ≠ 0 := by
    intro h0
    apply hg
    rw [← hback, ← map_nsmul, h0, map_zero]
  have h5 := (Manifold.LinkingFormSanity.isLinkingValue_lens_iff _ hg' _).1 h2
  refine AddCircle.nsmul_coe_inv_four_ne_zero (k := 2) (by norm_num) (by norm_num) ?_
  rw [two_nsmul]
  nth_rewrite 1 [← h5]
  exact neg_add_cancel _

/-- The orientation of the result is determined: the lens space `L(4, 1)` with the orientation
opposite to the one that comes from the 3-sphere is not a result of surgery on the great circle
with framing `-4`. -/
theorem not_isSurgery_greatCircle_neg_four_lens_neg :
    ¬ IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro h
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ :=
    exists_homeomorph_preservesAt_neg _ _ _ isSurgery_greatCircle_neg_four_lens h
  exact not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- The mirror image: surgery on the great circle with framing `4` gives the lens space `L(4, 1)`
with the orientation opposite to the one that comes from the 3-sphere. -/
theorem isSurgery_greatCircle_four_lens_neg :
    IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have hs := UnknotSurgery.isOrientedDehnSurgery_tube_neg LensSurgery.isOrientedDehnSurgery_lens
  have h := isSurgery_of_isOrientedDehnSurgery Knot.SphereTube.greatCircle _ _ _ _ hs
  have hf : (fun i : Fin 1 =>
      ((Knot.SphereTube.tube (- -4)).corePair i).sphereLinkingNumber 0 1 +
        (fun i : Fin 1 => -(fun _ : Fin 1 => (0 : ℤ)) i) i) = fun _ => 4 := funext fun i => by
    rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
    norm_num
  rwa [hf] at h

/-- The sign of the framing is seen by the orientation of the result: the lens space `L(4, 1)`
with the orientation that comes from the 3-sphere, which is the result of surgery on the great
circle with framing `-4`, is not a result of surgery on the great circle with framing `4`. -/
theorem not_isSurgery_greatCircle_four_lens :
    ¬ IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro h
  rw [← Manifold.Orientation.neg_neg (SphereQuotient.orientation Quaternion.quarterSubgroup)] at h
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ :=
    exists_homeomorph_preservesAt_neg _ _ _ isSurgery_greatCircle_four_lens_neg h
  exact not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    (Manifold.Orientation.preservesAt_neg_neg_iff.1 (hor x hx))

end Lens

end Kirby.SurgerySanity
