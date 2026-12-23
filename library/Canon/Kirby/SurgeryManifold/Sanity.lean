/-
Tests for the surgery manifold of a framed link in the 3-sphere.
-/
import Canon.Kirby.Surgery.Sanity
import Canon.Kirby.SurgeryManifold
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Manifold.BentSphere

/-!
# Tests for `Kirby.IsSurgeryManifold`

* Link with `Kirby.IsSurgery`, the relation of the theorem library, which says the same.
* Examples: the link without components has the surgery manifold `S³`; the unknot with framing `0`
  has the surgery manifold `S² × S¹`; the unknot with a framing `f ≠ 0` has the lens space
  `L(|f|, 1)`, which is `S³` exactly for `f = ±1`; the Hopf link, the chain with two components,
  with the framings `a` and `0` has `S³`; the trefoil with framing `1` has a homology sphere that
  is not simply connected.
* Non-examples: `S³` is not the surgery manifold of the unknot with framing `0`, nor with any
  framing other than `±1`; the Euclidean 3-space is never a surgery manifold; no manifold is the
  surgery manifold of the trefoil both with framing `5` and with framing `-5`.
* Properties: a surgery manifold is compact, connected, Hausdorff, of dimension 3 and without
  boundary; every framed link has one; it is unique up to a homeomorphism that preserves the
  orientation where it is smooth; it depends on the framed link only up to isotopy; the first
  homology of the surgery manifold of a knot with framing `f` is cyclic of order `|f|`; the sign
  of the framing is seen by the fundamental group.
* The orientation: the great circle with framing `-4` has the lens space `L(4, 1)` with the
  orientation that comes from the 3-sphere, and not with the opposite one; with framing `4` it is
  the other way round.
* The trace: a surgery manifold is the boundary of the 4-ball with handles attached along a tube
  whose parallels link the components as the framings say, and every such tube gives it.
-/

namespace Kirby.SurgeryManifoldSanity

open scoped Manifold ContDiff
open Metric Module

universe u

/-! ### The link with the relation of the theorem library -/

/-- The surgery manifolds of a framed link are the results of surgery on it, in the sense of
`Kirby.IsSurgery`. -/
theorem isSurgeryManifold_iff_isSurgery {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) :
    IsSurgeryManifold L M o ↔ IsSurgery L M o :=
  Iff.rfl

/-- A surgery manifold is smooth: the sphere with one more chart that is `C¹`-compatible and not
smoothly compatible with the stereographic ones is the surgery manifold of no framed link. -/
theorem not_isSurgeryManifold_bentSphere {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ¬ IsSurgeryManifold L Manifold.BentSphere Manifold.BentSphere.orientation := fun h =>
  Manifold.BentSphere.not_isManifold h.1

/-! ### Examples -/

/-- The surgery manifold of the framed link without components is the 3-sphere, with its
orientation as the boundary of the 4-ball: the trace is the 4-ball itself. -/
theorem isSurgeryManifold_sphere_of_fin_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsSurgeryManifold L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  SurgerySanity.isSurgery_sphere_of_fin_zero L

/-- The surgery manifolds of the framed link without components are exactly the oriented
3-manifolds that are diffeomorphic to the 3-sphere by a diffeomorphism preserving the
orientations. -/
theorem isSurgeryManifold_fin_zero_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (o : Manifold.Orientation (𝓡 3) N) :
    IsSurgeryManifold L N o ↔ (Manifold.sphereOrientation 3).Diffeomorphic o :=
  SurgerySanity.isSurgery_fin_zero_iff L o

/-- The unknot with framing `0`: the product `S¹ × S²`, with any orientation, is the surgery
manifold of the great circle `t ↦ (cos t, sin t, 0, 0)` with framing `0`. -/
theorem isSurgeryManifold_greatCircle_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSurgeryManifold L (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o :=
  SurgerySanity.isSurgery_greatCircle_zero L hL hf o

/-- The unknot with framing `0`, conversely: every surgery manifold of the great circle
`t ↦ (cos t, sin t, 0, 0)` with framing `0` is homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_greatCircle_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (h : IsSurgeryManifold L M o) :
    Nonempty (M ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  SurgerySanity.nonempty_homeomorph_circle_prod_sphere_of_greatCircle_zero L hL hf M o h

/-- The unknot with framing `1` or `-1`: the 3-sphere, with its orientation as the boundary of
the 4-ball, is the surgery manifold of the great circle `t ↦ (cos t, sin t, 0, 0)` exactly for
these two framings. -/
theorem isSurgeryManifold_greatCircle_sphere_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    IsSurgeryManifold L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) ↔
      L.framing 0 = 1 ∨ L.framing 0 = -1 :=
  SurgerySanity.isSurgery_greatCircle_sphere_iff L hL

/-- Lens spaces, the chain with one component.  Every surgery manifold of the great circle
`t ↦ (cos t, sin t, 0, 0)` with a framing `f ≠ 0`, positive or negative, is homeomorphic to the
lens space `L(|f|, 1)`, the quotient of the 3-sphere of `ℂ²` by the rotations
`(z, w) ↦ (ζ z, ζ w)`, `ζ` an `|f|`-th root of unity. -/
theorem nonempty_homeomorph_lensSpace_of_greatCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 ≠ 0) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (h : IsSurgeryManifold L M o) :
    Nonempty (Manifold3.LensSpace (L.framing 0).natAbs 1 ≃ₜ M) := by
  rw [SurgerySanity.eq_greatCircle L hL] at h
  exact IsSurgery.nonempty_homeomorph_lensSpace_natAbs hf h

/-- Lens spaces as surgery manifolds: for every integer `f ≠ 0` the great circle
`t ↦ (cos t, sin t, 0, 0)` with framing `f` has a surgery manifold, a Hausdorff oriented smooth
3-manifold, and it is homeomorphic to the lens space `L(|f|, 1)`. -/
theorem exists_isSurgeryManifold_lensSpace
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 ≠ 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ IsSurgeryManifold L M o ∧
        Nonempty (Manifold3.LensSpace (L.framing 0).natAbs 1 ≃ₜ M) := by
  obtain ⟨M, _, _, _, o, hT2, h⟩ := exists_isSurgery_of_intFramedLink L
  exact ⟨M, inferInstance, inferInstance, inferInstance, o, hT2, h,
    nonempty_homeomorph_lensSpace_of_greatCircle L hL hf M o h⟩

/-- The chain with two components.  The Hopf link formed by the great circles
`t ↦ (cos t, sin t, 0, 0)` and `t ↦ (0, 0, cos t, sin t)`, with any framing on the first circle and
the framing `0` on the second one, has the 3-sphere as its surgery manifold, although the first
circle alone has it only for the framings `1` and `-1`. -/
theorem isSurgeryManifold_hopf_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (hf : L.framing 1 = 0) :
    IsSurgeryManifold L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  SurgerySanity.isSurgery_hopf_zero L h0 h1 hf

/-- The trefoil, the torus knot `T(2, 3)`, with framing `1` has a surgery manifold which is an
integral homology sphere but is not simply connected, so that it is not the 3-sphere, although
the great circle with framing `1` has the 3-sphere: the knot matters, not only the framing. -/
theorem exists_isSurgeryManifold_trefoil_not_simplyConnectedSpace (h : Int.gcd 2 3 = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsSurgeryManifold ⟨Knot.torusKnot 2 3 h, fun _ => 1⟩ N oN ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) N ∧ ¬ SimplyConnectedSpace N :=
  SurgerySanity.exists_isSurgery_trefoil_not_simplyConnectedSpace h

/-! ### Non-examples -/

/-- The 3-sphere, whatever its orientation, is not the surgery manifold of the great circle
`t ↦ (cos t, sin t, 0, 0)` with framing `0`: the framing matters. -/
theorem not_isSurgeryManifold_greatCircle_zero_sphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (hf : L.framing 0 = 0)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgeryManifold L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o :=
  SurgerySanity.not_isSurgery_greatCircle_zero_sphere L hL hf o

/-- The 3-sphere, whatever its orientation, is not the surgery manifold of the great circle
`t ↦ (cos t, sin t, 0, 0)` with a framing other than `1` and `-1`. -/
theorem not_isSurgeryManifold_greatCircle_sphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : L.framing 0 ≠ 1) (h2 : L.framing 0 ≠ -1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgeryManifold L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o :=
  SurgerySanity.not_isSurgery_greatCircle_sphere L hL h1 h2 o

/-- The Euclidean 3-space is not the surgery manifold of any framed link: it is not compact. -/
theorem not_isSurgeryManifold_euclideanSpace {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSurgeryManifold L (EuclideanSpace ℝ (Fin 3)) o :=
  SurgerySanity.not_isSurgery_euclideanSpace L o

/-! ### A closed connected oriented 3-manifold -/

/-- A surgery manifold is compact. -/
theorem compactSpace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) : CompactSpace M :=
  SurgerySanity.compactSpace L M o h

/-- A surgery manifold is connected, and in particular not empty. -/
theorem connectedSpace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) : ConnectedSpace M :=
  SurgerySanity.connectedSpace L M o h

/-- A surgery manifold is a Hausdorff space. -/
theorem t2Space {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) : T2Space M :=
  SurgerySanity.t2Space L M o h

/-- A surgery manifold has dimension 3. -/
theorem finrank_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) : finrank ℝ E = 3 :=
  SurgerySanity.finrank_eq L M o h

/-- A surgery manifold is locally homeomorphic to the Euclidean 3-space: every point of it has
an open neighbourhood homeomorphic to an open subset of `ℝ³`, so that no point is a boundary
point. -/
theorem exists_openPartialHomeomorph {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) (x : M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
  SurgerySanity.exists_openPartialHomeomorph L M o h x

/-- A surgery manifold is closed: it is compact, and if it is charted over the half-space, as a
manifold that may have a boundary, then its boundary is empty. -/
theorem compactSpace_and_boundary_eq_empty {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (h : IsSurgeryManifold L M o) :
    CompactSpace M ∧ (𝓡∂ 3).boundary M = ∅ :=
  SurgerySanity.compactSpace_and_boundary_eq_empty L M o h

/-- Every framed link in the 3-sphere has a surgery manifold among the closed connected oriented
3-manifolds charted over the half-space, the manifolds with possibly empty boundary. -/
theorem exists_closed_isSurgeryManifold {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M)
      (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M), IsSurgeryManifold L M o :=
  SurgerySanity.exists_closed_isSurgery_framedLink L

/-! ### Uniqueness and invariance -/

/-- The surgery manifold is unique up to homeomorphism: it does not depend on the tubular
neighbourhoods, on the gluing maps or on the identification with the boundary of the trace. -/
theorem nonempty_homeomorph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    (o' : Manifold.Orientation I' M') (h : IsSurgeryManifold L M o)
    (h' : IsSurgeryManifold L M' o') : Nonempty (M ≃ₜ M') :=
  SurgerySanity.nonempty_homeomorph L M M' o o' h h'

/-- The surgery manifold is unique as an oriented manifold, smoothly away from the handles: two
surgery manifolds `(M, o)` and `(M', o')` of one framed link, both without boundary, are related
by a homeomorphism of `M` onto `M'` which, on a non-empty open subset of `M`, is smooth and
carries the orientation `o` to the orientation `o'`. -/
theorem exists_homeomorph_contMDiffOn_preservesAt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E']
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M M' : Type*)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : Manifold.Orientation 𝓘(ℝ, E) M) [TopologicalSpace M'] [ChartedSpace E' M']
    [IsManifold 𝓘(ℝ, E') 1 M'] (o' : Manifold.Orientation 𝓘(ℝ, E') M')
    (h : IsSurgeryManifold L M o) (h' : IsSurgeryManifold L M' o') :
    ∃ (e : M ≃ₜ M') (U : Set M), IsOpen U ∧ U.Nonempty ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e U ∧
      ∀ x ∈ U, o.PreservesAt o' e x :=
  SurgerySanity.exists_homeomorph_contMDiffOn_preservesAt L M M' o o' h h'

/-- Surgery manifolds are closed under orientation-preserving diffeomorphisms: an oriented
manifold that is diffeomorphic, by a diffeomorphism preserving the orientations, to a surgery
manifold of a framed link is a surgery manifold of that framed link. -/
theorem of_diffeomorphic {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (M' : Type*) [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I' M') (h : IsSurgeryManifold L M o) (hd : o.Diffeomorphic o') :
    IsSurgeryManifold L M' o' :=
  SurgerySanity.of_diffeomorphic L M M' o o' h hd

/-- The surgery manifold depends on the framed link only up to isotopy: if the framed link `L'`
is isotopic to the framed link `L`, where the components may be relabelled and some of them
reversed, the framings following the components, then every surgery manifold of `L` is a
surgery manifold of `L'`. -/
theorem of_isotopic {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (hLL' : L.IsotopicB L') (h : IsSurgeryManifold L M o) : IsSurgeryManifold L' M o :=
  SurgerySanity.of_isotopic L L' M o hLL' h

/-! ### Homology, the fundamental group and the sign of the framing -/

/-- The first homology of the surgery manifold of a knot: for every knot of the 3-sphere and
every framing `f`, the first singular homology group of the surgery manifold is cyclic of order
`|f|`, and infinite cyclic for `f = 0`. -/
theorem nonempty_homologyOne_addEquiv_zmod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≃+ ZMod (L.framing 0).natAbs) :=
  SurgerySanity.nonempty_homologyOne_addEquiv_zmod L M o h

/-- The surgery manifold determines the framing of a knot up to sign: if two framed knots,
whatever the knots are, have a common surgery manifold, the framings have the same absolute
value. -/
theorem natAbs_framing_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o o' : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) (h' : IsSurgeryManifold L' M o') :
    (L.framing 0).natAbs = (L'.framing 0).natAbs :=
  SurgerySanity.natAbs_framing_eq L L' M o o' h h'

/-- The sign of the framing.  The surgery manifold of the trefoil, the torus knot `T(2, 3)` of
the 3-sphere, has a commutative fundamental group exactly when the framing is `5` or `7`; with the
framings `-5` and `-7` it has not. -/
theorem isSurgeryManifold_trefoil_mul_comm_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (h23 : Int.gcd 2 3 = 1) (f : Fin 1 → ℤ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold ⟨Knot.torusKnot 2 3 h23, f⟩ M o) :
    (∀ (x : M) (g g' : FundamentalGroup M x), g * g' = g' * g) ↔ f 0 = 5 ∨ f 0 = 7 :=
  SurgerySanity.isSurgery_trefoil_mul_comm_iff h23 f M o h

/-- The sign of the framing matters: no manifold is the surgery manifold of the trefoil both
with framing `5` and with framing `-5`, whatever the orientations. -/
theorem not_isSurgeryManifold_trefoil_five_and_neg_five {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (h23 : Int.gcd 2 3 = 1) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o o' : Manifold.Orientation I M)
    (h : IsSurgeryManifold ⟨Knot.torusKnot 2 3 h23, fun _ => 5⟩ M o) :
    ¬ IsSurgeryManifold ⟨Knot.torusKnot 2 3 h23, fun _ => -5⟩ M o' :=
  SurgerySanity.not_isSurgery_trefoil_five_and_neg_five h23 M o o' h

/-! ### The orientation -/

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` with framing `-4` has the lens space `L(4, 1)` as
its surgery manifold: the orbit space of the unit quaternions under the subgroup `{1, i, -1, -i}`,
with the orientation that comes from the orientation of the 3-sphere as the boundary of the
4-ball. -/
theorem isSurgeryManifold_greatCircle_neg_four_lens :
    IsSurgeryManifold ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) :=
  SurgerySanity.isSurgery_greatCircle_neg_four_lens

/-- The orientation of the surgery manifold is determined: the lens space `L(4, 1)` with the
orientation opposite to the one that comes from the 3-sphere is not the surgery manifold of the
great circle with framing `-4`. -/
theorem not_isSurgeryManifold_greatCircle_neg_four_lens_neg :
    ¬ IsSurgeryManifold ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) :=
  SurgerySanity.not_isSurgery_greatCircle_neg_four_lens_neg

/-- The mirror image: the great circle with framing `4` has the lens space `L(4, 1)` with the
orientation opposite to the one that comes from the 3-sphere as its surgery manifold. -/
theorem isSurgeryManifold_greatCircle_four_lens_neg :
    IsSurgeryManifold ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) :=
  SurgerySanity.isSurgery_greatCircle_four_lens_neg

/-- The sign of the framing is seen by the orientation of the surgery manifold: the lens space
`L(4, 1)` with the orientation that comes from the 3-sphere is not the surgery manifold of the
great circle with framing `4`. -/
theorem not_isSurgeryManifold_greatCircle_four_lens :
    ¬ IsSurgeryManifold ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) :=
  SurgerySanity.not_isSurgery_greatCircle_four_lens

end Lens

/-! ### The boundary of the trace -/

/-- A surgery manifold is the boundary of a trace.  There is a tube of the link, whose parallels
have the framings as their linking numbers with the components, such that the space obtained from
the closed 4-ball by attaching a handle along each solid torus of the tube is compact, connected
and Hausdorff, and the manifold is homeomorphic to the boundary of that space, which is a closed
subset of it. -/
theorem exists_trace {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) :
    ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      CompactSpace (Trace (attachingMap T)) ∧ ConnectedSpace (Trace (attachingMap T)) ∧
      T2Space (Trace (attachingMap T)) ∧ IsClosed (Trace.surgeredSphere (attachingMap T)) ∧
      Nonempty (M ≃ₜ ↥(Trace.surgeredSphere (attachingMap T))) :=
  SurgerySanity.exists_trace L M o h

/-- Every tube with the right parallels gives the surgery manifold.  Let `(M, o)` be a surgery
manifold of the framed link `L`, and let `T` be any tube of the link whose parallels have the
framings as their linking numbers with the components.  Then `M` is homeomorphic to the boundary
of the trace along `T`: the points of the sphere outside the open tube together with the parts
`D² × ∂D²` of the handles. -/
theorem nonempty_homeomorph_surgeredSphere {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) (T : Knot.Tube L.toLink)
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    Nonempty (M ≃ₜ ↥(Trace.surgeredSphere (attachingMap T))) := by
  obtain ⟨-, T', hT', e, -⟩ := h
  obtain ⟨e'⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T' T
    fun i => (hT' i).trans (hT i).symm
  exact ⟨e.trans e'⟩

/-- The boundary of the trace is made of the points of the sphere outside the open tube and of
the parts `D² × ∂D²` of the handles: for the tube of a surgery manifold, a point of the ball lies
in the boundary exactly if it is a point of the sphere outside the open tube, and a point `(a, b)`
of a handle lies in the boundary exactly if `‖b‖ = 1`. -/
theorem exists_trace_boundary {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (h : IsSurgeryManifold L M o) :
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
          ‖b‖ = 1 :=
  SurgerySanity.exists_trace_boundary L M o h

end Kirby.SurgeryManifoldSanity
