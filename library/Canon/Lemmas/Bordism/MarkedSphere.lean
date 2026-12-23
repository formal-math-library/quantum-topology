/-
Marked spheres: the sphere with marked points and rays, the sphere marked at its two poles, and
its twist about the polar axis.
-/
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.SphereAxisTwist
import Canon.Lemmas.Manifold.SpherePoleSwap

/-!
# Marked spheres

The sphere `S²` with a finite set of marked points and a ray at each of them is a marked surface:
its first integral cohomology vanishes, so the zero subgroup is its only Lagrangian subgroup.
The sphere marked at its two poles is the marked surface on which the morphisms of marked
surfaces are tested beside the tori: the full twist about the polar axis is a diffeomorphism of
marked surfaces from it to itself, which is the identity near the poles and a half turn on the
equator, and the half turn which exchanges the poles is a diffeomorphism of marked surfaces onto
the sphere marked with the images of the rays.

## Main definitions and results

* `BordismB.ClosedOrientedManifold.isIntegralLagrangian_sphere`: every subgroup of the first
  integral cohomology of the sphere, that is the zero subgroup, is Lagrangian.
* `BordismB.MarkedSurface.markedSphere P r`: the sphere marked at the points of `P` with the
  rays `r`.
* `BordismB.MarkedSurface.sphereNorth`, `BordismB.MarkedSurface.sphereSouth`: the two poles;
  `BordismB.MarkedSurface.twoPointSphere hv hw`: the sphere marked at its poles, with the ray of
  `v` at the north pole and the ray of `w` at the south pole.
* `BordismB.MarkedSurface.Morphism.isMarkedDiffeo_of_eventuallyEq_id`: a diffeomorphism which
  preserves orientation and is the identity near the marked points is a diffeomorphism of marked
  surfaces.
* `BordismB.MarkedSurface.sphereTwist hv hw`: the full twist about the polar axis, as a
  diffeomorphism of marked surfaces of the sphere marked at its poles;
  `BordismB.MarkedSurface.sphereTwist_apply_north`,
  `BordismB.MarkedSurface.sphereTwist_apply_south`,
  `BordismB.MarkedSurface.sphereTwist_val_of_zero`: it fixes the poles and is the half turn on
  the equator.
* `BordismB.MarkedSurface.sphereHalfTurn hv hw`: the half turn which exchanges the poles, as a
  diffeomorphism of marked surfaces from the sphere marked at its poles to the sphere marked at
  its poles with the images of the two rays.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

/-- On a closed oriented surface with a fundamental cycle whose first integral cohomology
vanishes, each subgroup of the first cohomology, that is the zero subgroup, is a Lagrangian
subgroup. -/
theorem ClosedOrientedManifold.isIntegralLagrangian_of_subsingleton (S : ClosedOrientedManifold 2)
    [Subsingleton (singularCohomologyB ℤ S.carrier ℤ 1)] {z : singularChain S.carrier (1 + 1)}
    (hz : Manifold.IsFundamentalCycle S.orientation z)
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) : S.IsCupLagrangian L := by
  refine ⟨0, ⟨z, hz, fun φ ψ => ?_⟩, Subsingleton.elim _ _,
    fun p => LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun a => ?_⟩
  · have hφ : (φ : singularCochain S.carrier ℤ 1) ∈ singularCoboundariesB ℤ S.carrier ℤ 1 := by
      have h0 : (Submodule.Quotient.mk φ : singularCohomologyB ℤ S.carrier ℤ 1) = 0 :=
        Subsingleton.elim (α := singularCohomologyB ℤ S.carrier ℤ 1) _ _
      exact (Submodule.Quotient.mk_eq_zero ((singularCoboundariesB ℤ S.carrier ℤ 1).submoduleOf
        (singularCocyclesB ℤ S.carrier ℤ 1))).1 h0
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.mp
      (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℤ ℤ) hφ ψ.2)
    have key : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 φ.1 ψ.1) z = 0 := by
      rw [← hχ]
      refine (linearCombination_singularCoboundary_eq (R := ℤ) 1 χ z).trans ?_
      rw [hz.boundary_eq_zero, map_zero]
    exact key.symm
  · rw [Subsingleton.elim a 0]
    simp

/-- The first integral cohomology of the sphere `S²` vanishes, so each of its subgroups, that is
the zero subgroup, is a Lagrangian subgroup. -/
theorem ClosedOrientedManifold.isIntegralLagrangian_sphere
    (L : Submodule ℤ (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1)) :
    (ClosedOrientedManifold.sphere 2).IsCupLagrangian L := by
  have : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  exact (ClosedOrientedManifold.sphere 2).isIntegralLagrangian_of_subsingleton
    (Manifold.isFundamentalCycle_sphereTriangulation 2) L

namespace MarkedSurface

/-- The sphere `S²` with its standard orientation, marked at the points of the finite set `P`
with the rays `r`, and with its only Lagrangian subgroup, the zero subgroup. -/
def markedSphere (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ p : P, Module.RaySpace
      (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))) : MarkedSurface :=
  ⟨ClosedOrientedManifold.sphere 2, P, r, ⊥,
    ClosedOrientedManifold.isIntegralLagrangian_sphere ⊥⟩

/-- The north pole `(1, 0, 0)` of the sphere. -/
def sphereNorth : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The south pole `(-1, 0, 0)` of the sphere. -/
def sphereSouth : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨EuclideanSpace.single 0 (-1), by simp⟩

/-- The first coordinate of the north pole is `1`. -/
@[simp] theorem sphereNorth_val_zero : sphereNorth.1 0 = 1 := by
  simp [sphereNorth]

/-- The first coordinate of the south pole is `-1`. -/
@[simp] theorem sphereSouth_val_zero : sphereSouth.1 0 = -1 := by
  simp [sphereSouth]

/-- The two poles of the sphere are different points. -/
theorem sphereNorth_ne_sphereSouth : sphereNorth ≠ sphereSouth := fun h => by
  have h0 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) h
  simp only [sphereNorth_val_zero, sphereSouth_val_zero] at h0
  norm_num at h0

/-- The set of the two poles of the sphere. -/
def spherePoles : Finset (ClosedOrientedManifold.sphere 2).carrier :=
  Finset.cons sphereNorth {sphereSouth} (by simpa using sphereNorth_ne_sphereSouth)

/-- The points of the set of the poles are the north pole and the south pole. -/
@[simp] theorem mem_spherePoles {x : (ClosedOrientedManifold.sphere 2).carrier} :
    x ∈ spherePoles ↔ x = sphereNorth ∨ x = sphereSouth := by
  simp [spherePoles]

/-- There are two poles. -/
theorem card_spherePoles : spherePoles.card = 2 := by
  simp [spherePoles]

variable {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)

open Classical in
/-- The rays at the two poles of the sphere: the ray of the non-zero vector `v` at the north pole
and the ray of the non-zero vector `w` at the south pole, the tangent planes of the sphere being
read in its charts at the poles. -/
def poleRay (p : spherePoles) :
    Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier)) :=
  if (p : (ClosedOrientedManifold.sphere 2).carrier) = sphereNorth then rayOfNeZero ℝ v hv
  else rayOfNeZero ℝ w hw

/-- The ray at the north pole is the ray of `v`. -/
theorem poleRay_north (h : sphereNorth ∈ spherePoles) :
    poleRay hv hw ⟨sphereNorth, h⟩ = rayOfNeZero ℝ v hv :=
  if_pos rfl

/-- The ray at the south pole is the ray of `w`. -/
theorem poleRay_south (h : sphereSouth ∈ spherePoles) :
    poleRay hv hw ⟨sphereSouth, h⟩ = rayOfNeZero ℝ w hw :=
  if_neg sphereNorth_ne_sphereSouth.symm

/-- The sphere `S²` marked at its two poles: with the ray of the non-zero vector `v` at the north
pole and the ray of the non-zero vector `w` at the south pole. -/
def twoPointSphere : MarkedSurface :=
  markedSphere spherePoles (poleRay hv hw)

/-- The marked points of the sphere marked at its poles are the two poles. -/
theorem twoPointSphere_points : (twoPointSphere hv hw).points = spherePoles :=
  rfl

/-- A diffeomorphism of the surface of a marked surface onto itself which preserves orientation
and is the identity near every marked point is a diffeomorphism of marked surfaces. -/
theorem Morphism.isMarkedDiffeo_of_eventuallyEq_id (S : MarkedSurface)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (ho : S.surface.orientation.Preserves S.surface.orientation f)
    (hid : ∀ p ∈ S.points, (f : S.surface.carrier → S.surface.carrier) =ᶠ[nhds p] id) :
    Morphism.IsMarkedDiffeo S S f := by
  have hfix : ∀ p ∈ S.points, f p = p := fun p hp => (hid p hp).self_of_nhds
  refine ⟨ho, ?_, fun p hp => ?_⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hfix p hp]
      exact hp
    · intro hx
      exact ⟨x, hx, hfix x hx⟩
  · refine (Morphism.ray_congr S (hfix p p.2) hp p.2).trans ?_
    change S.ray p = _
    generalize S.ray p = V
    induction V using Module.Ray.ind with
    | h v hv =>
      rw [Module.Ray.map_apply]
      congr 1
      change v = mfderiv (𝓡 2) (𝓡 2) f (p : S.surface.carrier) v
      rw [(hid p p.2).mfderiv_eq, mfderiv_id]
      rfl

/-- Near height `1` the angle of the full twist of width `1` is a full turn. -/
theorem eventually_cos_twistAngle_one :
    ∀ᶠ t in nhds (1 : ℝ), Real.cos (Surface.twistAngle (1 / 2) t) = 1 := by
  filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
  rw [Surface.twistAngle_of_ge (by norm_num) ht.le, Real.cos_two_pi]

/-- Near height `-1` the angle of the full twist of width `1` is zero. -/
theorem eventually_cos_twistAngle_neg_one :
    ∀ᶠ t in nhds (-1 : ℝ), Real.cos (Surface.twistAngle (1 / 2) t) = 1 := by
  filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -(1 / 2) by norm_num)] with t ht
  rw [Surface.twistAngle_of_le (by norm_num) ht.le, Real.cos_zero]

/-- The **twist of the sphere marked at its poles**: the full twist about the polar axis, which
turns the circle of latitude at height `t` by the angle `Surface.twistAngle (1 / 2) t`, as a
diffeomorphism of marked surfaces from the sphere marked at its poles to itself.  It is the
identity near the two poles and the half turn on the equator. -/
def sphereTwist : Morphism.MarkedDiffeo (twoPointSphere hv hw) (twoPointSphere hv hw) :=
  ⟨Manifold.sphereAxisTwist (Surface.twistAngle (1 / 2)) (Surface.contDiff_twistAngle _),
    Morphism.isMarkedDiffeo_of_eventuallyEq_id (twoPointSphere hv hw) _
      (Manifold.preserves_sphereAxisTwist (Surface.contDiff_twistAngle _) (x₀ := sphereSouth)
        (by rw [sphereSouth_val_zero]; exact eventually_cos_twistAngle_neg_one))
      fun p hp => by
        rcases mem_spherePoles.1 hp with rfl | rfl
        · exact Manifold.sphereAxisTwist_eventuallyEq_id (Surface.contDiff_twistAngle _)
            (by rw [sphereNorth_val_zero]; exact eventually_cos_twistAngle_one)
        · exact Manifold.sphereAxisTwist_eventuallyEq_id (Surface.contDiff_twistAngle _)
            (by rw [sphereSouth_val_zero]; exact eventually_cos_twistAngle_neg_one)⟩

/-- The twist of the sphere marked at its poles acts on a point as the full twist of three-space
about the first coordinate axis. -/
theorem sphereTwist_val (x : (ClosedOrientedManifold.sphere 2).carrier) :
    ((sphereTwist hv hw).1 x).1 = Surface.axisTwist (Surface.twistAngle (1 / 2)) x.1 :=
  rfl

/-- The twist fixes the north pole. -/
theorem sphereTwist_apply_north : (sphereTwist hv hw).1 sphereNorth = sphereNorth :=
  Manifold.sphereAxisTwist_apply_of_cos_eq_one (Surface.contDiff_twistAngle _)
    (by rw [sphereNorth_val_zero, Surface.twistAngle_of_ge (by norm_num) (by norm_num),
      Real.cos_two_pi])

/-- The twist fixes the south pole. -/
theorem sphereTwist_apply_south : (sphereTwist hv hw).1 sphereSouth = sphereSouth :=
  Manifold.sphereAxisTwist_apply_of_cos_eq_one (Surface.contDiff_twistAngle _)
    (by rw [sphereSouth_val_zero, Surface.twistAngle_of_le (by norm_num) (by norm_num),
      Real.cos_zero])

/-- On the equator the twist is the half turn: a point `(0, x₁, x₂)` goes to `(0, -x₁, -x₂)`. -/
theorem sphereTwist_val_of_zero {x : (ClosedOrientedManifold.sphere 2).carrier}
    (hx : x.1 0 = 0) : ((sphereTwist hv hw).1 x).1 = -x.1 := by
  rw [sphereTwist_val, Surface.axisTwist_of_eq_pi
    (by rw [hx]; exact Surface.twistAngle_zero (by norm_num))]
  ext i
  fin_cases i
  · simp [hx]
  · simp
  · simp

/-- The twist of the sphere marked at its poles is not the identity map: it moves the point
`(0, 1, 0)` of the equator to `(0, -1, 0)`. -/
theorem sphereTwist_ne_id :
    ((sphereTwist hv hw).1 : (ClosedOrientedManifold.sphere 2).carrier →
      (ClosedOrientedManifold.sphere 2).carrier) ≠ id := fun h => by
  let e : (ClosedOrientedManifold.sphere 2).carrier := ⟨EuclideanSpace.single 1 1, by simp⟩
  have he : e.1 0 = 0 := by simp [e]
  have h1 : e.1 = -e.1 := by
    have h0 := sphereTwist_val_of_zero hv hw he
    rwa [h] at h0
  have h2 : e.1 1 = -e.1 1 := congrArg (fun y : EuclideanSpace ℝ (Fin (2 + 1)) => y 1) h1
  have h3 : e.1 1 = 1 := by simp [e]
  rw [h3] at h2
  norm_num at h2

/-- The half turn of the sphere carries the north pole to the south pole. -/
theorem spherePoleSwap_sphereNorth : Manifold.spherePoleSwap sphereNorth = sphereSouth := by
  apply Subtype.ext
  change Surface.poleSwap sphereNorth.1 = sphereSouth.1
  rw [Surface.poleSwap_apply]
  ext i
  fin_cases i <;> simp [sphereNorth, sphereSouth]

/-- The half turn of the sphere carries the south pole to the north pole. -/
theorem spherePoleSwap_sphereSouth : Manifold.spherePoleSwap sphereSouth = sphereNorth := by
  apply Subtype.ext
  change Surface.poleSwap sphereSouth.1 = sphereNorth.1
  rw [Surface.poleSwap_apply]
  ext i
  fin_cases i <;> simp [sphereNorth, sphereSouth]

/-- The differential of the half turn of the sphere at the point `x`, applied to a tangent
vector; the tangent planes are read in the charts of the sphere. -/
def poleSwapDeriv (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) (𝓡 2) Manifold.spherePoleSwap x u

/-- The differential of the half turn of the sphere does not vanish on a non-zero vector. -/
theorem poleSwapDeriv_ne_zero (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) : poleSwapDeriv x u ≠ 0 :=
  (Manifold.spherePoleSwap.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
    x).toLinearEquiv.map_ne_zero_iff.2 hu

/-- The half turn of the sphere carries the ray of a non-zero vector `u` at the point `x` to the
ray of the image of `u` under its differential. -/
theorem map_rayOfNeZero_spherePoleSwap (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    Module.Ray.map (Manifold.spherePoleSwap.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      x).toLinearEquiv (rayOfNeZero ℝ u hu) = rayOfNeZero ℝ (poleSwapDeriv x u)
        (poleSwapDeriv_ne_zero x hu) :=
  Module.Ray.map_apply _ _ _

/-- The **half turn of the sphere marked at its poles**, which exchanges the two poles: a
diffeomorphism of marked surfaces from the sphere marked with the ray of `v` at the north pole
and the ray of `w` at the south pole to the sphere marked with the images of these rays, the
ray of the image of `w` at the north pole and the ray of the image of `v` at the south pole. -/
def sphereHalfTurn : Morphism.MarkedDiffeo (twoPointSphere hv hw)
    (twoPointSphere (poleSwapDeriv_ne_zero sphereSouth hw)
      (poleSwapDeriv_ne_zero sphereNorth hv)) :=
  ⟨Manifold.spherePoleSwap, Manifold.preserves_spherePoleSwap, by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases mem_spherePoles.1 hp with rfl | rfl
      · exact mem_spherePoles.2 (Or.inr spherePoleSwap_sphereNorth)
      · exact mem_spherePoles.2 (Or.inl spherePoleSwap_sphereSouth)
    · intro hx
      rcases mem_spherePoles.1 hx with rfl | rfl
      · exact ⟨sphereSouth, mem_spherePoles.2 (Or.inr rfl), spherePoleSwap_sphereSouth⟩
      · exact ⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl), spherePoleSwap_sphereNorth⟩,
    fun p hp => by
      obtain ⟨p, hp0⟩ := p
      rcases mem_spherePoles.1 hp0 with rfl | rfl
      · have h1 := Morphism.ray_congr (twoPointSphere (poleSwapDeriv_ne_zero sphereSouth hw)
          (poleSwapDeriv_ne_zero sphereNorth hv)) spherePoleSwap_sphereNorth hp
          (mem_spherePoles.2 (Or.inr rfl))
        have h2 := poleRay_south (poleSwapDeriv_ne_zero sphereSouth hw)
          (poleSwapDeriv_ne_zero sphereNorth hv) (mem_spherePoles.2 (Or.inr rfl))
        have h3 : poleRay hv hw ⟨sphereNorth, hp0⟩ = rayOfNeZero ℝ v hv :=
          poleRay_north hv hw hp0
        refine h1.trans (h2.trans ?_)
        refine Eq.trans ?_ (congrArg (Module.Ray.map _) h3.symm)
        exact (map_rayOfNeZero_spherePoleSwap sphereNorth hv).symm
      · have h1 := Morphism.ray_congr (twoPointSphere (poleSwapDeriv_ne_zero sphereSouth hw)
          (poleSwapDeriv_ne_zero sphereNorth hv)) spherePoleSwap_sphereSouth hp
          (mem_spherePoles.2 (Or.inl rfl))
        have h2 := poleRay_north (poleSwapDeriv_ne_zero sphereSouth hw)
          (poleSwapDeriv_ne_zero sphereNorth hv) (mem_spherePoles.2 (Or.inl rfl))
        have h3 : poleRay hv hw ⟨sphereSouth, hp0⟩ = rayOfNeZero ℝ w hw :=
          poleRay_south hv hw hp0
        refine h1.trans (h2.trans ?_)
        refine Eq.trans ?_ (congrArg (Module.Ray.map _) h3.symm)
        exact (map_rayOfNeZero_spherePoleSwap sphereSouth hw).symm⟩

/-- The half turn of the sphere marked at its poles carries the north pole to the south pole. -/
theorem sphereHalfTurn_apply_north : (sphereHalfTurn hv hw).1 sphereNorth = sphereSouth :=
  spherePoleSwap_sphereNorth

/-- The half turn of the sphere marked at its poles carries the south pole to the north pole. -/
theorem sphereHalfTurn_apply_south : (sphereHalfTurn hv hw).1 sphereSouth = sphereNorth :=
  spherePoleSwap_sphereSouth

end MarkedSurface

end BordismB
