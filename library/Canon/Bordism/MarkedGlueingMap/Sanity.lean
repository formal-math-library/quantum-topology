/-
Tests for glueing maps of marked surfaces.
-/
import Canon.Bordism.MarkedGlueingMap
import Canon.Bordism.IntegralLagrangian.Sanity
import Canon.Lemmas.Bordism.MarkedTorusTwoPoints
import Canon.Lemmas.Bordism.SphereTorus.MarkedSphere
import Canon.Lemmas.LinearAlgebra.PlaneMatrixEquiv
import Canon.Lemmas.LinearAlgebra.RayMapRigidity

/-!
# Tests for glueing maps of marked surfaces

* The example: on the torus `ℝ² / ℤ²` with the marked points `(0, 0)` and `(1/2, 0)` and the
  ray of `∂/∂x` at both, the ray map of the reflection `(x, y) ↦ (x, -y)` is a glueing map.
* All of them on this torus: the ray map of the linear map with matrix `!![a, b; c, d]` is a
  glueing map exactly when `0 < a`, `c = 0` and `d < 0`.  So the ray maps of the identity (it
  keeps the orientation), of the reflection `(x, y) ↦ (-x, y)` (it sends `∂/∂x` to `-∂/∂x`) and
  of the quarter turn are not glueing maps, and the glueing map is a choice: the ray map of
  `(x, y) ↦ (x + y, -y)` is another one.
* The orientations at both points count: between the torus and its mirror image, the ray map
  of the matrix `!![a, b; c, d]` is a glueing map exactly when `0 < a`, `c = 0` and `0 < d`, so
  there the identity gives a glueing map and the reflection `(x, y) ↦ (x, -y)` does not.
* A glueing map exists at every ordered pair of distinct marked points, for instance at the two
  poles of a sphere, and there is none from a marked point to itself.
* The sphere marked at its two poles `(0, 0, ±1)`, with the ray of `∂/∂x` of the stereographic
  coordinates at the north pole: the map of rays which is the reflection `(a, b) ↦ (a, -b)` in
  these coordinates is a glueing map exactly when the ray at the south pole is the ray of
  `∂/∂x` as well.
* The orientation clause does not depend on the linear isomorphism chosen to induce the map:
  every linear isomorphism inducing a glueing map reverses the orientation.
* A glueing map is a bijection of rays, its inverse is a glueing map at the reversed pair, and it
  commutes with taking the opposite ray; a constant map is not a glueing map.
-/

namespace BordismB.MarkedGlueingMapSanity

open AlgebraicTopology Manifold.FlatTorus Module
open scoped Manifold

section General

/-- **Two distinct points**: there is no glueing map from a marked point to itself. -/
theorem not_isGlueingMap_self (S : MarkedSurface) (p : S.points)
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) :
    ¬ S.IsGlueingMap p p c :=
  fun h => h.1 rfl

/-- **Glueing maps exist**: a marked surface has a glueing map at every ordered pair of distinct
marked points. -/
theorem exists_isGlueingMap (S : MarkedSurface) {p q : S.points} (h : p ≠ q) :
    ∃ c, S.IsGlueingMap p q c := by
  obtain ⟨A, hA, hAo⟩ := LinearEquiv.exists_plane_rayMap_eq_and_orientationMap_eq
    (S.surface.orientation.toFun p) (-S.surface.orientation.toFun q) (S.ray p) (S.ray q)
  exact ⟨Module.Ray.map A, h, A, fun _ => rfl, hAo, hA⟩

/-- **The orientation clause is independent of choices**: every linear isomorphism of the
tangent planes which induces a glueing map carries the orientation at the first point to the
opposite of the orientation at the second point, and not to that orientation itself. -/
theorem orientationMap_eq_neg_of_isGlueingMap {S : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (h : S.IsGlueingMap p q c)
    (B : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (q : S.surface.carrier))
    (hB : ∀ r, c r = Module.Ray.map B r) :
    Orientation.map _ B (S.surface.orientation.toFun p) = -S.surface.orientation.toFun q ∧
      Orientation.map _ B (S.surface.orientation.toFun p) ≠ S.surface.orientation.toFun q := by
  obtain ⟨-, A, hA, hAo, -⟩ := h
  have h1 : Orientation.map _ B (S.surface.orientation.toFun p) =
      -S.surface.orientation.toFun q := by
    rw [← hAo]
    exact LinearEquiv.orientationMap_eq_of_rayMap_eq (fun r => (hB r).symm.trans (hA r)) _
  exact ⟨h1, fun h2 => Module.Ray.ne_neg_self _ (h2.symm.trans h1)⟩

/-- **The inverse**: the inverse of a glueing map at `(p, q)` is a glueing map at `(q, p)`. -/
theorem isGlueingMap_symm {S : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (h : S.IsGlueingMap p q c) :
    ∃ c', S.IsGlueingMap q p c' ∧ (∀ r, c' (c r) = r) ∧ ∀ r, c (c' r) = r := by
  obtain ⟨hne, A, hA, hAo, hv⟩ := h
  refine ⟨Module.Ray.map A.symm, ⟨hne.symm, A.symm, fun _ => rfl, ?_, ?_⟩, fun r => ?_,
    fun r => ?_⟩
  · rw [← Orientation.map_symm, Equiv.symm_apply_eq, Orientation.map_neg, hAo]
    exact (neg_neg (S.surface.orientation.toFun q)).symm
  · rw [← hv, hA, ← Module.Ray.map_symm, Equiv.symm_apply_apply]
  · rw [hA, ← Module.Ray.map_symm, Equiv.symm_apply_apply]
  · rw [hA, ← Module.Ray.map_symm, Equiv.apply_symm_apply]

/-- A glueing map is a bijection from the rays at the first point to the rays at the second. -/
theorem bijective_of_isGlueingMap {S : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (h : S.IsGlueingMap p q c) : Function.Bijective c := by
  obtain ⟨c', -, h1, h2⟩ := isGlueingMap_symm h
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- **Projective linear**: a glueing map carries the opposite of a ray to the opposite of its
image. -/
theorem isGlueingMap_apply_neg {S : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (h : S.IsGlueingMap p q c) (r : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) :
    c (-r) = -c r := by
  obtain ⟨-, A, hA, -, -⟩ := h
  rw [hA, hA, Module.Ray.map_neg]

end General

section Torus

/-- **All glueing maps of the torus given by matrices**: on the torus `ℝ² / ℤ²` with the marked
points `(0, 0)` and `(1/2, 0)` and the ray of `∂/∂x` at both, the ray map of the linear
automorphism `(x, y) ↦ (a x + b y, c x + d y)` of the plane is a glueing map exactly when
`0 < a`, `c = 0` and `d < 0`: the first two say that `∂/∂x` goes to a positive multiple of
itself, and then `d < 0` says that the determinant `a d` is negative. -/
theorem isGlueingMap_torusTwoPoints_iff (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
        (Module.Ray.map (LinearEquiv.ofPlaneMatrix a b c d h)) ↔ 0 < a ∧ c = 0 ∧ d < 0 := by
  constructor
  · rintro ⟨-, A, hA, hAo, hv⟩
    have h1 : Orientation.map _ (LinearEquiv.ofPlaneMatrix a b c d h)
        (torusTwoPoints.surface.orientation.toFun torusTwoPointsFirst) =
        -torusTwoPoints.surface.orientation.toFun torusTwoPointsFirst :=
      (LinearEquiv.orientationMap_eq_of_rayMap_eq hA _).trans hAo
    have hdet := (LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff a b c d h _).1 h1
    obtain ⟨ha, rfl⟩ := (LinearEquiv.rayMap_ofPlaneMatrix_single_zero_iff a b c d h
      single_zero_one_ne_zero).1 hv
    refine ⟨ha, rfl, ?_⟩
    by_contra hd
    nlinarith [mul_nonneg ha.le (not_lt.1 hd)]
  · rintro ⟨ha, rfl, hd⟩
    refine ⟨torusTwoPointsFirst_ne_second, LinearEquiv.ofPlaneMatrix a b 0 d h, fun _ => rfl,
      (LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff a b 0 d h _).2 ?_,
      (LinearEquiv.rayMap_ofPlaneMatrix_single_zero_iff a b 0 d h
        single_zero_one_ne_zero).2 ⟨ha, rfl⟩⟩
    nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos ha) hd]

/-- **The example**: on the torus `ℝ² / ℤ²` with the marked points `(0, 0)` and `(1/2, 0)` and
the ray of `∂/∂x` at both, the ray map of the reflection `(x, y) ↦ (x, -y)` is a glueing map; it
sends the ray of a non-zero vector `(x, y)` to the ray of `(x, -y)`. -/
theorem isGlueingMap_torusTwoPoints_reflection (h : (1 : ℝ) * -1 - 0 * 0 ≠ 0) :
    torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
        (Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) h)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0)
        (hx' : (!₂[x 0, -x 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0),
        Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) h) (rayOfNeZero ℝ x hx) =
          rayOfNeZero ℝ !₂[x 0, -x 1] hx' := by
  refine ⟨(isGlueingMap_torusTwoPoints_iff 1 0 0 (-1) h).2 ⟨one_pos, rfl, by norm_num⟩,
    fun x hx hx' => ?_⟩
  rw [Module.Ray.map_apply]
  congr 1
  rw [LinearEquiv.ofPlaneMatrix_apply]
  simp

/-- **Orientation must be reversed**: the identity of the plane induces a projective linear
isomorphism between the ray spaces at the two marked points of the torus which sends `∂/∂x` to
`∂/∂x`, but it is not a glueing map, since it keeps the orientation. -/
theorem not_isGlueingMap_torusTwoPoints_id (h : (1 : ℝ) * 1 - 0 * 0 ≠ 0) :
    ¬ torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
      (Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 0 0 1 h)) := fun hc =>
  absurd ((isGlueingMap_torusTwoPoints_iff 1 0 0 1 h).1 hc).2.2 (by norm_num)

/-- **The marked rays must match**: the reflection `(x, y) ↦ (-x, y)` induces a projective
linear isomorphism which reverses orientation, but it sends `∂/∂x` to `-∂/∂x`, so it is not a
glueing map of the torus with the ray of `∂/∂x` at both marked points. -/
theorem not_isGlueingMap_torusTwoPoints_reflection_fst (h : (-1 : ℝ) * 1 - 0 * 0 ≠ 0) :
    ¬ torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
      (Module.Ray.map (LinearEquiv.ofPlaneMatrix (-1) 0 0 1 h)) := fun hc =>
  absurd ((isGlueingMap_torusTwoPoints_iff (-1) 0 0 1 h).1 hc).1 (by norm_num)

/-- The quarter turn `(x, y) ↦ (-y, x)` does not induce a glueing map of the torus either. -/
theorem not_isGlueingMap_torusTwoPoints_quarterTurn (h : (0 : ℝ) * 0 - -1 * 1 ≠ 0) :
    ¬ torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
      (Module.Ray.map (LinearEquiv.ofPlaneMatrix 0 (-1) 1 0 h)) := fun hc =>
  absurd ((isGlueingMap_torusTwoPoints_iff 0 (-1) 1 0 h).1 hc).1 (lt_irrefl 0)

/-- **A glueing map is a choice**: the ray map of `(x, y) ↦ (x + y, -y)` is a glueing map of the
torus as well, and it differs from the ray map of the reflection `(x, y) ↦ (x, -y)`: the ray of
`∂/∂y` goes to the ray of `(1, -1)` under the first and to the ray of `(0, -1)` under the
second. -/
theorem isGlueingMap_torusTwoPoints_shear (h : (1 : ℝ) * -1 - 1 * 0 ≠ 0)
    (h' : (1 : ℝ) * -1 - 0 * 0 ≠ 0) :
    torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
        (Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 1 0 (-1) h)) ∧
      Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 1 0 (-1) h) ≠
        Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) h') := by
  refine ⟨(isGlueingMap_torusTwoPoints_iff 1 1 0 (-1) h).2 ⟨one_pos, rfl, by norm_num⟩,
    fun heq => ?_⟩
  have hy : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := fun h0 => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
    simp at this
  have h1 := congrArg (fun f => f (rayOfNeZero ℝ _ hy)) heq
  simp only [Module.Ray.map_apply, ray_eq_iff, LinearEquiv.ofPlaneMatrix_apply] at h1
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := h1.exists_pos
    (by
      intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
      simp at this)
    (by
      intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
      simp at this)
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hr
  simp at e0
  exact hr₁.ne' e0

/-- **Not every map of rays**: the constant map to the ray of `∂/∂x` sends the marked ray to the
marked ray but is not a glueing map of the torus, being no bijection. -/
theorem not_isGlueingMap_torusTwoPoints_const :
    ¬ torusTwoPoints.IsGlueingMap torusTwoPointsFirst torusTwoPointsSecond
      (fun _ => rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        single_zero_one_ne_zero) := fun hc => by
  have hinj := (bijective_of_isGlueingMap hc).1
  have h1 := hinj (a₁ := rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    single_zero_one_ne_zero) (a₂ := -rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    single_zero_one_ne_zero) rfl
  exact Module.Ray.ne_neg_self _ h1

end Torus

section Mirror

/-- **The orientations at both points count**: on the disjoint union of the torus and of its
mirror image, with the origin marked on each and the ray of `∂/∂x` at both, the tangent planes
at the two marked points carry opposite orientations of the plane, and the ray map of
`(x, y) ↦ (a x + b y, c x + d y)` is a glueing map exactly when `0 < a`, `c = 0` and `0 < d`. -/
theorem isGlueingMap_torusWithMirror_iff (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    torusWithMirror.IsGlueingMap torusWithMirrorFirst torusWithMirrorSecond
        (Module.Ray.map (LinearEquiv.ofPlaneMatrix a b c d h)) ↔ 0 < a ∧ c = 0 ∧ 0 < d := by
  have hneg : -torusWithMirror.surface.orientation.toFun torusWithMirrorSecond =
      torusWithMirror.surface.orientation.toFun torusWithMirrorFirst :=
    neg_neg (torusWithMirror.surface.orientation.toFun torusWithMirrorFirst)
  constructor
  · rintro ⟨-, A, hA, hAo, hv⟩
    have h1 : Orientation.map _ (LinearEquiv.ofPlaneMatrix a b c d h)
        (torusWithMirror.surface.orientation.toFun torusWithMirrorFirst) =
        torusWithMirror.surface.orientation.toFun torusWithMirrorFirst :=
      ((LinearEquiv.orientationMap_eq_of_rayMap_eq hA _).trans hAo).trans hneg
    have hdet := (LinearEquiv.orientationMap_ofPlaneMatrix_eq_self_iff a b c d h _).1 h1
    obtain ⟨ha, rfl⟩ := (LinearEquiv.rayMap_ofPlaneMatrix_single_zero_iff a b c d h
      single_zero_one_ne_zero).1 hv
    refine ⟨ha, rfl, ?_⟩
    by_contra hd
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 hd)]
  · rintro ⟨ha, rfl, hd⟩
    refine ⟨torusWithMirrorFirst_ne_second, LinearEquiv.ofPlaneMatrix a b 0 d h, fun _ => rfl,
      ((LinearEquiv.orientationMap_ofPlaneMatrix_eq_self_iff a b 0 d h _).2 ?_).trans hneg.symm,
      (LinearEquiv.rayMap_ofPlaneMatrix_single_zero_iff a b 0 d h
        single_zero_one_ne_zero).2 ⟨ha, rfl⟩⟩
    nlinarith [mul_pos ha hd]

/-- Between the torus and its mirror image the ray map of the identity of the plane is a glueing
map, and the ray map of the reflection `(x, y) ↦ (x, -y)` is not: the roles are exchanged with
respect to the torus with two marked points. -/
theorem isGlueingMap_torusWithMirror_id (h : (1 : ℝ) * 1 - 0 * 0 ≠ 0)
    (h' : (1 : ℝ) * -1 - 0 * 0 ≠ 0) :
    torusWithMirror.IsGlueingMap torusWithMirrorFirst torusWithMirrorSecond
        (Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 0 0 1 h)) ∧
      ¬ torusWithMirror.IsGlueingMap torusWithMirrorFirst torusWithMirrorSecond
        (Module.Ray.map (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) h')) :=
  ⟨(isGlueingMap_torusWithMirror_iff 1 0 0 1 h).2 ⟨one_pos, rfl, one_pos⟩, fun hc =>
    absurd ((isGlueingMap_torusWithMirror_iff 1 0 0 (-1) h').1 hc).2.2 (by norm_num)⟩

end Mirror

section Sphere

/-- **The sphere with its two poles marked** has a glueing map: there is a marked surface on the
sphere with two distinct marked points and a glueing map at them. -/
theorem exists_isGlueingMap_sphere :
    ∃ (M : MarkedSurface) (p q : M.points) (c : _),
      M.surface = ClosedOrientedManifold.sphere 2 ∧ M.points.card = 2 ∧ M.IsGlueingMap p q c := by
  have hN : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
  have hS : (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
  have hne : (⟨_, hN⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ ⟨_, hS⟩ := fun h0 => by
    have := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h0
    simp at this
    linarith
  let P : Finset (ClosedOrientedManifold.sphere 2).carrier :=
    Finset.cons ⟨_, hN⟩ {⟨_, hS⟩} (fun h0 => hne (Finset.mem_singleton.1 h0))
  let M : MarkedSurface := ⟨ClosedOrientedManifold.sphere 2, P,
    fun _ => rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) single_zero_one_ne_zero, ⊥,
    (IntegralLagrangianSanity.isIntegralLagrangian_sphere ⊥).1⟩
  have hp : (⟨_, hN⟩ : (ClosedOrientedManifold.sphere 2).carrier) ∈ P := Finset.mem_cons_self _ _
  have hq : (⟨_, hS⟩ : (ClosedOrientedManifold.sphere 2).carrier) ∈ P :=
    Finset.mem_cons.2 (Or.inr (Finset.mem_singleton_self _))
  obtain ⟨c, hc⟩ := exists_isGlueingMap M (p := ⟨_, hp⟩) (q := ⟨_, hq⟩)
    (fun h0 => hne (congrArg Subtype.val h0 :))
  exact ⟨M, ⟨_, hp⟩, ⟨_, hq⟩, c, rfl, rfl, hc⟩

/-- **The example on the sphere**: the sphere is marked at its two poles `(0, 0, 1)` and
`(0, 0, -1)`, with the ray of `∂/∂x` of the stereographic coordinates at the north pole and the
ray of direction `φ` of the stereographic coordinates at the south pole.  The map of rays which
in these coordinates is the ray map of the reflection `(a, b) ↦ (a, -b)` is a glueing map
exactly when the ray at the south pole is the ray of `∂/∂x`. -/
theorem isGlueingMap_sphere_poles_iff (φ : ℝ)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    (SphereTorus.markedPoleSphere φ ∅ r).IsGlueingMap (SphereTorus.northPoint φ ∅ r)
        (SphereTorus.southPoint φ ∅ r) SphereTorus.poleGlueingMap ↔
      MarkedSurface.planeRay φ = MarkedSurface.planeRay 0 :=
  SphereTorus.isGlueingMap_poleGlueingMap_iff φ ∅ r

/-- The map of rays at the poles of the sphere is the ray map of the reflection
`(a, b) ↦ (a, -b)` in the stereographic coordinates: it sends the ray of direction `θ` at the
north pole to the ray of direction `-θ` at the south pole. -/
theorem poleGlueingMap_rayMap_planeRay (θ : ℝ) :
    SphereTorus.poleGlueingMap
        (Module.Ray.map SphereTorus.northFrame (MarkedSurface.planeRay θ)) =
      Module.Ray.map SphereTorus.southFrame (MarkedSurface.planeRay (-θ)) :=
  SphereTorus.poleGlueingMap_planeRay θ

end Sphere

end BordismB.MarkedGlueingMapSanity
