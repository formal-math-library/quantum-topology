/-
The sphere marked at its two poles and the torus: the marked surfaces and maps of the glueing.
-/
import Canon.Bordism.MarkedGlueingMap
import Canon.Lemmas.Bordism.SphereTorus.Poles
import Canon.Lemmas.Bordism.SphereTorus.Collapse
import Canon.Lemmas.Bordism.SphereTorus.Cohomology
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Canon.Lemmas.Bordism.Pinch
import Canon.Lemmas.Bordism.MarkedTorus
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.LinearAlgebra.PlaneMatrixEquiv
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The sphere glued at its two poles is the torus: marked surfaces and maps

The sphere `S²` with its two poles marked is glued at the poles to the torus `ℝ² / ℤ²`: the
torus, with the collapse of the circle `t = 0` onto the north pole, carries the data of this
glueing.  This file has the marked surfaces and all the facts on the maps; the notions of
glueing are applied to them in the tests of `Canon.Bordism.MarkedGlueing`.

* `BordismB.SphereTorus.markedPoleSphere φ X r`: the sphere marked at its two poles and at the
  points of `X`; the ray at the south pole has direction `φ` in the stereographic coordinates.
* `BordismB.SphereTorus.poleGlueingMap`: the map of rays at the poles which is the reflection
  in the stereographic coordinates; it is a glueing map exactly when `φ` is a multiple of `2π`.
* `BordismB.SphereTorus.markedTorusWith Y r'`: the torus marked at the points of `Y`, with the
  Lagrangian subgroup spanned by the first winding class.
* `BordismB.SphereTorus.seam`, `BordismB.SphereTorus.collapse`: the seam and the collapse.
* `BordismB.SphereTorus.map_comap_pinch_eq_span`: the induced Lagrangian subgroup is spanned
  by the first winding class.
-/

open scoped Manifold ContDiff
open Manifold AlgebraicTopology

noncomputable section

namespace BordismB.SphereTorus

open MarkedSurface

/-- The two poles are different points. -/
theorem north_ne_south : north ≠ south := fun h => by
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (x : EuclideanSpace ℝ (Fin 3)) 2) h
  simp [north, south] at h2
  linarith

/-- The differential at the origin of the coordinates at the north pole, a linear isomorphism
of the plane onto the tangent plane at the north pole. -/
def northFrame : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Classical.choose preservesAt_northChart_zero

/-- The differential at the origin of the coordinates at the south pole, a linear isomorphism
of the plane onto the tangent plane at the south pole. -/
def southFrame : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Classical.choose preservesAt_southChart_zero

/-- The frame at the north pole is the differential of the coordinates. -/
theorem northFrame_apply (v : EuclideanSpace ℝ (Fin 2)) :
    northFrame v = mfderiv (𝓡 2) (𝓡 2) northChart 0 v :=
  (Classical.choose_spec preservesAt_northChart_zero).1 v

/-- The frame at the south pole is the differential of the coordinates. -/
theorem southFrame_apply (v : EuclideanSpace ℝ (Fin 2)) :
    southFrame v = mfderiv (𝓡 2) (𝓡 2) southChart 0 v :=
  (Classical.choose_spec preservesAt_southChart_zero).1 v

/-- The frame at the north pole carries the standard orientation of the plane to the
orientation of the sphere at the north pole. -/
theorem map_northFrame :
    Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) northFrame
      ((Orientation.euclidean 2).toFun 0) = (sphereOrientation 2).toFun north := by
  have h := ((Orientation.reindex_finCongr_self rfl _).symm.trans
    (Classical.choose_spec preservesAt_northChart_zero).2 :
      Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) northFrame
        ((Orientation.euclidean 2).toFun 0) = (sphereOrientation 2).toFun (northChart 0))
  rw [northChart_zero] at h
  exact h

/-- The frame at the south pole carries the standard orientation of the plane to the
orientation of the sphere at the south pole. -/
theorem map_southFrame :
    Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) southFrame
      ((Orientation.euclidean 2).toFun 0) = (sphereOrientation 2).toFun south := by
  have h := ((Orientation.reindex_finCongr_self rfl _).symm.trans
    (Classical.choose_spec preservesAt_southChart_zero).2 :
      Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) southFrame
        ((Orientation.euclidean 2).toFun 0) = (sphereOrientation 2).toFun (southChart 0))
  rw [southChart_zero] at h
  exact h

/-- The set of the two poles. -/
def poles : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Finset.cons north {south} (fun h => north_ne_south (Finset.mem_singleton.1 h))

/-- The points of the set of poles are the two poles. -/
theorem mem_poles {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ poles ↔ x = north ∨ x = south := by
  simp [poles]

/-- **The sphere marked at its two poles** and at the points of a finite set `X`: the sphere
`S²` with its standard orientation and the zero Lagrangian subgroup.  The ray at the north pole
is the first coordinate direction of the stereographic coordinates, the ray at the south pole
has the direction `φ` in the stereographic coordinates, and the ray at another marked point `x`
is `r x`. -/
def markedPoleSphere (φ : ℝ) (X : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : MarkedSurface where
  surface := ClosedOrientedManifold.sphere 2
  points := (poles ∪ X : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  ray x :=
    if (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from x.1) = north then
      Module.Ray.map northFrame (planeRay 0)
    else if (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from x.1) = south then
      Module.Ray.map southFrame (planeRay φ)
    else r x.1
  lagrangian := ⊥
  isIntegralLagrangian := ClosedOrientedManifold.isIntegralLagrangian_sphere ⊥

variable (φ : ℝ) (X : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- The marked points of the marked sphere are the two poles and the points of `X`. -/
theorem mem_points_markedPoleSphere {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ (markedPoleSphere φ X r).points ↔ x ∈ poles ∨ x ∈ X :=
  Finset.mem_union

/-- The north pole, as a marked point of the marked sphere. -/
def northPoint : (markedPoleSphere φ X r).points :=
  ⟨north, (mem_points_markedPoleSphere φ X r).2 (Or.inl (mem_poles.2 (Or.inl rfl)))⟩

/-- The south pole, as a marked point of the marked sphere. -/
def southPoint : (markedPoleSphere φ X r).points :=
  ⟨south, (mem_points_markedPoleSphere φ X r).2 (Or.inl (mem_poles.2 (Or.inr rfl)))⟩

/-- The ray of the marked sphere at the north pole. -/
theorem ray_northPoint :
    (markedPoleSphere φ X r).ray (northPoint φ X r) = Module.Ray.map northFrame (planeRay 0) := by
  exact if_pos rfl

/-- The ray of the marked sphere at the south pole. -/
theorem ray_southPoint :
    (markedPoleSphere φ X r).ray (southPoint φ X r) = Module.Ray.map southFrame (planeRay φ) := by
  exact (if_neg fun h => north_ne_south (Eq.symm h)).trans (if_pos rfl)

/-- The ray of the marked sphere at a marked point other than the poles. -/
theorem ray_markedPoleSphere_of_notMem_poles (x : (markedPoleSphere φ X r).points)
    (hx : x.1 ∉ poles) :
    (markedPoleSphere φ X r).ray x = r x.1 := by
  exact (if_neg fun h => hx (mem_poles.2 (Or.inl h))).trans
    (if_neg fun h => hx (mem_poles.2 (Or.inr h)))

/-- The reflection `(a, b) ↦ (a, -b)` of the plane. -/
def planeReflection : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofPlaneMatrix 1 0 0 (-1) (by norm_num)

/-- The values of the reflection. -/
theorem planeReflection_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeReflection v = !₂[v 0, -v 1] := by
  rw [planeReflection, LinearEquiv.ofPlaneMatrix_apply]
  simp

/-- The linear isomorphism from the tangent plane at the north pole to the tangent plane at the
south pole which is the reflection in the stereographic coordinates. -/
def poleEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (northFrame.symm.trans planeReflection).trans southFrame

/-- **The glueing map at the poles**: the map from the rays at the north pole to the rays at
the south pole which is the reflection `θ ↦ -θ` of directions in the stereographic
coordinates. -/
def poleGlueingMap :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) → Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  Module.Ray.map poleEquiv

/-- The glueing map at the poles is the reflection of directions. -/
theorem poleGlueingMap_planeRay (θ : ℝ) :
    poleGlueingMap (Module.Ray.map northFrame (planeRay θ)) =
      Module.Ray.map southFrame (planeRay (-θ)) := by
  obtain ⟨v, hv, hθ⟩ : ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
      planeRay θ = rayOfNeZero ℝ v hv := ⟨_, _, rfl⟩
  have h1 := rayMap_planeRay_of_reflection planeReflection planeReflection_apply θ
  rw [← h1, hθ]
  simp only [poleGlueingMap, poleEquiv, Module.Ray.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- The map at the poles reverses the orientation of the sphere. -/
theorem map_poleEquiv :
    Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) poleEquiv
      ((sphereOrientation 2).toFun north) = -(sphereOrientation 2).toFun south := by
  have hmap : ∀ (A B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
      Orientation.map _ (A.trans B) o = Orientation.map _ B (Orientation.map _ A o) := by
    intro A B o
    have h := Orientation.PreservesAt.reindex_map_trans A B rfl rfl rfl o
    simpa only [Orientation.reindex_finCongr_self] using h
  have h1 : northFrame.trans poleEquiv = planeReflection.trans southFrame := by
    ext v : 1
    simp [poleEquiv]
  let e : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Orientation.euclidean 2).toFun 0
  let oN : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (sphereOrientation 2).toFun north
  let oS : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (sphereOrientation 2).toFun south
  have hN : Orientation.map _ northFrame e = oN := map_northFrame
  have hS : Orientation.map _ southFrame e = oS := map_southFrame
  have h2 : Orientation.map _ planeReflection e = -e :=
    (LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff 1 0 0 (-1) (by norm_num) e).2
      (by norm_num)
  have h3 : Orientation.map _ poleEquiv oN = -oS := by
    rw [← hN, ← hmap, h1, hmap, h2, Orientation.map_neg, hS]
  exact h3

/-- The map at the poles is a glueing map for the marked sphere exactly when the ray at the
south pole is the first coordinate direction of the stereographic coordinates. -/
theorem isGlueingMap_poleGlueingMap_iff :
    (markedPoleSphere φ X r).IsGlueingMap (northPoint φ X r) (southPoint φ X r) poleGlueingMap ↔
      planeRay φ = planeRay 0 := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    rw [ray_northPoint, ray_southPoint, poleGlueingMap_planeRay, neg_zero] at h
    exact ((Module.Ray.map southFrame).injective h).symm
  · intro h
    refine ⟨fun h' => north_ne_south (congrArg Subtype.val h'), poleEquiv, fun _ => rfl,
      map_poleEquiv, ?_⟩
    rw [ray_northPoint, ray_southPoint, poleGlueingMap_planeRay, neg_zero, h]

/-- The torus marked at the points of a finite set `Y`, with the ray `r' y` at the marked point
`y` and a Lagrangian subgroup `L`. -/
def markedTorusOf (Y : Finset (FlatTorus 2))
    (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    {L : Submodule ℤ (singularCohomologyB ℤ (FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) : MarkedSurface :=
  ⟨flatTorus, Y, fun y => r' y.1, L, hL⟩

/-- The torus marked at the points of a finite set `Y`, with the ray `r' y` at the marked point
`y` and the Lagrangian subgroup spanned by the first winding class. -/
def markedTorusWith (Y : Finset (FlatTorus 2))
    (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : MarkedSurface :=
  markedTorusOf Y r' isIntegralLagrangian_flatTorus_span_windingClassOne

/-- The seam of the torus: the ray at the north pole of direction `θ`, read in the stereographic
coordinates, goes to the point of the circle `t = 0` with `s = θ / 2π`. -/
def seam (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : FlatTorus 2 :=
  polarTorus (0, Classical.choose (exists_planeRay_eq (Module.Ray.map northFrame.symm u)))

/-- The seam in terms of directions. -/
theorem seam_rayMap_planeRay (θ : ℝ) :
    seam (Module.Ray.map northFrame (planeRay θ)) = polarTorus (0, θ) := by
  have h := Classical.choose_spec
    (exists_planeRay_eq (Module.Ray.map northFrame.symm (Module.Ray.map northFrame (planeRay θ))))
  have h2 : Module.Ray.map northFrame.symm (Module.Ray.map northFrame (planeRay θ)) =
      planeRay θ := (Module.Ray.map northFrame).symm_apply_apply _
  exact (polarTorus_zero_eq_iff _ _).2 ((planeRay_eq_iff _ _).1 (h.trans h2))

/-- Different rays give different points of the seam. -/
theorem injective_seam : Function.Injective seam := by
  intro u u' h
  have h1 := (planeRay_eq_iff _ _).2 ((polarTorus_zero_eq_iff _ _).1 h)
  rw [Classical.choose_spec (exists_planeRay_eq (Module.Ray.map northFrame.symm u)),
    Classical.choose_spec (exists_planeRay_eq (Module.Ray.map northFrame.symm u'))] at h1
  exact (Module.Ray.map northFrame.symm).injective h1

/-- The seam is the circle `t = 0`. -/
theorem range_seam : Set.range seam = {y | FlatTorus.lift y 0 = 0} := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact (lift_fst_eq_zero_iff _).2 ⟨_, rfl⟩
  · intro hy
    obtain ⟨θ, rfl⟩ := (lift_fst_eq_zero_iff y).1 hy
    exact ⟨_, seam_rayMap_planeRay θ⟩

/-- The collapse sends the seam to the north pole. -/
theorem collapse_seam (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    collapse (seam u) = north :=
  collapse_of_lift_fst_eq_zero ((lift_fst_eq_zero_iff _).2 ⟨_, rfl⟩)

/-- The collapse is a bijection from the complement of the seam onto the complement of the
poles. -/
theorem bijOn_collapse_compl_range_seam :
    Set.BijOn collapse (Set.range seam)ᶜ {north, south}ᶜ := by
  rw [range_seam]
  exact bijOn_collapse

/-- The collapse is smooth off the seam. -/
theorem contMDiffOn_collapse_compl_range_seam :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ collapse (Set.range seam)ᶜ := by
  rw [range_seam]
  exact contMDiffOn_collapse

/-- The collapse preserves orientation off the seam. -/
theorem preservesAt_collapse_of_notMem_range_seam {y : FlatTorus 2} (hy : y ∉ Set.range seam) :
    (FlatTorus.orientation 2).PreservesAt (sphereOrientation 2) collapse y := by
  rw [range_seam] at hy
  exact preservesAt_collapse hy

/-- No point off the seam is sent to a pole. -/
theorem collapse_notMem_poles {y : FlatTorus 2} (hy : y ∉ Set.range seam) :
    collapse y ∉ poles := fun h =>
  bijOn_collapse_compl_range_seam.mapsTo hy (by simpa using mem_poles.1 h)

/-- The point `(1/2, 0)` of the torus; the collapse sends it to the point `(1, 0, 0)` of the
equator of the sphere. -/
def midPoint : FlatTorus 2 := FlatTorus.proj !₂[1 / 2, 0]

/-- The point `(1/2, 0)` of the torus is not on the seam. -/
theorem midPoint_notMem_range_seam : midPoint ∉ Set.range seam := by
  rw [range_seam]
  intro h
  obtain ⟨θ, hθ⟩ := (lift_fst_eq_zero_iff _).1 h
  rw [polarTorus, midPoint, FlatTorus.proj_eq_proj_iff] at hθ
  obtain ⟨n, hn⟩ := hθ 0
  simp at hn
  have h2 : (1 : ℝ) = 2 * n := by linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- Off the seam, the differential of the collapse is a linear isomorphism. -/
theorem exists_equiv_mfderiv_collapse {y : FlatTorus 2} (hy : y ∉ Set.range seam) :
    ∃ D : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) collapse y v :=
  let ⟨D, hD, _⟩ := preservesAt_collapse_of_notMem_range_seam hy
  ⟨D, hD⟩

/-- The differential of the collapse at a point off the seam, as a linear isomorphism; the
identity at the points of the seam. -/
def collapseFrame (y : FlatTorus 2) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  open Classical in
  if hy : y ∉ Set.range seam then Classical.choose (exists_equiv_mfderiv_collapse hy)
  else LinearEquiv.refl ℝ _

/-- Off the seam, the frame of the collapse is its differential. -/
theorem collapseFrame_apply {y : FlatTorus 2} (hy : y ∉ Set.range seam)
    (v : EuclideanSpace ℝ (Fin 2)) :
    collapseFrame y v = mfderiv (𝓡 2) (𝓡 2) collapse y v := by
  classical
  rw [collapseFrame, dif_pos hy]
  exact Classical.choose_spec (exists_equiv_mfderiv_collapse hy) v

/-- The collapse followed by a continuous map which identifies the two poles is continuous. -/
theorem continuous_pinchMap_collapse :
    Continuous fun y => pinchMap north south (collapse y) :=
  continuous_comp_collapse (map_continuous (pinchMap north south))
    (pinchMap_left_eq_right north south)

/-- Polar coordinates across the seam: the stereographic coordinates at the two poles, in
which the map at the poles is the reflection, and the coordinates `(r, θ)` of the torus. -/
theorem exists_polar_collapse :
    ∃ (P Q : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (A B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ψ : ℝ × ℝ → FlatTorus 2) (ε : ℝ), 0 < ε ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ P ∧ P 0 = north ∧ (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ Q ∧ Q 0 = south ∧ (∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v) ∧
    (∀ θ, poleGlueingMap (Module.Ray.map A (planeRay θ)) = Module.Ray.map B (planeRay (-θ))) ∧
    (∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)) ∧
    (∀ θ, Ψ (0, θ) = seam (Module.Ray.map A (planeRay θ))) ∧
    (∀ r θ, 0 < r → r < ε → collapse (Ψ (r, θ)) = P (polar r θ)) ∧
    ∀ r θ, -ε < r → r < 0 → collapse (Ψ (r, θ)) = Q (polar (-r) (-θ)) :=
  ⟨northChart, southChart, northFrame, southFrame, polarTorus, 1, one_pos,
    contMDiff_northChart, northChart_zero, northFrame_apply, contMDiff_southChart,
    southChart_zero, southFrame_apply, poleGlueingMap_planeRay,
    fun θ => isLocalDiffeomorphAt_polarTorus (0, θ), fun θ => (seam_rayMap_planeRay θ).symm,
    fun r θ hr _ => (collapse_polarTorus_of_pos hr θ).trans (northChart_polar r θ).symm,
    fun r θ _ hr => (collapse_polarTorus_of_neg hr θ).trans (southChart_polar (-r) θ).symm⟩

/-- The map of the sphere to the torus which sends a point of height `z` to the point with
`t = arccos z / π` and `s = 0`. -/
def heightMap (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : FlatTorus 2 :=
  FlatTorus.proj !₂[Real.arccos ((x : EuclideanSpace ℝ (Fin 3)) 2) / Real.pi, 0]

/-- The height map is continuous. -/
theorem continuous_heightMap : Continuous heightMap := by
  refine FlatTorus.continuous_proj.comp ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (Real.continuous_arccos.comp ((continuous_apply (2 : Fin 3)).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))).div_const _
  · exact continuous_const

/-- The height map takes the same value at the two poles. -/
theorem heightMap_north_eq_south : heightMap north = heightMap south := by
  rw [heightMap, heightMap, FlatTorus.proj_eq_proj_iff]
  intro i
  fin_cases i
  · refine ⟨1, ?_⟩
    simp [north, south, Real.pi_ne_zero]
  · exact ⟨0, by simp⟩

/-- The height map after the collapse is the projection `(t, s) ↦ (t, 0)` of the torus. -/
theorem heightMap_collapse_proj (z : EuclideanSpace ℝ (Fin 2)) :
    heightMap (collapse (FlatTorus.proj z)) = FlatTorus.proj !₂[z 0, 0] := by
  rw [collapse_proj, heightMap, FlatTorus.proj_eq_proj_iff]
  intro i
  fin_cases i
  · refine ⟨⌊z 0⌋, ?_⟩
    have h0 : 0 ≤ Real.pi * Int.fract (z 0) := mul_nonneg Real.pi_pos.le (Int.fract_nonneg _)
    have h1 : Real.pi * Int.fract (z 0) ≤ Real.pi :=
      mul_le_of_le_one_right Real.pi_pos.le (Int.fract_lt_one _).le
    have h2 : Real.arccos (Real.cos (Real.pi * Int.fract (z 0))) = Real.pi * Int.fract (z 0) :=
      Real.arccos_cos h0 h1
    have h3 : Real.arccos (Real.cos (Real.pi * Int.fract (z 0))) / Real.pi = Int.fract (z 0) := by
      rw [h2]
      field_simp
    simp only [sphPt]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h3 ⊢
    rw [h3]
    exact Int.self_sub_fract (z 0)
  · exact ⟨0, by simp⟩

/-- The retraction of the sphere with its poles identified onto a circle of the torus: the
height map, which is defined on the quotient. -/
def pinchRetract : C(Pinch north south, FlatTorus 2) where
  toFun := Quotient.lift heightMap (by
    rintro x y (h | h | h)
    · rw [h]
    · rw [h.1, h.2]
      exact heightMap_north_eq_south
    · rw [h.1, h.2]
      exact heightMap_north_eq_south.symm)
  continuous_toFun := continuous_heightMap.quotient_lift _

/-- **The induced Lagrangian subgroup of the torus**: the classes of the torus pulled back,
along the collapse, from the classes of the sphere with its poles identified whose restriction
to the sphere lies in a given subgroup, are the multiples of the first winding class, the
class with period one across the seam and period zero along it. -/
theorem map_comap_pinch_eq_span (g : C(FlatTorus 2, Pinch north south))
    (hg : ∀ y, g y = pinchMap north south (collapse y))
    (L : Submodule ℤ (singularCohomologyB ℤ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 1)) :
    Submodule.map (singularCohomologyB.map ℤ ℤ 1 g)
        (Submodule.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap north south)) L) =
      Submodule.span ℤ {FlatTorus.windingClassOne ℤ} := by
  have : Subsingleton (singularCohomologyB ℤ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have h1 : Submodule.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap north south)) L = ⊤ :=
    eq_top_iff.2 fun b _ => by
      rw [Submodule.mem_comap, Subsingleton.elim (singularCohomologyB.map ℤ ℤ 1 _ b) 0]
      exact Submodule.zero_mem _
  rw [h1, Submodule.map_top]
  refine range_map_eq_span_windingClassOne g pinchRetract (fun s => ?_) fun z => ?_
  · rw [hg, hg, collapse_proj, collapse_proj, sphPt_of_fst_eq_zero (by simp),
      sphPt_of_fst_eq_zero (by simp)]
  · rw [hg]
    exact heightMap_collapse_proj z

end BordismB.SphereTorus
