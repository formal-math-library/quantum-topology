/-
Embedded planes of a surface with the topology of the maps and their derivatives.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SurfaceCharts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The tame topology on embedded planes

Families of embeddings of planes in an oriented surface are tame when their tangent maps are
continuous in the parameter. This is the topology induced by the tangent maps. A family is
continuous for it exactly when it is continuous and, read in every embedded plane, has derivative
continuous in the parameter and the point.

## Main definitions

* `FactorizationHomology.Bridge.planeTangent`: the tangent map of an embedded plane.
* `FactorizationHomology.Bridge.TamePlanes`: embedded planes with the tame topology.
* `FactorizationHomology.Bridge.planeRead`: an embedded plane read in another.

## Main results

* `FactorizationHomology.Bridge.TamePlanes.continuous_iff`.
-/

open Set Filter CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Surface.{u} false}

theorem contMDiff_embeddedPlane (f : Surface.plane.{u} false ⟶ M) :
    ContMDiff 𝓘(ℝ, ℂ) M.corners ∞ (embeddedPlane f) :=
  (Surface.Hom.isEmbedding f).2.contMDiff.comp
    ((ModelDisk.contMDiff_ofPlane.{u} ∞).comp (contMDiff_iff_contDiff.2 planePoint.contDiff))

theorem contMDiffOn_embeddedPlaneChart (f : Surface.plane.{u} false ⟶ M) :
    ContMDiffOn M.corners 𝓘(ℝ, ℂ) ∞ (embeddedPlaneChart f) (range (embeddedPlane f)) := by
  rintro _ ⟨z, rfl⟩
  let F : ModelDisk.{u} (Orthant ∅) → M := ⇑(Surface.Hom.toContinuousMap f)
  have hL : IsLocalDiffeomorphAt (orthantCorners ∅) M.corners ∞ F
      (ModelDisk.ofPlane (planePoint z)) :=
    (Surface.Hom.isEmbedding f).2 _
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq
    (f := fun y => planePoint.symm (ModelDisk.toPlane (hL.localInverse y))) ?_ ?_)
  · exact ((contMDiff_iff_contDiff.2 planePoint.symm.contDiff) _).comp _
      (((ModelDisk.contMDiff_toPlane.{u} ∞) _).comp _ hL.localInverse_contMDiffAt)
  · filter_upwards [hL.localInverse.open_source.mem_nhds hL.localInverse_mem_source] with y hy
    have e : embeddedPlane f (planePoint.symm (ModelDisk.toPlane (hL.localInverse y))) = y := by
      rw [embeddedPlane, LinearIsometryEquiv.apply_symm_apply]
      exact (congrArg (fun x => Surface.Hom.toContinuousMap f x)
        (ModelDisk.ofPlane_toPlane _)).trans (hL.localInverse_right_inv hy)
    exact (congrArg (embeddedPlaneChart f) e).symm.trans (embeddedPlaneChart_apply f _)

/-- The tangent map of an embedded plane. -/
def planeTangent (f : Surface.plane.{u} false ⟶ M) : C(ℂ × ℂ, TangentBundle M.corners M) where
  toFun q := tangentMap 𝓘(ℝ, ℂ) M.corners (embeddedPlane f) ⟨q.1, q.2⟩
  continuous_toFun :=
    ((contMDiff_embeddedPlane f).continuous_tangentMap (by simp)).comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous

/-- An embedded plane `f` read in an embedded plane `χ`. -/
def planeRead (χ f : Surface.plane.{u} false ⟶ M) : ℂ → ℂ :=
  embeddedPlaneChart χ ∘ embeddedPlane f

theorem embeddedPlane_planeRead {χ f : Surface.plane.{u} false ⟶ M} {v : ℂ}
    (hv : embeddedPlane f v ∈ range (embeddedPlane χ)) :
    embeddedPlane χ (planeRead χ f v) = embeddedPlane f v :=
  (embeddedPlaneChart χ).left_inv ((embeddedPlaneChart_source χ).symm ▸ hv)

theorem isOpen_preimage_range (χ f : Surface.plane.{u} false ⟶ M) :
    IsOpen (embeddedPlane f ⁻¹' range (embeddedPlane χ)) :=
  (isOpenEmbedding_embeddedPlane χ).isOpen_range.preimage
    (isOpenEmbedding_embeddedPlane f).continuous

theorem mdifferentiableAt_planeRead {χ f : Surface.plane.{u} false ⟶ M} {v : ℂ}
    (hv : embeddedPlane f v ∈ range (embeddedPlane χ)) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (planeRead χ f) v :=
  (((contMDiffOn_embeddedPlaneChart χ).contMDiffAt
    ((isOpenEmbedding_embeddedPlane χ).isOpen_range.mem_nhds hv)).mdifferentiableAt (by simp)).comp
      v ((contMDiff_embeddedPlane f v).mdifferentiableAt (by simp))

theorem tangentBundle_mk_eq {x y : M} (h : x = y) {a b : EuclideanSpace ℝ (Fin 2)} (h' : a = b) :
    (⟨x, a⟩ : TangentBundle M.corners M) = ⟨y, b⟩ := by
  subst h h'
  rfl

/-- The tangent map through the coordinates of another embedded plane. -/
theorem planeTangent_eq {χ f : Surface.plane.{u} false ⟶ M} {v : ℂ}
    (hv : embeddedPlane f v ∈ range (embeddedPlane χ)) (w : ℂ) :
    planeTangent f (v, w) =
      planeTangent χ (planeRead χ f v, fderiv ℝ (planeRead χ f) v w) := by
  have e : embeddedPlane χ ∘ planeRead χ f =ᶠ[𝓝 v] embeddedPlane f :=
    eventually_of_mem ((isOpen_preimage_range χ f).mem_nhds hv) fun y hy =>
      embeddedPlane_planeRead hy
  have h : mfderiv 𝓘(ℝ, ℂ) M.corners (embeddedPlane f) v =
      (mfderiv 𝓘(ℝ, ℂ) M.corners (embeddedPlane χ) (planeRead χ f v)).comp
        (fderiv ℝ (planeRead χ f) v) :=
    e.symm.mfderiv_eq.trans ((mfderiv_comp v
      ((contMDiff_embeddedPlane χ _).mdifferentiableAt (by simp))
      (mdifferentiableAt_planeRead hv)).trans
        (congrArg (fun L => (mfderiv 𝓘(ℝ, ℂ) M.corners (embeddedPlane χ) (planeRead χ f v)).comp L)
          mfderiv_eq_fderiv))
  exact tangentBundle_mk_eq (embeddedPlane_planeRead hv).symm (congrArg (fun L => L w) h)

/-- The coordinates of a tangent vector at a point of an embedded plane. -/
def tangentCoords (χ : Surface.plane.{u} false ⟶ M) (p : TangentBundle M.corners M) : ℂ × ℂ :=
  tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)
    (tangentMapWithin M.corners 𝓘(ℝ, ℂ) (embeddedPlaneChart χ) (range (embeddedPlane χ)) p)

theorem continuousOn_tangentCoords (χ : Surface.plane.{u} false ⟶ M) :
    ContinuousOn (tangentCoords χ) (Bundle.TotalSpace.proj ⁻¹' range (embeddedPlane χ)) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous.comp_continuousOn
    ((contMDiffOn_embeddedPlaneChart χ).continuousOn_tangentMapWithin (by simp)
      (isOpenEmbedding_embeddedPlane χ).isOpen_range.uniqueMDiffOn)

theorem tangentCoords_planeTangent (χ : Surface.plane.{u} false ⟶ M) (z w : ℂ) :
    tangentCoords χ (planeTangent χ (z, w)) = (z, w) := by
  have hU : IsOpen (range (embeddedPlane χ)) := (isOpenEmbedding_embeddedPlane χ).isOpen_range
  have e : embeddedPlaneChart χ ∘ embeddedPlane χ = id := funext (embeddedPlaneChart_apply χ)
  have hc : MDifferentiableAt M.corners 𝓘(ℝ, ℂ) (embeddedPlaneChart χ) (embeddedPlane χ z) :=
    ((contMDiffOn_embeddedPlaneChart χ).contMDiffAt (hU.mem_nhds ⟨z, rfl⟩)).mdifferentiableAt
      (by simp)
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℂ)) (⟨z, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) hc
    ((contMDiff_embeddedPlane χ z).mdifferentiableAt (by simp))
  rw [e, tangentMap_id] at h
  rw [tangentCoords, show planeTangent χ (z, w) =
      tangentMap 𝓘(ℝ, ℂ) M.corners (embeddedPlane χ) ⟨z, w⟩ from rfl,
    tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ ⟨z, rfl⟩) hc, ← h]
  rfl

variable (M) in
/-- Embedded planes, to be given the tame topology. -/
@[ext]
structure TamePlanes (r : ℕ) : Type u where
  /-- The embedded planes. -/
  planes : PlanesInto M r

namespace TamePlanes

variable {r : ℕ} {T : Type*} [TopologicalSpace T]

instance : TopologicalSpace (TamePlanes M r) :=
  .induced (fun g => (g.planes, fun i => planeTangent (g.planes.1 i))) inferInstance

theorem continuous_data :
    Continuous fun g : TamePlanes M r => (g.planes, fun i => planeTangent (g.planes.1 i)) :=
  continuous_induced_dom

theorem continuous_planes : Continuous (TamePlanes.planes : TamePlanes M r → PlanesInto M r) :=
  continuous_fst.comp continuous_data

theorem continuous_planeTangent (i : Fin r) :
    Continuous fun g : TamePlanes M r => planeTangent (g.planes.1 i) :=
  (continuous_apply i).comp (continuous_snd.comp continuous_data)

theorem continuous_embeddedPlane {g : T → PlanesInto M r} (hg : Continuous g) (i : Fin r) :
    Continuous fun q : T × ℂ => embeddedPlane ((g q.1).1 i) q.2 := by
  have : LocallyCompactSpace (ModelDisk.{u} (Orthant (∅ : Finset (Fin 2)))) :=
    ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans
      planeHomeomorph.symm).isOpenEmbedding.locallyCompactSpace
  have h : Continuous fun q : T × ℂ => Surface.Hom.toContinuousMap ((g q.1).1 i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp (hg.comp continuous_fst)))
  exact continuous_eval.comp (h.prodMk
    (ModelDisk.continuous_ofPlane.comp (planePoint.continuous.comp continuous_snd)))

theorem continuousOn_planeRead {g : T → PlanesInto M r} (hg : Continuous g)
    (χ : Surface.plane.{u} false ⟶ M) (i : Fin r) :
    ContinuousOn (fun q : T × ℂ => planeRead χ ((g q.1).1 i) q.2)
      {q | embeddedPlane ((g q.1).1 i) q.2 ∈ range (embeddedPlane χ)} :=
  (embeddedPlaneChart χ).continuousOn.comp (continuous_embeddedPlane hg i).continuousOn
    fun _ hq => (embeddedPlaneChart_source χ).symm ▸ hq

theorem continuous_uncurry_planeTangent {F : T → TamePlanes M r} (hF : Continuous F)
    (i : Fin r) : Continuous fun q : T × ℂ × ℂ => planeTangent ((F q.1).planes.1 i) q.2 :=
  continuous_eval.comp (((continuous_planeTangent i).comp (hF.comp continuous_fst)).prodMk
    continuous_snd)

/-- In the coordinates of embedded planes a tame family has continuous derivative. -/
theorem continuousOn_fderiv_planeRead {F : T → TamePlanes M r} (hF : Continuous F)
    (χ : Surface.plane.{u} false ⟶ M) (i : Fin r) :
    ContinuousOn (fun q : T × ℂ => fderiv ℝ (planeRead χ ((F q.1).planes.1 i)) q.2)
      {q | embeddedPlane ((F q.1).planes.1 i) q.2 ∈ range (embeddedPlane χ)} := by
  refine continuousOn_clm_apply.2 fun w => ?_
  refine (((continuousOn_tangentCoords χ).comp
    ((continuous_uncurry_planeTangent hF i).comp
      (f := fun q : T × ℂ => (q.1, q.2, w)) (by fun_prop)).continuousOn
    (fun q hq => hq)).snd).congr fun q hq => ?_
  simp only [Function.comp_apply, planeTangent_eq hq w, tangentCoords_planeTangent]

variable [BoundarylessManifold M.corners M]

/-- A family is continuous for the tame topology when it is continuous and has continuous
derivative in the coordinates of all embedded planes. -/
theorem continuous_iff {F : T → TamePlanes M r} :
    Continuous F ↔ (Continuous fun t => (F t).planes) ∧
      ∀ (χ : Surface.plane.{u} false ⟶ M) (i : Fin r),
        ContinuousOn (fun q : T × ℂ => fderiv ℝ (planeRead χ ((F q.1).planes.1 i)) q.2)
          {q | embeddedPlane ((F q.1).planes.1 i) q.2 ∈ range (embeddedPlane χ)} := by
  refine ⟨fun hF => ⟨continuous_planes.comp hF, continuousOn_fderiv_planeRead hF⟩,
    fun ⟨h₀, h₁⟩ => continuous_induced_rng.2 (h₀.prodMk (continuous_pi fun i => ?_))⟩
  refine ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_iff_continuousAt.2 fun ⟨t, v, w⟩ => ?_)
  obtain ⟨χ, z, hz⟩ := exists_embeddedPlane_eq M (embeddedPlane ((F t).planes.1 i) v)
  let U : Set (T × ℂ) := {q | embeddedPlane ((F q.1).planes.1 i) q.2 ∈ range (embeddedPlane χ)}
  let φ : T × ℂ × ℂ → T × ℂ := fun q => (q.1, q.2.1)
  have hU : IsOpen (φ ⁻¹' U) := ((isOpenEmbedding_embeddedPlane χ).isOpen_range.preimage
    (continuous_embeddedPlane h₀ i)).preimage (by fun_prop)
  have h : ContinuousOn (fun q : T × ℂ × ℂ => planeTangent χ
      (planeRead χ ((F q.1).planes.1 i) q.2.1,
        fderiv ℝ (planeRead χ ((F q.1).planes.1 i)) q.2.1 q.2.2)) (φ ⁻¹' U) :=
    (planeTangent χ).continuous.comp_continuousOn
      (((continuousOn_planeRead h₀ χ i).comp (f := φ) (by fun_prop) fun _ hq => hq).prodMk
        (((h₁ χ i).comp (f := φ) (by fun_prop) fun _ hq => hq).clm_apply
          (continuous_snd.snd).continuousOn))
  refine ((h.continuousAt (hU.mem_nhds ⟨z, hz⟩)).congr
    (eventually_of_mem (hU.mem_nhds ⟨z, hz⟩) fun q hq => ?_))
  exact (planeTangent_eq hq q.2.2).symm

end TamePlanes

end FactorizationHomology.Bridge

end
