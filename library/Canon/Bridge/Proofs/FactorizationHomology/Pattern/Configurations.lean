/-
Configurations of round discs as embeddings of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Embeddings
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations

/-!
# Configurations of round discs as embeddings of planes

Under the radial identification of the disc with the plane a configuration of smaller round discs
is an embedding of planes in planes, continuous along a motion, and precomposing embedded planes
with it agrees on the nose with precomposing their discs with the configuration.

## Main definitions

* `FactorizationHomology.Bridge.spreadConfig`: the embedding of planes of a configuration.
* `FactorizationHomology.Bridge.PlanesInto.precomp`: embedded planes after planes embedded in
  them.

## Main results

* `FactorizationHomology.Bridge.precomp_planesDiscs`: the compatibility.
-/

open Set CategoryTheory Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

/-- The affine map `z ↦ a + w z` of the disc, read on the plane. -/
def spreadMap (a w : ℂ) (v : ℂ) : ℂ :=
  OpenPartialHomeomorph.univUnitBall.symm (a + w * squeeze 1 v)

theorem norm_affine_squeeze_lt {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) (v : ℂ) :
    ‖a + w * squeeze 1 v‖ < 1 := by
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  nlinarith [norm_squeeze_one_lt v, norm_pos_iff.2 hw]

theorem squeeze_spreadMap {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) (v : ℂ) :
    squeeze 1 (spreadMap a w v) = a + w * squeeze 1 v := by
  rw [congrFun squeeze_one_eq (spreadMap a w v)]
  exact (OpenPartialHomeomorph.univUnitBall (E := ℂ)).right_inv
    (mem_ball_zero_iff.2 (norm_affine_squeeze_lt hw h v))

theorem isPlaneEmbedding_spreadMap {a w : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) :
    IsPlaneEmbedding (spreadMap a w) := by
  have hA : IsPlaneEmbedding fun v => a + w * squeeze 1 v :=
    (((isPlaneEmbedding_mul hw).comp isPlaneEmbedding_squeeze_one)).const_add a
  have hmem : ∀ v, a + w * squeeze 1 v ∈ Metric.ball (0 : ℂ) 1 := fun v =>
    mem_ball_zero_iff.2 (norm_affine_squeeze_lt hw h v)
  have hs : ContDiff ℝ ∞ (spreadMap a w) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp_contDiff hA.contDiff hmem
  refine ⟨hs, fun v v' e => hA.injective ?_, fun v => ?_⟩
  · rw [← squeeze_spreadMap hw h v, ← squeeze_spreadMap hw h v', e]
  · have e : squeeze 1 ∘ spreadMap a w = fun v => a + w * squeeze 1 v :=
      funext (squeeze_spreadMap hw h)
    have h1 := hA.det_pos v
    rw [← e, fderiv_comp v (isPlaneEmbedding_squeeze_one.differentiable _)
      (hs.differentiable (by simp) _)] at h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
    exact pos_of_mul_pos_right h1 (isPlaneEmbedding_squeeze_one.det_pos _).le

variable {s r : ℕ}

/-- A configuration of smaller round discs as an embedding of planes. -/
def spreadConfig (c : Canon.DiscConfiguration s r) : PlanesEmbedding s r where
  index := c.target
  map i := planeCoords ∘ spreadMap (c.centre i) (c.scale i) ∘ planeCoords.symm
  smooth i := planeCoords.contDiff.comp
    ((isPlaneEmbedding_spreadMap (c.scale_ne_zero i) (c.inside i)).contDiff.comp
      planeCoords.symm.contDiff)
  injective i := planeCoords.injective.comp
    ((isPlaneEmbedding_spreadMap (c.scale_ne_zero i) (c.inside i)).injective.comp
      planeCoords.symm.injective)
  positive i p := by
    rw [det_fderiv_conj p
      (isPlaneEmbedding_spreadMap (c.scale_ne_zero i) (c.inside i)).differentiable]
    exact (isPlaneEmbedding_spreadMap (c.scale_ne_zero i) (c.inside i)).det_pos _
  apart i i' hii' hi p q e := by
    have e' := congrArg (squeeze 1) (planeCoords.injective e)
    simp only [Function.comp_apply] at e'
    rw [squeeze_spreadMap (c.scale_ne_zero i) (c.inside i),
      squeeze_spreadMap (c.scale_ne_zero i') (c.inside i')] at e'
    have hball : ∀ v, squeeze 1 v ∈ Metric.ball (0 : ℂ) 1 := fun v =>
      mem_ball_zero_iff.2 (norm_squeeze_one_lt v)
    exact hii'.ne (congrArg Prod.fst (c.injective_toFun
      (a₁ := (i, ⟨_, hball (planeCoords.symm p)⟩)) (a₂ := (i', ⟨_, hball (planeCoords.symm q)⟩))
      (Prod.ext hi (Subtype.ext e'))))

namespace PlanesInto

variable {M : Surface.{u} false}

/-- Embedded planes after planes embedded in them. -/
def precomp (g : PlanesInto M r) (f : PlanesEmbedding s r) : PlanesInto M s :=
  ⟨fun i => Surface.planeHom (f.map i) (f.smooth i) (f.injective_map i) (f.det_pos i) ≫
      g.1 (f.index i), fun i j hij => by
    simp only [Function.onFun, Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
      range_comp]
    by_cases h : f.index i = f.index j
    · rw [← h, disjoint_image_iff (Surface.Hom.injective _)]
      exact f.disjoint_range i j hij h
    · exact (g.2 h).mono (image_subset_range _ _) (image_subset_range _ _)⟩

theorem precomp_apply (g : PlanesInto M r) (f : PlanesEmbedding s r) (i : Fin s)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Surface.Hom.toContinuousMap ((g.precomp f).1 i) (ModelDisk.ofPlane p) =
      Surface.Hom.toContinuousMap (g.1 (f.index i)) (ModelDisk.ofPlane (f.map i p)) := by
  rw [precomp, Surface.Hom.toContinuousMap_comp]
  rfl

/-- Embedded planes after planes in planes in them. -/
theorem precomp_precomp {q : ℕ} (g : PlanesInto M r) (f : PlanesEmbedding s r)
    (h : PlanesEmbedding q s) : (g.precomp f).precomp h = g.precomp (h.comp f) :=
  Subtype.ext (funext fun _ => (Category.assoc _ _ _).symm)

end PlanesInto

theorem spreadConfig_map (c : Canon.DiscConfiguration s r) (i : Fin s) (v : ℂ) :
    (spreadConfig c).map i (planePoint v) = planePoint (spreadMap (c.centre i) (c.scale i) v) :=
  congrArg (fun w => planeCoords (spreadMap (c.centre i) (c.scale i) w))
    (planeCoords.symm_apply_apply v)

theorem spreadMap_spreadDisc (c : Canon.DiscConfiguration s r) (i : Fin s) (z : Canon.PlaneDisc) :
    spreadMap (c.centre i) (c.scale i) (spreadDisc z) = spreadDisc (c.toFun (i, z)).2 := by
  rw [spreadMap, squeeze_spreadDisc]
  rfl

/-- Along a family of embeddings of planes with constant targets the precomposite moves
continuously. -/
theorem PlanesInto.continuous_precomp {M : Surface.{u} false} (g : PlanesInto M r) {T : Type*}
    [TopologicalSpace T] (f : T → PlanesEmbedding s r) (ι : Fin s → Fin r)
    (hι : ∀ t, (f t).index = ι)
    (hc : ∀ i, Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => (f q.1).map i q.2) :
    Continuous fun t => g.precomp (f t) := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  have hG := Surface.continuous_planeHom.{u} (fun t => (f t).map i) (fun t => (f t).smooth i)
    (fun t => (f t).injective_map i) (fun t => (f t).det_pos i) (hc i)
  simp only [hι]
  exact (Surface.continuous_comp false _ _ M).comp (hG.prodMk continuous_const)

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- Precomposing with a configuration commutes with passing to discs. -/
theorem precomp_planesDiscs (c : Canon.DiscConfiguration s r)
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :
    c.precomp (planesDiscs P r g) = planesDiscs P s (g.precomp (spreadConfig c)) := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨i, z⟩ => ?_)
  refine (surfaceHomeomorph.{u} P).injective ?_
  rw [Canon.DiscConfiguration.precomp_apply]
  rw [planesDiscs_apply P (g.precomp (spreadConfig c)) i z, PlanesInto.precomp_apply,
    spreadConfig_map, spreadMap_spreadDisc]
  exact planesDiscs_apply P g (c.target i) (c.toFun (i, z)).2

end FactorizationHomology.Bridge

end
