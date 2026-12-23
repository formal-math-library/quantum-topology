import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTori
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Surface.Circle
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Manifold3.Incompressible

/-!
# The boundary torus of a non-trivial knot is injective

The boundary of the exterior of a non-trivial knot of the 3-sphere is injective on fundamental
groups, by the theorem on companion tori.

## Main results

* `Knot.injective_map_boundaryTorus_compl`
* `Knot.Tube.isPi1Injective_boundary_exterior_of_not_isUnknot`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The core of the solid torus lies in no open 3-cell of it. -/
theorem not_exists_isOpenEmbedding_core_subset_range :
    ¬ ∃ b : EuclideanSpace ℝ (Fin 3) → Canon.SolidTorus,
      IsOpenEmbedding b ∧ range Canon.SolidTorus.core ⊆ range b := by
  rintro ⟨b, hb, hsub⟩
  let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => hb.isEmbedding.toHomeomorph.symm
      ⟨Canon.SolidTorus.core z, hsub (mem_range_self z)⟩,
      hb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_id.prodMk continuous_const).subtype_mk _)⟩
  let p : C(EuclideanSpace ℝ (Fin 3), Circle) :=
    ⟨fun v => (b v).1, continuous_fst.comp hb.continuous⟩
  have hc : p.comp c = ContinuousMap.id Circle := ContinuousMap.ext fun z =>
    congrArg Prod.fst (congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨Canon.SolidTorus.core z, hsub (mem_range_self z)⟩))
  have hn : (p.comp c).Nullhomotopic :=
    ((id_nullhomotopic (EuclideanSpace ℝ (Fin 3))).comp_left c).comp_right p
  exact Circle.not_nullhomotopic_id (hc ▸ hn)

/-- The boundary torus of a tube about a non-trivial knot is injective on fundamental groups in
the complement of the knot. -/
theorem injective_map_boundaryTorus_compl {σ : Canon.SolidTorus → S3} (hσ : Canon.IsTube σ)
    (hU : ¬ Canon.IsUnknotInSphere (Canon.tubeCore σ))
    (ι : C(Canon.Torus, ↥(Canon.tubeCore σ)ᶜ))
    (hι : ∀ x, (ι x : S3) = σ (Canon.SolidTorus.boundaryMap x)) (x : Canon.Torus) :
    Function.Injective (FundamentalGroup.map ι x) := by
  have he : σ '' range Canon.SolidTorus.core = Canon.tubeCore σ := by
    rw [Canon.tubeCore, range_comp]
  let e : ↥(σ '' range Canon.SolidTorus.core)ᶜ ≃ₜ ↥(Canon.tubeCore σ)ᶜ :=
    Homeomorph.setCongr (congrArg compl he)
  let ι' : C(Canon.Torus, ↥(σ '' range Canon.SolidTorus.core)ᶜ) :=
    (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp ι
  have h := Canon.injective_map_companionTorus Canon.Smoothing.handleStraightens hσ hU
    (P := range Canon.SolidTorus.core)
    (isCompact_range (continuous_id.prodMk continuous_const))
    (by rintro _ ⟨z, rfl⟩; simp [Canon.SolidTorus.openPart, Canon.SolidTorus.core])
    not_exists_isOpenEmbedding_core_subset_range ι' (fun y => hι y) x
  exact Canon.fundamentalGroup_map_injective_of_comp (g := (⟨e.symm, e.symm.continuous⟩ : C(_, _))) h

namespace Tube

variable {L : Link (𝓡 3) S3 1}

/-- The boundary of the exterior of a non-trivial knot is injective on fundamental groups. -/
theorem isPi1Injective_boundary_exterior_of_not_isUnknot (T : Tube L)
    (hU : ¬ Canon.IsUnknotInSphere L.carrier) :
    Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior) := by
  have hcore : Canon.tubeCore T.solidTorus = L.carrier := T.tubeCore_solidTorus
  have hmem : ∀ y : T.exterior, (y : S3) ∈ (Canon.tubeCore T.solidTorus)ᶜ := fun y => by
    rw [hcore]
    exact T.exterior_subset_coe_complement y.2
  let j : C(↥T.exterior, ↥(Canon.tubeCore T.solidTorus)ᶜ) :=
    ⟨fun y => ⟨y, hmem y⟩, continuous_subtype_val.subtype_mk _⟩
  have hB : ∀ y : T.exterior, y ∈ TopManifold.boundary 3 ↥T.exterior ↔
      ∃ p : Canon.Torus, T.solidTorus (Canon.SolidTorus.boundaryMap p) = (y : S3) := fun y => by
    rw [T.boundary_exterior_knot, mem_preimage, T.boundaryTorus_eq_circleTube_image]
    constructor
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, hy⟩
      exact ⟨(z, ⟨w, hw⟩), hy⟩
    · rintro ⟨⟨z, w⟩, hy⟩
      exact ⟨(z, (w : ℂ)), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)⟩, hy⟩
  choose q hq using fun y : TopManifold.boundary 3 ↥T.exterior => (hB y.1).1 y.2
  have hTb : IsEmbedding (T.solidTorus ∘ Canon.SolidTorus.boundaryMap) :=
    T.isTube_solidTorus.isEmbedding.comp (IsEmbedding.id.prodMap
      (IsEmbedding.subtypeVal.codRestrict _ fun w : Circle => sphere_subset_closedBall w.2))
  have hqc : Continuous q := hTb.continuous_iff.2 (by
    simpa only [Function.comp_def, hq] using
      (continuous_subtype_val.comp continuous_subtype_val :
        Continuous fun y : TopManifold.boundary 3 ↥T.exterior => ((y : T.exterior) : S3)))
  have hne : ∀ p : Canon.Torus, T.solidTorus (Canon.SolidTorus.boundaryMap p) ∈
      (Canon.tubeCore T.solidTorus)ᶜ := by
    rintro ⟨z, w⟩ ⟨z', hz⟩
    have hw := congrArg (fun p : Canon.SolidTorus => ‖(p.2 : ℂ)‖)
      (T.isTube_solidTorus.isEmbedding.injective hz)
    simp [Canon.SolidTorus.core, Canon.SolidTorus.boundaryMap] at hw
    exact one_ne_zero ((Circle.norm_coe w).symm.trans hw.symm)
  let ι : C(Canon.Torus, ↥(Canon.tubeCore T.solidTorus)ᶜ) :=
    ⟨fun p => ⟨_, hne p⟩, hTb.continuous.subtype_mk _⟩
  have hι : ∀ p, Function.Injective (FundamentalGroup.map ι p) :=
    injective_map_boundaryTorus_compl T.isTube_solidTorus (hcore ▸ hU) ι fun _ => rfl
  let Q : C(TopManifold.boundary 3 ↥T.exterior, Canon.Torus) := ⟨q, hqc⟩
  let R : C(Canon.Torus, TopManifold.boundary 3 ↥T.exterior) :=
    ⟨fun p => ⟨⟨_, T.boundaryTorus_subset_exterior 0 (by
      rw [T.boundaryTorus_eq_circleTube_image]
      exact ⟨(p.1, (p.2 : ℂ)), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe p.2)⟩, rfl⟩)⟩,
      (hB _).2 ⟨p, rfl⟩⟩, (hTb.continuous.subtype_mk _).subtype_mk _⟩
  intro y
  refine Canon.fundamentalGroup_map_injective_of_comp (g := j) fun a b hab => ?_
  have hfac : j.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C(TopManifold.boundary 3 ↥T.exterior, ↥T.exterior)) = ι.comp Q :=
    ContinuousMap.ext fun z => Subtype.ext (hq z).symm
  rw [hfac, Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at hab
  refine Canon.fundamentalGroup_map_injective_of_comp (g := R) ?_ (hι _ hab)
  rw [show R.comp Q = ContinuousMap.id _ from
    ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (hq z))]
  exact Canon.fundamentalGroup_map_id_injective y

end Tube

end Knot
