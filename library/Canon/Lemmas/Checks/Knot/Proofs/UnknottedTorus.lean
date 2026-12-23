/-
Torus knots are the knots on the boundary of a neighbourhood of an unknot.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RigidityTubeFit
import Canon.Knot.SphereUnknot
import Canon.Knot.TorusKnot
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.CliffordCurves

/-!
# Torus knots and unknotted tori

Purcell, *Hyperbolic knot theory*, Definition 0.8, puts a torus knot on the surface of a closed
neighbourhood of any unknot, while `Knot.IsTorusKnot` moves the knot onto one fixed torus.  The two
say the same: an ambient isotopy makes the unknot the great circle, and two closed neighbourhoods
of one knot differ by an ambient isotopy.

## Main results

* `Checks.UnknottedTorus.isTorusKnot_iff`.
-/

noncomputable section

open Set Topology Metric
open Knot (AmbientIsotopic IsTorusKnot cliffordTorus sphereUnknot)

namespace Checks.UnknottedTorus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The standard tube about the great circle is bounded by the Clifford torus. -/
theorem standardTubeMap_image_torus :
    Canon.standardTubeMap '' {p | ‖p.2‖ = 1} = cliffordTorus := by
  have key : ∀ u v : Circle, Canon.standardTubeMap (u, v) = Knot.cliffordMap u v := fun u v => by
    obtain ⟨h0, h1, h2, h3⟩ := Knot.cliffordMap_apply u v
    apply Knot.sphere_ext_apply <;> simp only [h0, h1, h2, h3] <;>
      simp [Canon.standardTubeMap, Canon.SphereThree.mk', Knot.cliffordRadius, div_eq_inv_mul,
        one_add_one_eq_two]
  ext x
  refine Iff.trans ⟨?_, ?_⟩ (Knot.exists_cliffordMap_eq_iff x)
  · rintro ⟨⟨u, w⟩, hw, rfl⟩
    exact ⟨u, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩, (key u ⟨w, mem_sphere_zero_iff_norm.2 hw⟩).symm⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨(u, v), Circle.norm_coe v, key u v⟩

/-- The surface of a closed tube with an open extension is its frontier. -/
theorem frontier_image_closedTube {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) :
    frontier (f '' (univ ×ˢ closedBall 0 1)) = f '' {p | ‖p.2‖ = 1} := by
  have hcl : IsClosed (f '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hpre := hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous
    (f '' (univ ×ˢ closedBall (0 : ℂ) 1))
  rw [preimage_image_eq _ hf.injective, frontier_univ_prod_eq, frontier_closedBall _ one_ne_zero]
    at hpre
  rw [show {p : Circle × ℂ | ‖p.2‖ = 1} = univ ×ˢ sphere 0 1 by ext; simp, ← hpre,
    image_preimage_eq_of_subset (hcl.frontier_subset.trans (image_subset_range _ _))]

/-- **Torus knots lie on unknotted tori.**  A subset of the three-sphere is a torus knot exactly
when it is a knot that lies on the surface of a closed tubular neighbourhood of an unknot. -/
theorem isTorusKnot_iff {K : Set S3} : IsTorusKnot K ↔
    (∃ γ : Circle → S3, IsEmbedding γ ∧ range γ = K) ∧
      ∃ f : Circle × ℂ → S3, IsOpenEmbedding f ∧
        AmbientIsotopic (f '' {p | p.2 = 0}) sphereUnknot ∧
          K ⊆ frontier (f '' (univ ×ˢ closedBall 0 1)) := by
  have hcore : Canon.standardTubeMap '' {p | p.2 = 0} = sphereUnknot := by
    rw [show sphereUnknot = Canon.standardCircle from rfl, ← Canon.tubeCore_standardTube]
    ext x
    constructor
    · rintro ⟨⟨u, w⟩, hw : w = 0, rfl⟩
      exact ⟨u, by simp [Canon.standardTube, Canon.SolidTorus.core, hw]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u, 0), rfl, by simp [Canon.standardTube, Canon.SolidTorus.core]⟩
  constructor
  · rintro ⟨γ, hγ, hT, h, hh, h0, h1⟩
    have hK : (h 1).symm '' range γ = K := by
      rw [← h1, ← image_comp, (h 1).symm_comp_self, image_id]
    have hf := (h 1).symm.isOpenEmbedding.comp Canon.isOpenEmbedding_standardTubeMap
    refine ⟨⟨(h 1).symm ∘ γ, (h 1).symm.isEmbedding.comp hγ, by rw [range_comp, hK]⟩, _, hf,
      ⟨h, hh, h0, ?_⟩, ?_⟩
    · rw [← image_comp, ← Function.comp_assoc, (h 1).self_comp_symm, Function.id_comp, hcore]
    · rw [frontier_image_closedTube hf, image_comp, standardTubeMap_image_torus, ← hK]
      exact image_mono hT
  · rintro ⟨⟨γ, hγ, rfl⟩, f, hf, ⟨h, hh, h0, h1⟩, hT⟩
    set φ := h 1
    have hf' := φ.isOpenEmbedding.comp hf
    have hτ : Canon.IsTube fun p : Canon.SolidTorus => φ (f (p.1, p.2)) := ⟨_, hf', fun _ => rfl⟩
    have hr : ∀ g : Circle × ℂ → S3,
        range (fun p : Canon.SolidTorus => g (p.1, p.2)) = g '' (univ ×ˢ closedBall 0 1) := by
      intro g
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, p.2), ⟨mem_univ _, p.2.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, ⟨p.2, hp.2⟩), rfl⟩
    obtain ⟨ψ, hψ, hψr⟩ := Manifold3.SeifertIsotopy.exists_isotopy_image_range hτ
      Canon.isTube_standardTube (by
        rw [Canon.tubeCore_standardTube, show Canon.standardCircle = sphereUnknot from rfl, ← h1]
        ext x
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨_, ⟨(u, 0), rfl, rfl⟩, by simp [Canon.SolidTorus.core]⟩
        · rintro ⟨_, ⟨⟨u, w⟩, hw : w = 0, rfl⟩, rfl⟩
          exact ⟨u, by simp [Canon.SolidTorus.core, hw]⟩)
    rw [show range (fun p : Canon.SolidTorus => φ (f (p.1, p.2))) = _ from hr (φ ∘ f),
      show range Canon.standardTube = _ from hr Canon.standardTubeMap] at hψr
    have hfr := congrArg frontier hψr
    rw [← ψ.image_frontier, image_comp, ← φ.image_frontier,
      frontier_image_closedTube Canon.isOpenEmbedding_standardTubeMap,
      standardTubeMap_image_torus] at hfr
    obtain ⟨F, hF, hF0, hF1, -⟩ := hψ
    refine ⟨ψ ∘ φ ∘ γ, ψ.isEmbedding.comp (φ.isEmbedding.comp hγ), ?_, ?_⟩
    · rw [range_comp, range_comp, ← hfr]
      exact image_mono (image_mono hT)
    · rw [range_comp, range_comp]
      exact AmbientIsotopic.trans ⟨h, hh, h0, rfl⟩
        (Knot.ambientIsotopic_of_areAmbientIsotopic ⟨ψ, ⟨F, hF, hF0, hF1⟩, rfl⟩)

end Checks.UnknottedTorus
