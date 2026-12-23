/-
A band on the boundary of the closed three-ball is the standard band up to a diffeomorphism.
-/
import Canon.Bridge.Proofs.Sutured.SphereCurve
import Canon.Bridge.Proofs.Sutured.BandNormalForm
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.GermExtension

/-!
# Bands on the boundary of the ball

An immersed and injective band in the boundary sphere of the closed three-ball is, for heights up
to two, the standard band round the equator, up to a diffeomorphism of the ball and one of the
circle: straighten the core by the Schoenflies theorem on the sphere, the band by its normal form,
and extend the diffeomorphism of the sphere over the ball.

## Main results

* `Sutured.exists_diffeomorph_ball_band`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module

noncomputable section

namespace Sutured

private local instance fact_finrank_space_three :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
private abbrev Icyl := ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

/-- A diffeomorphism of space that preserves the unit sphere restricts to one of the closed
ball. -/
theorem exists_diffeomorph_closedBall {H : E3 ≃ₘ[ℝ] E3} (hS : H '' sphere 0 1 = sphere 0 1) :
    ∃ Φ : Manifold.ClosedBall 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Manifold.ClosedBall 3,
      ∀ p, (Φ p).val = H p.val := by
  have key : ∀ K : E3 ≃ₘ[ℝ] E3, K '' sphere 0 1 = sphere 0 1 →
      ∀ p : Manifold.ClosedBall 3, ‖K p.val‖ ≤ 1 := by
    intro K hK p
    rcases p.norm_val_le.eq_or_lt with h | h
    · exact (mem_sphere_zero_iff_norm.1
        (hK ▸ mem_image_of_mem K (mem_sphere_zero_iff_norm.2 h) : K p.val ∈ sphere (0 : E3) 1)).le
    · exact (mem_ball_zero_iff.1 ((Canon.image_ball_eq_of_image_sphere_eq
        K.toHomeomorph.isOpenEmbedding hK) ▸ mem_image_of_mem K (mem_ball_zero_iff.2 h) :
          K p.val ∈ ball (0 : E3) 1)).le
  have hS' : H.symm '' sphere 0 1 = sphere 0 1 := by
    conv_lhs => rw [← hS]
    exact H.toEquiv.symm_image_image _
  exact ⟨
    { toFun := fun p => Manifold.ClosedBall.mk (H p.val) (key H hS p)
      invFun := fun p => Manifold.ClosedBall.mk (H.symm p.val) (key H.symm hS' p)
      left_inv := fun p => Manifold.ClosedBall.ext (H.symm_apply_apply p.val)
      right_inv := fun p => Manifold.ClosedBall.ext (H.apply_symm_apply p.val)
      contMDiff_toFun := Manifold.ClosedBall.contMDiff_mk
        (H.contMDiff.comp Manifold.ClosedBall.contMDiff_val) (key H hS)
      contMDiff_invFun := Manifold.ClosedBall.contMDiff_mk
        (H.symm.contMDiff.comp Manifold.ClosedBall.contMDiff_val) (key H.symm hS') },
    fun p => rfl⟩

/-- A map of the cylinder to the sphere with injective differentials is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_injective_mfderiv {c : Circle × ℝ → S2}
    (hc : ContMDiff Icyl (𝓡 2) ∞ c) (hd : ∀ q, Injective (mfderiv Icyl (𝓡 2) c q)) :
    IsLocalDiffeomorph Icyl (𝓡 2) ∞ c := fun q =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hc)
    ⟨hd q, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv Icyl (𝓡 2) c q).toLinearMap) (by simp)).1 (hd q)⟩

/-- **Normal form of a band on the boundary of the ball.**  A smooth injective map of the
cylinder with injective differentials into the boundary sphere of the closed three-ball is the
standard band on `|t| ≤ 2`, up to a diffeomorphism of the ball and one of the circle. -/
theorem exists_diffeomorph_ball_band {c : Circle × ℝ → Manifold.ClosedBall 3}
    (hc : ContMDiff Icyl (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (hd : ∀ q, Injective (mfderiv Icyl (𝓡∂ 3) c q)) (hS : ∀ q, ‖(c q).val‖ = 1) :
    ∃ (Φ : Manifold.ClosedBall 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Manifold.ClosedBall 3)
      (κ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
      ∀ z t, |t| ≤ 2 → Φ (c (z, t)) = Test.band (κ z, t) := by
  -- the band in the sphere
  set s : Circle × ℝ → S2 := fun q => ⟨(c q).val, mem_sphere_zero_iff_norm.2 (hS q)⟩ with hs
  have hvc : ContMDiff Icyl 𝓘(ℝ, E3) ∞ fun q => (c q).val :=
    Manifold.ClosedBall.contMDiff_val.comp hc
  have hss : ContMDiff Icyl (𝓡 2) ∞ s := hvc.codRestrict_sphere (n := 2) _
  have hsi : Injective s := fun a b h => hinj (Manifold.ClosedBall.ext
    (congrArg (fun u : S2 => (u : E3)) h : (c a).val = (c b).val))
  have hsd : ∀ q, Injective (mfderiv Icyl (𝓡 2) s q) := fun q => by
    have h := mfderiv_comp q ((contMDiff_coe_sphere (n := 2) (m := ∞) (s q)).mdifferentiableAt
      (by simp)) (hss.mdifferentiableAt (by simp))
    have h' : Injective (mfderiv Icyl 𝓘(ℝ, E3) (fun q => (c q).val) q) := by
      rw [show (fun q => (c q).val) = Manifold.ClosedBall.val ∘ c from rfl,
        mfderiv_comp q (Manifold.ClosedBall.contMDiff_val.mdifferentiableAt (by simp))
          (hc.mdifferentiableAt (by simp))]
      exact (Manifold.ClosedBall.bijective_mfderiv_val _).1.comp (hd q)
    exact fun v w hvw => h' (by
      change mfderiv Icyl 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ s) q v =
        mfderiv Icyl 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ s) q w
      rw [h]
      exact congrArg (fun x => mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (s q) x) hvw)
  -- its core and its normal form
  have hi0 : ContMDiff (𝓡 1) Icyl ∞ fun z : Circle => (z, (0 : ℝ)) :=
    contMDiff_id.prodMk contMDiff_const
  obtain ⟨Θ₀, hΘ₀⟩ := exists_diffeomorph_curve_equator (γ := fun z => s (z, 0)) (hss.comp hi0)
    (fun a b h => (Prod.ext_iff.1 (hsi h)).1) fun z => by
      rw [show (fun z => s (z, 0)) = s ∘ fun z : Circle => (z, (0 : ℝ)) from rfl,
        mfderiv_comp z (hss.mdifferentiableAt (by simp)) (hi0.mdifferentiableAt (by simp))]
      refine (hsd _).comp fun v w hvw => ?_
      have hp : mfderiv (𝓡 1) Icyl (fun z : Circle => (z, (0 : ℝ))) z =
          ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) ℝ := mfderiv_prod_left
      rw [hp] at hvw
      exact congrArg Prod.fst hvw
  have hΘs : IsLocalDiffeomorph Icyl (𝓡 2) ∞ (Θ₀ ∘ s) := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡 2) S2 (isLocalDiffeomorph_of_injective_mfderiv hss hsd q)
      (Θ₀.isLocalDiffeomorph _)
  obtain ⟨Θ₁, κ, hΘ₁⟩ := exists_diffeomorph_band_eq hΘs (Θ₀.injective.comp hsi) hΘ₀
  set Θ := Θ₀.trans Θ₁ with hΘ
  obtain ⟨H, hH⟩ := Canon.exists_diffeomorph_extend_sphere Θ.toHomeomorph Θ.contMDiff
    Θ.symm.contMDiff
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_closedBall (H := H) (by
    refine Subset.antisymm (image_subset_iff.2 fun u hu => ?_) fun u hu => ?_
    · show H u ∈ sphere (0 : E3) 1
      rw [hH ⟨u, hu⟩]
      exact (Θ.toHomeomorph ⟨u, hu⟩).2
    · exact ⟨Θ.symm ⟨u, hu⟩, (Θ.symm ⟨u, hu⟩).2, (hH _).trans
        (congrArg Subtype.val (Θ.apply_symm_apply ⟨u, hu⟩))⟩)
  refine ⟨Φ, κ, fun z t ht => Manifold.ClosedBall.ext ?_⟩
  rw [hΦ]
  exact (hH (s (z, t))).trans (congrArg Subtype.val (hΘ₁ z t ht))

end Sutured
