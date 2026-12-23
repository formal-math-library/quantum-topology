/-
Smooth spheres in the 3-sphere, and links beside them, made round.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.SplitBall
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Links3.Proofs.Knot.DecomposingSphere.Isotopies
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SphereCone

/-!
# Round position

By Alexander's theorem a diffeomorphism of the 3-sphere carries the unit sphere of `ℝ³` to any given
smoothly embedded sphere.  It may be chosen so that it carries a link of `ℝ³` to a given link of the
3-sphere which is isotopic to it.

## Main results

* `exists_round`
-/

open Set Metric Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace Checks.PrimeLink

open Knot Knot.Link Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

/-- A smooth surface does not fill the 3-sphere. -/
theorem range_ne_univ {ι : S2 → S3} (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) : range ι ≠ univ := by
  have hs : IsOpen (ι ⁻¹' {spherePole}ᶜ) := isOpen_compl_singleton.preimage hι.continuous
  have h := dense_compl_image_of_contMDiffOn (I := 𝓡 2)
    (f := fun p => stereoProj (ι p : EuclideanSpace ℝ (Fin 4))) hs
    ((contMDiffOn_stereoProj_coe.comp hι.contMDiffOn fun _ h => h).of_le (by simp)) (by simp)
  obtain ⟨x, hx⟩ := h.nonempty
  intro hu
  obtain ⟨p, hp⟩ := hu.symm.subset (mem_univ (stereoInv x))
  exact hx ⟨p, by simp [hp, stereoInv_ne_spherePole], by simp [hp, stereoProj_stereoInv]⟩

/-- A diffeomorphism smoothly isotopic to the identity carries every link to an isotopic one. -/
theorem isotopicB_mapDiffeo (L : Link (𝓡 3) S3 n) {P : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hP : IsSmoothlyIsotopicRefl P) : L.IsotopicB (L.mapDiffeo P) := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hP.exists_family
  exact isotopic_of_smoothAmbientIsotopic
    ⟨inferInstance, inferInstance, Ψ, hΨ, Diffeomorph.ext h0, funext fun _ => h1 _⟩

/-- **Round position.**  Every smoothly embedded sphere of the 3-sphere, together with a link, is
the image under a diffeomorphism of the unit sphere of `ℝ³` and of an isotopic link of `ℝ³`. -/
theorem exists_round {ι : S2 → S3} (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι)
    (L : Link (𝓡 3) S3 n) :
    ∃ (k : Link (𝓡 3) E3 n) (Q : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3), L.IsotopicB k.toSphere ∧
      (∀ i t, Q (stereoInv (k i t)) = L i t) ∧ Q '' (stereoInv '' sphere 0 1) = range ι := by
  have hιs : ContMDiff (𝓡 2) (𝓡 3) ∞ ι := hι.contMDiff
  obtain ⟨k₀, A, hk₀, hiso, hpole⟩ := FloerLinks.Detection.exists_rotate_eq_toSphere_notMem L
    (isCompact_range hιs.continuous).isClosed (range_ne_univ hιs)
  let D : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := sphereEquiv A
      contMDiff_toFun := (contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (contMDiff_sphereEquiv _).of_le le_top }
  have hDι : ∀ p, D (ι p) ≠ spherePole := fun p h => hpole ⟨ι p, ⟨p, rfl⟩, h⟩
  -- the sphere in space
  let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let f : E3 → E3 := fun y => stereoProj (D (ι (SphereCone.radial v y)) : EuclideanSpace ℝ (Fin 4))
  have hfι : ∀ p : S2, stereoInv (f p) = D (ι p) := fun p => by
    rw [← stereoInv_stereoProj_of_ne_spherePole (hDι p)]
    simp only [f, SphereCone.radial_coe]
  have hf : ∀ x ∈ sphere (0 : E3) 1, ContDiffAt ℝ ∞ f x := fun x hx => by
    have hx0 : x ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x, hx⟩
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => D (ι (SphereCone.radial v y))) x :=
      (D.contMDiff.comp hιs).contMDiffAt.comp x
        ((SphereCone.contMDiffOn_radial (n := 2) v).contMDiffAt (isOpen_ne.mem_nhds hx0))
    exact ((contMDiffOn_stereoProj_coe.contMDiffAt
      (isOpen_compl_singleton.mem_nhds (hDι _))).comp x h1).contDiffAt
  obtain ⟨Ψ, hΨ⟩ := Canon.Alexander.exists_isotopy_image_sphere (f := f) hf
    (fun x hx y hy h => by
      have h1 := congrArg stereoInv h
      rw [show stereoInv (f x) = _ from hfι ⟨x, hx⟩,
        show stereoInv (f y) = _ from hfι ⟨y, hy⟩] at h1
      exact congrArg Subtype.val (hι.isEmbedding.injective (D.injective h1)))
    fun x hx u hxu hu => by
      let p : S2 := ⟨x, hx⟩
      obtain ⟨w, rfl⟩ : ∃ w, mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p w = u :=
        (range_mvfderiv_subtypeVal (n := 2) p).ge
          (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hxu)
      have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p :=
        (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiable (by simp) p
      have hfp : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) f p :=
        ((hf x hx).differentiableAt (by simp)).mdifferentiableAt
      have h1 := mfderiv_comp p hfp hc
      have h2 := mfderiv_comp p (contMDiff_stereoInv.mdifferentiable (by simp) (f p))
        (hfp.comp p hc)
      have h3 := mfderiv_comp p (D.contMDiff.mdifferentiable (by simp) (ι p))
        (hιs.mdifferentiable (by simp) p)
      rw [show stereoInv ∘ f ∘ (Subtype.val : S2 → E3) = D ∘ ι from funext hfι, h3, h1] at h2
      have h4 := DFunLike.congr_fun h2 w
      have hu' : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) f p
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p w) = 0 := by
        rw [mfderiv_eq_fderiv]
        exact hu
      have h5 : mfderiv (𝓡 3) (𝓡 3) D (ι p) (mfderiv (𝓡 2) (𝓡 3) ι p w) = 0 := by
        refine h4.trans ?_
        change mfderiv (𝓡 3) (𝓡 3) stereoInv (f p) (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) f p
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p w)) = 0
        rw [hu', map_zero]
      have h6 := (D.mfderivToContinuousLinearEquiv (by simp) (ι p)).injective
        (h5.trans (map_zero _).symm)
      have h7 := hι.isImmersion.injective_mfderiv (by simp) p (h6.trans (map_zero _).symm)
      rw [h7, map_zero]
      rfl
  -- the isotopy of the 3-sphere
  have hs : ∀ t, ContDiff ℝ ∞ (Ψ.toFun t) := fun t =>
    Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hΨt : ∀ t x, Injective (fderiv ℝ (Ψ.toFun t) x) := fun t x => by
    have h2 : ContDiff ℝ ∞ (Ψ.invFun t) := Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have h3 := fderiv_comp x ((h2.differentiable (by simp)) (Ψ.toFun t x))
      (((hs t).differentiable (by simp)) x)
    rw [show Ψ.invFun t ∘ Ψ.toFun t = id from funext (Ψ.left_inv t), fderiv_id] at h3
    exact LeftInverse.injective (g := fderiv ℝ (Ψ.invFun t) (Ψ.toFun t x)) fun u =>
      (DFunLike.congr_fun h3 u).symm
  obtain ⟨h, ⟨Φ, hΦ, -, hΦ0, rfl, C, -, hC, hΦC⟩, hhe⟩ :=
    HandleCalculus.Isotopy.exists_isIsotopicToIdIn_of_family
    (F := fun q : ℝ × E3 => stereoInv (Ψ.toFun q.1 q.2)) (N := univ)
    isOpen_univ (contMDiff_stereoInv.comp (Ψ.smooth.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))).contMDiffOn
    (isCompact_sphere (0 : E3) 1) (subset_univ _)
    (fun t _ x _ y _ hxy => LeftInverse.injective (Ψ.left_inv t) (stereoInv_injective hxy))
    (fun t _ x _ => by
      rw [show (fun y => stereoInv (Ψ.toFun t y)) = stereoInv ∘ Ψ.toFun t from rfl,
        mfderiv_comp x (contMDiff_stereoInv.mdifferentiable (by simp) _)
          ((hs t).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (mfderiv_stereoInv_injective _).comp (hΨt t x))
    (W := {spherePole}ᶜ) isOpen_compl_singleton fun t _ x _ => stereoInv_ne_spherePole _
  have hP : IsSmoothlyIsotopicRefl (Φ 1) := .of_family hΦ hΦ0 fun _ => rfl
  have hpole1 : Φ 1 spherePole = spherePole := hΦC 1 _ fun h => hC h rfl
  obtain ⟨k, hk, -⟩ := (k₀.toSphere.mapDiffeo (Φ 1).symm).exists_toSphere_eq fun i t h =>
    stereoInv_ne_spherePole (k₀ i t) (by
      rw [← hpole1, ← h]
      exact ((Φ 1).apply_symm_apply _).symm)
  refine ⟨k, (Φ 1).trans D.symm, ?_, fun i t => ?_, ?_⟩
  · rw [hk, ← hk₀]
    exact hiso.trans (isotopicB_mapDiffeo _ hP.symm)
  · have h1 : stereoInv (k i t) = (Φ 1).symm (stereoInv (k₀ i t)) :=
      congrArg (fun l => l i t) hk
    have h2 : D (L i t) = stereoInv (k₀ i t) :=
      congrArg (fun l => l i t) hk₀
    rw [h1, ← h2]
    exact (congrArg D.symm ((Φ 1).apply_symm_apply _)).trans (D.symm_apply_apply _)
  · have h1 : Φ 1 '' (stereoInv '' sphere 0 1) = D '' range ι := by
      rw [image_image, ← range_comp,
        image_congr fun x hx => (by simpa only [Ψ.map_zero] using hhe x hx)]
      rw [← image_image stereoInv, hΨ, image_image]
      ext y
      exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (hfι ⟨x, hx⟩).symm.trans h⟩,
        fun ⟨p, h⟩ => ⟨p, p.2, (hfι p).trans h⟩⟩
    rw [show ⇑((Φ 1).trans D.symm) = D.symm ∘ Φ 1 from rfl, image_comp, h1, ← image_comp]
    simp

end Checks.PrimeLink
