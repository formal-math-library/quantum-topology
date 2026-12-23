/-
The framing of two linked ovals is ignored.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.GreatCircle
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.Ovals.Charts
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.Stationary
import Canon.Lemmas.Lasagna.Twist.Winding.CrossingChange
import Canon.Lemmas.Manifold.DiscPush
import Canon.Manifold.Orientation.Sphere

/-!
# Linked ovals

The two ovals of a crossing change are the images of the two circles of the standard chart under
a chart of the sphere, and their framings the images of the two constant normal fields.  Up to an
isotopy of the sphere, every chart is the standard one or its mirror on a ball round the circles.
So the pair is isotopic to the Hopf link of two great circles, framed by constant vectors, and
every algebra ignores its framing.

## Main result

* `Lasagna.Theory.ignoresFraming_of_isLinkedOvals`: linked ovals.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace Winding

open Lasagna.Saddle

/-- The mirror in the plane of the real axis and the height. -/
def mirror : Slice ≃L[ℝ] Slice :=
  Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem mirror_apply (p : Slice) : mirror p = ((starRingEnd ℂ) p.1, p.2) := rfl

/-- The vector of a chart composed with a change of coordinates. -/
theorem tangentMap_comp_slice {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    {f : Slice → Slice} (hf : ContDiff ℝ ∞ f) (p u : Slice) :
    tangentMap 𝓘(ℝ, Slice) (𝓡 3) (q ∘ f) (⟨p, u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨f p, fderiv ℝ f p u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := by
  rw [tangentMap_comp (hq.mdifferentiable (by simp)) (hf.contMDiff.mdifferentiable (by simp))]
  refine congrArg (tangentMap 𝓘(ℝ, Slice) (𝓡 3) q)
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, Slice) 𝓘(ℝ, Slice) f p u = fderiv ℝ f p u
  rw [mfderiv_eq_fderiv]
  rfl

/-- A chart of the sphere is a local diffeomorphism in Euclidean coordinates. -/
theorem isLocalDiffeomorph_chart {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Slice) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q ∘ L) := fun x => by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Slice) ∞ L := L.contDiff.contMDiff
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) (q ∘ L) x) := by
    rw [mfderiv_comp x (hq.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) x)]
    refine (himm _).comp ?_
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact L.injective
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) (q ∘ L) x).toLinearMap
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => (hq.comp hs) y)
    ⟨hinj, (LinearMap.injective_iff_surjective (f := D)).1 hinj⟩

/-- **Up to isotopy a chart is the standard one or its mirror on a given ball.** -/
theorem exists_isotopy_standardChart {Q : Slice → S3}
    (hQ : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ Q) (hinj : Injective Q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) Q p)) :
    ∃ (τ : Slice ≃L[ℝ] Slice) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      (τ = ContinuousLinearEquiv.refl ℝ Slice ∨ τ = mirror) ∧
      Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ p, ‖p‖ < 4 → g (standardChart (τ p)) = Q p := by
  let L₀ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Slice :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  set c : ℝ := 4 * ‖(L₀.symm : Slice →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ + 1 with hc
  have hcpos : 0 < c := by positivity
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Slice :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hcpos.ne')).trans L₀
  have hL : ∀ p : Slice, ‖p‖ < 4 → L.symm p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro p hp
    rw [mem_closedBall_zero_iff]
    show ‖c⁻¹ • L₀.symm p‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcpos.le), inv_mul_le_iff₀ hcpos, mul_one]
    refine ((L₀.symm : Slice →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm p).trans ?_
    rw [hc]
    nlinarith [norm_nonneg (L₀.symm : Slice →L[ℝ] EuclideanSpace ℝ (Fin 3))]
  have hb := isLocalDiffeomorph_chart hQ himm L
  set o := Manifold.sphereOrientation 3
  obtain ⟨oE, hbo⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hb o
  have hstd := isLocalDiffeomorph_chart contMDiff_standardChart standardChart_immersion
  obtain ⟨oE₁, h₁⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) (hstd L) o
  obtain ⟨oE₂, h₂⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (hstd (L.trans mirror)) o
  obtain ⟨τ, hτ, hao⟩ : ∃ τ : Slice ≃L[ℝ] Slice,
      (τ = ContinuousLinearEquiv.refl ℝ Slice ∨ τ = mirror) ∧
      (Manifold.Orientation.ofModel (𝓡 3) oE).Preserves o (standardChart ∘ (L.trans τ)) := by
    by_cases h : oE₁ = oE
    · exact ⟨_, .inl rfl, h ▸ h₁⟩
    refine ⟨mirror, .inr rfl, ?_⟩
    suffices e : oE₂ = oE from e ▸ h₂
    by_contra h'
    have hc3 : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Fintype.card_fin _
    obtain rfl := (Orientation.eq_or_eq_neg oE₁ oE hc3).resolve_left h
    obtain rfl := (Orientation.eq_or_eq_neg oE₂ oE hc3).resolve_left h'
    let C : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ((L.trans mirror).trans L.symm : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    have e : (standardChart ∘ L) ∘ C = standardChart ∘ (L.trans mirror) :=
      funext fun x => by simp [C]
    have h3 := (h₁ (C 0)).of_comp_left (e ▸ h₂ 0) ((hstd L).contMDiff.mdifferentiableAt (by simp))
      (C.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    have h4 := (Manifold.carriesOrientation_iff_sign_det (-oE) (-oE) (-oE)
      (mfderiv (𝓡 3) (𝓡 3) C 0)).1 h3
    simp only [if_true, one_mul, mfderiv_eq_fderiv, C.fderiv] at h4
    have hdet : LinearMap.det (C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        -1 := by
      have e2 : (C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (L.toLinearEquiv.symm : Slice →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
            (mirror.toLinearEquiv : Slice →ₗ[ℝ] Slice) ∘ₗ
              (L.toLinearEquiv.symm.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Slice) :=
        LinearMap.ext fun x => rfl
      rw [e2, LinearMap.det_conj]
      rw [show (mirror.toLinearEquiv : Slice →ₗ[ℝ] Slice) =
        Complex.conjAe.toLinearMap.prodMap LinearMap.id from LinearMap.ext fun x => rfl,
        LinearMap.det_prodMap, Complex.det_conjAe, LinearMap.det_id, mul_one]
    rw [hdet] at h4
    simp at h4
  have hastd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (standardChart ∘ (L.trans τ)) := hstd _
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) _ zero_le_one).isPreconnected
  obtain ⟨P₃, hP₃, h₃⟩ := Manifold.exists_isPush_comp_eventuallyEq (o := o) isOpen_univ
    isPreconnected_univ hastd.contMDiff hb.contMDiff (hao 0) (hbo 0) (mem_univ _) (mem_univ _)
  obtain ⟨η, hη, hηnear⟩ := Metric.eventually_nhds_iff_ball.1 h₃
  have e₁ := Manifold.eventually_exists_isPush_comp_smul hastd
    (standardChart_injective.comp (L.trans τ).injective) hao hastd.contMDiff (hao 0)
    (mem_range_self 0)
  have e₂ := Manifold.eventually_exists_isPush_comp_smul hb (hinj.comp L.injective) hbo
    hb.contMDiff (hbo 0) (mem_range_self 0)
  obtain ⟨ε, ⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩, hεη : ε < η, hε : 0 < ε⟩ :=
    (e₁.and (e₂.and (((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin))).exists
  have hP := ((hP₁.mono (subset_univ _)).trans hP₃).trans (hP₂.mono (subset_univ _)).symm
  refine ⟨τ, (P₁.trans P₃).trans P₂.symm, hτ, ?_, fun p hp => ?_⟩
  · obtain ⟨ψ, hψ, -, -, h0, h1', -⟩ := hP
    exact .of_family hψ h0 h1'
  · have hv := hL p hp
    have hsmall : ε • L.symm p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) η := by
      rw [mem_closedBall_zero_iff] at hv
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg (L.symm p)]
    have a1 : P₁ (standardChart (τ p)) = standardChart (τ (L (ε • L.symm p))) := by
      simpa using h1 (L.symm p) hv
    have a3 : P₃ (standardChart (τ (L (ε • L.symm p)))) = Q (L (ε • L.symm p)) :=
      hηnear _ hsmall
    have a2 : P₂ (Q p) = Q (L (ε • L.symm p)) := by simpa using h2 (L.symm p) hv
    show P₂.symm (P₃ (P₁ (standardChart (τ p)))) = Q p
    rw [a1, a3, ← a2, P₂.symm_apply_apply]

/-- Both circles are in the ball of radius `4`. -/
theorem norm_lt_of_mem_circles {p : Slice} (hp : p ∈ firstCircle ∪ secondCircle) : ‖p‖ < 4 := by
  have hre := Complex.norm_le_abs_re_add_abs_im p.1
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a : |p.1.re| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have b : |p.1.im| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ⟨by linarith, ?_⟩
    rw [h1, abs_zero]
    norm_num
  · have a : |p.1.re| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have b : |p.2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ⟨?_, by linarith⟩
    rw [h1, abs_zero] at hre
    linarith

/-- The two circles are kept by the mirror, and so are the normal fields up to a sign. -/
theorem exists_of_eq_or_eq_mirror {τ : Slice ≃L[ℝ] Slice}
    (h : τ = ContinuousLinearEquiv.refl ℝ Slice ∨ τ = mirror) :
    τ '' firstCircle = firstCircle ∧ τ '' secondCircle = secondCircle ∧
      ∃ s : ℝ, ∀ p, standardDenom (τ p) = standardDenom p ∧
        τ ((0 : ℂ), standardDenom p / 6) = ((0 : ℂ), standardDenom p / 6) ∧
        τ (((standardDenom p / 6 : ℝ) : ℂ) * Complex.I, (0 : ℝ)) =
          s • (((standardDenom p / 6 : ℝ) : ℂ) * Complex.I, (0 : ℝ)) := by
  rcases h with rfl | rfl
  · exact ⟨image_id _, image_id _, 1, fun p => ⟨rfl, rfl, (one_smul ℝ _).symm⟩⟩
  · have key : ∀ (C : Set Slice), (∀ p, p ∈ C → mirror p ∈ C) → mirror '' C = C := fun C hC =>
      Subset.antisymm (image_subset_iff.2 hC) fun p hp =>
        ⟨mirror p, hC p hp, by simp [mirror_apply]⟩
    refine ⟨key _ fun p hp => ?_, key _ fun p hp => ?_, -1, fun p => ⟨?_, ?_, ?_⟩⟩
    · simpa [firstCircle, mirror_apply] using hp
    · simpa [secondCircle, mirror_apply] using hp
    · simp [standardDenom, sliceSq, mirror_apply]
    · simp [mirror_apply]
    · simp [mirror_apply, map_ofNat]

end Winding

namespace Theory

open Winding Saddle

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The framing of two linked ovals is ignored.** -/
theorem ignoresFraming_of_isLinkedOvals (A : Theory.{v} R N) {q : Slice → S3} {H : SphereLink}
    (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (h : SphereLink.IsLinkedOvals q H) : A.IgnoresFraming H := by
  obtain ⟨N₁, M, hNc, hN, hMc, hM, -, hHt, hHf⟩ := h
  obtain ⟨Φ, hΦ, hΦinj, hΦimm, hΦA, hΦB, hdA, hdB⟩ := exists_ovalsChart
  set Q : Slice → S3 := q ∘ Φ
  have hQ : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ Q := hq.comp hΦ.contMDiff
  have hQimm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) Q p) := fun p => by
    rw [mfderiv_comp p (hq.mdifferentiable (by simp) _)
      (hΦ.contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
    exact (himm _).comp (hΦimm p)
  -- the pair in the chart
  have hHc : H.carrier = Q '' (firstCircle ∪ secondCircle) := by
    have e : ∀ C, Q '' C = q '' (Φ '' C) := fun C => image_comp q Φ C
    rw [SphereLink.carrier_eq_union hHt, hNc, hMc, image_union, e, e, hΦA, hΦB,
      ← image_comp q secondMap, union_comm]
  have hframe : ∀ v ∈ H.framing,
      (∃ p ∈ firstCircle, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) Q
        (⟨p, ((0 : ℂ), standardDenom p / 6)⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) ∨
      ∃ p ∈ secondCircle, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) Q
        (⟨p, (((standardDenom p / 6 : ℝ) : ℂ) * Complex.I, (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, Slice) Slice) := by
    intro v hv
    have hoval : ∀ θ, ((ovalPoint θ, (0 : ℝ)) : Slice) ∈ ovalPart := fun θ => by
      show -1 < (ovalPoint θ).re
      rw [re_ovalPoint]
      linarith [(ovalRe_mem θ).1]
    rw [hHf] at hv
    rcases hv with hv | hv
    · right
      obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := hNc.subset (N₁.proj_mem_carrier_of_mem_framing hv)
      obtain ⟨w, -, -, rfl⟩ := (hN.mem_framing v ⟨_, hoval θ, hθ⟩).1 hv
      have hw : ((w, (0 : ℝ)) : Slice) = (ovalPoint θ, (0 : ℝ)) :=
        (hinj.comp secondMap_injective) hθ.symm
      obtain ⟨p, hp, hpe⟩ : secondMap (w, 0) ∈ Φ '' secondCircle := by
        rw [hΦB, hw]
        exact mem_image_of_mem _ ⟨θ, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [tangentMap_comp_slice hq hΦ, hdB p hp, hpe, tangentMap_comp_slice hq contDiff_secondMap,
        fderiv_secondMap_normal]
    · left
      obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := hMc.subset (M.proj_mem_carrier_of_mem_framing hv)
      obtain ⟨w, -, -, rfl⟩ := (hM.mem_framing v ⟨_, hoval θ, hθ⟩).1 hv
      have hw : ((w, (0 : ℝ)) : Slice) = (ovalPoint θ, (0 : ℝ)) := hinj hθ.symm
      obtain ⟨p, hp, hpe⟩ : ((w, (0 : ℝ)) : Slice) ∈ Φ '' firstCircle := by
        rw [hΦA, hw]
        exact ⟨θ, rfl⟩
      exact ⟨p, hp, by rw [tangentMap_comp_slice hq hΦ, hdA p hp, hpe]⟩
  -- the isotopy to the standard chart
  obtain ⟨τ, g, hτ, hg, hgQ⟩ := exists_isotopy_standardChart hQ (hinj.comp hΦinj) hQimm
  obtain ⟨hτA, hτB, s, hτd⟩ := exists_of_eq_or_eq_mirror hτ
  obtain ⟨K, hK⟩ := H.exists_isMappedTo g.symm
  refine (A.ignoresFraming_iff_of_isMappedTo hg.symm hK).2 ?_
  have hsymm : ∀ p, ‖p‖ < 4 → g.symm (Q p) = standardChart (τ p) := fun p hp => by
    rw [← hgQ p hp, g.symm_apply_apply]
  have hKc : K.carrier = standardChart '' firstCircle ∪ standardChart '' secondCircle := by
    rw [OrientedFramedLink.carrier_eq_image hK, hHc, image_image,
      image_congr fun p hp => hsymm p (norm_lt_of_mem_circles hp), image_union,
      ← image_image standardChart τ, ← image_image standardChart τ, hτA, hτB]
  have hvec : ∀ p ∈ firstCircle ∪ secondCircle, ∀ u : Slice,
      tangentMap (𝓡 3) (𝓡 3) g.symm (tangentMap 𝓘(ℝ, Slice) (𝓡 3) Q
        (⟨p, u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) standardChart
        (⟨τ p, τ u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := by
    intro p hp u
    have he : (g.symm : S3 → S3) ∘ Q =ᶠ[𝓝 p] standardChart ∘ τ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (norm_lt_of_mem_circles hp)] with y hy using hsymm y hy
    have h1 := congrFun (tangentMap_comp (g.symm.contMDiff.mdifferentiable (by simp))
      (hQ.mdifferentiable (by simp))) (⟨p, u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)
    have h2 := tangentMap_comp_slice contMDiff_standardChart τ.contDiff p u
    rw [τ.fderiv] at h2
    refine h1.symm.trans (Eq.trans ?_ h2)
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, Slice) (𝓡 3) (g.symm ∘ Q) p u =
      mfderiv 𝓘(ℝ, Slice) (𝓡 3) (standardChart ∘ τ) p u
    rw [he.mfderiv_eq]
    rfl
  have hsphere : ∀ (x u : Slice), sphereVec (tangentMap 𝓘(ℝ, Slice) (𝓡 3) standardChart
      (⟨x, u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) = chartDiff standardChart x u := fun x u =>
    sphereVec_tangentMap isOpen_univ contMDiff_standardChart.contMDiffOn (mem_univ x) u
  have hplane : ∀ {x : Slice}, (x ∈ firstCircle →
      ¬((standardChart x : E4) 0 = 0 ∧ (standardChart x : E4) 1 = 0)) ∧ (x ∈ secondCircle →
      ¬((standardChart x : E4) 2 = 0 ∧ (standardChart x : E4) 3 = 0)) := fun {x} =>
    ⟨fun hx h => SphereLink.not_both_planes (ne_zero_of_mem_unit_sphere _)
      (standardChart_image_firstCircle.subset (mem_image_of_mem _ hx)) h,
    fun hx h => SphereLink.not_both_planes (ne_zero_of_mem_unit_sphere _) h
      (standardChart_image_secondCircle.subset (mem_image_of_mem _ hx))⟩
  refine A.ignoresFraming_of_carrier_eq_greatCircles ?_
    (a := EuclideanSpace.single 3 1) (b := s • EuclideanSpace.single 1 1)
    (by simp) (by simp) (by simp) (by simp) ?_ ?_
  · rw [hKc, standardChart_image_firstCircle, standardChart_image_secondCircle]
    rfl
  all_goals
    intro v hv h2 h3
    rw [← hK.2] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    rcases hframe v' hv' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨hd, hu, -⟩ := hτd p
    rw [hvec p (.inl hp), hu, hsphere, ← hd]
    exact chartDiff_standardChart_first (hτA ▸ mem_image_of_mem τ hp)
  · rw [hvec p (.inr hp)] at h2 h3
    exact absurd ⟨h2, h3⟩ ((hplane.2) (hτB ▸ mem_image_of_mem τ hp))
  · rw [hvec p (.inl hp)] at h2 h3
    exact absurd ⟨h2, h3⟩ ((hplane.1) (hτA ▸ mem_image_of_mem τ hp))
  · obtain ⟨hd, -, hu⟩ := hτd p
    rw [hvec p (.inr hp), hu, hsphere, map_smul, ← hd,
      chartDiff_standardChart_second (hτB ▸ mem_image_of_mem τ hp)]

end Theory

end Lasagna

end
