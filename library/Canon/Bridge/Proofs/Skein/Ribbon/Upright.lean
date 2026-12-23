/-
Making the coupons of a graph in space point upwards.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.CouponShrink

/-!
# Upright charts

Let a neighbourhood of a closed graph be embedded in space, keeping orientations. Near the centres
of the coupons space is turned by a diffeomorphism, by the disc theorem, so that the coupons point
upwards there. Then the coupons are shrunk about their centres by an isotopy of the manifold
supported in the neighbourhood, and space is squeezed into the open cube coordinatewise. The
result is a chart in which the graph is upright.

## Main results

* `RibbonSkein.OtherBridge.exists_turn`: turning space at finitely many points.
* `RibbonSkein.OtherBridge.exists_upright_chart`: an upright chart from an embedding in space.
-/

noncomputable section

open Set Filter Function Module
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open Canon Canon.GraphSplitting
open RibbonGraphB (unitSquare)

universe v u

namespace RibbonSkein.OtherBridge

/-- A nonzero vector is turned upwards by a linear map with positive determinant. -/
theorem exists_det_pos_upwards {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) :
    ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < LinearMap.det A.toLinearMap ∧ 0 < A d 2 := by
  set P : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  by_cases hh : d 0 = 0 ∧ d 1 = 0
  · rcases lt_trichotomy (d 2) 0 with h | h | h
    · refine ⟨(P 0).smulRight !₂[1, 0, 0] + (P 1).smulRight !₂[0, -1, 0] +
        (P 2).smulRight !₂[0, 0, -1], ?_, ?_⟩
      · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
          Matrix.det_fin_three]
        simp [LinearMap.toMatrix_apply, P]
      · simp [P, h]
    · exact absurd (by ext l; fin_cases l <;> simp [hh.1, hh.2, h]) hd
    · exact ⟨ContinuousLinearMap.id ℝ _, by simp, by simpa using h⟩
  · set t := (1 - d 2) / (d 0 ^ 2 + d 1 ^ 2)
    have hne : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := fun h => hh
      ⟨by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)],
        by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]⟩
    refine ⟨(P 0).smulRight !₂[1, 0, t * d 0] + (P 1).smulRight !₂[0, 1, t * d 1] +
      (P 2).smulRight !₂[0, 0, 1], ?_, ?_⟩
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, P]
    · simp [P]
      have : d 0 * (t * d 0) + d 1 * (t * d 1) + d 2 = 1 := by
        simp only [t]
        field_simp
        ring
      linarith

/-- Space is turned by a diffeomorphism, keeping orientations, so that given vectors at finitely
many points go to vectors that point upwards. -/
theorem exists_turn {ι : Type*} [Finite ι] {z : ι → EuclideanSpace ℝ (Fin 3)}
    (hz : Injective z) {d : ι → EuclideanSpace ℝ (Fin 3)} (hd : ∀ i, d i ≠ 0) :
    ∃ g, IsCompactlyIsotopicToId (𝓡 3) g ∧ ∀ i, 0 < fderiv ℝ g (z i) (d i) 2 := by
  choose A hA hAd using fun i => exists_det_pos_upwards (hd i)
  have hj : ∀ (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (c) (x),
      HasFDerivAt (fun x => c + B x) B x := fun B c x => B.hasFDerivAt.const_add c
  have hdiff : ∀ (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < LinearMap.det B.toLinearMap → ∀ c : EuclideanSpace ℝ (Fin 3),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => c + B x) 0 ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun x => c + B x) 0 := fun B hB c => by
    have hp : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun x => c + B x) 0 := by
      rw [preservesOrientationAt_iff_det_pos, (hj B c 0).fderiv]
      exact hB
    exact ⟨isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_const.add B.contDiff).contMDiff.contMDiffOn (mem_univ _) hp.bijective, hp⟩
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (n := 3) (by norm_num)
    (o := standardOrientation 3) (p := euclideanOrientation 3)
    (j := fun i x => z i + ContinuousLinearMap.id ℝ _ x) (j' := fun i x => z i + A i x)
    (fun i => (hdiff _ (by simp) _).1) (fun i => (hdiff _ (hA i) _).1)
    (fun i => (hdiff _ (by simp) _).2) (fun i => (hdiff _ (hA i) _).2)
    (fun a b h => hz (by simpa using h)) (fun a b h => hz (by simpa using h))
  refine ⟨g, hg, fun i => ?_⟩
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := id hg
  have hgd : Differentiable ℝ g :=
    hΦ ▸ ((Φ 1).contMDiff.contDiff.differentiable (by simp))
  have h : HasFDerivAt (g ∘ fun x => z i + ContinuousLinearMap.id ℝ _ x)
      ((fderiv ℝ g (z i)).comp (ContinuousLinearMap.id ℝ _)) 0 :=
    HasFDerivAt.comp _ (by simpa using (hgd (z i)).hasFDerivAt) (hj _ _ 0)
  have := h.unique ((hj (A i) (z i) 0).congr_of_eventuallyEq (hgerm i))
  rw [ContinuousLinearMap.comp_id] at this
  rw [this]
  exact hAd i

/-- The coordinate squeeze of space into the open cube. -/
def cubeSqueeze : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  coordMap fun _ x => 1 / 2 + squashTo 0 1 x / 6

theorem contDiff_cubeSqueeze_coord :
    ContDiff ℝ ∞ fun x : ℝ => 1 / 2 + squashTo 0 1 x / 6 :=
  contDiff_const.add (contDiff_squashTo.div_const 6)

theorem deriv_cubeSqueeze_coord_pos (x : ℝ) :
    0 < deriv (fun x : ℝ => 1 / 2 + squashTo 0 1 x / 6) x := by
  rw [deriv_const_add, deriv_div_const]
  exact div_pos (deriv_squashTo_pos one_pos x) (by norm_num)

theorem contDiff_cubeSqueeze : ContDiff ℝ ∞ cubeSqueeze :=
  contDiff_coordMap fun _ => contDiff_cubeSqueeze_coord

theorem injective_cubeSqueeze : Injective cubeSqueeze :=
  injective_coordMap fun _ _ _ h =>
    squashTo_injective (a := 0) one_pos (by simpa using h)

theorem cubeSqueeze_mem (x : EuclideanSpace ℝ (Fin 3)) :
    Knot.coords3 (cubeSqueeze x) ∈ RibbonGraphB.openCube := by
  have h : ∀ l, cubeSqueeze x l ∈ Ioo (0 : ℝ) 1 := fun l => by
    have := abs_lt.1 (abs_squashTo_lt (a := 0) le_rfl one_pos (x l))
    simp only [cubeSqueeze, coordMap_apply, mem_Ioo]
    constructor <;> linarith
  rw [Knot.coords3_apply]
  exact ⟨⟨h 0, h 1⟩, h 2⟩

theorem preservesOrientationAt_cubeSqueeze (x : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) cubeSqueeze x :=
  preservesOrientationAt_coordMap (fun _ => contDiff_cubeSqueeze_coord) fun _ =>
    deriv_cubeSqueeze_coord_pos _

/-- The squeeze keeps the sign of the height of a vector. -/
theorem fderiv_cubeSqueeze_two_pos {x v : EuclideanSpace ℝ (Fin 3)} (h : 0 < v 2) :
    0 < fderiv ℝ cubeSqueeze x v 2 := by
  have hd : fderiv ℝ cubeSqueeze x v 2 =
      deriv (fun x : ℝ => 1 / 2 + squashTo 0 1 x / 6) (x 2) * v 2 := by
    have h1 : HasFDerivAt (fun y => cubeSqueeze y 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ cubeSqueeze x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp x
        (contDiff_cubeSqueeze.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => cubeSqueeze y 2)
        (deriv (fun x : ℝ => 1 / 2 + squashTo 0 1 x / 6) (x 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 3) => y 2) x
        ((contDiff_cubeSqueeze_coord.differentiable (by simp) (x 2)).hasDerivAt)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    simpa using DFunLike.congr_fun (h1.unique h2) v
  rw [hd]
  exact mul_pos (deriv_cubeSqueeze_coord_pos _) h

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- An embedding of an open set of the manifold in space, keeping orientations, gives a chart. -/
theorem exists_spaceChart [Nonempty M] {N : Set M} {D : M → EuclideanSpace ℝ (Fin 3)}
    (hN : IsOpen N) (hD : ContMDiffOn (𝓡 3) (𝓡 3) ∞ D N) (hinj : InjOn D N)
    (hpos : ∀ x ∈ N, PreservesOrientationAt o.toOther (standardOrientation 3) D x) :
    ∃ φ : SpaceChart o, N ⊆ φ.image ∧ ∀ x ∈ N, φ.inv x = Knot.coords3 (D x) := by
  have hinv : ∀ x ∈ N, map D (𝓝 x) = 𝓝 (D x) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn D N) (D x) := fun x hx =>
    map_nhds_and_contMDiffAt_invFunOn hN hD hinj hx (hpos x hx).bijective
  have hDN : IsOpen (D '' N) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hinv x hx).1]
    exact image_mem_map (hN.mem_nhds hx)
  have hleft := hinj.leftInvOn_invFunOn
  have hchart : ∀ p, Skein.ofCoords3 p ∈ D '' N →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (invFunOn D N ∘ Skein.ofCoords3) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt o
        (invFunOn D N ∘ Skein.ofCoords3) p := by
    rintro p ⟨x, hx, hxp⟩
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn D N) (Skein.ofCoords3 p) := hxp ▸ (hinv x hx).2
    refine ⟨h1.comp p (Skein.ofCoords3.contMDiff p), ?_⟩
    have h2 : PreservesOrientationAt (standardOrientation 3) o.toOther (invFunOn D N) (D x) :=
      (hpos x hx).of_comp_right ((preservesOrientationAt_id x).congr
        (eventually_of_mem (hN.mem_nhds hx) hleft)) ((hinv x hx).2.mdifferentiableAt (by simp))
        ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [hxp] at h2
    have h3 : PreservesOrientationAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).toOther
        (standardOrientation 3) Skein.ofCoords3 p := by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
        RibbonGraphB.preserves_ofCoords3 p
    exact (Manifold.Orientation.preservesAt_iff_other _ o _ p).2
      (PreservesOrientationAt.comp h2 h3 (h1.mdifferentiableAt (by simp))
        (Skein.ofCoords3.contMDiff (n := ∞) p |>.mdifferentiableAt (by simp)))
  let φ : SpaceChart o :=
    { nhd := Skein.ofCoords3 ⁻¹' (D '' N)
      chart := invFunOn D N ∘ Skein.ofCoords3
      isOpen_nhd := hDN.preimage Skein.ofCoords3.continuous
      contMDiffOn := fun p hp => (hchart p hp).1.contMDiffWithinAt
      injOn := fun p hp q hq h => RibbonGraphB.injective_ofCoords3
        ((invFunOn_eq (s := N) hp).symm.trans ((congrArg D h).trans (invFunOn_eq hq)))
      preservesAt := fun p hp => (hchart p hp).2 }
  refine ⟨φ, ?_, ?_⟩
  · intro x hx
    refine ⟨Knot.coords3 (D x), ?_, ?_⟩
    · rw [mem_preimage, Skein.ofCoords3_coords3]; exact mem_image_of_mem D hx
    · show invFunOn D N (Skein.ofCoords3 (Knot.coords3 (D x))) = x
      rw [Skein.ofCoords3_coords3, hleft hx]
  · intro x hx
    have hmem : Knot.coords3 (D x) ∈ Skein.ofCoords3 ⁻¹' (D '' N) := by
      rw [mem_preimage, Skein.ofCoords3_coords3]; exact mem_image_of_mem D hx
    refine Eq.trans (congrArg φ.inv ?_) (φ.inv_chart hmem)
    show x = invFunOn D N (Skein.ofCoords3 (Knot.coords3 (D x)))
    rw [Skein.ofCoords3_coords3, hleft hx]

variable [T2Space M] [SigmaCompactSpace M] {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [RightRigidCategory V]

/-- A closed graph that has a neighbourhood embedded in space, keeping orientations, is upright
in some chart. -/
theorem exists_upright_chart [Nonempty M]
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) {N : Set M}
    {D₀ : M → EuclideanSpace ℝ (Fin 3)} (hN : IsOpen N) (hTN : T.1.image ⊆ N)
    (hD : ContMDiffOn (𝓡 3) (𝓡 3) ∞ D₀ N) (hinj : InjOn D₀ N)
    (hpos : ∀ x ∈ N, PreservesOrientationAt o.toOther (standardOrientation 3) D₀ x) :
    ∃ φ : SpaceChart o, IsUprightIn φ T := by
  classical
  have hmem : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∈ N := fun c q hq =>
    hTN (coupon_mem_image c (unitSquare_eq ▸ hq))
  set c₀ : ℝ × ℝ := (1 / 2, 1 / 2)
  have hc₀ : c₀ ∈ Icc (0 : ℝ × ℝ) 1 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [c₀]
  set O : Fin T.1.numCoupons → Set (ℝ × ℝ) := fun c => T.1.coupon c ⁻¹' N
  have hO : ∀ c, IsOpen (O c) := fun c => hN.preimage (T.1.smooth_coupon c).continuous
  have hDc : ∀ c, ContDiffOn ℝ ∞ (D₀ ∘ T.1.coupon c) (O c) := fun c =>
    contMDiffOn_iff_contDiffOn.1 (hD.comp (T.1.smooth_coupon c).contMDiffOn fun q hq => hq)
  have hcomp : ∀ c, fderiv ℝ (D₀ ∘ T.1.coupon c) c₀ (0, 1) ≠ 0 := fun c h => by
    have hx := hmem c c₀ hc₀
    have e := mfderiv_comp c₀ ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
      ((T.1.smooth_coupon c c₀).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    have h' := (DFunLike.congr_fun e (0, 1)).symm.trans h
    have h0 := (T.1.immersed_coupon c c₀ hc₀) (a₁ := ((0 : ℝ), (1 : ℝ))) (a₂ := 0)
      (((hpos _ hx).bijective.1 (h'.trans (map_zero _).symm)).trans (map_zero _).symm)
    simp at h0
  obtain ⟨g, hg, hgup⟩ := exists_turn (z := fun c => D₀ (T.1.coupon c c₀))
    (d := fun c => fderiv ℝ (D₀ ∘ T.1.coupon c) c₀ (0, 1))
    (fun a b h => congrArg Prod.fst (T.1.injOn_coupon (x₁ := (a, c₀)) hc₀ (x₂ := (b, c₀)) hc₀
      (hinj (hmem a c₀ hc₀) (hmem b c₀ hc₀) h))) hcomp
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := id hg
  have hgs : ContDiff ℝ ∞ g := hΦ ▸ (Φ 1).contMDiff.contDiff
  have hginj : Injective g := hΦ ▸ (Φ 1).injective
  set G := cubeSqueeze ∘ g with hGdef
  have hGs : ContDiff ℝ ∞ G := contDiff_cubeSqueeze.comp hgs
  set D₁ := G ∘ D₀
  have hD₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ D₁ N := hGs.contMDiff.comp_contMDiffOn hD
  have hD₁pos : ∀ x ∈ N, PreservesOrientationAt o.toOther (standardOrientation 3) D₁ x :=
    fun x hx => PreservesOrientationAt.comp
      (PreservesOrientationAt.comp (preservesOrientationAt_cubeSqueeze _)
        (hg.isOrientationPreserving (o := standardOrientation 3) _)
        (contDiff_cubeSqueeze.differentiable (by simp) _).mdifferentiableAt
        (hgs.differentiable (by simp) _).mdifferentiableAt)
      (hpos x hx) (hGs.differentiable (by simp) _).mdifferentiableAt
      ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
  have hf : ∀ c, ContDiffOn ℝ ∞ (D₁ ∘ T.1.coupon c) (O c) := fun c => hGs.comp_contDiffOn (hDc c)
  -- the coupons point upwards near their centres
  have hup : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      0 < fderiv ℝ (D₁ ∘ T.1.coupon c) (c₀ + μ • (p - c₀)) (0, 1) 2 := by
    refine eventually_all.2 fun c => isCompact_Icc.eventually_forall_of_forall_eventually
      fun p _ => ?_
    have h1 : 0 < fderiv ℝ (D₁ ∘ T.1.coupon c) c₀ (0, 1) 2 := by
      have hd := (((hDc c).contDiffAt ((hO c).mem_nhds (hmem c c₀ hc₀))).differentiableAt
        (by simp)).hasFDerivAt
      have h2 := (HasFDerivAt.comp c₀
        ((hGs.differentiable (by simp) (D₀ (T.1.coupon c c₀))).hasFDerivAt) hd).fderiv
      show 0 < fderiv ℝ (G ∘ (D₀ ∘ T.1.coupon c)) c₀ (0, 1) 2
      rw [h2, hGdef, fderiv_comp _ (contDiff_cubeSqueeze.differentiable (by simp) _)
        (hgs.differentiable (by simp) _)]
      exact fderiv_cubeSqueeze_two_pos (hgup c)
    have hcont : ContinuousAt (fun q => fderiv ℝ (D₁ ∘ T.1.coupon c) q (0, 1) 2) c₀ := by
      have := ((hf c).continuousOn_fderiv_of_isOpen (hO c) (by simp)).continuousAt
        ((hO c).mem_nhds (hmem c c₀ hc₀))
      exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt).comp
        ((this.clm_apply continuousAt_const))
    have h2 : Tendsto (fun x : ℝ × (ℝ × ℝ) => c₀ + x.1 • (x.2 - c₀)) (𝓝 (0, p)) (𝓝 c₀) := by
      have hc : Continuous fun x : ℝ × (ℝ × ℝ) => c₀ + x.1 • (x.2 - c₀) := by fun_prop
      simpa using hc.tendsto (0, p)
    exact h2.eventually (hcont.eventually_mem (isOpen_Ioi.mem_nhds h1))
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hup.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨σ, hσ, hσc⟩ := Canon.Skein.exists_shrink_coupons T.1 hN
    (fun c x ⟨q, hq, e⟩ => e ▸ hmem c q hq) hμ0 hμ1
  have hσm : MapsTo σ N N := hσ.mapsTo
  set D₂ := D₁ ∘ σ
  have hD₂ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ D₂ N := hD₁.comp hσ.contMDiff.contMDiffOn hσm
  have hD₂pos : ∀ x ∈ N, PreservesOrientationAt o.toOther (standardOrientation 3) D₂ x :=
    fun x hx => PreservesOrientationAt.comp (hD₁pos _ (hσm hx))
      (hσ.isCompactlyIsotopicToId.isOrientationPreserving (o := o.toOther) _)
      ((hD₁.contMDiffAt (hN.mem_nhds (hσm hx))).mdifferentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp))
  have hD₂inj : InjOn D₂ N := fun x hx y hy h =>
    hσ.bijective.1 (hinj (hσm hx) (hσm hy) (hginj (injective_cubeSqueeze h)))
  obtain ⟨φ, hφN, hφ⟩ := exists_spaceChart hN hD₂ hD₂inj hD₂pos
  refine ⟨φ, hTN.trans hφN, fun x hx => ?_, fun c q hq => ?_⟩
  · rw [hφ x (hTN hx)]
    exact cubeSqueeze_mem _
  have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 := unitSquare_eq ▸ hq
  rw [← fderiv_inv_coupon (hTN.trans hφN) c hq]
  -- on the square the shrunk coupon is the middle of the coupon
  set a : ℝ × ℝ → ℝ × ℝ := fun p => c₀ + μ • (p - c₀)
  have ha : a q ∈ Icc (0 : ℝ × ℝ) 1 := by
    have hcv : Convex ℝ (Icc (0 : ℝ × ℝ) 1) :=
      Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ (convex_Icc _ _).prod (convex_Icc _ _)
    exact hcv.add_smul_sub_mem hc₀ hq' ⟨hμ0.le, hμ1⟩
  have hfd : DifferentiableAt ℝ (D₂ ∘ T.1.coupon c) q :=
    ((contMDiffOn_iff_contDiffOn.1 (hD₂.comp (T.1.smooth_coupon c).contMDiffOn
      fun p hp => hp)).contDiffAt ((hO c).mem_nhds (hmem c q hq'))).differentiableAt (by simp)
  have had : HasFDerivAt a (μ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (((hasFDerivAt_id q).sub_const c₀).const_smul μ).const_add c₀
  have hf2 : HasFDerivAt ((D₁ ∘ T.1.coupon c) ∘ a)
      ((fderiv ℝ (D₁ ∘ T.1.coupon c) (a q)).comp (μ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
    HasFDerivAt.comp q (((hf c).contDiffAt ((hO c).mem_nhds (hmem c _ ha))).differentiableAt
      (by simp)).hasFDerivAt had
  have heq : EqOn (D₂ ∘ T.1.coupon c) ((D₁ ∘ T.1.coupon c) ∘ a) unitSquare := fun p hp => by
    simp only [D₂, Function.comp_apply, hσc c p (unitSquare_eq ▸ hp)]
    rfl
  have hfe := (uniqueDiffOn_unitSquare q hq).eq hfd.hasFDerivAt.hasFDerivWithinAt
    (hf2.hasFDerivWithinAt.congr heq (heq hq))
  have hev : φ.inv ∘ T.1.coupon c =ᶠ[𝓝 q] Knot.coords3 ∘ (D₂ ∘ T.1.coupon c) :=
    eventually_of_mem ((hO c).mem_nhds (hmem c q hq')) fun p hp => hφ _ hp
  rw [hev.fderiv_eq, ((Knot.coords3.hasFDerivAt).comp q hfd.hasFDerivAt).fderiv, hfe]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Knot.coords3_apply, Prod.smul_snd,
    smul_eq_mul]
  exact mul_pos hμ0 (hμ c q hq')

end RibbonSkein.OtherBridge
