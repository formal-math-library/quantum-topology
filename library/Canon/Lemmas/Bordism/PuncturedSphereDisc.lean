/-
`S² × D²` less a ball as a bordism from the three-sphere to `S² × S¹`.
-/
import Canon.Lemmas.Bordism.SphereDiscExchange
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Bordism.StableInvariance.SphereDisc
import Canon.Lemmas.Bordism.StableInvariance.TorusCollar
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# `S² × D²` less a ball

`S² × D²` embeds in the interior of `D³ × S¹`: a shell times the circle is `S²` times an annulus,
and the annulus contains a disc.  Cutting `D³ × S¹` along the boundary of the embedded copy gives
`S² × D²` as a bordism from the empty manifold to `S² × S¹`, and removing a ball gives the
punctured `S² × D²` as a bordism from the three-sphere.

## Main results

* `BordismB.exists_puncturedSphereDisc`: it exists.
-/

open Set Function Filter Topology Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace SphereDiscModel

theorem isLocalDiffeomorphAt_exchange {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ exchange p := by
  obtain ⟨A, hA, -⟩ := Manifold.preservesAt_meridianSwap hp
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with y hy
    exact contMDiffAt_exchange hy
  · rw [show (mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchange p : _ → _) = A from
      funext fun v => (hA v).symm]
    exact A.bijective

/-- The inverse of the exchange is a local diffeomorphism which preserves orientation. -/
theorem exchangeInv_spec
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)} (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ exchangeInv q ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) exchangeInv q := by
  have hL := isLocalDiffeomorphAt_exchange (exchangeInv_fst_ne hq)
  have hsrc : q ∈ hL.localInverse.source := by
    have := hL.localInverse_mem_source
    rwa [exchange_exchangeInv hq] at this
  have hleft : hL.localInverse q = exchangeInv q := by
    have := hL.localInverse_left_inv hL.localInverse_mem_target
    rwa [exchange_exchangeInv hq] at this
  have hLi : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ hL.localInverse q := by
    have := hL.localInverse_isLocalDiffeomorphAt
    rwa [exchange_exchangeInv hq] at this
  have hne : ∀ᶠ y in 𝓝 q, hL.localInverse y = exchangeInv y := by
    filter_upwards [hL.localInverse.open_source.mem_nhds hsrc,
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq,
      hLi.contMDiffAt.continuousAt.preimage_mem_nhds ((isOpen_ne_fun continuous_fst
        continuous_const).mem_nhds (show (hL.localInverse q).1 ≠ 0 from
          hleft.symm ▸ exchangeInv_fst_ne hq))] with y h1 h2 h3
    exact injOn_exchange h3 (exchangeInv_fst_ne h2)
      ((hL.localInverse_right_inv h1).trans (exchange_exchangeInv h2).symm)
  have hd : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ exchangeInv q :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hLi hne
  refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.preservesAt_meridianSwap (exchangeInv_fst_ne hq)) ?_
    ((contMDiffAt_exchange (exchangeInv_fst_ne hq)).mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp))⟩
  refine (Manifold.Orientation.preservesAt_id _ q).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq] with y hy
  exact (exchange_exchangeInv hy).symm

/-- A point of the plane of norm `1 / 2`. -/
def discCentre : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 / 2)

/-- Translation by the centre after scaling by `1 / 8`. -/
def discMap (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  discCentre + (1 / 8 : ℝ) • v

theorem discMap_spec (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ discMap v ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        discMap v := by
  have hf : fderiv ℝ discMap v = (1 / 8 : ℝ) • ContinuousLinearMap.id ℝ _ :=
    (((hasFDerivAt_id v).const_smul (1 / 8 : ℝ)).const_add discCentre).fderiv
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y =>
      ((contDiff_const.add (contDiff_id.const_smul (1 / 8 : ℝ))).contMDiff).contMDiffAt) ?_,
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_⟩
  · rw [mfderiv_eq_fderiv, hf]
    exact (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 8) (by norm_num)).bijective
  · rw [hf]
    show 0 < LinearMap.det ((1 / 8 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity

/-- The collar `(t, (u, θ)) ↦ (u, (1 + t) θ)` of the boundary of `S² × D²`. -/
def collar (q : ℝ × SphereCircle.manifold.carrier) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  exchange (torusCollar q)

theorem collar_eq {q : ℝ × SphereCircle.manifold.carrier} (hq : -1 < q.1) :
    collar q = ((SphereCircle.prod q.2).1, (1 + q.1) • circleVector (SphereCircle.prod q.2).2) := by
  have hn : ‖Manifold.radial (q.1, (SphereCircle.prod q.2).1)‖ = 1 + q.1 := Manifold.norm_radial hq
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (Schoenflies.sphereRetraction 2 (Manifold.radial (q.1, (SphereCircle.prod q.2).1)) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [Schoenflies.coe_sphereRetraction (by rw [← norm_ne_zero_iff, hn]; linarith), hn,
      Manifold.radial, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  · show ‖Manifold.radial _‖ • circleVector (SphereCircle.prod q.2).2 = _
    rw [hn]

end SphereDiscModel

open SphereDiscModel

/-- **A punctured `S² × D²` exists**, and with it a filling of the three-sphere by the ball
removed. -/
theorem exists_puncturedSphereDisc :
    ∃ (_ : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.sphere 3))
      (P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold)
      (ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 4))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞),
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P ι ∧
        closedBall 0 1 ⊆ Φ.source ∧
        Φ '' closedBall 0 1 ⊆ univ ×ˢ ball 0 1 ∧
        range ι = (univ ×ˢ closedBall 0 1) \ Φ '' ball 0 1 ∧
        (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ι (P.inEnd z) = Φ (z : EuclideanSpace ℝ (Fin 4))) ∧
        ∀ y, ι (P.outEnd y) = ((SphereCircle.prod y).1,
          Complex.orthonormalBasisOneI.repr ((SphereCircle.prod y).2 : ℂ)) := by
  obtain ⟨A, ιA, hAi, hAs, hAu, hAo, hAr, -⟩ := exists_thickenedCircle
  have hA : IsDomain ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) A ιA :=
    ⟨hAi, hAs, hAu, hAo⟩
  obtain ⟨σ, -, hσd, hσi, -, hσr, hσo, -⟩ := Manifold.exists_neckShrink (n := 1) one_pos
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map id (discMap ∘ σ)
  have hσn : ∀ v, ‖σ v‖ < 2 := fun v => mem_ball_zero_iff.1 (hσr.subset ⟨_, rfl⟩)
  have hc : ‖discCentre‖ = 1 / 2 := by simp [discCentre]
  have hw : ∀ q, 0 < ‖(a q).2‖ ∧ ‖(a q).2‖ < 1 := fun q => by
    have h1 : ‖(1 / 8 : ℝ) • σ q.2‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hσn q.2]
    have h2 := norm_add_le discCentre ((1 / 8 : ℝ) • σ q.2)
    have h3 := norm_sub_norm_le discCentre (-((1 / 8 : ℝ) • σ q.2))
    rw [norm_neg, sub_neg_eq_add] at h3
    show 0 < ‖discCentre + _‖ ∧ ‖discCentre + _‖ < 1
    constructor <;> linarith
  have hane : ∀ q, (a q).2 ≠ 0 := fun q => norm_pos_iff.1 (hw q).1
  have had : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ a := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1)
      (IsLocalDiffeomorphAt.comp _ _ (hσd q.2) (discMap_spec _).1)
  have hai : Injective a := injective_id.prodMap
    (((add_right_injective discCentre).comp
      (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 8 : ℝ) ≠ 0))).comp hσi)
  -- the embedding into `D³ × S¹`
  let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 3) × Circle := exchangeInv ∘ a
  have hGd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ G := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (had q) (exchangeInv_spec (hane q)).1
  have hGo : ∀ q, ((Manifold.sphereOrientation 2).prod
      (Manifold.Orientation.euclidean 2)).PreservesAt
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) G q := fun q => by
    refine Manifold.Orientation.PreservesAt.comp (exchangeInv_spec (hane q)).2
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.PreservesAt.comp (discMap_spec _).2 (hσo q.2)
          ((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp))
          ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))) mdifferentiableAt_id
        (((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp)).comp q.2
          ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))))
      ((exchangeInv_spec (hane q)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((had q).contMDiffAt.mdifferentiableAt (by simp))
  have hGi : Injective G := fun p q e => hai
    (by rw [← exchange_exchangeInv (hane p), ← exchange_exchangeInv (hane q)]
        exact congrArg exchange e)
  have hGr : ∀ q, range ιA ∈ 𝓝 (G q) := fun q => by
    rw [hAr]
    refine mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨?_, mem_univ _⟩)
      (prod_mono ball_subset_closedBall subset_rfl)
    rw [mem_ball_zero_iff, show G q = exchangeInv (a q) from rfl, norm_exchangeInv_fst]
    exact (hw q).2
  have : Nonempty A.carrier := by
    obtain ⟨w, -⟩ := mem_of_mem_nhds (hGr (⟨EuclideanSpace.single 0 1, by simp⟩, 0))
    exact ⟨w⟩
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → A.carrier :=
    invFun ιA ∘ G
  have hιF : ∀ q, ιA (F q) = G q := fun q => invFun_eq (mem_of_mem_nhds (hGr q) : G q ∈ range ιA)
  have hιd : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ ιA (F q) := fun q =>
    hA.isLocalDiffeomorphAt (by rw [hιF]; exact hGr q)
  have hFd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F := fun q => by
    have h1 := Manifold.invFun_eventuallyEq_localInverse (hιd q) hAi
    rw [hιF] at h1
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := (hιd q).localInverse ∘ G) (IsLocalDiffeomorphAt.comp _ _ (hGd q) ?_) ?_
    · have h2 := (hιd q).localInverse_isLocalDiffeomorphAt
      rwa [hιF] at h2
    · exact ((hGd q).contMDiffAt.continuousAt.eventually h1).mono fun z hz => hz.symm
  have hFi : Injective F := fun p q e => hGi (by rw [← hιF p, ← hιF q, e])
  have hFo : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      A.orientation F := fun q =>
    Manifold.Orientation.PreservesAt.of_comp_left (hAo _)
      ((hGo q).congr_of_eventuallyEq (Eventually.of_forall fun z => (hιF z).symm))
      (hAs.mdifferentiableAt (by simp)) ((hFd q).contMDiffAt.mdifferentiableAt (by simp))
  have hFe : IsOpenEmbedding F := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hFd.contMDiff.continuous hFi hFd.isOpenMap
  have hbF : ∀ q, F q ∉ (𝓡∂ 4).boundary A.carrier := fun q hq =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hFd q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) hq
  -- cut along the boundary of the disc bundle
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q => min (‖q.2‖ - 1) 1
  let g : A.carrier → ℝ := Function.extend F f fun _ => 1
  let K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    univ ×ˢ closedBall 0 2
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 2)
  have hgF : ∀ q, g (F q) = min (‖q.2‖ - 1) 1 := fun q => hFi.extend_apply _ _ q
  have hf : ∀ q ∉ K, f q = 1 := fun q hq => by
    simp only [K, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff, not_le] at hq
    exact min_eq_right (by linarith)
  have hg1 : ∀ x ∉ F '' K, g x = 1 := fun x hx => by
    by_cases hr : x ∈ range F
    · obtain ⟨p, rfl⟩ := hr
      exact (hgF p).trans (hf p fun hp => hx ⟨p, hp, rfl⟩)
    · exact Function.extend_apply' _ _ _ hr
  have hgc : Continuous g := hFe.continuous_extend_const (by fun_prop) hK hf
  have hmin : ∀ {b : ℝ}, |min (b - 1) 1| < 1 / 2 → |b - 1| < 1 / 2 := fun {b} hb => by
    rcases le_total (b - 1) 1 with h1 | h1
    · rwa [min_eq_left h1] at hb
    · rw [min_eq_right h1] at hb
      norm_num at hb
  have hlt : ∀ {p : ℝ × SphereCircle.manifold.carrier}, |p.1| < 1 / 2 → -1 < p.1 :=
    fun hp => by linarith [(abs_lt.1 hp).1]
  have hne : ∀ {p : ℝ × SphereCircle.manifold.carrier}, |p.1| < 1 / 2 →
      Manifold.radial (p.1, (SphereCircle.prod p.2).1) ≠ 0 := fun {p} hp e => by
    have := Manifold.norm_radial (p := (p.1, (SphereCircle.prod p.2).1)) (hlt hp)
    rw [e, norm_zero] at this
    linarith [hlt hp]
  have hcd : ∀ p : ℝ × SphereCircle.manifold.carrier, |p.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 2).prod (𝓡 2)) ∞ collar p ∧
        (Manifold.lineOrientation.prod SphereCircle.manifold.orientation).PreservesAt
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) collar p :=
    fun p hp => by
      have hd := IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorphAt_torusCollar (hlt hp)) (isLocalDiffeomorphAt_exchange (hne hp))
      exact ⟨hd, Manifold.Orientation.PreservesAt.comp (Manifold.preservesAt_meridianSwap (hne hp))
        (preservesAt_torusCollar (hlt hp))
        ((contMDiffAt_exchange (hne hp)).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_torusCollar (hlt hp)).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨ε, hε, hav⟩ := exists_collar_avoid A
    A.isLocalDiffeomorph_outCollar.contMDiff.continuous (fun y => outEnd_mem_boundary A y)
    (hK.image hFd.contMDiff.continuous).isClosed (fun x ⟨p, _, hp⟩ => hp ▸ hbF p)
  obtain ⟨W₁, -, j, -, -, hj, -, hr, -, hjout, -, -, -⟩ :=
    exists_cut (L := SphereCircle.manifold) A (F ∘ collar) g (δ := 1 / 2) (by norm_num) hgc
      (fun p hp => IsLocalDiffeomorphAt.comp _ _ (hcd p hp).1 (hFd _))
      (fun p hp q hq e => injOn_torusCollar (hlt hp) (hlt hq)
        (injOn_exchange (hne hp) (hne hq) (hFi e)))
      (fun p hp => Manifold.Orientation.PreservesAt.comp (hFo _) (hcd p hp).2
        ((hFd _).contMDiffAt.mdifferentiableAt (by simp))
        ((hcd p hp).1.contMDiffAt.mdifferentiableAt (by simp)))
      (fun p hp => by
        show g (F (collar p)) = p.1
        rw [hgF, collar_eq (hlt hp), norm_smul, norm_circleVector, mul_one,
          Real.norm_of_nonneg (by linarith [hlt hp]), add_sub_cancel_left,
          min_eq_left (by linarith [(abs_lt.1 hp).2])])
      (fun x hx => by
        obtain ⟨q, -, rfl⟩ : x ∈ F '' K := by
          by_contra h'
          rw [hg1 x h'] at hx
          norm_num at hx
        rw [hgF] at hx
        have hn := hmin hx
        have hq : q.2 ≠ 0 := fun e => by rw [e, norm_zero] at hn; norm_num at hn
        obtain ⟨y, hy⟩ := exists_torusCollar_eq (exchangeInv_fst_ne hq)
        rw [norm_exchangeInv_fst] at hy
        exact ⟨(‖q.2‖ - 1, y), hn,
          congrArg F ((congrArg exchange hy).trans (exchange_exchangeInv hq))⟩)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩
      ⟨ε, hε, fun p hp => by rw [hg1 _ (hav p hp)]; norm_num⟩
  have hrange : range j = F '' (univ ×ˢ closedBall 0 1) := by
    rw [hr]
    ext x
    refine ⟨fun (hx : g x ≤ 0) => ?_, ?_⟩
    · obtain ⟨q, -, rfl⟩ : x ∈ F '' K := by
        by_contra h'
        rw [hg1 x h'] at hx
        norm_num at hx
      rw [hgF] at hx
      refine ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
      rcases min_le_iff.1 hx with h1 | h1 <;> linarith
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hq
      show g (F q) ≤ 0
      rw [hgF]
      exact min_le_of_left_le (by linarith)
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let κ : W₁.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    invFun F ∘ j
  have hκ : F ∘ κ = j := funext fun w => invFun_eq (by
    obtain ⟨q, -, hq⟩ := hrange.subset ⟨w, rfl⟩
    exact ⟨q, hq⟩)
  have hW : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      W₁ κ := IsDomain.lift (F := F) (by rwa [hκ]) hFi hFd hFo
  have hκr : range κ = univ ×ˢ closedBall 0 1 := by
    have := hrange
    rw [← hκ, range_comp] at this
    exact hFi.image_injective this
  have hκout : ∀ y, κ (W₁.outEnd y) =
      ((SphereCircle.prod y).1, circleVector (SphereCircle.prod y).2) := fun y => hFi (by
    rw [show F (κ (W₁.outEnd y)) = j (W₁.outEnd y) from congrFun hκ _, hjout]
    show F (collar (0, y)) = _
    rw [collar_eq (by norm_num), add_zero, one_smul])
  -- puncture
  obtain ⟨Φ, hΦs, hΦo, hΦr⟩ := Manifold.exists_sphereDiscBall
  have hΦd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ Φ := fun v =>
    ⟨Φ, hΦs.symm ▸ mem_univ v, fun _ _ => rfl⟩
  have hΦi : Injective Φ := fun v w e => Φ.toPartialEquiv.injOn
    (hΦs.symm ▸ mem_univ v) (hΦs.symm ▸ mem_univ w) e
  have hκn : ∀ v, range κ ∈ 𝓝 (Φ v) := fun v => by
    rw [hκr]
    refine mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, ?_⟩)
      (prod_mono subset_rfl ball_subset_closedBall)
    rw [mem_ball_zero_iff]
    linarith [hΦr v]
  have : Nonempty W₁.carrier := by
    obtain ⟨w, -⟩ := mem_of_mem_nhds (hκn 0)
    exact ⟨w⟩
  let c : EuclideanSpace ℝ (Fin 4) → W₁.carrier := invFun κ ∘ Φ
  have hκc : ∀ v, κ (c v) = Φ v := fun v => invFun_eq (mem_of_mem_nhds (hκn v) : Φ v ∈ range κ)
  have hκd : ∀ v, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ κ (c v) := fun v =>
    hW.isLocalDiffeomorphAt (by rw [hκc]; exact hκn v)
  have hcd' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ c := fun v => by
    have h1 := Manifold.invFun_eventuallyEq_localInverse (hκd v) hW.1
    rw [hκc] at h1
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := (hκd v).localInverse ∘ Φ) (IsLocalDiffeomorphAt.comp _ _ (hΦd v) ?_) ?_
    · have h2 := (hκd v).localInverse_isLocalDiffeomorphAt
      rwa [hκc] at h2
    · exact ((hΦd v).contMDiffAt.continuousAt.eventually h1).mono fun z hz => hz.symm
  have hci : Injective c := fun v w e => hΦi (by rw [← hκc v, ← hκc w, e])
  have hco : (Manifold.Orientation.euclidean 4).Preserves W₁.orientation c := fun v =>
    Manifold.Orientation.PreservesAt.of_comp_left (hW.2.2.2 _)
      ((hΦo v).congr_of_eventuallyEq (Eventually.of_forall fun z => (hκc z).symm))
      (hW.2.1.mdifferentiableAt (by simp)) ((hcd' v).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨B, P, ⟨-, i, hi, hir, hiin, hiout⟩, -⟩ := exists_filling_puncture (by norm_num)
    (show W₁.IsBall c from ⟨hcd', hci, hco⟩)
  have himg : ∀ s : Set (EuclideanSpace ℝ (Fin 4)), κ '' (c '' s) = Φ '' s := fun s => by
    rw [image_image]
    exact image_congr fun v _ => hκc v
  refine ⟨B, P, κ ∘ i, Φ, hi.comp_left hW.1 hW.2.1 hW.2.2.1 hW.2.2.2, ?_, ?_, ?_, fun z => ?_,
    fun y => ?_⟩
  · rw [hΦs]
    exact subset_univ _
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith [hΦr v])⟩
  · rw [range_comp, hir, compl_eq_univ_sdiff, image_sdiff hW.1, image_univ, hκr, himg]
  · exact (congrArg κ (hiin z)).trans (hκc _)
  · exact (congrArg κ (hiout y)).trans (hκout y)

end BordismB
