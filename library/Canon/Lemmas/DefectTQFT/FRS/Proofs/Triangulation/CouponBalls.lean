/-
Balls around the coupons of a network.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponParam
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LineSign
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.CouponFamily
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Depth
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.LineShear
import Canon.Lemmas.HandleCalculus.LineField.Proofs.BoundaryField

/-!
# Balls around the coupons

The coupons of a network of the prescription have disjoint parametrised balls around them.  Those of
inner coupons are beyond the collar; in those of coupons on the boundary the line of depth `1` is
straight.

## Main definitions

* `DefectTQFT.FRS.Network.IsCouponBall N c G R`: the map `G` parametrises a ball around a coupon.

## Main results

* `DefectTQFT.FRS.Network.exists_isCouponFamily`: the balls exist.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Function
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- In the plane with the larger norm of the coordinates balls are squares. -/
theorem closedBall_zero_eq (r : ℝ) : closedBall (0 : ℝ × ℝ) r = Icc (-r) r ×ˢ Icc (-r) r := by
  have h := closedBall_prod_same (0 : ℝ) (0 : ℝ) r
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h
  exact h.symm

namespace Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {c : Fin N.graph.coupons} {x₀ : ℝ} {O : Set (ℝ × ℝ)} {G : ℝ × ℝ → X.carrier}

/-- The map `G` parametrises a ball of radius `R` around the coupon. -/
structure IsCouponBall (N : Network X) (c : Fin N.graph.coupons) (G : ℝ × ℝ → X.carrier) (R : ℝ) :
    Prop where
  one_lt : 1 < R
  continuousOn : ContinuousOn G (closedBall 0 R)
  injOn : InjOn G (closedBall 0 R)
  isOpen : ∀ r ≤ R, IsOpen (G '' ball 0 r)
  image : G '' closedBall 0 1 = N.plaque c '' unitSquare

/-- A sheared parametrisation parametrises a ball. -/
theorem IsCouponParam.isCouponBall (h : N.IsCouponParam c x₀ O G) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ0 : ∀ v ∈ Icc (-1 : ℝ) 1, ψ v = 0) {R : ℝ} (hR : 1 < R)
    (hO : ∀ q ∈ closedBall (0 : ℝ × ℝ) R, (q.1 + ψ q.2, q.2) ∈ O) :
    N.IsCouponBall c (fun q => G (q.1 + ψ q.2, q.2)) R := by
  have hsc : Continuous fun q : ℝ × ℝ => (q.1 + ψ q.2, q.2) := by fun_prop
  have hsi : Function.Injective fun q : ℝ × ℝ => (q.1 + ψ q.2, q.2) := fun q q' e => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact Prod.ext (by rw [h2] at h1; exact add_right_cancel h1) h2
  refine ⟨hR, h.smooth.continuousOn.comp hsc.continuousOn hO,
    fun q hq q' hq' e => hsi (h.injOn (hO q hq) (hO q' hq') e), fun r hr => ?_, ?_⟩
  · have hU : IsOpen ((fun q : ℝ × ℝ => (q.1 + ψ q.2, q.2)) '' ball 0 r) := by
      have e : (fun q : ℝ × ℝ => (q.1 + ψ q.2, q.2)) '' ball 0 r =
          (fun q : ℝ × ℝ => (q.1 - ψ q.2, q.2)) ⁻¹' ball 0 r :=
        congrFun (image_eq_preimage_of_inverse (fun q => Prod.ext (add_sub_cancel_right _ _) rfl)
          fun q => Prod.ext (sub_add_cancel _ _) rfl) _
      rw [e]
      exact isOpen_ball.preimage (by fun_prop)
    have hUO : (fun q : ℝ × ℝ => (q.1 + ψ q.2, q.2)) '' ball 0 r ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact hO q (ball_subset_closedBall (ball_subset_ball hr hq))
    have h1 := (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv hU
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (h.smooth.mono hUO)
      fun q hq => h.bijective q (hUO hq)).1
    rwa [image_image] at h1
  · rw [← h.image, closedBall_zero_eq]
    refine image_congr fun q hq => ?_
    rw [hψ0 q.2 hq.2, add_zero]

/-- Smaller balls. -/
theorem IsCouponBall.mono {R R' : ℝ} (h : N.IsCouponBall c G R) (h1 : 1 < R') (hR : R' ≤ R) :
    N.IsCouponBall c G R' :=
  ⟨h1, h.continuousOn.mono (closedBall_subset_closedBall hR),
    h.injOn.mono (closedBall_subset_closedBall hR), fun r hr => h.isOpen r (hr.trans hR), h.image⟩

/-- There are balls in every neighbourhood of the coupon. -/
theorem IsCouponBall.exists_subset {R : ℝ} (h : N.IsCouponBall c G R) {W : Set X.carrier}
    (hW : IsOpen W) (hcW : N.plaque c '' unitSquare ⊆ W) :
    ∃ R' > 1, R' ≤ R ∧ G '' closedBall 0 R' ⊆ W := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨e, he, hsub⟩ := exists_rect_subset h1 h1
    ((h.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hW)
    (by
      rw [← closedBall_zero_eq]
      exact fun q hq => ⟨closedBall_subset_ball h.one_lt hq,
        hcW (h.image ▸ mem_image_of_mem G hq)⟩)
  refine ⟨min (1 + e) R, lt_min (by linarith) h.one_lt, min_le_right _ _, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hq' := closedBall_subset_closedBall (min_le_left (1 + e) R) hq
  rw [closedBall_zero_eq, neg_add'] at hq'
  exact (hsub hq').2

/-- The square of a coupon read in centred coordinates. -/
theorem IsCouponParam.exists_centredCoord (h : N.IsCouponParam c x₀ O G) {q : ℝ × ℝ}
    (hq : q ∈ Plane.closedSquare) : ∃ q' ∈ unitSquare, centredCoord x₀ q' = q ∧
      G q = N.plaque c q' := by
  obtain ⟨q', hq', e⟩ : G q ∈ N.plaque c '' unitSquare := h.image ▸ mem_image_of_mem G hq
  refine ⟨q', hq', h.injOn (h.square ⟨(centredPlace_mem h.place hq'.1).1, ?_, ?_⟩) (h.square hq)
    ((h.apply q' hq').trans e), e.symm⟩
  · show -1 ≤ 2 * q'.2 - 1
    linarith [hq'.2.1]
  · show 2 * q'.2 - 1 ≤ 1
    linarith [hq'.2.2]

/-- **Balls across the boundary.**  Around a coupon on the boundary there are balls in which the
line of depth `1` is straight. -/
theorem exists_outerBall {d : X.carrier → ℝ} {π : X.carrier → X.carrier} (D : Double X)
    (hd : IsCollar d π) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hc : CrossesAt d (N.plaque c) x₀) :
    ∃ G R, N.IsCouponBall c G R ∧
      (∀ q ∈ closedBall (0 : ℝ × ℝ) R, (d (G q) = 1 ↔ q.1 = 0) ∧ (d (G q) < 1 ↔ 0 < q.1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (0, 2 * t - 1) = N.plaque c (x₀, t) := by
  obtain ⟨O, G, h⟩ := N.exists_couponParam D c hx₀
  have hF : ContDiffOn ℝ ∞ (d ∘ G) O :=
    contMDiffOn_iff_contDiffOn.1 (hd.1.contMDiff.comp_contMDiffOn h.smooth)
  have hline : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ((d ∘ G) q = 1 ↔ q.1 = 0) ∧ ((d ∘ G) q < 1 ↔ 0 < q.1) := fun q hq => by
    obtain ⟨q', hq', rfl, e⟩ := h.exists_centredCoord hq
    have hm := centredPlace_mem hx₀ hq'.1
    rw [Function.comp_apply, e]
    exact ⟨(hc q' hq').1.trans hm.2.2.1.symm, (hc q' hq').2.trans hm.2.2.2.symm⟩
  have hder : ∀ v ∈ Icc (-1 : ℝ) 1, fderiv ℝ (d ∘ G) (0, v) (1, 0) < 0 := fun v hv => by
    have ht : (v + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    set t := (v + 1) / 2 with htv
    have hq : ((x₀, t) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
    have hco : centredCoord x₀ (x₀, t) = (0, v) :=
      Prod.ext ((centredPlace_mem hx₀ hq.1).2.2.1.2 rfl) (by show 2 * t - 1 = v; linarith)
    have hO : ((0, v) : ℝ × ℝ) ∈ O := h.square ⟨by simp, hv⟩
    -- the derivative of the coordinates
    set m : ℝ := 1 / (2 * x₀ * (1 - x₀)) with hm
    have hm0 : 0 < m := by
      have h1 := hx₀.1
      have h2 : 0 < 1 - x₀ := by linarith [hx₀.2]
      positivity
    have hcp : HasDerivAt (centredPlace x₀) m x₀ := by
      have hne := (centredPlace_denom_pos hx₀ hq.1).ne'
      refine (HasDerivAt.div (c := fun x => x - x₀) (d := fun x => x + x₀ - 2 * x₀ * x)
        ((hasDerivAt_id' x₀).sub_const x₀) (((hasDerivAt_id' x₀).add_const x₀).sub
          ((hasDerivAt_id' x₀).const_mul (2 * x₀))) hne).congr_deriv ?_
      have h2 : 2 * x₀ * (1 - x₀) ≠ 0 := (one_div_pos.1 hm0).ne'
      rw [hm, sub_self, zero_mul, sub_zero, one_mul, div_eq_div_iff (pow_ne_zero 2 hne) h2]
      ring
    have hM : HasFDerivAt (centredCoord x₀) ((m • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x₀, t) :=
      (show HasFDerivAt (centredPlace x₀ ∘ Prod.fst) (m • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (x₀, t) from hcp.comp_hasFDerivAt (x₀, t) hasFDerivAt_fst).prodMk
        ((hasFDerivAt_snd.const_mul (2 : ℝ)).sub_const 1)
    have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (0, v) :=
      (h.smooth.contMDiffAt (h.isOpen.mem_nhds hO)).mdifferentiableAt (by simp)
    have hdd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) d (G (0, v)) :=
      hd.1.contMDiff.mdifferentiableAt (by simp)
    have hneg := (squareDeriv_of_crossesAt hd hx₀ hc ht).2
    have hsq : squareDeriv (N.plaque c) (x₀, t) (1, 0) =
        m • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (0, v) (1, 0) : EuclideanSpace ℝ (Fin 2)) := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (G ∘ centredCoord x₀) (x₀, t) :=
        (hco ▸ hGd).comp _ hM.differentiableAt.mdifferentiableAt
      rw [← IsFitted.mfderiv_eq_squareDeriv hq hmd (fun q hq' => h.apply q hq') (1, 0),
        mfderiv_comp _ (hco ▸ hGd) hM.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        hM.fderiv]
      have e : ((m • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
          ((1 : ℝ), (0 : ℝ)) = m • ((1 : ℝ), (0 : ℝ)) := by simp
      show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (centredCoord x₀ (x₀, t)))
        (((m • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
          (1, 0)) = _
      rw [e, hco]
      exact (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (0, v)).map_smul m (1, 0)
    have hF' : fderiv ℝ (d ∘ G) (0, v) (1, 0) =
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d (G (0, v))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (0, v) (1, 0))) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp _ hdd hGd]
      rfl
    have hpt : N.plaque c (x₀, t) = G (0, v) := by rw [← h.apply _ hq, hco]
    rw [hsq, hpt] at hneg
    rw [hF']
    let Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d (G (0, v))
    let w : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (0, v) (1, 0)
    have h1 : Λ (m • w) < 0 := hneg
    rw [map_smul, smul_eq_mul] at h1
    exact lt_of_not_ge fun h2 => h1.not_ge (mul_nonneg hm0.le h2)
  obtain ⟨ψ, hψ, hψ0, R, hR, hq⟩ := exists_lineShear h.isOpen h.square (hF.of_le (by simp)) hline
    hder
  rw [← closedBall_zero_eq] at hq
  refine ⟨_, R, h.isCouponBall hψ hψ0 hR fun q hqR => (hq q hqR).1, fun q hqR => (hq q hqR).2,
    fun t ht => ?_⟩
  have hv : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq0 : ((x₀, t) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
  rw [← h.apply _ hq0, hψ0 _ hv]
  congr 1
  exact Prod.ext ((add_zero _).trans ((centredPlace_mem hx₀ hq0.1).2.2.1.2 rfl).symm) rfl

variable {d : X.carrier → ℝ} {π : X.carrier → X.carrier}

/-- The field of a boundary insertion lies over it. -/
theorem IsShiftedBoundary.exists_over_bdryPt {h : X.carrier → ℝ} (hS : N.IsShiftedBoundary d π)
    (hA : N.IsAssembled) (hP : N.IsPlacedIn h) (hd : IsCollar d π) {b : X.Bdry}
    (hk : N.kind c = .boundaryField b) (hc : CrossesAt d (N.plaque c) x₀) :
    ∃ t ∈ Icc (0 : ℝ) 1, π (N.plaque c (x₀, t)) = X.bdryPt b := by
  obtain ⟨x, hx, e⟩ := hd.2.2.2.2.surjOn
    (show (X.bdryPt b, (1 : ℝ)) ∈ (𝓡∂ 2).boundary X.carrier ×ˢ Icc 0 1 from
      ⟨X.bdryPt_boundary b, right_mem_Icc.2 zero_le_one⟩)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rcases hS.2.2.2.1 b x ⟨hx, e1⟩ with ⟨r, hr, s, hs, rfl⟩ | ⟨c', hk', q, hq, rfl⟩
  · exact absurd e2 (hS.depth_boundaryLeg_lt_one hA hP hd hr hs).ne
  · obtain rfl := (hA.2.2.2.1 b).unique hk' hk
    refine ⟨q.2, hq.2, ?_⟩
    rw [← (hc q hq).1.1 e2]
    exact e1

/-- **Balls around one coupon.** -/
theorem exists_couponBall {h : X.carrier → ℝ} (D : Double X) (hA : N.IsAssembled)
    (hP : N.IsPlacedIn h) (hd : IsCollar d π) (hS : N.IsShiftedBoundary d π)
    (c : Fin N.graph.coupons) :
    ∃ (G : ℝ × ℝ → X.carrier) (R : ℝ) (a : ℝ × ℝ), N.IsCouponBall c G R ∧ ‖a‖ ≤ 1 ∧
      (¬ N.IsOuter c → (∀ q ∈ closedBall 0 R, 1 < d (G q)) ∧ a = 0 ∧
        ∃ O, N.IsCouponParam c (1 / 2) O G ∧ closedBall 0 R ⊆ O) ∧
      (N.IsOuter c → a.1 = 0 ∧
        ∀ q ∈ closedBall 0 R, (d (G q) = 1 ↔ q.1 = 0) ∧ (d (G q) < 1 ↔ 0 < q.1)) ∧
      ∀ y, ((∃ y' : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
          N.kind c = .boundaryVertex y' ∧ y = y'.1) ∨
          ∃ b, N.kind c = .boundaryField b ∧ y = X.bdryPt b) → π (G a) = y := by
  by_cases hc : N.IsOuter c
  · obtain ⟨x₀, hx₀, hcr, hv⟩ := hS.2.2.1 c hc
    obtain ⟨t, ht, hpl⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
        ∀ y, ((∃ y' : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
          N.kind c = .boundaryVertex y' ∧ y = y'.1) ∨
          ∃ b, N.kind c = .boundaryField b ∧ y = X.bdryPt b) → π (N.plaque c (x₀, t)) = y := by
      rcases id hc with ⟨y, hy⟩ | ⟨b, hb⟩
      · obtain ⟨t, ht, e⟩ := hv y hy
        refine ⟨t, ht, ?_⟩
        rintro _ (⟨y', hy', rfl⟩ | ⟨b, hb, -⟩)
        · rw [e, CouponKind.boundaryVertex.inj (hy.symm.trans hy')]
        · exact nomatch hy.symm.trans hb
      · obtain ⟨t, ht, e⟩ := hS.exists_over_bdryPt hA hP hd hb hcr
        refine ⟨t, ht, ?_⟩
        rintro _ (⟨y', hy', -⟩ | ⟨b', hb', rfl⟩)
        · exact nomatch hb.symm.trans hy'
        · rw [e, CouponKind.boundaryField.inj (hb.symm.trans hb')]
    obtain ⟨G, R, hG, hl, hmid⟩ := N.exists_outerBall D hd hx₀ hcr
    refine ⟨G, R, (0, 2 * t - 1), hG, ?_, fun h => absurd hc h, fun _ => ⟨rfl, hl⟩, ?_⟩
    · rw [← mem_closedBall_zero_iff, closedBall_zero_eq]
      exact ⟨by simp, by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hmid t ht]
      exact hpl
  · obtain ⟨O, G, hp⟩ := N.exists_couponParam D c (x₀ := 1 / 2) (by norm_num)
    have h1 : (-1 : ℝ) ≤ 1 := by norm_num
    obtain ⟨e, he, hsub⟩ := exists_rect_subset h1 h1 hp.isOpen hp.square
    have hsub' : closedBall (0 : ℝ × ℝ) (1 + e) ⊆ O := by
      rw [closedBall_zero_eq, neg_add']
      exact hsub
    have hG : N.IsCouponBall c G (1 + e) := by
      simpa using hp.isCouponBall (ψ := fun _ => 0) continuous_const (fun _ _ => rfl)
        (by linarith : 1 < 1 + e) fun q hq => by simpa using hsub' hq
    obtain ⟨R, hR, hRe, hW⟩ := hG.exists_subset (W := {x | 1 < d x})
      (isOpen_lt continuous_const hd.1.contMDiff.continuous) (by
        rintro _ ⟨q, hq, rfl⟩
        exact hS.one_lt_depth_plaque hA hP hc hq)
    exact ⟨G, R, 0, hG.mono hR hRe, by simp, fun _ => ⟨fun q hq => hW ⟨q, hq, rfl⟩, rfl, O, hp,
      (closedBall_subset_closedBall hRe).trans hsub'⟩, fun h => absurd h hc,
      fun y hy => absurd (hy.imp (fun ⟨y', h, _⟩ => ⟨y', h⟩) fun ⟨b, h, _⟩ => ⟨b, h⟩) hc⟩

/-- **Balls around all coupons**, inside given neighbourhoods. -/
theorem exists_isCouponFamily {h : X.carrier → ℝ} (D : Double X) (hA : N.IsAssembled)
    (hP : N.IsPlacedIn h) (hd : IsCollar d π) (hS : N.IsShiftedBoundary d π)
    {V : Fin N.graph.coupons → Set X.carrier} (hV : ∀ c, IsOpen (V c))
    (hVc : ∀ c, N.plaque c '' unitSquare ⊆ V c) :
    ∃ G R a, N.IsCouponFamily d π G R a ∧ (∀ c, G c '' closedBall 0 (R c) ⊆ V c) ∧
      ∀ c, ¬ N.IsOuter c → a c = 0 ∧
        ∃ O, N.IsCouponParam c (1 / 2) O (G c) ∧ closedBall 0 (R c) ⊆ O := by
  choose G R₀ a hG ha hin hout hpl using N.exists_couponBall D hA hP hd hS
  obtain ⟨U, hU, hUd⟩ := HandleCalculus.LineField.exists_disjoint_opens
    (K := fun c => N.plaque c '' unitSquare)
    (fun c => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (N.plaque_contMDiffOn c).continuousOn)
    fun c c' hne => disjoint_left.2 fun x ⟨q, hq, e⟩ ⟨q', hq', e'⟩ =>
      hne (N.plaque_injective c c' q hq q' hq' (e.trans e'.symm)).1
  choose R hR hRle hRU using fun c => (hG c).exists_subset ((hU c).1.inter (hV c))
    (subset_inter (hU c).2 (hVc c))
  have hle := fun c => closedBall_subset_closedBall (x := (0 : ℝ × ℝ)) (hRle c)
  have hball := fun c => (hG c).mono (hR c) (hRle c)
  refine ⟨G, R, a, ⟨⟨hR, fun c => (hball c).continuousOn, fun c => (hball c).injOn,
    fun c => (hball c).isOpen _ le_rfl, fun c c' hne => (hUd c c' hne).mono
      ((hRU c).trans inter_subset_left) ((hRU c').trans inter_subset_left)⟩, ha,
    fun c => (hG c).image, fun c hc q hq => (hin c hc).1 q (hle c hq),
    fun c hc => ⟨(hout c hc).1, fun q hq => (hout c hc).2 q (hle c hq)⟩, hpl⟩,
    fun c => (hRU c).trans inter_subset_right, fun c hc => ⟨(hin c hc).2.1, ?_⟩⟩
  obtain ⟨O, hO, hsub⟩ := (hin c hc).2.2
  exact ⟨O, hO, (hle c).trans hsub⟩

end Network

end DefectTQFT.FRS

end
