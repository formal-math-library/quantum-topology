/-
The tube of a small circle and the ball in the product of a sphere with the plane.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Lemmas.Bordism.StableInvariance.Profile
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.NegativeJacobian
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Models for the Gluck criterion

## Main definitions

* `Manifold.CircleSurgery.smallTube R`: the tube of a circle of radius `1 / 8` in four-space.
* `Manifold.CircleSurgery.fibreBall K`: the ball of `S² × ℝ²` about the point over the north pole.

## Main results

* `Manifold.exists_ballShrink`: a positive embedding of space in the ball of radius `2` which is
  the identity on the unit ball.
* `Manifold.CircleSurgery.exists_preserves_smallTube`,
  `Manifold.CircleSurgery.exists_preserves_fibreBall`: isometries making the models positive.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Space embeds positively in the open ball of radius `2` by the identity on the unit ball. -/
theorem exists_ballShrink {n : ℕ} :
    ∃ σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ σ ∧ Injective σ ∧
      (Orientation.euclidean (n + 1)).Preserves (Orientation.euclidean (n + 1)) σ ∧
      (∀ v, ‖σ v‖ < 2) ∧ ∀ v, ‖v‖ ≤ 1 → σ v = v := by
  let q : ℝ → ℝ := fun t => 2 - (1 + t)⁻¹
  have hqd : ∀ t : ℝ, 0 < t → HasDerivAt q (((1 + t) ^ 2)⁻¹) t := fun t ht => by
    have := (((hasDerivAt_id t).const_add 1).inv (by simp; linarith)).const_sub 2
    refine this.congr_deriv ?_
    simp [neg_div]
  obtain ⟨s, hs, hsd, hs0, hs1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1) (b := 3 / 2) (f₀ := id) (f₁ := q) (U₀ := univ) (U₁ := Ioi 0) (by norm_num)
    isOpen_univ isOpen_Ioi (subset_univ _) (fun t ht => lt_of_lt_of_le one_pos (mem_Ici.1 ht))
    contDiff_id.contDiffOn (ContDiffOn.sub contDiffOn_const (ContDiffOn.inv (by fun_prop)
      fun t (ht : 0 < t) => by linarith))
    (fun t _ => by simp) (fun t ht => by rw [(hqd t ht).deriv]; exact inv_pos.2 (pow_pos (by
      linarith [show (0 : ℝ) < t from ht]) 2))
    (fun t ht => by
      show t ≤ 2 - (1 + t)⁻¹
      have h1 : (1 + t)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos (by linarith [ht.1])
      linarith [ht.2])
  have hsm : StrictMono s := strictMono_of_deriv_pos hsd
  have hspos : ∀ t, 0 < t → 0 < s t := fun t ht => by
    have h0 : s 0 = 0 := hs0 0 zero_le_one
    exact h0 ▸ hsm ht
  have hs2 : ∀ t, s t < 2 := fun t => by
    refine (hsm.monotone (le_max_left t 2)).trans_lt ?_
    rw [hs1 _ (le_trans (by norm_num) (le_max_right t 2))]
    show 2 - (1 + max t 2)⁻¹ < 2
    have : 0 < (1 + max t 2)⁻¹ := inv_pos.2 (by linarith [le_max_right t 2])
    linarith
  let σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := radialProfile s
  have hid : ∀ v, ‖v‖ ≤ 1 → σ v = v := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · simp [σ, radialProfile]
    · simp [σ, radialProfile, hs0 _ hv, div_self (norm_ne_zero_iff.2 h0)]
  have hev : σ =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos] with v hv
    exact hid v (mem_closedBall_zero_iff.1 hv)
  have hd : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ σ v := fun v => by
    rcases eq_or_ne v 0 with rfl | h0
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ ∞).isLocalDiffeomorph 0)
        hev.symm
    · exact isLocalDiffeomorphAt_radialProfile isOpen_univ hs.contDiffOn h0 (mem_univ _) (hsd _)
        (hspos _ (norm_pos_iff.2 h0))
  have h00 : σ 0 = 0 := hid 0 (by simp)
  have hn : ∀ v, v ≠ 0 → ‖σ v‖ = s ‖v‖ := fun v hv =>
    norm_radialProfile hv (hspos _ (norm_pos_iff.2 hv)).le
  have hne : ∀ v, v ≠ 0 → σ v ≠ 0 := fun v hv h => by
    have h1 := hn v hv
    rw [h, norm_zero] at h1
    exact absurd h1 (hspos _ (norm_pos_iff.2 hv)).ne
  refine ⟨σ, hd, fun a b h => ?_, fun v => preservesAt_euclidean_of_eventuallyEq_id
    isPreconnected_univ (fun v _ => hd v) (mem_univ 0) hev (mem_univ v), fun v => ?_, hid⟩
  · rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exact absurd (h.symm.trans h00) (hne b hb)
    · exact absurd (h.trans h00) (hne a ha)
    · exact injOn_radialProfile (hsm.strictMonoOn _) hspos ha hb h
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [h00, norm_zero]
      exact two_pos
    · rw [hn v hv]
      exact hs2 _

namespace CircleSurgery

/-- The tube of the circle of radius `1 / 8`, its meridian space read through `R`. -/
def smallTube (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × Circle) : EuclideanSpace ℝ (Fin 4) :=
  (1 / 8 : ℝ) • torusChart (R p.1, p.2)

variable (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))

/-- The small tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_smallTube :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (smallTube R) :=
  fun p => IsLocalDiffeomorphAt.comp (g := fun x : EuclideanSpace ℝ (Fin 4) => (1 / 8 : ℝ) • x)
    (f := torusChart ∘ Prod.map R id) _ _
    (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.prodMap
        (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.1)
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2))
      (isLocalDiffeomorph_torusChart _))
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 4))
      (Units.mk0 (1 / 8 : ℝ) (by norm_num))).toDiffeomorph.isLocalDiffeomorph _)

/-- The small tube is injective. -/
theorem injective_smallTube : Injective (smallTube R) := fun p q e => by
  have e1 := injective_torusChart (smul_right_injective (EuclideanSpace ℝ (Fin 4))
    (by norm_num : (1 / 8 : ℝ) ≠ 0) e)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e1
  exact Prod.ext e1.1 e1.2

/-- The denominator along the tube of the circle is at least `1 / (2 |a| + 1)`, and at most
`2 |a| + 1`. -/
theorem denom_circle_bounds (a : EuclideanSpace ℝ (Fin 3)) (θ : Circle) :
    1 ≤ denom a (circleVector θ) * (2 * ‖a‖ + 1) ∧ denom a (circleVector θ) ≤ 2 * ‖a‖ + 1 := by
  have h0 : |a 0| ≤ ‖a‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg a)
    nlinarith [norm_sq_fin_three a, sq_nonneg (a 1), sq_nonneg (a 2)]
  have hd : denom a (circleVector θ) = √(‖a‖ ^ 2 + 1) - a 0 := by
    rw [denom, norm_circleVector, one_pow]
  have hs : √(‖a‖ ^ 2 + 1) ^ 2 = ‖a‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs1 : √(‖a‖ ^ 2 + 1) ≤ ‖a‖ + 1 :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith [norm_nonneg a])
  obtain ⟨h1, h2⟩ := abs_le.1 h0
  refine ⟨?_, by rw [hd]; linarith⟩
  have h3 : 0 < denom a (circleVector θ) := denom_circle_pos a θ
  rw [hd] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_left (show √(‖a‖ ^ 2 + 1) + a 0 ≤ 2 * ‖a‖ + 1 by linarith)
    h3.le, norm_sq_fin_three a, sq_nonneg (a 1), sq_nonneg (a 2)]

/-- The size of the small tube. -/
theorem norm_smallTube_le (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    ‖smallTube R p‖ ≤ (2 * ‖p.1‖ + 1) / 8 := by
  obtain ⟨a, θ⟩ := p
  have hD := denom_circle_pos (R a) θ
  have hb := (denom_circle_bounds (R a) θ).1
  set D := denom (R a) (circleVector θ) with hDdef
  have hn : ‖(!₂[(R a) 1, (R a) 2, circleVector θ 0, circleVector θ 1] :
      EuclideanSpace ℝ (Fin 4))‖ ^ 2 = D * (D + 2 * (R a) 0) := by
    rw [norm_sq_fin_four, hDdef, denom]
    have hs : √(‖R a‖ ^ 2 + ‖circleVector θ‖ ^ 2) ^ 2 = ‖R a‖ ^ 2 + ‖circleVector θ‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -hs - norm_sq_fin_three (R a) - norm_sq_fin_two (circleVector θ)
  have h0 : |(R a) 0| ≤ ‖R a‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [norm_sq_fin_three (R a), sq_nonneg ((R a) 1), sq_nonneg ((R a) 2)]
  have hD' : D + 2 * (R a) 0 ≤ 2 * ‖a‖ + 1 := by
    have hs1 : √(‖R a‖ ^ 2 + ‖circleVector θ‖ ^ 2) ≤ ‖R a‖ + 1 := by
      rw [norm_circleVector]
      exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith [norm_nonneg (R a)])
    rw [hDdef, denom]
    linarith [(abs_le.1 h0).2, R.norm_map a]
  rw [R.norm_map] at hb
  set N := ‖(!₂[(R a) 1, (R a) 2, circleVector θ 0, circleVector θ 1] :
    EuclideanSpace ℝ (Fin 4))‖
  have key : D⁻¹ * N ≤ 2 * ‖a‖ + 1 := by
    rw [inv_mul_le_iff₀ hD]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [hn, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hD' hD.le,
      mul_le_mul_of_nonneg_left hb (mul_nonneg hD.le (by positivity : (0 : ℝ) ≤ 2 * ‖a‖ + 1))]
  show ‖(1 / 8 : ℝ) • (D⁻¹ • _)‖ ≤ _
  rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hD.le,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  linarith

/-- Some isometry makes the small tube positive. -/
theorem exists_preserves_smallTube :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ((Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
        (Orientation.euclidean 4) (smallTube R) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let p₀ : EuclideanSpace ℝ (Fin 3) × Circle := (0, 1)
  rcases Orientation.preservesAt_or_neg ((Orientation.euclidean 3).prod Surface.circleOrientation)
      (Orientation.euclidean 4) ((isLocalDiffeomorph_smallTube
        (LinearIsometryEquiv.refl ℝ _) p₀).mfderivToContinuousLinearEquiv (by simp)).bijective
    with h | h
  · exact ⟨_, Orientation.preserves_of_connected (isLocalDiffeomorph_smallTube _) h⟩
  · refine ⟨LinearIsometryEquiv.neg ℝ, Orientation.preserves_of_connected
      (isLocalDiffeomorph_smallTube _) (x₀ := p₀) ?_⟩
    have hn : ((Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
        (-((Orientation.euclidean 3).prod Surface.circleOrientation))
        (Prod.map (fun a : EuclideanSpace ℝ (Fin 3) => -a) id) p₀ := by
      rw [← Orientation.neg_prod]
      refine Orientation.PreservesAt.prodMap
        (Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_)
        (Orientation.preservesAt_id _ _) (differentiable_id.neg (𝕜 := ℝ) _).mdifferentiableAt
        mdifferentiableAt_id
      rw [show (fun a : EuclideanSpace ℝ (Fin 3) => -a) =
        ⇑(-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) from rfl,
        ContinuousLinearMap.fderiv]
      show LinearMap.det (-(LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) < 0
      rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id,
        finrank_euclideanSpace_fin]
      norm_num
    have h' := Orientation.PreservesAt.neg h
    rw [Orientation.neg_neg] at h'
    have he : smallTube (LinearIsometryEquiv.neg ℝ) =
        smallTube (LinearIsometryEquiv.refl ℝ _) ∘
          Prod.map (fun a : EuclideanSpace ℝ (Fin 3) => -a) id := by
      ext p
      simp [smallTube]
    rw [he]
    refine Orientation.PreservesAt.comp ?_ hn
      ((isLocalDiffeomorph_smallTube _ _).contMDiffAt.mdifferentiableAt (by simp))
      ((differentiable_id.neg (𝕜 := ℝ) _).mdifferentiableAt.prodMap mdifferentiableAt_id)
    convert h' using 2
    simp [p₀]

/-- The first two coordinates of four-space. -/
def firstPlane (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) := !₂[v 0, v 1]

/-- The last two coordinates of four-space. -/
def lastPlane (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) := !₂[v 2, v 3]

/-- The ball of `S² × ℝ²` over the north hemisphere, with the sphere read through `K`. -/
def fibreBall (K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  (toSphere (K (firstPlane v)), (1 / 8 : ℝ) • lastPlane v)

/-- Four-space as a product of two planes. -/
def planesEquiv :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (firstPlane v, lastPlane v)
      invFun := fun p => !₂[p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [firstPlane, lastPlane]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [firstPlane, lastPlane]
      left_inv := fun v => by ext i; fin_cases i <;> simp [firstPlane, lastPlane]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [firstPlane, lastPlane] }

variable (K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- The fibre ball is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fibreBall :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ (fibreBall K) := fun v => by
  have hL : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ planesEquiv := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact planesEquiv.toDiffeomorph.isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp
    (g := Prod.map (toSphere ∘ K) (fun w : EuclideanSpace ℝ (Fin 2) => (1 / 8 : ℝ) • w))
    (f := planesEquiv) _ _ (hL v) (IsLocalDiffeomorphAt.prodMap
      (IsLocalDiffeomorphAt.comp _ _ (K.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
        (isLocalDiffeomorph_toSphere _))
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 2))
        (Units.mk0 (1 / 8 : ℝ) (by norm_num))).toDiffeomorph.isLocalDiffeomorph _))

/-- The fibre ball is injective. -/
theorem injective_fibreBall : Injective (fibreBall K) := fun v w e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  refine planesEquiv.injective (Prod.ext (K.injective ?_) ?_)
  · simpa [fibreBall, toPlane_toSphere, planesEquiv] using congrArg toPlane e1
  · exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 8 : ℝ) ≠ 0) e2

/-- The fibre ball stays close to the core. -/
theorem norm_fibreBall_snd_le (v : EuclideanSpace ℝ (Fin 4)) :
    ‖(fibreBall K v).2‖ ≤ ‖v‖ / 8 := by
  have h : ‖lastPlane v‖ ≤ ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_fin_two, norm_sq_fin_four]
    simp [lastPlane]
    positivity
  simp only [fibreBall, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  linarith

/-- Some isometry makes the fibre ball positive. -/
theorem exists_preserves_fibreBall :
    ∃ K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      (Orientation.euclidean 4).Preserves
        ((sphereOrientation 2).prod (Orientation.euclidean 2)) (fibreBall K) := by
  rcases Orientation.preservesAt_or_neg (Orientation.euclidean 4)
      ((sphereOrientation 2).prod (Orientation.euclidean 2)) ((isLocalDiffeomorph_fibreBall
        (LinearIsometryEquiv.refl ℝ _) 0).mfderivToContinuousLinearEquiv (by simp)).bijective
    with h | h
  · exact ⟨_, Orientation.preserves_of_connected (isLocalDiffeomorph_fibreBall _) h⟩
  · refine ⟨planeConj, Orientation.preserves_of_connected
      (isLocalDiffeomorph_fibreBall _) (x₀ := 0) ?_⟩
    let J : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
      planesEquiv.symm (planeConj (firstPlane v), lastPlane v)
    let JL : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (planesEquiv.symm : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp
        (((planeConj.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).comp
          (planesEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] _))
    have hJ : J = JL := rfl
    have hn : (Orientation.euclidean 4).PreservesAt (-Orientation.euclidean 4) J 0 := by
      refine Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
      rw [hJ, JL.fderiv]
      show LinearMap.det (JL : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) < 0
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
        Matrix.det_succ_row_zero]
      simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, JL, planesEquiv,
        planeConj_apply, firstPlane, lastPlane]
    have h' := Orientation.PreservesAt.neg h
    rw [Orientation.neg_neg] at h'
    have he : fibreBall planeConj = fibreBall (LinearIsometryEquiv.refl ℝ _) ∘ J := by
      funext v
      simp only [comp_apply, fibreBall, LinearIsometryEquiv.coe_refl, id, J]
      refine Prod.ext (congrArg toSphere ?_) (congrArg _ ?_) <;> ext i <;>
        fin_cases i <;> simp [planesEquiv, firstPlane, lastPlane, planeConj_apply]
    rw [he]
    refine Orientation.PreservesAt.comp ?_ hn
      ((isLocalDiffeomorph_fibreBall _ _).contMDiffAt.mdifferentiableAt (by simp))
      (by rw [hJ]; exact JL.differentiableAt.mdifferentiableAt)
    rwa [hJ, map_zero]

end CircleSurgery

end Manifold
