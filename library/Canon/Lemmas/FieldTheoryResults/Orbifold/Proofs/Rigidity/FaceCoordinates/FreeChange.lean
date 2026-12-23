/-
The change of coordinates at the end of a free ribbon.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.CoreSmoothing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Crease

/-!
# A germ on half space extended with small support

A germ on half space that keeps the boundary plane and whose derivative at the origin fixes this
plane is the germ of a homeomorphism with small support, once differentiable on half space, with
derivatives in any open set around the segment from the identity to that derivative, which moves
the plane by a small displacement alone.

Route: the displacement of the plane cut off in a small ball, followed by the removal of a crease.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_freeEnd_change`
-/

open Set Filter Metric Function
open scoped Topology ContDiff NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- Composites with maps near the identity stay in an open set around a compact one. -/
theorem exists_comp_nhds {U : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {K : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) (η : ℝ), IsOpen V ∧ K ⊆ V ∧ 0 < η ∧
      ∀ A ∈ V, ∀ B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
        ‖B - ContinuousLinearMap.id ℝ _‖ < η → A.comp B ∈ U := by
  have hc : Continuous fun p : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) ×
      ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) => p.1.comp p.2 := by fun_prop
  obtain ⟨V, N, hV, hN, hKV, hidN, hVN⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) (hU.preimage hc)
    (by
      rintro ⟨A, B⟩ ⟨hA, rfl : B = _⟩
      show A.comp _ ∈ U
      rw [ContinuousLinearMap.comp_id]
      exact hKU hA)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hN _ (hidN rfl)
  exact ⟨V, η, hV, hKV, hη, fun A hA B hB =>
    hVN (mk_mem_prod hA (hball (mem_ball.2 (by rwa [dist_eq_norm]))))⟩

/-- **A displacement of the plane, cut off in a small ball**: a map of space near the identity
which keeps the depths and carries the plane near the origin as prescribed. -/
theorem exists_plane_change {p : ℝ × ℝ → ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hp : ContDiffOn ℝ 1 p (ball 0 R)) (hp0 : p 0 = 0)
    (hdp : fderiv ℝ p 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ)) {η : ℝ} (hη : 0 < η) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (P : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) (b : ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ 1 P ∧ ContDiff ℝ 1 P.symm ∧ (∀ x, ρ < ‖x‖ → P x = x) ∧
      (∀ x, (P x).2.2 = x.2.2) ∧
      (∀ x, x.2.2 = 0 → P x = (x.1 + (b (x.1, x.2.1)).1, x.2.1 + (b (x.1, x.2.1)).2, 0)) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), P x = ((p (x.1, x.2.1)).1, (p (x.1, x.2.1)).2, x.2.2)) ∧
      (∀ x, ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ _‖ < η) ∧
      ContDiff ℝ 1 b ∧ b 0 = 0 ∧ fderiv ℝ b 0 = 0 ∧ (∀ u, ρ < ‖u‖ → b u = 0) ∧
      ∀ u, ‖fderiv ℝ b u‖ ≤ 1 / 2 := by
  set fl : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  set up : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  set e : ℝ × ℝ → ℝ × ℝ := fun u => p u - u with he
  have hec : ContDiffOn ℝ 1 e (ball 0 R) := hp.sub contDiffOn_id
  have he0 : e 0 = 0 := by simp [e, hp0]
  have hde : fderiv ℝ e 0 = 0 := by
    have hd := ((hp.contDiffAt (ball_mem_nhds 0 hR)).differentiableAt one_ne_zero).hasFDerivAt
    rw [hdp] at hd
    refine (hd.sub (hasFDerivAt_id (0 : ℝ × ℝ))).fderiv.trans ?_
    simp
  obtain ⟨C, hC, hcut⟩ := exists_scaled_cutoff (E := ℝ × ℝ × ℝ)
  obtain ⟨η', hη', hη2, hη1⟩ : ∃ η' > (0 : ℝ), η' * (1 + C) < η ∧ η' * (1 + C) ≤ 1 / 2 := by
    refine ⟨min η 1 / (2 * (1 + C)), by positivity, ?_, ?_⟩ <;>
      rw [show min η 1 / (2 * (1 + C)) * (1 + C) = min η 1 / 2 by field_simp]
    · linarith [min_le_left η 1]
    · linarith [min_le_right η 1]
  obtain ⟨r₀, hr₀, hsmall⟩ : ∃ r₀ > (0 : ℝ), ∀ u : ℝ × ℝ, ‖u‖ ≤ r₀ →
      u ∈ ball (0 : ℝ × ℝ) R ∧ ‖fderiv ℝ e u‖ ≤ η' := by
    have hcont := (hec.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
      (ball_mem_nhds 0 hR)
    obtain ⟨r₀, hr₀, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ) hR)).and (hcont.norm.eventually
        (ge_mem_nhds (show ‖fderiv ℝ e 0‖ < η' by rw [hde, norm_zero]; exact hη'))))
    exact ⟨r₀, hr₀, fun u hu => h (mem_closedBall_zero_iff.2 hu)⟩
  set r := min r₀ ρ
  have hr : 0 < r := lt_min hr₀ hρ
  obtain ⟨β, hβ, hβ01, hβ1, hβs, hβd⟩ := hcut r hr
  have hfl : ∀ x : ℝ × ℝ × ℝ, ‖fl x‖ ≤ ‖x‖ := fun x => by
    show ‖(x.1, x.2.1)‖ ≤ ‖x‖
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    exact max_le_max le_rfl (le_max_left _ _)
  have hup : ∀ u : ℝ × ℝ, ‖up u‖ ≤ ‖u‖ := fun u => by
    show ‖(u.1, u.2, (0 : ℝ))‖ ≤ ‖u‖
    simp [Prod.norm_def]
  set a : ℝ × ℝ × ℝ → ℝ × ℝ := fun x => β x • e (fl x) with ha
  have hflball : ∀ x ∈ tsupport β, ‖fl x‖ ≤ r₀ := fun x hx =>
    ((hfl x).trans (mem_closedBall_zero_iff.1 (hβs hx))).trans (min_le_left _ _)
  have hac : ContDiff ℝ 1 a := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport β
    · exact (hβ.of_le (by simp)).contDiffAt.smul ((hec.contDiffAt (isOpen_ball.mem_nhds
        (hsmall _ (hflball x hx)).1)).comp x fl.contDiff.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [a, hy]
  have had : ∀ x, ‖fderiv ℝ a x‖ ≤ η' * (1 + C) := fun x => by
    by_cases hx : x ∈ tsupport β
    · obtain ⟨hb, hd⟩ := hsmall _ (hflball x hx)
      have hval : ‖e (fl x)‖ ≤ η' * r := by
        have h := (convex_closedBall (0 : ℝ × ℝ) r).norm_image_sub_le_of_norm_fderiv_le (C := η')
          (fun y hy => (hec.contDiffAt (isOpen_ball.mem_nhds (hsmall y
            ((mem_closedBall_zero_iff.1 hy).trans (min_le_left _ _))).1)).differentiableAt
              one_ne_zero)
          (fun y hy => (hsmall y ((mem_closedBall_zero_iff.1 hy).trans (min_le_left _ _))).2)
          (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.2
            ((hfl x).trans (mem_closedBall_zero_iff.1 (hβs hx))))
        rw [he0, sub_zero, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          ((hfl x).trans (mem_closedBall_zero_iff.1 (hβs hx))) hη'.le)
      have hed := ((hec.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt one_ne_zero)
      rw [show a = fun x => β x • (e ∘ fl) x from rfl,
        fderiv_fun_smul (hβ.differentiable (by simp) x) (hed.comp x fl.differentiableAt),
        fderiv_comp x hed fl.differentiableAt,
        fl.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (hβ01 x).1]
      calc β x * ‖(fderiv ℝ e (fl x)).comp fl‖ + ‖fderiv ℝ β x‖ * ‖e (fl x)‖
          ≤ 1 * (η' * 1) + C / r * (η' * r) := by
            refine add_le_add (mul_le_mul (hβ01 x).2 ?_ (norm_nonneg _) zero_le_one)
              (mul_le_mul (hβd x) hval (norm_nonneg _) (by positivity))
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hd
              (fl.opNorm_le_bound zero_le_one fun y => by simpa using hfl y) (norm_nonneg _)
              hη'.le)
        _ = η' * (1 + C) := by field_simp
    · rw [Filter.EventuallyEq.fderiv_eq (f₁ := a) (f := fun _ => (0 : ℝ × ℝ))
        (by filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy; simp [a, hy])]
      rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => up (a x) with hg
  have hgc : ContDiff ℝ 1 g := up.contDiff.comp hac
  have hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ η' * (1 + C) := fun x => by
    rw [show g = up ∘ a from rfl, fderiv_comp x up.differentiableAt
      (hac.differentiable one_ne_zero x), up.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact le_trans (mul_le_mul (up.opNorm_le_bound zero_le_one fun y => by simpa using hup y)
      (had x) (norm_nonneg _) zero_le_one) (one_mul _).le
  obtain ⟨G, hG, hl, hr'⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := 1) one_ne_zero
    (g := g) hgc (c := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact ((hgd x).trans hη1).trans (by norm_num)
  let P : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    { toFun := fun x => x + g x
      invFun := G
      left_inv := hl
      right_inv := hr'
      continuous_toFun := continuous_id.add hgc.continuous
      continuous_invFun := hG.continuous }
  refine ⟨P, fun u => a (up u), contDiff_id.add hgc, hG, fun x hx => ?_, fun x => ?_,
    fun x hx => ?_, ?_, fun x => ?_, hac.comp up.contDiff, ?_, ?_, fun u hu => ?_, fun u => ?_⟩
  · show x + g x = x
    have : β x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      (mem_closedBall_zero_iff.1 (hβs h)).not_gt ((min_le_right _ _).trans_lt hx)
    simp [g, a, this]
  · show (x + g x).2.2 = x.2.2
    simp [g, up]
  · show x + g x = _
    obtain ⟨x₁, x₂, x₃⟩ := x
    obtain rfl : x₃ = 0 := hx
    simp [g, up]
  · filter_upwards [hβ1] with x hx
    show x + g x = _
    simp [g, a, hx, up, e, fl, Prod.ext_iff]
  · rw [show ⇑P = fun x => x + g x from rfl,
      (show HasFDerivAt (fun x => x + g x) _ x from (hasFDerivAt_id x).add
        (hgc.differentiable one_ne_zero x).hasFDerivAt).fderiv, add_sub_cancel_left]
    exact (hgd x).trans_lt hη2
  · simp [a, he0]
  · show fderiv ℝ (a ∘ up) 0 = 0
    rw [fderiv_comp (0 : ℝ × ℝ) (hac.differentiable one_ne_zero _) up.differentiableAt,
      map_zero up, Filter.EventuallyEq.fderiv_eq (f₁ := a) (f := e ∘ fl)
        (by filter_upwards [hβ1] with y hy; simp [a, hy]),
      fderiv_comp (0 : ℝ × ℝ × ℝ) (by
        rw [map_zero]
        exact (hec.contDiffAt (ball_mem_nhds 0 hR)).differentiableAt one_ne_zero)
        fl.differentiableAt, map_zero fl, hde]
    simp
  · have : β (up u) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      (mem_closedBall_zero_iff.1 (hβs h)).not_gt (by
        refine (min_le_right _ _).trans_lt (hu.trans_le ?_)
        show ‖u‖ ≤ ‖(u.1, u.2, (0 : ℝ))‖
        simp [Prod.norm_def])
    simp [a, this]
  · rw [show (fun u => a (up u)) = a ∘ up from rfl,
      fderiv_comp u (hac.differentiable one_ne_zero _) up.differentiableAt, up.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans (mul_le_mul ((had _).trans hη1)
      (up.opNorm_le_bound zero_le_one fun y => by simpa using hup y) (norm_nonneg _)
      (by norm_num)) (mul_one _).le)

/-- **A germ on half space extended.**  A germ `Φ` that keeps the plane, with derivative at the
origin fixing the plane and going up, is the germ of a homeomorphism with small support and
derivatives in `U`, which moves the plane by a small displacement `b`. -/
theorem exists_freeEnd_change {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hΦ : ContDiffOn ℝ 1 Φ (ball 0 R ∩ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2})) (h0 : Φ 0 = 0)
    (hplane : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 = 0 → (Φ x).2.2 = 0)
    {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hD : HasFDerivWithinAt Φ D {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} 0)
    (hfix : ∀ a b, D (a, b, 0) = (a, b, 0)) (hpos : 0 < (D (0, 0, 1)).2.2)
    {U : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hseg : ∀ c ∈ Icc (0 : ℝ) 1, (1 - c) • ContinuousLinearMap.id ℝ _ + c • D ∈ U)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (K : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) (b : ℝ × ℝ → ℝ × ℝ),
      (∀ x, ρ < ‖x‖ → K x = x) ∧ (∀ x, 0 < x.2.2 ↔ 0 < (K x).2.2) ∧
      (∀ x, x.2.2 = 0 → K x = (x.1 + (b (x.1, x.2.1)).1, x.2.1 + (b (x.1, x.2.1)).2, 0)) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ x.2.2 → K x = Φ x) ∧
      ContDiffOn ℝ 1 K {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} ∧
      (∀ x ∈ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2},
        fderivWithin ℝ K {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} x ∈ U) ∧
      ContDiff ℝ 1 b ∧ b 0 = 0 ∧ fderiv ℝ b 0 = 0 ∧ (∀ u, ρ < ‖u‖ → b u = 0) ∧
      ∀ u, ‖fderiv ℝ b u‖ ≤ 1 / 2 := by
  classical
  set fl : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  set up : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  set p : ℝ × ℝ → ℝ × ℝ := fun u => fl (Φ (up u)) with hp
  have hupball : ∀ u ∈ ball (0 : ℝ × ℝ) R,
      up u ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} := fun u hu =>
    ⟨by simpa [up, Prod.norm_def] using hu, show (0 : ℝ) ≤ 0 from le_rfl⟩
  have hpc : ContDiffOn ℝ 1 p (ball 0 R) :=
    fl.contDiff.comp_contDiffOn (hΦ.comp up.contDiff.contDiffOn hupball)
  have hp0 : p 0 = 0 := by simp [p, h0]
  have hdp : fderiv ℝ p 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h1 : HasFDerivWithinAt p (fl.comp (D.comp up)) univ 0 :=
      fl.hasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ × ℝ)
        ((by simpa using hD :
            HasFDerivWithinAt Φ D {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} (up 0)).comp (0 : ℝ × ℝ)
          up.hasFDerivAt.hasFDerivWithinAt fun u _ => le_refl (0 : ℝ))
    rw [(hasFDerivWithinAt_univ.1 h1).fderiv]
    ext <;> simp [fl, up, hfix]
  obtain ⟨V, η, hV, hsegV, hη, hVU⟩ := exists_comp_nhds hU
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (f := fun c => (1 - c) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + c • D) (by fun_prop))
    (by rintro _ ⟨c, hc, rfl⟩; exact hseg c hc)
  obtain ⟨P, b, hP, hPi, hPfix, hP3, hPplane, hPnear, hPd, hb, hb0, hdb, hbs, hbd⟩ :=
    exists_plane_change hR hpc hp0 hdp hη hρ
  have hPd0 : HasFDerivAt P (ContinuousLinearMap.id ℝ _) 0 := by
    have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => up (p (fl x)) + (0, 0, x.2.2))
        (up.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp fl) +
          (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) 0 := by
      have hpd := ((hpc.contDiffAt (ball_mem_nhds 0 hR)).differentiableAt one_ne_zero).hasFDerivAt
      rw [hdp] at hpd
      exact (up.hasFDerivAt.comp (0 : ℝ × ℝ × ℝ)
        ((show HasFDerivAt p _ (fl 0) from (map_zero fl).symm ▸ hpd).comp (0 : ℝ × ℝ × ℝ)
        fl.hasFDerivAt)).add ((hasFDerivAt_const (0 : ℝ) _).prodMk ((hasFDerivAt_const (0 : ℝ) _
          ).prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)))
    refine (h2.congr_fderiv (by ext <;> simp [fl, up])).congr_of_eventuallyEq ?_
    filter_upwards [hPnear] with x hx
    rw [hx]
    simp [up, fl]
  have hP0 : P 0 = 0 := by
    rw [hPnear.self_of_nhds]
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero, hp0]
  have hPs0 : P.symm 0 = 0 := by conv_lhs => rw [← hP0, Homeomorph.symm_apply_apply]
  have hPs3 : ∀ x, (P.symm x).2.2 = x.2.2 := fun x => by
    conv_rhs => rw [← P.apply_symm_apply x, hP3]
  -- the crease
  set q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => if 0 < x.2.2 then Φ (P.symm x) else x with hq
  obtain ⟨R', hR', hnear⟩ : ∃ R' > (0 : ℝ), ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R',
      P.symm x ∈ ball (0 : ℝ × ℝ × ℝ) R ∧
        P (P.symm x) = ((p (fl (P.symm x))).1, (p (fl (P.symm x))).2, (P.symm x).2.2) := by
    have ht : Tendsto P.symm (𝓝 0) (𝓝 0) := by
      simpa [hPs0] using P.symm.continuous.tendsto (0 : ℝ × ℝ × ℝ)
    obtain ⟨R', hR', h⟩ := Metric.eventually_nhds_iff_ball.1
      (ht.eventually ((eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR)).and hPnear))
    exact ⟨R', hR', fun x hx => ⟨(h x hx).1, (h x hx).2⟩⟩
  have hqP : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R' ∩ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2},
      q x = Φ (P.symm x) := fun x hx => by
    by_cases h : 0 < x.2.2
    · exact if_pos h
    have h3 : x.2.2 = 0 := le_antisymm (not_lt.1 h) hx.2
    rw [show q x = x from if_neg h]
    obtain ⟨hball, hPP⟩ := hnear x hx.1
    rw [P.apply_symm_apply, hPs3, h3] at hPP
    have e : P.symm x = up (fl (P.symm x)) := Prod.ext rfl (Prod.ext rfl ((hPs3 x).trans h3))
    refine hPP.trans ?_
    have h3' := hplane _ hball ((hPs3 x).trans h3)
    refine Prod.ext ?_ (Prod.ext ?_ h3'.symm) <;> simp only [p, ← e] <;> rfl
  have hqM : ∀ x : ℝ × ℝ × ℝ, x.2.2 ≤ 0 → q x = x := fun x hx => if_neg hx.not_gt
  have hmapsP : MapsTo P.symm {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} := fun x hx =>
    show (0 : ℝ) ≤ (P.symm x).2.2 from (hPs3 x).symm ▸ hx
  have hqd : HasFDerivWithinAt q D {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} 0 := by
    have hs : HasFDerivAt P.symm (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) 0 := by
      have h1 := (hPi.differentiable one_ne_zero (0 : ℝ × ℝ × ℝ)).hasFDerivAt
      have h2 := (show HasFDerivAt P.symm (fderiv ℝ P.symm 0) (P 0) from hP0.symm ▸ h1).comp
        (0 : ℝ × ℝ × ℝ) hPd0
      rw [show P.symm ∘ P = id from funext P.symm_apply_apply, ContinuousLinearMap.comp_id] at h2
      rwa [h2.unique (hasFDerivAt_id _)] at h1
    have h1 : HasFDerivWithinAt (Φ ∘ P.symm) (D.comp (ContinuousLinearMap.id ℝ _))
        {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} 0 :=
      (by rwa [hPs0] :
          HasFDerivWithinAt Φ D {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} (P.symm 0)).comp (0 : ℝ × ℝ × ℝ)
        hs.hasFDerivWithinAt hmapsP
    rw [ContinuousLinearMap.comp_id] at h1
    refine h1.congr_of_eventuallyEq ?_ (hqP 0 ⟨mem_ball_self hR', le_refl (0 : ℝ)⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hR')] with
      x hx hx' using hqP x ⟨hx', hx⟩
  obtain ⟨H, hHfix, hHplane, hHpos, hHq, hHP, -, hHd, -⟩ := exists_crease_change (q := q) hR'
    ((hΦ.comp hPi.contDiffOn fun x hx => ⟨(hnear x hx.1).1, hmapsP hx.2⟩).congr hqP)
    (contDiff_id.contDiffOn.congr fun x hx => hqM x hx.2)
    (fun x _ h => hqM x h.le) hqd
    ((hasFDerivWithinAt_id (0 : ℝ × ℝ × ℝ) _).congr (fun x hx => hqM x hx) (hqM 0 (le_refl 0)))
    hfix (fun a b => rfl) hpos (by simp) hV isOpen_univ
    (fun c hc => hsegV ⟨c, hc, rfl⟩) (fun c _ => mem_univ _) hρ
  have hmaps : MapsTo P {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} := fun x hx =>
    show (0 : ℝ) ≤ (P x).2.2 from (hP3 x).symm ▸ hx
  refine ⟨P.trans H, b, fun x hx => ?_, fun x => ?_, fun x hx => ?_, ?_,
    hHP.comp hP.contDiffOn hmaps,
    fun x hx => ?_, hb, hb0, hdb, hbs, hbd⟩
  · show H (P x) = x
    rw [hPfix x hx, hHfix x hx]
  · show 0 < x.2.2 ↔ 0 < (H (P x)).2.2
    rw [← hHpos, hP3]
  · show H (P x) = _
    rw [hHplane _ ((hP3 x).trans hx), hPplane x hx]
  · filter_upwards [(P.continuous.tendsto' 0 0 hP0).eventually
      (hHq.and (eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR')))] with x hx h3
    show H (P x) = Φ x
    rw [hx.1, hqP _ ⟨hx.2, hmaps h3⟩, P.symm_apply_apply]
  · have hu : UniqueDiffWithinAt ℝ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} x := uniqueDiffOn_convex
      (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      ⟨(0, 0, 1), mem_interior.2 ⟨{y | 0 < y.2.2}, fun y hy => le_of_lt (α := ℝ) hy,
        isOpen_lt continuous_const (by fun_prop), by norm_num⟩⟩ x hx
    have hc := (((hHP.differentiableOn one_ne_zero) _ (hmaps hx)).hasFDerivWithinAt.comp x
      (hP.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt hmaps).fderivWithin hu
    show fderivWithin ℝ (H ∘ P) {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} x ∈ U
    rw [hc]
    exact hVU _ (hHd _ (hmaps hx)) _ (hPd x)

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
