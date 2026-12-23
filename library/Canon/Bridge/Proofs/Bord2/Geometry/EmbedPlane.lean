/-
A diffeomorphism of the plane pushing early times late away from the top and bottom edges.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedCollar
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Pushing time in the middle heights

For a thin strip of heights at both ends of `[0, 1]` and a thin strip of times at `0`, there is a
diffeomorphism of the plane which keeps heights, is the identity on the two strips of heights and
near the edges of times, has positive Jacobian, and moves the times after the strip of times past
`3 / 4` at all middle heights.

## Main results

* `Bridge.Bord2.exists_planePush`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Bridge.Bord2

/-- The properties of a diffeomorphism of the plane pushing time in the middle heights. -/
structure IsPlanePush (η δ : ℝ) (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  contDiff_symm : ContDiff ℝ ∞ θ.symm
  det_pos : ∀ x, 0 < Canon.planeJacobianDet θ.symm x
  fst_eq : ∀ x, (θ x).1 = x.1
  strictMono : ∀ s, StrictMono fun τ => (θ (s, τ)).2
  eq_of_height : ∀ x : ℝ × ℝ, x.1 ≤ η / 2 ∨ 1 - η / 2 ≤ x.1 → θ x = x
  eq_of_time : ∀ x : ℝ × ℝ, x.2 ≤ δ / 2 ∨ 19 / 20 ≤ x.2 → θ x = x
  le_of_le : ∀ x : ℝ × ℝ, η ≤ x.1 → x.1 ≤ 1 - η → δ ≤ x.2 → 3 / 4 ≤ (θ x).2
  min_le : ∀ x : ℝ × ℝ, δ ≤ x.2 → min x.2 (3 / 4) ≤ (θ x).2

/-- Time can be pushed in the middle heights. -/
theorem exists_planePush {η δ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ θ, IsPlanePush η δ θ := by
  obtain ⟨h, hh, hd, hh0, hh1, hhδ⟩ := exists_push hδ hδ'
  set c : ℝ → ℝ := fun s =>
    MonotoneInterpolation.switch (η / 2) η s * MonotoneInterpolation.switch (η / 2) η (1 - s)
  have hη2 : η / 2 < η := by linarith
  have hc : ContDiff ℝ ∞ c := (MonotoneInterpolation.contDiff_switch _ _).mul
    ((MonotoneInterpolation.contDiff_switch _ _).comp (contDiff_const.sub contDiff_id))
  have hc01 : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (MonotoneInterpolation.switch_nonneg _ _ _)
      (MonotoneInterpolation.switch_nonneg _ _ _),
    mul_le_one₀ (MonotoneInterpolation.switch_le_one _ _ _)
      (MonotoneInterpolation.switch_nonneg _ _ _) (MonotoneInterpolation.switch_le_one _ _ _)⟩
  set k : ℝ × ℝ → ℝ := fun x => x.2 + c x.1 * (h x.2 - x.2)
  set D : ℝ × ℝ → ℝ := fun x => (1 - c x.1) + c x.1 * deriv h x.2
  have hk : ContDiff ℝ ∞ k :=
    contDiff_snd.add ((hc.comp contDiff_fst).mul ((hh.comp contDiff_snd).sub contDiff_snd))
  have hD : ∀ x, 0 < D x := fun x => by
    rcases (hc01 x.1).2.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h1) (mul_nonneg (hc01 x.1).1 (hd _).le)
    · simp only [D, h1, sub_self, zero_add, one_mul]
      exact hd _
  have hkd : ∀ s τ, HasDerivAt (fun t => k (s, t)) (D (s, τ)) τ := fun s τ => by
    have := (hasDerivAt_id' τ).add
      ((((hh.differentiable (by simp) τ).hasDerivAt).sub (hasDerivAt_id' τ)).const_mul (c s))
    exact this.congr_deriv (by simp only [D]; ring)
  have hmono : ∀ s, StrictMono fun t => k (s, t) := fun s =>
    strictMono_of_hasDerivAt_pos (hkd s) fun τ => hD _
  have hid : ∀ s t, t ≤ δ / 2 ∨ 19 / 20 ≤ t → k (s, t) = t := fun s t ht => by
    rcases ht with ht | ht <;> simp [k, hh0 t, hh1 t, ht]
  have hsurj : ∀ s, Function.Surjective fun t => k (s, t) := fun s =>
    (continuous_iff_continuousAt.2 fun τ => (hkd s τ).continuousAt).surjective
      (tendsto_id.congr' ((eventually_ge_atTop (19 / 20)).mono fun t ht =>
        (hid s t (Or.inr ht)).symm))
      (tendsto_id.congr' ((eventually_le_atBot (δ / 2)).mono fun t ht =>
        (hid s t (Or.inl ht)).symm))
  set f : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, k x)
  have hfb : Function.Bijective f := ⟨fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have h2' : k (x.1, x.2) = k (x.1, y.2) := h2.trans (by rw [h1])
    exact Prod.ext h1 ((hmono x.1).injective h2'),
    fun y => ⟨(y.1, (hsurj y.1 y.2).choose),
      Prod.ext rfl (hsurj y.1 y.2).choose_spec⟩⟩
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk hk
  -- the differential
  have hfd : ∀ x : ℝ × ℝ, (fderiv ℝ k x) (0, 1) = D x := fun x => by
    have hp : HasDerivAt (fun t : ℝ => (x.1, t)) ((0 : ℝ), (1 : ℝ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
    have h1 := HasFDerivAt.comp_hasDerivAt (l := k) (f := fun t : ℝ => (x.1, t)) x.2
      (hk.differentiable (by simp) x).hasFDerivAt hp
    exact h1.unique (hkd x.1 x.2)
  have hA : ∀ x, Function.Bijective (fderiv ℝ f x) := fun x => by
    have hfx : fderiv ℝ f x = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ k x) :=
      (hasFDerivAt_fst.prodMk (hk.differentiable (by simp) x).hasFDerivAt).fderiv
    refine LinearMap.injective_iff_surjective.1 ?_ |> fun hs => ⟨?_, hs⟩ <;>
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv1 : v.1 = 0 := by
        have := congrArg Prod.fst hv
        simpa [hfx] using this
      have hv2 : fderiv ℝ k x v = 0 := by
        have := congrArg Prod.snd hv
        simpa [hfx] using this
      rw [show v = v.2 • ((0 : ℝ), (1 : ℝ)) by simp [Prod.ext_iff, hv1], map_smul, hfd,
        smul_eq_mul] at hv2
      exact Prod.ext hv1 ((mul_eq_zero.1 hv2).resolve_right (hD x).ne')
  have hf' : ∀ x, ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt f (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := fun x =>
    ⟨(LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (hA x)).toContinuousLinearEquiv,
      (hf.differentiable (by simp) x).hasFDerivAt⟩
  choose A hA' using hf'
  set θ : (ℝ × ℝ) ≃ₜ ℝ × ℝ := (Equiv.ofBijective f hfb).toHomeomorphOfContinuousOpen
    hf.continuous (isOpenMap_of_hasStrictFDerivAt_equiv fun x =>
      (hf.contDiffAt).hasStrictFDerivAt' (hA' x) (by simp))
  have hθs : ContDiff ℝ ∞ θ.symm := θ.contDiff_symm hA' hf
  have hfst : ∀ x, (θ.symm x).1 = x.1 := fun x => by
    conv_rhs => rw [← θ.apply_symm_apply x]
    rfl
  refine ⟨θ, hf, hθs, fun x => ?_, fun _ => rfl, hmono, fun x hx => ?_, fun x hx => ?_,
    fun x h1 h2 h3 => ?_, fun x hx => ?_⟩
  · have hd1 : HasFDerivAt θ.symm ((A (θ.symm x)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) x :=
      θ.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ x) (hA' _)
    rw [Canon.planeJacobianDet, hd1.fderiv]
    have hAv : ∀ v, A (θ.symm x) v = (v.1, fderiv ℝ k (θ.symm x) v) := fun v =>
      DFunLike.congr_fun ((hA' (θ.symm x)).unique ((hasFDerivAt_fst (p := θ.symm x)).prodMk
        (hk.differentiable (by simp) (θ.symm x)).hasFDerivAt)) v
    obtain ⟨v, hv⟩ := (A (θ.symm x)).surjective (1, 0)
    obtain ⟨w, hw⟩ := (A (θ.symm x)).surjective (0, 1)
    have hv1 : v.1 = 1 := (congrArg Prod.fst ((hAv v).symm.trans hv))
    have hw1 : w.1 = 0 := (congrArg Prod.fst ((hAv w).symm.trans hw))
    have hw2 : fderiv ℝ k (θ.symm x) w = 1 := congrArg Prod.snd ((hAv w).symm.trans hw)
    rw [show w = w.2 • ((0 : ℝ), (1 : ℝ)) by simp [Prod.ext_iff, hw1], map_smul, hfd,
      smul_eq_mul] at hw2
    simp only [ContinuousLinearEquiv.coe_coe, ← hv, ← hw, ContinuousLinearEquiv.symm_apply_apply,
      hv1, hw1, one_mul, mul_zero, sub_zero]
    by_contra hle
    nlinarith [hD (θ.symm x)]
  · refine Prod.ext rfl ?_
    have h0 : c x.1 = 0 := by
      rcases hx with hx | hx
      · simp [c, MonotoneInterpolation.switch_of_le hη2 hx]
      · simp [c, MonotoneInterpolation.switch_of_le hη2 (show 1 - x.1 ≤ η / 2 by linarith)]
    show k x = x.2
    simp [k, h0]
  · exact Prod.ext rfl (hid x.1 x.2 hx)
  · have h4 : c x.1 = 1 := by
      simp [c, MonotoneInterpolation.switch_of_ge hη2 h1,
        MonotoneInterpolation.switch_of_ge hη2 (show η ≤ 1 - x.1 by linarith)]
    show 3 / 4 ≤ k x
    simpa [k, h4] using hhδ _ h3
  · show min x.2 (3 / 4) ≤ x.2 + c x.1 * (h x.2 - x.2)
    nlinarith [hhδ _ hx, (hc01 x.1).1, (hc01 x.1).2, min_le_left x.2 (3 / 4),
      min_le_right x.2 (3 / 4)]

end Bridge.Bord2
