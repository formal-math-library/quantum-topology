/-
Tests for the Stokes constants of transseries with powers of the variable.
-/
import Canon.KnotResurgence.WeightedJump.Sanity
import Canon.KnotResurgence.WeightedStokes
import Canon.Lemmas.FurtherTheory.KnotResurgence.MirrorBranch
import Canon.Lemmas.KnotResurgence.WeightedStokesLaw

/-!
# Tests: Stokes constants with powers of `τ` in the upper half-plane

* the Stokes constants of a family are those of its transseries with one common power, and are
  given back by the law on the rays of the other half-plane; a common shift of powers is immaterial;
* the Stokes matrix `S⁺` reads only constants at points of the upper half-plane, and data changed
  off it remain data with the same `S⁺`;
* a branch point at `1` seen against `τ^(-1) X` has the constant `-2πi`, neither the opposite one
  nor, without the powers, this one; its matrix `S⁺` is the jump of the transseries across the
  half-plane;
* the negative real ray belongs to `S⁻`; the origin carries no constant; singularities off the
  lattice are excluded.
-/

noncomputable section

open Complex Filter Set

open scoped Real Topology

namespace StatementNotions.WeightedStokesSanity

open PowerSeries PowerSeries.LogLaplace Resurgence Resurgence.StokesSanity
  Resurgence.StokesSanity.Branch Resurgence.HalfPlaneSums ExponentialFamily MirrorBranch

theorem ray_ne_zero {t : ℝ} (ht : 0 < t) (θ : ℝ) : (t : ℂ) * Circle.exp θ ≠ 0 :=
  mul_ne_zero (by exact_mod_cast ht.ne') (Circle.coe_ne_zero _)

/-- **One common power gives the Stokes constants back**: together with the same law on the rays
with arguments in `[π, 2π)`. -/
theorem isStokesData_iff {J : Type*} (F : ExponentialFamily J) (c : ℂ) (S : J → J → ℤ → ℂ) :
    F.IsStokesData S ↔
      IsUpperWeightedStokesData F (fun _ => c) S ∧
        ∀ θ ∈ Ico π (2 * π), ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
          (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
            (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
          ∀ σ, HasSum
            (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
              cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) * lower p.1.1)
            (upper σ - lower σ) :=
  isStokesData_iff_isUpperWeightedStokesData F c S

/-- The Stokes constants of a family are those of its transseries with any common power. -/
theorem of_isStokesData {J : Type*} {F : ExponentialFamily J} {S : J → J → ℤ → ℂ}
    (h : F.IsStokesData S) (c : ℂ) : IsUpperWeightedStokesData F (fun _ => c) S :=
  ((isStokesData_iff F c S).1 h).1

/-- Only the differences of the powers matter. -/
theorem add_const_iff {J : Type*} (F : ExponentialFamily J) (w : J → ℂ) (c : ℂ)
    (S : J → J → ℤ → ℂ) :
    IsUpperWeightedStokesData F (fun σ => c + w σ) S ↔ IsUpperWeightedStokesData F w S := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun θ _ =>
    exists_congr fun r => and_congr_right fun _ => forall₂_congr fun t ht =>
      exists₂_congr fun u l => and_congr_right fun _ => forall_congr' fun σ => ?_
  have hne := ray_ne_zero ht.1 θ
  have hc : ((t : ℂ) * Circle.exp θ) ^ c ≠ 0 :=
    (cpow_ne_zero_iff (x := (_ : ℂ)) (y := c)).mpr (.inl hne)
  simp only [cpow_add _ _ hne]
  refine Iff.trans ?_ (hasSum_mul_left_iff hc)
  exact iff_of_eq (congrArg₂ (fun f v => HasSum f v _) (funext fun p => by ring) (by ring))

theorem chainProduct_congr {J : Type*} (F : ExponentialFamily J) {S S' : J → J → ℤ → ℂ}
    (h : ∀ σ σ' k, F.singularPoint σ σ' k ∈ upperHalf → S σ σ' k = S' σ σ' k) :
    ∀ (a : J) (c : List (J × ℤ)),
      (∀ z ∈ List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c,
        z ∈ upperHalf) → chainProduct S a c = chainProduct S' a c
  | _, [], _ => rfl
  | a, p :: c, hz => by
      simp only [List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
      simp only [chainProduct]
      rw [h _ _ _ hz.1, chainProduct_congr F h p.1 c hz.2]

/-- **`S⁺` reads no constant at a point outside the upper half-plane**, so those left
unconstrained do not enter it. -/
theorem upperStokesMatrix_congr {J : Type*} (F : ExponentialFamily J) {S S' : J → J → ℤ → ℂ}
    (h : ∀ σ σ' k, F.singularPoint σ σ' k ∈ upperHalf → S σ σ' k = S' σ σ' k) :
    F.upperStokesMatrix S = F.upperStokesMatrix S' := by
  funext a b n
  exact finsum_mem_congr rfl fun c hc => chainProduct_congr F h a c hc.2.2.1

/-- **The constants left free do not matter**: changed off the upper half-plane, the data remain
data and have the same `S⁺`. -/
theorem free_off_upperHalf {J : Type*} {F : ExponentialFamily J} {w : J → ℂ}
    {S S' : J → J → ℤ → ℂ} (h : IsUpperWeightedStokesData F w S)
    (h0 : ∀ σ σ' k, F.singularPoint σ σ' k = 0 → S' σ σ' k = 0)
    (he : ∀ σ σ' k, F.singularPoint σ σ' k ∈ upperHalf → S' σ σ' k = S σ σ' k) :
    IsUpperWeightedStokesData F w S' ∧ F.upperStokesMatrix S' = F.upperStokesMatrix S := by
  refine ⟨⟨h.1, h0, fun θ hθ => ?_⟩, upperStokesMatrix_congr F he⟩
  obtain ⟨r, hr, h⟩ := h.2.2 θ hθ
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨u, l, hl, hs⟩ := h t ht
  refine ⟨u, l, hl, fun σ => (hs σ).congr_fun fun p => ?_⟩
  obtain ⟨s, hs0, hp⟩ := p.2
  rw [he _ _ _ ?_]
  rw [hp]
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · exact Or.inr ⟨by simp, by simpa using hs0⟩
  · refine Or.inl ?_
    rw [im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_im]
    exact mul_pos hs0 (Real.sin_pos_of_mem_Ioo ⟨hθ0, hθ.2⟩)

/-! ### A branch point against `τ^(-1) X` -/

/-- **The example**: `-2πi` is the constant of the branch point at `1` of the first series
against `τ^(-1) X`. -/
theorem isUpperWeightedStokesData_mirrorX :
    IsUpperWeightedStokesData mirrorX ![0, -1] mirrorConstants := by
  have hsp := singularPoint_branchX.2
  refine ⟨fun σ => ?_, fun a b k h => ?_, fun θ hθ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · fin_cases σ
    · exact continuesOutside_rescale_neg ⟨1, 0, hsp⟩
    · simpa [mirrorX] using continuesOutside_linear 0 1 _
  · simp only [mirrorConstants]
    rw [if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    simp [hsp] at h
  set τ := (t : ℂ) * Circle.exp θ with hτ
  have hne : τ ≠ 0 := ray_ne_zero ht.1 θ
  obtain ⟨a, b, ha, hb, hab⟩ := MirrorBranch.exists_lateralLimits ht.1 hθ
  rw [← hτ] at ha hb hab
  refine ⟨![a, τ], ![b, τ], fun σ => ?_, fun σ => ?_⟩
  · fin_cases σ
    · exact ⟨ha, hb⟩
    · exact ⟨hasLateralLimit_X τ nhdsWithin_le_nhds, hasLateralLimit_X τ nhdsWithin_le_nhds⟩
  have honly : ∀ p : mirrorX.onRay σ θ, mirrorConstants σ p.1.1 p.1.2 ≠ 0 →
      σ = 0 ∧ p.1 = (1, 0) ∧ θ = 0 := by
    intro p hp
    simp only [mirrorConstants, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := hp
    obtain ⟨s, hs, he⟩ := p.2
    refine ⟨h0, Prod.ext h1 h2, ?_⟩
    subst h0
    rw [h1, h2, hsp] at he
    by_contra h
    have hi := congrArg Complex.im he
    rw [one_im, im_ofReal_mul, im_circle] at hi
    exact mul_ne_zero hs.ne' (Real.sin_pos_of_mem_Ioo
      ⟨lt_of_le_of_ne hθ.1 (Ne.symm h), hθ.2⟩).ne' hi.symm
  by_cases h : σ = 0 ∧ θ = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hmem : ((1 : Fin 2), (0 : ℤ)) ∈ mirrorX.onRay 0 0 := ⟨1, one_pos, by simp [hsp]⟩
    convert hasSum_single (⟨_, hmem⟩ : mirrorX.onRay 0 0) fun p hp => ?_ using 1
    · simp [hab, mirrorConstants, hsp, cpow_neg_one, hne]
    · rw [show mirrorConstants 0 p.1.1 p.1.2 = 0 from by
        by_contra h; exact hp (Subtype.ext (honly p h).2.1)]
      ring
  · have hz : ∀ p : mirrorX.onRay σ θ, mirrorConstants σ p.1.1 p.1.2 = 0 := fun p => by
      by_contra h'
      exact h ⟨(honly p h').1, (honly p h').2.2⟩
    have hv : ![a, τ] σ - ![b, τ] σ = 0 := by
      fin_cases σ
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hab, if_neg fun h0 => h ⟨rfl, h0⟩]
      · simp
    rw [hv, mul_zero]
    exact hasSum_zero.congr_fun fun p => by simp [hz p]

/-- Its matrix `S⁺` is the identity with `-2πi` in the place `(0, 1)`, which is the jump of the
transseries `log`, `τ^(-1) X` across the upper half-plane. -/
theorem upperStokesMatrix_mirrorX :
    mirrorX.upperStokesMatrix mirrorConstants = branchMatrix ∧
      mirrorX.HasWeightedUpperJump ![0, -1] (mirrorX.upperStokesMatrix mirrorConstants) := by
  have h : mirrorX.upperStokesMatrix mirrorConstants = branchMatrix := by
    funext a b n
    rw [show mirrorConstants = single 0 1 0 (-(2 * π * I)) from rfl]
    simp [upperStokesMatrix, stokesMatrix_single, branchMatrix,
      singularPoint_branchX.2, upperHalf]
  exact ⟨h, h ▸ WeightedJumpSanity.hasWeightedUpperJump_mirrorX⟩

/-- At the branch point: for any data with powers `0`, `w`, the constant times `τ^w` times `τ`
is `-2πi` at all small positive `τ`. -/
theorem mirrorX_equation {w : ℂ} {S : Fin 2 → Fin 2 → ℤ → ℂ}
    (h : IsUpperWeightedStokesData mirrorX ![0, w] S) :
    ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, S 0 1 0 * ((t : ℂ) ^ w * t) = -(2 * π * I) := by
  obtain ⟨r, hr, hS⟩ := h.2.2 0 ⟨le_rfl, Real.pi_pos⟩
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨upper, lower, hlat, hsum⟩ := hS t ht
  have hτ : (t : ℂ) * Circle.exp 0 = t := by simp
  rw [hτ] at hlat hsum
  obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralBorelSums ht.1
  have hu : upper 0 = a := hasLateralLimit_unique (hlat 0).1 (lateralLimit_rescale_neg ha)
  have hl : lower 0 = b := hasLateralLimit_unique (hlat 0).2 (lateralLimit_rescale_neg hb)
  have hl1 : lower 1 = t :=
    hasLateralLimit_unique (hlat 1).2 (hasLateralLimit_X _ nhdsWithin_le_nhds)
  have hmem : ((1 : Fin 2), (0 : ℤ)) ∈ mirrorX.onRay 0 0 :=
    ⟨1, one_pos, by simp [singularPoint_branchX.2]⟩
  have key := (hasSum_single (⟨_, hmem⟩ : mirrorX.onRay 0 0) fun p hp =>
    absurd (Subtype.ext (onRay_zero p)) hp).unique (hsum 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    singularPoint_branchX.2, hl1, hu, hl, hab, cpow_zero, one_mul] at key
  have he : cexp (-1 / (t : ℂ)) = cexp (1 / (-t : ℂ)) := by ring_nf
  rw [he] at key
  refine mul_right_cancel₀ (exp_ne_zero (1 / (-t : ℂ))) ?_
  linear_combination key

/-- **The constant is unique**: whatever the data, that of the branch point at `1` against
`τ^(-1) X` is `-2πi`. -/
theorem mirrorX_constant {S : Fin 2 → Fin 2 → ℤ → ℂ}
    (h : IsUpperWeightedStokesData mirrorX ![0, -1] S) : S 0 1 0 = -(2 * π * I) := by
  obtain ⟨r, hr, he⟩ := mirrorX_equation h
  have h1 := he (r / 2) ⟨half_pos hr, half_lt_self hr⟩
  have hne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
  rwa [cpow_neg_one, inv_mul_cancel₀ hne, mul_one] at h1

/-- Without the powers `-2πi` is not the constant. -/
theorem not_mirrorX_unweighted : ¬ IsUpperWeightedStokesData mirrorX ![0, 0] mirrorConstants := by
  intro h
  obtain ⟨r, hr, he⟩ := mirrorX_equation h
  have hq : (0 : ℝ) < min r 1 / 2 := by positivity
  have h1 := he (min r 1 / 2) ⟨hq, by linarith [min_le_left r 1]⟩
  simp only [mirrorConstants, and_self, if_true, cpow_zero, one_mul] at h1
  have h2 := mul_left_cancel₀ (neg_ne_zero.mpr two_pi_I_ne_zero)
    (h1.trans (mul_one _).symm)
  have : (min r 1 / 2 : ℝ) = 1 := by exact_mod_cast h2
  linarith [min_le_right r 1]

/-- The constant of opposite sign is wrong. -/
theorem not_mirrorX_neg : ¬ IsUpperWeightedStokesData mirrorX ![0, -1] (-mirrorConstants) := by
  intro h
  have h1 := mirrorX_constant h
  simp [mirrorConstants] at h1
  exact two_pi_I_ne_zero (CharZero.eq_neg_self_iff.mp h1)

/-- The negative real ray is not among those of `S⁺`: there a constant is free, though the
branch point at `-1` of the first series of `branchX` has a jump. -/
theorem negativeAxis_free : IsUpperWeightedStokesData branchX ![0, -1] 0 := by
  refine ⟨fun σ => ?_, fun _ _ _ _ => rfl, fun θ hθ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · fin_cases σ
    · exact continuesOutside_logSeries ⟨1, 0, singularPoint_branchX.1⟩
    · exact (continuesOutside_one_X _).2
  have h := eventually_hasBorelSumAlong (mem_slitPlane_upper ht.1 hθ)
  set τ := (t : ℂ) * Circle.exp θ
  refine ⟨![laplace 1 τ, τ], ![laplace 1 τ, τ], fun σ => ?_, fun σ => ?_⟩
  · fin_cases σ
    · exact ⟨hasLateralLimit_of_sums (h.filter_mono nhdsWithin_le_nhds),
        hasLateralLimit_of_sums (h.filter_mono nhdsWithin_le_nhds)⟩
    · exact ⟨lateralLimit_X τ nhdsWithin_le_nhds, lateralLimit_X τ nhdsWithin_le_nhds⟩
  · rw [sub_self, mul_zero]
    exact hasSum_zero.congr_fun fun p => by simp

/-- A constant at the origin of the Borel plane is none. -/
theorem not_constant_origin :
    ¬ IsUpperWeightedStokesData twin (fun _ => 0) fun _ _ k => if k = 0 then 1 else 0 := by
  rintro ⟨-, h, -⟩
  simpa using h 0 0 0 (by simp [ExponentialFamily.singularPoint])

/-- The series with transform `log (1 + ζ)` by itself has no constants: its singularity is off
the lattice. -/
theorem not_logSeries_alone (S : Unit → Unit → ℤ → ℂ) :
    ¬ IsUpperWeightedStokesData (⟨fun _ => 0, fun _ => logSeries⟩ : ExponentialFamily Unit)
      (fun _ => 0) S := by
  rintro ⟨hc, -, -⟩
  let γ : C(unitInterval, ℂ) := ⟨fun t => -((t : ℝ) : ℂ), by fun_prop⟩
  have h0 : γ 0 = 0 := by simp [γ]
  have hav : ∀ t, t ≠ 0 → γ t ∉ {ι | ∃ σ' k,
      (⟨fun _ => 0, fun _ => logSeries⟩ : ExponentialFamily Unit).singularPoint () σ' k = ι} := by
    rintro t ht ⟨⟨⟩, k, hk⟩
    have := congrArg Complex.re hk
    simp [γ, ExponentialFamily.singularPoint] at this
    exact ht this
  obtain ⟨g, hg, hga, hgc⟩ := (hc ()).2 γ h0 hav
  have hlt : ∀ t : unitInterval, t < 1 → 1 + γ t ∈ slitPlane := fun t ht =>
    mem_slitPlane_iff.mpr <| .inl <| by
      simpa [γ] using (show (t : ℝ) < 1 from ht)
  have heq := PowerSeries.BorelSummationSanity.continuation_eq_before_one (h := fun z => log (1 + z))
    h0 hasFPowerSeriesAt_logSeries
    (fun t ht => (analyticAt_const.add analyticAt_id).clog (hlt t ht)) hg hga hgc
  have : (𝓝[<] (1 : unitInterval)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  have hlim : Tendsto (fun t : unitInterval => cexp (g 1 (γ t))) (𝓝[<] 1)
      (𝓝 (cexp (g 1 (γ 1)))) :=
    (((hga 1).continuousAt.cexp).comp γ.continuous.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim' : Tendsto (fun t : unitInterval => cexp (g 1 (γ t))) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : unitInterval => 1 + γ t) (𝓝[<] 1) (𝓝 0) :=
      ((continuous_const.add γ.continuous).tendsto' 1 0 (by simp [γ])).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hgc 1), self_mem_nhdsWithin] with t h2 h3
    rw [(h2.symm.trans (heq t h3)).eq_of_nhds, exp_log]
    exact slitPlane_ne_zero (hlt t h3)
  exact exp_ne_zero _ (tendsto_nhds_unique hlim hlim')

end StatementNotions.WeightedStokesSanity

end
