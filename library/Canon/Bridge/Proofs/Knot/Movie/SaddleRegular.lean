import Canon.Bridge.Proofs.Knot.Movie.SaddleWeights
import Canon.Bridge.Proofs.Knot.Movie.CircleRegular
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Saddles without further critical points

A cobordism with a saddle over a parallelogram is isotopic, relative to its ends, to one that rests
outside the parallelogram, is flat over it and has one critical point, non-degenerate and no
extremum of the time: a small shear of the time by `β p² + u q + v q²` removes all the others.

## Main definitions

* `Canon.LinkCobordism.IsFlatSaddle`.

## Main results

* `Canon.LinkCobordism.IsSaddleShape.exists_regular`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- A derivative is not negative where the function does not fall to the right. -/
theorem nonneg_of_hasDerivAt_of_eventually_le {φ : ℝ → ℝ} {D x : ℝ} (hd : HasDerivAt φ D x)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), φ x ≤ φ (x + r)) : 0 ≤ D := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  exact smul_nonneg (inv_nonneg.2 (le_of_lt hr0)) (sub_nonneg.2 hr)

namespace LinkCobordism

variable {L₀ L₁ : Link} {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h τ σ m δ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- Outside the closed set `A` of the plane the surface rests, over it it lies at the height `h`,
and the time has one critical point, over the interior, non-degenerate and no extremum. -/
structure IsFlatSaddle (T : LinkCobordism L₀ L₁) (A : Set (ℝ × ℝ)) (h : ℝ) (M : SpaceTime) :
    Prop where
  /-- The set is closed. -/
  isClosed : IsClosed A
  /-- The critical point lies over its interior. -/
  shadow_mem : shadowPoint M ∈ interior A
  /-- Outside the surface rests. -/
  outside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ A → ((x, t) ∈ T.carrier ↔ x ∈ L₀.image)
  /-- Over the set it has the height `h`. -/
  flat : ∀ p ∈ T.carrier, shadowPoint p ∈ A → p.1 2 = h
  /-- Its points over the set come from over the interior. -/
  mem_closure : ∀ p ∈ T.carrier, shadowPoint p ∈ A →
    p ∈ closure {q ∈ T.carrier | shadowPoint q ∈ interior A}
  /-- The time has one critical point. -/
  critical : ∀ q, T.IsCriticalPoint q → q = M
  /-- It is non-degenerate. -/
  nondegenerate : T.IsNondegenerateCriticalPoint M
  /-- It is no extremum of the time. -/
  not_extr : ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier M

/-- The weight of the shear of a saddle at given coordinates and time. -/
def saddleShear (β : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  β (z.2, t) * z.1 ^ 2 + u t * z.2 + v t * z.2 ^ 2

/-- Its derivative in the time. -/
def saddleShearRate (β : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  fderiv ℝ β (z.2, t) (0, 1) * z.1 ^ 2 + deriv u t * z.2 + deriv v t * z.2 ^ 2

variable {S : LinkCobordism L₀ L₁} {p : SpaceTime} {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
  {β : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {B : SpaceTime → ℝ}

/-- Along a line of coordinates through a stationary point of `t + δ B` on a graph its derivative
vanishes. -/
theorem IsSquareGraph.hasDerivAt_sheared (hG : S.IsSquareGraph e h p U f)
    (hB : Differentiable ℝ B) {z : ℝ × ℝ} (hz : z ∈ U)
    (hcrit : S.IsShearCritical B δ (squarePoint e h z (f z))) (w : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => f (z + r • w) + δ * B (squarePoint e h (z + r • w) (f (z + r • w))))
      0 0 := by
  have hline : HasDerivAt (fun r : ℝ => z + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hf : HasDerivAt (fun r : ℝ => f (z + r • w)) (fderiv ℝ f z w) 0 :=
    ((hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  obtain ⟨D, hDv, hD⟩ := hasFDerivAt_flatPoint h (e z)
  have he : HasFDerivAt e e.toContinuousAffineMap.contLinear z :=
    e.toContinuousAffineMap.hasFDerivAt
  have hpt : HasDerivAt (fun r : ℝ => squarePoint e h (z + r • w) (f (z + r • w)))
      ((flatPoint 0 (e.toContinuousAffineMap.contLinear w), fderiv ℝ f z w) : SpaceTime) 0 := by
    refine (HasDerivAt.prodMk ?_ hf : HasDerivAt (fun r : ℝ =>
      (flatPoint h (e (z + r • w)), f (z + r • w))) _ 0)
    rw [← hDv]
    exact hD.comp_hasDerivAt_of_eq (0 : ℝ) (he.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
      (by simp)
  have := hf.add (((hB (squarePoint e h z (f z))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpt
    (by simp)).const_mul δ)
  exact this.congr_deriv (hG.stationary B hB δ z hz hcrit w)

namespace IsSaddleShape

/-- Near a critical point a small shear has no stationary point but the middle of the change. -/
theorem eventually_isShearCritical_eq (hS : S.IsSaddleShape e h τ σ γ)
    (hW : S.IsSaddleWeight e h τ σ m β u v) (hup : S.IsUprightNearEnds) (hp : S.IsCriticalPoint p)
    (hB : Differentiable ℝ B)
    (hBS : ∀ q ∈ S.carrier, B q = saddleShear β u v (squareCoords e q) q.2) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[S.carrier] p,
      S.IsShearCritical B x.1 x.2 → x.2 = squarePoint e h (0, m) τ := by
  obtain ⟨hi, hint⟩ := hS.coords_mem_of_isCriticalPoint hup hp
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph hp hi hint
  obtain ⟨s, hs1, hrad⟩ := hS.exists_radialSign hp hi hint
  set z₀ := squareCoords e p
  set G : ℝ × ℝ → SpaceTime := fun z => squarePoint e h z (f z)
  have hGS : ∀ z ∈ U, B (G z) = saddleShear β u v z (f z) := fun z hz => by
    simpa [G] using hBS _ (hG.mem_carrier z hz)
  have hfc : ContinuousAt f z₀ :=
    hG.contDiffOn.continuousOn.continuousAt (hG.isOpen.mem_nhds hG.mem)
  -- conditions on the coordinates
  have hsign : ∀ᶠ z in 𝓝 z₀, 0 < s * β (z.2, f z) :=
    (continuousAt_const.mul (hW.contDiff_radial.continuous.continuousAt.comp
      (continuous_snd.continuousAt.prodMk hfc))).eventually_const_lt
      (show 0 < s * β (z₀.2, f z₀) by rw [hG.apply_coords]; exact hW.radial p hp s hrad)
  obtain ⟨ra, hra, rb, hrb, hradab⟩ := eventually_prod_iff.1 hrad
  have hradW : ∀ᶠ z in 𝓝 z₀, ra (G z) ∧ rb (G z) :=
    hG.tendsto_lift.eventually (hra.and hrb)
  obtain ⟨W, hWnhds, hWsub⟩ : ∃ W : Set (ℝ × ℝ), W ∈ 𝓝 z₀ ∧ ∀ z ∈ W, z ∈ U ∧
      0 < s * β (z.2, f z) ∧ (ra (G z) ∧ rb (G z)) :=
    ⟨_, (hG.isOpen.eventually_mem hG.mem).and (hsign.and hradW), fun z hz => hz⟩
  have haxial : ∀ᶠ z in 𝓝 z₀, z.1 = 0 →
      (axialSlope e u v (G z) = 0 → G z = squarePoint e h (0, m) τ) ∧
      (axialSlope e u v (G z) ≠ 0 →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ axialSlope e u v (G z) * (f (z + r • (0, 1)) - f z)) := by
    by_cases h0 : z₀.1 = 0
    swap
    · exact (continuous_fst.continuousAt.eventually_ne h0).mono fun z hz h' => absurd h' hz
    obtain ⟨ha₁, ha₂⟩ := hW.axial p hp h0
    obtain ⟨aa, haa, ab, hab, haxab⟩ := eventually_prod_iff.1 ha₁
    filter_upwards [eventually_eventually_nhds.2 (hG.tendsto_lift.eventually (haa.and hab)),
      hG.tendsto_lift.eventually ha₂, hG.isOpen.eventually_mem hG.mem] with z hz hz₂ hzU hz0
    refine ⟨fun hk => hz₂ (by simpa [G] using hz0) hk, fun hk => ?_⟩
    have hzc : Tendsto (fun r : ℝ => z + r • ((0 : ℝ), (1 : ℝ))) (𝓝[>] 0) (𝓝 z) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hkc : ContinuousAt (fun y => axialSlope e u v (G y)) z := by
      have h1 : ContinuousAt f z := hG.contDiffOn.continuousOn.continuousAt (hG.isOpen.mem_nhds hzU)
      simp only [G, axialSlope, squareCoords_squarePoint, squarePoint_snd]
      exact (hW.contDiff_linear.continuous.continuousAt.comp h1).add
        ((continuousAt_const.mul (hW.contDiff_square.continuous.continuousAt.comp h1)).mul
          continuous_snd.continuousAt)
    filter_upwards [hzc.eventually hz, hzc.eventually ((hkc.const_mul (axialSlope e u v (G z)))
      |>.eventually_const_lt (mul_self_pos.2 hk)), self_mem_nhdsWithin] with r hr hr' hr0
    simpa [G] using haxab hz.self_of_nhds.1 hr.2 (by simpa [G] using hz0)
      (by simpa [G] using hz0) (by simpa [G] using hr0) (by simpa [G] using hr')
  have hfac : ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝 z₀, 0 < 1 + x.1 * saddleShearRate β u v x.2 (f x.2) := by
    have hr : ContinuousAt (fun z => saddleShearRate β u v z (f z)) z₀ := by
      have h2 : ContinuousAt (fun z : ℝ × ℝ => z.2) z₀ := continuous_snd.continuousAt
      have hb : ContinuousAt (fun z => fderiv ℝ β (z.2, f z) (0, 1)) z₀ :=
        (((hW.contDiff_radial.continuous_fderiv (by simp)).continuousAt.comp
          (h2.prodMk hfc))).clm_apply continuousAt_const
      exact ((hb.mul (continuous_fst.continuousAt.pow 2)).add
        (((hW.contDiff_linear.continuous_deriv (by simp)).continuousAt.comp hfc).mul h2)).add
        (((hW.contDiff_square.continuous_deriv (by simp)).continuousAt.comp hfc).mul (h2.pow 2))
    have := tendsto_const_nhds (x := (1 : ℝ)).add ((tendsto_fst (f := 𝓝 (0 : ℝ))).mul
      (hr.tendsto.comp tendsto_snd))
    simp only [zero_mul, add_zero] at this
    exact this.eventually_const_lt one_pos
  have hcoords : Tendsto (squareCoords e) (𝓝[S.carrier] p) (𝓝 z₀) :=
    ((continuous_squareCoords e).tendsto p).mono_left nhdsWithin_le_nhds
  filter_upwards [((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk
      (hcoords.comp tendsto_snd)).eventually hfac, (hcoords.comp tendsto_snd).eventually
      ((eventually_eventually_nhds.2 hWnhds).and haxial),
    tendsto_snd.eventually hG.eventually_mem, tendsto_fst.eventually self_mem_nhdsWithin]
    with ⟨d, q⟩ hfacq hzq hgq hd hcrit
  simp only [Function.comp_apply] at hfacq hzq hgq
  obtain ⟨-, hqeq⟩ := hgq
  set z := squareCoords e q
  obtain ⟨hWz, hax⟩ := hzq
  obtain ⟨hzU, hβz, hraz, -⟩ := hWsub z hWz.self_of_nhds
  rw [hqeq] at hcrit ⊢
  have hd' : (0 : ℝ) < d := hd
  -- the derivative along a line of coordinates
  have hderiv : ∀ w : ℝ × ℝ, ∃ D, HasDerivAt (fun r : ℝ => f (z + r • w)) D 0 ∧
      D + d * (saddleShearRate β u v z (f z) * D + β (z.2, f z) * (2 * z.1 * w.1) +
        (fderiv ℝ β (z.2, f z) (w.2, 0)) * z.1 ^ 2 +
        (u (f z) + 2 * v (f z) * z.2) * w.2) = 0 := by
    intro w
    have hline : HasDerivAt (fun r : ℝ => z + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    set D := fderiv ℝ f z w
    have hfd : HasDerivAt (fun r : ℝ => f (z + r • w)) D 0 :=
      ((hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    refine ⟨D, hfd, ?_⟩
    have h1 : HasDerivAt (fun r : ℝ => (z + r • w).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun r : ℝ => (z + r • w).2) w.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have hb : HasDerivAt (fun r : ℝ => β ((z + r • w).2, f (z + r • w)))
        (fderiv ℝ β (z.2, f z) (w.2, D)) 0 :=
      (hW.contDiff_radial.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (h2.prodMk hfd) (by simp)
    have hu : HasDerivAt (fun r : ℝ => u (f (z + r • w))) (deriv u (f z) * D) 0 :=
      (hW.contDiff_linear.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ) hfd (by simp)
    have hv : HasDerivAt (fun r : ℝ => v (f (z + r • w))) (deriv v (f z) * D) 0 :=
      (hW.contDiff_square.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ) hfd (by simp)
    have hsum := hfd.add ((((hb.fun_mul (h1.fun_pow 2)).fun_add (hu.fun_mul h2)).fun_add
      (hv.fun_mul (h2.fun_pow 2))).const_mul d)
    have hzero := hG.hasDerivAt_sheared hB hzU hcrit w
    have heq : (fun r : ℝ => f (z + r • w) + d * B (G (z + r • w))) =ᶠ[𝓝 0]
        fun r : ℝ => f (z + r • w) + d * saddleShear β u v (z + r • w) (f (z + r • w)) := by
      have ht : Tendsto (fun r : ℝ => z + r • w) (𝓝 0) (𝓝 z) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
      filter_upwards [ht.eventually (hG.isOpen.mem_nhds hzU)] with r hr
      rw [hGS _ hr]
    have := (hzero.congr_of_eventuallyEq heq.symm).unique hsum
    rw [show ((w.2, D) : ℝ × ℝ) = (w.2, 0) + D • ((0, 1) : ℝ × ℝ) by simp, map_add,
        map_smul] at this
    simp only [zero_smul, add_zero, smul_eq_mul, saddleShearRate] at this ⊢
    linear_combination -this
  have hz0 : z.1 = 0 := by
    by_contra hne
    obtain ⟨D, hD, heq⟩ := hderiv (1, 0)
    rw [Prod.mk_zero_zero, map_zero] at heq
    simp only [mul_one, mul_zero, zero_mul, add_zero] at heq
    obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ 0 < ρ * z.1 := by
      rcases lt_or_gt_of_ne hne with hn | hn
      · exact ⟨-1, .inr rfl, by linarith⟩
      · exact ⟨1, .inl rfl, by linarith⟩
    have hDρ : HasDerivAt (fun r : ℝ => s * f (z + (ρ * r) • ((1 : ℝ), (0 : ℝ)))) (s * (ρ *
        D)) 0 := by
      have := (hD.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul ρ) (by simp)).const_mul s
      simpa [Function.comp_def, mul_comm D] using this
    have hnn : 0 ≤ s * (ρ * D) := by
      refine nonneg_of_hasDerivAt_of_eventually_le hDρ ?_
      have hzc : Tendsto (fun r : ℝ => z + (ρ * r) • ((1 : ℝ), (0 : ℝ))) (𝓝[>] 0) (𝓝 z) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [hzc.eventually hWz, self_mem_nhdsWithin] with r hr hr0
      have hlt : z.1 ^ 2 < (z.1 + ρ * r) ^ 2 := by
        have hρ2 : ρ ^ 2 = 1 := by rcases hρ1 with rfl | rfl <;> norm_num
        nlinarith [mul_pos hρ (show (0 : ℝ) < r from hr0)]
      have h := hradab hraz (hWsub _ hr).2.2.2 (by simp [G]) (by simpa [G] using hlt)
      simp [G] at h ⊢
      linarith
    have key : s * (ρ * D) * (1 + d * saddleShearRate β u v z (f z)) +
        2 * d * (s * β (z.2, f z)) * (ρ * z.1) = 0 := by linear_combination (s * ρ) * heq
    nlinarith [mul_nonneg hnn hfacq.le, mul_pos (mul_pos hd' hβz) hρ]
  obtain ⟨hk0, hkne⟩ := hax hz0
  by_contra hne
  have hk : axialSlope e u v (G z) ≠ 0 := fun hk => hne (hk0 hk)
  obtain ⟨D, hD, heq⟩ := hderiv (0, 1)
  have hnn : 0 ≤ axialSlope e u v (G z) * D := by
    refine nonneg_of_hasDerivAt_of_eventually_le (hD.const_mul (axialSlope e u v (G z))) ?_
    filter_upwards [hkne hk] with r hr
    simp only [zero_add, zero_smul, add_zero]
    linarith
  simp only [hz0, mul_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at heq
  have hka : u (f z) + 2 * v (f z) * z.2 = axialSlope e u v (G z) := by simp [G, axialSlope]
  rw [hka] at heq
  have key : axialSlope e u v (G z) * D * (1 + d * saddleShearRate β u v z (f z)) +
      d * axialSlope e u v (G z) ^ 2 = 0 := by
    linear_combination axialSlope e u v (G z) * heq
  nlinarith [mul_nonneg hnn hfacq.le, mul_pos hd' (pow_two_pos_of_ne_zero hk)]

/-- In the coordinates of the graph at the middle of the change the sheared time has a saddle. -/
theorem sheared_hessian (hS : S.IsSaddleShape e h τ σ γ)
    (hW : S.IsSaddleWeight e h τ σ m β u v) (hm : m ∈ Ioo (-1 : ℝ) 1) (hzero : γ m τ = 0)
    (hrad : S.HasRadialSign e (squarePoint e h (0, m) τ) (-σ))
    (hG : S.IsSquareGraph e h (squarePoint e h (0, m) τ) U f) (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : g = fun y => f ((0, m) + y) + δ * saddleShear β u v ((0, m) + y) (f ((0, m) + y))) :
    ContDiffAt ℝ ∞ g 0 ∧ Injective (fderiv ℝ (fderiv ℝ g) 0) ∧ ¬ IsLocalExtr g 0 := by
  have hmI : m ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hm
  set z₀ : ℝ × ℝ := ((0 : ℝ), m)
  have hzU : z₀ ∈ U := by simpa using hG.mem
  have hf0 : f z₀ = τ := by simpa using hG.apply_coords
  set F : ℝ × ℝ → ℝ := fun y => f (z₀ + y)
  have hF : ContDiffAt ℝ ∞ F 0 := by
    refine ContDiffAt.comp 0 ?_ (contDiffAt_const.add contDiffAt_id)
    simpa using hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hzU)
  have hgs : ContDiffAt ℝ ∞ g 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => z₀.1 + y.1) 0 := contDiffAt_const.add contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => z₀.2 + y.2) 0 := contDiffAt_const.add contDiffAt_snd
    rw [hg]
    exact hF.add (contDiffAt_const.mul ((((hW.contDiff_radial.contDiffAt.comp 0
      (h2.prodMk hF)).mul (h1.pow 2)).add ((hW.contDiff_linear.contDiffAt.comp 0 hF).mul h2)).add
      ((hW.contDiff_square.contDiffAt.comp 0 hF).mul (h2.pow 2))))
  have hline : ∀ w : ℝ × ℝ, Tendsto (fun r : ℝ => r • w) (𝓝 0) (𝓝 0) := fun w =>
    Continuous.tendsto' (by fun_prop) 0 _ (by simp)
  have hF0 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), z₀ + y ∈ U ∧ u (F y) = -(2 * σ * m) ∧ v (F y) = σ := by
    have h1 : Tendsto (fun y : ℝ × ℝ => z₀ + y) (𝓝 0) (𝓝 z₀) :=
      Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    refine (h1.eventually (hG.isOpen.mem_nhds hzU)).and ?_
    have h2 : Tendsto F (𝓝 0) (𝓝 τ) := by
      have h := hF.continuousAt.tendsto
      rwa [show F 0 = τ by simp [F, hf0]] at h
    exact h2.eventually hW.near_time
  -- the two axes
  set b₀ := β (m, τ)
  have hrow : ∀ w : ℝ × ℝ, ContDiffAt ℝ ∞ (fun r : ℝ => F (r • w)) 0 := fun w => by
    exact ContDiffAt.comp (g := F) 0 (by simpa using hF)
      (contDiffAt_id.smul contDiffAt_const : ContDiffAt ℝ ∞ (fun r : ℝ => r • w) 0)
  have hsecond : ∀ {φ : ℝ → ℝ}, ContDiffAt ℝ ∞ φ 0 → DifferentiableAt ℝ (deriv φ) 0 :=
    fun hφ => (hφ.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hev1 : ∀ {φ : ℝ → ℝ}, ContDiffAt ℝ ∞ φ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ r :=
    fun hφ => ((hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun r hr =>
      hr.differentiableAt (by simp)
  have hpp : deriv (deriv fun r : ℝ => g (r • ((1 : ℝ), (0 : ℝ)))) 0 =
      deriv (deriv fun r : ℝ => F (r • ((1 : ℝ), (0 : ℝ)))) 0 + 2 * δ * b₀ := by
    set φ : ℝ → ℝ := fun r => F (r • ((1 : ℝ), (0 : ℝ))) with hφdef
    set bc : ℝ → ℝ := fun r => β (m, φ r)
    have hφ : ContDiffAt ℝ ∞ φ 0 := hrow _
    have hbc : ContDiffAt ℝ ∞ bc 0 :=
      hW.contDiff_radial.contDiffAt.comp 0 (contDiffAt_const.prodMk hφ)
    have heq : (fun r : ℝ => g (r • ((1 : ℝ), (0 : ℝ)))) =ᶠ[𝓝 0]
        fun r => φ r + δ * (bc r * r ^ 2 + (-(2 * σ * m) * m + σ * m ^ 2)) := by
      filter_upwards [(hline ((1 : ℝ), (0 : ℝ))).eventually hF0] with r hr
      simp only [F, z₀, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add,
        add_zero] at hr
      simp [hg, saddleShear, φ, bc, F, z₀, hr.2.1, hr.2.2]
      left; ring
    have hd1 : deriv (fun r => φ r + δ * (bc r * r ^ 2 + (-(2 * σ * m) * m + σ * m ^ 2))) =ᶠ[𝓝 0]
        fun r => deriv φ r + δ * (deriv bc r * r ^ 2 + bc r * (2 * r)) := by
      filter_upwards [hev1 hφ, hev1 hbc] with r hr hbr
      exact ((hr.hasDerivAt.fun_add (((hbr.hasDerivAt.fun_mul (hasDerivAt_pow 2 r)).add_const
        _).const_mul δ)).congr_deriv (by simp)).deriv
    rw [heq.deriv.deriv_eq, hd1.deriv_eq]
    have h2 := (hsecond hφ).hasDerivAt.fun_add ((((hsecond hbc).hasDerivAt.fun_mul
      (hasDerivAt_pow 2 (0 : ℝ))).fun_add ((hbc.differentiableAt (by simp)).hasDerivAt.fun_mul
        ((hasDerivAt_id' (0 : ℝ)).const_mul 2))).const_mul δ)
    rw [h2.deriv]
    simp [bc, b₀, φ, F, z₀, show f ((0 : ℝ), m) = τ from hf0]
    ring
  have hqq : deriv (deriv fun r : ℝ => g (r • ((0 : ℝ), (1 : ℝ)))) 0 =
      deriv (deriv fun r : ℝ => F (r • ((0 : ℝ), (1 : ℝ)))) 0 + 2 * δ * σ := by
    set φ : ℝ → ℝ := fun r => F (r • ((0 : ℝ), (1 : ℝ))) with hφdef
    have hφ : ContDiffAt ℝ ∞ φ 0 := hrow _
    have heq : (fun r : ℝ => g (r • ((0 : ℝ), (1 : ℝ)))) =ᶠ[𝓝 0]
        fun r => φ r + δ * (σ * r ^ 2 - σ * m ^ 2) := by
      filter_upwards [(hline ((0 : ℝ), (1 : ℝ))).eventually hF0] with r hr
      simp only [F, z₀, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
        add_zero] at hr
      simp [hg, saddleShear, φ, F, z₀, hr.2.1, hr.2.2]
      ring_nf
      simp
    have hd1 : deriv (fun r => φ r + δ * (σ * r ^ 2 - σ * m ^ 2)) =ᶠ[𝓝 0]
        fun r => deriv φ r + δ * (σ * (2 * r)) := by
      filter_upwards [hev1 hφ] with r hr
      exact ((hr.hasDerivAt.fun_add ((((hasDerivAt_pow 2 r).const_mul σ).sub_const
        _).const_mul δ)).congr_deriv (by simp)).deriv
    rw [heq.deriv.deriv_eq, hd1.deriv_eq]
    have h2 := (hsecond hφ).hasDerivAt.fun_add
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul σ).const_mul δ)
    rw [h2.deriv]
    ring
  -- the signs of the second derivatives of the time
  have hσσ : σ * σ = 1 := by rcases hS.sign with rfl | rfl <;> norm_num
  have hb₀ : 0 < -σ * b₀ := by
    simpa using hW.radial _ (hS.isCriticalPoint_of_zero hmI hzero) _ hrad
  have hminp : IsLocalMin (fun r : ℝ => -σ * F (r • ((1 : ℝ), (0 : ℝ)))) 0 := by
    have ht : Tendsto (fun r : ℝ => z₀ + r • ((1 : ℝ), (0 : ℝ))) (𝓝 0)
        (𝓝 (squareCoords e (squarePoint e h z₀ τ))) :=
      Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    have hpair := (((hG.tendsto_lift.comp (tendsto_const_nhds
      (x := squareCoords e (squarePoint e h z₀ τ)))).prodMk (hG.tendsto_lift.comp ht))).eventually
          hrad
    filter_upwards [hpair] with r hr
    rcases eq_or_ne r 0 with rfl | hne
    · exact le_rfl
    · simp [z₀, show f ((0 : ℝ), m) = τ from hf0] at hr
      have := hr (sq_pos_of_ne_zero hne)
      simp [F, z₀, show f ((0 : ℝ), m) = τ from hf0]
      linarith
  have hminq : IsLocalMin (fun r : ℝ => σ * F (r • ((0 : ℝ), (1 : ℝ)))) 0 := by
    filter_upwards [(hline ((0 : ℝ), (1 : ℝ))).eventually hF0] with r hr
    obtain ⟨hrU, -⟩ := hr
    have hmem := hG.mem_carrier _ hrU
    have hsq : z₀ + r • ((0 : ℝ), (1 : ℝ)) ∈ profileSquare := interior_subset (hG.subset hrU)
    have hslab : f (z₀ + r • ((0 : ℝ), (1 : ℝ))) ∈ Icc (0 : ℝ) 1 := S.mem_slab _ hmem
    have he := (hS.squarePoint_mem_iff hsq hslab).1 hmem
    have := hS.side_nonneg_of_zero hsq.2 hslab (by simpa [z₀] using he.symm)
    simp [F, z₀, show f ((0 : ℝ), m) = τ from hf0] at this ⊢
    linarith
  have hFp := deriv_deriv_nonneg_of_isLocalMin hminp
    ((hrow _).continuousAt.const_mul _)
  have hFq := deriv_deriv_nonneg_of_isLocalMin hminq
    ((hrow _).continuousAt.const_mul _)
  rw [deriv_const_mul_field', deriv_const_mul_field] at hFp hFq
  set H := fderiv ℝ (fderiv ℝ g) 0
  have hHp : 0 < -σ * H (1, 0) (1, 0) := by
    rw [← deriv_deriv_line hgs ((1 : ℝ), (0 : ℝ)), hpp]
    nlinarith [mul_pos hδ hb₀]
  have hHq : 0 < σ * H (0, 1) (0, 1) := by
    rw [← deriv_deriv_line hgs ((0 : ℝ), (1 : ℝ)), hqq]
    nlinarith
  -- evenness
  have hmix : H (1, 0) (0, 1) = 0 := by
    have heven : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), g (-y.1, y.2) = g y := by
      have h1 : Tendsto (fun y : ℝ × ℝ => z₀ + y) (𝓝 0)
          (𝓝 (squareCoords e (squarePoint e h z₀ τ))) :=
        Continuous.tendsto' (by fun_prop) 0 _ (by simp)
      filter_upwards [h1.eventually (hS.eventually_even hG (by simp [z₀]))] with y hy
      simp [z₀] at hy
      simp [hg, saddleShear, z₀, hy]
    have hsame : H (1, 1) (1, 1) = H (-1, 1) (-1, 1) := by
      rw [← deriv_deriv_line hgs, ← deriv_deriv_line hgs]
      refine EventuallyEq.deriv_eq (EventuallyEq.deriv ?_)
      filter_upwards [(hline ((1 : ℝ), (1 : ℝ))).eventually heven] with r hr
      simpa using hr.symm
    have hsymm : H (1, 0) (0, 1) = H (0, 1) (1, 0) :=
      (hgs.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _
    rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by simp,
      show ((-1 : ℝ), (1 : ℝ)) = -((1 : ℝ), (0 : ℝ)) + (0, 1) by simp] at hsame
    simp only [map_add, map_neg, _root_.add_apply, _root_.neg_apply] at hsame
    linarith
  refine ⟨hgs, (injective_iff_map_eq_zero _).2 fun w hw => ?_, ?_⟩
  · have hw' : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    have hsymm : H (0, 1) (1, 0) = 0 :=
      ((hgs.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _).trans hmix
    change H w = 0 at hw
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hw
    have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hw
    rw [hw', map_add, map_smul, map_smul] at h1 h2
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul, hmix, hsymm, mul_zero, add_zero, zero_add] at h1 h2
    refine Prod.ext ((mul_eq_zero.1 h1).resolve_right fun e0 => ?_)
      ((mul_eq_zero.1 h2).resolve_right fun e0 => ?_)
    · rw [e0, mul_zero] at hHp; exact lt_irrefl _ hHp
    · rw [e0, mul_zero] at hHq; exact lt_irrefl _ hHq
  · rintro hext
    have hc : ∀ w : ℝ × ℝ, ContinuousAt (fun r : ℝ => g (r • w)) 0 := fun w =>
      ContinuousAt.comp (by simpa using hgs.continuousAt) (hline w |> fun h => by
        simpa [ContinuousAt] using h)
    rw [← deriv_deriv_line hgs ((1 : ℝ), (0 : ℝ))] at hHp
    rw [← deriv_deriv_line hgs ((0 : ℝ), (1 : ℝ))] at hHq
    rcases hext with hmin | hmax
    · have h1 := deriv_deriv_nonneg_of_isLocalMin
        (show IsLocalMin (fun r : ℝ => g (r • ((1 : ℝ), (0 : ℝ)))) 0 by
          simpa [IsLocalMin, IsMinFilter] using (hline ((1 : ℝ), (0 : ℝ))).eventually hmin) (hc _)
      have h2 := deriv_deriv_nonneg_of_isLocalMin
        (show IsLocalMin (fun r : ℝ => g (r • ((0 : ℝ), (1 : ℝ)))) 0 by
          simpa [IsLocalMin, IsMinFilter] using (hline ((0 : ℝ), (1 : ℝ))).eventually hmin) (hc _)
      rcases hS.sign with rfl | rfl <;> linarith
    · have h1 := deriv_deriv_nonneg_of_isLocalMin
        (show IsLocalMin (fun r : ℝ => (-1 : ℝ) * g (r • ((1 : ℝ), (0 : ℝ)))) 0 by
          simpa [IsLocalMin, IsMinFilter] using (hline ((1 : ℝ), (0 : ℝ))).eventually hmax)
        ((hc _).const_mul _)
      have h2 := deriv_deriv_nonneg_of_isLocalMin
        (show IsLocalMin (fun r : ℝ => (-1 : ℝ) * g (r • ((0 : ℝ), (1 : ℝ)))) 0 by
          simpa [IsLocalMin, IsMinFilter] using (hline ((0 : ℝ), (1 : ℝ))).eventually hmax)
        ((hc _).const_mul _)
      rw [deriv_const_mul_field', deriv_const_mul_field] at h1 h2
      rcases hS.sign with rfl | rfl <;> linarith

/-- The points over the closed square are limits of points over the open one. -/
theorem mem_closure_interior (hS : S.IsSaddleShape e h τ σ γ) {q : SpaceTime}
    (hq : q ∈ S.carrier) (hqA : squareCoords e q ∈ profileSquare) :
    q ∈ closure {w ∈ S.carrier | squareCoords e w ∈ interior profileSquare} := by
  by_cases hi : squareCoords e q ∈ interior profileSquare
  · exact subset_closure ⟨hq, hi⟩
  obtain ⟨hh, hsq⟩ := hS.height_and_sq hq hqA
  set z := squareCoords e q with hzdef
  set t := q.2
  have ht : t ∈ Icc (0 : ℝ) 1 := S.mem_slab q hq
  have hz1 : z.1 ∈ Ioo (-1 : ℝ) 1 := by
    have := hS.lt_one t ht z.2 hqA.2
    constructor <;> nlinarith
  have hedge : z.2 = 1 ∨ z.2 = -1 := by
    by_contra hne
    push Not at hne
    exact hi (interior_profileSquare ▸
      ⟨hz1, hqA.2.1.lt_of_ne (Ne.symm hne.2), hqA.2.2.lt_of_ne hne.1⟩)
  -- near the edge the profile has points
  have hdom : ∀ᶠ q' in 𝓝[Ioo (-1 : ℝ) 1] z.2, (q', t) ∈ profileDomain γ := by
    rcases lt_trichotomy (σ * (t - τ)) 0 with hs | hs | hs
    · filter_upwards [self_mem_nhdsWithin] with q' hq'
      exact ⟨Ioo_subset_Icc_self hq', ht, (hS.through t ht hs _ (Ioo_subset_Icc_self hq')).le⟩
    · filter_upwards [self_mem_nhdsWithin] with q' hq'
      rw [show t = τ by rcases hS.sign with rfl | rfl <;> linarith]
      exact hS.mem_profileDomain_time (Ioo_subset_Icc_self hq')
    · obtain ⟨q₁, q₂, h₁, h₁₂, h₂, hiff⟩ := hS.cut t ht hs
      have hfar : z.2 ∉ Icc q₁ q₂ := fun hm => by
        rcases hedge with e' | e' <;> rw [e'] at hm <;> linarith [hm.1, hm.2]
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isClosed_Icc.isOpen_compl.mem_nhds hfar)] with q' hq' hq''
      exact ⟨Ioo_subset_Icc_self hq', ht, not_lt.1 fun hlt =>
        hq'' (Ioo_subset_Icc_self ((hiff q' (Ioo_subset_Icc_self hq')).1.1 hlt))⟩
  have : (𝓝[Ioo (-1 : ℝ) 1] z.2).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ioo (by norm_num)]; exact hqA.2)
  set c : ℝ → ℝ := fun q' => SignType.sign z.1 * Real.sqrt (γ q' t)
  have hc : c z.2 = z.1 := by
    simp only [c, ← hsq, Real.sqrt_sq_eq_abs]
    exact sign_mul_abs z.1
  have hpos : 0 < γ z.2 t := by rw [hS.profile_edge hedge ht]; exact hS.profile_edge_zero_pos hedge
  have hz0 : z.1 ≠ 0 := fun e' => by rw [← hsq, e'] at hpos; simp at hpos
  have hlim : Tendsto (fun q' => squarePoint e h (c q', q') t) (𝓝[Ioo (-1 : ℝ) 1] z.2) (𝓝 q) := by
    have hγ : Tendsto (fun q' => γ q' t) (𝓝[Ioo (-1 : ℝ) 1] z.2) (𝓝 (γ z.2 t)) :=
      ((hS.continuousOn_profile.2 (z.2, t) ⟨hqA.2, ht, hpos.le⟩).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨((Continuous.prodMk_left t).tendsto z.2).mono_left
          nhdsWithin_le_nhds, hdom⟩)
    have := ((continuous_squarePoint e h).tendsto ((c z.2, z.2), t)).comp
      ((((hγ.sqrt).const_mul (SignType.sign z.1 : ℝ)).prodMk_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk_nhds tendsto_const_nhds)
    rw [hc, ← eq_squarePoint hh] at this
    exact this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hdom, self_mem_nhdsWithin] with q' hq' hq''
  have hsqc : c q' ^ 2 = γ q' t := by
    rw [mul_pow, Real.sq_sqrt hq'.2.2]
    rcases lt_or_gt_of_ne hz0 with hn | hn <;> simp [hn]
  have hlt := hS.lt_one t ht q' hq'.1
  have hin : (c q', q') ∈ interior profileSquare :=
    interior_profileSquare ▸ ⟨abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hsqc ▸ hlt)), hq''⟩
  exact ⟨(hS.squarePoint_mem_iff (interior_subset hin) ht).2 hsqc, by simpa using hin⟩

/-- The shear of the weights leaves the middle of the change stationary. -/
theorem isShearCritical_middle (hS : S.IsSaddleShape e h τ σ γ)
    (hW : S.IsSaddleWeight e h τ σ m β u v) (hm : m ∈ Icc (-1 : ℝ) 1) (hzero : γ m τ = 0)
    (hB : Differentiable ℝ B)
    (hBS : B =ᶠ[𝓝 (squarePoint e h (0, m) τ)]
      fun w => saddleShear β u v (squareCoords e w) w.2) :
    S.IsShearCritical B δ (squarePoint e h (0, m) τ) := by
  intro w hw
  have hv : w.2 = 0 := (hS.isCriticalPoint_of_zero hm hzero).2 w hw
  set M₀ := squarePoint e h ((0 : ℝ), m) τ with hM₀
  set a : ℝ × ℝ := e.symm.toContinuousAffineMap.contLinear (shadowPoint w)
  have hline : HasDerivAt (fun r : ℝ => M₀ + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add M₀
  have hc : ∀ r : ℝ, squareCoords e (M₀ + r • w) = (r * a.1, m + r * a.2) := fun r => by
    have hdec : ∀ x, e.symm x = e.symm.toContinuousAffineMap.contLinear x + e.symm 0 :=
      fun x => congrFun e.symm.toContinuousAffineMap.decomp x
    have hs : shadowPoint (M₀ + r • w) = shadowPoint M₀ + r • shadowPoint w := by
      simp [shadowPoint]
    have h0 : squareCoords e (M₀ + r • w) = squareCoords e M₀ + r • a := by
      rw [squareCoords, squareCoords, hs, hdec, hdec (shadowPoint M₀), map_add, map_smul]
      abel
    rw [h0, hM₀, squareCoords_squarePoint]
    simp [Prod.ext_iff]
  have ht : ∀ r : ℝ, (M₀ + r • w).2 = τ := fun r => by simp [M₀, hv]
  have heq : (fun r : ℝ => B (M₀ + r • w)) =ᶠ[𝓝 0] fun r =>
      β (m + r * a.2, τ) * (r * a.1) ^ 2 + u τ * (m + r * a.2) + v τ * (m + r * a.2) ^ 2 := by
    have hlim : Tendsto (fun r : ℝ => M₀ + r • w) (𝓝 0) (𝓝 M₀) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [hlim.eventually hBS] with r hr
    simp only [hr, saddleShear, hc, ht]
  have hb : DifferentiableAt ℝ (fun r : ℝ => β (m + r * a.2, τ)) 0 :=
    (hW.contDiff_radial.differentiable (by simp) _).comp 0 (by fun_prop)
  obtain ⟨hu, hv'⟩ := hW.near_time.self_of_nhds
  have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const a.1).fun_pow 2
  have h2 := ((hasDerivAt_id' (0 : ℝ)).mul_const a.2).const_add m
  have hd := ((hb.hasDerivAt.fun_mul h1).fun_add (h2.const_mul (u τ))).fun_add
    ((h2.fun_pow 2).const_mul (v τ))
  have h := ((hB M₀).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by
      simp)).congr_of_eventuallyEq
    heq.symm |>.unique hd
  rw [hv, zero_add, h, hu, hv']
  simp
  ring_nf
  simp

/-- A shear of the time that depends on the weights keeps the surface flat over the square. -/
theorem outside_flat_mem_closure_of_shear (hS : S.IsSaddleShape e h τ σ γ)
    (hw : IsSmallShift (1 / 2) (timeShear B δ)) {T : LinkCobordism L₀ L₁}
    (hT : S.IsShifted (timeShear B δ) T) (hB : Continuous B) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ e.symm ⁻¹' profileSquare →
        ((x, t) ∈ T.carrier ↔ x ∈ L₀.image)) ∧
      (∀ p ∈ T.carrier, shadowPoint p ∈ e.symm ⁻¹' profileSquare → p.1 2 = h) ∧
      ∀ p ∈ T.carrier, shadowPoint p ∈ e.symm ⁻¹' profileSquare →
        p ∈ closure {q ∈ T.carrier | shadowPoint q ∈ e.symm ⁻¹' interior profileSquare} := by
  have hshadow : ∀ q, shadowPoint (q + timeShear B δ q) = shadowPoint q := fun q => by
    simp [shadowPoint]
  refine ⟨fun t ht x hx => ⟨fun hm => ?_, fun hx0 => ?_⟩, fun p hp hpA => ?_, fun p hp hpA => ?_⟩
  · obtain ⟨q, hq, he'⟩ := hT.carrier_eq.subset hm
    have hq1 : q.1 = x := by simpa using congrArg Prod.fst he'
    rw [← hq1]
    exact (hS.outside q.2 (S.mem_slab q hq) q.1 (by rw [hq1]; exact hx)).1 hq
  · rw [hT.carrier_eq]
    obtain ⟨φ, hφ, -, -⟩ := hw.exists_equiv le_rfl
    set q := φ.symm (x, t)
    have hq : q + timeShear B δ q = (x, t) := (congrFun hφ _).symm.trans (φ.apply_symm_apply _)
    have hq1 : q.1 = x := by simpa using congrArg Prod.fst hq
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := by
      rcases ht.1.eq_or_lt with e0 | e0
      · rw [hw.eq_of_add_mem le_rfl (p := q) (by rw [hq]; exact .inl e0.symm)] at hq
        rw [hq]; exact ht
      rcases ht.2.eq_or_lt with e1 | e1
      · rw [hw.eq_of_add_mem le_rfl (p := q) (by rw [hq]; exact .inr e1)] at hq
        rw [hq]; exact ht
      exact Ioo_subset_Icc_self ((hw.snd_mem_Ioo_iff le_rfl q).1 (by rw [hq]; exact ⟨e0, e1⟩))
    exact ⟨q, (hS.outside q.2 hq2 q.1 (by rw [hq1]; exact hx)).2 (by rw [hq1]; exact hx0), hq⟩
  · obtain ⟨q, hq, rfl⟩ := hT.carrier_eq.subset hp
    rw [mem_preimage, hshadow] at hpA
    simpa using (hS.height_and_sq hq hpA).1
  · obtain ⟨q, hq, rfl⟩ := hT.carrier_eq.subset hp
    rw [mem_preimage, hshadow] at hpA
    have hmove : Continuous fun q : SpaceTime => q + timeShear B δ q :=
      continuous_id.add (continuous_const.prodMk (continuous_const.mul hB))
    refine map_mem_closure (f := fun w : SpaceTime => w + timeShear B δ
        w) hmove (hS.mem_closure_interior hq hpA) fun w hwS => ?_
    exact ⟨hT.carrier_eq ▸ mem_image_of_mem _ hwS.1, by rw [hshadow]; exact hwS.2⟩

/-- A saddle is isotopic, relative to its ends, to a flat one without further critical points. -/
theorem exists_regular (hS : S.IsSaddleShape e h τ σ γ) (hup : S.IsUprightNearEnds) :
    ∃ (T : LinkCobordism L₀ L₁) (M : SpaceTime), S.IsIsotopicRelBoundary T ∧
      T.IsFlatSaddle (e.symm ⁻¹' profileSquare) h M := by
  obtain ⟨m, β, u, v, hm, hzero, hradz, hW⟩ := hS.exists_saddleWeight hup
  have hmI : m ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hm
  have hrad := hradz m hmI hzero
  -- the shear
  obtain ⟨R, hR⟩ := S.isCompact.isBounded.subset_closedBall (0 : SpaceTime)
  let χ : ContDiffBump (0 : SpaceTime) := ⟨max R 1 + 1, max R 1 + 2, by positivity, by linarith⟩
  set B : SpaceTime → ℝ := fun w => saddleShear β u v (squareCoords e w) w.2 * χ w
  have hsc : ContDiff ℝ ∞ (squareCoords e) := by
    have h0 : squareCoords e = fun w =>
        e.symm.toContinuousAffineMap.contLinear (shadowPoint w) + e.symm 0 :=
      funext fun w => congrFun e.symm.toContinuousAffineMap.decomp (shadowPoint w)
    have hsh : ContDiff ℝ ∞ shadowPoint := by
      unfold shadowPoint
      exact (contDiff_euclidean.1 contDiff_fst 0).prodMk (contDiff_euclidean.1 contDiff_fst 1)
    rw [h0]
    exact (e.symm.toContinuousAffineMap.contLinear.contDiff.comp hsh).add contDiff_const
  have hB : ContDiff ℝ ∞ B := by
    refine ContDiff.mul ?_ χ.contDiff
    unfold saddleShear
    exact (((hW.contDiff_radial.comp (hsc.snd.prodMk contDiff_snd)).mul (hsc.fst.pow 2)).add
      ((hW.contDiff_linear.comp contDiff_snd).mul hsc.snd)).add
      ((hW.contDiff_square.comp contDiff_snd).mul (hsc.snd.pow 2))
  have hBev : ∀ q ∈ S.carrier, B =ᶠ[𝓝 q] fun w => saddleShear β u v (squareCoords e w) w.2 :=
    fun q hq => by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : SpaceTime) χ.rIn from
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hR hq)).trans_lt (by
          show R < max R 1 + 1
          linarith [le_max_left R 1])))] with w hw
      simp [B, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
  have hBS : ∀ q ∈ S.carrier, B q = saddleShear β u v (squareCoords e q) q.2 := fun q hq =>
    (hBev q hq).self_of_nhds
  have hends : ∀ q : SpaceTime, q.2 = 0 ∨ q.2 = 1 → B q = 0 := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hW.ends (squareCoords e q).2 q.2 hq
    simp [B, saddleShear, h1, h2, h3]
  -- small shears leave one stationary point
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ S.carrier, q ∈ S.carrier → S.IsShearCritical B d q →
      q ∈ ({squarePoint e h (0, m) τ} : Set SpaceTime) := by
    refine eventually_forall_isShearCritical_mem S.isCompact fun q hq _ => ?_
    have hle : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[S.carrier] q ≤ 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] q :=
      Filter.prod_mono nhdsWithin_le_nhds le_rfl
    by_cases hc : S.IsCriticalPoint q
    · exact hS.eventually_isShearCritical_eq hW hup hc (hB.differentiable (by simp)) hBS
    · by_cases hi : q.2 ∈ Ioo (0 : ℝ) 1
      · exact ((eventually_not_isShearCritical hB hq hi hc).filter_mono hle).mono
          fun x hx h => absurd h hx
      · exact ((eventually_not_isShearCritical_of_upward hB (hup q hq hi)).filter_mono hle).mono
          fun x hx h => absurd h hx
  have hsmall := eventually_isSmallShift_timeShear hB χ.hasCompactSupport.mul_left hends
    (one_half_pos (α := ℝ))
  obtain ⟨d, ⟨honly, hw⟩, hd : 0 < d⟩ :=
    ((hev.and (nhdsWithin_le_nhds hsmall)).and self_mem_nhdsWithin).exists
  obtain ⟨T, hiso, hT⟩ := S.exists_isShifted hw le_rfl
  obtain ⟨hMi, hMS⟩ := hS.squarePoint_zero_mem hmI hzero
  set M₀ := squarePoint e h ((0 : ℝ), m) τ with hM₀
  have hcrit0 : S.IsCriticalPoint M₀ := hS.isCriticalPoint_of_zero hmI hzero
  obtain ⟨hout, hflat, hclos⟩ := hS.outside_flat_mem_closure_of_shear hw hT hB.continuous
  obtain ⟨U, f, hG, -, -⟩ := hS.exists_squareGraph hcrit0
    (by rw [squareCoords_squarePoint]; exact hMi) hS.time_mem
  set g : ℝ × ℝ → ℝ := fun y =>
    f ((0, m) + y) + d * saddleShear β u v ((0, m) + y) (f ((0, m) + y)) with hgdef
  obtain ⟨hgs, hginj, hgext⟩ := hS.sheared_hessian hW hm hzero hrad hG hd hgdef
  set φ : ℝ × ℝ → SpaceTime := fun y => squarePoint e h ((0, m) + y) (g y) with hφdef
  have hφT : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), φ y ∈ T.carrier := by
    filter_upwards [(Continuous.tendsto' (by fun_prop : Continuous fun y : ℝ × ℝ => ((0 : ℝ), m) +
        y)
      0 ((0 : ℝ), m) (by simp)).eventually (hG.isOpen.mem_nhds (by simpa [M₀] using hG.mem))]
      with y hy
    rw [hT.carrier_eq]
    refine ⟨_, hG.mem_carrier _ hy, Prod.ext (by simp [φ, squarePoint]) ?_⟩
    rw [Prod.snd_add, timeShear_snd, hBS _ (hG.mem_carrier _ hy)]
    simp [φ, g]
  set M := M₀ + timeShear B d M₀
  have hφ0 : φ 0 = M := by
    have hf0 : f (0, m) = τ := by simpa [M₀] using hG.apply_coords
    refine Prod.ext (by simp [φ, M, M₀, squarePoint]) ?_
    rw [Prod.snd_add, timeShear_snd, hBS _ hMS]
    simp [φ, g, M₀, hf0]
  have hφs : ContDiffAt ℝ ∞ φ 0 := by
    have he : ContDiff ℝ ∞ e := by
      rw [show (e : ℝ × ℝ → ℝ × ℝ) = fun z => e.toContinuousAffineMap.contLinear z + e 0 from
        funext fun z => congrFun e.toContinuousAffineMap.decomp z]
      fun_prop
    exact (((contDiff_flatPoint h).comp he).comp
      (contDiff_const.add contDiff_id)).contDiffAt.prodMk hgs
  have hMT : T.IsCriticalPoint M :=
    (hT.isCriticalPoint_timeShear_iff hw le_rfl (hB.differentiable (by simp)) hMS).2
      (hS.isShearCritical_middle hW hmI hzero (hB.differentiable (by simp)) (hBev M₀ hMS))
  refine ⟨T, M, hiso, ⟨isCompact_profileSquare.isClosed.preimage e.symm.continuous, ?_, hout,
    hflat, fun p hp hpA => ?_, fun q hq => ?_, ⟨hMT, ?_, φ, hφs, hφ0, ?_, hφT, hginj⟩,
    fun hext => hgext ?_⟩⟩
  · change shadowPoint M ∈ interior (e.symm.toHomeomorph ⁻¹' profileSquare)
    rw [← e.symm.toHomeomorph.preimage_interior]
    have : shadowPoint M = e (0, m) := by simp [M, M₀, squarePoint, shadowPoint]
    rw [this, mem_preimage]
    change e.symm (e (0, m)) ∈ interior profileSquare
    rwa [e.symm_apply_apply]
  · have := hclos p hp hpA
    change p ∈ closure {q ∈ T.carrier |
      shadowPoint q ∈ interior (e.symm.toHomeomorph ⁻¹' profileSquare)}
    rwa [← e.symm.toHomeomorph.preimage_interior]
  · obtain ⟨w, hwS, rfl⟩ := hT.carrier_eq.subset hq.1
    rw [honly w hwS hwS ((hT.isCriticalPoint_timeShear_iff hw le_rfl (hB.differentiable (by simp))
      hwS).1 hq)]
  · exact (hw.snd_mem_Ioo_iff le_rfl M₀).2 hS.time_mem
  · obtain ⟨D, hDv, hD⟩ := hasFDerivAt_flatPoint h (e (((0 : ℝ), m) + (0 : ℝ × ℝ)))
    have hd1 : HasFDerivAt φ ((D.comp e.toContinuousAffineMap.contLinear).prod (fderiv ℝ g 0)) 0 :=
      (hD.comp (0 : ℝ × ℝ) (e.toContinuousAffineMap.hasFDerivAt.comp (0 : ℝ × ℝ)
        ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add ((0 : ℝ), m)))).prodMk
        (hgs.differentiableAt (by simp)).hasFDerivAt
    rw [hd1.fderiv]
    intro a b hab
    have h1 : flatPoint 0 (e.toContinuousAffineMap.contLinear a) =
        flatPoint 0 (e.toContinuousAffineMap.contLinear b) := by
      simpa [hDv] using congrArg Prod.fst hab
    have h2 : e.toContinuousAffineMap.contLinear a = e.toContinuousAffineMap.contLinear b :=
      Prod.ext (congrArg (fun x => x 0) h1) (congrArg (fun x => x 1) h1)
    have hdec : ∀ x, e x = e.toContinuousAffineMap.contLinear x + e 0 :=
      fun x => congrFun e.toContinuousAffineMap.decomp x
    exact e.injective (by rw [hdec a, hdec b, h2])
  · have ht : Tendsto φ (𝓝 0) (𝓝[T.carrier] M) :=
      tendsto_nhdsWithin_iff.2 ⟨hφ0 ▸ hφs.continuousAt.tendsto, hφT⟩
    rw [← hφ0] at hext ht
    exact IsExtrFilter.comp_tendsto (g := φ) hext ht

end IsSaddleShape

end LinkCobordism

end Canon

end
