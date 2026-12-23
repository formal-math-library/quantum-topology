/-
Small pushes of an embedded loop along a family of directions.
-/
import Canon.Bridge.Proofs.Kirby.FlatArcs
import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings

/-!
# Small pushes of an embedded loop

A family of loops `t ↦ G w u t` that are the given loop for `w = 0` and leave it in directions
transverse to it consists, for small `w`, of embedded loops that are disjoint from each other for
different `w`, miss every closed set that misses the loop, and leave the plane of a band chart
where the direction does.

## Main results

* `Kirby.IsPushFamily.eventually_isEmbeddedLoop`, `Kirby.IsPushFamily.eventually_notMem`: small
  pushes are embedded and miss a distant closed set.
* `Kirby.IsPushFamily.eventually_flat_coordinate`: the side of the band on which a small push lies.
-/

noncomputable section

open Set Filter Function Canon
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A strictly differentiable function that is constant `c` for `w = 0` and has positive slope in
`w` exceeds `c` for small positive `w`, near the given point. -/
theorem eventually_lt_of_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : ℝ × X → ℝ} {L : ℝ × X →L[ℝ] ℝ} {p : X} {c : ℝ} (hh : HasStrictFDerivAt h L (0, p))
    (h0 : ∀ᶠ p' in 𝓝 p, h (0, p') = c) (hL : 0 < L (1, 0)) :
    ∀ᶠ q : ℝ × X in 𝓝 (0, p), 0 < q.1 → c < h q := by
  set C := L (1, 0) / 2
  have hC : 0 < C := half_pos hL
  have hlo := (hasStrictFDerivAt_iff_isLittleO.1 hh).bound hC
  have hpair : Tendsto (fun q : ℝ × X => (q, ((0 : ℝ), q.2))) (𝓝 (0, p))
      (𝓝 (((0 : ℝ), p), ((0 : ℝ), p))) :=
    Continuous.tendsto' (continuous_id.prodMk (continuous_const.prodMk continuous_snd)) _ _ rfl
  filter_upwards [hpair.eventually hlo, (continuous_snd.tendsto ((0 : ℝ), p)).eventually h0]
    with q hq hq0 hpos
  have e : q - (0, q.2) = q.1 • ((1 : ℝ), (0 : X)) := by
    ext <;> simp
  rw [hq0, e, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at hq
  have := (abs_le.1 hq).1
  have hC2 : L (1, 0) = 2 * C := by simp only [C]; ring
  rw [hC2] at this
  nlinarith [mul_pos hC hpos]

/-- A smooth family `G w u` of periodic curves that is `b` for `w = 0`, with slopes in `w`
transverse to `b` for `u ∈ [0, 1]`. -/
structure IsPushFamily (b : ℝ → EuclideanSpace ℝ (Fin 3))
    (G : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  loop : IsEmbeddedLoop b
  smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2
  periodic : ∀ w u, Periodic (G w u) 1
  eq_zero : ∀ u t, G 0 u t = b t
  transverse : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ a c : ℝ,
    a • deriv b t + c • deriv (fun w => G w u t) 0 = 0 → a = 0 ∧ c = 0

namespace IsPushFamily

variable {b : ℝ → EuclideanSpace ℝ (Fin 3)} {G : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A property of small pushes that holds near every parameter holds for all parameters of a
small push. -/
theorem eventually_forall (hG : IsPushFamily b G)
    {P : ℝ → ℝ → E3 → Prop} {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ u ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, u, t),
      P q.1 q.2.1 (G q.1 q.2.1 q.2.2)) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ u ∈ K, ∀ t, P w u (G w u t) := by
  have hc : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1, P w p.1 (G w p.1 p.2) :=
    (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => h p.1 hp.1 p.2 hp.2
  filter_upwards [hc] with w hw u hu t
  have := hw (u, Int.fract t) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rwa [show Int.fract t = t - (⌊t⌋ : ℤ) * (1 : ℝ) by rw [mul_one, Int.self_sub_floor],
    (hG.periodic w u).sub_int_mul_eq] at this

/-- The slope in `t` of a push. -/
theorem hasDerivAt_snd (hG : IsPushFamily b G) (w u t : ℝ) :
    HasDerivAt (G w u) (fderiv ℝ (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (w, u, t) (0, 0, 1)) t :=
  (hG.smooth.differentiable (by simp) (w, u, t)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (w, u, s)) t
    ((hasDerivAt_const t w).prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)))

/-- The slope in `w` of a push. -/
theorem hasDerivAt_fst (hG : IsPushFamily b G) (w u t : ℝ) :
    HasDerivAt (fun w => G w u t)
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (w, u, t) (1, 0, 0)) w :=
  (hG.smooth.differentiable (by simp) (w, u, t)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (s, u, t)) w
    ((hasDerivAt_id w).prodMk ((hasDerivAt_const w u).prodMk (hasDerivAt_const w t)))

/-- Different small pushes in one direction are disjoint and have no double points. -/
theorem eventually_eq_imp (hG : IsPushFamily b G) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t',
      G z.1 u t = G z.2 u t' → z.1 = z.2 ∧ ∃ m : ℤ, t' = t + m := by
  set P : ℝ × ℝ × ℝ → ℝ × E3 := fun p => (p.2.1, G p.1 p.2.1 p.2.2)
  have hP : ContDiff ℝ ∞ P := (contDiff_fst.comp contDiff_snd).prodMk hG.smooth
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective (fderiv ℝ P (0, u, t)) := fun u hu t => by
    set M := fderiv ℝ (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (0, u, t)
    have hd : HasFDerivAt P (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod M) (0, u, t) :=
      HasFDerivAt.prodMk ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
        (hG.smooth.differentiable (by simp) _).hasFDerivAt
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, r, c⟩ h => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
    obtain ⟨rfl, h⟩ := h
    have hb : deriv b t = M (0, 0, 1) := by
      rw [← show G 0 u = b from funext (hG.eq_zero u)]
      exact (hG.hasDerivAt_snd 0 u t).deriv
    have hw : deriv (fun w => G w u t) 0 = M (1, 0, 0) := (hG.hasDerivAt_fst 0 u t).deriv
    rw [show ((a, 0, c) : ℝ × ℝ × ℝ) = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
        a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_add, map_smul, map_smul, ← hb, ← hw] at h
    obtain ⟨rfl, rfl⟩ := hG.transverse u hu t c a h
    rfl
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)
  have key : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ q ∈ K,
      G z.1 q.1 q.2.1 = G z.2 q.1 (q.2.1 + q.2.2) → z.1 = z.2 ∧ q.2.2 = 0 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually fun ⟨u, t, h⟩ hq => ?_
    rcases eq_or_ne h 0 with rfl | hne
    · obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_hasStrictFDerivAt
        (hP.contDiffAt.hasStrictFDerivAt (x := ((0 : ℝ), u, t)) (by simp)) (hinj u hq.1 t)
      have c₁ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (0, u, t, 0), (z.1.1, z.2.1, z.2.2.1) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      have c₂ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (0, u, t, 0),
          (z.1.2, z.2.1, z.2.2.1 + z.2.2.2) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      filter_upwards [c₁, c₂] with z h₁ h₂ e
      have := hNi h₁ h₂ (Prod.ext rfl e)
      exact ⟨congrArg Prod.fst this,
        by simpa using (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) this).symm⟩
    · have hcG := hG.smooth.continuous
      have hc : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          G z.1.1 z.2.1 z.2.2.1 - G z.1.2 z.2.1 (z.2.2.1 + z.2.2.2) :=
        (hcG.comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => (z.1.1, z.2.1, z.2.2.1))
          (by fun_prop)).sub
        (hcG.comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => (z.1.2, z.2.1, z.2.2.1 + z.2.2.2))
          (by fun_prop))
      have h0 : G (0 : ℝ × ℝ).1 u t - G (0 : ℝ × ℝ).2 u (t + h) ≠ 0 := by
        simp only [Prod.fst_zero, Prod.snd_zero, hG.eq_zero, sub_ne_zero]
        intro e
        obtain ⟨k, hk⟩ := hG.loop.eq_imp _ _ e
        obtain rfl : h = k := by linarith
        obtain ⟨-, -, h₁, h₂⟩ := hq
        refine hne (Int.cast_eq_zero.2 ?_)
        have : |(k : ℝ)| < 1 := lt_of_le_of_lt (abs_le.2 ⟨h₁, h₂⟩) (by norm_num)
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      filter_upwards [(hc.continuousAt (x := (0, u, t, h))).eventually_ne h0] with z hz e
      exact absurd (sub_eq_zero.2 e) hz
  filter_upwards [key] with z hz u hu t t' e
  obtain ⟨h₁, h₂⟩ := hz (u, Int.fract t, t' - t - round (t' - t))
    ⟨hu, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 (abs_sub_round (t' - t))⟩ (by
      rw [show Int.fract t + (t' - t - round (t' - t)) =
          t' - ((⌊t⌋ + round (t' - t) : ℤ) : ℝ) * 1 by
          simp only [← Int.self_sub_floor, Int.cast_add, mul_one]; ring,
        (hG.periodic z.2 u).sub_int_mul_eq,
        show Int.fract t = t - (⌊t⌋ : ℤ) * (1 : ℝ) by rw [mul_one, Int.self_sub_floor],
        (hG.periodic z.1 u).sub_int_mul_eq]
      exact e)
  exact ⟨h₁, round (t' - t), by linarith⟩

/-- Small pushes are embedded loops and, when the push is not trivial, miss the loop. -/
theorem eventually_isEmbeddedLoop (hG : IsPushFamily b G) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      IsEmbeddedLoop (G w u) ∧ (w ≠ 0 → ∀ t t', G w u t ≠ b t') := by
  set L : ℝ × ℝ × ℝ → E3 := fun p =>
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) p (0, 0, 1)
  have hL : Continuous L := (hG.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hreg : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, L (w, p) ≠ 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p _ => (hL.continuousAt (x := (0, p))).eventually_ne ?_
    show fderiv ℝ _ (0, p.1, p.2) (0, 0, 1) ≠ 0
    rw [← (hG.hasDerivAt_snd 0 p.1 p.2).deriv, show G 0 p.1 = b from funext (hG.eq_zero p.1)]
    exact hG.loop.deriv_ne_zero _
  have e₁ : Tendsto (fun w : ℝ => (w, w)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (continuous_id.prodMk continuous_id) _ _ rfl
  have e₂ : Tendsto (fun w : ℝ => (w, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (continuous_id.prodMk continuous_const) _ _ rfl
  filter_upwards [e₁.eventually hG.eventually_eq_imp, e₂.eventually hG.eventually_eq_imp, hreg]
    with w h1 h2 h3 u hu
  refine ⟨⟨hG.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)),
    hG.periodic w u, fun t => ?_, fun s t e => (h1 u hu s t e).2⟩, fun hw t t' e => ?_⟩
  · have hp : deriv (G w u) (t + ((-⌊t⌋ : ℤ) : ℝ)) = deriv (G w u) t := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · t) (funext fun s => by
        simpa using ((hG.periodic w u).int_mul (-⌊t⌋)) s)
    rw [← hp, (hG.hasDerivAt_snd w u _).deriv]
    refine h3 (u, _) ⟨hu, ?_, ?_⟩ <;>
      (push_cast; linarith [Int.fract_nonneg t, Int.fract_lt_one t, Int.self_sub_floor t])
  · exact hw (h2 u hu t t' (by rw [e, hG.eq_zero])).1

/-- Small pushes miss a closed set that misses the loop. -/
theorem eventually_notMem (hG : IsPushFamily b G) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsClosed C) (hb : ∀ t, b t ∉ C) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G w u t ∉ C := by
  refine hG.eventually_forall (P := fun _ _ x => x ∉ C) isCompact_Icc fun u _ t _ => ?_
  refine (hG.smooth.continuous.continuousAt (x := (0, u, t))).eventually_mem
    (hC.isOpen_compl.mem_nhds ?_)
  show G 0 u t ∈ Cᶜ
  rw [hG.eq_zero]
  exact hb t

/-- **The side of a push.** Where the loop runs, near `t₀`, along `ψ (x₀, ·, 0)` and the direction
`D` of the push has coordinate `D k` of sign `s` in the chart `ψ`, small pushes lie on that side
of the value of that coordinate. -/
theorem eventually_flat_coordinate (hG : IsPushFamily b G) {ψ : E3 → E3} (hψ : IsBandChart ψ)
    {u₀ t₀ : ℝ} {k : Fin 3} {c s : ℝ}
    (hline : ∀ᶠ t in 𝓝 t₀, ∃ q : E3, q k = c ∧ ψ q = b t)
    (hdir : ∃ q d : E3, ψ q = b t₀ ∧ fderiv ℝ ψ q d = deriv (fun w => G w u₀ t₀) 0 ∧ 0 < s * d k) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, u₀, t₀), 0 < z.1 → ∀ q : E3, ψ q = G z.1 z.2.1 z.2.2 →
      s * c < s * q k := by
  obtain ⟨q₀, d, hq₀, hd, hpos⟩ := hdir
  set F : ℝ × ℝ × ℝ → E3 := fun p => G p.1 p.2.1 p.2.2
  set h : ℝ × ℝ × ℝ → ℝ := fun p => s * Function.invFun ψ (F p) k
  obtain ⟨A, hA, hAd, hinv⟩ := hψ.exists_strictFDeriv q₀
  have hF : HasStrictFDerivAt F (fderiv ℝ F (0, u₀, t₀)) (0, u₀, t₀) :=
    hG.smooth.contDiffAt.hasStrictFDerivAt (by simp)
  have hF0 : F (0, u₀, t₀) = ψ q₀ := by simp [F, hG.eq_zero, hq₀]
  rw [← hF0] at hinv
  have hh : HasStrictFDerivAt h
      (s • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp ((A.symm : E3 →L[ℝ] E3).comp
        (fderiv ℝ F (0, u₀, t₀))))) (0, u₀, t₀) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasStrictFDerivAt.comp _ (hinv.comp _ hF)).const_mul s
  have hL : 0 < (s • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp ((A.symm : E3 →L[ℝ] E3).comp
      (fderiv ℝ F (0, u₀, t₀))))) (1, 0) := by
    have e : fderiv ℝ F (0, u₀, t₀) (1, 0) = fderiv ℝ ψ q₀ d := by
      rw [hd, (hG.hasDerivAt_fst 0 u₀ t₀).deriv]
      rfl
    simp only [smul_apply, ContinuousLinearMap.comp_apply, e, ← hAd,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      PiLp.proj_apply, smul_eq_mul]
    exact hpos
  have h0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), h (0, p) = s * c := by
    filter_upwards [(continuous_snd.tendsto (u₀, t₀)).eventually hline] with p ⟨q, hq, e⟩
    simp only [h, F, hG.eq_zero, ← e, leftInverse_invFun hψ.injective q, hq]
  filter_upwards [eventually_lt_of_hasStrictFDerivAt hh h0 hL] with z hz hz1 q hq
  have := hz hz1
  simpa only [h, F, ← hq, leftInverse_invFun hψ.injective q] using this

end IsPushFamily

end Kirby
