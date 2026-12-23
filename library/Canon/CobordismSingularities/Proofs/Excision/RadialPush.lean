import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing one coordinate outwards

One coordinate of `ℝ^∞`, for configurations the radial coordinate of the greatest codimension in
the double, is moved by odd increasing diffeomorphisms of the line which are the identity near
`0`.  The push: with a scale `λ ≥ 0` and an amount `τ` in `[0, 1]`, both depending continuously
on the parameter, it is `r ↦ r + τ ψ(λ r)`, where `ψ` is odd, `0` on `[-1/4, 1/4]` and `1` from
`1/2` on.  So with `τ = 1` everything below `1` comes from below `1 / (2 λ)`.

## Main definitions

* `CobordismSingularities.Excision.pushProfile`: the function `ψ`.
* `CobordismSingularities.Excision.RadialMove P`: odd moves of the line fixed near `0`.
* `CobordismSingularities.Excision.RadialMove.move`: the move of one coordinate of the ambient
  space.
* `CobordismSingularities.Excision.Push P`: amounts and scales depending on parameters.

## Main results

* `CobordismSingularities.Excision.RadialMove.apply_move`, `RadialMove.tangentMap_move`: the
  formulas.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.Generic
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open Real (smoothTransition)

/-- The odd monotone function which is `0` on `[-1/4, 1/4]` and `1` from `1/2` on. -/
def pushProfile (u : ℝ) : ℝ :=
  smoothTransition (4 * u - 1) - smoothTransition (-(4 * u) - 1)

/-- The profile is smooth. -/
theorem contDiff_pushProfile : ContDiff ℝ ∞ pushProfile :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).neg.sub contDiff_const))

/-- The profile is odd. -/
theorem pushProfile_neg (u : ℝ) : pushProfile (-u) = -pushProfile u := by
  simp only [pushProfile, mul_neg, neg_neg, neg_sub]

/-- The profile vanishes near `0`. -/
theorem pushProfile_eq_zero {u : ℝ} (h : |u| ≤ 1 / 4) : pushProfile u = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [pushProfile, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The profile is `1` from `1/2` on. -/
theorem pushProfile_eq_one {u : ℝ} (h : 1 / 2 ≤ u) : pushProfile u = 1 := by
  rw [pushProfile, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The profile is monotone. -/
theorem monotone_pushProfile : Monotone pushProfile := fun u v h ↦
  sub_le_sub (smoothTransition.monotone (by linarith)) (smoothTransition.monotone (by linarith))

/-- The profile is bounded by `1`. -/
theorem abs_pushProfile_le (u : ℝ) : |pushProfile u| ≤ 1 := by
  have h₁ := smoothTransition.le_one (4 * u - 1)
  have h₂ := smoothTransition.nonneg (4 * u - 1)
  have h₃ := smoothTransition.le_one (-(4 * u) - 1)
  have h₄ := smoothTransition.nonneg (-(4 * u) - 1)
  exact abs_le.2 ⟨by rw [pushProfile]; linarith, by rw [pushProfile]; linarith⟩

/-- An odd diffeomorphism of the line for every parameter, smooth along the line, continuously
in the parameter, at a bounded distance from the identity and equal to it near `0`, locally
uniformly in the parameter. -/
structure RadialMove (P : Type) [TopologicalSpace P] where
  /-- The distance by which a point is moved. -/
  shift : ℝ × P → ℝ
  isSmoothAlongFibres : IsSmoothAlongFibres shift univ
  shift_neg : ∀ r s, shift (-r, s) = -shift (r, s)
  speed_pos : ∀ r s, 0 < 1 + deriv (fun x ↦ shift (x, s)) r
  bounded : ∃ C, ∀ q, |shift q| ≤ C
  exists_fixed : ∀ s₀, ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, ∀ r, |r| ≤ δ → shift (r, s) = 0

namespace RadialMove

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] (h : RadialMove P) (s : P)

/-- The moved point of the line. -/
def toFun (r : ℝ) : ℝ :=
  r + h.shift (r, s)

/-- The derivative of the move of the line. -/
def speed (r : ℝ) : ℝ :=
  1 + deriv (fun x ↦ h.shift (x, s)) r

/-- The move pulled back along a map of parameters. -/
def pull (u : C(P', P)) : RadialMove P' where
  shift q := h.shift (q.1, u q.2)
  isSmoothAlongFibres := (h.isSmoothAlongFibres.pullback u.continuous).mono (by simp)
  shift_neg r s := h.shift_neg r (u s)
  speed_pos r s := h.speed_pos r (u s)
  bounded := h.bounded.imp fun _ hC q ↦ hC (q.1, u q.2)
  exists_fixed s₀ :=
    let ⟨δ, hδ, hev⟩ := h.exists_fixed (u s₀)
    ⟨δ, hδ, (u.continuous.tendsto s₀).eventually hev⟩

/-- The move of the line has its speed as derivative. -/
theorem hasDerivAt_toFun (r : ℝ) : HasDerivAt (h.toFun s) (h.speed s r) r :=
  (hasDerivAt_id r).add
    (((h.isSmoothAlongFibres.1 (r, s) trivial).differentiableAt (by simp)).hasDerivAt)

/-- The move of the line is strictly monotone. -/
theorem strictMono_toFun : StrictMono (h.toFun s) :=
  strictMono_of_deriv_pos fun r ↦ by
    rw [(h.hasDerivAt_toFun s r).deriv]
    exact h.speed_pos r s

/-- The move of the line is odd. -/
theorem toFun_neg (r : ℝ) : h.toFun s (-r) = -h.toFun s r := by
  simp only [toFun, h.shift_neg]
  ring

/-- The speed is even. -/
theorem speed_neg (r : ℝ) : h.speed s (-r) = h.speed s r := by
  have h₁ := (h.hasDerivAt_toFun s (-r)).comp r (hasDerivAt_neg r)
  have h₂ : HasDerivAt (fun x ↦ h.toFun s (-x)) (-h.speed s r) r :=
    (funext (h.toFun_neg s) : (fun x ↦ h.toFun s (-x)) = fun x ↦ -h.toFun s x) ▸
      (h.hasDerivAt_toFun s r).neg
  simpa using h₁.unique h₂

/-- Zero is fixed. -/
theorem toFun_zero : h.toFun s 0 = 0 := by
  have := h.toFun_neg s 0
  rw [neg_zero] at this
  linarith

/-- The move of the line commutes with absolute values. -/
theorem toFun_abs (r : ℝ) : h.toFun s |r| = |h.toFun s r| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs_of_nonneg (h.toFun_zero s ▸ (h.strictMono_toFun s).monotone hr)]
  · rw [abs_of_nonpos hr, abs_of_nonpos (h.toFun_zero s ▸ (h.strictMono_toFun s).monotone hr),
      h.toFun_neg]

/-- The speed is that at the absolute value. -/
theorem speed_abs (r : ℝ) : h.speed s |r| = h.speed s r := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, h.speed_neg]

/-- Near `0` the speed is `1`. -/
theorem speed_eq_one_of_fixed {δ : ℝ} (hfix : ∀ r, |r| ≤ δ → h.shift (r, s) = 0) {r : ℝ}
    (hr : |r| < δ) : h.speed s r = 1 := by
  refine (h.hasDerivAt_toFun s r).unique ((hasDerivAt_id r).congr_of_eventuallyEq ?_)
  filter_upwards [continuous_abs.continuousAt.eventually_lt (continuousAt_const (y := δ)) hr]
    with x hx
  simp [toFun, hfix x hx.le]

/-- The speed is continuous in the parameter and the point. -/
theorem continuous_speed : Continuous fun q : ℝ × P ↦ h.speed q.2 q.1 := by
  have hd : Continuous (fibreDeriv h.shift) :=
    continuousOn_univ.1 ((h.isSmoothAlongFibres.fibreDeriv isOpen_univ).continuousOn)
  exact continuous_const.add (hd.clm_apply continuous_const)

section Move

variable {n N : ℕ} (p₀ : Fin N)

/-- The move of the coordinate `p₀` of the ambient space. -/
def move : Move n N P where
  change q := (Pi.single p₀ (h.shift (q.1.1 p₀, q.2)), 0)
  isSmoothAlongFibres := by
    have h₁ : IsSmoothAlongFibres
        (fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × P ↦ h.shift (q.1.1 p₀, q.2)) univ :=
      (h.isSmoothAlongFibres.comp_right isOpen_univ
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p₀).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ)))).mono (by simp)
    let L : ℝ →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p₀).prod 0
    exact h₁.comp_left (F' := (Fin N → ℝ) × (Fin n → ℝ)) L
  injective s x x' e := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    obtain ⟨h₁, h₂⟩ := e
    have h₀ : x.1 p₀ = x'.1 p₀ := (h.strictMono_toFun s).injective (by
      have := congrFun h₁ p₀
      simpa [toFun] using this)
    refine Prod.ext ?_ h₂
    funext i
    have := congrFun h₁ i
    simpa [h₀] using this
  injective_fibreDeriv q v v' e := by
    have hF : HasFDerivAt (fun x : (Fin N → ℝ) × (Fin n → ℝ) ↦
        ((Pi.single p₀ (h.toFun q.2 (x.1 p₀) - x.1 p₀), 0) : (Fin N → ℝ) × (Fin n → ℝ)))
        (((ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p₀).comp
          ((h.speed q.2 (q.1.1 p₀) - 1) • (ContinuousLinearMap.proj p₀).comp
            (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ)))).prod 0) q.1 := by
      have hp : HasFDerivAt (fun x : (Fin N → ℝ) × (Fin n → ℝ) ↦ x.1 p₀)
          ((ContinuousLinearMap.proj p₀).comp
            (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))) q.1 :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p₀).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).hasFDerivAt
      refine ((ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p₀).hasFDerivAt.comp q.1
        ?_).prodMk (hasFDerivAt_const _ _)
      exact (((h.hasDerivAt_toFun q.2 _).sub (hasDerivAt_id _)).comp_hasFDerivAt q.1 hp)
    have hchange : (fun x : (Fin N → ℝ) × (Fin n → ℝ) ↦
        ((Pi.single p₀ (h.shift (x.1 p₀, q.2)), 0) : (Fin N → ℝ) × (Fin n → ℝ))) =
        fun x ↦ (Pi.single p₀ (h.toFun q.2 (x.1 p₀) - x.1 p₀), 0) := by
      simp [toFun]
    simp only [fibreDeriv, hchange, hF.fderiv] at e
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, ContinuousLinearMap.prod_apply,
      zero_apply, add_zero, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, smul_eq_mul] at e
    obtain ⟨h₁, h₂⟩ := e
    have h₀ : v.1 p₀ = v'.1 p₀ := by
      have := congrFun h₁ p₀
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      have hs : h.speed q.2 (q.1.1 p₀) ≠ 0 := (h.speed_pos _ _).ne'
      exact mul_left_cancel₀ hs (by linarith)
    refine Prod.ext ?_ h₂
    funext i
    have := congrFun h₁ i
    simpa [h₀] using this
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    refine ⟨|C|, fun q ↦ max_le ?_ (by simp)⟩
    rw [Pi.norm_single, Real.norm_eq_abs]
    exact (hC _).trans (le_abs_self C)

/-- The pushed point: one coordinate is changed. -/
theorem apply_move (p : Canon.Bordism.Ambient n × P) :
    (h.move (n := n) p₀).apply p =
      ((Function.update p.1.1 p₀ (h.toFun p.2 (p.1.1 p₀)), p.1.2), p.2) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
  · by_cases hj : j = (p₀ : ℕ)
    · subst hj
      simp [Move.apply, move, inclLinear, projLinear, toFun]
    · by_cases hjN : j < N
      · have hne : (⟨j, hjN⟩ : Fin N) ≠ p₀ := fun h ↦ hj (congrArg Fin.val h)
        simp [Move.apply, move, inclLinear, projLinear, hj, hjN, hne]
      · simp [Move.apply, move, inclLinear, hj, hjN]
  · simp [Move.apply, move, inclLinear]

/-- The derivative of the push: one component is stretched. -/
theorem tangentMap_move (p : Canon.Bordism.Ambient n × P) (v : Canon.Bordism.Ambient n) :
    (h.move (n := n) p₀).tangentMap p v =
      (Function.update v.1 p₀ (h.speed p.2 (p.1.1 p₀) * v.1 p₀), v.2) := by
  have hline := ((h.move (n := n) p₀).hasFDerivAt_chartMap (projLinear n N p.1, p.2)).hasLineDerivAt
    (projLinear n N v)
  have hd : HasDerivAt (fun t : ℝ ↦
      (h.move (n := n) p₀).chartMap (projLinear n N p.1 + t • projLinear n N v, p.2))
      (projLinear n N (Function.update v.1 p₀ (h.speed p.2 (p.1.1 p₀) * v.1 p₀), v.2)) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i ↦ ?_) ?_
    · have hl : HasDerivAt (fun t : ℝ ↦ p.1.1 i + t * v.1 i) (v.1 i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.1 i)).const_add (p.1.1 i)
      by_cases hi : i = p₀
      · subst hi
        have hc := (h.hasDerivAt_toFun p.2 (p.1.1 i)).comp_of_eq 0 hl (by simp)
        simpa [Move.chartMap, move, projLinear, toFun, Function.comp_def, add_assoc] using hc
      · have hne : ((i : ℕ) : ℕ) ≠ (p₀ : ℕ) := fun h ↦ hi (Fin.ext h)
        simpa [Move.chartMap, move, projLinear, hi, hne] using hl
    · simpa [Move.chartMap, move, projLinear] using
        ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add p.1.2
  have he := HasDerivAt.unique hline hd
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · by_cases hjN : j < N
    · have := congrFun (congrArg Prod.fst he) ⟨j, hjN⟩
      simp only [add_apply, ContinuousLinearMap.id_apply, Prod.fst_add,
        Pi.add_apply] at this
      simpa [Move.tangentMap, inclLinear, projLinear, hjN] using this
    · have hne : j ≠ (p₀ : ℕ) := fun h ↦ hjN (h ▸ p₀.isLt)
      simp [Move.tangentMap, inclLinear, hjN, hne]
  · have := congrArg Prod.snd he
    simp only [add_apply, ContinuousLinearMap.id_apply, Prod.snd_add] at this
    simpa [Move.tangentMap, inclLinear, projLinear] using this

end Move

end RadialMove

/-- The amount and the scale of a push, depending continuously on the parameter. -/
structure Push (P : Type) [TopologicalSpace P] where
  /-- The amount. -/
  amount : C(P, ℝ)
  /-- The scale. -/
  scale : C(P, ℝ)
  amount_mem : ∀ s, amount s ∈ Icc (0 : ℝ) 1
  scale_nonneg : ∀ s, 0 ≤ scale s

namespace Push

variable {P : Type} [TopologicalSpace P] (g : Push P) (s : P)

/-- The push as a move of the line: the shift is `τ ψ(λ r)`. -/
def radial : RadialMove P where
  shift q := g.amount q.2 * pushProfile (g.scale q.2 * q.1)
  isSmoothAlongFibres :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun q : ℝ × ℝ × ℝ ↦ q.2.1 * pushProfile (q.2.2 * q.1))
      ((contDiff_fst.comp contDiff_snd).mul (contDiff_pushProfile.comp
        ((contDiff_snd.comp contDiff_snd).mul contDiff_fst)))
      (φ := fun s ↦ (g.amount s, g.scale s)) (g.amount.continuous.prodMk g.scale.continuous) univ
  shift_neg r s := by rw [mul_neg, pushProfile_neg, mul_neg]
  speed_pos r s := by
    have h₀ := ((contDiff_pushProfile.differentiable (by simp)) (g.scale s * r)).hasDerivAt
    have hd : HasDerivAt (fun x ↦ pushProfile (g.scale s * x))
        (deriv pushProfile (g.scale s * r) * g.scale s) r :=
      (h₀.comp r (((hasDerivAt_id r).const_mul (g.scale s)).congr_deriv (mul_one _)) :)
    rw [(hd.const_mul (g.amount s)).deriv]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (g.amount_mem s).1
      (mul_nonneg monotone_pushProfile.deriv_nonneg (g.scale_nonneg s)))
  bounded := ⟨1, fun q ↦ by
    rw [abs_mul, abs_of_nonneg (g.amount_mem _).1]
    exact mul_le_one₀ (g.amount_mem _).2 (abs_nonneg _) (abs_pushProfile_le _)⟩
  exists_fixed s₀ := by
    have h₀ := g.scale_nonneg s₀
    refine ⟨1 / (4 * (g.scale s₀ + 1)), by positivity, ?_⟩
    filter_upwards [g.scale.continuous.continuousAt.eventually_lt
      (continuousAt_const (y := g.scale s₀ + 1)) (lt_add_one _)] with s hs r hr
    rw [pushProfile_eq_zero ?_, mul_zero]
    rw [abs_mul, abs_of_nonneg (g.scale_nonneg s)]
    calc g.scale s * |r| ≤ (g.scale s₀ + 1) * (1 / (4 * (g.scale s₀ + 1))) :=
          mul_le_mul hs.le hr (abs_nonneg r) (by linarith)
      _ = 1 / 4 := by field_simp

/-- The push does not bring points nearer to `0`. -/
theorem le_toFun {r : ℝ} (hr : 0 ≤ r) : r ≤ g.radial.toFun s r :=
  le_add_of_nonneg_right <| mul_nonneg (g.amount_mem s).1 <| by
    have := monotone_pushProfile (mul_nonneg (g.scale_nonneg s) hr)
    rwa [pushProfile_eq_zero (by norm_num)] at this

end Push

end CobordismSingularities.Excision
