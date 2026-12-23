/-
The linear coordinates of a saddle of index one continued along its two branches.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension

/-!
# A saddle continued along its branches

Carried along by the flow, the inverse of a linear chart at a saddle of index one becomes a map of
a neighbourhood of the whole first axis which commutes with the flows.

## Main definitions and results

* `Bridge.saddleDomain`: the neighbourhood of the axis;
* `Bridge.SaddleParam H q`: the map;
* `Bridge.nonempty_saddleParam`: it exists;
* `Bridge.SaddleParam.differential_rateMap`: it carries the linear field to the field.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The points near the first axis which the linear flow brings near the origin. -/
def saddleDomain (ρ : ℝ) : Set E3 :=
  {y | (|y 1| < ρ / 2 ∧ |y 2| < ρ / 2) ∧ |y 0 * y 1| < ρ ^ 2 / 2 ∧ |y 0 * y 2| < ρ ^ 2 / 2}

/-- The neighbourhood of the axis is open. -/
theorem isOpen_saddleDomain (ρ : ℝ) : IsOpen (saddleDomain ρ) :=
  ((isOpen_lt (f := fun y : E3 => |y 1|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)).inter
      ((isOpen_lt (f := fun y : E3 => |y 0 * y 1|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun y : E3 => |y 0 * y 2|) (by fun_prop) continuous_const))

/-- It contains the axis. -/
theorem mem_saddleDomain_of_axis {ρ : ℝ} (hρ : 0 < ρ) {y : E3} (h₁ : y 1 = 0) (h₂ : y 2 = 0) :
    y ∈ saddleDomain ρ := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [h₁, h₂] <;> positivity

/-- The linear flow with one rate `-1` in coordinates. -/
theorem linFlow_one_apply (t : ℝ) (y : E3) : linFlow 1 t y 0 = exp (-t) * y 0 ∧
    linFlow 1 t y 1 = exp t * y 1 ∧ linFlow 1 t y 2 = exp t * y 2 := by
  simp [morseSign]

variable {M : Canon.ClosedOrientedManifold 3}

/-- A map of a neighbourhood of the first axis carrying the origin to `q`, the linear flow to the
flow, and the axis injectively. -/
structure SaddleParam (H : LinearZeroFlow M) (q : M.carrier) where
  /-- The map. -/
  map : E3 → M.carrier
  /-- The size of the neighbourhood. -/
  radius : ℝ
  radius_pos : 0 < radius
  map_zero : map 0 = q
  isLocalDiffeomorphAt : ∀ y ∈ saddleDomain radius, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ map y
  injOn_axis : InjOn map {y | y 1 = 0 ∧ y 2 = 0}
  flow_map : ∀ y t, y ∈ saddleDomain radius → linFlow 1 t y ∈ saddleDomain radius →
    H.flow t (map y) = map (linFlow 1 t y)

/-- Every saddle of index one has such a map. -/
theorem nonempty_saddleParam (H : LinearZeroFlow M) {q : M.carrier} (hq : q ∈ H.zeros 1) :
    Nonempty (SaddleParam H q) := by
  obtain ⟨ψ, hc, r, hr, hbox⟩ := H.exists_chart_box hq
  set ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  set σ : E3 → ℝ := fun y => √(1 + (y 0 / ρ) ^ 2)
  have hσ : ∀ y, 1 ≤ σ y := fun y => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (y 0 / ρ)])
  set S : E3 → ℝ := fun y => log (σ y)
  have hexp : ∀ y, exp (S y) = σ y := fun y => exp_log (by linarith [hσ y])
  -- the linear flow for this time carries the neighbourhood well into the cube
  have hin : ∀ y ∈ saddleDomain ρ, ∀ l, |linFlow 1 (S y) y l| < r := by
    intro y hy
    have hsq : σ y ^ 2 = 1 + (y 0 / ρ) ^ 2 := sq_sqrt (by positivity)
    have h0 : |y 0| ≤ ρ * σ y := by
      have : (|y 0|) ^ 2 ≤ (ρ * σ y) ^ 2 := by
        rw [sq_abs, mul_pow, hsq, mul_add, ← mul_pow, mul_div_cancel₀ _ hρ.ne', mul_one]
        nlinarith
      exact (pow_le_pow_iff_left₀ (abs_nonneg _)
        (mul_nonneg hρ.le (by linarith [hσ y])) two_ne_zero).1 this
    have hle : σ y ≤ 1 + |y 0| / ρ := by
      refine (pow_le_pow_iff_left₀ (by linarith [hσ y]) (by positivity) two_ne_zero).1 ?_
      rw [hsq, show (y 0 / ρ) ^ 2 = (|y 0| / ρ) ^ 2 by rw [div_pow (|y 0|), sq_abs, ← div_pow]]
      nlinarith [div_nonneg (abs_nonneg (y 0)) hρ.le]
    have hk : ∀ k : Fin 3, |y k| < ρ / 2 → |y 0 * y k| < ρ ^ 2 / 2 → σ y * |y k| < r :=
      fun k h1 h2 => by
      rw [abs_mul] at h2
      have h3 : |y 0| * |y k| / ρ < ρ / 2 := by
        rw [div_lt_iff₀ hρ]; nlinarith
      have h4 : (1 + |y 0| / ρ) * |y k| = |y k| + |y 0| * |y k| / ρ := by ring
      linarith [mul_le_mul_of_nonneg_right hle (abs_nonneg (y k)), show ρ = r / 2 from rfl]
    intro l
    fin_cases l
    · rw [Fin.zero_eta, (linFlow_one_apply _ y).1, abs_mul, abs_exp, exp_neg, hexp,
        inv_mul_lt_iff₀ (by linarith [hσ y])]
      nlinarith [hσ y, show ρ = r / 2 from rfl]
    · change |linFlow 1 (S y) y 1| < r
      rw [(linFlow_one_apply _ y).2.1, abs_mul, abs_exp, hexp]
      exact hk 1 hy.1.1 hy.2.1
    · change |linFlow 1 (S y) y 2| < r
      rw [(linFlow_one_apply _ y).2.2, abs_mul, abs_exp, hexp]
      exact hk 2 hy.1.2 hy.2.2
  set Φ : E3 → M.carrier := fun y => H.flow (-S y) (ψ.symm (linFlow 1 (S y) y))
  have key : ∀ y ∈ saddleDomain ρ, ∀ t, linFlow 1 t y ∈ coordBox r →
      Φ y = H.flow (-t) (ψ.symm (linFlow 1 t y)) := fun y hy t ht => by
    have h := hc.flow_symm H.isFlow H.contMDiff_field (t := S y - t) hbox ht
      (by rw [← linFlow_add, sub_add_cancel]; exact fun l => (hin y hy l).le)
    rw [← linFlow_add, sub_add_cancel] at h
    show H.flow (-S y) _ = _
    rw [← h, ← H.isFlow.map_add]
    ring_nf
  have hdiffeo : ∀ t, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H.flow t) := fun t =>
    ({ toFun := H.flow t
       invFun := H.flow (-t)
       left_inv := H.isFlow.neg_apply t
       right_inv := fun x => by simpa using H.isFlow.neg_apply (-t) x
       contMDiff_toFun := H.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
       contMDiff_invFun := H.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) } :
      Diffeomorph (𝓡 3) (𝓡 3) M.carrier M.carrier ∞).isLocalDiffeomorph
  refine ⟨⟨Φ, ρ, hρ, ?_, fun y hy => ?_, fun a ha b hb hab => ?_, fun y t hy hy' => ?_⟩⟩
  · have h0 : linFlow 1 (S 0) (0 : E3) = 0 := by ext l; simp
    show H.flow _ (ψ.symm _) = q
    rw [h0, ← hc.map_center, ψ.left_inv hc.mem_source, H.flow_zero_eq hq]
  · set T := S y
    have hev : Φ =ᶠ[𝓝 y] (H.flow (-T)) ∘ ψ.symm ∘ linFlow 1 T := by
      have hcont : ∀ l, Continuous fun z : E3 => |linFlow 1 T z l| := fun l => by
        simp only [linFlow_apply]; fun_prop
      filter_upwards [(isOpen_saddleDomain ρ).mem_nhds hy, eventually_all.2 fun l =>
        (hcont l).continuousAt.eventually (eventually_lt_nhds (hin y hy l))] with z hz hz'
      exact key z hz T fun l => (hz' l).le
    set Lin : E3 ≃L[ℝ] E3 := LinearEquiv.toContinuousLinearEquiv
      { toFun := linFlow 1 T
        map_add' := fun a b => by ext l; simp [mul_add]
        map_smul' := fun c a => by ext l; simp [mul_left_comm]
        invFun := linFlow 1 (-T)
        left_inv := fun a => by rw [← linFlow_add, neg_add_cancel, linFlow_zero]
        right_inv := fun a => by rw [← linFlow_add, add_neg_cancel, linFlow_zero] }
    exact (((Lin.toDiffeomorph.isLocalDiffeomorph y).comp (f := linFlow 1 T) _ _
      (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas
        (hbox fun l => (hin y hy l).le))).comp _ _ (hdiffeo (-T) _)).congr_of_eventuallyEq hev
  · set T := max (S a) (S b)
    have hax : ∀ {c : E3}, c 1 = 0 → c 2 = 0 → S c ≤ T → linFlow 1 T c ∈ coordBox r :=
      fun {c} h1 h2 hle l => by
        refine le_trans ?_ (hin c (mem_saddleDomain_of_axis hρ h1 h2) l).le
        fin_cases l
        · simp only [Fin.zero_eta, (linFlow_one_apply _ c).1, abs_mul, abs_exp]
          exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (abs_nonneg _)
        · simp [h1]
        · simp [h2]
    rw [key a (mem_saddleDomain_of_axis hρ ha.1 ha.2) T (hax ha.1 ha.2 (le_max_left _ _)),
      key b (mem_saddleDomain_of_axis hρ hb.1 hb.2) T (hax hb.1 hb.2 (le_max_right _ _))] at hab
    have h' := congrArg (H.flow T) hab
    rw [← H.isFlow.map_add, ← H.isFlow.map_add, add_neg_cancel, H.isFlow.map_zero,
      H.isFlow.map_zero] at h'
    have := congrArg (linFlow 1 (-T)) (ψ.symm.injOn (hbox (hax ha.1 ha.2 (le_max_left _ _)))
      (hbox (hax hb.1 hb.2 (le_max_right _ _))) h')
    simpa [← linFlow_add] using this
  · set t' := S (linFlow 1 t y)
    have hbox' : linFlow 1 (t' + t) y ∈ coordBox r := by
      rw [linFlow_add]; exact fun l => (hin _ hy' l).le
    rw [key y hy _ hbox']
    show _ = H.flow (-t') (ψ.symm (linFlow 1 t' (linFlow 1 t y)))
    rw [← linFlow_add, ← H.isFlow.map_add, show t + -(t' + t) = -t' by ring]

namespace SaddleParam

variable {H : LinearZeroFlow M} {q : M.carrier}

/-- The map carries the linear field to the field. -/
theorem differential_rateMap (P : SaddleParam H q) {y : E3} (hy : y ∈ saddleDomain P.radius) :
    differential (𝓡 3) (𝓡 3) P.map y (rateMap 1 y) = H.field (P.map y) := by
  have hcurve : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t => linFlow 1 t y) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (rateMap 1 y)) := by
    have h := (hasDerivAt_linFlow (i := 1) y 0).hasFDerivAt.hasMFDerivAt
    simp only [linFlow_zero] at h
    exact h
  have h1 := ((P.isLocalDiffeomorphAt _ (by rwa [linFlow_zero])).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp 0 hcurve
  have h2 : (fun t => H.flow t (P.map y)) =ᶠ[𝓝 0] P.map ∘ fun t => linFlow 1 t y := by
    refine eventually_of_mem (((contDiff_linFlow (i := 1)).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        ((isOpen_saddleDomain _).mem_nhds (show linFlow 1 0 y ∈ _ by rwa [linFlow_zero]))) ?_
    exact fun t ht => P.flow_map y t hy ht
  have h3 := (H.isFlow.isIntegralCurve (P.map y) 0).mfderiv
  rw [h2.mfderiv_eq, h1.mfderiv] at h3
  have h4 := DFunLike.congr_fun h3 (1 : ℝ)
  simp only [H.isFlow.map_zero] at h4
  have h5 : differential (𝓡 3) (𝓡 3) P.map (linFlow 1 0 y)
      (ContinuousLinearMap.toSpanSingleton ℝ (rateMap 1 y) (1 : ℝ)) =
        (1 : ℝ) • H.field (P.map y) := h4
  simpa using h5

/-- The axis off the origin runs to the saddle. -/
theorem tendsto_atTop (P : SaddleParam H q) {y : E3} (h₁ : y 1 = 0) (h₂ : y 2 = 0) :
    Tendsto (fun t => H.flow t (P.map y)) atTop (𝓝 q) := by
  have hmem : ∀ t, linFlow 1 t y ∈ saddleDomain P.radius := fun t =>
    mem_saddleDomain_of_axis P.radius_pos (by simp [h₁]) (by simp [h₂])
  have hlim : Tendsto (fun t => linFlow 1 t y) atTop (𝓝 0) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun l => ?_)
    fin_cases l
    · simpa [morseSign] using tendsto_exp_neg_atTop_nhds_zero.mul_const (y 0)
    · simp [h₁]
    · simp [h₂]
  refine ((((P.isLocalDiffeomorphAt 0 (mem_saddleDomain_of_axis P.radius_pos rfl rfl)).contMDiffAt
    ).continuousAt.tendsto.comp hlim).congr fun t => ?_).trans_eq (by rw [P.map_zero])
  exact (P.flow_map y t (mem_saddleDomain_of_axis P.radius_pos h₁ h₂) (hmem t)).symm

end SaddleParam

end Bridge

end
