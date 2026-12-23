import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The flow of a tangent field on a family of curves

A nowhere zero continuous tangent field on a fibrewise submanifold of dimension one has a flow
along the members, unique although the field is only continuous: in a chart a path of the field
is a solution of `x' = g x` with `g` positive, so the primitive of `1 / g` grows along it with
speed one.

## Main definitions

* `CobordismLow.DimensionOne.IsTangentField`: nowhere zero continuous tangent fields.
* `CobordismLow.DimensionOne.IsFlowPath`: paths of a field in a member.

## Main results

* `CobordismLow.DimensionOne.IsTangentField.exists_chart`: charts of curves adapted to a field.
* `CobordismLow.DimensionOne.IsTangentField.exists_flowBox`: the local flow, with its time.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow.DimensionOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E}

/-- A nowhere zero continuous field of tangent vectors along the members of a family of curves. -/
structure IsTangentField (S : Set (E × P)) (v : E × P → E) : Prop where
  submanifold : IsFibrewiseSubmanifold 1 S
  continuousOn : ContinuousOn v S
  mem_tangent : ∀ q ∈ S, v q ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)
  ne_zero : ∀ q ∈ S, v q ≠ 0

/-- A path in the member at `s` whose velocity is the value of the field. -/
def IsFlowPath (S : Set (E × P)) (v : E × P → E) (s : P) (γ : ℝ → E) (X : Set ℝ) : Prop :=
  ∀ x ∈ X, (γ x, s) ∈ S ∧ HasDerivWithinAt γ (v (γ x, s)) X x

/-- The field at a point is a multiple of each tangent vector there with coordinate one. -/
theorem IsTangentField.coord_smul_eq (hv : IsTangentField S v) {q : E × P} (hq : q ∈ S)
    (ℓ : E →L[ℝ] ℝ) {d : E}
    (hd : d ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) (hℓd : ℓ d = 1) :
    ℓ (v q) • d = v q := by
  let d' : Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) := ⟨d, hd⟩
  have hd0 : d' ≠ 0 := fun h ↦ by simp [show d = 0 from congrArg Subtype.val h] at hℓd
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' d' hd0).1
    (hv.submanifold.finrank_span_tangentConeAt hq) ⟨_, hv.mem_tangent q hq⟩
  have hc' : c • d = v q := congrArg Subtype.val hc
  rw [← hc', map_smul, hℓd, smul_eq_mul, mul_one]

/-- Near a point of a family of curves the members are graphs over the tangent line, in a
coordinate which is one on a given nonzero tangent vector. -/
theorem exists_directedGraph (hS : IsFibrewiseSubmanifold 1 S) {p : E × P} (hp : p ∈ S) {w : E}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)) (hw₀ : w ≠ 0) :
    ∃ (ℓ : E →L[ℝ] ℝ) (O : Set (ℝ × P)) (σ : ℝ × P → E) (W : Set (E × P)),
      ℓ w = 1 ∧ IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres σ O ∧
      (∀ x ∈ O, (σ x, x.2) ∈ S ∧ ℓ (σ x) = x.1) ∧
      ∀ q ∈ W, q ∈ S → (ℓ q.1, q.2) ∈ O ∧ σ (ℓ q.1, q.2) = q.1 := by
  obtain ⟨T, hT⟩ : ∃ T, T = Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) := ⟨_, rfl⟩
  have hd : Module.finrank ℝ T = 1 := hT ▸ hS.finrank_span_tangentConeAt hp
  let u : T := ⟨w, hT ▸ hw⟩
  have hu : u ≠ 0 := fun h ↦ hw₀ (congrArg Subtype.val h)
  obtain ⟨ρ₀, hρ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  obtain ⟨c, hc⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton ℝ T u)
    (LinearMap.ker_toSpanSingleton ℝ hu)
  let ρ : E →L[ℝ] T := ρ₀.toContinuousLinearMap
  have hρ : ∀ y : T, ρ y = y := fun y ↦ DFunLike.congr_fun hρ₀ y
  let ℓ : E →L[ℝ] ℝ := c.toContinuousLinearMap.comp ρ
  have hcu : ∀ a : ℝ, c (a • u) = a := fun a ↦ DFunLike.congr_fun hc a
  have hℓρ : ∀ y, ℓ y • u = ρ y := fun y ↦ by
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' u hu).1 hd (ρ y)
    change c (ρ y) • u = ρ y
    rw [← ha, hcu]
  have hℓu : ℓ w = 1 := by
    change c (ρ (u : E)) = 1
    rw [hρ, ← one_smul ℝ u, hcu]
  obtain ⟨O, W, σ₀, hO, hW, hpW, hσ₀, hval, huniq⟩ := hS.exists_graph hp hT ρ hρ
  let toT : ℝ →L[ℝ] T := (LinearMap.toSpanSingleton ℝ T u).toContinuousLinearMap
  refine ⟨ℓ, {x | (toT x.1, x.2) ∈ O}, fun x ↦ σ₀ (toT x.1, x.2), W, hℓu,
    hO.preimage (by fun_prop), hW, hpW, hσ₀.comp_right hO toT, fun x hx ↦ ⟨(hval _ hx).1, ?_⟩,
    fun q hq hqS ↦ ?_⟩
  · refine smul_left_injective ℝ hu ?_
    change ℓ (σ₀ (toT x.1, x.2)) • u = x.1 • u
    rw [hℓρ]
    exact (hval _ hx).2
  · have h : toT (ℓ q.1) = ρ q.1 := hℓρ q.1
    obtain ⟨h₁, h₂⟩ := huniq q hq hqS
    exact ⟨show (toT (ℓ q.1), q.2) ∈ O by rwa [h], show σ₀ (toT (ℓ q.1), q.2) = q.1 by rwa [h]⟩

/-- Near each point the members are graphs over the line of the field at the point, in the
coordinate which is one on the field. -/
theorem IsTangentField.exists_lineGraph (hv : IsTangentField S v) {p : E × P} (hp : p ∈ S) :
    ∃ (ℓ : E →L[ℝ] ℝ) (O : Set (ℝ × P)) (σ : ℝ × P → E) (W : Set (E × P)),
      ℓ (v p) = 1 ∧ IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres σ O ∧
      (∀ x ∈ O, (σ x, x.2) ∈ S ∧ ℓ (σ x) = x.1) ∧
      ∀ q ∈ W, q ∈ S → (ℓ q.1, q.2) ∈ O ∧ σ (ℓ q.1, q.2) = q.1 :=
  exists_directedGraph hv.submanifold hp (hv.mem_tangent p hp) (hv.ne_zero p hp)

/-- Near each point the members are graphs over the line of the field, and the field has positive
coordinate there, near one. -/
theorem IsTangentField.exists_chart (hv : IsTangentField S v) {p : E × P} (hp : p ∈ S) :
    ∃ (ℓ : E →L[ℝ] ℝ) (r : ℝ) (U : Set P) (σ : ℝ × P → E) (W : Set (E × P)),
      0 < r ∧ IsOpen U ∧ p.2 ∈ U ∧ IsOpen W ∧ p ∈ W ∧
      IsSmoothAlongFibres σ (Ioo (ℓ p.1 - r) (ℓ p.1 + r) ×ˢ U) ∧
      (∀ x ∈ Ioo (ℓ p.1 - r) (ℓ p.1 + r) ×ˢ U, (σ x, x.2) ∈ S ∧ ℓ (σ x) = x.1 ∧
        ℓ (v (σ x, x.2)) ∈ Ioo (1 / 2 : ℝ) 2 ∧
        HasDerivAt (fun t ↦ σ (t, x.2)) ((ℓ (v (σ x, x.2)))⁻¹ • v (σ x, x.2)) x.1) ∧
      ∀ q ∈ W, q ∈ S →
        (ℓ q.1, q.2) ∈ Ioo (ℓ p.1 - r) (ℓ p.1 + r) ×ˢ U ∧ σ (ℓ q.1, q.2) = q.1 := by
  obtain ⟨ℓ, O', σ, W, hℓu, hO', hW, hpW, hσ, hval', huniq'⟩ := hv.exists_lineGraph hp
  let g : ℝ × P → ℝ := fun x ↦ ℓ (v (σ x, x.2))
  have hg : ContinuousOn g O' := ℓ.continuous.comp_continuousOn
    (hv.continuousOn.comp (hσ.continuousOn.prodMk continuousOn_snd) fun x hx ↦ (hval' x hx).1)
  obtain ⟨hp', hσp⟩ := huniq' p hpW hp
  have hgp : g (ℓ p.1, p.2) = 1 := by
    change ℓ (v (σ (ℓ p.1, p.2), p.2)) = 1
    rw [hσp]
    exact hℓu
  have hnhds : O' ∩ g ⁻¹' Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (ℓ p.1, p.2) :=
    (hg.isOpen_inter_preimage hO' isOpen_Ioo).mem_nhds
      ⟨hp', by rw [mem_preimage, hgp]; norm_num⟩
  obtain ⟨A, hA, U₀, hU₀, hAU⟩ := mem_nhds_prod_iff.1 hnhds
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨U, hUU₀, hU, hpU⟩ := mem_nhds_iff.1 hU₀
  rw [Real.ball_eq_Ioo] at hrA
  have hbox : Ioo (ℓ p.1 - r) (ℓ p.1 + r) ×ˢ U ⊆ O' ∩ g ⁻¹' Ioo (1 / 2 : ℝ) 2 :=
    (prod_mono hrA hUU₀).trans hAU
  refine ⟨ℓ, r, U, σ, W ∩ (fun q : E × P ↦ (ℓ q.1, q.2)) ⁻¹' (Ioo (ℓ p.1 - r) (ℓ p.1 + r) ×ˢ U),
    hr, hU, hpU, hW.inter ((isOpen_Ioo.prod hU).preimage (by fun_prop)),
    ⟨hpW, by simp [hr, hpU]⟩, hσ.mono fun x hx ↦ (hbox hx).1, fun x hx ↦ ?_,
    fun q hq hqS ↦ ⟨hq.2, (huniq' q hq.1 hqS).2⟩⟩
  obtain ⟨hxO, hxg⟩ := hbox hx
  rw [mem_preimage] at hxg
  refine ⟨(hval' x hxO).1, (hval' x hxO).2, ?_⟩
  constructor
  · exact hxg
  set d := fibreDeriv σ x 1
  have hd' : HasDerivAt (fun t ↦ σ (t, x.2)) d x.1 := (hσ.hasFDerivAt hxO).hasDerivAt
  have hℓd : ℓ d = 1 := IsSmoothAlongFibres.fibreDeriv_section hO' hσ ℓ
    (ι := ContinuousLinearMap.id ℝ ℝ) (fun y hy ↦ (hval' y hy).2) hxO 1
  have hdT : d ∈ Submodule.span ℝ (tangentConeAt ℝ {y | (y, x.2) ∈ S} (σ x)) := by
    refine Submodule.subset_span ?_
    have hopen : {t : ℝ | (t, x.2) ∈ O'} ∈ 𝓝 x.1 :=
      (hO'.preimage (Continuous.prodMk_left x.2)).mem_nhds hxO
    have hcone : (1 : ℝ) ∈ tangentConeAt ℝ {t : ℝ | (t, x.2) ∈ O'} x.1 := by
      rw [← univ_inter {t : ℝ | (t, x.2) ∈ O'}, tangentConeAt_inter_nhds hopen, tangentConeAt_univ]
      trivial
    refine tangentConeAt_mono ?_
      ((hσ.hasFDerivAt hxO).hasFDerivWithinAt.mapsTo_tangent_cone hcone)
    rintro _ ⟨t, ht, rfl⟩
    exact (hval' _ ht).1
  have hgx : ℓ (v (σ x, x.2)) ≠ 0 := (one_half_pos.trans hxg.1).ne'
  have hde : (ℓ (v (σ x, x.2)))⁻¹ • v (σ x, x.2) = d := by
    conv_lhs => arg 2; rw [← hv.coord_smul_eq (q := (σ x, x.2)) (hval' x hxO).1 ℓ hdT hℓd]
    rw [inv_smul_smul₀ hgx]
  rw [hde]
  exact hd'

/-- A density between one half and two, continuous in a parameter, has a primitive which is
bi-Lipschitz and has an inverse continuous in the parameter. -/
theorem exists_primitive_inverse {U : Type*} [TopologicalSpace U]
    {f : ℝ → U → ℝ} (hf : Continuous fun z : U × ℝ ↦ f z.2 z.1)
    (hfbd : ∀ t s, f t s ∈ Ioo (1 / 2 : ℝ) 2) (x₀ : ℝ) :
    ∃ (G : U → ℝ → ℝ) (H : ℝ × U → ℝ), (Continuous fun z : U × ℝ ↦ G z.1 z.2) ∧
      (∀ s x, HasDerivAt (G s) (f x s) x) ∧ (∀ s, G s x₀ = 0) ∧
      (∀ s x y, |y - x| / 2 ≤ |G s y - G s x| ∧ |G s y - G s x| ≤ 2 * |y - x|) ∧
      Continuous H ∧ (∀ s z, G s (H (z, s)) = z) ∧ ∀ s, Function.Injective (G s) := by
  let G : U → ℝ → ℝ := fun s x ↦ ∫ t in x₀..x, f t s
  have hG : Continuous fun z : U × ℝ ↦ G z.1 z.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (z : U × ℝ) t ↦ f t z.1)
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  have hG' : ∀ s x, HasDerivAt (G s) (f x s) x := fun s x ↦
    ((hf.comp (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt x₀ x).hasDerivAt
  have hGlow : ∀ s x y, x ≤ y → (y - x) / 2 ≤ G s y - G s x := fun s x y h ↦ by
    have := mul_sub_le_image_sub_of_le_deriv (fun z ↦ (hG' s z).differentiableAt)
      (C := 1 / 2) (fun z ↦ by rw [(hG' s z).deriv]; exact (hfbd z s).1.le) h
    linarith
  have hGup : ∀ s x y, x ≤ y → G s y - G s x ≤ 2 * (y - x) := fun s x y h ↦
    image_sub_le_mul_sub_of_deriv_le (fun z ↦ (hG' s z).differentiableAt)
      (fun z ↦ by rw [(hG' s z).deriv]; exact (hfbd z s).2.le) h
  have hG0 : ∀ s, G s x₀ = 0 := fun s ↦ intervalIntegral.integral_same
  have habs : ∀ s x y, |y - x| / 2 ≤ |G s y - G s x| ∧ |G s y - G s x| ≤ 2 * |y - x| := by
    intro s x y
    rcases le_total x y with h | h
    · have h₁ := hGlow s x y h
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
      exact ⟨h₁, hGup s x y h⟩
    · have h₁ := hGlow s y x h
      rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (by linarith)]
      exact ⟨by linarith, by linarith [hGup s y x h]⟩
  let H : ℝ × U → ℝ := fun z ↦ Function.invFun (G z.2) z.1
  have hsurj : ∀ s, Function.Surjective (G s) := fun s z ↦ by
    have hlo : G s (x₀ - 2 * |z|) ≤ z := by
      have := hGlow s (x₀ - 2 * |z|) x₀ (by linarith [abs_nonneg z])
      linarith [hG0 s, neg_abs_le z]
    have hhi : z ≤ G s (x₀ + 2 * |z|) := by
      have := hGlow s x₀ (x₀ + 2 * |z|) (by linarith [abs_nonneg z])
      linarith [hG0 s, le_abs_self z]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith [abs_nonneg z])
      (fun x _ ↦ (hG' s x).continuousAt.continuousWithinAt) ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  have hGH : ∀ s z, G s (H (z, s)) = z := fun s z ↦ Function.rightInverse_invFun (hsurj s) z
  have hinj : ∀ s, Function.Injective (G s) := fun s a b h ↦ by
    have := (habs s a b).1
    rw [h, sub_self, abs_zero] at this
    exact (sub_eq_zero.1 (abs_eq_zero.1 (by linarith [abs_nonneg (b - a)]))).symm
  have hH : Continuous H := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    have hb : ∀ z : ℝ × U, dist (H z) (H z₀) ≤ 2 * |z.1 - G z.2 (H z₀)| := fun z ↦ by
      have := (habs z.2 (H z₀) (H z)).1
      rw [show G z.2 (H z) = z.1 from hGH z.2 z.1] at this
      rw [Real.dist_eq]
      linarith
    refine squeeze_zero (fun z ↦ dist_nonneg) hb ?_
    have hc : Continuous fun z : ℝ × U ↦ 2 * |z.1 - G z.2 (H z₀)| :=
      continuous_const.mul ((continuous_fst.sub
        (hG.comp (continuous_snd.prodMk continuous_const))).abs)
    simpa [show G z₀.2 (H z₀) = z₀.1 from hGH z₀.2 z₀.1] using hc.tendsto z₀
  exact ⟨G, H, hG, hG', hG0, habs, hH, hGH, hinj⟩

/-- The reciprocal of a positive coordinate of the velocity, extended over all times. -/
theorem exists_extended_density {U : Set P} {x₀ r : ℝ} (hr : 0 < r) {g : ℝ × P → ℝ}
    (hg : ContinuousOn g (Ioo (x₀ - r) (x₀ + r) ×ˢ U))
    (hgbd : ∀ x ∈ Ioo (x₀ - r) (x₀ + r) ×ˢ U, g x ∈ Ioo (1 / 2 : ℝ) 2) :
    ∃ f : ℝ → U → ℝ, (Continuous fun z : U × ℝ ↦ f z.2 z.1) ∧
      (∀ t s, f t s ∈ Ioo (1 / 2 : ℝ) 2) ∧
      ∀ t ∈ Icc (x₀ - r / 2) (x₀ + r / 2), ∀ s : U, f t s = (g (t, s))⁻¹ := by
  let clamp : ℝ → ℝ := fun t ↦ projIcc (x₀ - r / 2) (x₀ + r / 2) (by linarith) t
  have hclamp : ∀ t, clamp t ∈ Ioo (x₀ - r) (x₀ + r) := fun t ↦ by
    have h := (projIcc (x₀ - r / 2) (x₀ + r / 2) (by linarith) t).2
    exact ⟨lt_of_lt_of_le (by linarith) h.1, lt_of_le_of_lt h.2 (by linarith)⟩
  have hpos : ∀ t (s : U), 0 < g (clamp t, s) := fun t s ↦
    one_half_pos.trans (hgbd (clamp t, s) ⟨hclamp t, s.2⟩).1
  refine ⟨fun t s ↦ (g (clamp t, s))⁻¹, ?_, fun t s ↦ ?_,
    fun t ht s ↦ by simp only [clamp, projIcc_of_mem _ ht]⟩
  · exact (hg.comp_continuous ((continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst))
      fun z ↦ ⟨hclamp z.2, z.1.2⟩).inv₀ fun z ↦ (hpos z.2 z.1).ne'
  · obtain ⟨h₁, h₂⟩ := hgbd (clamp t, s) ⟨hclamp t, s.2⟩
    constructor
    · rw [lt_inv_comm₀ (by norm_num) (hpos t s)]
      linarith
    · rw [inv_lt_comm₀ (hpos t s) two_pos]
      linarith

omit [FiniteDimensional ℝ E] in
/-- A curve run through by the inverse of a primitive of the reciprocal of a speed has the
velocity of that speed. -/
theorem hasDerivAt_comp_inverse_primitive {G H : ℝ → ℝ} {σ : ℝ → E} {g c y : ℝ} {w : E}
    (hg : g ≠ 0) (hG : HasDerivAt G g⁻¹ (H (c + y))) (hH : ContinuousAt H (c + y))
    (hGH : ∀ z, G (H z) = z) (hσ : HasDerivAt σ (g⁻¹ • w) (H (c + y))) :
    HasDerivAt (fun z ↦ σ (H (c + z))) w y := by
  have hHd : HasDerivAt H g (c + y) := by
    simpa using HasDerivAt.of_local_left_inverse hH hG (inv_ne_zero hg) (Eventually.of_forall hGH)
  refine ((hσ.scomp (c + y) hHd).scomp y ((hasDerivAt_id y).const_add c)).congr_deriv ?_
  rw [one_smul, smul_smul, mul_inv_cancel₀ hg, one_smul]

/-- The local flow, with a time which grows with speed one along paths of the field and tells
apart the points of each member. -/
theorem IsTangentField.exists_flowBox (hv : IsTangentField S v) {p : E × P} (hp : p ∈ S) :
    ∃ (W : Set (E × P)) (δ : ℝ) (τ : E × P → ℝ) (F : ℝ × (E × P) → E),
      IsOpen W ∧ p ∈ W ∧ 0 < δ ∧ ContinuousOn τ W ∧
      ContinuousOn F (Ioo (-δ) δ ×ˢ (W ∩ S)) ∧
      (∀ q ∈ W ∩ S, F (0, q) = q.1 ∧
        IsFlowPath S v q.2 (fun y ↦ F (y, q)) (Ioo (-δ) δ)) ∧
      (∀ q ∈ W ∩ S, ∀ q' ∈ W ∩ S, q'.2 = q.2 →
        |τ q' - τ q| < δ ∧ F (τ q' - τ q, q) = q'.1) ∧
      ∀ (s : P) (γ : ℝ → E) (X : Set ℝ), IsFlowPath S v s γ X → ∀ x ∈ X, (γ x, s) ∈ W →
        HasDerivWithinAt (fun y ↦ τ (γ y, s)) 1 X x := by
  classical
  obtain ⟨ℓ, r, U, σ, W₀, hr, hU, hpU, hW₀, hpW₀, hσ, hval, huniq⟩ := hv.exists_chart hp
  set x₀ := ℓ p.1
  set box := Ioo (x₀ - r) (x₀ + r) ×ˢ U
  let g : ℝ × P → ℝ := fun x ↦ ℓ (v (σ x, x.2))
  have hg : ContinuousOn g box := ℓ.continuous.comp_continuousOn
    (hv.continuousOn.comp (hσ.continuousOn.prodMk continuousOn_snd) fun x hx ↦ (hval x hx).1)
  obtain ⟨f, hf, hfbd, hfeq⟩ := exists_extended_density hr hg fun x hx ↦ (hval x hx).2.2.1
  obtain ⟨G, H, hG, hG', hG0, habs, hH, hGH, hinj⟩ := exists_primitive_inverse hf hfbd x₀
  set δ := r / 16 with hδ
  let τ : E × P → ℝ := fun q ↦ if h : q.2 ∈ U then G ⟨q.2, h⟩ (ℓ q.1) else 0
  let F : ℝ × (E × P) → E := fun z ↦
    if h : z.2.2 ∈ U then σ (H (τ z.2 + z.1, ⟨z.2.2, h⟩), z.2.2) else 0
  let W : Set (E × P) :=
    W₀ ∩ (fun q : E × P ↦ (ℓ q.1, q.2)) ⁻¹' (Ioo (x₀ - δ / 4) (x₀ + δ / 4) ×ˢ U)
  have hW : IsOpen W := hW₀.inter ((isOpen_Ioo.prod hU).preimage (by fun_prop))
  have hτW : ContinuousOn τ W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hG.comp ((Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
      fun q : W ↦ q.2.2.2).prodMk (ℓ.continuous.comp (continuous_fst.comp
        continuous_subtype_val)))).congr fun q ↦ by simp [τ, q.2.2.2, Set.domRestrict]
  have hτb : ∀ q ∈ W, |τ q| < δ / 2 := fun q hq ↦ by
    have h : |ℓ q.1 - x₀| < δ / 4 :=
      abs_sub_lt_iff.2 ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩
    have h' := (habs ⟨q.2, hq.2.2⟩ x₀ (ℓ q.1)).2
    rw [hG0, sub_zero] at h'
    simp only [τ, dif_pos hq.2.2]
    linarith
  have hHbox : ∀ (s : U) z, |z| < 3 * δ / 2 →
      H (z, s) ∈ Icc (x₀ - r / 2) (x₀ + r / 2) ∧ (H (z, s), (s : P)) ∈ box := fun s z hz ↦ by
    have h := (habs s x₀ (H (z, s))).1
    rw [hGH, hG0, sub_zero] at h
    have h' : |H (z, s) - x₀| < r / 2 := by linarith
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.1 h'
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, s.2⟩
  have hzb : ∀ q ∈ W, ∀ y ∈ Ioo (-δ) δ, |τ q + y| < 3 * δ / 2 := fun q hq y hy ↦
    (abs_add_le _ _).trans_lt (by linarith [hτb q hq, abs_lt.2 ⟨hy.1, hy.2⟩])
  have hpW : p ∈ W := ⟨hpW₀, ⟨by rw [hδ]; linarith, by rw [hδ]; linarith⟩, hpU⟩
  refine ⟨W, δ, τ, F, hW, hpW, by positivity, hτW, ?_, fun q hq ↦ ⟨?_, ?_⟩,
    fun q hq q' hq' hs ↦ ?_, fun s γ X hγ x hx hxW ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let Z := ↥(Ioo (-δ) δ ×ˢ (W ∩ S))
    let toU : Z → U := fun z ↦ ⟨z.1.2.2, z.2.2.1.2.2⟩
    have htoU : Continuous toU :=
      ((continuous_snd.comp continuous_snd).comp continuous_subtype_val).subtype_mk _
    have hc : Continuous fun z : Z ↦ (H (τ z.1.2 + z.1.1, toU z), z.1.2.2) :=
      (hH.comp (((hτW.comp_continuous (continuous_snd.comp continuous_subtype_val)
        fun z : Z ↦ z.2.2.1).add (continuous_fst.comp continuous_subtype_val)).prodMk htoU)).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)
    exact (hσ.continuousOn.comp_continuous hc fun z ↦
      (hHbox (toU z) _ (hzb _ z.2.2.1 _ z.2.1)).2).congr fun z ↦ by
        simp [F, toU, z.2.2.1.2.2, Set.domRestrict]
  · have hH0 : H (τ q, ⟨q.2, hq.1.2.2⟩) = ℓ q.1 := hinj ⟨q.2, hq.1.2.2⟩ (by
      rw [hGH]; simp [τ, hq.1.2.2])
    simp only [F, dif_pos hq.1.2.2, add_zero, hH0]
    exact (huniq q hq.1.1 hq.2).2
  · intro y hy
    let s : U := ⟨q.2, hq.1.2.2⟩
    have hFy : ∀ y, F (y, q) = σ (H (τ q + y, s), q.2) := fun y ↦ dif_pos hq.1.2.2
    obtain ⟨hx₁, hx₂⟩ := hHbox s _ (hzb q hq.1 y hy)
    obtain ⟨hS', -, hgb, hσd⟩ := hval _ hx₂
    refine ⟨by simpa [hFy] using hS', HasDerivAt.hasDerivWithinAt ?_⟩
    rw [show (fun z ↦ F (z, q)) = fun z ↦ σ (H (τ q + z, s), q.2) from funext hFy]
    exact hasDerivAt_comp_inverse_primitive (G := G s) (H := fun z ↦ H (z, s))
      (σ := fun t ↦ σ (t, q.2)) (one_half_pos.trans hgb.1).ne'
      (hfeq _ hx₁ s ▸ hG' s (H (τ q + y, s)))
      ((hH.comp (continuous_id.prodMk continuous_const)).continuousAt) (hGH s) hσd
  · refine ⟨(abs_sub (τ q') (τ q)).trans_lt (by linarith [hτb q hq.1, hτb q' hq'.1]), ?_⟩
    have hq'2 : q'.2 ∈ U := hq'.1.2.2
    have hH' : H (τ q', ⟨q.2, hq.1.2.2⟩) = ℓ q'.1 := hinj ⟨q.2, hq.1.2.2⟩ (by
      rw [hGH]
      simp only [τ, dif_pos hq'2]
      congr 1
      simp [hs])
    simp only [F, dif_pos hq.1.2.2, add_sub_cancel, hH']
    rw [← hs]
    exact (huniq q' hq'.1.1 hq'.2).2
  · obtain ⟨hS', hd⟩ := hγ x hx
    have hsU : s ∈ U := hxW.2.2
    obtain ⟨hb, hσx⟩ := huniq _ hxW.1 hS'
    have hx' : ℓ (γ x) ∈ Icc (x₀ - r / 2) (x₀ + r / 2) :=
      ⟨by linarith [hxW.2.1.1], by linarith [hxW.2.1.2]⟩
    have hℓγ : HasDerivWithinAt (fun y ↦ ℓ (γ y)) (ℓ (v (γ x, s))) X x :=
      ℓ.hasFDerivAt.comp_hasDerivWithinAt x hd
    have hτγ := (hG' ⟨s, hsU⟩ (ℓ (γ x))).comp_hasDerivWithinAt x hℓγ
    have hfx : f (ℓ (γ x)) ⟨s, hsU⟩ = (ℓ (v (γ x, s)))⁻¹ := by
      simp only [hfeq _ hx' ⟨s, hsU⟩, g, hσx]
    have hne : ℓ (v (γ x, s)) ≠ 0 := by
      have := (hval _ hb).2.2.1.1
      rw [hσx] at this
      exact (one_half_pos.trans this).ne'
    rw [hfx, inv_mul_cancel₀ hne] at hτγ
    have he : (fun y ↦ τ (γ y, s)) = G ⟨s, hsU⟩ ∘ fun y ↦ ℓ (γ y) := funext fun y ↦ dif_pos hsU
    rw [he]
    exact hτγ

end CobordismLow.DimensionOne
