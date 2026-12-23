/-
Locality from continuity and the split property.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.ConformalNet.IntervalRange
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert

/-!
# Locality from continuity and the split property

An embedding is the smooth limit of embeddings into the interior of its image. So for a continuous
net with the split property the algebras of intervals without common interior points commute.

## Main results

* `ConformalNet.SplitLocality.locality`: locality.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ConformalNet.SplitLocality

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net}
  (hc : ∀ {I J : Interval} (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J),
    Interval.Emb.TendstoSmooth f g → ∀ ξ η : (A.alg J).space, ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ x : (A.alg I).Elements, ‖x.1‖ ≤ 1 →
        ‖⟪ξ, (A.map (f n) x).1 η⟫_ℂ - ⟪ξ, (A.map g x).1 η⟫_ℂ‖ ≤ ε)
  (hs : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
    f.IsPreserving → g.IsPreserving → Disjoint f.range g.range →
      ∃ Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (A.alg J).alg) (A.alg K).alg,
        (∀ x, Φ (leftFactor _ x) = A.map f x) ∧ ∀ y, Φ (rightFactor _ y) = A.map g y)

include hc in
/-- Weak convergence along a smoothly convergent sequence. -/
theorem tendsto_inner  {I J : Interval} {f : ℕ → Interval.Emb I J}
    {g : Interval.Emb I J} (hfg : Interval.Emb.TendstoSmooth f g) (x : (A.alg I).Elements)
    (ξ η : (A.alg J).space) :
    Tendsto (fun n => ⟪ξ, (A.map (f n) x).1 η⟫_ℂ) atTop (𝓝 ⟪ξ, (A.map g x).1 η⟫_ℂ) := by
  have hr : (0 : ℝ) < ‖x.1‖ + 1 := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc f g hfg ξ η (ε / (2 * (‖x.1‖ + 1))) (by positivity)] with n hn
  have h1 := hn ((((‖x.1‖ + 1)⁻¹ : ℝ) : ℂ) • x) (by
    show ‖(((‖x.1‖ + 1)⁻¹ : ℝ) : ℂ) • x.1‖ ≤ 1
    rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]
    linarith)
  rw [map_smul, map_smul] at h1
  change ‖⟪ξ, ((((‖x.1‖ + 1)⁻¹ : ℝ) : ℂ) • (A.map (f n) x).1) η⟫_ℂ -
    ⟪ξ, ((((‖x.1‖ + 1)⁻¹ : ℝ) : ℂ) • (A.map g x).1) η⟫_ℂ‖ ≤ _ at h1
  rw [smul_apply, smul_apply, inner_smul_right,
    inner_smul_right, ← mul_sub, norm_mul, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_le_iff₀ hr] at h1
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (h1.trans_eq ?_) (half_lt_self hε)
  field_simp

include hs in
/-- Images of orientation preserving embeddings that are disjoint commute. -/
theorem commute_of_disjoint  {I J K : Interval} (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hf : f.IsPreserving) (hg : g.IsPreserving)
    (hd : Disjoint f.range g.range) (x : (A.alg I).Elements) (y : (A.alg J).Elements) :
    A.map f x * A.map g y = A.map g y * A.map f x := by
  obtain ⟨Φ, hl, hr⟩ := hs f g hf hg hd
  rw [← hl, ← hr, ← map_mul, ← map_mul]
  refine congrArg Φ.toStarAlgHom (Subtype.ext ?_)
  show leftAmp x.1 * rightAmp y.1 = rightAmp y.1 * leftAmp x.1
  exact HilbertTensor.ext fun a b => by simp

/-- A preserving embedding shrunk towards the middle of its image. -/
theorem exists_shrunk {I K : Interval} (f : Interval.Emb I K) (hf : f.IsPreserving) :
    ∃ u : ℕ → Interval.Emb I K, Interval.Emb.TendstoSmooth u f ∧
      ∀ n, (u n).IsPreserving ∧ (u n).range ⊆ interior f.range := by
  obtain ⟨F, hF, hFx⟩ := f.exists_extension
  obtain ⟨c, d, hcK, hcd, hdK, hr⟩ := f.range_eq_Icc
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < r n ∧ r n < 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hmem : ∀ n (x : I.carrier), (c + d) / 2 + r n * (F x - (c + d) / 2) ∈ Ioo c d := fun n x => by
    have hx : (f x : ℝ) ∈ Icc c d := hr ▸ ⟨x, rfl⟩
    rw [(hFx x).1]
    obtain ⟨h0, h1⟩ := hr0 n
    constructor <;> nlinarith [hx.1, hx.2]
  let u : ℕ → Interval.Emb I K := fun n =>
    Interval.Emb.ofFun (fun t => (c + d) / 2 + r n * (F t - (c + d) / 2))
      (contDiff_const.add (contDiff_const.mul (hF.sub contDiff_const)))
      (fun t ht => by
        have h1 := (((hF.differentiable (by simp)) t).hasDerivAt.sub_const ((c + d) / 2)).const_mul
          (r n) |>.const_add ((c + d) / 2)
        rw [h1.deriv]
        exact mul_ne_zero (hr0 n).1.ne' (hFx ⟨t, ht⟩).2)
      fun t ht => ⟨hcK.trans (hmem n ⟨t, ht⟩).1.le, (hmem n ⟨t, ht⟩).2.le.trans hdK⟩
  refine ⟨u, ⟨fun n t => (c + d) / 2 + r n * (F t - (c + d) / 2), F,
    fun n => contDiff_const.add (contDiff_const.mul (hF.sub contDiff_const)), hF,
    fun _ _ => rfl, fun x => (hFx x).1, fun k => ?_⟩, fun n => ⟨fun a b hab => ?_, ?_⟩⟩
  · have hlim : Tendsto r atTop (𝓝 1) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp, r]
      push_cast
      ring_nf
    have hk : ∀ n t, iteratedDeriv k (fun t => (c + d) / 2 + r n * (F t - (c + d) / 2)) t =
        iteratedDeriv k F t + (r n - 1) * iteratedDeriv k (fun t => F t - (c + d) / 2) t := by
      intro n t
      cases k with
      | zero => simp only [iteratedDeriv_zero]; ring
      | succ k =>
        have e : deriv (fun t => (c + d) / 2 + r n * (F t - (c + d) / 2)) =
            fun t => r n * deriv F t := funext fun t =>
          ((((hF.differentiable (by simp)) t).hasDerivAt.sub_const ((c + d) / 2)).const_mul
            (r n) |>.const_add ((c + d) / 2)).deriv
        have e' : deriv (fun t => F t - (c + d) / 2) = deriv F := funext fun t =>
          deriv_sub_const _
        rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', e, e',
          iteratedDeriv_const_mul_field]
        ring
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := iteratedDeriv k (fun t => F t - (c + d) / 2)) (s := Icc I.lo I.hi)
      ((hF.sub contDiff_const).continuous_iteratedDeriv k (by exact_mod_cast le_top)).continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hC' : (0 : ℝ) < |C| + 1 := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hlim (ε / (|C| + 1)) (by positivity)] with n hn t ht
    rw [Real.dist_eq] at hn ⊢
    rw [hk, sub_add_cancel_left, abs_neg, abs_mul]
    have h2 : |iteratedDeriv k (fun t => F t - (c + d) / 2) t| ≤ |C| + 1 :=
      ((Real.norm_eq_abs _).symm.trans_le (hC t ht)).trans (by linarith [le_abs_self C])
    calc |r n - 1| * _ ≤ |r n - 1| * (|C| + 1) := by gcongr
      _ < ε / (|C| + 1) * (|C| + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε hC'.ne'
  · refine Subtype.coe_lt_coe.1 ?_
    show (c + d) / 2 + r n * (F a - (c + d) / 2) < (c + d) / 2 + r n * (F b - (c + d) / 2)
    have h1 : F a < F b := by
      rw [(hFx a).1, (hFx b).1]
      exact hf hab
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 ((c + d) / 2)) (hr0 n).1
    linarith
  · rintro _ ⟨x, rfl⟩
    rw [hr, interior_Icc]
    exact hmem n x

include hc hs in
/-- Locality for orientation preserving embeddings. -/
theorem locality_preserving  {I J K : Interval} (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hf : f.IsPreserving) (hg : g.IsPreserving)
    (hd : Disjoint (interior f.range) (interior g.range)) (x : (A.alg I).Elements)
    (y : (A.alg J).Elements) : A.map f x * A.map g y = A.map g y * A.map f x := by
  obtain ⟨u, hu, hu'⟩ := exists_shrunk f hf
  have hd' : Disjoint (interior f.range) g.range := by
    obtain ⟨c, d, -, hcd, -, hr⟩ := g.range_eq_Icc
    refine Set.disjoint_left.2 fun t ht htg => ?_
    have hint : interior g.range = Ioo c d := by rw [hr, interior_Icc]
    have hcl : g.range ⊆ closure (interior g.range) := by
      rw [hint, closure_Ioo hcd.ne, hr]
    exact ((hd.symm.closure_left isOpen_interior).ne_of_mem (hcl htg) ht) rfl
  refine Subtype.ext (ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_)
  show ⟪ξ, (A.map f x).1 ((A.map g y).1 η)⟫_ℂ = ⟪ξ, (A.map g y).1 ((A.map f x).1 η)⟫_ℂ
  refine tendsto_nhds_unique (tendsto_inner hc hu x ξ ((A.map g y).1 η)) ?_
  rw [← ContinuousLinearMap.adjoint_inner_left]
  refine (tendsto_inner hc hu x _ η).congr fun n => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (congrArg (fun T : (A.alg K).Elements => ⟪ξ, T.1 η⟫_ℂ)
    (commute_of_disjoint hs (u n) g (hu' n).1 hg (hd'.mono_left (hu' n).2) x y)).symm

/-- Every image of an element is the image along a preserving embedding. -/
theorem exists_preserving {I K : Interval} (f : Interval.Emb I K) (x : (A.alg I).Elements) :
    ∃ (f' : Interval.Emb I K) (x' : (A.alg I).Elements),
      f'.IsPreserving ∧ f'.range = f.range ∧ A.map f' x' = A.map f x := by
  by_cases hf : f.IsPreserving
  · exact ⟨f, x, hf, rfl, rfl⟩
  let r : Interval.Emb I I := Interval.Emb.reflect (I.lo + I.hi) (by linarith) (by linarith)
  have hrr : r.comp r = Interval.Emb.id I :=
    Interval.Emb.ext (funext fun t => Subtype.ext (sub_sub_cancel _ _))
  refine ⟨f.comp r, A.map r x, (Interval.Emb.isPreserving_comp _ _).2
    (iff_of_false hf (Interval.Emb.not_isPreserving_reflect _ _ _)), ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨r s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨r s, congrArg (fun u => (f u : ℝ)) (congrFun (congrArg Interval.Emb.toFun hrr) s)⟩
  · rw [← A.map_comp]
    congr 1
    exact congrArg _ (congrArg (fun (u : Interval.Emb I I) => f.comp u) hrr) |>.trans rfl

include hc hs in
/-- **Locality.** -/
theorem locality {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K)
    (hd : Disjoint (interior f.range) (interior g.range)) (x : (A.alg I).Elements)
    (y : (A.alg J).Elements) : A.map f x * A.map g y = A.map g y * A.map f x := by
  obtain ⟨f', x', hf, hr, hx⟩ := exists_preserving f x
  obtain ⟨g', y', hg, hr', hy⟩ := exists_preserving g y
  rw [← hx, ← hy]
  exact locality_preserving hc hs f' g' hf hg (by rw [hr, hr']; exact hd) x' y'

end ConformalNet.SplitLocality
