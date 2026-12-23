import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.VonNeumann.Modular.WeakLimit

/-!
# Weak limits at a point of an interval are scalars

A bounded sequence in the algebra of an interval of an irreducible conformal net that eventually
commutes with every subinterval missing a given interior point has only scalar weak limits: by
continuity the limit commutes with both pieces at the point, which generate the algebra by strong
additivity.

## Main results

* `ConformalNet.Interval.exists_tendstoSmooth_inner`: an interval is the smooth limit of embeddings
  into its interior.
* `ConformalNet.Net.IsConformal.exists_tendsto_scalar`: the scalar weak limit.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Interval

/-- The inclusion of a subinterval is the smooth limit of embeddings into its interior. -/
theorem exists_tendstoSmooth_inner {K D : Interval} (h₁ : D.lo ≤ K.lo) (h₂ : K.hi ≤ D.hi) :
    ∃ f : ℕ → Emb K D, Emb.TendstoSmooth f (Emb.incl h₁ h₂) ∧
      ∀ n, (f n).range ⊆ Ioo K.lo K.hi := by
  set m := (K.lo + K.hi) / 2
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hδ : ∀ n, 0 < δ n ∧ δ n < 1 := fun n =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)⟩
  let F : ℕ → ℝ → ℝ := fun n t => t + δ n * (m - t)
  have hF : ∀ n, ContDiff ℝ ∞ (F n) := fun n => by fun_prop
  have hin : ∀ n, ∀ t ∈ K.carrier, F n t ∈ Ioo K.lo K.hi := fun n t ht => by
    have h := hδ n
    have hlt := K.lt
    simp only [F, m]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h.2.le) (sub_nonneg.2 ht.1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h.2.le) (sub_nonneg.2 ht.2)]
  have hd : ∀ n, ∀ t ∈ K.carrier, deriv (F n) t ≠ 0 := fun n t _ => by
    have h : HasDerivAt (F n) (1 + δ n * (0 - 1)) t :=
      (hasDerivAt_id' t).fun_add
        (((hasDerivAt_const t m).fun_sub (hasDerivAt_id' t)).const_mul (δ n))
    rw [h.deriv]
    have := hδ n
    intro h0
    linarith
  refine ⟨fun n => Emb.ofFun (F n) (hF n) (hd n) fun t ht =>
    ⟨h₁.trans (hin n t ht).1.le, (hin n t ht).2.le.trans h₂⟩, ?_, fun n => ?_⟩
  · refine ⟨F, fun t => t, hF, contDiff_id, fun n x => rfl, fun x => rfl, fun k => ?_⟩
    have hG : ContDiff ℝ ∞ (fun t : ℝ => m - t) := contDiff_const.sub contDiff_id
    have hiter : ∀ n u, iteratedDeriv k (F n) u =
        iteratedDeriv k (fun v : ℝ => v) u + δ n * iteratedDeriv k (fun v => m - v) u := by
      intro n u
      have e1 : ContDiffAt ℝ k (fun v : ℝ => v) u := contDiff_id.contDiffAt
      have e2 : ContDiffAt ℝ k (fun v => δ n * (m - v)) u :=
        ((contDiff_const.mul hG).of_le (mod_cast le_top)).contDiffAt
      rw [show F n = fun v => v + δ n * (m - v) from rfl, iteratedDeriv_fun_add e1 e2,
        iteratedDeriv_const_mul_field]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc K.lo K.hi)
      (f := iteratedDeriv k fun v => m - v)
      (hG.continuous_iteratedDeriv k (mod_cast le_top)).continuousOn
    have hlim : Tendsto (fun n => δ n * (|C| + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using h0.mul_const (|C| + 1)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with n hn u hu
    rw [hiter, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (hδ n).1]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (hδ n).1.le) hn
    exact ((hC u hu).trans (le_abs_self C)).trans (by linarith)
  · rintro _ ⟨x, rfl⟩
    exact hin n x x.2

end Interval

namespace Net

variable {A : Net}

/-- Elements of disjoint embedded intervals commute as operators. -/
theorem IsConformal.commute_val (hA : A.IsConformal) {I J K : Interval} (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hfg : Disjoint (interior f.range) (interior g.range))
    (x : (A.alg I).Elements) (y : (A.alg J).Elements) :
    (A.map f x).1 * (A.map g y).1 = (A.map g y).1 * (A.map f x).1 :=
  congrArg Subtype.val (hA.locality f g hfg x y)

/-- **Scalar weak limits at a point.** A bounded sequence of the algebra of `D` that eventually
commutes with every subinterval missing the interior point `c` has a scalar weak limit along
every ultrafilter. -/
theorem IsConformal.exists_tendsto_scalar (hA : A.IsConformal) (hirr : A.IsIrreducible)
    {D : Interval} {c : ℝ} (hc : D.lo < c) (hc' : c < D.hi) (U : Ultrafilter ℕ)
    (x : ℕ → (A.alg D).Elements) {C : ℝ} (hxC : ∀ n, ‖(x n).1‖ ≤ C)
    (hx : ∀ (L : Interval) (h₁ : D.lo ≤ L.lo) (h₂ : L.hi ≤ D.hi), c ∉ L.carrier →
      ∀ᶠ n in (U : Filter ℕ), ∀ z,
        (x n).1 * (A.map (Interval.Emb.incl h₁ h₂) z).1 =
          (A.map (Interval.Emb.incl h₁ h₂) z).1 * (x n).1) :
    ∃ k : ℂ, ∀ ξ η : (A.alg D).space,
      Tendsto (fun n => ⟪ξ, (x n).1 η⟫_ℂ) U (𝓝 (k * ⟪ξ, η⟫_ℂ)) := by
  obtain ⟨a, ha⟩ := TomitaTakesaki.exists_weakLimit U (fun n => (x n).1) hxC
  have haM : a ∈ (A.alg D).alg := TomitaTakesaki.weakLimit_mem _ (fun n => (x n).2) ha
  -- the limit commutes with the subintervals missing the point
  have haway : ∀ (L : Interval) (h₁ : D.lo ≤ L.lo) (h₂ : L.hi ≤ D.hi), c ∉ L.carrier → ∀ z,
      a * (A.map (Interval.Emb.incl h₁ h₂) z).1 = (A.map (Interval.Emb.incl h₁ h₂) z).1 * a := by
    intro L h₁ h₂ hcL z
    set g := (A.map (Interval.Emb.incl h₁ h₂) z).1
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left g]
    refine tendsto_nhds_unique (ha w (g v)) ((ha (g.adjoint w) v).congr' ?_)
    filter_upwards [hx L h₁ h₂ hcL] with n hn
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun T : (A.alg D).space →L[ℂ] (A.alg D).space => ⟪w, T v⟫_ℂ) (hn z).symm
  -- hence with the subintervals ending there
  have hpiece : ∀ (K : Interval) (h₁ : D.lo ≤ K.lo) (h₂ : K.hi ≤ D.hi), c ∉ Ioo K.lo K.hi →
      ∀ z, a * (A.map (Interval.Emb.incl h₁ h₂) z).1 =
        (A.map (Interval.Emb.incl h₁ h₂) z).1 * a := by
    intro K h₁ h₂ hcK z
    obtain ⟨f, hf, hfr⟩ := Interval.exists_tendstoSmooth_inner h₁ h₂
    have hfa : ∀ n w, a * (A.map (f n) w).1 = (A.map (f n) w).1 * a := fun n w => by
      obtain ⟨p, q, hp, hpq, hq, hr⟩ := (f n).range_eq_Icc
      rw [← Interval.Emb.incl_comp_corestrict (f n) ⟨p, q, hpq⟩ hr.subset hp hq, A.map_comp]
      refine haway _ hp hq (fun hm => hcK (hfr n ?_)) _
      rw [hr]
      exact hm
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    have hlimit : ∀ ξ η, Tendsto (fun n => ⟪ξ, (A.map (f n) z).1 η⟫_ℂ) atTop
        (𝓝 ⟪ξ, (A.map (Interval.Emb.incl h₁ h₂) z).1 η⟫_ℂ) := by
      intro ξ η
      rw [Metric.tendsto_nhds]
      intro ε hε
      set r : ℂ := ((max ‖z.1‖ 1 : ℝ) : ℂ)
      have hr0 : 0 < max ‖z.1‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
      have hz : ‖(r⁻¹ • z : (A.alg K).Elements).1‖ ≤ 1 := by
        show ‖r⁻¹ • z.1‖ ≤ 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          inv_mul_le_one₀ hr0]
        exact le_max_left _ _
      filter_upwards [hA.continuous f _ hf ξ η (ε / (2 * max ‖z.1‖ 1)) (by positivity)] with n hn
      have h := hn (r⁻¹ • z) hz
      rw [map_smul, map_smul] at h
      change ‖⟪ξ, r⁻¹ • (A.map (f n) z).1 η⟫_ℂ -
        ⟪ξ, r⁻¹ • (A.map (Interval.Emb.incl h₁ h₂) z).1 η⟫_ℂ‖ ≤ _ at h
      rw [inner_smul_right, inner_smul_right, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0] at h
      rw [dist_eq_norm]
      refine h.trans_lt ?_
      rw [show max ‖z.1‖ 1 * (ε / (2 * max ‖z.1‖ 1)) = ε / 2 by field_simp]
      linarith
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left a]
    refine tendsto_nhds_unique (hlimit (a.adjoint w) v) ((hlimit w (a v)).congr fun n => ?_)
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun T : (A.alg D).space →L[ℂ] (A.alg D).space => ⟪w, T v⟫_ℂ) (hfa n z).symm
  -- so it is central
  have hboth : ∀ (K : Interval) (h₁ : D.lo ≤ K.lo) (h₂ : K.hi ≤ D.hi), c ∉ Ioo K.lo K.hi →
      ∀ z, ∀ t ∈ ({a, star a} : Set ((A.alg D).space →L[ℂ] (A.alg D).space)),
        Commute t ((A.alg D).alg.toStarSubalgebra.subtype
          (A.map (Interval.Emb.incl h₁ h₂) z)) := by
    rintro K h₁ h₂ hcK z t (rfl | rfl)
    · exact hpiece K h₁ h₂ hcK z
    · have h := congrArg star (hpiece K h₁ h₂ hcK (star z))
      rw [star_mul, star_mul, A.map_star] at h
      simp only [StarMemClass.coe_star, star_star] at h
      exact h.symm
  have hcov : (Interval.Emb.incl (I := D.initial hc) (J := D) (le_refl D.lo) hc'.le).range ∪
      (Interval.Emb.incl (I := D.final hc') (J := D) hc.le (le_refl D.hi)).range = D.carrier := by
    refine (congrArg₂ (· ∪ ·) (range_eq_Icc_of_forall_eq _ fun _ => rfl)
      (range_eq_Icc_of_forall_eq _ fun _ => rfl)).trans ?_
    exact Icc_union_Icc_eq_Icc hc.le hc'.le
  have hcomm : ∀ g ∈ (A.alg D).alg, a * g = g * a := fun g hg =>
    hA.commute_of_pieces _ _ hcov (A.alg D).alg.toStarSubalgebra.subtype
      (isNormalMap_subtype _) (T := {a, star a})
      (by rintro t (rfl | rfl) <;> simp)
      (hboth _ _ _ fun h => lt_irrefl c h.2) (hboth _ _ _ fun h => lt_irrefl c h.1) ⟨g, hg⟩ a
      (Set.mem_insert a _)
  obtain ⟨k, hk⟩ := (hirr D).inter_commutant.subset
    ⟨haM, mem_commutant_iff.2 fun g hg => (hcomm g hg).symm⟩
  refine ⟨k, fun ξ η => ?_⟩
  have := ha ξ η
  rwa [← hk, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    inner_smul_right] at this

end Net

end ConformalNet

end
