/-
The Poincaré lemma on star-convex open sets of a vector space.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Primitives of closed forms on star-convex open sets

On an open subset `U` of a finite-dimensional space that is star-convex about a point `p`, a
closed smooth form of positive degree is the exterior derivative of its cone primitive, the
integral over `t` from `0` to `1` of `t ^ k` times the form at `p + t (x - p)` with `x - p`
inserted in the first slot.

## Main results

* `contDiffOn_parametric_intervalIntegral`: the integral over an interval of a smooth function of
  a parameter and of the variable of integration is smooth in the parameter.
* `exists_extDeriv_eq_of_starConvex`: the Poincaré lemma.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

namespace StarConvexPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative under the integral sign for an integrand that is smooth on an open set
containing the segment of integration over the parameter. -/
theorem hasFDerivAt_intervalIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set (E × ℝ)} (hW : IsOpen W) {f : E × ℝ → V} (hf : ContDiffOn ℝ 1 f W) {x₀ : E}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, (x₀, t) ∈ W) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, f (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have htube : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
      exact hW.mem_nhds (hx t ht)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 htube
  set K : Set (E × ℝ) := Metric.closedBall x₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1 with hK
  have hKW : K ⊆ W := fun y hy =>
    hball y.1 (lt_of_le_of_lt hy.1 (half_lt_self hε)) y.2 hy.2
  have hKc : IsCompact K := (isCompact_closedBall x₀ (ε / 2)).prod isCompact_Icc
  have hd : ContinuousOn (fun y => (fderiv ℝ f y).comp (ContinuousLinearMap.inl ℝ E ℝ)) W :=
    (hf.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hd.mono hKW)
  have hsec : ∀ x ∈ Metric.closedBall x₀ (ε / 2),
      MapsTo (fun t : ℝ => (x, t)) (Icc 0 1) W := fun x hx t ht => hKW ⟨hx, ht⟩
  have hI : Set.uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x t => (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x₀ (half_pos hε)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hε)] with x hx
    exact ((hf.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      (hsec x hx)).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hf.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (x₀, t)).continuousOn
      (hsec x₀ (Metric.mem_closedBall_self (half_pos hε).le))).intervalIntegrable_of_Icc
        zero_le_one
  · exact ((hd.comp (by fun_prop : Continuous fun t : ℝ => (x₀, t)).continuousOn
      (hsec x₀ (Metric.mem_closedBall_self (half_pos hε).le))).mono hI).aestronglyMeasurable
        measurableSet_uIoc
  · exact ae_of_all _ fun t ht x hx => hC (x, t) ⟨hx, hI ht⟩
  · refine ae_of_all _ fun t ht x hx => ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (x, t)) (x, t) :=
      ((hf.differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds (hKW ⟨hx, hI ht⟩))).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_left x t)

/-- **Smoothness of a parametric integral.**  If `f` is smooth on an open set containing the
segments `{x} × [0, 1]` for `x` in an open set `U`, the integral of `f (x, t)` over `t` is smooth
on `U`. -/
theorem contDiffOn_parametric_intervalIntegral {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U) {W : Set (E × ℝ)} (hW : IsOpen W)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W) {f : E × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => ((hasFDerivAt_intervalIntegral hW (hf.of_le (by simp))
      (hUW x hx)).continuousAt).continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => ((hasFDerivAt_intervalIntegral hW (hf.of_le (by simp))
      (hUW x hx)).differentiableAt).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    have h1 : ContDiffOn ℝ ∞
        (fun y => (fderiv ℝ f y).comp (ContinuousLinearMap.inl ℝ E ℝ)) W :=
      (hf.fderiv_of_isOpen hW (by simp)).clm_comp contDiffOn_const
    exact (ih h1).congr fun x hx =>
      (hasFDerivAt_intervalIntegral hW (hf.of_le (by simp)) (hUW x hx)).fderiv

section Cone

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] (L : B →L[ℝ] E →L[ℝ] A) {β : E → B} {p : E}

omit [FiniteDimensional ℝ E] in
/-- The integrand of the cone primitive, with any bilinear map for the insertion of a vector, is
smooth. -/
private theorem contDiffOn_cone {U : Set E} (hβ : ContDiffOn ℝ ∞ β U) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y : E × ℝ => y.2 ^ k • L (β (p + y.2 • (y.1 - p))) (y.1 - p))
      ((fun y : E × ℝ => p + y.2 • (y.1 - p)) ⁻¹' U) := by
  have hγ : ContDiff ℝ ∞ fun y : E × ℝ => p + y.2 • (y.1 - p) := by fun_prop
  have h := L.contDiff.comp_contDiffOn (hβ.comp hγ.contDiffOn fun _ hy => hy)
  exact (contDiff_snd.pow k).contDiffOn.smul
    (h.clm_apply (contDiff_fst.sub contDiff_const).contDiffOn)

omit [FiniteDimensional ℝ E] in
/-- The derivative of this integrand in the point. -/
private theorem fderiv_cone {x : E} {t : ℝ} (hβ : DifferentiableAt ℝ β (p + t • (x - p))) (k : ℕ)
    {F' : E →L[ℝ] A}
    (hF : HasFDerivAt (fun y => t ^ k • L (β (p + t • (y - p))) (y - p)) F' x) (h : E) :
    F' h = t ^ k • L (β (p + t • (x - p))) h +
      t ^ (k + 1) • L (fderiv ℝ β (p + t • (x - p)) h) (x - p) := by
  have h1 : HasFDerivAt (fun y : E => p + t • (y - p)) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
  have h2 := L.hasFDerivAt.comp x (hβ.hasFDerivAt.comp x h1)
  rw [hF.unique ((h2.clm_apply ((hasFDerivAt_id x).sub_const p)).const_smul (t ^ k))]
  change t ^ k • (L (β (p + t • (x - p))) h + L (fderiv ℝ β _ (t • h)) (x - p)) = _
  rw [map_smul, map_smul, smul_add, smul_apply, smul_smul, ← pow_succ]

omit [FiniteDimensional ℝ E] in
/-- A value of an integral of linear maps, under a linear map. -/
private theorem map_intervalIntegral_apply [CompleteSpace A] [CompleteSpace B] (e : A →L[ℝ] B)
    (h : E) {G : ℝ → E →L[ℝ] A} (hG : IntervalIntegrable G volume 0 1) :
    e ((∫ t in (0 : ℝ)..1, G t) h) = ∫ t in (0 : ℝ)..1, e (G t h) :=
  ((e.comp (ContinuousLinearMap.apply ℝ A h)).intervalIntegral_comp_comm hG).symm

end Cone

/-- **The Poincaré lemma.**  A closed smooth form of positive degree on an open set that is
star-convex about one of its points is the exterior derivative of a smooth form on that set. -/
theorem exists_extDeriv_eq_of_starConvex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {k : ℕ} {U : Set E} (hU : IsOpen U) {p : E} (hp : StarConvex ℝ p U)
    {β : E → E [⋀^Fin (k + 1)]→L[ℝ] V} (hβ : ContDiffOn ℝ ∞ β U)
    (hclosed : ∀ x ∈ U, extDeriv β x = 0) :
    ∃ θ : E → E [⋀^Fin k]→L[ℝ] V, ContDiffOn ℝ ∞ θ U ∧ ∀ x ∈ U, extDeriv θ x = β x := by
  set γ : E × ℝ → E := fun y => p + y.2 • (y.1 - p) with hγ
  set W : Set (E × ℝ) := γ ⁻¹' U with hWdef
  have hγc : ContDiff ℝ ∞ γ := by fun_prop
  have hW : IsOpen W := hU.preimage hγc.continuous
  have hseg : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W := fun x hx t ht => by
    have h := hp hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
    show p + t • (x - p) ∈ U
    convert h using 1
    module
  -- the integrand of the cone primitive
  set L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := V)
    (n := k)).toContinuousLinearMap
  set f : E × ℝ → E [⋀^Fin k]→L[ℝ] V := fun y => y.2 ^ k • L (β (γ y)) (y.1 - p) with hf
  have hfW : ContDiffOn ℝ ∞ f W := contDiffOn_cone L hβ k
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, f (x, t),
    contDiffOn_parametric_intervalIntegral hU hW hseg hfW, fun x hx => ?_⟩
  have hK := hasFDerivAt_intervalIntegral hW (hfW.of_le (by simp)) (hseg x hx)
  set F' : ℝ → E →L[ℝ] E [⋀^Fin k]→L[ℝ] V := fun t =>
    (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) with hF'
  have hF'c : ContinuousOn F' (Icc 0 1) :=
    (((hfW.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hW le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn (hseg x hx)).clm_comp
        continuousOn_const
  -- the derivative of the integrand in the parameter
  have hF'v : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (h : E) (w : Fin k → E), F' t h w =
      t ^ k • β (γ (x, t)) (Matrix.vecCons h w) +
        t ^ (k + 1) • fderiv ℝ β (γ (x, t)) h (Matrix.vecCons (x - p) w) := by
    intro t ht h w
    have hd : HasFDerivAt (fun y : E => f (y, t)) (F' t) x :=
      HasFDerivAt.comp (g := f) (f := fun y : E => (y, t)) x
        ((hfW.differentiableOn (by simp)).differentiableAt
          (hW.mem_nhds (hseg x hx t ht))).hasFDerivAt (hasFDerivAt_prodMk_left x t)
    exact congrArg (· w) (fderiv_cone L ((hβ.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hseg x hx t ht))) k hd h)
  -- the exterior derivative is the integral of the derivative of `t ^ (k + 1) • β`
  ext v
  set Φ : ℝ → V := fun t => t ^ (k + 1) • β (γ (x, t)) v with hΦ
  set Φ' : ℝ → V := fun t => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v)
    with hΦ'
  have hev : ∀ (h : E) (w : Fin k → E) (G : ℝ → E →L[ℝ] E [⋀^Fin k]→L[ℝ] V),
      IntervalIntegrable G volume 0 1 →
        (∫ t in (0 : ℝ)..1, G t) h w = ∫ t in (0 : ℝ)..1, G t h w :=
    fun h w _ => map_intervalIntegral_apply (ContinuousAlternatingMap.apply ℝ E V w) h
  have hint : IntervalIntegrable F' volume 0 1 := hF'c.intervalIntegrable_of_Icc zero_le_one
  have hcont : ∀ i : Fin (k + 1), ContinuousOn (fun t => F' t (v i) (Fin.removeNth i v))
      (Icc 0 1) := fun i =>
    (ContinuousAlternatingMap.apply ℝ E V (Fin.removeNth i v)).continuous.comp_continuousOn
      (hF'c.clm_apply continuousOn_const)
  have hΦ'c : ContinuousOn Φ' (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuous_const_smul ((-1 : ℤ) ^ (i : ℕ))).comp_continuousOn (hcont i)
  rw [extDeriv, hK.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [hev _ _ _ hint]
  have hsum : ∑ i : Fin (k + 1),
      (-1 : ℤ) ^ (i : ℕ) • ∫ t in (0 : ℝ)..1, F' t (v i) (Fin.removeNth i v) =
        ∫ t in (0 : ℝ)..1, Φ' t := by
    simp only [hΦ', ← Int.cast_smul_eq_zsmul ℝ, ← intervalIntegral.integral_smul]
    exact (intervalIntegral.integral_finsetSum fun (i : Fin (k + 1)) _ =>
      ((continuous_const_smul (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℝ)).comp_continuousOn
        (hcont i)).intervalIntegrable_of_Icc
        zero_le_one).symm
  rw [hsum]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hmem := hseg x hx t ht
    have hdβ := (hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
    have h1 : HasDerivAt (fun s : ℝ => γ (x, s)) (x - p) t := by
      simpa [hγ] using ((hasDerivAt_id t).smul_const (x - p)).const_add p
    have h2 : HasDerivAt (fun s : ℝ => β (γ (x, s)) v)
        (fderiv ℝ β (γ (x, t)) (x - p) v) t :=
      (ContinuousAlternatingMap.apply ℝ E V v).hasFDerivAt.comp_hasDerivAt t
        (hdβ.hasFDerivAt.comp_hasDerivAt t h1)
    have h3 := (hasDerivAt_pow (k + 1) t).smul h2
    refine h3.congr_deriv ?_
    have hc := congrArg (fun η : E [⋀^Fin (k + 2)]→L[ℝ] V => η (Matrix.vecCons (x - p) v))
      (hclosed _ hmem)
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      Fin.sum_univ_succ (n := k + 1)] at hc
    simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul,
      Matrix.cons_val_succ, Fin.val_succ] at hc
    have hperm : ∀ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        β (γ (x, t)) (Matrix.vecCons (v i) (Fin.removeNth i v)) = β (γ (x, t)) v := by
      intro i
      have := (β (γ (x, t))).toAlternatingMap.map_insertNth i (v i) (Fin.removeNth i v)
      rw [Fin.insertNth_self_removeNth] at this
      simpa using this.symm
    have hrem : ∀ i : Fin (k + 1), Fin.removeNth i.succ (Matrix.vecCons (x - p) v) =
        Matrix.vecCons (x - p) (Fin.removeNth i v) := fun i => by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
    have hzero : Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons (x - p) v) = v := by
      simp [Fin.removeNth_zero]
    rw [hzero] at hc
    simp only [hrem] at hc
    simp only [hΦ']
    have hsplit : ∀ i : Fin (k + 1),
        (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v) =
          t ^ k • β (γ (x, t)) v + t ^ (k + 1) • ((-1 : ℤ) ^ (i : ℕ) •
            fderiv ℝ β (γ (x, t)) (v i) (Matrix.vecCons (x - p) (Fin.removeNth i v))) := by
      intro i
      rw [hF'v t ht, smul_add, smul_comm, hperm i, smul_comm ((-1 : ℤ) ^ (i : ℕ))]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have hneg : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderiv ℝ β (γ (x, t)) (v i) (Matrix.vecCons (x - p) (Fin.removeNth i v)) =
          fderiv ℝ β (γ (x, t)) (x - p) v := by
      simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at hc
      exact (add_neg_eq_zero.1 hc).symm
    rw [hneg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.add_sub_cancel,
      mul_comm ((k + 1 : ℕ) : ℝ) (t ^ k)]
    exact add_comm _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (by
    rwa [Set.uIcc_of_le zero_le_one] at ht)) (hΦ'c.intervalIntegrable_of_Icc zero_le_one)]
  simp [hΦ, hγ]

end StarConvexPrimitive
