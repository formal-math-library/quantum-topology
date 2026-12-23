/-
The Gauss double integral of a path and a closed curve: its invariance under homotopies of the
path with fixed end points, and the change of linking integrals under a change of a curve on
finitely many intervals.
-/
import Canon.Lemmas.Analysis.GaussLinking.Chains
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Analysis.GaussLinking.ArcLinking
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle

/-!
# The Gauss double integral of a path and a closed curve

For a path `γ`, parametrised by `[0, 1]`, and a closed curve `K` of period `T`,
`GaussLinking.pathPairing T γ K` is the Gauss double integral over `[0, 1] × [0, T]`: the change
along the path of the solid angle under which `K` is seen.  So it does not change when the path
is deformed continuously, with fixed end points, in the complement of `K`.

When a closed curve is changed on finitely many intervals of parameters, the linking integral
with another closed curve changes by the sum of the changes of these path integrals, and the path
integral of a path with the changed curve changes by a sum of Gauss double integrals of arcs.

## Main results

* `GaussLinking.pathPairing_eq_of_homotopy`: invariance under homotopy with fixed end points.
* `GaussLinking.gaussLinking_sub_eq_sum_pathPairing`,
  `GaussLinking.pathPairing_sub_eq_sum_arcPairing`: the effect of changes on intervals.
* `GaussLinking.pathPairing_chain`: the pairing of a path with a chain of arcs.
-/

open MeasureTheory Set Function

open scoped unitInterval

namespace GaussLinking

/-- The Gauss double integral of the path `γ` over `[0, 1]` and the closed curve `K` over one
period `[0, T]`. -/
noncomputable def pathPairing (T : ℝ) (γ K : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..T, gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u)

/-- An interval integral depends continuously on a parameter in an interval, for an integrand
continuous on the rectangle. -/
theorem continuousOn_intervalIntegral {f : ℝ → ℝ → ℝ} {c d a b : ℝ}
    (hf : ContinuousOn (uncurry f) (Icc c d ×ˢ uIcc a b)) :
    ContinuousOn (fun x => ∫ u in a..b, f x u) (Icc c d) := by
  rcases lt_or_ge d c with h | h
  · simp [Icc_eq_empty_of_lt h]
  have hp : Continuous (uncurry fun x u : ℝ =>
      f (projIcc c d h x) (projIcc (min a b) (max a b) min_le_max u)) :=
    hf.comp_continuous
      (f := fun q : ℝ × ℝ =>
        ((projIcc c d h q.1 : ℝ), (projIcc (min a b) (max a b) min_le_max q.2 : ℝ)))
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      fun q => ⟨(projIcc c d h q.1).2, (projIcc (min a b) (max a b) min_le_max q.2).2⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp a b
    ).continuousOn.congr fun x hx => intervalIntegral.integral_congr fun u hu => ?_
  show f x u = f (projIcc c d h x) (projIcc (min a b) (max a b) min_le_max u)
  rw [projIcc_of_mem h hx, projIcc_of_mem min_le_max hu]

/-- The integral over a period of a periodic function that vanishes outside finitely many
disjoint intervals inside the period is the sum of the integrals over the intervals. -/
theorem integral_eq_sum_of_eq_zero_off {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {T t₀ : ℝ}
    (hT : 0 ≤ T) (hp : Periodic f T) (hf : Continuous f) {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hsub : ∀ i, t₀ < a i ∧ b i < t₀ + T)
    (hdis : Pairwise (Disjoint on fun i => Icc (a i) (b i)))
    (h0 : ∀ t ∈ Ioo t₀ (t₀ + T), (∀ i, t ∉ Icc (a i) (b i)) → f t = 0) :
    ∫ t in (0:ℝ)..T, f t = ∑ i, ∫ t in a i..b i, f t := by
  have h1 := hp.intervalIntegral_add_eq 0 t₀
  rw [zero_add] at h1
  rw [h1, intervalIntegral.integral_of_le (le_add_of_nonneg_right hT), integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (s := ⋃ i, Icc (a i) (b i))
      (iUnion_subset fun i t ht =>
        ⟨(hsub i).1.trans_le ht.1, ht.2.trans_lt (hsub i).2⟩)
      fun t ht => h0 t ht.1 fun i hi => ht.2 (mem_iUnion.2 ⟨i, hi⟩),
    integral_iUnion_fintype (fun i => measurableSet_Icc) hdis
      fun i => hf.continuousOn.integrableOn_Icc]
  exact Finset.sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_of_le (hab i), integral_Icc_eq_integral_Ioc]

/-- Reversing the path changes the sign of its pairing with a closed curve. -/
theorem pathPairing_comp_one_sub (T : ℝ) (γ K : ℝ → ℝ × ℝ × ℝ) :
    pathPairing T (fun v => γ (1 - v)) K = -pathPairing T γ K := by
  have hd : ∀ v, deriv (fun v => γ (1 - v)) v = -deriv γ (1 - v) := fun v =>
    deriv_comp_const_sub γ 1 v
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun v => ∫ u in (0:ℝ)..T, gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u)) 1
  simp only [sub_zero, sub_self] at h
  simp only [pathPairing, hd, gaussIntegrand_neg_left, intervalIntegral.integral_neg, h]

/-- The pairing of a path with a closed curve only depends on the path up to a change of
parameter of `[0, 1]` that fixes the end points. -/
theorem pathPairing_comp {T : ℝ} {γ K : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 1 γ)
    (hK : ContDiff ℝ 1 K) (hne : ∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ K u) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφm : ∀ v ∈ Icc (0:ℝ) 1, φ v ∈ Icc (0:ℝ) 1) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : pathPairing T (fun v => γ (φ v)) K = pathPairing T γ K := by
  set g : ℝ → ℝ := fun w => ∫ u in (0:ℝ)..T, gaussIntegrand (deriv γ w) (deriv K u) (γ w - K u)
    with hg
  have hd : ∀ v, deriv (fun v => γ (φ v)) v = deriv φ v • deriv γ (φ v) := fun v =>
    ((hγ.differentiable one_ne_zero (φ v)).hasDerivAt.scomp v
      (hφ.differentiable one_ne_zero v).hasDerivAt).deriv
  have e : ∀ v, (∫ u in (0:ℝ)..T,
      gaussIntegrand (deriv (fun v => γ (φ v)) v) (deriv K u) (γ (φ v) - K u)) =
        (g ∘ φ) v * deriv φ v := fun v => by
    simp only [hd, gaussIntegrand_smul_left, intervalIntegral.integral_const_mul, comp_apply, hg]
    ring
  simp only [pathPairing, e]
  rw [intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := deriv φ) (g := g)
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn, h0, h1]
  rintro _ ⟨v, hv, rfl⟩
  rw [uIcc_of_le zero_le_one] at hv
  refine ContinuousAt.continuousWithinAt ?_
  have hev : ∀ᶠ w in nhds (φ v), ∀ u ∈ uIcc (0:ℝ) T, γ w ≠ K u := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ => ?_
    exact (isOpen_ne_fun (hγ.continuous.comp continuous_fst)
      (hK.continuous.comp continuous_snd)).mem_nhds
        (show γ (φ v, u).1 ≠ K (φ v, u).2 from hne _ (hφm v hv) u)
  have hcont : ∀ w, (∀ u ∈ uIcc (0:ℝ) T, γ w ≠ K u) → ∀ u ∈ uIcc (0:ℝ) T, ContinuousAt
      (Function.uncurry fun w u => gaussIntegrand (deriv γ w) (deriv K u) (γ w - K u)) (w, u) := by
    intro w hw u hu
    have hc : Continuous fun p : ℝ × ℝ => (deriv γ p.1, deriv K p.2, γ p.1 - K p.2) := by
      have := hγ.continuous_deriv le_rfl
      have := hK.continuous_deriv le_rfl
      have := hγ.continuous
      have := hK.continuous
      fun_prop
    exact ContinuousAt.comp
      (g := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => gaussIntegrand q.1 q.2.1 q.2.2)
      (continuousOn_gaussIntegrand.continuousAt
        ((isOpen_ne.preimage (continuous_snd.comp continuous_snd)).mem_nhds
          (sub_ne_zero.2 (hw u hu)))) hc.continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hW : ContinuousOn g (Metric.closedBall (φ v) (ε / 2)) := by
    rw [Real.closedBall_eq_Icc]
    refine continuousOn_intervalIntegral ?_
    rintro ⟨w, u⟩ ⟨hw, hu⟩
    rw [← Real.closedBall_eq_Icc] at hw
    exact (hcont w (hball (Metric.closedBall_subset_ball (half_lt_self hε) hw)) u hu).continuousWithinAt
  exact hW.continuousAt (Metric.closedBall_mem_nhds _ (half_pos hε))

/-- The increment of the solid angle along a path that avoids a closed curve is the class of the
pairing of the path and the curve, up to any parameter. -/
theorem coe_integral_eq_solidAngle_sub {T : ℝ} (hT : 0 ≤ T) {γ K : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ 1 γ) (hK : ContDiff ℝ 1 K) (hp : Periodic K T) (hne : ∀ v u, γ v ≠ K u)
    {w : ℝ} (hw : 0 ≤ w) :
    ((∫ v in (0:ℝ)..w, ∫ u in (0:ℝ)..T,
      gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u) : ℝ) : AddCircle (4 * Real.pi)) =
        solidAngle T K (γ w) - solidAngle T K (γ 0) := by
  rw [← coe_integral_gaussIntegrand_eq_solidAngle_sub hK hγ hp (fun u v h => hne v u h.symm) 0 w]
  congr 1
  have hint : Integrable
      (uncurry fun v u => gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u))
      ((volume.restrict (Ioc 0 w)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    have : IntegrableOn
        (fun p : ℝ × ℝ => gaussIntegrand (deriv γ p.1) (deriv K p.2) (γ p.1 - K p.2))
        (Icc 0 w ×ˢ Icc 0 T) (volume.prod volume) :=
      (continuous_gaussIntegrand_of_contDiff hγ hK hne).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    exact this.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hw]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => integral_congr_ae
    (Filter.Eventually.of_forall fun v => ?_))
  show gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u) =
    gaussIntegrand (deriv K u) (deriv γ v) (K u - γ v)
  rw [← gaussIntegrand_swap (deriv γ v), neg_sub]

/-- **Homotopy invariance.** The pairing with a closed curve is the same for two paths that are
homotopic with fixed end points in the complement of the curve. -/
theorem pathPairing_eq_of_homotopy {T : ℝ} (hT : 0 ≤ T) {γ₀ γ₁ K : ℝ → ℝ × ℝ × ℝ}
    (hK : ContDiff ℝ 1 K) (hp : Periodic K T) (h₀ : ContDiff ℝ 1 γ₀) (h₁ : ContDiff ℝ 1 γ₁)
    (H : ℝ → ℝ → ℝ × ℝ × ℝ) (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ Icc 0 1))
    (hH0 : ∀ v ∈ Icc (0:ℝ) 1, H 0 v = γ₀ v) (hH1 : ∀ v ∈ Icc (0:ℝ) 1, H 1 v = γ₁ v)
    (hend : ∀ u ∈ Icc (0:ℝ) 1, H u 0 = γ₀ 0 ∧ H u 1 = γ₀ 1)
    (hne : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ∀ t, H u v ≠ K t) :
    pathPairing T γ₀ K = pathPairing T γ₁ K := by
  have hπ : (0:ℝ) < 4 * Real.pi := by positivity
  have : Fact ((0:ℝ) < 4 * Real.pi) := ⟨hπ⟩
  have cov := AddCircle.isCoveringMap_coe (4 * Real.pi)
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hσm : ∀ v, Real.smoothTransition v ∈ Icc (0:ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  let S : AddCircle (4 * Real.pi) := solidAngle T K (γ₀ 0)
  let A : C(I × I, AddCircle (4 * Real.pi)) :=
    ⟨fun q => solidAngle T K (H q.1 (Real.smoothTransition q.2)) - S, by
      refine Continuous.sub ?_ continuous_const
      refine (continuousOn_solidAngle hK hp).comp_continuous ?_ fun q u h =>
        hne _ q.1.2 _ (hσm _) u h.symm
      exact hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (Real.smoothTransition.continuous.comp (continuous_subtype_val.comp continuous_snd)))
        fun q => ⟨q.1.2, hσm _⟩⟩
  let a : I → C(I, AddCircle (4 * Real.pi)) := fun u =>
    A.comp ((ContinuousMap.const I u).prodMk (ContinuousMap.id I))
  have hA0 : ∀ u, a u 0 = ((0 : ℝ) : AddCircle (4 * Real.pi)) := fun u => by
    show solidAngle T K (H u (Real.smoothTransition 0)) - S = _
    rw [Real.smoothTransition.zero, (hend u u.2).1, sub_self]
    rfl
  have hrel : (a 0).HomotopicRel (a 1) {0, 1} := by
    refine ⟨{ toFun := fun q => A (q.1, q.2)
              continuous_toFun := A.continuous.comp (continuous_fst.prodMk continuous_snd)
              map_zero_left := fun v => rfl
              map_one_left := fun v => rfl
              prop' := ?_ }⟩
    intro u v hv
    show solidAngle T K (H u (Real.smoothTransition v)) - S =
      solidAngle T K (H (0 : I) (Real.smoothTransition v)) - S
    rcases hv with rfl | rfl
    · rw [Icc.coe_zero, Real.smoothTransition.zero, (hend u u.2).1,
        (hend 0 ⟨le_rfl, zero_le_one⟩).1]
    · rw [Icc.coe_one, Real.smoothTransition.one, (hend u u.2).2, Icc.coe_zero,
        (hend 0 ⟨le_rfl, zero_le_one⟩).2]
  have key : ∀ (e : I) (γ : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ 1 γ →
      (∀ v ∈ Icc (0:ℝ) 1, H e v = γ v) →
      pathPairing T γ K = cov.liftPath (a e) 0 (hA0 e) 1 := by
    intro e γ hγ he
    have hγσ : ContDiff ℝ 1 fun v => γ (Real.smoothTransition v) := hγ.comp hσ
    have hneσ : ∀ v u, γ (Real.smoothTransition v) ≠ K u := fun v u => by
      rw [← he _ (hσm v)]
      exact hne _ e.2 _ (hσm v) u
    set g : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..T,
      gaussIntegrand (deriv (fun v => γ (Real.smoothTransition v)) v) (deriv K u)
        (γ (Real.smoothTransition v) - K u) with hg
    have hgc : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_gaussIntegrand_of_contDiff hγσ hK hneσ) 0 T
    have hlift : (fun w : I => ∫ v in (0:ℝ)..(w : ℝ), g v) = cov.liftPath (a e) 0 (hA0 e) := by
      refine (cov.eq_liftPath_iff (hA0 e)).2 ⟨?_, funext fun w => ?_, by simp⟩
      · exact (intervalIntegral.continuous_primitive (fun x y => hgc.intervalIntegrable x y) 0).comp
          continuous_subtype_val
      · show ((∫ v in (0:ℝ)..(w : ℝ), g v : ℝ) : AddCircle (4 * Real.pi)) =
          solidAngle T K (H e (Real.smoothTransition w)) - S
        rw [coe_integral_eq_solidAngle_sub hT hγσ hK hp hneσ w.2.1, he _ (hσm _),
          Real.smoothTransition.zero, ← he 0 ⟨le_rfl, zero_le_one⟩, (hend e e.2).1]
    rw [← pathPairing_comp hγ hK (fun v hv u => by rw [← he v hv]; exact hne _ e.2 v hv u) hσ
      (fun v _ => hσm v) Real.smoothTransition.zero Real.smoothTransition.one,
      ← congrFun hlift 1]
    simp only [Icc.coe_one]
    rfl
  rw [key 0 γ₀ h₀ hH0, key 1 γ₁ h₁ hH1]
  exact cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 (hA0 0) (hA0 1)

/-- The derivatives of two curves that agree near a parameter agree there. -/
private theorem gaussIntegrand_congr_of_eventuallyEq {c c' : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (h : c' =ᶠ[nhds t] c) (a p : ℝ × ℝ × ℝ) :
    gaussIntegrand (deriv c' t) a (c' t - p) = gaussIntegrand (deriv c t) a (c t - p) ∧
      gaussIntegrand a (deriv c' t) (p - c' t) = gaussIntegrand a (deriv c t) (p - c t) := by
  rw [h.deriv_eq, h.eq_of_nhds]
  exact ⟨rfl, rfl⟩

variable {ι : Type*} [Fintype ι] {T t₀ : ℝ} {a b : ι → ℝ}

/-- **A change of a closed curve on intervals and the linking integral.** -/
theorem gaussLinking_sub_eq_sum_pathPairing {c c' K : ℝ → ℝ × ℝ × ℝ} (hT : 0 ≤ T)
    (hc : ContDiff ℝ 1 c) (hc' : ContDiff ℝ 1 c') (hK : ContDiff ℝ 1 K) (hp : Periodic c T)
    (hp' : Periodic c' T) (hne : ∀ s u, c s ≠ K u) (hne' : ∀ s u, c' s ≠ K u)
    (hab : ∀ i, a i ≤ b i) (hsub : ∀ i, t₀ < a i ∧ b i < t₀ + T)
    (hdis : Pairwise (Disjoint on fun i => Icc (a i) (b i)))
    (heq : ∀ t ∈ Ioo t₀ (t₀ + T), (∀ i, t ∉ Icc (a i) (b i)) → c' =ᶠ[nhds t] c) :
    gaussLinking T c' K - gaussLinking T c K =
      ∑ i, (pathPairing T (fun v => c' (a i + (b i - a i) * v)) K -
        pathPairing T (fun v => c (a i + (b i - a i) * v)) K) := by
  let g : (ℝ → ℝ × ℝ × ℝ) → ℝ → ℝ := fun c s =>
    ∫ u in (0:ℝ)..T, gaussIntegrand (deriv c s) (deriv K u) (c s - K u)
  have hgc : ∀ {c}, ContDiff ℝ 1 c → (∀ s u, c s ≠ K u) → Continuous (g c) := fun hc hne =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_gaussIntegrand_of_contDiff hc hK hne) 0 T
  have hgp : ∀ {c}, Periodic c T → Periodic (g c) T := fun hp s => by
    simp only [g, periodic_deriv hp s, hp s]
  have haff : ∀ (c : ℝ → ℝ × ℝ × ℝ) i, pathPairing T (fun v => c (a i + (b i - a i) * v)) K =
      ∫ s in a i..b i, g c s := by
    intro c i
    have hd : ∀ v, deriv (fun v => c (a i + (b i - a i) * v)) v =
        (b i - a i) • deriv c (a i + (b i - a i) * v) := fun v => by
      have h := deriv_comp_mul_left (b i - a i) (fun w => c (a i + w)) v
      rwa [deriv_comp_const_add] at h
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (g c) (b i - a i) (a i)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
    simp only [pathPairing, hd, gaussIntegrand_smul_left, intervalIntegral.integral_const_mul]
    exact h
  simp only [haff]
  have key : ∫ s in (0:ℝ)..T, (g c' s - g c s) = ∑ i, ∫ s in a i..b i, (g c' s - g c s) :=
    integral_eq_sum_of_eq_zero_off hT ((hgp hp').sub (hgp hp)) ((hgc hc' hne').sub (hgc hc hne))
      hab hsub hdis fun t ht h => by
      show g c' t - g c t = 0
      rw [sub_eq_zero]
      refine intervalIntegral.integral_congr fun u _ => ?_
      exact (gaussIntegrand_congr_of_eventuallyEq (heq t ht h) _ _).1
  rw [intervalIntegral.integral_sub ((hgc hc' hne').intervalIntegrable _ _)
    ((hgc hc hne).intervalIntegrable _ _)] at key
  refine key.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact intervalIntegral.integral_sub ((hgc hc' hne').intervalIntegrable _ _)
    ((hgc hc hne).intervalIntegrable _ _)

/-- **A change of a closed curve on intervals and the pairing with a path.** -/
theorem pathPairing_sub_eq_sum_arcPairing {γ K K' : ℝ → ℝ × ℝ × ℝ} (hT : 0 ≤ T)
    (hγ : ContDiff ℝ 1 γ) (hK : ContDiff ℝ 1 K) (hK' : ContDiff ℝ 1 K') (hp : Periodic K T)
    (hp' : Periodic K' T) (hne : ∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ K u)
    (hne' : ∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ K' u)
    (hab : ∀ i, a i ≤ b i) (hsub : ∀ i, t₀ < a i ∧ b i < t₀ + T)
    (hdis : Pairwise (Disjoint on fun i => Icc (a i) (b i)))
    (heq : ∀ t ∈ Ioo t₀ (t₀ + T), (∀ i, t ∉ Icc (a i) (b i)) → K' =ᶠ[nhds t] K) :
    pathPairing T γ K' - pathPairing T γ K =
      ∑ i, (arcPairing γ (fun v => K' (a i + (b i - a i) * v)) -
        arcPairing γ (fun v => K (a i + (b i - a i) * v))) := by
  have haff : ∀ (K : ℝ → ℝ × ℝ × ℝ) i, arcPairing γ (fun v => K (a i + (b i - a i) * v)) =
      ∫ v in (0:ℝ)..1, ∫ u in a i..b i, gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u) := by
    intro K i
    have h := arcPairing_comp_add_mul γ K 0 1 (a i) (b i)
    rwa [show (fun v : ℝ => γ (0 + (1 - 0) * v)) = γ by
      funext v; congr 1; ring] at h
  -- continuity in the parameter of the path, on the unit interval
  have hc : ∀ {K : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 1 K → (∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ K u) →
      ContinuousOn (uncurry fun v u => gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u))
        (Icc (0:ℝ) 1 ×ˢ univ) := by
    intro K hK hne
    have hc : Continuous fun p : ℝ × ℝ => (deriv γ p.1, deriv K p.2, γ p.1 - K p.2) := by
      have := hγ.continuous_deriv le_rfl
      have := hK.continuous_deriv le_rfl
      have := hγ.continuous
      have := hK.continuous
      fun_prop
    exact continuousOn_gaussIntegrand.comp hc.continuousOn
      fun p hp => sub_ne_zero.2 (hne _ hp.1 _)
  have hu : ∀ {K : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 1 K → (∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ K u) →
      ∀ v ∈ Icc (0:ℝ) 1, Continuous fun u => gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u) :=
    fun hK hne v hv => (hc hK hne).comp_continuous (continuous_const.prodMk continuous_id)
      fun u => ⟨hv, mem_univ _⟩
  have hv : ∀ {K : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 1 K → (∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ K u) →
      ∀ x y : ℝ, IntervalIntegrable
        (fun v => ∫ u in x..y, gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u)) volume 0 1 :=
    fun hK hne x y => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_intervalIntegral
        ((hc hK hne).mono (prod_mono Subset.rfl (subset_univ _))))
  simp only [haff, pathPairing, ← intervalIntegral.integral_sub (hv hK' hne' _ _) (hv hK hne _ _),
    ← intervalIntegral.integral_finsetSum fun i (_ : i ∈ Finset.univ) =>
      (hv hK' hne' (a i) (b i)).sub (hv hK hne (a i) (b i))]
  refine intervalIntegral.integral_congr fun v hvI => ?_
  rw [uIcc_of_le zero_le_one] at hvI
  have hi := (hu hK' hne' v hvI)
  have hi' := (hu hK hne v hvI)
  rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hi'.intervalIntegrable _ _),
    integral_eq_sum_of_eq_zero_off hT (f := fun u =>
      gaussIntegrand (deriv γ v) (deriv K' u) (γ v - K' u) -
        gaussIntegrand (deriv γ v) (deriv K u) (γ v - K u)) ?_ (hi.sub hi') hab hsub hdis ?_]
  · exact Finset.sum_congr rfl fun i _ =>
      intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hi'.intervalIntegrable _ _)
  · exact fun u => by simp only [periodic_deriv hp' u, hp' u, periodic_deriv hp u, hp u]
  · intro t ht h
    rw [sub_eq_zero]
    exact (gaussIntegrand_congr_of_eventuallyEq (heq t ht h) _ _).2

/-- The pairing of a path with a chain of arcs is the sum of the Gauss double integrals of the
path and the arcs. -/
theorem pathPairing_chain {k : ℕ} [NeZero k] {γ : ℝ → ℝ × ℝ × ℝ} {δ : ZMod k → ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ 1 γ) (hδ : ∀ r, ContDiff ℝ 1 (δ r)) (hj : ∀ r, δ r 1 = δ (r + 1) 0)
    (hne : ∀ r, ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, γ v ≠ δ r w) :
    pathPairing 1 γ (chain δ) = ∑ r, arcPairing γ (δ r) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hc : ContDiff ℝ 1 (chain δ) := contDiff_chain (n := 1) hδ hj
  have hne' : ∀ v ∈ Icc (0:ℝ) 1, ∀ u, γ v ≠ chain δ u := fun v hv u => by
    obtain ⟨r, w, hw, e⟩ := exists_chain_eq δ u
    rw [e]
    exact hne r v hv w hw
  have hper := chain_periodic δ
  have hwin : ∀ r : ℕ, arcPairing γ (δ r) = ∫ v in (0:ℝ)..1,
      ∫ u in (((r : ℝ) + 1 / 4) / k)..((((r + 1 : ℕ) : ℝ) + 1 / 4) / k),
        gaussIntegrand (deriv γ v) (deriv (chain δ) u) (γ v - chain δ u) := by
    intro r
    have hθ : ContDiff ℝ 1 fun v : ℝ => Real.smoothTransition (2 * v - 1 / 2) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    rw [← arcPairing_comp hγ (hδ r) (hne r) contDiff_id hθ (fun u hu => hu) (fun v _ =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) rfl rfl
      (Real.smoothTransition.zero_of_nonpos (by norm_num))
      (Real.smoothTransition.one_of_one_le (by norm_num))]
    have h := arcPairing_comp_add_mul γ (chain δ) 0 1 (((r : ℝ) + 1 / 4) / k)
      ((((r + 1 : ℕ) : ℝ) + 1 / 4) / k)
    rw [show (fun v : ℝ => γ (0 + (1 - 0) * v)) = γ by funext v; congr 1; ring,
      show (fun v : ℝ => chain δ (((r : ℝ) + 1 / 4) / k +
          ((((r + 1 : ℕ) : ℝ) + 1 / 4) / k - ((r : ℝ) + 1 / 4) / k) * v)) =
        fun v : ℝ => chain δ ((r + 1 / 4 + v) / k) by
        funext v; congr 1; push_cast; field_simp; ring] at h
    rw [← h]
    exact arcPairing_congr (fun _ _ => rfl) (fun v hv => ((chain_window hj r hv).1).symm)
      (fun _ _ => rfl) (fun v hv => ((chain_window hj r hv).2).symm)
  rw [← sum_range_natCast_zmod fun r => arcPairing γ (δ r)]
  simp only [hwin]
  have hu : ∀ v ∈ Icc (0:ℝ) 1, Continuous fun u =>
      gaussIntegrand (deriv γ v) (deriv (chain δ) u) (γ v - chain δ u) := by
    intro v hv
    have hcc : Continuous fun u : ℝ => (deriv γ v, deriv (chain δ) u, γ v - chain δ u) := by
      have := hc.continuous_deriv le_rfl
      have := hc.continuous
      fun_prop
    exact continuousOn_gaussIntegrand.comp_continuous hcc fun u => sub_ne_zero.2 (hne' v hv u)
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun v => ∫ u in x..y,
      gaussIntegrand (deriv γ v) (deriv (chain δ) u) (γ v - chain δ u)) volume 0 1 := by
    intro x y
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_intervalIntegral ?_
    have hcc : Continuous fun p : ℝ × ℝ =>
        (deriv γ p.1, deriv (chain δ) p.2, γ p.1 - chain δ p.2) := by
      have := hγ.continuous_deriv le_rfl
      have := hc.continuous_deriv le_rfl
      have := hγ.continuous
      have := hc.continuous
      fun_prop
    exact continuousOn_gaussIntegrand.comp hcc.continuousOn
      fun p hp => sub_ne_zero.2 (hne' _ hp.1 _)
  rw [pathPairing, ← intervalIntegral.integral_finsetSum fun r _ => hint _ _]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  rw [intervalIntegral.sum_integral_adjacent_intervals fun r _ =>
    (hu v hv).intervalIntegrable _ _]
  have hp : Periodic (fun u => gaussIntegrand (deriv γ v) (deriv (chain δ) u) (γ v - chain δ u)) 1 :=
    fun u => by simp only [periodic_deriv hper u, hper u]
  have h := hp.intervalIntegral_add_eq 0 ((((0 : ℕ) : ℝ) + 1 / 4) / k)
  rw [zero_add] at h
  rw [h]
  congr 1
  push_cast
  field_simp
  ring

end GaussLinking
