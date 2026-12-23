/-
Along a Lagrangian path in the resolved conifold the curves of one class are confined.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea

/-!
# Confinement along a Lagrangian path

The area of a curve depends on its class only.  Along a path of symplectic forms it changes by a
bounded factor, since on a compact set the forms of a path have comparable values on complex lines.
So the curves of one class stay in one compact set.

## Main results

* `BareCurves.IsContinuousFamily.exists_forall_le_mul`: the forms of a path are comparable.
* `BareCurves.IsLagrangianPath.exists_isConfined`: the curves of one class are confined.
-/

open AlgebraicTopology ConifoldTransition Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa (density integral_const_smul integral_le_integral)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- On a line that is nearly complex a form is bounded by another one, if on complex lines it is. -/
theorem apply_two_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : E [⋀^Fin 2]→L[ℝ] ℝ} {A A' B : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v)
    (h0 : ∀ v, 0 ≤ f ![v, A v]) {M C δ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hf : ∀ v v', |f ![v, v']| ≤ M * √(f ![v, A v]) * √(f ![v', A v']))
    (hf' : ∀ v v', |f' ![v, v']| ≤ M * √(f' ![v, B v]) * √(f' ![v', B v']))
    (h : ∀ v, f' ![v, B v] ≤ C * f ![v, A v]) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20) (hδM : δ * M ≤ 1 / 4)
    {v : E} (hv : f ![(A' - A) v, A ((A' - A) v)] ≤ δ ^ 2 * f ![v, A v]) :
    f' ![v, A' v] ≤ 4 * M * C * f ![v, A' v] := by
  have h1 : f ![A' v, A (A' v)] ≤ 4 * f ![v, A v] := by
    have h2 := apply_two_sub_le h0 (A v) (-((A' - A) v))
    rw [apply_two_neg_neg, sub_neg_eq_add, show A v + (A' - A) v = A' v by simp, hA, apply_two_neg,
      ← apply_two_swap] at h2
    linarith [mul_le_of_le_one_left (h0 v) (show δ ^ 2 ≤ 1 by nlinarith)]
  have h2 := (apply_le_two_mul hA h0 hM hf hδ hδ' hδM hv fun v w => by
    rw [sub_self, abs_zero]
    exact mul_nonneg hδ (add_nonneg (h0 v) (h0 w))).1
  calc f' ![v, A' v] ≤ M * √(f' ![v, B v]) * √(f' ![A' v, B (A' v)]) :=
        (le_abs_self _).trans (hf' _ _)
    _ ≤ M * √(C * f ![v, A v]) * √(C * (4 * f ![v, A v])) := by
      gcongr
      · exact h v
      · exact (h _).trans (by gcongr)
    _ = 2 * M * C * f ![v, A v] := by
      have h3 := mul_nonneg hC (h0 v)
      rw [show C * (4 * f ![v, A v]) = 2 ^ 2 * (C * f ![v, A v]) by ring,
        Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq two_pos.le]
      linear_combination 2 * M * Real.mul_self_sqrt h3
    _ ≤ 4 * M * C * f ![v, A' v] := by
      have := mul_nonneg hM hC
      nlinarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- On a compact set the forms of a path have comparable values on complex lines. -/
theorem IsContinuousFamily.exists_forall_le_mul (hσ : IsContinuousFamily σ J)
    (hJ : ∀ t, IsSmoothFamily J t) (ht : ∀ t, (σ t).IsTamed (J t)) {K : Set X} (hK : IsCompact K)
    (t₀ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (σ t).toFun x ![v, J t x v] ≤ C * (σ t₀).toFun x ![v, J t₀ x v] := by
  have h1 (t : ℝ) : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (σ t).toFun x ![v, J t x v] ≤ 2 * (σ s).toFun x ![v, J s x v] ∧
        (σ s).toFun x ![v, J s x v] ≤ 2 * (σ t).toFun x ![v, J t x v] := by
    obtain ⟨δ, hδ, -, h⟩ := hσ.exists_forall_le_two_mul (hJ t).isAlmostComplexStructure (ht t) hK
      one_pos
    filter_upwards [h, (hJ t).eventually_isWithin (ht t) hK hδ] with s hs hs' x hx
    exact hs x hx _ (hs' x hx)
  let P : Set ℝ → Prop := fun T => ∃ C, 0 ≤ C ∧ ∀ t ∈ T, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    (σ t).toFun x ![v, J t x v] ≤ C * (σ t₀).toFun x ![v, J t₀ x v]
  have h2 (t : ℝ) (h : P {t}) : ∃ N ∈ 𝓝 t, P N := by
    obtain ⟨C, hC, h⟩ := h
    refine ⟨_, h1 t, 2 * C, by positivity, fun s hs x hx v => ?_⟩
    linarith [(hs x hx v).2, h t rfl x hx v]
  have h3 : {t | P {t}} = univ := by
    refine IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩, isOpen_iff_mem_nhds.2
      fun t ht => ?_⟩ ⟨t₀, 1, zero_le_one, by simp⟩
    · filter_upwards [h1 t] with s hs
      rintro ⟨C, hC, h⟩
      refine ht ⟨2 * C, by positivity, ?_⟩
      rintro _ rfl x hx v
      linarith [(hs x hx v).1, h s rfl x hx v]
    · obtain ⟨N, hN, C, hC, h⟩ := h2 t ht
      filter_upwards [hN] with s hs
      refine ⟨C, hC, ?_⟩
      rintro _ rfl
      exact h _ hs
  refine isCompact_Icc.induction_on (p := P) ⟨0, le_rfl, by simp⟩
    (fun S T hST ⟨C, hC, h⟩ => ⟨C, hC, fun t ht => h t (hST ht)⟩) ?_
    fun t _ => ?_
  · rintro S T ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨max C C', hC.trans (le_max_left _ _), fun t ht' x hx v => ?_⟩
    have h4 := apply_nonneg_of_isTamed _ (ht t₀) x v
    rcases ht' with ht' | ht'
    · exact (h t ht' x hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h4)
    · exact (h' t ht' x hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h4)
  · obtain ⟨N, hN, h⟩ := h2 t (h3.ge (mem_univ t))
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩

/-- **Along a Lagrangian path the curves of one class are confined.** -/
theorem IsLagrangianPath.exists_isConfined {i : thickening Homfly.Annulus.region → X}
    {e : ℝ → X → Coord} (h : IsLagrangianPath i e σ J)
    (he : ∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e t) ∧ range (e t) = resolvedConifold)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    ∃ K, IsCompact K ∧ ∃ a, ∃ ε > 0, ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      IsConfined (σ t) (J t) {A} n K a ε := by
  obtain ⟨M, hM⟩ := h.exists_isEnergyBound
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hM' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∀ v v' : TangentSpace 𝓘(ℝ, E) x, |(σ t).toFun x ![v, v']| ≤
      max M 0 * √((σ t).toFun x ![v, J t x v]) * √((σ t).toFun x ![v', J t x v']) :=
    fun t ht x v v' => ((hM t ht x).1 v v').trans (by gcongr; exact le_max_left _ _)
  obtain ⟨δ, hδ, hδ', hδM⟩ : ∃ δ > 0, δ ≤ 1 / 20 ∧ δ * max M 0 ≤ 1 / 4 := by
    refine ⟨min (1 / 20) (1 / (4 * (max M 0 + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hM0).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases hA : ∃ t ∈ Icc (0 : ℝ) 1, ∃ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
    (∀ p, IsWithin (σ t) (J t) δ (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) ∧
      u.IsHolomorphic J' ∧ HasClass (range i) u.toFun A
  swap
  · exact ⟨∅, isCompact_empty, 0, δ, hδ, fun n t ht u J' hJ' hu _ ⟨_, hA', hA''⟩ =>
      (hA ⟨t, ht, u, J', hJ', hu, hA' ▸ hA''⟩).elim⟩
  obtain ⟨t₀, ht₀, u₀, J₀, hJ₀, hu₀, hA₀⟩ := hA
  obtain ⟨C, hC, hCt⟩ := h.isContinuousFamily.exists_forall_le_mul h.isSmoothFamily h.isTamed
    (isCompact_range u₀.continuous_toFun) t₀
  obtain ⟨K, hK, ε, hε, hKε⟩ := h.toIsTamePath.exists_isCompact (4 * max M 0 * C * area u₀ (σ t₀))
  refine ⟨K, hK, 4 * max M 0 * C * area u₀ (σ t₀), min ε δ, lt_min hε hδ,
    fun n t ht u J' hJ' hu _ ⟨A', hA', hu'⟩ => ?_⟩
  obtain rfl : A' = A := hA'
  have ha : area u (σ t) ≤ 4 * max M 0 * C * area u₀ (σ t₀) := by
    have hi := h.isLagrangianEmbedding t
    obtain ⟨a, ha⟩ := exists_area_conifold (σ t) (he t).1 (he t).2
      ⟨isImmersion_of_injective_mfderiv (by simp) hi.1.contMDiff hi.1.injective_mfderiv,
        hi.1.isEmbedding⟩ (funext fun y => ContinuousAlternatingMap.ext fun v =>
          (congrArg ((σ t).toFun (i y)) (funext fun j => by fin_cases j <;> rfl)).trans
            (hi.2.2 y (v 0) (v 1)))
    have hs (s : ℝ) : ContinuousInCharts (𝓡∂ 2)
        (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u₀.toFun (σ s).toFun) := fun c v =>
      ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero (σ s)).1.pullback
        hu₀.1).continuousInCharts _ c v
    rw [area, ha u.carrier u.toFun A' hu.1 hu', ← ha u₀.carrier u₀.toFun A' hu₀.1 hA₀, area,
      ← integral_const_smul]
    refine integral_le_integral (hs t) (fun c v => (hs t₀ c v).const_smul _) fun p => ?_
    let v : TangentSpace 𝓘(ℝ, E) (u₀.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u₀.toFun p (EuclideanSpace.single 1 (1 : ℝ))
    have hd (s : ℝ) : density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u₀.toFun (σ s).toFun) p =
        (σ s).toFun (u₀.toFun p) ![v, J₀ p _ v] :=
      congrArg ((σ s).toFun (u₀.toFun p)) (funext fun j => by
        fin_cases j
        exacts [rfl, hu₀.2 p])
    refine (hd t).trans_le ((apply_two_le_mul (E := E) (A := J t₀ (u₀.toFun p))
      (B := J t (u₀.toFun p)) (f := (σ t₀).toFun (u₀.toFun p))
      (fun v => DFunLike.congr_fun ((h.isAlmostComplexStructure t₀).comp_self (u₀.toFun p)) v)
      (apply_nonneg_of_isTamed _ (h.isTamed t₀) _) hM0 hC (hM' t₀ ht₀ _) (hM' t ht _)
      (hCt t ht _ (mem_range_self p)) hδ.le hδ' hδM (hJ₀ p v)).trans_eq ?_)
    exact congrArg (_ * ·) (hd t₀).symm
  exact ⟨hKε t ht u J' (fun p => isWithin_mono (h.isTamed t) (by positivity) (min_le_left _ _)
    (hJ' p)) hu ha, ha⟩

end BareCurves
