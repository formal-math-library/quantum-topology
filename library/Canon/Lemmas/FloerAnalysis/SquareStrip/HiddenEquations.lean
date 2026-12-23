/-
Equations which solutions on the strip satisfy.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.InsertedZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowTerms

/-!
# Hidden equations

Solutions on `[0, 1] × ℝ` of an equation on a wider strip are orthogonal to the functions which the
adjoint operator makes out of test functions there.

## Main result

* `FloerAnalysis.IsStripTest.inner_eq_zero`: **the equations.**
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Green operators on given paths, by duality. -/
theorem IsTimeDeriv.inner_timeGreen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric) {u u' y : SquarePaths H}
    (h : IsTimeDeriv u u') (hy : G.compLpL 2 volume y = u) (f : SquarePaths H) :
    ⟪y - u', timeGreen G f⟫ = ⟪u, f⟫ := by
  have h1 := h.inner_add (isTimeDeriv_timeGreen hG f)
  have h2 : ⟪y, timeGreen G f⟫ = ⟪u, staticInverse G f⟫ := by
    rw [timeGreen_apply hG, ← inner_compLpL hG, hy]
  rw [inner_sub_right] at h1
  rw [inner_sub_left, h2]
  linarith

end FurtherProofs.InstantonKnot

namespace FloerAnalysis

variable {d : ℕ} {a b α β : ℝ}

/-- Continuation by zero and restriction are adjoint. -/
theorem inner_changeInterval (f : IntervalFunctions d a b) (g : IntervalFunctions d α β) :
    ⟪changeInterval a b α β f, g⟫ = ⟪f, changeInterval α β a b g⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 (coeFn_changeInterval (α := α) (β := β) f)
  have h2 := (ae_restrict_iff' measurableSet_Icc).1 (coeFn_changeInterval (α := a) (β := b) g)
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with s h1 h2
  by_cases hs : s ∈ Icc α β <;> by_cases hs' : s ∈ Icc a b <;> simp [hs, hs', h1, h2]

/-- Inner products with functions that vanish off the page. -/
private theorem inner_eq_of_eq_zero {f : IntervalFunctions d α β} {k : ℝ → EuclideanSpace ℂ (Fin d)}
    (hf : f =ᵐ[volume.restrict (Icc α β)] k)
    (hk : ∀ s, s ∉ Icc a b → k s = 0) (g : IntervalFunctions d α β) :
    ⟪f, g⟫ = ⟪changeInterval α β a b f, changeInterval α β a b g⟫ := by
  rw [← inner_changeInterval]
  refine congrArg (⟪·, g⟫) (Lp.ext ?_)
  filter_upwards [coeFn_changeInterval (α := α) (β := β) (changeInterval α β a b f), hf,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).1
      (coeFn_changeInterval (α := a) (β := b) f)), ae_restrict_mem measurableSet_Icc]
    with s h1 h2 h3 hs
  rw [h1]
  by_cases h4 : s ∈ Icc a b
  · rw [indicator_of_mem h4, h3 h4, indicator_of_mem hs]
  · rw [indicator_of_notMem h4, h2, hk s h4]

variable {S M : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {k q : ℂ → EuclideanSpace ℂ (Fin d)}

/-- **Hidden equations.** Solutions on the page satisfy the equations which are derivatives. -/
theorem IsStripTest.inner_eq_zero (hαβ : α < β) (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (hk : IsStripTest α β k) (hk0 : ∀ z : ℂ, z.re ∉ Icc (0 : ℝ) 1 → k =ᶠ[𝓝 z] 0)
    (h : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → ∀ x, ⟪q z, M (z.re, z.im) x⟫ =
      ⟪k z, S (z.re, z.im) x⟫ - ⟪fderiv ℝ k z Complex.I + Complex.I • fderiv ℝ k z 1, x⟫)
    {p : SquarePaths (IntervalFunctions d 0 1)} (hp : IsPlanePath q p)
    {w : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (hw : ∀ x, changeInterval α β 0 1 (w x) = 0) {f g : SquarePaths (IntervalFunctions d α β)}
    (hf : greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β S) f =
      fibreMul volume 2 (.const ℝ w) g) :
    ⟪p, fibreMul volume 2 (sliceTerm 0 1 M) ((changeInterval α β 0 1).compLpL 2 volume
      (timeGreen (intervalInverse α β) f))⟫ = 0 := by
  obtain ⟨u, u', y, hu, hu', hy, hd, hG⟩ := hk.exists_path hαβ
  have h1 := hd.inner_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl) hG f
  rw [greenOperator_apply] at hf
  set v := timeGreen (intervalInverse α β) f
  have h2 (z : ℂ) (hz : z.re ∉ Icc (0 : ℝ) 1) : fderiv ℝ k z = 0 :=
    (hk0 z hz).fderiv_eq.trans (fderiv_const_apply 0)
  rw [← sub_eq_zero, L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)] at h1
  refine (L2.inner_def _ _).trans (Eq.trans (integral_congr_ae ?_) h1)
  filter_upwards [hu, hu', hy, hp, Lp.coeFn_sub y u', coeFn_fibreMul (sliceTerm 0 1 M)
      ((changeInterval α β 0 1).compLpL 2 volume v),
    (changeInterval α β 0 1).coeFn_compLpL (p := 2) v,
    Lp.coeFn_add f (fibreMul volume 2 (pageStripTerm α β S) v),
    coeFn_fibreMul (pageStripTerm α β S) v, coeFn_fibreMul (.const ℝ w) g] with t
    hu hu' hy hp e1 e2 e3 e4 e5 e6
  rw [e2, e3, e1, Pi.sub_apply]
  set x := changeInterval α β 0 1 (v t)
  have e7 : f t + pageStripTerm α β S t (v t) = w (g t) := by
    rw [← e5, ← Pi.add_apply, ← e4, hf, e6]
    rfl
  have e8 : changeInterval α β 0 1 (f t) = intervalMass α β • x - sliceTerm 0 1 S t x := by
    have h3 := congrArg (changeInterval α β 0 1) e7
    have h4 : pageStripTerm α β S t (v t) =
      changeInterval 0 1 α β (sliceTerm 0 1 S t x) - intervalMass α β • v t := rfl
    rw [hw, h4, map_add, map_sub, map_smul, changeInterval_changeInterval hI] at h3
    rw [eq_neg_of_add_eq_zero_left h3, neg_sub]
  have e9 : ⟪y t - u' t, v t⟫ - ⟪u t, f t⟫ =
      ⟪y t - u' t - intervalMass α β • u t, v t⟫ +
        ⟪changeInterval α β 0 1 (u t), sliceTerm 0 1 S t x⟫ := by
    rw [inner_eq_of_eq_zero (a := 0) (b := 1) hu (fun s hs => (hk0 ⟨s, t⟩ hs).eq_of_nhds) (f t), e8,
      inner_sub_right, inner_sub_left (y t - u' t), real_inner_smul_left, real_inner_smul_right,
      inner_eq_of_eq_zero (a := 0) (b := 1) hu (fun s hs => (hk0 ⟨s, t⟩ hs).eq_of_nhds) (v t)]
    ring
  have e10 : y t - u' t - intervalMass α β • u t =ᵐ[volume.restrict (Icc α β)]
      fun s => -(fderiv ℝ k ⟨s, t⟩ Complex.I + Complex.I • fderiv ℝ k ⟨s, t⟩ 1) := by
    filter_upwards [hu, hu', hy, Lp.coeFn_sub (y t - u' t) (intervalMass α β • u t),
      Lp.coeFn_sub (y t) (u' t), Lp.coeFn_smul (intervalMass α β) (u t)] with s g1 g2 g3 g4 g5 g6
    rw [g4, Pi.sub_apply, g5, Pi.sub_apply, g6, Pi.smul_apply, g1, g2, g3, Complex.coe_smul]
    abel
  rw [e9, inner_eq_of_eq_zero (a := 0) (b := 1) e10 (fun s hs => by rw [h2 ⟨s, t⟩ hs]; simp) (v t),
    L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  have g1 := (ae_restrict_iff' measurableSet_Icc).1 e10
  have g2 := (ae_restrict_iff' measurableSet_Icc).1 hu
  filter_upwards [hp, ae_restrict_of_ae g1, ae_restrict_of_ae g2, ae_restrict_mem measurableSet_Icc,
    coeFn_fibreMul (timeSlice M t) x, coeFn_fibreMul (timeSlice S t) x,
    coeFn_changeInterval (α := 0) (β := 1) (u t), coeFn_changeInterval (α := 0) (β := 1)
      (y t - u' t - intervalMass α β • u t)] with s g0 g1 g2 hs g3 g4 g5 g6
  rw [show sliceTerm 0 1 M t =
      fibreMul (volume.restrict (Icc (0 : ℝ) 1)) 2 (timeSlice M t) from rfl,
    show sliceTerm 0 1 S t =
      fibreMul (volume.restrict (Icc (0 : ℝ) 1)) 2 (timeSlice S t) from rfl,
    g3, g4, g5, g6, indicator_of_mem (hI hs),
    indicator_of_mem (hI hs), g1 (hI hs), g2 (hI hs), g0]
  refine (h ⟨s, t⟩ hs (x s)).trans ?_
  rw [inner_neg_left]
  exact (neg_add_eq_sub _ _).symm

end FloerAnalysis
