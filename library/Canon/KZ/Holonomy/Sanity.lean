import Canon.ChordDiagram.DrinfeldKohnoEnveloping.Sanity
import Canon.KZ.Holonomy
import Canon.Lemmas.KZ.LoopHolonomyEnveloping
import Canon.Topology.Knot.Kontsevich.KZOneForm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the holonomy by iterated integrals

The values of small iterated integrals and the term of degree two of the series fix the order of
the times and of the products; constant paths have holonomy one and points turning once round
each other have the sum of their generators as the term of degree one.
-/

namespace KZ.HolonomySanity

noncomputable section

open scoped ContDiff

/-- The integral of no function is one. -/
theorem iteratedIntegral_zero (f : Fin 0 → ℝ → ℂ) (a t : ℝ) : iteratedIntegral 0 f a t = 1 :=
  rfl

/-- The integral of one function is the ordinary integral. -/
theorem iteratedIntegral_one (f : ℝ → ℂ) (a t : ℝ) :
    iteratedIntegral 1 (fun _ => f) a t = ∫ s in a..t, f s := by
  simp [iteratedIntegral]

/-- The integral of a power of the parameter. -/
theorem integral_pow_ofReal (a b : ℝ) (k : ℕ) :
    ∫ s in a..b, (s : ℂ) ^ k = (((b ^ (k + 1) - a ^ (k + 1)) / (k + 1) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal, integral_pow]

/-- The second function is taken at the later time: `∫_{0<s<u<1} 1 · u = 1/3`. -/
theorem iteratedIntegral_one_id :
    iteratedIntegral 2 ![fun _ => 1, fun s => (s : ℂ)] 0 1 = 1 / 3 := by
  simp [iteratedIntegral, Fin.init, ← pow_two, integral_pow_ofReal]
  norm_num

/-- With the functions exchanged: `∫_{0<s<u<1} s · 1 = 1/6`. -/
theorem iteratedIntegral_id_one :
    iteratedIntegral 2 ![fun s => (s : ℂ), fun _ => 1] 0 1 = 1 / 6 := by
  have h : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, (s : ℂ)) = (t : ℂ) ^ 2 / 2 := fun t => by
    simpa [one_add_one_eq_two] using integral_pow_ofReal 0 t 1
  simp [iteratedIntegral, Fin.init, h, integral_pow_ofReal]
  norm_num

/-- Two functions with values `!![0, 1; 0, 0]` and `!![0, 0; 1, 0]`: the product follows the
times. -/
theorem seriesTerm_matrix :
    seriesTerm (fun b : Bool => if b then fun _ => 1 else fun s => (s : ℂ))
      (fun b : Bool => if b then !![0, 1; 0, 0] else !![0, 0; 1, 0]) 0 1 2 =
      (!![1 / 3, 0; 0, 1 / 6] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e : ∀ w : Fin 2 → Bool, (fun i => if w i then (fun _ : ℝ => (1 : ℂ)) else fun s => (s : ℂ)) =
      ![if w 0 then (fun _ : ℝ => (1 : ℂ)) else fun s => (s : ℂ),
        if w 1 then (fun _ : ℝ => (1 : ℂ)) else fun s => (s : ℂ)] := fun w => by
    funext i; fin_cases i <;> rfl
  rw [seriesTerm, ← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, if_true,
    Bool.false_eq_true, if_false, Fin.succ_zero_eq_one, iteratedIntegral_one_id,
    iteratedIntegral_id_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In the opposite algebra the sum has the later time on the left, the order of the solution of
`dI = ω I`. -/
theorem unop_seriesTerm_op {P : Type*} [Fintype P] {A : Type*} [Ring A] [Algebra ℂ A]
    (f : P → ℝ → ℂ) (T : P → A) (a t : ℝ) :
    (seriesTerm f (fun p => MulOpposite.op (T p)) a t 2).unop =
      ∑ w : Fin 2 → P, iteratedIntegral 2 (fun i => f (w i)) a t • (T (w 1) * T (w 0)) := by
  simp [seriesTerm]

/-- In the opposite algebra every term has the later times on the left, `ω(t_k) ⋯ ω(t_1)`. -/
theorem unop_seriesTerm_op_all {P : Type*} [Fintype P] {A : Type*} [Ring A] [Algebra ℂ A]
    (f : P → ℝ → ℂ) (T : P → A) (a t : ℝ) (k : ℕ) :
    (seriesTerm f (fun p => MulOpposite.op (T p)) a t k).unop =
      ∑ w : Fin k → P, iteratedIntegral k (fun i => f (w i)) a t •
        ((List.ofFn fun i => T (w i)).reverse).prod := by
  simp only [seriesTerm, Finset.unop_sum, MulOpposite.unop_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MulOpposite.unop_list_prod]
  congr 2
  rw [List.map_ofFn]
  rfl

/-- The recursion of the series: the latest factor multiplies from the right. -/
theorem seriesTerm_succ {P : Type*} [Fintype P] {A : Type*} [Ring A] [Algebra ℂ A]
    (f : P → ℝ → ℂ) (T : P → A) (a t : ℝ) (k : ℕ) :
    seriesTerm f T a t (k + 1) = ∑ p : P, ∑ w : Fin k → P,
      (∫ s in a..t, iteratedIntegral k (fun i => f (w i)) a s * f p s) •
        ((List.ofFn fun i => T (w i)).prod * T p) := by
  rw [seriesTerm, ← Equiv.sum_comp (Fin.snocEquiv fun _ => P), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
  have e1 : (Fin.snocEquiv fun _ => P) (p, w) = Fin.snoc w p := rfl
  rw [e1, List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp [iteratedIntegral, Fin.init_def]

/-- The series starts with one. -/
theorem component_zero_holonomySeries (n : ℕ) (c : ℝ → Fin n → ℂ) :
    GradedCompletion.component (ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingPart ℂ n) 0
      (holonomySeries n c) = 1 := by
  rw [GradedCompletion.component_apply]
  simp [holonomySeries, seriesTerm, iteratedIntegral]

/-- A constant path has holonomy one. -/
theorem holonomySeries_const (n : ℕ) (v : Fin n → ℂ) : holonomySeries n (fun _ => v) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rcases d with _ | k
  · rw [component_zero_holonomySeries, GradedCompletion.component_zero_one]
  · have h0 : pullbackCoeff n (fun _ => v) = fun _ _ => 0 := by
      funext p s; simp [pullbackCoeff]
    rw [GradedCompletion.component_one, GradedCompletion.component_apply]
    simp [holonomySeries, seriesTerm, iteratedIntegral, h0]

/-- Two points, the second turning once round the first. -/
abbrev circle (s : ℝ) : Fin 2 → ℂ :=
  ![0, Complex.exp (2 * Real.pi * Complex.I * s)]

/-- The coefficient along the circle is one. -/
theorem pullbackCoeff_circle (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) (s : ℝ) : pullbackCoeff 2 circle p s = 1 := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert h; fin_cases i <;> fin_cases j <;> simp
  have he : HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t))
      (Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I * 1)) s :=
    ((hasDerivAt_id s).ofReal_comp.const_mul _).cexp
  have hd : HasDerivAt circle
      ![0, Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I * 1)] s :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa [circle] using hasDerivAt_const s (0 : ℂ)
      · simpa [circle] using he
  rw [pullbackCoeff, hd.deriv]
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  simp [circle]
  field_simp [this, Complex.exp_ne_zero]
  simp

/-- The coefficient is the form `ω_ij` on the velocity, divided by `2πi`. -/
theorem pullbackCoeff_eq_oneForm (n : ℕ) (c : ℝ → Fin n → ℂ)
    (p : {p : Fin n × Fin n // p.1 < p.2}) (s : ℝ)
    (hs : c s ∈ KnizhnikZamolodchikov.configurationSpace n) :
    pullbackCoeff n c p s = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      KnizhnikZamolodchikov.oneForm p.1.1 p.1.2 p.2.ne ⟨c s, hs⟩ (deriv c s) := by
  simp [pullbackCoeff, KnizhnikZamolodchikov.oneForm, div_eq_inv_mul]

/-- One turn of two points has the generator as the term of degree one. -/
theorem component_one_circle :
    GradedCompletion.component (ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingPart ℂ 2) 1
      (holonomySeries 2 circle) = UniversalEnvelopingAlgebra.ι ℂ
        (ChordDiagram.DrinfeldKohnoLieAlgebra.gen ℂ (0 : Fin 2) 1 (by decide)) := by
  rw [GradedCompletion.component_apply]
  change PowerSeries.coeff 1 (PowerSeries.mk fun k =>
    seriesTerm (pullbackCoeff 2 circle) (pairGen 2) 0 1 k) = _
  rw [PowerSeries.coeff_mk, seriesTerm,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) ({p : Fin 2 × Fin 2 // p.1 < p.2})).symm]
  have hu : (Finset.univ : Finset ({p : Fin 2 × Fin 2 // p.1 < p.2})) = {⟨(0, 1), by decide⟩} := by decide
  rw [hu, Finset.sum_singleton]
  simp [iteratedIntegral, pullbackCoeff_circle, pairGen]

/-- Three points turning once about the middle of three on a line have the sum of the three
generators as the term of degree one. -/
theorem component_one_rigid_rotation :
    GradedCompletion.component (ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingPart ℂ 3) 1
      (holonomySeries 3 fun s => Complex.exp (2 * Real.pi * Complex.I * s) • ![-1, 0, 1]) =
      UniversalEnvelopingAlgebra.ι ℂ
          (ChordDiagram.DrinfeldKohnoLieAlgebra.gen ℂ (0 : Fin 3) 1 (by decide)) +
        UniversalEnvelopingAlgebra.ι ℂ
          (ChordDiagram.DrinfeldKohnoLieAlgebra.gen ℂ (0 : Fin 3) 2 (by decide)) +
        UniversalEnvelopingAlgebra.ι ℂ
          (ChordDiagram.DrinfeldKohnoLieAlgebra.gen ℂ (1 : Fin 3) 2 (by decide)) := by
  have hc : ∀ (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) (s : ℝ), pullbackCoeff 3
      (fun s => Complex.exp (2 * Real.pi * Complex.I * s) • ![-1, 0, 1]) p s = 1 := by
    intro p s
    have he : HasDerivAt
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t) • (![-1, 0, 1] : Fin 3 → ℂ))
        ((Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I * 1)) •
          (![-1, 0, 1] : Fin 3 → ℂ)) s :=
      (((hasDerivAt_id s).ofReal_comp.const_mul _).cexp).smul_const _
    have hp : (![-1, 0, 1] : Fin 3 → ℂ) p.1.1 - (![-1, 0, 1] : Fin 3 → ℂ) p.1.2 ≠ 0 := by
      obtain ⟨⟨i, j⟩, h⟩ := p
      fin_cases i <;> fin_cases j <;> (simp at h ⊢; try norm_num)
    rw [pullbackCoeff, he.deriv]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    field_simp [this, hp, Complex.exp_ne_zero]
  rw [GradedCompletion.component_apply]
  change PowerSeries.coeff 1 (PowerSeries.mk fun k => seriesTerm (pullbackCoeff 3 _)
    (pairGen 3) 0 1 k) = _
  rw [PowerSeries.coeff_mk, seriesTerm,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) ({p : Fin 3 × Fin 3 // p.1 < p.2})).symm]
  have hu : (Finset.univ : Finset ({p : Fin 3 × Fin 3 // p.1 < p.2})) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  rw [hu]
  simp only [iteratedIntegral, Equiv.funUnique_symm_apply, uniqueElim_const, hc]
  simp [pairGen, add_assoc]

/-- In the term of degree two of the series the generator of the earlier time stands on the
left. -/
theorem component_two_holonomySeries (n : ℕ) (c : ℝ → Fin n → ℂ) :
    GradedCompletion.component (ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingPart ℂ n) 2
        (holonomySeries n c) =
      ∑ p, ∑ q, (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, pullbackCoeff n c p s) *
        pullbackCoeff n c q t) •
        (UniversalEnvelopingAlgebra.ι ℂ
            (ChordDiagram.DrinfeldKohnoLieAlgebra.gen ℂ p.1.1 p.1.2 p.2.ne) *
          UniversalEnvelopingAlgebra.ι ℂ
            (ChordDiagram.DrinfeldKohnoLieAlgebra.gen ℂ q.1.1 q.1.2 q.2.ne)) := by
  rw [GradedCompletion.component_apply]
  change PowerSeries.coeff 2 (PowerSeries.mk fun k =>
    seriesTerm (pullbackCoeff n c) (pairGen n) 0 1 k) = _
  rw [PowerSeries.coeff_mk, seriesTerm, ← Equiv.sum_comp (finTwoArrowEquiv _).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp [iteratedIntegral, pairGen, Fin.init, List.ofFn_succ]

/-- Constant functions one have iterated integrals `t ^ k / k!`. -/
theorem iteratedIntegral_const_one (k : ℕ) (t : ℝ) :
    iteratedIntegral k (fun _ _ => 1) 0 t = (t : ℂ) ^ k / k.factorial := by
  induction k generalizing t with
  | zero => simp [iteratedIntegral]
  | succ k ih =>
    have e : Fin.init (fun (_ : Fin (k + 1)) (_ : ℝ) => (1 : ℂ)) = fun _ _ => 1 := rfl
    rw [iteratedIntegral, e]
    simp only [ih, mul_one, intervalIntegral.integral_div, integral_pow_ofReal]
    push_cast [Nat.factorial_succ]
    field_simp
    ring

open ChordDiagram DrinfeldKohnoLieAlgebra in
/-- One turn of two points has the exponential of the generator as its holonomy. -/
theorem component_circle (k : ℕ) :
    GradedCompletion.component (envelopingPart ℂ 2) k (holonomySeries 2 circle) =
      ((k.factorial : ℂ))⁻¹ • UniversalEnvelopingAlgebra.ι ℂ
        (gen ℂ (0 : Fin 2) 1 (by decide)) ^ k := by
  have hp : ∀ q : {p : Fin 2 × Fin 2 // p.1 < p.2}, q = ⟨(0, 1), by decide⟩ := by decide
  rw [GradedCompletion.component_apply]
  change PowerSeries.coeff k (PowerSeries.mk fun k =>
    seriesTerm (pullbackCoeff 2 circle) (pairGen 2) 0 1 k) = _
  have h1 : ∀ w : Fin k → {p : Fin 2 × Fin 2 // p.1 < p.2},
      w = fun _ => ⟨(0, 1), by decide⟩ := fun w => funext fun i => hp (w i)
  have hu : (Finset.univ : Finset (Fin k → {p : Fin 2 × Fin 2 // p.1 < p.2})) =
      {fun _ => ⟨(0, 1), by decide⟩} := Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ _, fun w _ => h1 w⟩
  have hf : pullbackCoeff 2 circle ⟨(0, 1), by decide⟩ = fun _ => 1 :=
    funext (pullbackCoeff_circle _)
  rw [PowerSeries.coeff_mk, seriesTerm, hu, Finset.sum_singleton]
  simp only [hf]
  rw [iteratedIntegral_const_one]
  simp [pairGen, List.ofFn_const]

/-- The holonomy of a product of loops is the product of the holonomies, the first loop on the
left. -/
theorem holonomySeries_trans {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ} (γ δ : Path x x)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) (hδ : IsPiecewiseSmooth (pathPoints δ) 0 1)
    (hγδ : IsPiecewiseSmooth (pathPoints (γ.trans δ)) 0 1) :
    holonomySeries n (pathPoints (γ.trans δ)) =
      holonomySeries n (pathPoints γ) * holonomySeries n (pathPoints δ) := by
  rw [holonomySeries_eq_envelopingHolonomy _ hγ, holonomySeries_eq_envelopingHolonomy _ hδ,
    holonomySeries_eq_envelopingHolonomy _ hγδ, ← map_mul]
  rfl

/-- A smooth map is piecewise smooth. -/
theorem isPiecewiseSmooth_of_contDiff {c : ℝ → ℂ} (h : ContDiff ℝ ∞ c) {a b : ℝ} (hab : a ≤ b) :
    IsPiecewiseSmooth c a b :=
  ⟨1, ![a, b], Fin.monotone_iff_le_succ.2 (by simp [Fin.forall_fin_one, hab]), rfl, rfl,
    fun _ => h.contDiffOn⟩

/-- A piecewise smooth map is continuous on the interval. -/
theorem continuousOn_of_isPiecewiseSmooth {c : ℝ → ℂ} {a b : ℝ} (h : IsPiecewiseSmooth c a b) :
    ContinuousOn c (Set.Icc a b) := by
  obtain ⟨N, τ, hτ, h0, h1, hc⟩ := h
  have key : ∀ j, ContinuousOn c (Set.Icc (τ 0) (τ j)) := by
    refine Fin.induction ?_ fun i hi => ?_
    · rw [Set.Icc_self]; exact continuousOn_singleton c (τ 0)
    · rw [← Set.Icc_union_Icc_eq_Icc (hτ (Fin.zero_le i.castSucc))
        (hτ (Fin.castSucc_le_succ i))]
      exact hi.union_of_isClosed (hc i).continuousOn isClosed_Icc isClosed_Icc
  exact h0 ▸ h1 ▸ key (Fin.last N)

/-- A jump is not allowed. -/
theorem not_isPiecewiseSmooth_step :
    ¬ IsPiecewiseSmooth (fun t : ℝ => if t < 1 / 2 then (0 : ℂ) else 1) 0 1 := by
  intro h
  have hc := continuousOn_of_isPiecewiseSmooth h (1 / 2) (by norm_num)
  have h2 : Filter.Tendsto (fun t : ℝ => if t < 1 / 2 then (0 : ℂ) else 1)
      (nhdsWithin (1 / 2) (Set.Ico 0 (1 / 2))) (nhds 0) :=
    tendsto_nhdsWithin_congr (fun t ht => (if_pos ht.2).symm) tendsto_const_nhds
  have h3 := hc.mono_left (nhdsWithin_mono _ (Set.Ico_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))))
  have : (nhdsWithin (1 / 2 : ℝ) (Set.Ico 0 (1 / 2))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico (by norm_num)]; norm_num)
  simpa using tendsto_nhds_unique h3 h2

/-- A corner is allowed. -/
theorem isPiecewiseSmooth_abs : IsPiecewiseSmooth (fun t : ℝ => |t - 1 / 2|) 0 1 := by
  refine ⟨2, ![0, 1 / 2, 1], Fin.monotone_iff_le_succ.2 ?_, rfl, rfl, ?_⟩
  · rw [Fin.forall_fin_two]; simp; norm_num
  rw [Fin.forall_fin_two]
  constructor
  · refine (contDiffOn_const.sub contDiffOn_id : ContDiffOn ℝ ∞ (fun t : ℝ => 1 / 2 - t) _).congr
      fun t ht => ?_
    have := ht.2
    simp at this
    rw [abs_of_nonpos (by linarith)]; ring
  · refine (contDiffOn_id.sub contDiffOn_const : ContDiffOn ℝ ∞ (fun t : ℝ => t - 1 / 2) _).congr
      fun t ht => ?_
    have := ht.1
    simp at this
    rw [abs_of_nonneg (by linarith)]; rfl

/-- A point where the second derivative blows up is not allowed, though the first derivative is
continuous there. -/
theorem not_isPiecewiseSmooth_rpow :
    ¬ IsPiecewiseSmooth (fun t : ℝ => t ^ (3 / 2 : ℝ)) 0 1 := by
  rintro ⟨N, τ, hτ, h0, h1, h⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin N, τ i.castSucc = 0 ∧ 0 < τ i.succ := by
    by_contra hne
    push Not at hne
    have hall : ∀ j, τ j = 0 := Fin.induction h0 fun i hi =>
      le_antisymm (hne i hi) (h0 ▸ hτ (Fin.zero_le _))
    exact one_ne_zero (h1.symm.trans (hall _))
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (τ i.succ)) := uniqueDiffOn_Icc hi'
  have hd := (hi ▸ h i).derivWithin hs (m := 1) (WithTop.coe_le_coe.2 le_top)
  have hmem : (0 : ℝ) ∈ Set.Icc 0 (τ i.succ) := ⟨le_rfl, hi'.le⟩
  have hg : DifferentiableWithinAt ℝ (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.Icc 0 (τ i.succ)) 0 := by
    have h2 : ContDiffOn ℝ 1 (fun t : ℝ => (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
        (Set.Icc 0 (τ i.succ)) := hd.congr fun t ht => by
      rw [(Real.hasDerivAt_rpow_const (x := t) (p := 3 / 2)
        (Or.inr (by norm_num))).hasDerivWithinAt.derivWithin (hs t ht)]
      norm_num
    have h3 := ((h2.differentiableOn one_ne_zero) 0 hmem).const_mul (2 / 3 : ℝ)
    refine h3.congr_of_eventuallyEq_of_mem (.of_forall fun t => ?_) hmem
    ring
  have hm := hg.hasDerivWithinAt.mul hg.hasDerivWithinAt
  have he : Set.EqOn (fun t : ℝ => t)
      (fun t : ℝ => t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) (Set.Icc 0 (τ i.succ)) := fun t ht => by
    dsimp only
    rw [← Real.rpow_add_of_nonneg ht.1 (by norm_num) (by norm_num)]
    norm_num
  have h01 := (hs 0 hmem).eq_deriv _ (hasDerivWithinAt_id 0 _) (hm.congr he (he hmem))
  norm_num [Real.zero_rpow] at h01

end

end KZ.HolonomySanity
