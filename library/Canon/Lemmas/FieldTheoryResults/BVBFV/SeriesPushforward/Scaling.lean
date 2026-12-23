/-
Scaled residual coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# Scaled residual coordinates

One component with one residual field has a coordinate `z` and its conjugate.  Multiplying `z` by
`a` and dividing the conjugate by `a` is a symplectic change of coordinates.  Its image has no
complement, so the frame has no lines.

## Main results

* `FieldTheoryResults.BVBFV.sqrt_berezinian_scaling`: the square root of its Berezinian.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-! ### Monomials -/

/-- A monomial in `ħ` determines its coefficient and its exponent. -/
theorem hbarMonomial_inj {z w : ℂ} {d d' : ℤ} (hz : z ≠ 0)
    (h : hbarMonomial z d = hbarMonomial w d') : z = w ∧ d = d' := by
  rw [hbarMonomial, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T] at h
  rcases AddMonoidAlgebra.single_inj.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h2, h1⟩
  · exact absurd h1 hz

/-- So does a constant function. -/
theorem eq_of_smul_one {H : GradedSpace.{0}} {z w : ℂ} {d d' : ℤ} (hz : z ≠ 0)
    (h : (PowerSeries.C (hbarMonomial z d) • one : List H.Point → StateRing) =
      PowerSeries.C (hbarMonomial w d') • one) : z = w ∧ d = d' := by
  refine hbarMonomial_inj hz (PowerSeries.C_injective ?_)
  simpa [one] using congrFun h []

/-- So does a function with a term of first order in the vertex variable. -/
theorem eq_of_smul_one_add {H : GradedSpace.{0}} {z w u v : ℂ} {d d' : ℤ} (hz : z ≠ 0)
    (h : (PowerSeries.C (hbarMonomial z d) •
        (1 + PowerSeries.X * PowerSeries.C (hbarMonomial u 0) : StateRing) • one :
          List H.Point → StateRing) =
      PowerSeries.C (hbarMonomial w d') •
        (1 + PowerSeries.X * PowerSeries.C (hbarMonomial v 0) : StateRing) • one) :
    (z = w ∧ d = d') ∧ u = v := by
  have hX : ∀ c : LaurentPolynomial ℂ, PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C c) = c :=
    fun c => (PowerSeries.coeff_succ_X_mul 0 _).trans (PowerSeries.coeff_zero_C _)
  have h0 := congrFun h []
  simp only [Pi.smul_apply, smul_eq_mul, one, List.length_nil, if_true, mul_one] at h0
  have h1 := congrArg (PowerSeries.coeff 0) h0
  have h2 := congrArg (PowerSeries.coeff 1) h0
  simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_zero_X_mul,
    if_true, add_zero, mul_one, one_ne_zero, if_false, zero_add, hX] at h1 h2
  refine ⟨hbarMonomial_inj hz h1, ?_⟩
  rw [← h1] at h2
  have h3 := mul_left_cancel₀ (fun h4 => hz (hbarMonomial_inj (d := d) (d' := d) hz
    (h4.trans (by simp [hbarMonomial] : _ = hbarMonomial 0 d))).1) h2
  by_cases hu : u = 0
  · by_contra huv
    exact huv (hbarMonomial_inj (fun hv => huv (hu.trans hv.symm)) h3.symm).1.symm
  · exact (hbarMonomial_inj hu h3).1

/-! ### Frames without lines -/

section NoLines

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ]
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {de : Fin 0 → ℤ}
  {e f : Fin 0 → Bool × ι × ρ → ℝ}

/-- When the image is everything, its orthogonal has the empty frame. -/
theorem isLagrangianFrame_noLines (h : Submodule.span ℝ (Set.range M) = ⊤) :
    IsLagrangianFrame n deg M ⊥ de e f := by
  refine ⟨?_, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_⟩
  · simp [Set.range_eq_empty]
  · simpa [Set.range_eq_empty] using h

/-- The constant one restricts to one. -/
theorem comap_frameMap_one {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × ρ → ℝ} :
    (frameMap n aPart deg deg' M de e).comap (one : _ → StateRing) = one := by
  rw [comap_frameMap _ _ _ one_mem]
  exact IntervalWitness.comap_one _

/-- Without lines the weight is one. -/
theorem mul_exponential_noLines {B : GradedSpace.{0}} {q : Matrix (Fin 0) (Fin 0) ℝ}
    (g : List (B.prod (lineSpace de)).Point → StateRing) :
    mul (exponential (quadraticExponent de q B) (quadraticExponent_nil de q B)) g = g := by
  rw [exponential_eq_exp, quadraticExponent_noLines, ← exponential_eq_exp rfl, exponential_zero,
    one_mul']

/-- Without lines the constant one has the expectation value one. -/
theorem isValueAtHbar_one {B : GradedSpace.{0}} {q : GL (Fin 0) ℝ} (l : List B.Point) :
    IsValueAtHbar (expectationValue de q B one l) (one l) := by
  rw [expectationValue_noLines]
  simpa [one] using isValueAtHbar_C (one (R := StateRing) l)

end NoLines

/-! ### Scaled coordinates -/

/-- The coordinate `z` is multiplied by `a` and its conjugate divided by it. -/
def scaling (a : ℝ) : Bool × Unit × Unit → Bool × Unit × Unit → ℝ :=
  fun x y => if x = y then (if x.1 then a else a⁻¹) else 0

variable {n : ℕ} {a : ℝ} (ha : a ≠ 0) (d : ℕ)

include ha in
theorem isSymplecticEmbedding_scaling :
    IsSymplecticEmbedding n (fun _ => d) (fun _ => d) (scaling a) := by
  refine ⟨fun x y h => if_neg fun e => h (by rw [e]), fun v w => ?_⟩
  simp [coordinatePairing, scaling, Finset.sum_apply]
  field_simp
  exact Or.inl trivial

include ha in
/-- Its rows span. -/
theorem span_scaling : Submodule.span ℝ (Set.range (scaling a)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × Unit)).span_eq, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  have h : Pi.basisFun ℝ (Bool × Unit × Unit) y = (if y.1 then a⁻¹ else a) • scaling a y := by
    funext z
    by_cases hz : y = z
    · subst hz
      simp only [scaling, if_true, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_eq_same]
      split <;> simp [ha]
    · simp [scaling, hz, Ne.symm hz]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

/-- The square root of its Berezinian. -/
theorem sqrt_berezinian_scaling {de : Fin 0 → ℤ} {e f : Fin 0 → Bool × Unit × Unit → ℝ} :
    Real.sqrt (frameBerezinian (fun _ => d) de (Equiv.sumEmpty (Bool × Unit × Unit) (Fin 0 ⊕ Fin 0))
      (scaling a) e f) = if Even d then |a|⁻¹ else |a| := by
  rw [frameBerezinian_diagonal (c := Sum.elim (fun x => if x.1 then a else a⁻¹) fun _ => 1)]
  · have h1 : Even ((1 : ℤ) - d) ↔ ¬ Even d := by
      rw [Int.even_sub, Int.even_coe_nat]; simp
    have h2 : Even ((d : ℤ) - 2) ↔ Even d := by
      rw [Int.even_sub, Int.even_coe_nat]; simp
    have h3 : ∀ b : ℝ, Real.sqrt (|b| / |b⁻¹|) = |b| := fun b => by
      rw [abs_inv, div_inv_eq_mul, Real.sqrt_mul_self (abs_nonneg b)]
    simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
      Finset.univ_unique, Finset.prod_singleton, Sum.elim_inl, frameDegree, coordinateDegree,
      if_true, Bool.false_eq_true, if_false, h1, h2, ← Int.not_even_iff_odd, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hd : Even d
    · simpa [hd] using h3 a⁻¹
    · simpa [hd] using h3 a
  · rintro (x | r | r)
    · simp [scaling]
    · exact r.elim0
    · exact r.elim0
  · rintro (x | r | r) (y | s | s) h
    all_goals first
      | exact r.elim0
      | exact s.elim0
      | exact if_neg fun e => h (congrArg Sum.inl e)

/-- The coordinates are matched with themselves. -/
theorem even_sumEmpty {de : Fin 0 → ℤ} (x : (Bool × Unit × Unit) ⊕ Fin 0 ⊕ Fin 0) :
    Even (coordinateDegree (fun _ => d)
      (Equiv.sumEmpty (Bool × Unit × Unit) (Fin 0 ⊕ Fin 0) x)) ↔
        Even (frameDegree (fun _ : Unit => d) de x) := by
  rcases x with x | r | r
  · rfl
  · exact r.elim0
  · exact r.elim0

end FieldTheoryResults.BVBFV
