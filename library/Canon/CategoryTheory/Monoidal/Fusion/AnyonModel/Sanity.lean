import Canon.CategoryTheory.Monoidal.Fusion.AnyonModel
import Canon.Lemmas.BraidRep.TwoPairs
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciRules

/-!
# Tests for anyonic computations

The general tests hold in every unitary modular category: the evolution is the braid group
action and is unitary, the vacuum probability is a probability, it does not change when the
states are rescaled, it is `1` when the measurement tests the final state itself, and over a
complete orthonormal family of measurements the probabilities add up to `1`.

The examples are computations with four anyons of a type `V` of Temperley–Lieb type (such as the
Fibonacci anyon `τ`, in any unitary modular category with the Fibonacci fusion rules and in the
Fibonacci category itself): two pairs are created from the vacuum, and the same pairs are
measured. Without braiding the pairs fuse back to the vacuum with probability `1`; after one
exchange of the inner members of the two pairs the probability is `1 / (2 cos(π/r))²`, which for
Fibonacci anyons is `1/φ² = (3 - √5)/2`.
-/

noncomputable section

namespace CategoryTheory.FusionAnyonModelSanity

universe v u

open MonoidalCategory TensorCat BraidRep DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]
  (P : AnyonicComputation C)

/-! ### The data -/

/-- The anyon type of a computation is not a zero object. -/
theorem anyon_not_isZero : ¬ Limits.IsZero P.anyon :=
  have := P.simple
  Simple.not_isZero P.anyon

/-- Schur's lemma for the anyon type of a computation: its endomorphisms are the scalars. -/
theorem finrank_end_anyon : Module.finrank ℂ (P.anyon ⟶ P.anyon) = 1 := by
  have := P.simple
  let := IsLocallyFinite.toAbelian ℂ C
  have := IsLocallyFinite.finite_hom (k := ℂ) P.anyon P.anyon
  exact finrank_endomorphism_simple_eq_one ℂ P.anyon

/-- A computation has a first anyon: the object `X^{⊗n}` of its states splits off one tensor
factor `X`. -/
theorem anyon_tensor_factor :
    Nonempty (tensorPow P.anyon P.count ≅ P.anyon ⊗ tensorPow P.anyon (P.count - 1)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero P.count_pos.ne'
  rw [hn]
  exact ⟨Iso.refl _⟩

/-- The states of a computation, the morphisms `𝟙 ⟶ X^{⊗n}`, form a finite-dimensional complex
vector space. -/
theorem finite_states : Module.Finite ℂ (𝟙_ C ⟶ tensorPow P.anyon P.count) :=
  IsLocallyFinite.finite_hom _ _

/-! ### The evolution -/

/-- The final state is the initial state followed by the automorphism of `X^{⊗n}` that the
braid group representation `BraidRep.rep` attaches to the braid. -/
theorem finalState_eq : P.finalState = P.init ≫ (rep P.anyon P.count P.braid).hom :=
  homRep_apply ℂ (𝟙_ C) P.anyon P.count P.braid P.init

/-- The trivial braid does not change the state. -/
theorem finalState_of_braid_eq_one (h : P.braid = 1) : P.finalState = P.init := by
  rw [AnyonicComputation.finalState, h, map_one, Module.End.one_apply]

/-- Braids compose: the final state for a product `b * c` is obtained from the final state for
`c` by the action of `b`. -/
theorem finalState_mul (b c : Braid.BraidGroup P.count) :
    ({ P with braid := b * c } : AnyonicComputation C).finalState =
      homRep ℂ (𝟙_ C) P.anyon P.count b
        ({ P with braid := c } : AnyonicComputation C).finalState := by
  simp only [AnyonicComputation.finalState, map_mul, Module.End.mul_apply]

/-- The evolution is unitary: the final state has the same squared norm as the initial state. -/
theorem finalState_comp_dagger_finalState :
    P.finalState ≫ dagger P.finalState = P.init ≫ dagger P.init :=
  homRep_comp_dagger_homRep (𝟙_ C) P.anyon P.count P.braid P.init P.init

/-- The evolution is unitary: it preserves the inner product of any two initial states. -/
theorem finalState_comp_dagger_finalState_of_eq (ψ : 𝟙_ C ⟶ tensorPow P.anyon P.count) :
    ({ P with init := ψ } : AnyonicComputation C).finalState ≫ dagger P.finalState =
      ψ ≫ dagger P.init :=
  homRep_comp_dagger_homRep (𝟙_ C) P.anyon P.count P.braid ψ P.init

/-! ### The probability -/

/-- The vacuum probability in terms of the squared norms of the initial state and of the
adjoint of the measurement. -/
theorem vacuumProbability_eq :
    P.vacuumProbability =
      Complex.normSq (endScalar ℂ (P.finalState ≫ dagger (dagger P.measure))) /
        (daggerNormSq P.init * daggerNormSq (dagger P.measure)) := by
  rw [AnyonicComputation.vacuumProbability, daggerNormSq, daggerNormSq, dagger_dagger]

/-- The squared norm of the final state is that of the initial state. -/
theorem daggerNormSq_finalState : daggerNormSq P.finalState = daggerNormSq P.init := by
  rw [daggerNormSq, finalState_comp_dagger_finalState, daggerNormSq]

/-- The vacuum probability is not negative. -/
theorem vacuumProbability_nonneg : 0 ≤ P.vacuumProbability := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [vacuumProbability_eq]
  by_cases h1 : P.init = 0
  · rw [h1, daggerNormSq_zero, zero_mul, div_zero]
  by_cases h2 : dagger P.measure = 0
  · rw [h2, daggerNormSq_zero, mul_zero, div_zero]
  exact div_nonneg (Complex.normSq_nonneg _) (daggerNormSq_mul_pos h1 h2).le

/-- The vacuum probability is at most `1`: the Cauchy–Schwarz inequality and the unitarity of
the evolution. -/
theorem vacuumProbability_le_one : P.vacuumProbability ≤ 1 := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [vacuumProbability_eq]
  by_cases h1 : P.init = 0
  · rw [h1, daggerNormSq_zero, zero_mul, div_zero]
    exact zero_le_one
  by_cases h2 : dagger P.measure = 0
  · rw [h2, daggerNormSq_zero, mul_zero, div_zero]
    exact zero_le_one
  rw [div_le_one (daggerNormSq_mul_pos h1 h2), ← daggerNormSq_finalState]
  exact normSq_endScalar_comp_dagger_le P.finalState (dagger P.measure)

/-- If the measurement tests the final state itself, `m = (U_β ψ)†`, and the initial state is
not zero, the vacuum probability is `1`. -/
theorem vacuumProbability_of_measure_eq_dagger_finalState (h0 : P.init ≠ 0)
    (hm : P.measure = dagger P.finalState) : P.vacuumProbability = 1 := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hN : daggerNormSq P.init ≠ 0 := fun h => h0 ((daggerNormSq_eq_zero_iff _).1 h)
  rw [vacuumProbability_eq, hm, dagger_dagger, dagger_dagger,
    comp_dagger_self_eq_daggerNormSq_smul, endScalar_smul_id ℂ (id_nonzero (𝟙_ C)),
    Complex.normSq_ofReal, daggerNormSq_finalState]
  exact div_self (mul_ne_zero hN hN)

/-- Without braiding, a non-zero state measured against itself gives the vacuum with
probability `1`. -/
theorem vacuumProbability_of_braid_eq_one (h0 : P.init ≠ 0) (hb : P.braid = 1)
    (hm : P.measure = dagger P.init) : P.vacuumProbability = 1 :=
  vacuumProbability_of_measure_eq_dagger_finalState P h0
    (by rw [hm, finalState_of_braid_eq_one P hb])

/-- For a zero initial state the value is `0`. -/
theorem vacuumProbability_of_init_eq_zero (h : P.init = 0) : P.vacuumProbability = 0 := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [vacuumProbability_eq, h, daggerNormSq_zero, zero_mul, div_zero]

/-- For a zero measurement the value is `0`. -/
theorem vacuumProbability_of_measure_eq_zero (h : P.measure = 0) : P.vacuumProbability = 0 := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [vacuumProbability_eq, h, map_zero, daggerNormSq_zero, mul_zero, div_zero]

/-- The vacuum probability vanishes exactly when the final state is orthogonal to the measured
outcome, `U_β ψ ≫ m = 0`. -/
theorem vacuumProbability_eq_zero_iff :
    P.vacuumProbability = 0 ↔ P.finalState ≫ P.measure = 0 := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C)
  constructor
  · intro h
    rw [vacuumProbability_eq, div_eq_zero_iff, Complex.normSq_eq_zero, dagger_dagger,
      endScalar_eq_zero_iff hA, mul_eq_zero, daggerNormSq_eq_zero_iff,
      daggerNormSq_eq_zero_iff, dagger_eq_zero_iff] at h
    rcases h with h | h | h
    · exact h
    · rw [finalState_eq, h, Limits.zero_comp, Limits.zero_comp]
    · rw [h, Limits.comp_zero]
  · intro h
    rw [AnyonicComputation.vacuumProbability, h, endScalar_zero, map_zero, zero_div]

/-- The vacuum probability of normalised states is the squared absolute value of the amplitude
`⟨m†, U_β ψ⟩`, the scalar of `U_β ψ ≫ m`. -/
theorem vacuumProbability_of_normalized (h1 : P.init ≫ dagger P.init = 𝟙 (𝟙_ C))
    (h2 : dagger P.measure ≫ P.measure = 𝟙 (𝟙_ C)) :
    P.vacuumProbability = Complex.normSq (endScalar ℂ (P.finalState ≫ P.measure)) := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [AnyonicComputation.vacuumProbability, h1, h2, endScalar_id ℂ (id_nonzero (𝟙_ C)),
    Complex.one_re, mul_one, div_one]

/-- The vacuum probability does not change when the initial state is multiplied by a non-zero
scalar. -/
theorem vacuumProbability_smul_init (c : ℂ) (hc : c ≠ 0) :
    ({ P with init := c • P.init } : AnyonicComputation C).vacuumProbability =
      P.vacuumProbability := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C)
  have hn : Complex.normSq c ≠ 0 := fun h => hc (Complex.normSq_eq_zero.1 h)
  simp only [AnyonicComputation.vacuumProbability, AnyonicComputation.finalState, map_smul,
    dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, endScalar_smul hA, map_mul]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, mul_assoc,
    mul_div_mul_left _ _ hn]

/-- The vacuum probability does not change when the measurement is multiplied by a non-zero
scalar. -/
theorem vacuumProbability_smul_measure (c : ℂ) (hc : c ≠ 0) :
    ({ P with measure := c • P.measure } : AnyonicComputation C).vacuumProbability =
      P.vacuumProbability := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C)
  have hn : Complex.normSq c ≠ 0 := fun h => hc (Complex.normSq_eq_zero.1 h)
  simp only [AnyonicComputation.vacuumProbability, AnyonicComputation.finalState,
    dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, endScalar_smul hA, map_mul]
  rw [Complex.mul_conj, Complex.re_ofReal_mul, mul_left_comm, mul_div_mul_left _ _ hn]

/-- The output is a probability distribution: over a complete orthonormal family of
measurements `m i` (the adjoints `(m i)†` are orthonormal states and every state `φ` is the sum
of its components `⟨(m i)†, φ⟩ (m i)†`), the probabilities of the outcomes of the computations
with the same non-zero initial state `ψ` and the same braid `b` add up to `1`. -/
theorem sum_vacuumProbability_eq_one {X : C} (hX : Simple X) {n : ℕ} (hn : 0 < n)
    (ψ : 𝟙_ C ⟶ tensorPow X n) (b : Braid.BraidGroup n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → (tensorPow X n ⟶ 𝟙_ C))
    (horth : ∀ i j, dagger (m i) ≫ m j = if i = j then 𝟙 (𝟙_ C) else 0)
    (hcomplete : ∀ φ : 𝟙_ C ⟶ tensorPow X n, φ = ∑ i, (φ ≫ m i) ≫ dagger (m i)) (h0 : ψ ≠ 0) :
    ∑ i, (⟨X, hX, n, hn, ψ, b, m i⟩ : AnyonicComputation C).vacuumProbability = 1 := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C)
  have hone : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  have hN : daggerNormSq ψ ≠ 0 := fun h => h0 ((daggerNormSq_eq_zero_iff _).1 h)
  -- the final state, the same for all the measurements
  set φ : 𝟙_ C ⟶ tensorPow X n := homRep ℂ (𝟙_ C) X n b ψ with hφ
  have hφN : daggerNormSq φ = daggerNormSq ψ := by
    rw [daggerNormSq, hφ, homRep_comp_dagger_homRep, daggerNormSq]
  -- each probability is the squared modulus of a component, divided by the squared norm
  have hterm : ∀ i, (⟨X, hX, n, hn, ψ, b, m i⟩ : AnyonicComputation C).vacuumProbability =
      Complex.normSq (endScalar ℂ (φ ≫ m i)) / daggerNormSq ψ := by
    intro i
    have h1 : (endScalar ℂ (dagger (m i) ≫ m i)).re = 1 := by
      rw [horth i i, if_pos rfl, endScalar_id ℂ hone, Complex.one_re]
    change Complex.normSq (endScalar ℂ (φ ≫ m i)) /
      ((endScalar ℂ (ψ ≫ dagger ψ)).re * (endScalar ℂ (dagger (m i) ≫ m i)).re) = _
    rw [h1, mul_one, daggerNormSq]
  -- Parseval: the squared norm of the final state is the sum of the squared moduli
  have hsum : φ ≫ dagger φ =
      ((∑ i, Complex.normSq (endScalar ℂ (φ ≫ m i)) : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
    rw [congrArg (· ≫ dagger φ) (hcomplete φ), Preadditive.sum_comp, Complex.ofReal_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : φ ≫ m i = endScalar ℂ (φ ≫ m i) • 𝟙 (𝟙_ C) := (endScalar_smul_id_eq hA _).symm
    rw [Category.assoc, ← dagger_comp]
    conv_lhs => rw [hc]
    rw [dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, Complex.mul_conj]
  have hNsum : daggerNormSq ψ = ∑ i, Complex.normSq (endScalar ℂ (φ ≫ m i)) := by
    rw [← hφN]
    exact daggerNormSq_eq_of_comp_dagger_self hsum
  simp only [hterm]
  rw [← Finset.sum_div, ← hNsum]
  exact div_self hN

end General

/-! ### Two pairs of anyons of Temperley–Lieb type -/

section TwoPairs

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]

/-- The computation with four anyons of a simple type `V` with an exact pairing with
itself, in which two pairs are created from the vacuum (a cup on the anyons `0, 1` and a cup on
the anyons `2, 3`), the anyons are moved along the braid `b`, and the measurement is the
adjoint of the initial state: it tests whether the same two pairs fuse back to the vacuum. -/
def twoPairs (V : C) (hV : Simple V) [ExactPairing V V] (b : Braid.BraidGroup 4) :
    AnyonicComputation C where
  anyon := V
  simple := hV
  count := 4
  count_pos := by norm_num
  init := twoCups V
  braid := b
  measure := dagger (twoCups V)

variable {r : ℕ} {V : C} {W : ℕ → C}

open SmallRank in
/-- Without braiding the two pairs fuse back to the vacuum with probability `1`. -/
theorem vacuumProbability_twoPairs_one (h : IsTLType r V W) (hr : 4 ≤ r) [ExactPairing V V] :
    (twoPairs V (h.simple_gen (by omega)) 1).vacuumProbability = 1 :=
  vacuumProbability_of_braid_eq_one _ (h.twoCups_ne_zero hr) rfl rfl

open SmallRank in
/-- **One exchange of the inner members of two pairs.** For anyons `V` of Temperley–Lieb type
at `r ≥ 4`, after the braid `σ 1`, which exchanges the anyons `1` and `2`, the two pairs fuse
back to the vacuum with probability `1 / (2 cos(π/r))²`, the inverse square of the quantum
dimension of `V`. -/
theorem vacuumProbability_twoPairs_σ_one (h : IsTLType r V W) (hr : 4 ≤ r) [ExactPairing V V] :
    (twoPairs V (h.simple_gen (by omega))
      (Braid.BraidGroup.σ (n := 4) (1 : Fin 3))).vacuumProbability =
        ((2 * Real.cos (Real.pi / r)) ^ 2)⁻¹ := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hone : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  have hN : daggerNormSq (twoCups V) ≠ 0 := fun h0 =>
    h.twoCups_ne_zero hr ((daggerNormSq_eq_zero_iff _).1 h0)
  have hd : (2 * Real.cos (Real.pi / r)) ^ 2 ≠ 0 :=
    (lt_trans zero_lt_one (Kauffman.one_lt_two_mul_cos_sq hr)).ne'
  have key := h.normSq_twoCups_rep_mul hr
  change Complex.normSq (endScalar ℂ (homRep ℂ (𝟙_ C) V 4
      (Braid.BraidGroup.σ (n := 4) (1 : Fin 3)) (twoCups V) ≫ dagger (twoCups V))) /
    ((endScalar ℂ (twoCups V ≫ dagger (twoCups V))).re *
      (endScalar ℂ (dagger (dagger (twoCups V)) ≫ dagger (twoCups V))).re) = _
  rw [homRep_apply, Category.assoc, dagger_dagger, ← daggerNormSq,
    div_eq_iff (mul_ne_zero hN hN), eq_inv_mul_iff_mul_eq₀ hd, mul_comm, key, pow_two]

/-- The squared quantum dimension of the Fibonacci anyon: `(2 cos(π/5))² = (3 + √5)/2`. -/
theorem two_mul_cos_pi_div_five_sq :
    (2 * Real.cos (Real.pi / (5 : ℕ))) ^ 2 = (3 + √5) / 2 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Nat.cast_ofNat, Real.cos_pi_div_five]
  nlinarith

/-- **Fibonacci anyons.** In a unitary modular category with the Fibonacci fusion rules, create
two pairs of anyons `τ` from the vacuum, exchange the inner members once and measure the same
pairs: they fuse back to the vacuum with probability `1/φ² = (3 - √5)/2`, for the golden ratio
`φ`. -/
theorem vacuumProbability_twoPairs_fibonacci {L : Fin 2 → C}
    (h : HasFusionRules ℂ FusionRules.fibonacci L) [ExactPairing (L 1) (L 1)] :
    (twoPairs (L 1) (h.simple 1)
      (Braid.BraidGroup.σ (n := 4) (1 : Fin 3))).vacuumProbability = (3 - √5) / 2 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have key := vacuumProbability_twoPairs_σ_one (SmallRank.isTLType_fibonacci h) (by norm_num)
  rw [two_mul_cos_pi_div_five_sq] at key
  rw [key, inv_eq_iff_eq_inv, ← one_div, eq_div_iff (by nlinarith [Real.sqrt_nonneg 5])]
  nlinarith

/-- The computation depends on the braid, not on a word for it: the two sides of the braid
relation give the same computation. -/
theorem twoPairs_braid_relation (hV : Simple V) [ExactPairing V V] :
    twoPairs V hV (Braid.BraidGroup.σ (n := 4) (0 : Fin 3) * Braid.BraidGroup.σ (1 : Fin 3) *
        Braid.BraidGroup.σ (0 : Fin 3)) =
      twoPairs V hV (Braid.BraidGroup.σ (n := 4) (1 : Fin 3) * Braid.BraidGroup.σ (0 : Fin 3) *
        Braid.BraidGroup.σ (1 : Fin 3)) :=
  congrArg (twoPairs V hV) (Braid.BraidGroup.σ_braid (n := 4) (i := 0) (j := 1) rfl)

end TwoPairs

/-! ### The Fibonacci category -/

section Fibonacci

open FSymbol.Fibonacci

/-- The complex Fibonacci category is a fusion category. -/
instance fibIsFusion : IsFusion ℂ (Fib complexDatum) :=
  Fib.isFusion complexDatum

/-- The complex Fibonacci category is a unitary modular category. -/
instance fibIsUnitaryModular : IsUnitaryModular (Fib complexDatum) :=
  Fib.isUnitaryModular

/-- The simple objects `1`, `τ` of the complex Fibonacci category realise the Fibonacci
fusion rules. -/
theorem fib_hasFusionRules :
    HasFusionRules ℂ FusionRules.fibonacci (Fib.obj complexDatum) :=
  Fib.hasFusionRules complexDatum

/-- A real example: in the complex Fibonacci category, a unitary modular category, there is a
computation with four anyons `τ` whose vacuum probability is `(3 - √5)/2`, strictly between `0`
and `1`. -/
theorem exists_vacuumProbability_fib :
    ∃ P : AnyonicComputation (Fib complexDatum), P.anyon = Fib.obj complexDatum 1 ∧
      P.count = 4 ∧ P.vacuumProbability = (3 - √5) / 2 ∧
        0 < P.vacuumProbability ∧ P.vacuumProbability < 1 := by
  obtain ⟨p⟩ := (SmallRank.isTLType_fibonacci fib_hasFusionRules).nonempty_exactPairing ℂ
    (by norm_num)
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := vacuumProbability_twoPairs_fibonacci fib_hasFusionRules
  refine ⟨_, rfl, rfl, h, ?_, ?_⟩
  · rw [h]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [h]
    nlinarith [Real.sqrt_nonneg 5]

/-- The braid matters: in the complex Fibonacci category the same two pairs, created and
measured without braiding, give the vacuum with probability `1`. -/
theorem exists_vacuumProbability_fib_one :
    ∃ P : AnyonicComputation (Fib complexDatum), P.anyon = Fib.obj complexDatum 1 ∧
      P.count = 4 ∧ P.braid = 1 ∧ P.vacuumProbability = 1 := by
  obtain ⟨p⟩ := (SmallRank.isTLType_fibonacci fib_hasFusionRules).nonempty_exactPairing ℂ
    (by norm_num)
  exact ⟨_, rfl, rfl, rfl,
    vacuumProbability_twoPairs_one (SmallRank.isTLType_fibonacci fib_hasFusionRules)
      (by norm_num)⟩

end Fibonacci

end CategoryTheory.FusionAnyonModelSanity
