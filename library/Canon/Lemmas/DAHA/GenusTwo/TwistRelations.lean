/-
The algebraic part of the mapping class group action on the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Parameters
import Canon.Lemmas.DAHA.GenusTwo.Generic
import Canon.Lemmas.DAHA.GenusTwo.HexagonTwist
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldBasis

/-!
# The twists satisfy the relations of the mapping class group

Over a field of characteristic zero with generic parameters there are a Macdonald eigenbasis and
twist automorphisms that satisfy the commutation, braid, chain and hyperelliptic relations; the
twist of `B₁₃` is the conjugate of that of `A₃` by the rotation.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] [CharZero K] {u w : Kˣ}

omit [CharZero K] in
/-- A rescaling factor of a triple does not vanish. -/
theorem labelFactor_prod_ne_zero (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (i j k : ℤ) :
    labelFactor u w i * labelFactor u w j * labelFactor u w k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (labelFactor_ne_zero h i) (labelFactor_ne_zero h j))
    (labelFactor_ne_zero h k)

/-- The Macdonald elements of admissible triples are linearly independent. -/
theorem linearIndependent_macdonaldElement (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    LinearIndependent K fun j : {j : Fin 3 → ℤ // IsAdmissible j} => macdonaldElement u w j := by
  choose a b c ha hb hc h₀ h₁ h₂ using fun j : {j : Fin 3 → ℤ // IsAdmissible j} =>
    exists_excess j.2
  let f : {j : Fin 3 → ℤ // IsAdmissible j} → ℕ × ℕ × ℕ := fun j =>
    ((a j).toNat, (b j).toNat, (c j).toNat)
  have hf : Function.Injective f := fun i j hij => by
    simp only [f, Prod.mk.injEq] at hij
    have := ha i; have := hb i; have := hc i; have := ha j; have := hb j; have := hc j
    have := h₀ i; have := h₁ i; have := h₂ i; have := h₀ j; have := h₁ j; have := h₂ j
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  have li := ((linearIndependent_eigenElement h).comp f hf).units_smul fun j => Units.mk0 _
    (labelFactor_prod_ne_zero h (b j + c j) (a j + c j) (a j + b j))
  convert li using 1
  funext j
  rw [macdonaldElement_eq u w (h₀ j) (h₁ j) (h₂ j)]
  simp [f, Units.smul_def, ha j, hb j, hc j]

/-- The Macdonald elements span the symmetric polynomials. -/
theorem span_macdonaldElement (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    Submodule.span K (Set.range (macdonaldElement u w)) = ⊤ := by
  refine eq_top_iff.mpr ((span_eigenElement h).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨a, b, c⟩, rfl⟩
  have he := macdonaldElement_eq u w (j := ![(b : ℤ) + c, a + c, a + b]) (a := a) (b := b) (c := c)
    rfl rfl rfl
  refine (Submodule.smul_mem_iff _
    (labelFactor_prod_ne_zero h ((b : ℤ) + c) (a + c) (a + b))).mp ?_
  rw [← he]
  exact Submodule.subset_span ⟨_, rfl⟩

omit [CharZero K] in
/-- The Macdonald elements are eigenvectors of the operators of the A loops. -/
theorem knotOperator_A_macdonaldElement (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    {j : Fin 3 → ℤ} (hj : IsAdmissible j) (k : Fin 3) :
    knotOperator u w (.A k) (macdonaldElement u w j) =
      ((u : K) ^ (2 * j k) * (w : K) ^ (2 : ℤ) + (u : K) ^ (-(2 * j k)) * (w : K) ^ (-2 : ℤ)) •
        (macdonaldElement u w j : RatFun K) := by
  obtain ⟨a, b, c, ha, hb, hc, h₀, h₁, h₂⟩ := exists_excess hj
  have hl : excessLabel k a b c = j k := by fin_cases k <;> simp [excessLabel, h₀, h₁, h₂]
  rw [macdonaldElement_eq u w h₀ h₁ h₂, Submodule.coe_smul, map_smul]
  rw [show (eigenElement u w a b c : RatFun K) = eigenVector u w a b c from rfl,
    knotOperator_A_eigenVector h k ha hb hc]
  rw [show ![b + c, a + c, a + b] k = j k from hl, smul_comm]
  congr 1
  simp only [eigenValue, zpow_mul, zpow_ofNat, zpow_neg, mul_inv]

/-- The Gaussian operator multiplies a Macdonald element by `u ^ (j²) w ^ (2 j)`. -/
theorem gaussianOperator_macdonaldElement (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    {j : Fin 3 → ℤ} (hj : IsAdmissible j) (k : Fin 3) :
    gaussianOperator h k (macdonaldElement u w j) =
      ((u : K) ^ (j k * j k) * (w : K) ^ (2 * j k)) • macdonaldElement u w j := by
  obtain ⟨a, b, c, ha, hb, hc, h₀, h₁, h₂⟩ := exists_excess hj
  have hl : excessLabel k a b c = j k := by fin_cases k <;> simp [excessLabel, h₀, h₁, h₂]
  rw [macdonaldElement_eq u w h₀ h₁ h₂, map_smul, gaussianOperator_apply, hl, smul_comm]
  simp [gaussianWeight, Units.val_zpow_eq_zpow_val]

/-- The twists satisfy the commutation and braid relations. -/
theorem loopTwist_commute_braid (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    (∀ i k : Fin 3, Commute (loopTwist h (.A i)) (loopTwist h (.A k)) ∧
      Commute (loopTwist h (.B i)) (loopTwist h (.B k))) ∧
    (∀ k : Fin 3, Commute (loopTwist h (.A k)) (loopTwist h (.B k))) ∧
    ∀ i k : Fin 3, i ≠ k →
      loopTwist h (.A i) * loopTwist h (.B k) * loopTwist h (.A i) =
        loopTwist h (.B k) * loopTwist h (.A i) * loopTwist h (.B k) := by
  have H := isHexagonTwist_loopTwist h
  refine ⟨fun i k => ⟨?_, ?_⟩, fun k => ?_, fun i k hik => ?_⟩
  · simpa only [hexLoop_hexIndex] using H.commute (hexAdjacent_hexIndex i k).1
  · simpa only [hexLoop_hexIndex] using H.commute (hexAdjacent_hexIndex i k).2.1
  · simpa only [hexLoop_hexIndex] using
      H.commute fun e => (hexAdjacent_hexIndex k k).2.2.1.mp e rfl
  · simpa only [hexLoop_hexIndex] using H.braid ((hexAdjacent_hexIndex i k).2.2.1.mpr hik.symm)

/-- The twists satisfy the hyperelliptic and chain relations, and the rotation carries the twist of
`A₃` to that of `B₁₃`. -/
theorem loopTwist_relations (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    (loopTwist h (.A 0) * loopTwist h (.B 2) * loopTwist h (.A 1) * loopTwist h (.B 0) *
      loopTwist h (.A 2)) ^ 6 = 1 ∧
    loopTwist h (.A 2) * loopTwist h (.B 0) * loopTwist h (.A 1) * loopTwist h (.B 2) *
      loopTwist h (.A 0) * (loopTwist h (.A 0) * loopTwist h (.B 2) * loopTwist h (.A 1) *
        loopTwist h (.B 0) * loopTwist h (.A 2)) = 1 ∧
    (loopTwist h (.A 0) * loopTwist h (.B 2) * loopTwist h (.A 1)) ^ 4 = loopTwist h (.A 2) ^ 2 ∧
    (loopTwist h (.A 0) * loopTwist h (.B 2) * loopTwist h (.A 1) * loopTwist h (.B 0) *
        loopTwist h (.A 2)) * loopTwist h (.A 2) =
      loopTwist h (.B 1) * (loopTwist h (.A 0) * loopTwist h (.B 2) * loopTwist h (.A 1) *
        loopTwist h (.B 0) * loopTwist h (.A 2)) := by
  have H := isHexagonTwist_loopTwist h
  exact ⟨H.rotation_pow_six, H.reversed_mul_rotation, H.chain_pow_four, H.rotation_conj 5⟩

/-- The bracket at `(-1, 2)` of the formal parameters does not vanish. -/
theorem qtBracket_parameters_neg_one_two :
    qtBracket ((qFourth ℚ : ParameterField ℚ) ^ 2) ((tFourth ℚ : ParameterField ℚ) ^ 2) (-1) 2 ≠
      0 := by
  intro hb
  have hq := (qFourth ℚ).ne_zero
  have ht := (tFourth ℚ).ne_zero
  simp only [qtBracket, zpow_neg_one, zpow_two] at hb
  have h2 : (tFourth ℚ : ParameterField ℚ) ^ 8 = (qFourth ℚ : ParameterField ℚ) ^ 4 := by
    field_simp at hb
    linear_combination hb
  simp only [qFourth, tFourth, parameter, Units.val_mk0, ← map_pow] at h2
  have := congrArg (MvPolynomial.eval fun _ : Fin 2 => (2 : ℚ))
    (IsFractionRing.injective _ (ParameterField ℚ) h2)
  norm_num at this

end GenusTwoDAHA
