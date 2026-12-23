/-
The Verlinde loop operators of modular data.
-/
import Canon.Lemmas.Links3.ModularData.GaloisAction
import Canon.Lemmas.ModularGroup.Presentation

/-!
# The Verlinde loop operators of modular data

Let `(N; S, T)` be modular data (`ModularSymbol`) and let `V` be the space with a basis `χ j` of
torus blocks, one for each label. The simple closed curves on the torus are the primitive classes
`a A + b B`. For a label `i` and such a class `C` there is an operator `φ i C` on `V`: the label
`i` is carried around `C`.

* `loopOperator`: the operator, as a matrix in the basis `χ`.
* `existsUnique_loopOperator`: the operators are determined by the value `S i j / S 0 j` of
  `φ i A` on `χ j` and by their behaviour under the two generators of the modular group.
* `loopOperator_mul`: for each class `C` they multiply by the fusion rules.
* `loopOperator_B`: the entries of `φ i B = S⁻¹ (φ i A) S` are the fusion numbers.
* `loopOperator_neg`: for the reversed class the dual label is carried around.
-/

open Matrix MatrixGroups Published3.ModularData

namespace ComplementaryLemmas.VerlindeLoop

section Conjugation

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Conjugation of matrices by an invertible matrix, as a ring automorphism. -/
noncomputable def conj : (Matrix L L ℂ)ˣ →* RingAut (Matrix L L ℂ) :=
  (MulSemiringAction.toRingAut (ConjAct (Matrix L L ℂ)ˣ) (Matrix L L ℂ)).comp
    ConjAct.toConjAct.toMonoidHom

/-- The value of the conjugation. -/
theorem conj_apply (u : (Matrix L L ℂ)ˣ) (X : Matrix L L ℂ) :
    conj u X = (u : Matrix L L ℂ) * X * ((u⁻¹ : (Matrix L L ℂ)ˣ) : Matrix L L ℂ) :=
  ConjAct.units_smul_def _ _

/-- Conjugations by proportional matrices agree. -/
theorem conj_eq_of_smul {u v : (Matrix L L ℂ)ˣ} {c : ℂ}
    (h : (u : Matrix L L ℂ) = c • (v : Matrix L L ℂ)) : conj u = conj v := by
  ext1 X
  have h1 : (u : Matrix L L ℂ) * X = conj v X * u := by
    rw [conj_apply, h, mul_smul_comm, mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc]
  rw [conj_apply, h1, mul_assoc, Units.mul_inv, mul_one]

end Conjugation

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L} (M : ModularSymbol Λ)

/-- The fourth power of the `S`-matrix is the identity. -/
theorem S_pow_four : M.S ^ 4 = 1 := by
  have h : M.S ^ 4 = M.S ^ 2 * M.S ^ 2 := by rw [← pow_add]
  rw [h, M.S_sq]
  ext i j
  rw [mul_apply, Finset.sum_eq_single (Λ.dual i)]
  · simp only [LabelSet.chargeConjugation, of_apply, Λ.dual_involutive i, if_true, one_mul,
      one_apply]
    exact if_congr (Λ.dual_involutive.injective.eq_iff) rfl rfl
  · intro k _ hk
    rw [LabelSet.chargeConjugation, of_apply, if_neg, zero_mul]
    rintro rfl
    exact hk (Λ.dual_involutive k).symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The `S`-matrix as an invertible matrix. -/
noncomputable def sUnit : (Matrix L L ℂ)ˣ where
  val := M.S
  inv := M.S ^ 3
  val_inv := by rw [← pow_succ', S_pow_four]
  inv_val := by rw [← pow_succ, S_pow_four]

/-- The `T`-matrix is the diagonal matrix of the twists. -/
theorem T_eq : M.T = diagonal M.twist :=
  M.isDiag_T.diagonal_diag.symm

/-- The `T`-matrix as an invertible matrix. -/
noncomputable def tUnit : (Matrix L L ℂ)ˣ where
  val := diagonal M.twist
  inv := diagonal fun i => (M.twist i)⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [ModularSymbol.twist, M.norm_T]; simp))
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [ModularSymbol.twist, M.norm_T]; simp))

/-- The square of the `S`-matrix, the charge conjugation, commutes with the twists. -/
theorem sUnit_sq_mul_tUnit : sUnit M ^ 2 * tUnit M = tUnit M * sUnit M ^ 2 := by
  apply Units.ext
  change M.S ^ 2 * diagonal M.twist = diagonal M.twist * M.S ^ 2
  rw [M.S_sq]
  ext i j
  rw [mul_diagonal, diagonal_mul, LabelSet.chargeConjugation, of_apply]
  split_ifs with h
  · rw [one_mul, mul_one, h]
    exact (M.T_dual j).symm
  · rw [zero_mul, mul_zero]

/-- The relation `(S T)³ = S²` of the modular group holds for the conjugations by `S` and `T`. -/
theorem conj_mul_pow_three : (conj (sUnit M) * conj (tUnit M)) ^ 3 = conj (sUnit M) ^ 2 := by
  rw [← map_mul, ← map_pow, ← map_pow]
  refine conj_eq_of_smul (c := (∑ i, M.T i i * M.sTilde i Λ.unit ^ 2) * M.S Λ.unit Λ.unit) ?_
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mul]
  change (M.S * diagonal M.twist) ^ 3 = _
  rw [← T_eq]
  exact M.modular_rel

/-- The relation `(S T)³ = S²` holds for the conjugations by the inverses of `S` and `T`. -/
theorem conj_inv_mul_pow_three :
    ((conj (sUnit M))⁻¹ * (conj (tUnit M))⁻¹) ^ 3 = ((conj (sUnit M))⁻¹) ^ 2 := by
  have h1 := conj_mul_pow_three M
  have h2 : conj (sUnit M) ^ 2 * conj (tUnit M) = conj (tUnit M) * conj (sUnit M) ^ 2 := by
    rw [← map_pow, ← map_mul, ← map_mul, sUnit_sq_mul_tUnit]
  set s := conj (sUnit M)
  set t := conj (tUnit M)
  have h3 : (t * s) ^ 3 = s ^ 2 := by
    calc (t * s) ^ 3 = t * (s * t) ^ 3 * t⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_cancel, mul_one]
      _ = s ^ 2 := by rw [h1, ← h2, mul_inv_cancel_right]
  rw [← _root_.mul_inv_rev, inv_pow, h3, inv_pow]

/-- The action of the modular group on the operators of the torus blocks: the generators
`S = !![0, -1; 1, 0]` and `T = !![1, 1; 0, 1]` act by conjugation with the inverses of the
`S`-matrix and of the `T`-matrix. -/
noncomputable def action : SL(2, ℤ) →* RingAut (Matrix L L ℂ) :=
  ModularGroup.lift (conj (sUnit M))⁻¹ (conj (tUnit M))⁻¹ (conj_inv_mul_pow_three M) (by
    rw [inv_pow, ← map_pow, show sUnit M ^ 4 = 1 from Units.ext (S_pow_four M), map_one, inv_one])

/-- The generator `S` acts by conjugation with the inverse of the `S`-matrix. -/
theorem action_S (X : Matrix L L ℂ) : action M ModularGroup.S X = M.S ^ 3 * X * M.S := by
  rw [action, ModularGroup.lift_S, ← map_inv, conj_apply, inv_inv]
  rfl

/-- The generator `T` acts by conjugation with the inverse of the `T`-matrix. -/
theorem action_T (X : Matrix L L ℂ) :
    action M ModularGroup.T X = diagonal (fun i => (M.twist i)⁻¹) * X * diagonal M.twist := by
  rw [action, ModularGroup.lift_T, ← map_inv, conj_apply, inv_inv]
  rfl

/-- The generator `T` fixes the diagonal matrices. -/
theorem action_T_diagonal (d : L → ℂ) : action M ModularGroup.T (diagonal d) = diagonal d := by
  rw [action_T, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  have h : M.twist i ≠ 0 := norm_ne_zero_iff.1 (by rw [ModularSymbol.twist, M.norm_T]; simp)
  field_simp

/-- The operator of the label `i` around the cycle `A`: the value on `χ j` is
`S i j / S 0 j` times `χ j`. -/
noncomputable def cycleA (i : L) : Matrix L L ℂ :=
  diagonal fun j => M.S i j / M.S Λ.unit j

/-- An element of the modular group that fixes the class `A` is a power of `T`. -/
theorem exists_eq_T_zpow {g : SL(2, ℤ)} (h0 : g 0 0 = 1) (h1 : g 1 0 = 0) :
    ∃ n : ℤ, g = ModularGroup.T ^ n := by
  refine ⟨g 0 1, Subtype.ext ?_⟩
  rw [ModularGroup.coe_T_zpow]
  have h2 : g 1 1 = 1 := by
    have := g.det_coe
    rw [det_fin_two, h0, h1, one_mul, mul_zero, sub_zero] at this
    exact this
  ext a b
  fin_cases a <;> fin_cases b
  · exact h0
  · rfl
  · exact h1
  · exact h2

/-- Two elements of the modular group with the same image of the class `A` carry the operators
around `A` to the same operators. -/
theorem action_cycleA_eq {g g' : SL(2, ℤ)} (h0 : g 0 0 = g' 0 0) (h1 : g 1 0 = g' 1 0) (i : L) :
    action M g (cycleA M i) = action M g' (cycleA M i) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, g'⁻¹ * g = ModularGroup.T ^ n := by
    have hd := g'.det_coe
    rw [det_fin_two] at hd
    refine exists_eq_T_zpow ?_ ?_
    · rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_inv,
        adjugate_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one]
      rw [h0, h1]
      linarith
    · rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_inv,
        adjugate_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one]
      rw [h0, h1]
      ring
  have hT : ∀ n : ℤ, action M (ModularGroup.T ^ n) (cycleA M i) = cycleA M i := by
    intro n
    have h : action M ModularGroup.T ∈ MulAction.stabilizer (RingAut (Matrix L L ℂ)) (cycleA M i) :=
      action_T_diagonal M _
    rw [map_zpow]
    exact zpow_mem h n
  rw [← mul_inv_cancel_left g' g, hn, map_mul]
  exact congrArg _ (hT n)

/-- The **Verlinde loop operator** `φ i C` of a label `i` and a primitive class `C = a A + b B` on
the torus: the image of the operator around `A` under an element of the modular group that carries
`A` to `C`. -/
noncomputable def loopOperator (i : L) (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) : Matrix L L ℂ :=
  action M (C.2.exists_SL2_col 0).choose (cycleA M i)

/-- The loop operator is the image of the operator around `A` under every element of the modular
group that carries `A` to the class. -/
theorem loopOperator_eq {g : SL(2, ℤ)} {C : {C : ℤ × ℤ // IsCoprime C.1 C.2}}
    (h0 : g 0 0 = C.1.1) (h1 : g 1 0 = C.1.2) (i : L) :
    loopOperator M i C = action M g (cycleA M i) :=
  have h := (C.2.exists_SL2_col 0).choose_spec
  action_cycleA_eq M (h.1.trans h0.symm) (h.2.trans h1.symm) i

/-- The modular group carries loop operators to loop operators. -/
theorem action_loopOperator (g : SL(2, ℤ)) {C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}}
    (h0 : C'.1.1 = g 0 0 * C.1.1 + g 0 1 * C.1.2) (h1 : C'.1.2 = g 1 0 * C.1.1 + g 1 1 * C.1.2)
    (i : L) : action M g (loopOperator M i C) = loopOperator M i C' := by
  obtain ⟨k, hk0, hk1⟩ := C.2.exists_SL2_col 0
  rw [loopOperator_eq M hk0 hk1, loopOperator_eq M (g := g * k), map_mul]
  · rfl
  · rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hk0, hk1, h0]
  · rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hk0, hk1, h1]

/-- The operator around the cycle `A` multiplies `χ j` by `S i j / S 0 j`. -/
theorem loopOperator_A (i : L) :
    loopOperator M i ⟨(1, 0), isCoprime_one_left⟩ = diagonal fun j => M.S i j / M.S Λ.unit j := by
  rw [loopOperator_eq M (g := 1) rfl rfl, map_one]
  rfl

/-- The cube of the `S`-matrix is its inverse. -/
theorem S_inv : M.S⁻¹ = M.S ^ 3 :=
  inv_eq_left_inv (by rw [← pow_succ, S_pow_four])

/-- The inverse of the `T`-matrix. -/
theorem T_inv : M.T⁻¹ = diagonal fun i => (M.twist i)⁻¹ :=
  inv_eq_left_inv (by rw [T_eq]; exact (tUnit M).inv_val)

/-- The operators around the classes `a A + b B` and `- b A + a B` are conjugate by the
`S`-matrix. -/
theorem loopOperator_S (i : L) (C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}) (h0 : C'.1.1 = -C.1.2)
    (h1 : C'.1.2 = C.1.1) : loopOperator M i C' = M.S⁻¹ * loopOperator M i C * M.S := by
  rw [S_inv, ← action_S, action_loopOperator M ModularGroup.S (C := C) (C' := C')]
  · rw [h0]; simp [ModularGroup.S]
  · rw [h1]; simp [ModularGroup.S]

/-- The operators around the classes `a A + b B` and `(a + b) A + b B` are conjugate by the
`T`-matrix. -/
theorem loopOperator_T (i : L) (C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2})
    (h0 : C'.1.1 = C.1.1 + C.1.2) (h1 : C'.1.2 = C.1.2) :
    loopOperator M i C' = M.T⁻¹ * loopOperator M i C * M.T := by
  rw [T_inv, T_eq, ← action_T, action_loopOperator M ModularGroup.T (C := C) (C' := C')]
  · rw [h0]; simp [ModularGroup.T]
  · rw [h1]; simp [ModularGroup.T]

/-- Operators that are conjugate under the generators of the modular group are conjugate under the
whole group. -/
theorem eq_action_of_conj (φ : {C : ℤ × ℤ // IsCoprime C.1 C.2} → Matrix L L ℂ)
    (hS : ∀ C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}, C'.1.1 = -C.1.2 → C'.1.2 = C.1.1 →
      φ C' = M.S⁻¹ * φ C * M.S)
    (hT : ∀ C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}, C'.1.1 = C.1.1 + C.1.2 → C'.1.2 = C.1.2 →
      φ C' = M.T⁻¹ * φ C * M.T) (g : SL(2, ℤ)) (C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2})
    (h0 : C'.1.1 = g 0 0 * C.1.1 + g 0 1 * C.1.2) (h1 : C'.1.2 = g 1 0 * C.1.1 + g 1 1 * C.1.2) :
    φ C' = action M g (φ C) := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing C C' with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [action_S, ← S_inv]
      exact hS C C' (by simpa [ModularGroup.S] using h0) (by simpa [ModularGroup.S] using h1)
    · rw [action_T, ← T_inv, ← T_eq]
      exact hT C C' (by simpa [ModularGroup.T] using h0) (by simpa [ModularGroup.T] using h1)
  | one =>
    rw [map_one]
    exact congrArg φ (Subtype.ext (Prod.ext (by simpa using h0) (by simpa using h1)))
  | mul x y _ _ hx hy =>
    have hC := IsCoprime.mulVecSL (v := ![C.1.1, C.1.2]) C.2 y
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at hC
    rw [hx ⟨(y 0 0 * C.1.1 + y 0 1 * C.1.2, y 1 0 * C.1.1 + y 1 1 * C.1.2), hC⟩ C',
      hy C _ rfl rfl, map_mul]
    · rfl
    · rw [h0, SpecialLinearGroup.coe_mul, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    · rw [h1, SpecialLinearGroup.coe_mul, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
  | inv x _ hx =>
    have hd := x.det_coe
    rw [det_fin_two] at hd
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two] at h0 h1
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h0 h1
    rw [hx C' C, map_inv, ← RingAut.mul_apply, inv_mul_cancel, RingAut.one_apply]
    · rw [h0, h1]
      linear_combination -C.1.1 * hd
    · rw [h0, h1]
      linear_combination -C.1.2 * hd

/-- **Existence and uniqueness of the Verlinde loop operators.** Exactly one family of operators,
for the labels and the primitive classes `a A + b B`, has the values `S i j / S 0 j` around the
cycle `A` and is conjugated by the `S`-matrix and the `T`-matrix when the class is moved by the
generators `(a, b) ↦ (-b, a)` and `(a, b) ↦ (a + b, b)` of the modular group. -/
theorem existsUnique_loopOperator :
    ∃! φ : L → {C : ℤ × ℤ // IsCoprime C.1 C.2} → Matrix L L ℂ,
      (∀ i, φ i ⟨(1, 0), isCoprime_one_left⟩ = diagonal fun j => M.S i j / M.S Λ.unit j) ∧
      (∀ i, ∀ C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}, C'.1.1 = -C.1.2 → C'.1.2 = C.1.1 →
        φ i C' = M.S⁻¹ * φ i C * M.S) ∧
      (∀ i, ∀ C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}, C'.1.1 = C.1.1 + C.1.2 →
        C'.1.2 = C.1.2 → φ i C' = M.T⁻¹ * φ i C * M.T) := by
  refine ⟨loopOperator M, ⟨loopOperator_A M, loopOperator_S M, loopOperator_T M⟩, ?_⟩
  rintro φ ⟨hA, hS, hT⟩
  funext i C
  obtain ⟨g, h0, h1⟩ := C.2.exists_SL2_col 0
  rw [eq_action_of_conj M (φ i) (hS i) (hT i) g ⟨(1, 0), isCoprime_one_left⟩ C (by simp [h0])
    (by simp [h1]), hA, loopOperator_eq M h0 h1]
  rfl

/-- The value of the operator around `A` is the character of the fusion ring. -/
theorem S_div_S (i j : L) :
    M.S i j / M.S Λ.unit j = fusionCharacter M.toModularFusionRule j i := by
  rw [S_eq_mul_sTilde M i j, S_eq_mul_sTilde M Λ.unit j, fusionCharacter,
    mul_div_mul_left _ _ (S_unit_unit_ne_zero M)]

/-- The operators around `A` multiply by the fusion rules. -/
theorem cycleA_mul (i j : L) : cycleA M i * cycleA M j = ∑ k, M.N i j k • cycleA M k := by
  have h : ∀ q : ℚ, ∀ d : L → ℂ, q • diagonal d = diagonal fun a => (q : ℂ) * d a := by
    intro q d
    rw [← diagonal_smul]
    exact congrArg diagonal (funext fun a => Rat.smul_def _ _)
  simp only [cycleA, diagonal_mul_diagonal, h]
  ext a b
  rw [Matrix.sum_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp only [diagonal_apply_eq, S_div_S]
    exact (sum_N_mul_fusionCharacter M.toModularFusionRule i j a).symm
  · simp only [diagonal_apply_ne _ hab, Finset.sum_const_zero]

/-- The **loop operators multiply by the fusion rules**: `φ i C φ j C = ∑ k, N i j k φ k C`. -/
theorem loopOperator_mul (i j : L) (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) :
    loopOperator M i C * loopOperator M j C = ∑ k, M.N i j k • loopOperator M k C := by
  rw [loopOperator, loopOperator, ← map_mul, cycleA_mul, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_rat_smul _ _ _

/-- The loop operators of the unit label are the identity. -/
theorem loopOperator_unit (C : {C : ℤ × ℤ // IsCoprime C.1 C.2}) :
    loopOperator M Λ.unit C = 1 := by
  have h : cycleA M Λ.unit = 1 := by
    rw [cycleA, ← diagonal_one]
    congr 1
    funext j
    exact div_self (S_unit_ne_zero M j)
  rw [loopOperator, h, map_one]

/-- The operator around `B` has the fusion numbers as entries: `φ i B (χ j) = ∑ k, N i j k χ k`. -/
theorem loopOperator_B (i : L) :
    loopOperator M i ⟨(0, 1), isCoprime_one_right⟩ = ((M.N i).map (↑))ᵀ := by
  rw [loopOperator_S M i ⟨(1, 0), isCoprime_one_left⟩ ⟨(0, 1), isCoprime_one_right⟩ neg_zero.symm
    rfl, loopOperator_A, S_inv, mul_assoc]
  have h1 := congrArg transpose (M.verlinde i)
  rw [transpose_mul, transpose_mul, diagonal_transpose, M.isSymm.eq] at h1
  have h2 : M.S = M.S Λ.unit Λ.unit • M.sTilde := by
    ext a b
    exact S_eq_mul_sTilde M a b
  have h3 : diagonal (fun j => M.S i j / M.S Λ.unit j) * M.S =
      M.S * ((M.N i).map ((↑) : ℚ → ℂ))ᵀ := by
    rw [h2, smul_mul_assoc, mul_smul_comm, h1, ← h2]
    congr 3
    funext j
    exact S_div_S M i j
  rw [h3, ← mul_assoc, ← pow_succ, S_pow_four, one_mul]

/-- The product of a label with the unit label. -/
theorem N_unit_right (i k : L) : M.N i Λ.unit k = if k = i then 1 else 0 := by
  have h := eq_zero_of_vecMul_sTilde M.toModularFusionRule
    (v := (fun k => (M.N i Λ.unit k : ℂ)) - Pi.single i 1) (by
      rw [sub_vecMul, single_one_vecMul]
      refine sub_eq_zero.2 (funext fun a => ?_)
      exact (sum_N_mul_sTilde M.toModularFusionRule i Λ.unit a).trans
        (sTilde_eq_mul_fusionCharacter M.toModularFusionRule i a).symm)
  have h1 := congrFun (sub_eq_zero.1 h) k
  split_ifs with hk
  · rw [hk, Pi.single_eq_same] at h1
    rw [hk]
    exact_mod_cast h1
  · rw [Pi.single_eq_of_ne hk] at h1
    exact_mod_cast h1

/-- The square of the `S`-matrix carries the operator of a label around `A` to that of the dual
label. -/
theorem S_sq_mul_cycleA_mul (i : L) : M.S ^ 2 * cycleA M i * M.S ^ 2 = cycleA M (Λ.dual i) := by
  have h : ∀ j, fusionCharacter M.toModularFusionRule (Λ.dual j) i =
      fusionCharacter M.toModularFusionRule j (Λ.dual i) := by
    intro j
    rw [fusionCharacter_dual, fusionCharacter, fusionCharacter, star_div₀, M.sTilde_dual,
      M.sTilde_dual]
  rw [M.S_sq]
  ext a b
  rw [mul_apply, Finset.sum_eq_single (Λ.dual b)]
  · rw [cycleA, mul_diagonal, LabelSet.chargeConjugation, of_apply, of_apply, if_pos rfl, mul_one,
      Λ.dual_involutive b, S_div_S, h, cycleA, diagonal_apply]
    split_ifs with hab
    · rw [one_mul, S_div_S, hab]
    · rw [zero_mul]
  · intro k _ hk
    rw [LabelSet.chargeConjugation, of_apply, if_neg hk, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Carrying a label around the reversed class is carrying the dual label around the class. -/
theorem loopOperator_neg (i : L) (C C' : {C : ℤ × ℤ // IsCoprime C.1 C.2}) (h : C'.1 = -C.1) :
    loopOperator M i C' = loopOperator M (Λ.dual i) C := by
  obtain ⟨g, h0, h1⟩ := C.2.exists_SL2_col 0
  have hS : action M (ModularGroup.S ^ 2) (cycleA M i) = cycleA M (Λ.dual i) := by
    rw [map_pow, pow_two, RingAut.mul_apply, action_S, action_S, ← S_sq_mul_cycleA_mul]
    have h4 : M.S ^ 3 * M.S ^ 3 = M.S ^ 2 := by
      rw [← pow_add, show 3 + 3 = 4 + 2 from rfl, pow_add, S_pow_four, one_mul]
    rw [← mul_assoc, ← mul_assoc, h4, mul_assoc _ M.S, ← pow_two]
  rw [loopOperator_eq M h0 h1, ← hS, ← RingAut.mul_apply, ← map_mul,
    loopOperator_eq M (g := g * ModularGroup.S ^ 2)]
  · have h2 : (ModularGroup.S ^ 2 : SL(2, ℤ)) = -1 := by decide
    rw [h2, mul_neg_one, SpecialLinearGroup.coe_neg, Matrix.neg_apply, h0, h, Prod.fst_neg]
  · have h2 : (ModularGroup.S ^ 2 : SL(2, ℤ)) = -1 := by decide
    rw [h2, mul_neg_one, SpecialLinearGroup.coe_neg, Matrix.neg_apply, h1, h, Prod.snd_neg]

end ComplementaryLemmas.VerlindeLoop
