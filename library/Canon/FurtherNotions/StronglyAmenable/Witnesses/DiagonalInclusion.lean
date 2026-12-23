import Canon.FurtherNotions.StronglyAmenable.Witnesses.WordCommutant
import Canon.Subfactor.Witnesses.DiagonalHyperfinite
import Canon.Subfactor.Witnesses.TwistedModel

/-!
# The diagonal inclusion of a factor given by a family of unitaries

Let `M₀` be a factor of type II₁ on `H` and `U p`, `p : Fin n`, unitaries that normalise it. On the
sum of `n` copies of `H`, embedded by isometries `v p`, let `N` be the diagonal copy of `M₀` and `M`
the `n × n` matrices over `M₀` in the coordinates `v p ∘ U p`: the operators whose entries in the
coordinates `v p` are `U p * x p q * star (U q)` with `x p q` in `M₀`. Then `N ⊆ M` has index `n²`,
and its Jones tower is the tower of words `ComparisonTheorems.StronglyAmenable.DiagonalTower.wordLevel`.

## Main results

* `ComparisonTheorems.StronglyAmenable.DiagonalTower.jonesIndex_diagonal_matrices_turn`
* `ComparisonTheorems.StronglyAmenable.DiagonalTower.isJonesTower_wordLevel`
-/

open scoped ENNReal TensorProduct
open TensorTower MatrixAmplification Subfactor ContinuousLinearMap

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {n : ℕ}
  {v : Fin n → H →L[ℂ] K} {U : Fin n → H →L[ℂ] H} {M₀ P : VonNeumannAlgebra H}

/-! ### The coordinates turned by unitaries -/

/-- The isometry family `v` with the operator `U p` before the isometry `v p`. -/
noncomputable def turn (v : Fin n → H →L[ℂ] K) (U : Fin n → H →L[ℂ] H) (p : Fin n) : H →L[ℂ] K :=
  v p ∘L U p

/-- The adjoint of a turned isometry. -/
theorem adjoint_turn (p : Fin n) :
    ContinuousLinearMap.adjoint (turn v U p) = star (U p) ∘L ContinuousLinearMap.adjoint (v p) := by
  unfold turn
  rw [adjoint_comp, star_eq_adjoint]

/-- The entries in the turned coordinates. -/
theorem entry_turn (p q : Fin n) (T : K →L[ℂ] K) :
    entry (turn v U) p q T = star (U p) * entry v p q T * U q := by
  ext ξ
  rw [entry_apply, adjoint_turn]
  rfl

/-- The entries in the original coordinates. -/
theorem entry_eq_mul_entry_turn (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H)) (p q : Fin n)
    (T : K →L[ℂ] K) : entry v p q T = U p * entry (turn v U) p q T * star (U q) := by
  rw [entry_turn, mul_assoc, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (hU q), mul_one,
    ← mul_assoc, Unitary.mul_star_self_of_mem (hU p), one_mul]

/-- Turning an isometry family by unitaries gives an isometry family. -/
theorem isIsometryFamily_turn (hv : IsIsometryFamily v) (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H)) :
    IsIsometryFamily (turn v U) := by
  constructor
  · intro i j
    ext ξ
    rw [adjoint_turn]
    change star (U i) (ContinuousLinearMap.adjoint (v i) (v j (U j ξ))) = _
    rw [hv.adjoint_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      exact congrArg (fun A : H →L[ℂ] H => A ξ) (Unitary.star_mul_self_of_mem (hU i))
    · rw [if_neg hij, if_neg hij, map_zero, zero_apply]
  · ext η
    rw [sum_apply, one_apply_eq_self, ← hv.sum_apply η]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjoint_turn, hv.sum_apply η]
    change v i (U i (star (U i) (ContinuousLinearMap.adjoint (v i) η))) = _
    exact congrArg (fun A : H →L[ℂ] H => v i (A (ContinuousLinearMap.adjoint (v i) η)))
      (Unitary.mul_star_self_of_mem (hU i))

/-- The diagonal copy of `M₀` lies in the matrices over `M₀` in the coordinates turned by unitaries
that normalise `M₀`. -/
theorem diagonal_le_matrices_turn [NeZero n] (hv : IsIsometryFamily v)
    (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H)) (hUM' : ∀ p, ∀ x ∈ M₀, star (U p) * x * U p ∈ M₀) :
    diagonal v M₀ ≤ matrices (turn v U) M₀ := by
  intro T hT
  obtain ⟨x, hx, rfl⟩ := (mem_diagonal_iff hv).1 hT
  rw [mem_matrices_iff (isIsometryFamily_turn hv hU)]
  intro i j
  rw [entry_turn, entry_diag hv]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact hUM' i x hx
  · rw [if_neg hij, mul_zero, zero_mul]
    exact zero_mem _

/-- The matrices over `M₀` in the coordinates turned by unitaries of `P` are matrices over `P` in
the original coordinates. -/
theorem matrices_turn_le (hv : IsIsometryFamily v) (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H))
    (hM₀P : M₀ ≤ P) (hUP : ∀ p, U p ∈ P) : matrices (turn v U) M₀ ≤ matrices v P := by
  intro T hT
  rw [mem_matrices_iff hv]
  intro i j
  rw [entry_eq_mul_entry_turn hU]
  exact mul_mem (mul_mem (hUP i) (hM₀P ((mem_matrices_iff (isIsometryFamily_turn hv hU)).1 hT i j)))
    (star_mem (hUP j))

/-- The action of a matrix unit of the turned family on the range of `v k`. -/
theorem unit_turn_apply (hv : IsIsometryFamily v) (i j k : Fin n) (ξ : H) :
    unit (turn v U) i j (v k ξ) = if j = k then v i (U i (star (U j) ξ)) else 0 := by
  change turn v U i (ContinuousLinearMap.adjoint (turn v U j) (v k ξ)) = _
  rw [adjoint_turn]
  change v i (U i (star (U j) (ContinuousLinearMap.adjoint (v j) (v k ξ)))) = _
  rw [hv.adjoint_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]
  · rw [if_neg hjk, if_neg hjk, map_zero, map_zero, map_zero]

/-- The matrix units of the turned family are a dual basis of the matrices over `M₀` in the turned
coordinates as a left module over the diagonal copy of `M₀`. -/
theorem isDualBasis_turn [NeZero n] (hv : IsIsometryFamily v)
    (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H)) (hUM : ∀ p, ∀ x ∈ M₀, U p * x * star (U p) ∈ M₀) {m : ℕ}
    (φ : Fin m ≃ Fin n × Fin n) :
    VonNeumannAlgebra.IsDualBasis (diagonal v M₀) (matrices (turn v U) M₀)
      (fun k => unit (turn v U) (φ k).1 (φ k).2)
      (fun k T => diag v (entry v (φ k).1 (φ k).2 T * (U (φ k).2 * star (U (φ k).1)))) := by
  have hv' := isIsometryFamily_turn hv hU
  refine ⟨fun k => unit_mem_matrices hv' M₀ _ _, fun k T hT => (mem_diagonal_iff hv).2 ⟨_, ?_, rfl⟩,
    fun k S _ T _ => ?_, fun k a ha T _ => ?_, fun T _ => ?_⟩
  · rw [entry_eq_mul_entry_turn hU, mul_assoc _ (star (U (φ k).2)), ← mul_assoc (star (U (φ k).2)),
      Unitary.star_mul_self_of_mem (hU _), one_mul]
    exact hUM _ _ ((mem_matrices_iff hv').1 hT _ _)
  · dsimp only
    rw [entry_add, add_mul, diag_add hv]
  · obtain ⟨x, -, rfl⟩ := (mem_diagonal_iff hv).1 ha
    dsimp only
    rw [entry_diag_mul hv, diag_mul hv, mul_assoc]
  · rw [φ.sum_comp (fun p : Fin n × Fin n => diag v (entry v p.1 p.2 T * (U p.2 * star (U p.1))) *
      unit (turn v U) p.1 p.2), Fintype.sum_prod_type]
    refine hv.ext fun l ξ => ?_
    rw [hv.apply_eq_sum_entry T l ξ, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_apply, Finset.sum_eq_single l]
    · rw [mul_apply_eq_comp, unit_turn_apply hv, if_pos rfl, diag_apply hv]
      have h : entry v i l T * (U l * star (U i)) * (U i * star (U l)) = entry v i l T := by
        rw [mul_assoc, mul_assoc (U l), ← mul_assoc (star (U i)),
          Unitary.star_mul_self_of_mem (hU i), one_mul, Unitary.mul_star_self_of_mem (hU l),
          mul_one]
      exact congrArg (fun A : H →L[ℂ] H => v i (A ξ)) h
    · intro j _ hjl
      rw [mul_apply_eq_comp, unit_turn_apply hv, if_neg hjl, map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h

/-- **The index of a diagonal inclusion.** For an algebra `M₀` with a trace and unitaries `U p` that
normalise it, the index of the diagonal copy of `M₀` in the `n × n` matrices over `M₀` in the
coordinates turned by the `U p` is `n²`. -/
theorem jonesIndex_diagonal_matrices_turn [NeZero n] (hv : IsIsometryFamily v)
    (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H)) (hUM : ∀ p, ∀ x ∈ M₀, U p * x * star (U p) ∈ M₀)
    (hUM' : ∀ p, ∀ x ∈ M₀, star (U p) * x * U p ∈ M₀) (hτ : ∃ τ, M₀.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex (diagonal v M₀) (matrices (turn v U) M₀) = (n : ℝ≥0∞) ^ 2 := by
  obtain ⟨τ, hτ⟩ := hτ
  have h := VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis (diagonal_le_matrices_turn hv hU hUM')
    ⟨_, isTrace_diagonal hv 0 hτ⟩
    (isDualBasis_turn hv hU hUM (Fintype.equivFin (Fin n × Fin n)).symm) ((n : ℝ) ^ 2) ?_
  · rw [h, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro τ' hτ'
    have key : ∀ i j : Fin n,
        diag v (entry v i j (unit (turn v U) i j) * (U j * star (U i))) = 1 := by
      intro i j
      have h1 : entry v i j (unit (turn v U) i j) = U i * star (U j) := by
        ext ξ
        rw [entry_apply, unit_turn_apply hv, if_pos rfl, hv.adjoint_apply, if_pos rfl]
        rfl
      rw [h1, mul_assoc, ← mul_assoc (star (U j)), Unitary.star_mul_self_of_mem (hU j), one_mul,
        Unitary.mul_star_self_of_mem (hU i), diag_one hv]
    simp_rw [key, hτ'.map_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring

/-! ### The first two levels of the tower of words -/

section Levels

variable {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] {A : StarSubalgebra ℂ C}
  {W : Fin n → unitary C} [NeZero n]

/-- The level `1` of the tower of words consists of the combinations of the matrix units of the site
`0` with coefficients `W p * b p q * star (W q)`, where the `b p q` lie in `A`. -/
theorem mem_wordLevel_one_iff {y : TensorTower n ⊗[ℂ] C} :
    y ∈ wordLevel A W 1 ↔ ∃ b : Fin n × Fin n → C, (∀ p, b p ∈ A) ∧
      y = ∑ p, siteUnit 0 p.1 p.2 ⊗ₜ[ℂ] ((W p.1 : C) * b p * star (W p.2 : C)) := by
  have h1 : ∀ s t : ℕ → Fin n, seqUnit 1 s t = siteUnit 0 (s 0) (t 0) := fun s t => by
    rw [seqUnit_succ, seqUnit_zero, one_mul]
  have h2 : ∀ s : ℕ → Fin n, wordElem W 1 s = (W (s 0) : C) := fun s => one_mul (W (s 0) : C)
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, t, a, ha, rfl⟩ := hy
      refine ⟨Pi.single (s 0, t 0) a, fun p => ?_, ?_⟩
      · by_cases hp : p = (s 0, t 0)
        · rw [hp, Pi.single_eq_same]
          exact ha
        · rw [Pi.single_eq_of_ne hp]
          exact zero_mem A
      · rw [Finset.sum_eq_single (s 0, t 0), Pi.single_eq_same, h1, h2, h2]
        · intro p _ hp
          rw [Pi.single_eq_of_ne hp, mul_zero, zero_mul, TensorProduct.tmul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    | zero => exact ⟨0, fun _ => zero_mem A, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      refine ⟨a + b, fun p => add_mem (ha p) (hb p), ?_⟩
      simp only [Pi.add_apply, mul_add, add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib]
    | smul c x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨c • a, fun p => A.smul_mem (ha p) c, ?_⟩
      simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul,
        Finset.smul_sum]
  · rintro ⟨b, hb, rfl⟩
    refine sum_mem fun p _ => Submodule.subset_span ⟨fun _ => p.1, fun _ => p.2, b p, hb p, ?_⟩
    rw [h1, h2, h2]

end Levels

/-! ### The matrices over `P` as a tensor product -/

/-- The coefficient of an operator at a matrix unit is the diagonal operator of its entry. -/
theorem coeff_unit_eq_diag_entry (p q : Fin n) (T : K →L[ℂ] K) :
    coeff (unit v) p q T = diag v (entry v p q T) := rfl

/-- The elements of the diagonal copy of `P`, the coefficients of the matrices over `P`. -/
abbrev Coeff (v : Fin n → H →L[ℂ] K) (P : VonNeumannAlgebra H) : Type _ :=
  (unitsCommutant (matrices v P) (unit v)).toStarSubalgebra

/-- The elements of the diagonal copy of `M₀`, inside the coefficients of the matrices over `P`. -/
noncomputable def smallCoeff (v : Fin n → H →L[ℂ] K) (P M₀ : VonNeumannAlgebra H) :
    StarSubalgebra ℂ (Coeff v P) :=
  TwistedTower.coeffAlg (unitsCommutant (matrices v P) (unit v)) (diagonal v M₀)

section Identification

variable [NeZero n] {W : Fin n → unitary (Coeff v P)} {τ : (K →L[ℂ] K) → ℂ}

/-- The elements of the diagonal copy of `M₀` are the diagonal operators with entry in `M₀`. -/
theorem mem_smallCoeff_iff (hv : IsIsometryFamily v) {x : Coeff v P} :
    x ∈ smallCoeff v P M₀ ↔ ∃ a ∈ M₀, (x : K →L[ℂ] K) = diag v a := mem_diagonal_iff hv

/-- The map `x ↦ ∑ p q, E_{pq} ⊗ x_{pq}` on the matrices over `P` carries the matrices over `M₀` in
the turned coordinates onto the level `1` of the tower of words. -/
theorem unitsHom_mem_wordLevel_one_iff (hv : IsIsometryFamily v)
    (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H)) (hW : ∀ p, ((W p : Coeff v P) : K →L[ℂ] K) = diag v (U p))
    (hM₀P : M₀ ≤ P) (hτ : (unitsCommutant (matrices v P) (unit v)).IsTrace τ)
    (x : (matrices v P).toStarSubalgebra) :
    JonesAmplification.unitsHom (isMatrixUnits_unit hv) (unit_mem_matrices hv P) x ∈
        wordLevel (smallCoeff v P M₀) W 1 ↔
      (x : K →L[ℂ] K) ∈ matrices (turn v U) M₀ := by
  rw [mem_wordLevel_one_iff, mem_matrices_iff (isIsometryFamily_turn hv hU),
    JonesAmplification.unitsHom_eq_sum_prod]
  constructor
  · rintro ⟨b, hb, hy⟩ i j
    obtain ⟨a, ha, hba⟩ := (mem_smallCoeff_iff hv).1 (hb (i, j))
    have h1 := JonesAmplification.eq_zero_of_sum_siteUnit_tmul_eq_zero hτ (fun p =>
      JonesAmplification.coeffElem (isMatrixUnits_unit hv) (unit_mem_matrices hv P) p.1 p.2 x -
        (W p.1 : Coeff v P) * b p * star (W p.2 : Coeff v P)) (by
      simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hy) (i, j)
    have h2 : diag v (entry v i j (x : K →L[ℂ] K)) = diag v (U i * a * star (U j)) := by
      have h3 := congrArg Subtype.val (sub_eq_zero.1 h1)
      rw [← diag_mul hv, ← diag_mul hv, ← star_diag, ← hba, ← hW, ← hW]
      exact h3
    rw [entry_turn, diag_injective hv h2, mul_assoc, mul_assoc (U i * a),
      Unitary.star_mul_self_of_mem (hU j), mul_one, ← mul_assoc,
      Unitary.star_mul_self_of_mem (hU i), one_mul]
    exact ha
  · intro h
    refine ⟨fun p => ⟨diag v (entry (turn v U) p.1 p.2 (x : K →L[ℂ] K)),
      (mem_diagonal_iff hv).2 ⟨_, hM₀P (h p.1 p.2), rfl⟩⟩,
      fun p => (mem_smallCoeff_iff hv).2 ⟨_, h p.1 p.2, rfl⟩, ?_⟩
    refine Finset.sum_congr rfl fun p _ => congrArg _ (Subtype.ext ?_)
    change diag v (entry v p.1 p.2 (x : K →L[ℂ] K)) = (W p.1 : Coeff v P) *
      diag v (entry (turn v U) p.1 p.2 (x : K →L[ℂ] K)) * star ((W p.2 : Coeff v P) : K →L[ℂ] K)
    rw [hW, hW, star_diag, diag_mul hv, diag_mul hv, ← entry_eq_mul_entry_turn hU]

/-- The map `x ↦ ∑ p q, E_{pq} ⊗ x_{pq}` on the matrices over `P` carries the diagonal copy of `M₀`
onto the level `0` of the tower of words. -/
theorem unitsHom_mem_wordLevel_zero_iff (hv : IsIsometryFamily v) (hM₀P : M₀ ≤ P)
    (hτ : (unitsCommutant (matrices v P) (unit v)).IsTrace τ)
    (x : (matrices v P).toStarSubalgebra) :
    JonesAmplification.unitsHom (isMatrixUnits_unit hv) (unit_mem_matrices hv P) x ∈
        wordLevel (smallCoeff v P M₀) W 0 ↔ (x : K →L[ℂ] K) ∈ diagonal v M₀ := by
  rw [mem_wordLevel_zero_iff]
  constructor
  · rintro ⟨a, ha, hy⟩
    have h1 := JonesAmplification.unitsHom_injective _ _ hτ (hy.trans
      (JonesAmplification.unitsHom_of_mem (isMatrixUnits_unit hv) (unit_mem_matrices hv P)
        ⟨a, unitsCommutant_le (isMatrixUnits_unit hv) a.2⟩ a.2).symm)
    rw [h1]
    exact ha
  · intro hx
    obtain ⟨a, ha, hxa⟩ := (mem_diagonal_iff hv).1 hx
    exact ⟨⟨x, (mem_diagonal_iff hv).2 ⟨a, hM₀P ha, hxa⟩⟩, hx,
      JonesAmplification.unitsHom_of_mem _ _ x _⟩

/-- **The Jones tower of a diagonal inclusion.** Let `M₀ ≤ P` be a factor of type II₁, `P` an
algebra whose diagonal copy has a trace, and `U p` unitaries of `P` that normalise `M₀`. Then the
tower of words in the diagonal operators of the `U p` is the Jones tower of the diagonal copy of
`M₀` in the matrices over `M₀` in the turned coordinates. -/
theorem isJonesTower_wordLevel (hv : IsIsometryFamily v) (hU : ∀ p, U p ∈ unitary (H →L[ℂ] H))
    (hUP : ∀ p, U p ∈ P) (hUM : ∀ p, ∀ x ∈ M₀, U p * x * star (U p) ∈ M₀)
    (hUM' : ∀ p, ∀ x ∈ M₀, star (U p) * x * U p ∈ M₀) (hM₀ : M₀.IsIIOneFactor) (hM₀P : M₀ ≤ P)
    (hW : ∀ p, ((W p : Coeff v P) : K →L[ℂ] K) = diag v (U p))
    (hτ : (unitsCommutant (matrices v P) (unit v)).IsTrace τ) :
    IsJonesTower (diagonal v M₀) (matrices (turn v U) M₀) (wordLevel (smallCoeff v P M₀) W)
      (fun k => jones n k ⊗ₜ[ℂ] (1 : Coeff v P))
      (JonesAmplification.ampTr TensorTower.tr (JonesAmplification.traceFunctional hτ)) := by
  have hv' := isIsometryFamily_turn hv hU
  have hle := matrices_turn_le hv hU hM₀P hUP
  have hM := isIIOneFactor_matrices hv' hM₀
  have hmem := unitsHom_mem_wordLevel_one_iff hv hU hW hM₀P hτ
  have hnorm : Normalises (smallCoeff v P M₀) W := by
    intro p x hx
    obtain ⟨a, ha, hxa⟩ := (mem_smallCoeff_iff hv).1 hx
    refine ⟨(mem_smallCoeff_iff hv).2 ⟨_, hUM p a ha, ?_⟩,
      (mem_smallCoeff_iff hv).2 ⟨_, hUM' p a ha, ?_⟩⟩
    · rw [← diag_mul hv, ← diag_mul hv, ← star_diag, ← hxa, ← hW]
      rfl
    · rw [← diag_mul hv, ← diag_mul hv, ← star_diag, ← hxa, ← hW]
      rfl
  let ι : (matrices (turn v U) M₀).toStarSubalgebra →⋆ₐ[ℂ] TensorTower n ⊗[ℂ] Coeff v P :=
    (JonesAmplification.unitsHom (isMatrixUnits_unit hv) (unit_mem_matrices hv P)).comp
      (StarSubalgebra.inclusion (S₂ := (matrices v P).toStarSubalgebra) hle)
  refine isJonesTower_of_isAlgebraicJonesTower (isIIOneFactor_diagonal hv hM₀) hM
    (diagonal_le_matrices_turn hv hU hUM') ?_ (isAlgebraicJonesTower_wordLevel hnorm
      (JonesAmplification.traceFunctional_one hτ) (JonesAmplification.traceFunctional_mul_comm hτ)
      (JonesAmplification.exists_pos_traceFunctional hτ))
    ⟨StarAlgEquiv.ofBijective (ι.codRestrict (wordLevel (smallCoeff v P M₀) W 1)
      fun x => (hmem ⟨x, hle x.2⟩).2 x.2) ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x => ?_,
      fun τ' hτ' x => ?_⟩
  · rw [jonesIndex_diagonal_matrices_turn hv hU hUM hUM' hM₀.2.2]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · have h1 : ι x = ι y := congrArg Subtype.val hxy
    exact Subtype.ext (congrArg (fun z : (matrices v P).toStarSubalgebra => (z : K →L[ℂ] K))
      (JonesAmplification.unitsHom_injective _ _ hτ h1))
  · obtain ⟨x, hx⟩ := JonesAmplification.unitsHom_surjective (isMatrixUnits_unit hv)
      (unit_mem_matrices hv P) (wordLevel_le_ampLevel 1 y.2)
    exact ⟨⟨x, (hmem x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  · exact unitsHom_mem_wordLevel_zero_iff hv hM₀P hτ _
  · exact (JonesAmplification.ampTr_unitsHom (isMatrixUnits_unit hv) (unit_mem_matrices hv P) hτ
      ⟨x, hle x.2⟩).trans (VonNeumannAlgebra.IsTrace.eq_of_isFactor hM.1 hτ'
        ((isTrace_ampTrace (isMatrixUnits_unit hv) (unit_mem_matrices hv P) hτ).of_le hle) x.2)

end Identification

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
