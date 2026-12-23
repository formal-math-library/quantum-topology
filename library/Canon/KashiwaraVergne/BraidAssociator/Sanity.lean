import Canon.KashiwaraVergne.BraidAssociator
import Canon.KashiwaraVergne.Associator.Sanity
import Canon.Lemmas.KashiwaraVergne.AssociatorOperators
import Canon.Lemmas.KashiwaraVergne.AssociatorCommute

/-!
# Tests for Drinfeld associators among the Kashiwara–Vergne associators

The definition writes the hexagon equations with the inverses of the operators `Φ^{i,j,k}`.
For a series with constant term `1` and the inversion relation these operators are invertible
with `(Φ^{i,j,k})⁻¹ = Φ^{k,j,i}`, so the notion is that of `KV.IsDrinfeldAssociator`, where the
inverses are resolved, and the tests of `Canon.KashiwaraVergne.Associator.Sanity` carry over:
the series `1` satisfies every condition but the hexagon equations, every Drinfeld associator
starts as `1 - [A, B] / 24`, and the Knizhnik–Zamolodchikov associator gives one with complex
coefficients. In the degenerate case of commuting arguments every Drinfeld associator is `1`,
and the inversion relation excludes the central factors of `T_3`.
-/

namespace KV.BraidAssociatorSanity

open KV Ass IsDrinfeldAssociator AssociatorSanity

variable {K : Type*} [Field K]

/-- The notion is that of `KV.IsDrinfeldAssociator`, in which the three inverses of the hexagon
equations are replaced by the operators `Φ^{1,3,2}`, `Φ^{2,3,1}` and `Φ^{1,2,3}` that the
inversion relation makes equal to them. -/
theorem isInfinitesimalBraidAssociator_iff [CharZero K] (Φ : Ass K (Fin 2)) :
    IsInfinitesimalBraidAssociator Φ ↔ IsDrinfeldAssociator Φ := by
  unfold IsInfinitesimalBraidAssociator IsDrinfeldAssociator pentagonDefect hexagonDefect expHalf
  refine and_congr_right fun hg => and_congr_right fun hi => ?_
  rw [inverse_assocAut_of_subst_mul hg.1 hi (1 : Fin 3) 2 0,
    inverse_assocAut_of_subst_mul hg.1 hi (0 : Fin 3) 2 1,
    inverse_assocAut_of_subst_mul hg.1 hi (2 : Fin 3) 1 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [infBraid_comm 3 2 0, infBraid_comm 3 1 0, add_comm (infBraid K 3 0 2) (infBraid K 3 0 1)]
  exact and_congr (sub_eq_zero (G := Module.End K (Ass K (Fin 4)))).symm
    (and_congr (sub_eq_zero (G := Module.End K (Ass K (Fin 3)))).symm
      (sub_eq_zero (G := Module.End K (Ass K (Fin 3)))).symm)

/-- The series `1` with rational coefficients is group-like and satisfies the inversion
relation and the pentagon equation, and it is not a Drinfeld associator: it fails the first
hexagon equation, since `t^{1,3}` and `t^{2,3}` do not commute. -/
theorem not_isInfinitesimalBraidAssociator_one :
    Ass.IsGroupLike (1 : Ass ℚ (Fin 2)) ∧
      (Ass.subst ![Ass.gen 1, Ass.gen 0] (1 : Ass ℚ (Fin 2)) : Ass ℚ (Fin 2)) * 1 = 1 ∧
      pentagonDefect (1 : Ass ℚ (Fin 2)) = 0 ∧
      ¬ IsInfinitesimalBraidAssociator (1 : Ass ℚ (Fin 2)) :=
  ⟨isGroupLike_one, by rw [subst_one, mul_one], pentagonDefect_one,
    fun h => not_isDrinfeldAssociator_one_rat ((isInfinitesimalBraidAssociator_iff _).1 h)⟩

/-- The series `0` is not a Drinfeld associator. -/
theorem not_isInfinitesimalBraidAssociator_zero [CharZero K] :
    ¬ IsInfinitesimalBraidAssociator (0 : Ass K (Fin 2)) :=
  fun h => not_isDrinfeldAssociator_zero ((isInfinitesimalBraidAssociator_iff _).1 h)

/-- Every Drinfeld associator starts as `Φ(A, B) = 1 - [A, B] / 24 + ⋯`: its constant term is
`1`, it has no term of degree one, and the coefficients of `A B` and of `B A` are `-1 / 24` and
`1 / 24`. -/
theorem coeff_of_isInfinitesimalBraidAssociator [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsInfinitesimalBraidAssociator Φ) :
    coeff [] Φ = 1 ∧ (∀ y : Fin 2, coeff [y] Φ = 0) ∧ coeff [0, 1] Φ = -(1 / 24) ∧
      coeff [1, 0] Φ = 1 / 24 :=
  have h' := (isInfinitesimalBraidAssociator_iff Φ).1 h
  ⟨AssociatorSanity.IsDrinfeldAssociator.coeff_nil h',
    AssociatorSanity.IsDrinfeldAssociator.coeff_letter h',
    AssociatorSanity.IsDrinfeldAssociator.coeff_AB h',
    AssociatorSanity.IsDrinfeldAssociator.coeff_BA h'⟩

/-- The inversion relation on the operators: `Φ^{k,j,i}` is the inverse of `Φ^{i,j,k}`, in
particular `Φ^{1,2,3} Φ^{3,2,1} = 1`. -/
theorem assocAut_mul_assocAut_of_isInfinitesimalBraidAssociator [CharZero K]
    {Φ : Ass K (Fin 2)} (h : IsInfinitesimalBraidAssociator Φ) {n : ℕ} (i j k : Fin n) :
    assocAut Φ i j k * assocAut Φ k j i = 1 ∧ assocAut Φ k j i * assocAut Φ i j k = 1 :=
  assocAut_mul_assocAut_of_subst_mul h.1.1 h.2.1 i j k

/-- The inverses that the hexagon equations of a Drinfeld associator name are inverses of
invertible operators: `Φ^{i,j,k}` is a unit and its inverse is `Φ^{k,j,i}`. -/
theorem inverse_assocAut_of_isInfinitesimalBraidAssociator [CharZero K]
    {Φ : Ass K (Fin 2)} (h : IsInfinitesimalBraidAssociator Φ) {n : ℕ} (i j k : Fin n) :
    IsUnit (assocAut Φ i j k) ∧ Ring.inverse (assocAut Φ i j k) = assocAut Φ k j i :=
  have h' := assocAut_mul_assocAut_of_subst_mul h.1.1 h.2.1 i j k
  ⟨⟨⟨_, _, h'.1, h'.2⟩, rfl⟩, inverse_assocAut_of_subst_mul h.1.1 h.2.1 i j k⟩

/-- The degenerate case: on commuting arguments a Drinfeld associator is trivial, `Φ(a, b) = 1`
for commuting series `a` and `b` without constant term. So the series `1`, which is not a
Drinfeld associator, is what every Drinfeld associator becomes when `t^{1,2}` and `t^{2,3}`
commute. -/
theorem subst_eq_one_of_isInfinitesimalBraidAssociator [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsInfinitesimalBraidAssociator Φ) {Y : Type*} {a b : Ass K Y} (ha : coeff [] a = 0)
    (hb : coeff [] b = 0) (hab : Commute a b) : subst ![a, b] Φ = 1 := by
  refine ((isInfinitesimalBraidAssociator_iff Φ).1 h).subst_eq_one_of_commute _ ?_ ?_
  · intro x
    fin_cases x
    exacts [ha, hb]
  · intro x x'
    fin_cases x <;> fin_cases x'
    exacts [Commute.refl a, hab, hab.symm, Commute.refl b]

/-- The degenerate case `t = 0`: a Drinfeld associator evaluated at zero is `1`. -/
theorem subst_zero_of_isInfinitesimalBraidAssociator [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsInfinitesimalBraidAssociator Φ) {Y : Type*} :
    subst ![(0 : Ass K Y), 0] Φ = 1 :=
  subst_eq_one_of_isInfinitesimalBraidAssociator h (map_zero _) (map_zero _) (Commute.refl 0)

/-- The inversion relation excludes a central factor. The group `T_3` also holds the elements
`e^{μ c}` of the central element `c = t^{1,2} + t^{1,3} + t^{2,3}`; for a Drinfeld associator `Φ`
the element `g = Φ(t^{1,2}, t^{2,3}) e^{μ c}`, for which `g^{3,2,1} = Φ(t^{3,2}, t^{2,1}) e^{μ c}`,
satisfies the inversion relation `g^{1,2,3} g^{3,2,1} = 1` exactly when `μ = 0`. So nothing is
lost when an element of `T_3` that is a Drinfeld associator is recorded by its series. -/
theorem central_factor_of_isInfinitesimalBraidAssociator [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsInfinitesimalBraidAssociator Φ) (μ : K) :
    assocAut Φ 0 1 2 *
          tanExp (μ • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)) *
        (assocAut Φ 2 1 0 *
          tanExp (μ • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2))) = 1 ↔
      μ = 0 := by
  refine ⟨eq_zero_of_assocAut_mul_tanExp_mul_eq_one h.1.1, ?_⟩
  rintro rfl
  rw [zero_smul, tanExp_zero, mul_one, mul_one]
  exact (assocAut_mul_assocAut_of_subst_mul h.1.1 h.2.1 0 1 2).1

/-- The Knizhnik–Zamolodchikov associator gives a Drinfeld associator with complex
coefficients, the series `KZ.phi(B / (2 π i), A / (2 π i))`. -/
theorem isInfinitesimalBraidAssociator_kz :
    IsInfinitesimalBraidAssociator (subst ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 1,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 0] KZ.phi : Ass ℂ (Fin 2)) :=
  (isInfinitesimalBraidAssociator_iff _).2 isDrinfeldAssociator_kz

/-- Drinfeld associators with complex coefficients exist. -/
theorem exists_isInfinitesimalBraidAssociator_complex :
    ∃ Φ : Ass ℂ (Fin 2), IsInfinitesimalBraidAssociator Φ :=
  ⟨_, isInfinitesimalBraidAssociator_kz⟩

end KV.BraidAssociatorSanity
