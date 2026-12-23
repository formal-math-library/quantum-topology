/-
Examples of stratified isotopies, and of families that are none.
-/
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.SU2Rep.Ergodicity.HandleTransitive
import Canon.Lemmas.Walker.Perturbation.Twist

/-!
# Examples of stratified isotopies

The twists along a separating curve of a surface of genus two form an isotopy compatible with the
stratification that moves a representation.  The conjugations by a one-parameter subgroup do not:
they move abelian representations.

## Main results

* `ComparisonTheorems.Walker.exists_handleTwist_apply_ne`
* `ComparisonTheorems.Walker.not_isStratifiedIsotopy_conj`
-/

open Matrix SU2Rep WittenVolume

noncomputable section

namespace ComparisonTheorems.Walker

/-- A twist along the separating curve of a surface of genus two moves a representation. -/
theorem exists_handleTwist_apply_ne {Γ : Type*} [Group Γ] {a b : Fin 2 → Γ}
    (hab : IsStandardGenerators a b) :
    ∃ (t : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ), handleTwist hab 0 t ρ ≠ ρ := by
  have hd : Complex.normSq (⟨3 / 5, 4 / 5⟩ : ℂ) = 1 := by norm_num [Complex.normSq_mk]
  have hd2 : Complex.normSq (⟨-7 / 25, 24 / 25⟩ : ℂ) = 1 := by norm_num [Complex.normSq_mk]
  set D := su2Diag ⟨3 / 5, 4 / 5⟩ hd
  let J : specialUnitaryGroup (Fin 2) ℂ := su2Mk 0 1 (by simp)
  have hJ : J * D⁻¹ * J⁻¹ = D := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply su2_ext <;> norm_num [J, D, su2Diag, su2Mk, Complex.ext_iff]
  have hJ' : J * D * J⁻¹ = D⁻¹ := by simpa [mul_assoc] using congrArg (·⁻¹) hJ
  -- the representation with the values `D`, `J` and `D⁻¹`, `J` on the two handles
  let x : Fin 2 × Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
    fun p => ![![D, J] p.2, ![D⁻¹, J] p.2] p.1
  have h0 : handle x 0 = D * D := by
    rw [handle, mul_assoc, mul_assoc, ← mul_assoc (x (0, 1))]
    exact congrArg (D * ·) hJ
  have h1 : handle x 1 = D⁻¹ * D⁻¹ := by
    rw [handle, mul_assoc, mul_assoc, ← mul_assoc (x (1, 1))]
    exact congrArg (D⁻¹ * ·) ((congrArg (fun A => J * A * J⁻¹) (inv_inv D)).trans hJ')
  obtain ⟨ρ, hρ⟩ := hab.exists_hom_of_relator (x := x) (by
    rw [relator]
    simp [List.ofFn_succ, h0, h1, mul_assoc])
  have hDD : (1 : specialUnitaryGroup (Fin 2) ℂ) * (D * D) * 1⁻¹ =
      su2Diag ⟨-7 / 25, 24 / 25⟩ hd2 := by
    rw [one_mul, inv_one, mul_one, su2Diag_mul]
    exact su2Diag_congr (by norm_num [Complex.ext_iff])
  refine ⟨25 / 24 * (Real.pi / 2), ρ, fun h => ?_⟩
  have h2 := congrFun (handleTwist_comp hab 0 (25 / 24 * (Real.pi / 2)) ρ) (0, 1)
  rw [h, hρ, h0, twistPower_eq hd2 hDD] at h2
  have h3 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h2
  simp only [handleMove, if_true, inv_one, one_mul, mul_one, (su2Diag_conj_apply _ _).2] at h3
  have h4 : ((25 / 24 * (Real.pi / 2) * (24 / 25) : ℝ) : ℂ) = Real.pi / 2 := by push_cast; ring
  rw [h4, Complex.exp_pi_div_two_mul_I, Complex.I_mul_I] at h3
  norm_num [x, J, su2Mk] at h3

/-- The conjugation of the representations of a group by an element of `SU(2)`. -/
def conjPerm {Γ : Type*} [Group Γ] (A : specialUnitaryGroup (Fin 2) ℂ) :
    Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) where
  toFun := SU2Rep.conj A
  invFun := SU2Rep.conj A⁻¹
  left_inv ρ := by ext1 γ; simp [SU2Rep.conj, mul_assoc]
  right_inv ρ := by ext1 γ; simp [SU2Rep.conj, mul_assoc]

/-- The conjugations by the elements `diag (exp (i t), exp (-i t))` start at the identity, and they
are no stratified isotopy for the group `ℤ`: they move a representation, and all are reducible. -/
theorem not_isStratifiedIsotopy_conj :
    conjPerm (Γ := Multiplicative ℤ) (Gauge.torusSU2 (Circle.exp 0)) = 1 ∧
      ¬IsStratifiedIsotopy fun t : ℝ =>
        conjPerm (Γ := Multiplicative ℤ) (Gauge.torusSU2 (Circle.exp t)) := by
  refine ⟨Equiv.ext fun ρ => MonoidHom.ext fun γ => ?_, fun h => ?_⟩
  · simp [conjPerm, SU2Rep.conj]
  · let J : specialUnitaryGroup (Fin 2) ℂ := su2Mk 0 1 (by simp)
    let ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ := zpowersHom _ J
    have hρ : ¬IsIrreducible ρ := fun hi => by
      obtain ⟨γ, δ, hγ⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hi
      exact hγ (by rw [← map_mul, ← map_mul, mul_comm])
    have hn : Complex.normSq (Circle.exp (Real.pi / 2) : ℂ) = 1 := Circle.normSq_coe _
    have hD : Gauge.torusSU2 (Circle.exp (Real.pi / 2)) = su2Diag _ hn := by
      apply su2_ext <;> simp [su2Diag, su2Mk, Gauge.torusSU2]
    have h1 : su2Diag _ hn * J * (su2Diag _ hn)⁻¹ = J := by
      have := DFunLike.congr_fun (h.map_reducible (Real.pi / 2) hρ) (Multiplicative.ofAdd 1)
      simpa [conjPerm, SU2Rep.conj, ρ, hD] using this
    have h2 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h1
    simp only [(su2Diag_conj_apply _ _).2] at h2
    rw [Circle.coe_exp] at h2
    push_cast at h2
    rw [Complex.exp_pi_div_two_mul_I, Complex.I_mul_I] at h2
    norm_num [J, su2Mk] at h2

end ComparisonTheorems.Walker

end
