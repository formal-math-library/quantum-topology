/-
The product of SU(N) at level k with the charges of U(1), labelled by the weights of U(N).
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.Charge
import Canon.Lemmas.ChernSimons.UnitaryCategory.HopfDet
import Canon.Lemmas.ChernSimons.UnitaryCategory.Product

/-!
# `SU(N)` at level `k` times the charges of `U(1)`

The simple objects of the product of `SU(N)` at level `k` with the charges of `U(1)` are labelled by
the weights of `U(N)`; twists, dimensions and the S-matrix are the ones of the weights.

* `ChernSimons.exists_isModular_weights`
* `ChernSimons.eq_of_sMatrix_eq`: a simple object of a modular category is determined by its column of
  the S-matrix.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Real

universe w v u

namespace ChernSimons

/-- In a modular category a simple object is determined by its column of the S-matrix. -/
theorem eq_of_sMatrix_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsModular k θ) {a b : SimpleClass C} (h : ∀ z, sMatrix k θ z a = sMatrix k θ z b) :
    a = b := by
  classical
  obtain ⟨_, hS⟩ := hC.2
  have := Fintype.ofFinite (SimpleClass C)
  have h1 := Matrix.separatingRight_iff_forall_mulVec_eq_zero.1 hS.separatingRight
    (Pi.single a 1 - Pi.single b 1) (funext fun z => by
      rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      exact sub_eq_zero.2 (h z))
  by_contra hab
  have h2 := congrFun h1 a
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab, sub_zero] at h2
  exact one_ne_zero h2

variable {N k : ℕ}

/-- The sum of the squares of the coordinates of a weight. -/
theorem sum_unitaryPoint_sq (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    ∑ i, unitaryPoint lam j i ^ 2 = ∑ i, lam.shifted i ^ 2 + (j : ℝ) ^ 2 / (4 * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h (i : Fin N) : unitaryPoint lam j i ^ 2 =
      lam.shifted i ^ 2 + lam.shifted i * (j / N) + (j / (2 * N)) ^ 2 := by
    unfold unitaryPoint
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, lam.sum_shifted hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- **`SU(N)` at level `k` times the charges of `U(1)`**: a modular category whose simple objects are
labelled by a partition and a charge modulo `4 N (k + N)`; twists, dimensions and the S-matrix are
those of the weights of `U(N)`. -/
theorem exists_isModular_weights (hN : 0 < N) {C : LinearRibbonCat.{u, 0} ℂ}
    (hC : IsModular ℂ C.twist) (e : SimpleClass C.Obj ≃ SpecialUnitaryLabel N k)
    (hθ : ∀ c, twistScalar ℂ C.twist c.out = Complex.exp (π * Complex.I *
      ((∑ i, ((e c).shifted i : ℂ) ^ 2) - ∑ i, (weylVector N i : ℂ) ^ 2) / ((k + N : ℕ) : ℂ)))
    (hd : ∀ c, ribbonScalarDim ℂ C.twist c.out =
      hopfDet k (e c).shifted (weylVector N) / hopfDet k (weylVector N) (weylVector N))
    (hS : ∀ c d, sMatrix ℂ C.twist c d =
      hopfDet k (e c).shifted (e d).shifted / hopfDet k (weylVector N) (weylVector N)) :
    ∃ (E : LinearRibbonCat.{v, 0} ℂ) (cls : SpecialUnitaryLabel N k → ℤ → SimpleClass E.Obj),
      IsModular ℂ E.twist ∧ (∀ c, ∃ lam j, cls lam j = c) ∧
      (∀ lam j lam' j', cls lam j = cls lam' j' ↔
        lam = lam' ∧ ((4 * N * (k + N) : ℕ) : ℤ) ∣ j' - j) ∧
      (∀ lam j, twistScalar ℂ E.twist (cls lam j).out = unitaryTwist N k (unitaryPoint lam j)) ∧
      (∀ lam j, ribbonScalarDim ℂ E.twist (cls lam j).out =
        hopfDet k (unitaryPoint lam j) (weylVector N) / hopfDet k (weylVector N) (weylVector N)) ∧
      ∀ lam j lam' j', sMatrix ℂ E.twist (cls lam j) (cls lam' j') =
        hopfDet k (unitaryPoint lam j) (unitaryPoint lam' j') /
          hopfDet k (weylVector N) (weylVector N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hl0 : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨P, eP, hP, hPθ, hPd, hPS⟩ := exists_isModular_charge (4 * N * (k + N))
    (by positivity) ⟨2 * N * (k + N), by ring⟩
  obtain ⟨E, eE, hE, hEθ, hEd, hES⟩ := exists_isModular_prod.{0, 0, u, 1, v} hC hP
  refine ⟨E, fun lam j => eE (e.symm lam, eP j), hE, fun c => ?_, fun lam j lam' j' => ?_,
    fun lam j => ?_, fun lam j => ?_, fun lam j lam' j' => ?_⟩
  · refine ⟨e (eE.symm c).1, ((eP.symm (eE.symm c).2).cast : ℤ), ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, ZMod.intCast_zmod_cast, eP.apply_symm_apply, eE.apply_symm_apply]
  · rw [eE.injective.eq_iff, Prod.mk.injEq, e.symm.injective.eq_iff, eP.injective.eq_iff,
      ZMod.intCast_eq_intCast_iff_dvd_sub]
  · rw [hEθ, hθ, hPθ, ← Complex.exp_add, e.apply_symm_apply, unitaryTwist]
    have h : ∑ i, (unitaryPoint lam j i : ℂ) ^ 2 =
        ∑ i, (lam.shifted i : ℂ) ^ 2 + (j : ℂ) ^ 2 / (4 * N) := by
      exact_mod_cast congrArg Complex.ofReal (sum_unitaryPoint_sq hN lam j)
    congr 1
    rw [h]
    push_cast at hl0 ⊢
    field_simp
    ring
  · rw [hEd, hd, hPd, mul_one, e.apply_symm_apply]
    have h := hopfDet_add_add k (lam.sum_shifted hN) (sum_weylVector_eq_zero N) (j / (2 * N)) 0
    simp only [mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one, add_zero] at h
    exact congrArg (· / _) h.symm
  · rw [hES, hS, hPS, e.apply_symm_apply, e.apply_symm_apply]
    have h := hopfDet_add_add k (lam.sum_shifted hN) (lam'.sum_shifted hN) (j / (2 * N))
      (j' / (2 * N))
    change _ = hopfDet k (fun i => lam.shifted i + j / (2 * N))
      (fun i => lam'.shifted i + j' / (2 * N)) / _
    rw [h, div_mul_eq_mul_div]
    congr 3
    push_cast at hl0 ⊢
    field_simp
    ring

end ChernSimons
