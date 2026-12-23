import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.Matrix.Mul

/-!
# The linear complex of equations with coefficients

The linear complex of the semifree algebra of equations is the transposed Jacobian, from degree
one to degree zero. With coefficients in every module it is exact in positive degrees exactly
when the Jacobian has a right inverse over `H₀`: for the converse the character module of `H₀`
detects the cokernel of the Jacobian.

* `DerivedGeometry.Koszul.exists_linearDWith_eq_of_mul_eq_one`;
* `DerivedGeometry.Koszul.exists_mul_eq_one_of_linearDWith`.
-/

universe u

open MvPolynomial CommDGAlgCat

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- The Jacobian matrix of the equations over `H₀`. -/
noncomputable abbrev classJacobian : Matrix (Fin m) (Fin n) (algebra f).zeroHomology :=
  Matrix.of fun j l => Presentation.classMap (coordinate f) (pderiv l (f j))

/-- The linear part of the differential of a bounding generator. -/
theorem linearPart_d_eqIndex (j : Fin m) (l : Fin n) :
    (generators f).linearPart ((algebra f).obj.d ((generators f).gen (eqIndex f j))) (varIndex f l) =
      Presentation.classMap (coordinate f) (pderiv l (f j)) := by
  classical
  have h := DFunLike.congr_fun (linearD_eqIndex f j 1) (varIndex f l)
  rw [FreeGenerators.linearD_single, one_smul, Finsupp.finsetSum_apply] at h
  rw [h, Finset.sum_eq_single l (fun b _ hb =>
    Finsupp.single_eq_of_ne fun e => hb ((varIndex_inj f).1 e).symm) (by simp),
    Finsupp.single_eq_same, one_mul]

variable {N : Type u} [AddCommGroup N] [Module (algebra f).zeroHomology N]

/-- The differential with coefficients on the bounding generators. -/
theorem linearDWith_sum_eqIndex (y : Fin m → N) (l : Fin n) :
    (generators f).linearDWith N (∑ j, Finsupp.single (eqIndex f j) (y j)) (varIndex f l) =
      ∑ j, (classJacobian f) j l • y j := by
  rw [map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [FreeGenerators.linearDWith_single, linearPart_d_eqIndex]; rfl

/-- A right inverse of the Jacobian makes the linear complex exact in positive degrees with
coefficients in every module. -/
theorem exists_linearDWith_eq_of_mul_eq_one {Q : Matrix (Fin n) (Fin m) (algebra f).zeroHomology}
    (hQ : (classJacobian f) * Q = 1) {d : ℕ} (hd : 1 ≤ d) (z : (generators f).Index →₀ N)
    (hz : ∀ i, (generators f).degree i ≠ d → z i = 0)
    (hzd : (generators f).linearDWith N z = 0) :
    ∃ w : (generators f).Index →₀ N,
      (∀ i, (generators f).degree i ≠ d + 1 → w i = 0) ∧ (generators f).linearDWith N w = z := by
  classical
  suffices hz0 : z = 0 from ⟨0, fun _ _ => rfl, by rw [hz0, map_zero]⟩
  have hvar : ∀ l, z (varIndex f l) = 0 := fun l => hz _ (by rw [degree_varIndex]; omega)
  have hsum : z = ∑ j, Finsupp.single (eqIndex f j) (z (eqIndex f j)) := by
    ext i
    rw [Finsupp.finsetSum_apply]
    rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · rw [hvar, Finset.sum_eq_zero fun j _ =>
        Finsupp.single_eq_of_ne (varIndex_ne_eqIndex f l j)]
    · simp [Finsupp.single_apply, eqIndex_inj]
  rw [hsum] at hzd
  have h0 : ∀ i, z (eqIndex f i) = 0 := fun i => by
    calc z (eqIndex f i) = ∑ j, ((classJacobian f) * Q) j i • z (eqIndex f j) := by
          simp [hQ, Matrix.one_apply, ite_smul]
      _ = ∑ l, Q l i • ∑ j, (classJacobian f) j l • z (eqIndex f j) := by
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [mul_comm]
      _ = 0 := Finset.sum_eq_zero fun l _ => by
          rw [← linearDWith_sum_eqIndex, hzd, Finsupp.zero_apply, smul_zero]
  ext i
  rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · exact hvar l
  · exact h0 j

/-- If the linear complex is exact in degree one with coefficients in every module, the Jacobian
has a right inverse over `H₀`. -/
theorem exists_mul_eq_one_of_linearDWith
    (h : ∀ (N : Type u) [AddCommGroup N] [Module (algebra f).zeroHomology N],
      ∀ z : (generators f).Index →₀ N, (∀ i, (generators f).degree i ≠ 1 → z i = 0) →
        (generators f).linearDWith N z = 0 → ∃ w : (generators f).Index →₀ N,
          (∀ i, (generators f).degree i ≠ 2 → w i = 0) ∧ (generators f).linearDWith N w = z) :
    ∃ Q : Matrix (Fin n) (Fin m) (algebra f).zeroHomology, (classJacobian f) * Q = 1 := by
  classical
  suffices hsurj : Function.Surjective (classJacobian f).mulVecLin by
    choose Q hQ using fun i => hsurj (Pi.single i 1)
    refine ⟨Matrix.of fun l i => Q i l, Matrix.ext fun j i => ?_⟩
    have e := congrFun (hQ i) j
    rw [Matrix.mulVecLin_apply, Pi.single_apply] at e
    rw [Matrix.one_apply, ← e, Matrix.mul_apply]
    rfl
  intro v
  by_contra hv
  have hne : (Submodule.Quotient.mk v : _ ⧸ LinearMap.range (classJacobian f).mulVecLin) ≠ 0 := fun h0 =>
    hv ((Submodule.Quotient.mk_eq_zero _).1 h0)
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  -- the components of the character
  let y : Fin m → CharacterModule (algebra f).zeroHomology := fun j =>
    χ.comp ((LinearMap.range (classJacobian f).mulVecLin).mkQ.comp
      (LinearMap.single (algebra f).zeroHomology (fun _ : Fin m => (algebra f).zeroHomology)
        j)).toAddMonoidHom
  have hy : ∀ l, ∑ j, (classJacobian f) j l • y j = 0 := fun l => by
    refine DFunLike.ext _ _ fun b => ?_
    have hsum : (∑ j, (classJacobian f) j l • y j) b = ∑ j, ((classJacobian f) j l • y j) b :=
      map_sum (AddMonoidHom.eval b) _ _
    rw [hsum]
    show ∑ j, χ (Submodule.Quotient.mk (Pi.single j ((classJacobian f) j l • b))) = 0
    simp only [← Submodule.mkQ_apply]
    rw [← map_sum, ← map_sum, Submodule.mkQ_apply]
    refine (congrArg χ ((Submodule.Quotient.mk_eq_zero _).2
      (LinearMap.mem_range.2 ⟨Pi.single l b, ?_⟩))).trans (map_zero χ)
    funext j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single, Finset.sum_apply,
      Finset.sum_eq_single j (fun i _ hi => Pi.single_eq_of_ne hi.symm _) (by simp),
      Pi.single_eq_same]
    simp [mul_comm]
  obtain ⟨w, hw, hwy⟩ := h _ (∑ j, Finsupp.single (eqIndex f j) (y j))
    (fun i hi => by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun j _ =>
        Finsupp.single_eq_of_ne fun e => hi (by rw [e, degree_eqIndex]))
    (Finsupp.ext fun i => by
      rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
      · rw [linearDWith_sum_eqIndex, hy, Finsupp.zero_apply]
      · rw [map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply]
        exact Finset.sum_eq_zero fun i _ => by
          rw [FreeGenerators.linearDWith_single,
            (generators f).linearPart_apply_eq_zero
              ((algebra f).obj.d_mem ((generators f).gen_mem _))
              (by rw [degree_eqIndex, degree_eqIndex]; decide), zero_smul])
  have hw0 : w = 0 := Finsupp.ext fun i => hw i (by
    rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · rw [degree_varIndex]; decide
    · rw [degree_eqIndex]; decide)
  refine hχ ?_
  rw [hw0, map_zero] at hwy
  have hy0 : ∀ j, y j = 0 := fun j => by
    have e := (DFunLike.congr_fun hwy (eqIndex f j)).symm
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, eqIndex_inj] using e
  rw [← Finset.univ_sum_single v, ← Submodule.mkQ_apply, map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ => DFunLike.congr_fun (hy0 j) (v j)

end DerivedGeometry.Koszul
