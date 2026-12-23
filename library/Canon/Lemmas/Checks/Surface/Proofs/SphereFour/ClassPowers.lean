/-
Powers of the classes of the sphere with four punctures.
-/
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.Presentation
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# Powers in Birman's presentation

A class of the four-punctured sphere is determined by its permutation of the punctures and its
matrix, up to sign.  So a class whose matrix has an eigenvalue `1` or `-1` has finite order, or a
power of it is conjugate to an even power of the first half-twist.

## Main results

* `Checks.SphereFour.mk_eq_one_of_perm`: a class is trivial when permutation and matrix are;
* `Checks.SphereFour.isOfFinOrder_or_exists_conj_pow`: the classes that are not pseudo-Anosov.
-/

noncomputable section

open Matrix Export.SphereFour Surface.SphereFour Surface.SphereFour.Sanity
open scoped MatrixGroups

namespace Checks.SphereFour

/-- The words in the first two half-twists. -/
def firstTwo : FreeGroup Bool →* FreeGroup (Fin 3) :=
  FreeGroup.map fun b => cond b 1 0

/-- The class of a word in the first two half-twists. -/
theorem mk_firstTwo (u : FreeGroup Bool) :
    Surface.SphereFour.Mod.mk (firstTwo u) =
      FreeGroup.lift (fun b => halfTwist (cond b 1 0)) u :=
  DFunLike.congr_fun (f := Surface.SphereFour.Mod.mk.comp firstTwo)
    (FreeGroup.ext_hom _ _ fun b => by simp [firstTwo, halfTwist]) u

/-- The matrices of the two conventions are conjugate. -/
theorem homologyMatrix_firstTwo (u : FreeGroup Bool) :
    homologyMatrix (firstTwo u) = ModularGroup.S * turnMatrix u * ModularGroup.S⁻¹ := by
  refine DFunLike.congr_fun (f := homologyMatrix.comp firstTwo)
    (g := (MulAut.conj ModularGroup.S).toMonoidHom.comp turnMatrix)
    (FreeGroup.ext_hom _ _ fun b => ?_) u
  show homologyMatrix (firstTwo (.of b)) = ModularGroup.S * turnMatrix (.of b) * ModularGroup.S⁻¹
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
  cases b <;> simp [firstTwo, homologyMatrix, ModularGroup.S, adjugate_fin_two]

/-- A class that fixes every puncture and has the matrix `1` or `-1` is trivial. -/
theorem mk_eq_one_of_perm {f : Surface.SphereFour.Mod →* Equiv.Perm (Fin 4)}
    (hf : ∀ i : Fin 3, f (halfTwist i) = Equiv.swap i.castSucc i.succ) {w : FreeGroup (Fin 3)}
    (h : f (Surface.SphereFour.Mod.mk w) = 1) (hw : homologyMatrix w = 1 ∨ homologyMatrix w = -1) :
    Surface.SphereFour.Mod.mk w = 1 := by
  obtain ⟨u, hu⟩ := exists_squares_of_perm_eq_one hf h
  have hs : Surface.SphereFour.Mod.mk (firstTwo (squareWord u)) = Surface.SphereFour.Mod.mk w := by
    rw [mk_firstTwo, ← hu]
    refine DFunLike.congr_fun (f := (FreeGroup.lift fun b =>
      halfTwist (cond b 1 0)).comp squareWord) (FreeGroup.ext_hom _ _ fun b => ?_) u
    simp [squareWord]
  have h1 : turnMatrix (squareWord u) = 1 ∨ turnMatrix (squareWord u) = -1 := by
    have e : turnMatrix (squareWord u) =
        ModularGroup.S⁻¹ * homologyMatrix (firstTwo (squareWord u)) * ModularGroup.S := by
      rw [homologyMatrix_firstTwo]
      group
    rcases homologyMatrix_eq_or_eq_neg_of_mk_eq hs.symm with h2 | h2 <;> rcases hw with h3 | h3 <;>
      rw [e, h2, h3] <;> simp
  rw [← hu, eq_one_of_scalar_squareWord (w := u) (by rcases h1 with h1 | h1 <;> rw [h1] <;>
    simp [IsScalar]), map_one]

/-- The square of an integral matrix with an eigenvalue `1` or `-1` is conjugate to a shear. -/
theorem exists_conj_sq_eq_zpow {M : SL(2, ℤ)} (hM : |(M : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2) :
    ∃ (V : SL(2, ℤ)) (m : ℤ), V * M ^ 2 * V⁻¹ = ModularGroup.T ^ m := by
  have hdet := M.det_coe
  rw [det_fin_two] at hdet
  rw [trace_fin_two] at hM
  obtain ⟨p, q, ⟨a, b, hab⟩, h⟩ := Torus.exists_isCoprime_eigenvector hdet hM
  let W : SL(2, ℤ) := ⟨!![p, -b; q, a], by rw [det_fin_two_of]; linear_combination hab⟩
  have hW : (W : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![p, q] := by
    ext i
    fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_two]
  have hMv : ((M ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p, q] = ![p, q] := by
    have e : (M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p, q] = ![p, q] ∨
        (M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p, q] = -![p, q] := by
      refine h.imp (fun h => ?_) fun h => ?_ <;> ext i <;> fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    rw [SpecialLinearGroup.coe_pow, sq, ← mulVec_mulVec]
    rcases e with e | e
    · rw [e, e]
    · rw [e, mulVec_neg, e, neg_neg]
  set X := W⁻¹ * M ^ 2 * W with hX
  have hXe : (X : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![1, 0] := by
    rw [hX, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, hW, hMv, ← hW, mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel, SpecialLinearGroup.coe_one, one_mulVec]
  have h0 := congrFun hXe 0
  have h1 := congrFun hXe 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hd := X.det_coe
  rw [det_fin_two, h0, h1, mul_zero, sub_zero, one_mul] at hd
  refine ⟨W⁻¹, (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_⟩
  rw [inv_inv]
  refine Subtype.ext ?_
  rw [ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · rfl
  · exact h1
  · exact hd

/-- A class that is not pseudo-Anosov has finite order, or a power of a conjugate is an even power
of the first half-twist. -/
theorem isOfFinOrder_or_exists_conj_pow {x : Surface.SphereFour.Mod} (hx : ¬ IsPseudoAnosov x) :
    IsOfFinOrder x ∨ ∃ (y : Surface.SphereFour.Mod) (N : ℕ) (k : ℤ), k ≠ 0 ∧
      (y * x * y⁻¹) ^ N = halfTwist 0 ^ (2 * k) := by
  obtain ⟨f, hf, -⟩ := exists_hom_perm
  obtain ⟨w, rfl⟩ := mk_surjective x
  have hp : ∀ p : Equiv.Perm (Fin 4), p ^ 24 = 1 := fun p => by
    rw [← pow_card_eq_one (x := p), Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [isPseudoAnosov_mk_iff, not_lt] at hx
  rcases hx.lt_or_eq with h | h
  · refine .inl (isOfFinOrder_iff_pow_eq_one.2 ⟨24, by norm_num, ?_⟩)
    rw [← map_pow]
    refine mk_eq_one_of_perm hf (by rw [map_pow, map_pow, hp]) (.inl (Subtype.ext ?_))
    rw [map_pow, SpecialLinearGroup.coe_pow, pow_mul _ 12 2,
      Torus.pow_twelve_eq_one_of_abs_trace_lt_two _ (homologyMatrix w).det_coe h, one_pow,
      SpecialLinearGroup.coe_one]
  obtain ⟨V, m, hV⟩ := exists_conj_sq_eq_zpow h
  obtain ⟨v, rfl⟩ := homologyMatrix_surjective V
  have hT : homologyMatrix (.of 0) = ModularGroup.T := by
    rw [homologyMatrix, FreeGroup.lift_apply_of]
    rfl
  have key : (Surface.SphereFour.Mod.mk v * Surface.SphereFour.Mod.mk w *
      (Surface.SphereFour.Mod.mk v)⁻¹) ^ 24 = halfTwist 0 ^ (2 * (6 * m)) := by
    have h1 : homologyMatrix ((v * w * v⁻¹) ^ 24 * (.of 0 ^ (2 * (6 * m)))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow, hT, map_pow, map_mul, map_mul, map_inv, pow_mul _ 2 12,
        conj_pow, hV, ← zpow_natCast, ← zpow_mul, mul_inv_eq_one]
      congr 1
      push_cast
      ring
    have h2 := mk_eq_one_of_perm hf (w := (v * w * v⁻¹) ^ 24 * (.of 0 ^ (2 * (6 * m)))⁻¹) (by
      rw [map_mul, map_mul, map_pow, map_pow, hp, one_mul, map_inv, map_inv, map_zpow, map_zpow,
        show Surface.SphereFour.Mod.mk (.of 0) = halfTwist 0 from rfl, hf, zpow_mul, zpow_two,
        Equiv.swap_mul_self, one_zpow, inv_one]) (.inl h1)
    rwa [map_mul, map_inv, mul_inv_eq_one, map_pow, map_mul, map_mul, map_inv, map_zpow] at h2
  rcases eq_or_ne m 0 with rfl | hm
  · refine .inl (isOfFinOrder_iff_pow_eq_one.2 ⟨24, by norm_num, ?_⟩)
    rw [conj_pow, mul_zero, mul_zero, zpow_zero] at key
    simpa using key
  · exact .inr ⟨_, 24, 6 * m, mul_ne_zero (by norm_num) hm, key⟩

end Checks.SphereFour
