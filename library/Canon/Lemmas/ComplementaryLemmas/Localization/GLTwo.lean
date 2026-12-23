import Canon.Lemmas.ComplementaryLemmas.Localization.OrbitSections
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Borel

/-!
# The intertwining functor of the projective line

Let `B` be the group of upper triangular matrices in `GL(2)` over a field of characteristic zero, so
that `GL(2)/B` is the projective line, and let `w` represent the nontrivial element of the Weyl
group. The structure sheaf is a module over `D_λ` for `λ = -ρ`. The intertwining functor of `w`
sends it to zero, because every polynomial on the affine line is a derivative.

## Main definitions and results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `lineIntertwining`: the data of the intertwining functor from `-ρ` to `ρ`.
* `lineStructureSheaf`: the structure sheaf.
* `isZero_lineIntertwining`: the intertwining functor sends it to zero.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra Matrix Matrix.GeneralLinearGroup Polynomial

namespace ComplementaryLemmas.RegularFunctions

variable {k : Type u} [Field k]

/-- The upper triangular matrices in `GL(2)`. -/
theorem mem_borel_two_iff {g : GL (Fin 2) k} : g ∈ borel (Fin 2) k ↔ g 1 0 = 0 :=
  ⟨fun h ↦ h (by decide), fun h i j hij ↦ by
    obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
      change j < i at hij
      omega
    exact h⟩

variable (k) in
/-- The regular functions on the group of upper triangular matrices. -/
abbrev borelTwo : RegularFunctions k (borel (Fin 2) k) :=
  (generalLinear k (Fin 2)).restrict (borel (Fin 2) k)

variable (k) in
/-- The restriction to `B` of a product of an entry of a matrix and an entry of its inverse. -/
def borelFunction (i j : Fin 2) : (borelTwo k).Ring :=
  comap (borel (Fin 2) k).subtype (comp_subtype_mem _ _)
    (generalLinearEntries k (Fin 2) i j * antipode k (generalLinearEntries k (Fin 2) 0 0))

/-- The values of these functions. -/
theorem eval_borelFunction (i j : Fin 2) (b : borel (Fin 2) k) :
    (borelTwo k).eval b (borelFunction k i j) =
      (b : GL (Fin 2) k) i j * (b : GL (Fin 2) k)⁻¹ 0 0 := rfl

/-- The first diagonal entry of the inverse of an upper triangular matrix. -/
theorem mul_inv_zero_zero (b : borel (Fin 2) k) :
    (b : GL (Fin 2) k) 0 0 * (b : GL (Fin 2) k)⁻¹ 0 0 = 1 := by
  have h := congrFun (congrFun (Units.mul_inv (b : GL (Fin 2) k)) 0) 0
  rwa [Matrix.mul_apply, Fin.sum_univ_two, mem_borel_two_iff.1 (InvMemClass.inv_mem b.2), mul_zero,
    add_zero] at h

/-- The coordinate of the affine line of a product of upper triangular matrices. -/
theorem eval_mul_borelFunction (b b' : borel (Fin 2) k) :
    (borelTwo k).eval (b * b') (borelFunction k 0 1) =
      (borelTwo k).eval b' (borelFunction k 0 1) +
      (borelTwo k).eval b (borelFunction k 0 1) *
        (borelTwo k).eval b' (borelFunction k 1 1) := by
  simp only [eval_borelFunction, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  rw [mem_borel_two_iff.1 (InvMemClass.inv_mem b.2)]
  linear_combination (b' : GL (Fin 2) k) 0 1 * (b' : GL (Fin 2) k)⁻¹ 0 0 * mul_inv_zero_zero b

section Infinite

variable [Infinite k] (η : PointDerivation k (borelTwo k).Ring)

/-- The derivatives of these functions at the unit. -/
theorem toForm_borelFunction (i : Fin 2) :
    PointDerivation.toForm k _ η (borelFunction k i 1) =
      borelMatrix k (Fin 2) η i 1 -
        (1 : Matrix (Fin 2) (Fin 2) k) i 1 * borelMatrix k (Fin 2) η 0 0 := by
  have h (i j : Fin 2) : Coalgebra.counit (R := k) (generalLinearEntries k (Fin 2) i j) =
      (1 : Matrix (Fin 2) (Fin 2) k) i j := rfl
  change PointDerivation.toForm k _ (subgroupDifferential _ _ η) (generalLinearEntries k (Fin 2) i 1
    * antipode k (generalLinearEntries k (Fin 2) 0 0)) = _
  rw [PointDerivation.toForm_mul, toForm_antipode, counit_antipode, h, h, Matrix.one_apply_eq]
  change (1 : Matrix (Fin 2) (Fin 2) k) i 1 * -borelMatrix k (Fin 2) η 0 0 +
    borelMatrix k (Fin 2) η i 1 * 1 = _
  ring

/-- The derivative of the coordinate of the affine line. -/
theorem invariantDerivation_borelFunction :
    Published3.invariantDerivation k _ η (borelFunction k 0 1) =
      borelMatrix k (Fin 2) η 0 1 • 1 +
        (borelMatrix k (Fin 2) η 1 1 - borelMatrix k (Fin 2) η 0 0) • borelFunction k 0 1 := by
  have h := comul_eq_sum (a := ![1, borelFunction k 0 1]) (b := ![borelFunction k 0 1,
    borelFunction k 1 1]) fun b b' ↦ (eval_mul_borelFunction b b').trans (by simp)
  change TensorProduct.rid k _ ((PointDerivation.toForm k _ η).lTensor _ (Coalgebra.comul _)) = _
  rw [h]
  simp [toForm_borelFunction]

end Infinite

section Stabilizer

variable {w : GL (Fin 2) k} (h0 : w 0 0 = 0) (h1 : w 1 1 = 0)

include h0 h1 in
/-- The entries of an invertible matrix with zeros on the diagonal. -/
theorem antidiagonal_ne_zero : w 0 1 ≠ 0 ∧ w 1 0 ≠ 0 := by
  have e0 := congrFun (congrFun (Units.mul_inv w) 0) 0
  have e1 := congrFun (congrFun (Units.mul_inv w) 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, h0, zero_mul, zero_add] at e0
  rw [Matrix.mul_apply, Fin.sum_univ_two, h1, zero_mul, add_zero] at e1
  exact ⟨fun h ↦ by simp [h] at e0, fun h ↦ by simp [h] at e1⟩

include h0 h1 in
/-- The stabilizer of two points of the projective line consists of diagonal matrices. -/
theorem mem_pairStabilizer_iff {h : GL (Fin 2) k} :
    h ∈ pairStabilizer (borel (Fin 2) k) w ↔ h 1 0 = 0 ∧ h 0 1 = 0 := by
  obtain ⟨hw, hw'⟩ := antidiagonal_ne_zero h0 h1
  refine Subgroup.mem_inf.trans (and_congr mem_borel_two_iff ?_)
  rw [Subgroup.mem_comap, mem_borel_two_iff]
  have hy : w * (MulAut.conj w⁻¹).toMonoidHom h = h * w := by simp [mul_assoc]
  have e : (w * (MulAut.conj w⁻¹).toMonoidHom h : GL (Fin 2) k) 0 0 =
      (h * w : GL (Fin 2) k) 0 0 := by rw [hy]
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, h0, zero_mul, zero_add, mul_zero, zero_add] at e
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · rw [h', mul_zero, eq_comm, mul_eq_zero] at e
    exact e.resolve_right hw'
  · rw [h', zero_mul, mul_eq_zero] at e
    exact e.resolve_left hw

include h0 h1 in
/-- The functions on the upper triangular matrices that are invariant under the stabilizer are the
polynomials in the coordinate. -/
theorem exists_aeval_eq [Infinite k]
    (a : ((generalLinear k (Fin 2)).semiInvariants (borel (Fin 2) k) w 1).toSubmodule) :
    ∃ p : k[X], aeval (borelFunction k 0 1) p = a.1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hn (t : Multiplicative k) : transvectionHom h01 t ∈ borel (Fin 2) k :=
    mem_borel_two_iff.2 (by rw [transvectionHom_apply]; simp)
  let n : Multiplicative k →* borel (Fin 2) k := (transvectionHom h01).codRestrict _ hn
  have hn' (f : borel (Fin 2) k → k) (hf : f ∈ (borelTwo k).toSubalgebra) :
      (fun t ↦ f (n t)) ∈ (additive k).toSubalgebra := by
    obtain ⟨f, hf, rfl⟩ := hf
    exact transvectionHom_mem h01 f hf
  obtain ⟨p, hp⟩ := (aeval_additiveCoordinate_bijective k).2 (comap n hn' a.1)
  refine ⟨p, Ring.ext fun b ↦ ?_⟩
  let x : k := (borelTwo k).eval b (borelFunction k 0 1)
  have h2 : (b : GL (Fin 2) k) * (transvectionHom h01 (.ofAdd x))⁻¹ ∈
      pairStabilizer (borel (Fin 2) k) w := by
    refine (mem_pairStabilizer_iff h0 h1).2
      ⟨mem_borel_two_iff.1 (mul_mem b.2 (InvMemClass.inv_mem (hn _))), ?_⟩
    rw [← map_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, transvectionHom_apply,
      transvectionHom_apply]
    have e : (b : GL (Fin 2) k) 0 0 * x = (b : GL (Fin 2) k) 0 1 := by
      change _ * ((b : GL (Fin 2) k) 0 1 * (b : GL (Fin 2) k)⁻¹ 0 0) = _
      linear_combination (b : GL (Fin 2) k) 0 1 * mul_inv_zero_zero b
    simp [e]
  have h3 := a.2 ⟨_, h2⟩ (n (.ofAdd x))
  have h4 : Subgroup.inclusion inf_le_left (⟨_, h2⟩ : pairStabilizer (borel (Fin 2) k) w) *
      n (.ofAdd x) = b := Subtype.ext (inv_mul_cancel_right _ _)
  rw [h4, MonoidHom.one_apply, Units.val_one, one_mul] at h3
  have h5 := congrArg ((additive k).eval (.ofAdd x)) hp
  rw [eval_aeval_additiveCoordinate, eval_comap, ← h3] at h5
  rw [← h5, ← aeval_algHom_apply, coe_aeval_eq_eval]
  rfl

include h0 h1 in
/-- The polynomials in the coordinate are invariant under the stabilizer. -/
theorem aeval_mem_semiInvariants (p : k[X]) :
    aeval (borelFunction k 0 1) p ∈
      ((generalLinear k (Fin 2)).semiInvariants (borel (Fin 2) k) w 1).toSubmodule := fun h b ↦ by
  have e : (borelTwo k).eval (Subgroup.inclusion inf_le_left h)
      (borelFunction k 0 1) = 0 := by
    rw [eval_borelFunction]
    exact mul_eq_zero_of_left ((mem_pairStabilizer_iff h0 h1).1 h.2).2 _
  rw [MonoidHom.one_apply, Units.val_one, one_mul, ← aeval_algHom_apply, ← aeval_algHom_apply,
    eval_mul_borelFunction, e, zero_mul, add_zero]

include h0 h1 in
/-- Over a field of characteristic zero the derivative in the coordinate is surjective on the
functions that are invariant under the stabilizer. -/
theorem surjective_semiInvariantsField [CharZero k]
    {η : PointDerivation k (borelTwo k).Ring}
    (hη : borelMatrix k (Fin 2) η = single 0 1 1) :
    Function.Surjective
      ((generalLinear k (Fin 2)).semiInvariantsField (borel (Fin 2) k) w 1 η) := fun a ↦ by
  obtain ⟨p, hp⟩ := exists_aeval_eq h0 h1 a
  obtain ⟨q, rfl⟩ : ∃ q, derivative q = p := by
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p + q, derivative_add⟩
    | monomial n c =>
      refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
      rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        div_mul_cancel₀ _ n.cast_add_one_ne_zero]
  refine ⟨⟨_, aeval_mem_semiInvariants h0 h1 q⟩, Subtype.ext ?_⟩
  change Published3.invariantDerivation k _ η (aeval (borelFunction k 0 1) q) = a
  rw [Derivation.map_aeval, invariantDerivation_borelFunction, hη, ← hp]
  simp

end Stabilizer

section Intertwining

open BeilinsonBernstein

variable [CharZero k] {w : GL (Fin 2) k} (h0 : w 0 0 = 0) (h1 : w 1 1 = 0)

/-- Half the sum of the positive roots has the value `(a - d) / 2` at an upper triangular matrix
with the diagonal entries `a` and `d`. -/
theorem rho_borel_two
    (η : PointDerivation k (borelTwo k).Ring) :
    (generalLinear k (Fin 2)).rho (borel (Fin 2) k) η =
      2⁻¹ * (borelMatrix k (Fin 2) η 0 0 - borelMatrix k (Fin 2) η 1 1) := by
  have h : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  refine congrArg (2⁻¹ * ·) ((trace_ad_borel η).trans ?_)
  rw [h, Finset.sum_singleton]

include h0 h1 in
/-- The element `w` changes the sign of half the sum of the positive roots. -/
theorem rho_adjoint {η η' : PointDerivation k (borelTwo k).Ring}
    (h : (generalLinear k (Fin 2)).adjoint w (subgroupDifferential _ _ η) =
      subgroupDifferential _ _ η') :
    (generalLinear k (Fin 2)).rho (borel (Fin 2) k) η' =
      -(generalLinear k (Fin 2)).rho (borel (Fin 2) k) η := by
  have e : borelMatrix k (Fin 2) η' * w = w * borelMatrix k (Fin 2) η := by
    have h2 : borelMatrix k (Fin 2) η' = w * borelMatrix k (Fin 2) η * (w⁻¹ : GL (Fin 2) k) :=
      (congrArg (generalLinearLieEquiv k (Fin 2)) h).symm.trans
        (generalLinearLieEquiv_adjoint w _)
    rw [h2, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have e0 := congrFun (congrFun e 0) 1
  have e1 := congrFun (congrFun e 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h0, h1,
    borelMatrix_apply_eq_zero _ (zero_lt_one (α := Fin 2)), mul_zero, zero_mul, zero_add,
    add_zero] at e0 e1
  obtain ⟨hw, hw'⟩ := antidiagonal_ne_zero h0 h1
  have h00 : borelMatrix k (Fin 2) η' 0 0 = borelMatrix k (Fin 2) η 1 1 :=
    mul_right_cancel₀ hw (e0.trans (mul_comm _ _))
  have h11 : borelMatrix k (Fin 2) η' 1 1 = borelMatrix k (Fin 2) η 0 0 :=
    mul_right_cancel₀ hw' (e1.trans (mul_comm _ _))
  rw [rho_borel_two, rho_borel_two, h00, h11]
  ring

/-- The data of the intertwining functor of the projective line from `-ρ` to `ρ`. -/
def lineIntertwining (w : GL (Fin 2) k) (h0 : w 0 0 = 0) (h1 : w 1 1 = 0) :
    IntertwiningData (generalLinear k (Fin 2)) (borel (Fin 2) k) where
  w := w
  source := -(generalLinear k (Fin 2)).rho (borel (Fin 2) k)
  target := (generalLinear k (Fin 2)).rho (borel (Fin 2) k)
  target_adjoint _ _ := rho_adjoint h0 h1

variable (k) in
/-- The structure sheaf of the projective line as a module over `D_λ` for `λ = -ρ`. -/
def lineStructureSheaf : TwistedModules (generalLinear k (Fin 2)) (borel (Fin 2) k)
    (-(generalLinear k (Fin 2)).rho (borel (Fin 2) k)) :=
  ⟨lineBundle _ 1, by
    rw [neg_add_cancel]
    exact isTwisted_lineBundle_one _ _⟩

/-- The intertwining functor of the projective line sends the structure sheaf to zero. -/
theorem isZero_lineIntertwining :
    Limits.IsZero ((lineIntertwining w h0 h1).I.obj (lineStructureSheaf k)) := by
  obtain ⟨η, hη⟩ := exists_borelMatrix_eq_single (k := k) (zero_le_one (α := Fin 2))
  let ρ := (generalLinear k (Fin 2)).rho (borel (Fin 2) k)
  have hχ : (ρ + ρ) η = 0 := by
    rw [LinearMap.add_apply, rho_borel_two, hη]
    simp
  have hs : Function.Surjective fun a ↦
      (generalLinear k (Fin 2)).semiInvariantsField (borel (Fin 2) k) w 1 η a - (ρ + ρ) η • a :=
    fun a ↦ by
      obtain ⟨a', ha'⟩ := surjective_semiInvariantsField h0 h1 hη a
      refine ⟨a', ?_⟩
      beta_reduce
      rw [hχ, zero_smul, sub_zero, ha']
  have : Subsingleton ((lineIntertwining w h0 h1).I.obj (lineStructureSheaf k)).obj :=
    subsingleton_twistedQuotient _ hs
  refine (Limits.IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun z ↦ ?_)))
  exact Subsingleton.elim _ _

end Intertwining

end ComplementaryLemmas.RegularFunctions
