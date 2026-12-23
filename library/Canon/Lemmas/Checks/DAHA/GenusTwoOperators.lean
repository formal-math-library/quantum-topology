/-
The parameters, the shifts and the q-difference operators of the genus two spherical DAHA, and the
automorphisms of the operators for the `B` loops.
-/
import Canon.DAHA.GenusTwo.Parameters
import Canon.DAHA.GenusTwo.Twist
import Canon.Lemmas.DAHA.GenusTwo.Setting
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The operators of Arthamonov and Shakirov in the form of the paper

## Main results

* `Checks.GenusTwoOperators.exists_algEquiv_parameterField_iff`: a field with two elements `a`, `b`
  is the field `F(q^{1/4}, t^{1/4})` with its two parameters if and only if `a` and `b` are
  algebraically independent and generate it.
* `Checks.GenusTwoOperators.qShift_single_div`: a shift replaces one variable `x` by `q^{1/2} x`.
* `Checks.GenusTwoOperators.knotOperator_mem`: the genus two knot operators are q-difference
  operators.
* `Checks.GenusTwoOperators.knotOperator_not_mem_forwardOperators`: those of the `A` loops would not
  be if the inverse shifts were left out.
* `Checks.GenusTwoOperators.isBAutomorphism_iff`: the automorphism `b_{ij}` is given by its values
  on the three variables and the three shifts.
-/

noncomputable section

namespace Checks.GenusTwoOperators

open GenusTwoDAHA

section Parameters

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L]

/-- The field of parameters is the field of rational functions in `q^{1/4}` and `t^{1/4}`: a field
with two elements is isomorphic to it, with the parameters going to these elements, if and only if
they are algebraically independent and generate the field. -/
theorem exists_algEquiv_parameterField_iff (a b : L) :
    (∃ e : ParameterField F ≃ₐ[F] L, e (qFourth F : ParameterField F) = a ∧
      e (tFourth F : ParameterField F) = b) ↔
    AlgebraicIndependent F ![a, b] ∧ IntermediateField.adjoin F {a, b} = ⊤ := by
  have hp : ![(qFourth F : ParameterField F), (tFourth F : ParameterField F)] =
      IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F) (ParameterField F) ∘ MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨e, rfl, rfl⟩
    constructor
    · have h := ((MvPolynomial.algebraicIndependent_X (Fin 2) F).map'
        (f := IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F) (ParameterField F))
        (IsFractionRing.injective _ _)).map' (f := e.toAlgHom) e.injective
      rw [← hp] at h
      convert h using 1
      funext i
      fin_cases i <;> rfl
    · have key : ∀ p : MvPolynomial (Fin 2) F, e (algebraMap _ (ParameterField F) p) ∈
          IntermediateField.adjoin F {e (qFourth F), e (tFourth F)} := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C r =>
          have h : e (algebraMap _ (ParameterField F) (MvPolynomial.C r)) = algebraMap F L r :=
            (congrArg e (IsScalarTower.algebraMap_apply F (MvPolynomial (Fin 2) F)
              (ParameterField F) r).symm).trans (e.commutes r)
          exact h ▸ IntermediateField.algebraMap_mem _ r
        | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
        | mul_X p i hp =>
          rw [map_mul, map_mul]
          refine mul_mem hp (IntermediateField.subset_adjoin _ _ ?_)
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨p, r, -, h⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) F) (e.symm y)
      rw [← e.apply_symm_apply y, ← h, map_div₀]
      exact div_mem (key p) (key r)
  · rintro ⟨hi, ht⟩
    have hr : IntermediateField.adjoin F (Set.range ![a, b]) = ⊤ := by
      rw [← ht, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
      rfl
    let e := (hi.aevalEquivField.trans (IntermediateField.equivOfEq hr)).trans
      IntermediateField.topEquiv
    have he : ∀ i, e (algebraMap (MvPolynomial (Fin 2) F) (ParameterField F) (MvPolynomial.X i)) =
        ![a, b] i := fun i =>
      (hi.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i)
    exact ⟨e, he 0, he 1⟩

end Parameters

variable {K : Type*} [Field K]

/-- **The shift.**  It sends `f(…, x, …)` to `f(…, q^{1/2} x, …)`, where `f = p / r` is a rational
function and `s = q^{1/2}`. -/
theorem qShift_single_div (s : Kˣ) (i : Fin 3) (p r : MvPolynomial (Fin 3) K) :
    qShift s (Pi.single i 1) (MvPolynomial.aeval X p / MvPolynomial.aeval X r) =
      MvPolynomial.aeval (Function.update X i ((s : K) • X i)) p /
        MvPolynomial.aeval (Function.update X i ((s : K) • X i)) r := by
  have h : (fun k => qShift s (Pi.single i 1) (X k : RatFun K)) =
      Function.update X i ((s : K) • X i) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp [qShift_X, Algebra.smul_def]
    · simp [qShift_X, hk]
  have key : ∀ p : MvPolynomial (Fin 3) K, qShift s (Pi.single i 1) (MvPolynomial.aeval X p) =
      MvPolynomial.aeval (Function.update X i ((s : K) • X i)) p := fun p => by
    rw [← h]
    exact MvPolynomial.comp_aeval_apply X (qShift s (Pi.single i 1)).toAlgHom p
  rw [map_div₀, key, key]

variable (K) in
/-- The operators generated by the rational functions and the three shifts, without the inverses of
the shifts. -/
def forwardOperators (s : Kˣ) : Subalgebra K (Module.End K (RatFun K)) :=
  Algebra.adjoin K (Set.range (fun i : Fin 3 => (qShift s (Pi.single i 1)).toLinearMap) ∪
    Set.range (Algebra.lmul K (RatFun K)))

/-- The shift with the exponents zero is the identity. -/
theorem qShift_zero (s : Kˣ) : qShift s 0 = (AlgEquiv.refl : RatFun K ≃ₐ[K] RatFun K) :=
  ratFun_algEquiv_ext fun i => by simp [qShift_X]

/-- Operators without inverse shifts are combinations of products of the three shifts. -/
theorem forwardOperators_le {s : Kˣ} {d : Module.End K (RatFun K)} (hd : d ∈ forwardOperators K s) :
    (d : RatFun K → RatFun K) ∈ Submodule.span (RatFun K)
      ((fun e : Fin 3 → ℤ => (qShift s e : RatFun K → RatFun K)) '' {e | 0 ≤ e}) := by
  set M := Submodule.span (RatFun K)
    ((fun e : Fin 3 → ℤ => (qShift s e : RatFun K → RatFun K)) '' {e | 0 ≤ e})
  suffices ∀ g ∈ M, (fun f => d (g f)) ∈ M from
    this id (Submodule.subset_span ⟨0, le_refl (0 : Fin 3 → ℤ), by
      simp only [qShift_zero]
      rfl⟩)
  induction hd using Algebra.adjoin_induction with
  | mem d hd =>
    rcases hd with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨e, he, rfl⟩ := hg
        have h : (0 : Fin 3 → ℤ) ≤ Pi.single i 1 + e :=
          add_nonneg (Pi.single_nonneg.2 zero_le_one) he
        exact Submodule.subset_span
          ⟨_, h, funext fun f => (DFunLike.congr_fun (qShift_trans s (Pi.single i 1) e) f).symm⟩
      | zero =>
        convert M.zero_mem
        exact map_zero (qShift s (Pi.single i 1))
      | add g g' _ _ hg hg' =>
        convert add_mem hg hg' using 1
        exact funext fun f => map_add (qShift s (Pi.single i 1)) _ _
      | smul c g _ hg =>
        convert M.smul_mem (qShift s (Pi.single i 1) c) hg using 1
        exact funext fun f => map_mul (qShift s (Pi.single i 1)) _ _
    · exact fun g hg => M.smul_mem c hg
  | algebraMap r =>
    intro g hg
    convert M.smul_mem (algebraMap K (RatFun K) r) hg using 1
    exact funext fun f => Algebra.smul_def r (g f)
  | add d d' _ _ hd hd' => exact fun g hg => add_mem (hd g hg) (hd' g hg)
  | mul d d' _ _ hd hd' => exact fun g hg => hd _ (hd' g hg)

/-- The genus two knot operators are q-difference operators. -/
theorem knotOperator_mem (u w : Kˣ) (l : Loop) :
    knotOperator u w l ∈ qDifferenceOperators K (u ^ 2) := by
  cases l with
  | B k => exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  | A k => exact Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ =>
      mul_mem (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))

/-- The coefficient of the product of the two inverse shifts is not zero. -/
theorem shiftCoefficient_ne_zero (w : Kˣ) (k : Fin 3) : shiftCoefficient w k (-1) (-1) ≠ 0 := by
  have hx := fun i => X_ne_zero (K := K) i
  have hsub : ∀ i, (X i - (X i)⁻¹ : RatFun K) ≠ 0 := fun i h => by
    refine X_sq_ne_one (K := K) i ?_
    rw [sq]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ (hx i)
  have hw : (w : K) ^ 2 ≠ 0 := pow_ne_zero _ w.ne_zero
  have hτ : algebraMap K (RatFun K) ((w : K) ^ 2) ≠ 0 := (map_ne_zero _).2 hw
  have C : ∀ r : K, algebraMap (MvPolynomial (Fin 3) K) (RatFun K) (MvPolynomial.C r) =
      algebraMap K (RatFun K) r := fun r =>
    (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (RatFun K) r).symm
  have h₁ : (k + 1 : Fin 3) ≠ k ∧ (k + 2 : Fin 3) ≠ k := by
    fin_cases k <;> decide
  have n₁ : algebraMap K (RatFun K) ((w : K) ^ 2) * X k ≠ X (k + 1) * X (k + 2) := by
    intro h
    have h' : MvPolynomial.C ((w : K) ^ 2) * MvPolynomial.X k =
        MvPolynomial.X (k + 1) * (MvPolynomial.X (k + 2) : MvPolynomial (Fin 3) K) :=
      IsFractionRing.injective _ (RatFun K) (by
        rw [map_mul, map_mul, C]
        exact h)
    simpa [h₁.1] using congrArg (MvPolynomial.eval (Pi.single k 1)) h'
  have n₂ : algebraMap K (RatFun K) ((w : K) ^ 2) ≠ X k * (X (k + 1) * X (k + 2)) := by
    intro h
    have h' : MvPolynomial.C ((w : K) ^ 2) = MvPolynomial.X k *
        (MvPolynomial.X (k + 1) * (MvPolynomial.X (k + 2) : MvPolynomial (Fin 3) K)) :=
      IsFractionRing.injective _ (RatFun K) (by
        rw [map_mul, map_mul, C]
        exact h)
    simpa using congrArg (MvPolynomial.eval 0) h'
  simp only [shiftCoefficient, zpow_neg_one]
  have a := hx k
  have b := hx (k + 1)
  have c := hx (k + 2)
  refine div_ne_zero (mul_ne_zero (by simp) (mul_ne_zero ?_ ?_)) (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hτ (mul_ne_zero (inv_ne_zero b) (inv_ne_zero c))) (hsub _)) (hsub _))
  · refine sub_ne_zero.2 fun h => n₁ ?_
    field_simp at h
    exact h.symm
  · refine sub_ne_zero.2 fun h => n₂ ?_
    field_simp at h
    linear_combination -h

/-- The inverse shifts are needed: without them the operators of the `A` loops are missing. -/
theorem knotOperator_not_mem_forwardOperators {u w : Kˣ} (hu : ∀ n : ℤ, (u : K) ^ n = 1 → n = 0)
    (k : Fin 3) : knotOperator u w (.A k) ∉ forwardOperators K (u ^ 2) := by
  intro hd
  obtain ⟨l, hl, h⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination (RatFun K)).1 (forwardOperators_le hd)
  have hv : LinearIndependent (RatFun K)
      fun e : Fin 3 → ℤ => (qShift (u ^ 2) e : RatFun K → RatFun K) := by
    refine (linearIndependent_monoidHom (RatFun K) (RatFun K)).comp
      (fun e : Fin 3 → ℤ => (qShift (u ^ 2) e).toRingEquiv.toMonoidHom)
      fun e f h => funext fun i => ?_
    have h1 : qShift (u ^ 2) e (X i) = qShift (u ^ 2) f (X i) := DFunLike.congr_fun h (X i)
    rw [qShift_X, qShift_X] at h1
    have h2 := (algebraMap K (RatFun K)).injective (mul_right_cancel₀ (X_ne_zero i) h1)
    have h3 := hu (2 * e i - 2 * f i) (by
      rw [zpow_sub₀ u.ne_zero, zpow_mul, zpow_mul, zpow_ofNat, ← Units.val_pow_eq_pow_val, h2,
        div_self (zpow_ne_zero _ (u ^ 2).ne_zero)])
    omega
  let c : (Fin 3 → ℤ) →₀ RatFun K := ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
    Finsupp.single (Pi.single (k + 1) a + Pi.single (k + 2) b) (shiftCoefficient w k a b)
  have hc : Finsupp.linearCombination (RatFun K)
      (fun e : Fin 3 → ℤ => (qShift (u ^ 2) e : RatFun K → RatFun K)) c =
        (knotOperator u w (.A k) : RatFun K → RatFun K) := by
    funext f
    simp [c, knotOperator, Finsupp.linearCombination_single]
  have e : l = c := hv (h.trans hc.symm)
  have h0 : c (Pi.single (k + 1) (-1) + Pi.single (k + 2) (-1)) =
      shiftCoefficient w k (-1) (-1) := by
    fin_cases k <;> simp [c, funext_iff, Fin.forall_fin_succ]
  have h1 := hl (Finsupp.mem_support_iff.2 (e ▸ h0 ▸ shiftCoefficient_ne_zero w k :
    l (Pi.single (k + 1) (-1) + Pi.single (k + 2) (-1)) ≠ 0)) (k + 1)
  fin_cases k <;> simp at h1

/-- Homomorphisms from the rational functions to an algebra are determined by the variables. -/
theorem ratFun_algHom_ext {B : Type*} [Semiring B] [Algebra K B] {f g : RatFun K →ₐ[K] B}
    (h : ∀ i, f (X i) = g (X i)) : f = g := by
  have key : f.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K)) =
      g.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K)) := by
    refine AlgHom.ext fun p => ?_
    induction p using MvPolynomial.induction_on with
    | C r => exact (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      exact congrArg _ (h i)
  refine AlgHom.ext fun v => ?_
  obtain ⟨p, r, hr, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 3) K) v
  have hr0 : algebraMap (MvPolynomial (Fin 3) K) (RatFun K) r ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hr
  have hp := DFunLike.congr_fun key p
  have hr' := DFunLike.congr_fun key r
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] at hp hr'
  have inv : f (algebraMap _ (RatFun K) r)⁻¹ = g (algebraMap _ (RatFun K) r)⁻¹ := by
    rw [← mul_one (f _), ← map_one g, ← mul_inv_cancel₀ hr0, map_mul, ← hr', ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hr0, map_one, one_mul]
  rw [div_eq_mul_inv, map_mul, map_mul, hp, inv]

/-- The multiplication by a rational function, as a q-difference operator. -/
def mulOperator (s : Kˣ) : RatFun K →ₐ[K] qDifferenceOperators K s :=
  (Algebra.lmul K (RatFun K)).codRestrict _ fun f => Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)

/-- The operator of multiplication by `f` sends `g` to `f * g`. -/
theorem mulOperator_apply (s : Kˣ) (f g : RatFun K) :
    (mulOperator s f : Module.End K (RatFun K)) g = f * g := rfl

/-- The shift of one variable, as a q-difference operator. -/
def shiftOperator (s : Kˣ) (i : Fin 3) : qDifferenceOperators K s :=
  ⟨(qShift s (Pi.single i 1)).toLinearMap, Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)⟩

/-- **The automorphism `b_{ij}`.**  An automorphism of the q-difference operators is `b_{ij}` if and
only if it fixes the three variables and the shifts of the two other variables, and sends the shift
`δ` of `x_{ij}` to `q^{1/4} x_{ij} δ`. -/
theorem isBAutomorphism_iff (u : Kˣ) (k : Fin 3)
    (β : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2)) :
    IsBAutomorphism u k β ↔
      (∀ i, β (mulOperator _ (X i)) = mulOperator _ (X i)) ∧
      β (shiftOperator _ k) = (u : K) • (mulOperator _ (X k) * shiftOperator _ k) ∧
      ∀ i, i ≠ k → β (shiftOperator _ i) = shiftOperator _ i := by
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨fun i => hf (X i) _ rfl, Subtype.ext ?_, fun i hi => Subtype.ext ?_⟩
    · rw [hs k _ rfl, if_pos rfl]
      refine LinearMap.ext fun f => ?_
      simp [mulOperator_apply, shiftOperator, Algebra.smul_def, mul_assoc]
    · rw [hs i _ rfl, if_neg hi]
  · rintro ⟨hX, hk, hi⟩
    have hf : β.toAlgHom.comp (mulOperator (u ^ 2)) = mulOperator (u ^ 2) :=
      ratFun_algHom_ext hX
    refine ⟨fun f d hd => ?_, fun i d hd => ?_⟩
    · obtain rfl : d = mulOperator _ f := Subtype.ext hd
      exact DFunLike.congr_fun hf f
    · obtain rfl : d = shiftOperator _ i := Subtype.ext hd
      split_ifs with h
      · subst h
        rw [hk]
        refine LinearMap.ext fun f => ?_
        simp [mulOperator_apply, shiftOperator, Algebra.smul_def, mul_assoc]
      · rw [hi i h]

end Checks.GenusTwoOperators

end
