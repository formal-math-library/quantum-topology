/-
The values of Blanchfield pairings are rational functions modulo integral Laurent polynomials, and
every Seifert matrix has a Blanchfield pairing.
-/
import Canon.Alexander.HermitianLinkingForm
import Canon.Lemmas.Alexander.Blanchfield.SeifertPairing
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Blanchfield pairings

Let `Λ = ℤ[t, t⁻¹]`. The involution of the field of fractions of `Λ` sends a sum of terms `a t ^ j`
to the sum of the terms `a t ^ (-j)` (`Checks.BlanchfieldForm.conjugation_sum`), and no other
endomorphism of the field inverts `t` (`Checks.BlanchfieldForm.eq_conjugation`). The values of
Blanchfield pairings are the elements of `ℚ(t) ⧸ Λ`
(`Checks.BlanchfieldForm.exists_ringEquiv_ratFunc`).

For a Seifert matrix `S`, an integral square matrix with `det (S - Sᵀ) = ± 1`, the formula
`xᵀ (t - 1) (S - t Sᵀ)⁻¹ ȳ` gives a nonsingular hermitian pairing of the module
`Λⁿ ⧸ (t S - Sᵀ) Λⁿ`, the Blanchfield pairing of the knots with this Seifert matrix
(`Checks.BlanchfieldForm.exists_isHermitianLinkingForm`). A hermitian pairing `β` is nonsingular if
and only if `b ↦ β(-, b)` is an isomorphism onto the linear maps to `ℚ(t) ⧸ Λ`
(`Checks.BlanchfieldForm.isHermitianLinkingForm_iff`).
-/

open Alexander LaurentPolynomial Matrix

namespace Checks.BlanchfieldForm

/-- The powers of the variable in the field of fractions. -/
theorem algebraMap_T {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] (n : ℤ) :
    algebraMap ℤ[T;T⁻¹] K (T n) = algebraMap ℤ[T;T⁻¹] K (T 1) ^ n := by
  have h (m : ℕ) : algebraMap ℤ[T;T⁻¹] K (T m) = algebraMap ℤ[T;T⁻¹] K (T 1) ^ m := by
    rw [← map_pow, T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [h, zpow_natCast]
  · rw [zpow_neg, zpow_natCast, ← h]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]

/-- The involution inverts the variable. -/
theorem conjugation_T (n : ℤ) :
    conjugation (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T n)) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-n)) := by
  simp [conjugation]

/-- On a Laurent polynomial the involution changes the signs of the exponents: it sends the sum of
the terms `a j • t ^ j` to the sum of the terms `a j • t ^ (-j)`. -/
theorem conjugation_sum (a : ℤ →₀ ℤ) :
    conjugation (a.sum fun j c => c • algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T j)) =
      a.sum fun j c => c • algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-j)) := by
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun j _ => by rw [map_zsmul, conjugation_T]

/-- The involution is the only endomorphism of the field of fractions that inverts the variable. -/
theorem eq_conjugation (σ : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹])
    (hσ : σ (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) =
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1))⁻¹) : σ = conjugation := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ[T;T⁻¹]) (RingHom.ext fun f => ?_)
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n c =>
    have hT (τ : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]) :
        τ (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (C c * T n)) =
          c * τ (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) ^ n := by
      rw [map_mul, map_mul, algebraMap_T n, map_zpow₀, eq_intCast C, map_intCast, map_intCast]
    rw [RingHom.comp_apply, RingHom.comp_apply, hT, hT, hσ, conjugation_T, algebraMap_T (-1),
      zpow_neg_one]

/-- The values of Blanchfield pairings are rational functions modulo integral Laurent polynomials:
the field of fractions of `ℤ[t, t⁻¹]` is the field `ℚ(t)` of rational functions, and a rational
function stands for zero among the values exactly if it is a sum of terms `a j • t ^ j` with
integers `a j`. -/
theorem exists_ringEquiv_ratFunc :
    ∃ e : FractionRing ℤ[T;T⁻¹] ≃+* RatFunc ℚ,
      e (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) = RatFunc.X ∧
      ∀ q, (Submodule.Quotient.mk q : BlanchfieldTarget) = 0 ↔
        ∃ a : ℤ →₀ ℤ, e q = a.sum fun j c => c • RatFunc.X ^ j := by
  -- the substitution of the variable
  let g : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
    eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hg (a : ℤ →₀ ℤ) : g (a.sum fun j c => C c * T j) = a.sum fun j c => c • RatFunc.X ^ j := by
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun j _ => by simp [g]
  have hgT : g (T 1) = RatFunc.X := by simp [g]
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun f hf => ?_
    obtain ⟨n, p, hp⟩ := f.exists_T_pow
    have hgp : g.comp Polynomial.toLaurent = (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [hgT])
    have h0 := RingHom.congr_fun hgp p
    rw [RingHom.comp_apply, hp, map_mul, hf, zero_mul, RingHom.comp_apply, eq_comm,
      map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ), Polynomial.coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Int.castRingHom ℚ).injective_int] at h0
    rw [h0, map_zero] at hp
    exact (isUnit_T (R := ℤ) n).mul_left_eq_zero.1 hp.symm
  let e : FractionRing ℤ[T;T⁻¹] →+* RatFunc ℚ := IsFractionRing.lift hinj
  have he (f : ℤ[T;T⁻¹]) : e (algebraMap ℤ[T;T⁻¹] _ f) = g f :=
    IsFractionRing.lift_algebraMap hinj f
  have hX : RatFunc.X ∈ e.fieldRange := ⟨_, (he (T 1)).trans hgT⟩
  have hpoly (p : Polynomial ℚ) : algebraMap (Polynomial ℚ) (RatFunc ℚ) p ∈ e.fieldRange := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, show RatFunc.C a = (a : RatFunc ℚ) from map_ratCast RatFunc.C a]
      exact mul_mem (SubfieldClass.ratCast_mem _ a) (pow_mem hX n)
  have hsurj : Function.Surjective e := fun r => by
    induction r using RatFunc.induction_on with
    | f p q hq => exact div_mem (hpoly p) (hpoly q)
  refine ⟨RingEquiv.ofBijective e ⟨e.injective, hsurj⟩, (he _).trans hgT, fun q => ?_⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  refine ⟨?_, fun ⟨a, ha⟩ => ⟨a.sum fun j c => C c * T j, e.injective ?_⟩⟩
  · rintro ⟨f, rfl⟩
    refine ⟨f.coeff, (he f).trans ?_⟩
    rw [← hg]
    congr 1
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    exact Finsupp.sum_congr fun j _ => single_eq_C_mul_T _ _
  · rw [he, hg]
    exact ha.symm

/-- **The Blanchfield pairing of a Seifert matrix.** If `det (S - Sᵀ) = ± 1`, then
`(x, y) ↦ xᵀ (t - 1) (S - t Sᵀ)⁻¹ ȳ` is a hermitian linking form on `Λⁿ ⧸ (t S - Sᵀ) Λⁿ`. -/
theorem exists_isHermitianLinkingForm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hS : IsUnit (S - Sᵀ).det) :
    ∃ β : ((Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range
          ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).mulVecLin) →ₗ[ℤ[T;T⁻¹]]
        ((Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range
          ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).mulVecLin) → BlanchfieldTarget,
      IsHermitianLinkingForm β ∧
      ∀ x y : Fin n → ℤ[T;T⁻¹], β (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk
          ((fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (x i)) ⬝ᵥ
            ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1 - 1) •
              ((S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C).map
                (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹) *ᵥ
              fun i => conjugation (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (y i)))) := by
  have hconj (f : ℤ[T;T⁻¹]) : conjugation (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) f) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert f) := by simp [conjugation]
  obtain ⟨β, hβ, hadd, hsmul, hswap, hinj, hsurj⟩ :=
    exists_hermitian_pairing_eq_of_seifertMatrix S conjugation hconj hS
      (LinearMap.range ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).mulVecLin).mkQ
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)
  refine ⟨⟨⟨β, fun a a' => funext (hadd a a')⟩, fun f a => funext (hsmul f a)⟩,
    ⟨hswap, ?_, ?_⟩, fun x y => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => hinj a fun b => congrFun ha b
  · intro f
    obtain ⟨a, ha⟩ := hsurj f (map_add f) (map_smulₛₗ f)
    exact ⟨a, funext ha⟩
  · have hdet : IsUnit (((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).map
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
        (det_seifertMatrix_ne_zero S hS))
    have hinv : ((S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C).map
          (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹ =
        -((((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).map
          (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹)ᵀ := by
      have hneg : (S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C).map
            (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) =
          -(((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).map
            (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))ᵀ := by
        ext i j
        simp
      rw [hneg]
      refine inv_eq_left_inv ?_
      rw [neg_mul_neg, ← transpose_mul, mul_nonsing_inv _ hdet, transpose_one]
    refine (hβ x y).trans (congrArg _ ?_)
    rw [hinv, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    congr 2
    rw [transpose_smul, map_sub, map_one, smul_neg, ← neg_smul, neg_sub]

/-- **Nonsingular means that `b ↦ β(-, b)` is an isomorphism** from the module onto the linear maps
with values in `Q ⧸ Λ`: a pairing that is linear in the first variable is a hermitian linking form
if and only if it is hermitian and has this property. -/
theorem isHermitianLinkingForm_iff {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    {β : A →ₗ[ℤ[T;T⁻¹]] A → BlanchfieldTarget} :
    IsHermitianLinkingForm β ↔
      (∀ a b (q : FractionRing ℤ[T;T⁻¹]), β a b = Submodule.Quotient.mk q →
        β b a = Submodule.Quotient.mk (conjugation q)) ∧
      Function.Bijective fun b => LinearMap.proj b ∘ₗ β := by
  have hconj (f : ℤ[T;T⁻¹]) : conjugation (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) f) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert f) := by simp [conjugation]
  have hinv (q) : conjugation (conjugation q) = q := by
    refine RingHom.congr_fun (f := conjugation.comp conjugation) (g := RingHom.id _)
      (IsLocalization.ringHom_ext (nonZeroDivisors ℤ[T;T⁻¹]) (RingHom.ext fun f => ?_)) q
    simp [hconj, LaurentPolynomial.involutive_invert f]
  have : RingHomCompTriple (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom
      (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom (RingHom.id ℤ[T;T⁻¹]) :=
    ⟨RingHom.ext LaurentPolynomial.involutive_invert⟩
  -- the conjugation of the values
  let c : BlanchfieldTarget →ₛₗ[(LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom]
      BlanchfieldTarget := Submodule.mapQ 1 1
    { toFun := conjugation
      map_add' := map_add conjugation
      map_smul' := fun r q => by simp [Algebra.smul_def, hconj] } fun q hq => by
    obtain ⟨f, rfl⟩ := Submodule.mem_one.1 hq
    exact Submodule.mem_one.2 ⟨invert f, (hconj f).symm⟩
  have hcc (v) : c (c v) = v := by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg Submodule.Quotient.mk (hinv q)
  have hcm (h : ∀ a b (q : FractionRing ℤ[T;T⁻¹]), β a b = Submodule.Quotient.mk q →
      β b a = Submodule.Quotient.mk (conjugation q)) (a b : A) : β b a = c (β a b) := by
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (β a b)
    rw [h a b q hq.symm, ← hq]
    rfl
  refine ⟨fun h => ⟨h.map_swap, fun b b' hb => h.injective (funext fun a => ?_), fun f => ?_⟩,
    fun ⟨h, hi, hs⟩ => ⟨h, fun a a' ha => hi (LinearMap.ext fun b => ?_), fun f => ?_⟩⟩
  · rw [hcm h.map_swap a b, hcm h.map_swap a b']
    exact congrArg c (LinearMap.congr_fun hb a)
  · obtain ⟨b, hb⟩ := h.surjective (c.comp f)
    exact ⟨b, LinearMap.ext fun a => (hcm h.map_swap b a).trans
      ((congrArg c (congrFun hb a)).trans (hcc (f a)))⟩
  · exact (hcm h a b).trans ((congrArg c (congrFun ha b)).trans (hcm h a' b).symm)
  · obtain ⟨a, ha⟩ := hs (c.comp f)
    exact ⟨a, funext fun b => (hcm h b a).trans
      ((congrArg c (LinearMap.congr_fun ha b)).trans (hcc (f b)))⟩

end Checks.BlanchfieldForm
