import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Core
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Atlases
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Laurent polynomials in the coordinates of a chart

The value of a Laurent polynomial is a ring homomorphism at a point without zero coordinates and
is injective at algebraically independent coordinates. The good Laurent polynomials are the
functions with a Laurent polynomial in every chart, and the good positive ones those with a
Laurent polynomial without negative coefficients in every chart.

## Main statements

* `evalLP_injective`: a function has at most one Laurent polynomial in a chart.
* `exists_evalLP_xAtlas`, `coeff_nonneg_xAtlas` and their companions for the `A`-space.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov TrivalentRibbonGraph

variable {E : Type*} [Fintype E] {K : Type*} [Field K]

section Eval

/-- The Laurent monomials at a point without zero coordinates, as a homomorphism. -/
noncomputable def monomialHom (x : E → K) (hx : ∀ e, x e ≠ 0) :
    Multiplicative (E → ℤ) →* K where
  toFun m := ∏ e, x e ^ m.toAdd e
  map_one' := by simp
  map_mul' m n := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => by rw [toAdd_mul, Pi.add_apply, zpow_add₀ (hx e)]

/-- The value at a point without zero coordinates, as a ring homomorphism. -/
noncomputable def evalHom (x : E → K) (hx : ∀ e, x e ≠ 0) : LPoly E →+* K :=
  (AddMonoidAlgebra.lift ℤ K (E → ℤ) (monomialHom x hx)).toRingHom

/-- The homomorphism of the values is the value. -/
theorem evalHom_apply (x : E → K) (hx : ∀ e, x e ≠ 0) (P : LPoly E) :
    evalHom x hx P = evalLP x P := by
  change AddMonoidAlgebra.lift ℤ K (E → ℤ) (monomialHom x hx) P = _
  rw [AddMonoidAlgebra.lift_apply]
  exact Finset.sum_congr rfl fun m _ => zsmul_eq_mul _ _

/-- The value of a monomial. -/
theorem evalLP_single (x : E → K) (m : E → ℤ) (c : ℤ) :
    evalLP x (AddMonoidAlgebra.single m c) = c * ∏ e, x e ^ m e := by
  simp [evalLP, Finsupp.sum_single_index]

/-- The value of the zero polynomial. -/
theorem evalLP_zero (x : E → K) : evalLP x (0 : LPoly E) = 0 := by
  simp [evalLP]

/-- The value is additive. -/
theorem evalLP_add (x : E → K) (P Q : LPoly E) :
    evalLP x (P + Q) = evalLP x P + evalLP x Q := by
  classical
  simp only [evalLP, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) fun _ c d => by push_cast; ring

/-- The value of a sum. -/
theorem evalLP_sum {ι : Type*} (x : E → K) (s : Finset ι) (P : ι → LPoly E) :
    evalLP x (∑ i ∈ s, P i) = ∑ i ∈ s, evalLP x (P i) :=
  map_sum (⟨⟨evalLP x, evalLP_zero x⟩, evalLP_add x⟩ : LPoly E →+ K) P s

variable {x : E → K}

/-- The value is multiplicative at a point without zero coordinates. -/
theorem evalLP_mul (hx : ∀ e, x e ≠ 0) (P Q : LPoly E) :
    evalLP x (P * Q) = evalLP x P * evalLP x Q := by
  simp only [← evalHom_apply x hx, map_mul]

/-- The value of the constant one. -/
theorem evalLP_one (x : E → K) : evalLP x (1 : LPoly E) = 1 := by
  rw [AddMonoidAlgebra.one_def, evalLP_single]
  simp

/-- The value of a power. -/
theorem evalLP_pow (hx : ∀ e, x e ≠ 0) (P : LPoly E) (n : ℕ) :
    evalLP x (P ^ n) = evalLP x P ^ n := by
  simp only [← evalHom_apply x hx, map_pow]

/-- At algebraically independent coordinates a Laurent polynomial is determined by its value. -/
theorem evalLP_injective (hx : AlgebraicIndependent ℤ x) : Function.Injective (evalLP x) := by
  classical
  have h0 : ∀ e, x e ≠ 0 := hx.ne_zero
  intro P Q h
  suffices key : ∀ R : LPoly E, evalLP x R = 0 → R = 0 by
    apply sub_eq_zero.1 (key _ ?_)
    rw [← evalHom_apply x h0, map_sub, evalHom_apply, evalHom_apply, h, sub_self]
  intro R hR
  obtain ⟨N, hN⟩ : ∃ N : E → ℕ, ∀ m ∈ R.coeff.support, ∀ e, 0 ≤ m e + N e :=
    ⟨fun e => R.coeff.support.sup fun m => (m e).natAbs, fun m hm e => by
      have := Finset.le_sup (f := fun m : E → ℤ => (m e).natAbs) hm
      simp only at this ⊢
      omega⟩
  let up : (E → ℤ) → (E →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm fun e => (m e + N e).toNat
  have hup : ∀ m ∈ R.coeff.support, ∀ n ∈ R.coeff.support, up m = up n → m = n := by
    intro m hm n hn he
    funext e
    have h1 := congrArg (fun u : E →₀ ℕ => (u e : ℤ)) he
    simp only [up, Finsupp.coe_equivFunOnFinite_symm, Int.toNat_of_nonneg (hN m hm e),
      Int.toNat_of_nonneg (hN n hn e)] at h1
    omega
  have hev : MvPolynomial.aeval x (∑ m ∈ R.coeff.support,
      MvPolynomial.monomial (up m) (R.coeff m)) = (∏ e, x e ^ N e) * evalLP x R := by
    simp only [map_sum, evalLP, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun e => pow_zero _,
      mul_left_comm, ← Finset.prod_mul_distrib]
    simp only [algebraMap_int_eq, eq_intCast]
    refine congrArg _ (Finset.prod_congr rfl fun e _ => ?_)
    simp only [up, Finsupp.coe_equivFunOnFinite_symm]
    rw [← zpow_natCast (x e) (N e), ← zpow_natCast, Int.toNat_of_nonneg (hN m hm e),
      ← zpow_add₀ (h0 e), add_comm]
  have hz : (∑ m ∈ R.coeff.support, MvPolynomial.monomial (up m) (R.coeff m)) = 0 :=
    hx.eq_zero_of_aeval_eq_zero _ (by rw [hev, hR, mul_zero])
  ext m
  by_contra hm
  have hm' : m ∈ R.coeff.support := Finsupp.mem_support_iff.2 hm
  have hc := congrArg (MvPolynomial.coeff (up m)) hz
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m, MvPolynomial.coeff_monomial,
    if_pos rfl, MvPolynomial.coeff_zero] at hc
  · exact hm hc
  · intro n hn hne
    rw [MvPolynomial.coeff_monomial, if_neg fun he => hne (hup n hn m hm' he)]
  · exact fun h => absurd hm' h

/-- The coefficients of a product of Laurent polynomials without negative coefficients are not
negative. -/
theorem coeff_mul_nonneg {P Q : LPoly E} (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m)
    (m : E → ℤ) : 0 ≤ (P * Q).coeff m := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hP a) (hQ b)
  · exact le_rfl

/-- The ring generated by the coordinates and their inverses consists of the values of the
Laurent polynomials. -/
theorem mem_subring_closure_iff_evalLP (hx : ∀ e, x e ≠ 0) (f : K) :
    f ∈ Subring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) ↔
      ∃ P : LPoly E, evalLP x P = f := by
  classical
  constructor
  · intro hf
    suffices hle : Subring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) ≤
        (evalHom x hx).range by
      obtain ⟨P, rfl⟩ := hle hf
      exact ⟨P, (evalHom_apply x hx P).symm⟩
    rw [Subring.closure_le]
    rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single (Pi.single e 1) 1, ?_⟩
      simp [evalHom_apply, evalLP_single, Pi.single_apply, apply_ite, Finset.prod_ite_eq']
    · refine ⟨AddMonoidAlgebra.single (Pi.single e (-1)) 1, ?_⟩
      simp [evalHom_apply, evalLP_single, Pi.single_apply, apply_ite, Finset.prod_ite_eq']
  · rintro ⟨P, rfl⟩
    have h : Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) ≤
        (Subring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).toSubsemiring :=
      Subsemiring.closure_le.mpr Subring.subset_closure
    exact sum_mem fun m _ => mul_mem (intCast_mem _ _)
      (Subring.mem_toSubsemiring.mp (h (prod_mem fun e _ => zpow_mem_closure x e (m e))))

/-- The semiring generated by the coordinates and their inverses consists of the values of the
Laurent polynomials without negative coefficients. -/
theorem mem_subsemiring_closure_iff_evalLP (hx : ∀ e, x e ≠ 0) (f : K) :
    f ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) ↔
      ∃ P : LPoly E, (∀ m, 0 ≤ P.coeff m) ∧ evalLP x P = f := by
  classical
  constructor
  · intro hf
    induction hf using Subsemiring.closure_induction with
    | mem s hs =>
      obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := hs
      · refine ⟨AddMonoidAlgebra.single (Pi.single e 1) 1, fun m => ?_, ?_⟩
        · simp [Finsupp.single_apply]
          split_ifs <;> simp
        · simp [evalLP_single, Pi.single_apply, apply_ite, Finset.prod_ite_eq']
      · refine ⟨AddMonoidAlgebra.single (Pi.single e (-1)) 1, fun m => ?_, ?_⟩
        · simp [Finsupp.single_apply]
          split_ifs <;> simp
        · simp [evalLP_single, Pi.single_apply, apply_ite, Finset.prod_ite_eq']
    | zero => exact ⟨0, fun m => by simp, evalLP_zero x⟩
    | one => exact ⟨1, fun m => by rw [AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp, evalLP_one x⟩
    | add a b _ _ iha ihb =>
      obtain ⟨P, hP, rfl⟩ := iha
      obtain ⟨Q, hQ, rfl⟩ := ihb
      exact ⟨P + Q, fun m => by simpa using add_nonneg (hP m) (hQ m), evalLP_add x P Q⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨P, hP, rfl⟩ := iha
      obtain ⟨Q, hQ, rfl⟩ := ihb
      exact ⟨P * Q, coeff_mul_nonneg hP hQ, evalLP_mul hx P Q⟩
  · rintro ⟨P, hP, rfl⟩
    refine sum_mem fun m _ => mul_mem ?_ (prod_mem fun e _ => zpow_mem_closure x e (m e))
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hP m)
    rw [hn, Int.cast_natCast]
    exact natCast_mem _ n

end Eval

section Atlases

-- The integer algebra of a field, rather than that of a localization, in the statements below.
attribute [local instance 2000] Ring.toIntAlgebra

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  {f : FractionRing (MvPolynomial E ℤ)}

/-- The coordinates of every chart of the `X`-space are algebraically independent. -/
theorem algebraicIndependent_xAtlas (w : List E) : AlgebraicIndependent ℤ (xAtlas Γ w) :=
  (isPositiveAtlas_xAtlas Γ).2.1 w

/-- The coordinates of every chart of the `A`-space are algebraically independent. -/
theorem algebraicIndependent_aAtlas (w : List E) : AlgebraicIndependent ℤ (aAtlas Γ w) :=
  (isPositiveAtlas_aAtlas Γ).2.1 w

/-- The coordinates after a flip of a chart of the `X`-space are algebraically independent. -/
theorem algebraicIndependent_xFlip_xAtlas (w : List E) (k : E) :
    AlgebraicIndependent ℤ (xFlip (flips Γ w) k (xAtlas Γ w)) := by
  have h := algebraicIndependent_xAtlas Γ (w ++ [k])
  rwa [show xAtlas Γ (w ++ [k]) = _ from xChart_concat Γ k coord w] at h

/-- The coordinates after a flip of a chart of the `A`-space are algebraically independent. -/
theorem algebraicIndependent_aFlip_aAtlas (w : List E) (k : E) :
    AlgebraicIndependent ℤ (aFlip (flips Γ w) k (aAtlas Γ w)) := by
  have h := algebraicIndependent_aAtlas Γ (w ++ [k])
  rwa [show aAtlas Γ (w ++ [k]) = _ from aChart_concat Γ k coord w] at h

/-- Good Laurent polynomials of the `X`-space have a Laurent polynomial in every chart. -/
theorem mem_goodLaurent_xAtlas_iff :
    f ∈ goodLaurent (xAtlas Γ) ↔ ∀ w, ∃ P : LPoly E, evalLP (xAtlas Γ w) P = f :=
  (mem_goodLaurent_xAtlas Γ).trans
    (forall_congr' fun w => mem_subring_closure_iff_evalLP (xAtlas_ne_zero Γ w) f)

/-- Good Laurent polynomials of the `A`-space have a Laurent polynomial in every chart. -/
theorem mem_goodLaurent_aAtlas_iff :
    f ∈ goodLaurent (aAtlas Γ) ↔ ∀ w, ∃ P : LPoly E, evalLP (aAtlas Γ w) P = f :=
  (mem_goodLaurent_aAtlas Γ).trans
    (forall_congr' fun w => mem_subring_closure_iff_evalLP (aAtlas_ne_zero Γ w) f)

/-- Good positive Laurent polynomials of the `X`-space have in every chart a Laurent polynomial
without negative coefficients. -/
theorem mem_goodPositive_xAtlas_iff :
    f ∈ goodPositive (xAtlas Γ) ↔
      ∀ w, ∃ P : LPoly E, (∀ m, 0 ≤ P.coeff m) ∧ evalLP (xAtlas Γ w) P = f :=
  (mem_goodPositive_xAtlas Γ).trans
    (forall_congr' fun w => mem_subsemiring_closure_iff_evalLP (xAtlas_ne_zero Γ w) f)

/-- Good positive Laurent polynomials of the `A`-space have in every chart a Laurent polynomial
without negative coefficients. -/
theorem mem_goodPositive_aAtlas_iff :
    f ∈ goodPositive (aAtlas Γ) ↔
      ∀ w, ∃ P : LPoly E, (∀ m, 0 ≤ P.coeff m) ∧ evalLP (aAtlas Γ w) P = f :=
  (mem_goodPositive_aAtlas Γ).trans
    (forall_congr' fun w => mem_subsemiring_closure_iff_evalLP (aAtlas_ne_zero Γ w) f)

/-- The Laurent polynomial of a good function in a chart of the `X`-space. -/
theorem exists_evalLP_xAtlas (hf : f ∈ goodLaurent (xAtlas Γ)) (w : List E) :
    ∃ P : LPoly E, evalLP (xAtlas Γ w) P = f :=
  (mem_goodLaurent_xAtlas_iff Γ).1 hf w

/-- The Laurent polynomial of a good function in a chart of the `A`-space. -/
theorem exists_evalLP_aAtlas (hf : f ∈ goodLaurent (aAtlas Γ)) (w : List E) :
    ∃ P : LPoly E, evalLP (aAtlas Γ w) P = f :=
  (mem_goodLaurent_aAtlas_iff Γ).1 hf w

/-- The Laurent polynomials of a good positive function on the `X`-space have no negative
coefficient. -/
theorem coeff_nonneg_xAtlas (hf : f ∈ goodPositive (xAtlas Γ)) {w : List E} {P : LPoly E}
    (hP : evalLP (xAtlas Γ w) P = f) (m : E → ℤ) : 0 ≤ P.coeff m := by
  obtain ⟨Q, hQ, hQf⟩ := (mem_goodPositive_xAtlas_iff Γ).1 hf w
  rw [evalLP_injective (algebraicIndependent_xAtlas Γ w) (hP.trans hQf.symm)]
  exact hQ m

/-- The Laurent polynomials of a good positive function on the `A`-space have no negative
coefficient. -/
theorem coeff_nonneg_aAtlas (hf : f ∈ goodPositive (aAtlas Γ)) {w : List E} {P : LPoly E}
    (hP : evalLP (aAtlas Γ w) P = f) (m : E → ℤ) : 0 ≤ P.coeff m := by
  obtain ⟨Q, hQ, hQf⟩ := (mem_goodPositive_aAtlas_iff Γ).1 hf w
  rw [evalLP_injective (algebraicIndependent_aAtlas Γ w) (hP.trans hQf.symm)]
  exact hQ m

end Atlases

end ConjectureProofs.FGDuality
