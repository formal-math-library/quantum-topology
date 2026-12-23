import Canon.Lemmas.ClassicalLanglands.ChernClass.AffineCriterion
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.AffineOpen
import Canon.Lemmas.ClassicalLanglands.LogDerivative
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Line bundles glued on two affine lines

Let `U`, `V` be affine opens with `Γ(U) = k[t]`, `Γ(V) = k[s]` that meet where `t` is invertible,
`s t = 1` there, as the charts of the projective line do. A line bundle with frames on `U` and `V`
that differ by `c tᵈ`, `d ≠ 0`, has non-zero first Chern class: with `∂/∂t = -s² ∂/∂s` the residue
of `d dt / t` at `t = 0` is `d`.

* `ClassicalLanglands.chernClass_ne_zero_of_two_charts`: the result.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
  LaurentPolynomial

namespace ClassicalLanglands

section Laurent

variable {k : Type*} [Field k]

/-- Multiplication by a monomial shifts the coefficients. -/
theorem coeff_mul_T (f : k[T;T⁻¹]) (m n : ℤ) : (f * T m).coeff n = f.coeff (n - m) := by
  refine f.induction_on' (fun f g hf hg => ?_) fun i a => ?_
  · simp [add_mul, hf, hg]
  · rw [mul_assoc, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr (by omega) rfl rfl

/-- The coefficients of the derivative. -/
theorem coeff_toLaurent_derivative (p : Polynomial k) (n : ℤ) :
    (Polynomial.toLaurent (Polynomial.derivative p)).coeff (n - 1) =
      n * (Polynomial.toLaurent p).coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]
  | monomial i a =>
    rw [Polynomial.derivative_monomial, Polynomial.toLaurent_C_mul_T,
      Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rcases i with _ | i
    · simp only [Nat.cast_zero, mul_zero, ite_self]
      split_ifs with h
      · subst h; simp
      · simp
    · split_ifs with h h' <;> try omega
      · rw [mul_comm, ← h', Int.cast_natCast]
      · simp

/-- On an operator that satisfies the Leibniz rule the logarithmic derivative is `v g / g`. -/
theorem logDerivative_of_leibniz {A : Type*} [CommRing A] [Algebra k A] [CharZero k] (g : Aˣ)
    (P : differentialOperators k A) (hP : ∀ a b, P.1 (a * b) = a * P.1 b + b * P.1 a) :
    logDerivative g P = ↑g⁻¹ * P.1 g := by
  let v : Derivation k A A := Derivation.mk' P.1 fun a b => (hP a b).trans (by simp)
  have h1 : P.1 1 = 0 := v.map_one_eq_zero
  rw [logDerivative_apply, Module.End.logOneAdd_eq_sum (n := 2)
    (conjugationDefect_pow_eq_zero (P := P.1) g
      (Derivation.isDifferentialOperatorLE_one v))]
  simp [Finset.sum_range_succ, conjugationDefect_apply, pow_succ, hP, h1, mul_add, ← mul_assoc]

end Laurent

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {L : X.left.Modules}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

omit [CharZero k] in
/-- The coordinate vector field of an open isomorphic to the affine line. -/
theorem exists_coordinateField {U : X.left.Opens} (hU : IsAffineOpen U)
    (e : Polynomial k ≃ₐ[k] Γ(X.left, U)) :
    ∃ P : differentialOperatorsOn X U, P ∈ augmentationSections X U ∧
      (∀ (W : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, W.1)),
        P.1 W (a * b) = a * P.1 W b + b * P.1 W a) ∧
      ∀ p, P.1 ⟨U, le_rfl⟩ (e p) = e (Polynomial.derivative p) := by
  obtain ⟨P, hP, hPD⟩ := exists_extension hU (Derivation.mk'
    (e.toLinearMap ∘ₗ Polynomial.derivative ∘ₗ e.symm.toLinearMap) fun a b => by
      simp [Polynomial.derivative_mul, mul_comm]
      ring)
  refine ⟨P, fun W => ?_, hP, fun p => (hPD (e p)).trans ?_⟩
  · simpa using hP W 1 1
  · simp

/-- Two frames on two affine lines glued along `s t = 1` that differ by `c tᵈ`, `d ≠ 0`, make the
class non-zero. -/
theorem chernClass_ne_zero_of_two_charts (hL : HasFrames L) (cU cV : Frame L ⊤)
    (eU : Polynomial k ≃ₐ[k] Γ(X.left, cU.support.1))
    (eV : Polynomial k ≃ₐ[k] Γ(X.left, cV.support.1)) (W : X.left.affineOpens)
    (hW : W.1 = X.left.basicOpen (eU Polynomial.X)) (hWU : W.1 ≤ cU.support.1)
    (hWV : W.1 ≤ cV.support.1)
    (hst : restrictSections X hWV (eV Polynomial.X) * restrictSections X hWU (eU Polynomial.X) = 1)
    (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE hWV).op cV.vec =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE hWU).op cU.vec)
    (c : k) (d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (n : ℕ) (m : ℕ) (hnm : d = (n : ℤ) - m)
    (hgt : (g : Γ(X.left, W.1)) * restrictSections X hWU (eU Polynomial.X) ^ m =
      algebraMap k Γ(X.left, W.1) c * restrictSections X hWU (eU Polynomial.X) ^ n) :
    chernClass X L hL ≠ 0 := by
  obtain ⟨W, hWaff⟩ := W
  subst hW
  let U := cU.support.1
  let f : Γ(X.left, U) := eU Polynomial.X
  let A := Γ(X.left, X.left.basicOpen f)
  let ρ := restrictSections X hWU
  let ρV := restrictSections X hWV
  have hloc := cU.support.2.isLocalization_basicOpen f
  obtain ⟨P, hP1, hPL, hPe⟩ := exists_coordinateField cU.support.2 eU
  obtain ⟨Q, hQ1, hQL, hQe⟩ := exists_coordinateField cV.support.2 eV
  let ψ₀ : Γ(X.left, U) →+* k[T;T⁻¹] := Polynomial.toLaurent.comp eU.symm.toRingHom
  have hψ₀ : IsUnit (ψ₀ f) := by
    have : ψ₀ f = T 1 := by simp [ψ₀, f]
    rw [this]
    exact isUnit_T 1
  let ψ : A →+* k[T;T⁻¹] := IsLocalization.Away.lift f hψ₀
  have hψ : ∀ p, ψ (ρ (eU p)) = Polynomial.toLaurent p := fun p =>
    (IsLocalization.Away.lift_eq f hψ₀ (eU p)).trans (by simp [ψ₀])
  have hψT : ψ (ρ f) = T 1 := (hψ Polynomial.X).trans Polynomial.toLaurent_X
  have hψV : ψ (ρV (eV Polynomial.X)) = T (-1) := by
    refine (isUnit_T 1).mul_right_cancel ?_
    rw [← T_add, neg_add_cancel, T_zero, ← hψT, ← map_mul]
    exact (congrArg ψ hst).trans (map_one ψ)
  have hψc : ∀ a : k, ψ (algebraMap k A a) = C a := fun a => by
    rw [← (restrictSections X hWU).commutes, ← eU.commutes]
    exact (hψ (algebraMap k _ a)).trans (Polynomial.toLaurent_C a)
  let D : A →ₗ[k] A := P.1 ⟨_, hWU⟩
  have hDρ : ∀ p, D (ρ (eU p)) = ρ (eU (Polynomial.derivative p)) := fun p =>
    ((congrArg ρ (hPe p)).symm.trans (P.2.1 ⟨U, le_rfl⟩ ⟨_, hWU⟩ hWU (eU p))).symm
  have hD : ∀ a b, D (a * b) = a * D b + b * D a := hPL ⟨_, hWU⟩
  have hDt : D (ρ f) = 1 := (hDρ Polynomial.X).trans (by simp)
  have hdeg : ∀ (h : A) (i : ℤ), (ψ (D h)).coeff (i - 1) = i * (ψ h).coeff i := by
    intro h i
    obtain ⟨a, N, hN⟩ := exists_mul_pow_eq cU.support.2 f h
    obtain ⟨p, rfl⟩ := eU.surjective a
    have hpow : ∀ N : ℕ, ψ (D (ρ f ^ N)) * T 1 = C (N : k) * T N := by
      intro N
      induction N with
      | zero =>
        have : D 1 = 0 := by simpa using hD 1 1
        simp [this]
      | succ N ih =>
        have e : ψ (ρ f ^ N) = T (N : ℤ) := by rw [map_pow, hψT, T_pow, mul_one]
        rw [pow_succ, hD, hDt, mul_one, map_add, map_mul, hψT, e, add_mul, mul_assoc, ih,
          ← T_add, Nat.cast_succ, Nat.cast_succ, map_add, map_one, mul_left_comm, ← T_add,
          add_comm (1 : ℤ) N]
        ring
    have e1 : ψ h * T N = Polynomial.toLaurent p := by
      rw [← hψ p]
      refine Eq.trans ?_ (congrArg ψ hN)
      rw [map_mul, map_pow, hψT, T_pow, mul_one]
    have e2 : ψ (D h) * T ((N : ℤ) + 1) + ψ h * (C (N : k) * T N) =
        Polynomial.toLaurent (Polynomial.derivative p) * T 1 := by
      rw [← hψ (Polynomial.derivative p), ← hDρ p]
      refine Eq.trans ?_ (congrArg (fun a => ψ (D a) * T 1) hN)
      rw [hD, map_add, map_mul, map_mul, map_pow ψ, hψT, T_pow, mul_one, add_mul, mul_assoc (ψ h),
        hpow, T_add]
      ring
    have e3 := congrArg (fun q : k[T;T⁻¹] => q.coeff (i + N)) e2
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_left_comm (ψ h),
      coeff_mul_T] at e3
    rw [coeff_toLaurent_derivative, ← e1, coeff_mul_T, ← mul_assoc, coeff_mul_T,
      ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul] at e3
    simp only [add_sub_cancel_right, Int.cast_add, Int.cast_natCast] at e3
    rw [show i - 1 = i + N - ((N : ℤ) + 1) by ring]
    linear_combination e3
  let R : differentialOperatorsOn X (X.left.basicOpen f) :=
    mulOn X _ (-ρV (eV Polynomial.X) ^ 2)
  have hR1 : ∀ a : A, R.1 ⟨_, le_rfl⟩ a = -ρV (eV Polynomial.X) ^ 2 * a := fun a =>
    congrArg (· * a) (restrictSections_self X _ _)
  have hR : restrictOperators X hWU P = R * restrictOperators X hWV Q := by
    refine differentialOperatorsOn_ext hWaff (LinearMap.ext fun h => ?_)
    show D h = R.1 ⟨_, le_rfl⟩ (Q.1 ⟨_, hWV⟩ h)
    rw [hR1]
    let E : A →ₗ[k] A := Q.1 ⟨_, hWV⟩
    have hE : ∀ a b, E (a * b) = a * E b + b * E a := hQL ⟨_, hWV⟩
    have hEρ : ∀ q, E (ρV (eV q)) = ρV (eV (Polynomial.derivative q)) := fun q =>
      ((congrArg ρV (hQe q)).symm.trans (Q.2.1 ⟨_, le_rfl⟩ ⟨_, hWV⟩ hWV (eV q))).symm
    change D h = -ρV (eV Polynomial.X) ^ 2 * E h
    have hEs : E (ρV (eV Polynomial.X)) = 1 := (hEρ Polynomial.X).trans (by simp)
    have hEt : -ρV (eV Polynomial.X) ^ 2 * E (ρ f) = D (ρ f) := by
      have h := congrArg E hst
      rw [hE, hEs, show E 1 = 0 by simpa using hE 1 1] at h
      linear_combination -ρV (eV Polynomial.X) * h + hst - hDt
    have hU : ∀ p, -ρV (eV Polynomial.X) ^ 2 * E (ρ (eU p)) = D (ρ (eU p)) := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
        rw [show Polynomial.C a = algebraMap k _ a from rfl, eU.commutes, ρ.commutes,
          Algebra.algebraMap_eq_smul_one, map_smul, map_smul, show D 1 = 0 by simpa using hD 1 1,
          show E 1 = 0 by simpa using hE 1 1]
        simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]
      | monomial i a h =>
        rw [show Polynomial.C a * Polynomial.X ^ (i + 1) = Polynomial.C a * Polynomial.X ^ i *
          Polynomial.X by rw [pow_succ, mul_assoc], map_mul eU, map_mul ρ, hD, hE]
        linear_combination ρ (eU (Polynomial.C a * Polynomial.X ^ i)) * hEt + ρ f * h
    obtain ⟨a, N, hN⟩ := exists_mul_pow_eq cU.support.2 f h
    obtain ⟨p, rfl⟩ := eU.surjective a
    have e1 := hU p
    have e2 := hU (Polynomial.X ^ N)
    rw [show ρ (eU (Polynomial.X ^ N)) = ρ f ^ N by simp [f]] at e2
    rw [← hN, hD, hE] at e1
    refine (((isUnit_restrict_self cU.support.2 f).pow N).mul_left_cancel ?_)
    linear_combination h * e2 - e1
  let res : A →+ k :=
    (Finsupp.applyAddHom (-1 : ℤ)).comp
      (AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp ψ.toAddMonoidHom)
  refine chernClass_ne_zero_of_residue hL cU cV ⟨X.left.basicOpen f, hWaff⟩ hWU hWV g hg P hP1 Q
    hQ1 R hR res ?_ ?_ ?_ ?_
  · intro a
    obtain ⟨p, rfl⟩ := eU.surjective a
    show (ψ (ρ (eU p))).coeff (-1) = 0
    rw [hψ]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
    | monomial i a =>
      rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg (by omega)]
  · intro b
    obtain ⟨q, rfl⟩ := eV.surjective b
    show (ψ (R.1 ⟨_, le_rfl⟩ (ρV (eV q)))).coeff (-1) = 0
    rw [hR1, map_mul ψ, map_neg ψ, map_pow ψ, hψV, T_pow, neg_mul, mul_comm, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, coeff_mul_T, neg_eq_zero]
    induction q using Polynomial.induction_on with
    | C a =>
      rw [show Polynomial.C a = algebraMap k _ a from rfl, eV.commutes, ρV.commutes, hψc, C_apply,
        if_neg (by norm_num)]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
    | monomial i a h =>
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hψV, T_pow, coeff_mul_T,
        show Polynomial.C a = algebraMap k _ a from rfl, eV.commutes, ρV.commutes, hψc, C_apply,
        if_neg (by push_cast; omega)]
  · intro h
    show (ψ (D h)).coeff (-1) = 0
    simpa using hdeg h 0
  · rw [logDerivative_of_leibniz g _ hD]
    have hψg : ψ g = C c * T d := by
      refine (isUnit_T (m : ℤ)).mul_right_cancel ?_
      have e := congrArg ψ hgt
      rw [map_mul, map_mul, map_pow, map_pow, hψT, hψc, T_pow, T_pow, mul_one, mul_one] at e
      rw [e, mul_assoc, ← T_add]
      congr 2
      omega
    have hψg' : ψ (↑g⁻¹ : A) = C c⁻¹ * T (-d) := by
      have h1 : ψ (↑g⁻¹ : A) * ψ g = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      rw [hψg] at h1
      have h2 : C c * T d * (C c⁻¹ * T (-d)) = 1 := by
        rw [mul_mul_mul_comm, ← map_mul, ← T_add, mul_inv_cancel₀ hc, add_neg_cancel, T_zero,
          map_one, mul_one]
      linear_combination (C c⁻¹ * T (-d)) * h1 - ψ (↑g⁻¹ : A) * h2
    show (ψ ((↑g⁻¹ : A) * D g)).coeff (-1) ≠ 0
    rw [map_mul, hψg', mul_comm, ← mul_assoc, coeff_mul_T, mul_comm,
      ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      show (-1 : ℤ) - -d = d - 1 by ring, hdeg, hψg, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, smul_eq_mul]
    rw [mul_left_comm, inv_mul_cancel₀ hc, mul_one]
    exact_mod_cast hd

end ClassicalLanglands
