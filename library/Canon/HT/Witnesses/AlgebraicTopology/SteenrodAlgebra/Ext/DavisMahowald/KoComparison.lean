import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.KoComparison
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.KoComparison.Sanity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

noncomputable section

open MvPolynomial TensorProduct SteenrodAlgebra SteenrodAlgebra.DavisMahowald

namespace HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.KoComparison

theorem xiBar_zero : DualTwo.xiBar 0 = 1 := by rw [DualTwo.xiBar]

theorem xiBar_one : DualTwo.xiBar 1 = -DualTwo.xi 1 := by
  rw [DualTwo.xiBar]
  simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, zero_add,
    Fin.val_eq_zero, tsub_zero, pow_zero, pow_one, xiBar_zero, mul_one, Finset.sum_const,
    Finset.card_singleton, one_smul]

theorem two_eq_zero {B : Type*} [Ring B] [Algebra (ZMod 2) B] : (2 : B) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) B) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem neg_eq_self {B : Type*} [Ring B] [Algebra (ZMod 2) B] (a : B) : -a = a :=
  neg_eq_iff_add_eq_zero.2 (by rw [← two_mul, two_eq_zero, zero_mul])

theorem add_sq_two {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (a b : B) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, two_eq_zero, zero_mul, zero_mul, add_zero]

/-- The key step of the recursion for `ξ̄ₖ`: modulo `ξ₁⁴, ξ₂²` and the lower generators, `ξ̄ₖ`
is `-ξₖ`. -/
theorem xiBar_eq_neg_of {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (k : ℕ) (hk : 3 ≤ k)
    (ih : ∀ m, 3 ≤ m → m < k → f (DualTwo.xi m) = 0 ∧ f (DualTwo.xiBar m) = 0) :
    f (DualTwo.xiBar k) = -f (DualTwo.xi k) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [DualTwo.xiBar, map_neg, map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp [xiBar_zero]
  intro j _
  rw [map_mul, map_pow]
  obtain ⟨j, hj⟩ := j
  simp only [Fin.val_succ]
  by_cases h3 : 3 ≤ j + 1
  · rw [(ih (j + 1) h3 (by omega)).2, mul_zero]
  · have hK : K + 1 - (j + 1) = K - j := by omega
    rw [hK]
    have hj2 : j < 2 := by omega
    interval_cases j
    · by_cases hK2 : K = 2
      · subst hK2; simp [h2]
      · rw [(ih (K - 0) (by omega) (by omega)).1]; simp
    · by_cases hK2 : K = 2
      · subst hK2; simp [h1]
      · by_cases hK3 : K = 3
        · subst hK3
          rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, show 3 - 1 = 2 from rfl, h2]; simp
        · rw [(ih (K - 1) (by omega) (by omega)).1]; simp

theorem map_xiBar_two {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (f : DualTwo →ₐ[ZMod 2] B) :
    f (DualTwo.xiBar 2) = f (DualTwo.xi 2) + f (DualTwo.xi 1) ^ 3 := by
  rw [DualTwo.xiBar]
  simp [Fin.sum_univ_two, xiBar_zero, xiBar_one, neg_eq_self]
  ring

theorem map_xiBar_eq_zero {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (h3 : ∀ n, 3 ≤ n → f (DualTwo.xi n) = 0) (n : ℕ) (hn : 3 ≤ n) :
    f (DualTwo.xiBar n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [xiBar_eq_neg_of f h1 h2 n hn fun m hm hmn => ⟨h3 m hm, ih m hmn hm⟩, h3 n hn, neg_zero]

theorem map_xi_eq_zero {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (h3 : ∀ n, 3 ≤ n → f (DualTwo.xiBar n) = 0) (n : ℕ) (hn : 3 ≤ n) :
    f (DualTwo.xi n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := xiBar_eq_neg_of f h1 h2 n hn fun m hm hmn => ⟨ih m hmn hm, h3 m hm⟩
    rw [h3 n hn, eq_comm, neg_eq_zero] at h
    exact h

/-- An algebra map out of `A_*` kills the ideal of `A(1)_*` once it kills `ξ₁⁴`, `ξ₂²` and
`ξₙ` for `n ≥ 3`. -/
theorem map_eq_zero_of_mem {B : Type*} [CommRing B] [Algebra (ZMod 2) B]
    (f : DualTwo →ₐ[ZMod 2] B) (h1 : f (DualTwo.xi 1) ^ 4 = 0) (h2 : f (DualTwo.xi 2) ^ 2 = 0)
    (h3 : ∀ n, 3 ≤ n → f (DualTwo.xi n) = 0) {a : DualTwo}
    (ha : a ∈ DualTwo.finiteDualIdeal 1) : f a = 0 := by
  have hle : DualTwo.finiteDualIdeal 1 ≤ RingHom.ker (f : DualTwo →+* B) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, PNat.mk_coe, map_pow]
    by_cases h3i : 3 ≤ i
    · rw [map_xiBar_eq_zero f h1 h2 h3 i h3i]
      simp
    · interval_cases i
      · rw [xiBar_one, map_neg, Even.neg_pow (by decide)]
        exact h1
      · rw [map_xiBar_two, show 2 ^ (1 + 2 - 2) = 2 from rfl, add_sq_two, h2, ← pow_mul,
          show 3 * 2 = 4 + 2 from rfl, pow_add, h1]
        simp
  exact hle ha

/-- The quotient map `A_* → A(1)_*`. -/
abbrev q : DualTwo →ₐ[ZMod 2] DualTwo.FiniteDual 1 :=
  Ideal.Quotient.mkₐ (ZMod 2) (DualTwo.finiteDualIdeal 1)

theorem q_xiBar_gen (i : ℕ+) : q (DualTwo.xiBar i ^ 2 ^ (1 + 2 - (i : ℕ))) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)

theorem q_xi_one : q (DualTwo.xi 1) ^ 4 = 0 := by
  have h := q_xiBar_gen 1
  rwa [PNat.one_coe, xiBar_one, map_pow, map_neg, show 2 ^ (1 + 2 - 1) = 4 from rfl,
    neg_eq_self] at h

theorem q_xi_two : q (DualTwo.xi 2) ^ 2 = 0 := by
  have h := q_xiBar_gen 2
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, map_pow, map_xiBar_two, show 2 ^ (1 + 2 - 2) = 2 from rfl,
    add_sq_two, ← pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, q_xi_one] at h
  simpa using h

theorem q_xi_of_three_le (n : ℕ) (hn : 3 ≤ n) : q (DualTwo.xi n) = 0 :=
  map_xi_eq_zero q q_xi_one q_xi_two (fun m hm => by
    have h := q_xiBar_gen ⟨m, by omega⟩
    rwa [PNat.mk_coe, show 1 + 2 - m = 0 by omega, pow_zero, pow_one] at h) n hn

theorem comul_X (k : ℕ) : DualTwo.comul (X k) =
    ∑ j ∈ Finset.range (k + 2), (DualTwo.xi (k + 1 - j) ^ 2 ^ j) ⊗ₜ DualTwo.xi j := by
  rw [DualTwo.comul, aeval_X]

/-- `A(1)_* ⊗ A(1)_*`. -/
abbrev A11 : Type := DualTwo.FiniteDual 1 ⊗[ZMod 2] DualTwo.FiniteDual 1

/-- `(q ⊗ q) ∘ ψ : A_* → A(1)_* ⊗ A(1)_*`. -/
abbrev comulQ : DualTwo →ₐ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] DualTwo.FiniteDual 1 :=
  (Algebra.TensorProduct.map q q).comp DualTwo.comul

/-- The generator `ξ₁` of `A(1)_*`. -/
abbrev u : DualTwo.FiniteDual 1 := q (X 0)

/-- The generator `ξ₂` of `A(1)_*`. -/
abbrev v : DualTwo.FiniteDual 1 := q (X 1)

theorem u_pow_four : u ^ 4 = 0 := q_xi_one

theorem v_sq : v ^ 2 = 0 := q_xi_two

theorem q_X_of_two_le (n : ℕ) (hn : 2 ≤ n) : q (X n) = 0 := q_xi_of_three_le (n + 1) (by omega)

theorem comulQ_X_zero : comulQ (X 0) = u ⊗ₜ 1 + 1 ⊗ₜ u := by
  simp [comulQ, comul_X, Finset.sum_range_succ, DualTwo.xi, milnorXi]
  rfl

theorem comulQ_X_one : comulQ (X 1) = v ⊗ₜ 1 + (u ^ 2) ⊗ₜ u + 1 ⊗ₜ v := by
  simp [comulQ, comul_X, Finset.sum_range_succ, DualTwo.xi, milnorXi]
  rfl

theorem comulQ_X_of_two_le (n : ℕ) (hn : 2 ≤ n) : comulQ (X n) = 0 := by
  rw [AlgHom.comp_apply, comul_X, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Algebra.TensorProduct.map_tmul, map_pow]
  by_cases hj : 3 ≤ j
  · rw [q_xi_of_three_le j hj, tmul_zero]
  · have hj3 : j < 3 := by omega
    interval_cases j
    · rw [q_xi_of_three_le (n + 1 - 0) (by omega)]; simp
    · by_cases hn2 : n = 2
      · subst hn2; rw [show 2 + 1 - 1 = 2 from rfl, pow_one, q_xi_two, zero_tmul]
      · rw [q_xi_of_three_le (n + 1 - 1) (by omega)]; simp
    · by_cases hn2 : n = 2
      · subst hn2
        rw [show 2 + 1 - 2 = 1 from rfl, show 2 ^ 2 = 4 from rfl, q_xi_one, zero_tmul]
      · by_cases hn3 : n = 3
        · subst hn3
          rw [show 3 + 1 - 2 = 2 from rfl, show 2 ^ 2 = 2 * 2 from rfl, pow_mul, q_xi_two]
          simp
        · rw [q_xi_of_three_le (n + 1 - 2) (by omega)]; simp

theorem comulQ_xi_one_pow : comulQ (DualTwo.xi 1) ^ 4 = 0 := by
  rw [show DualTwo.xi 1 = X 0 from rfl, comulQ_X_zero, show 4 = 2 * 2 from rfl, pow_mul,
    add_sq_two (B := A11), add_sq_two (B := A11), Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, ← pow_mul, u_pow_four]
  simp

theorem comulQ_xi_two_pow : comulQ (DualTwo.xi 2) ^ 2 = 0 := by
  rw [show DualTwo.xi 2 = X 1 from rfl, comulQ_X_one, add_sq_two (B := A11), add_sq_two (B := A11),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, ← pow_mul, v_sq, u_pow_four]
  simp

/-- The coproduct of `A(1)_*`, induced by that of `A_*`. -/
def comulOne : DualTwo.FiniteDual 1 →ₐ[ZMod 2]
    DualTwo.FiniteDual 1 ⊗[ZMod 2] DualTwo.FiniteDual 1 :=
  Ideal.Quotient.liftₐ (DualTwo.finiteDualIdeal 1) comulQ fun _ ha =>
    map_eq_zero_of_mem (B := A11) comulQ comulQ_xi_one_pow
    comulQ_xi_two_pow (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact comulQ_X_of_two_le m (by omega)) ha

/-- The counit of `A(1)_*`, induced by that of `A_*`. -/
def counitOne : DualTwo.FiniteDual 1 →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ (DualTwo.finiteDualIdeal 1) DualTwo.counit fun _ ha =>
    map_eq_zero_of_mem (B := ZMod 2) DualTwo.counit
    (by simp [DualTwo.counit, DualTwo.xi, milnorXi])
    (by simp [DualTwo.counit, DualTwo.xi, milnorXi])
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [DualTwo.counit, DualTwo.xi, milnorXi]) ha

theorem comulOne_mk (a : DualTwo) : comulOne (q a) = comulQ a := rfl

theorem counitOne_mk (a : DualTwo) : counitOne (q a) = DualTwo.counit a := rfl

theorem comulOne_u : comulOne u = u ⊗ₜ 1 + 1 ⊗ₜ u := comulQ_X_zero

theorem comulOne_v : comulOne v = v ⊗ₜ 1 + (u ^ 2) ⊗ₜ u + 1 ⊗ₜ v := comulQ_X_one

theorem comulOne_u_sq : comulOne (u ^ 2) = (u ^ 2) ⊗ₜ 1 + 1 ⊗ₜ (u ^ 2) := by
  rw [show comulOne (u ^ 2) = comulOne u ^ 2 from comulOne.toRingHom.map_pow u 2, comulOne_u,
    add_sq_two (B := A11), Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]

theorem counitOne_u : counitOne u = 0 := by
  show counitOne (q (X 0)) = 0
  rw [counitOne_mk]; simp [DualTwo.counit]

theorem counitOne_v : counitOne v = 0 := by
  show counitOne (q (X 1)) = 0
  rw [counitOne_mk]; simp [DualTwo.counit]

theorem q_X_succ_succ (n : ℕ) : q (X (n + 2)) = 0 := q_X_of_two_le (n + 2) (by omega)

/-- `A(1)_*` as a bialgebra, with coproduct and counit induced from `A_*`. -/
abbrev bialgebraOne : Bialgebra (ZMod 2) (DualTwo.FiniteDual 1) :=
  Bialgebra.ofAlgHom comulOne counitOne
    (by
      refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
      rcases i with _ | _ | i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_u]
        simp [Algebra.TensorProduct.one_def, comulOne_u, tmul_add, add_tmul]
        abel
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_v]
        simp [Algebra.TensorProduct.one_def, comulOne_u, comulOne_v, comulOne_u_sq, tmul_add,
          add_tmul]
        abel
      · simp only [AlgHom.comp_apply]
        erw [q_X_succ_succ]
        simp)
    (by
      refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
      rcases i with _ | _ | i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_u]
        simp [counitOne_u]
        rfl
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_v]
        simp [counitOne_u, counitOne_v]
        rfl
      · simp only [AlgHom.comp_apply]
        erw [q_X_succ_succ]
        simp)
    (by
      refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
      rcases i with _ | _ | i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_u]
        simp [counitOne_u]
        rfl
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        erw [comulOne_v]
        simp [counitOne_u, counitOne_v]
        rfl
      · simp only [AlgHom.comp_apply]
        erw [q_X_succ_succ]
        simp)

/-- The coalgebra `A(1)_*`, coproduct and counit induced from `A_*`. -/
abbrev coalgebraOne : Coalgebra (ZMod 2) (DualTwo.FiniteDual 1) := bialgebraOne.toCoalgebra

attribute [local instance] coalgebraOne

theorem coalgebraOne_comul_mk (x : DualTwo) :
    Coalgebra.comul (R := ZMod 2) (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) x) =
      TensorProduct.map (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap
        (Ideal.Quotient.mkₐ (ZMod 2) _).toLinearMap (DualTwo.comul x) := rfl

theorem coalgebraOne_counit_mk (x : DualTwo) :
    Coalgebra.counit (R := ZMod 2) (Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) x) =
      DualTwo.counit x := rfl

/-- The class of `ξ̄₂` in `A(1)_*`. -/
abbrev w : DualTwo.FiniteDual 1 := q (DualTwo.xiBar 2)

theorem w_eq : w = v + u ^ 3 := map_xiBar_two q

theorem add_self_two (a : A11) : a + a = 0 :=
  calc a + a = (2 : A11) * a := (two_mul a).symm
    _ = 0 := by rw [two_eq_zero (B := A11), zero_mul]

theorem comulOne_one : comulOne 1 = 1 := comulOne.toRingHom.map_one

theorem comulOne_w : comulOne w = w ⊗ₜ 1 + u ⊗ₜ (u ^ 2) + 1 ⊗ₜ w := by
  have h3 : comulOne (u ^ 3) = comulOne (u ^ 2) * comulOne u := by
    rw [pow_succ]; exact comulOne.toRingHom.map_mul _ _
  rw [w_eq, show comulOne (v + u ^ 3) = comulOne v + comulOne (u ^ 3) from
    comulOne.toRingHom.map_add _ _]
  rw [comulOne_v, h3, comulOne_u_sq, comulOne_u]
  have hm : ((u ^ 2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (u ^ 2) : A11) * (u ⊗ₜ 1 + 1 ⊗ₜ u) =
      (u ^ 3) ⊗ₜ 1 + (u ^ 2) ⊗ₜ u + u ⊗ₜ (u ^ 2) + 1 ⊗ₜ (u ^ 3) := by
    rw [Distrib.right_distrib (R := A11), Distrib.left_distrib (R := A11),
      Distrib.left_distrib (R := A11)]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← pow_succ]
    abel
  rw [hm]
  have := add_self_two ((u ^ 2) ⊗ₜ u)
  calc _ = v ⊗ₜ[ZMod 2] 1 + ((u ^ 2) ⊗ₜ u + (u ^ 2) ⊗ₜ u) + 1 ⊗ₜ[ZMod 2] v +
        (u ^ 3) ⊗ₜ[ZMod 2] 1 + u ⊗ₜ[ZMod 2] (u ^ 2) + 1 ⊗ₜ[ZMod 2] (u ^ 3) := by abel
    _ = _ := by rw [this]; simp only [add_tmul, tmul_add]; abel

section Cobar

variable {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C] [Coalgebra R C]

variable (R C) in
/-- `C^{⊗s} ⊗ N`, built as `C ⊗ (C ⊗ (⋯ ⊗ N))`. -/
@[reducible] def cobarTens (N : Type) [AddCommGroup N] [Module R N] (s : ℕ) : ModuleCat.{0} R :=
  Nat.rec (ModuleCat.of R N) (fun _ X => ModuleCat.of R (C ⊗[R] X)) s

variable (C) in
/-- The extended coaction `assoc ∘ (Δ ⊗ 1) : C ⊗ X → C ⊗ (C ⊗ X)`. -/
def extCoact (X : Type) [AddCommGroup X] [Module R X] : C ⊗[R] X →ₗ[R] C ⊗[R] (C ⊗[R] X) :=
  (TensorProduct.assoc R C C X).toLinearMap ∘ₗ (Coalgebra.comul (R := R) (A := C)).rTensor X

variable (C) in
/-- The contraction `ε ⊗ 1 : C ⊗ X → X`. -/
def contr (X : Type) [AddCommGroup X] [Module R X] : C ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := C)).rTensor X

theorem extCoact_natural {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (f : X →ₗ[R] Y) :
    extCoact C Y ∘ₗ f.lTensor C = (f.lTensor C).lTensor C ∘ₗ extCoact C X := by
  refine TensorProduct.ext' fun c x => ?_
  simp only [extCoact, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe]
  induction Coalgebra.comul (R := R) c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp_all [add_tmul]
  | tmul a b => simp

theorem extCoact_coassoc (X : Type) [AddCommGroup X] [Module R X] :
    extCoact C (C ⊗[R] X) ∘ₗ extCoact C X = (extCoact C X).lTensor C ∘ₗ extCoact C X := by
  refine TensorProduct.ext' fun c x => ?_
  let Ψ : C ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] (C ⊗[R] (C ⊗[R] X)) :=
    (((TensorProduct.mk R C X).flip x).lTensor C).lTensor C
  have hL (t : C ⊗[R] C) : extCoact C (C ⊗[R] X) (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      Ψ (TensorProduct.assoc R C C C (Coalgebra.comul.rTensor C t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [add_tmul]
    | tmul a b =>
      simp only [extCoact, TensorProduct.assoc_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.rTensor_tmul, Ψ]
      induction Coalgebra.comul (R := R) a using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [add_tmul]
      | tmul a b => simp
  have hR (t : C ⊗[R] C) : (extCoact C X).lTensor C (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      Ψ (Coalgebra.comul.lTensor C t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [add_tmul]
    | tmul a b =>
      simp only [extCoact, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.rTensor_tmul, Ψ]
      congr 1
      induction Coalgebra.comul (R := R) b using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp_all [add_tmul]
      | tmul a b => simp
  have h := congrArg Ψ (LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := C)) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  simp only [LinearMap.comp_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (Coalgebra.comul c ⊗ₜ x) from rfl,
    hL, hR, h]

theorem contr_extCoact (X : Type) [AddCommGroup X] [Module R X] :
    contr C (C ⊗[R] X) ∘ₗ extCoact C X = LinearMap.id := by
  refine TensorProduct.ext' fun c x => ?_
  have key (t : C ⊗[R] C) : contr C (C ⊗[R] X) (TensorProduct.assoc R C C X (t ⊗ₜ x)) =
      TensorProduct.lid R C (Coalgebra.counit.rTensor C t) ⊗ₜ x := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp_all [add_tmul]
    | tmul a b => simp [contr, smul_tmul']
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [show extCoact C X (c ⊗ₜ x) = TensorProduct.assoc R C C X (Coalgebra.comul c ⊗ₜ x) from rfl,
    key, Coalgebra.rTensor_counit_comul]
  simp

theorem contr_natural {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (f : X →ₗ[R] Y) : contr C Y ∘ₗ f.lTensor C = f ∘ₗ contr C X := by
  refine TensorProduct.ext' fun c x => ?_
  simp [contr]

/-- The extended comodule `C ⊗ X`, coaction `assoc ∘ (Δ ⊗ 1)`. -/
def extComodule (X : Type) [AddCommGroup X] [Module R X] : LeftComodule R C (C ⊗[R] X) where
  coact := extCoact C X
  coassoc := extCoact_coassoc X
  counit_coact := contr_extCoact X

theorem extComodule_isInjective (X : Type) [AddCommGroup X] [Module R X] :
    (extComodule (R := R) (C := C) X).IsInjective := by
  refine ⟨X, inferInstance, inferInstance, LinearMap.id, LinearMap.id, rfl, ?_, ?_⟩
  · rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl
  · rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]
    rfl

variable {N : Type} [AddCommGroup N] [Module R N] (Q : LeftComodule R C N)

/-- The cobar differentials `D₀ = ν`, `D_{s+1} = assoc ∘ (Δ ⊗ 1) - 1 ⊗ D_s`. -/
def cobarD : (s : ℕ) → cobarTens R C N s →ₗ[R] cobarTens R C N (s + 1)
  | 0 => Q.coact
  | s + 1 => extCoact C (cobarTens R C N s) - (cobarD s).lTensor C

theorem cobarD_succ (s : ℕ) :
    cobarD Q (s + 1) = extCoact C (cobarTens R C N s) - (cobarD Q s).lTensor C := rfl

theorem cobarD_one_comp_zero :
    (extCoact C N - Q.coact.lTensor C) ∘ₗ Q.coact = 0 := by
  rw [LinearMap.sub_comp, sub_eq_zero]
  exact Q.coassoc

theorem cobarD_comp (s : ℕ) : cobarD Q (s + 1) ∘ₗ cobarD Q s = 0 := by
  induction s with
  | zero => exact cobarD_one_comp_zero Q
  | succ s ih =>
    rw [cobarD_succ Q (s + 1)]
    have h1 : (cobarD Q (s + 1)).lTensor C ∘ₗ (cobarD Q s).lTensor C = 0 := by
      rw [← LinearMap.lTensor_comp, ih, LinearMap.lTensor_zero]
    have h2 : (cobarD Q (s + 1)).lTensor C =
        (extCoact C (cobarTens R C N s)).lTensor C - ((cobarD Q s).lTensor C).lTensor C := by
      rw [cobarD_succ, LinearMap.lTensor_sub]
    rw [LinearMap.sub_comp, cobarD_succ Q s, LinearMap.comp_sub, LinearMap.comp_sub, ← cobarD_succ,
      h1, extCoact_natural (cobarD Q s), extCoact_coassoc, h2, LinearMap.sub_comp]
    abel

theorem cobarD_homotopy (s : ℕ) :
    cobarD Q s ∘ₗ contr C (cobarTens R C N s) +
      contr C (cobarTens R C N (s + 1)) ∘ₗ cobarD Q (s + 1) = LinearMap.id := by
  rw [cobarD_succ, LinearMap.comp_sub, contr_natural, contr_extCoact]
  abel

theorem ker_cobarD (s : ℕ) :
    LinearMap.ker (cobarD Q (s + 1)) = LinearMap.range (cobarD Q s) := by
  apply le_antisymm
  · intro x hx
    refine ⟨contr C _ x, ?_⟩
    have h := LinearMap.congr_fun (cobarD_homotopy Q s) x
    rw [LinearMap.mem_ker] at hx
    simpa [hx] using h
  · rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun (cobarD_comp Q s) y

theorem cobarD_mem_hom (s : ℕ) : extCoact C (cobarTens R C N (s + 1)) ∘ₗ cobarD Q (s + 1) =
    (cobarD Q (s + 1)).lTensor C ∘ₗ extCoact C (cobarTens R C N s) := by
  rw [cobarD_succ, LinearMap.comp_sub, extCoact_coassoc, LinearMap.lTensor_sub, LinearMap.sub_comp,
    extCoact_natural]

theorem contr_coact : contr C N ∘ₗ Q.coact = LinearMap.id := Q.counit_coact

/-- The cobar complex `C ⊗ N → C ⊗ C ⊗ N → ⋯`. -/
def cobarComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun s => cobarTens R C N (s + 1))
    (fun s => ModuleCat.ofHom (cobarD Q (s + 1)))
    (fun s => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      exact cobarD_comp Q (s + 1)))

theorem cobarComplex_d (s : ℕ) : ((cobarComplex Q).d s (s + 1)).hom = cobarD Q (s + 1) :=
  congrArg ModuleCat.Hom.hom (CochainComplex.of_d (fun s => cobarTens R C N (s + 1))
    (fun s => ModuleCat.ofHom (cobarD Q (s + 1))) s)

/-- The cobar injective resolution `N → C ⊗ N → C ⊗ C ⊗ N → ⋯` of a left comodule. -/
def cobarResolution : Q.InjectiveResolution where
  X := cobarComplex Q
  comod s := extComodule (cobarTens R C N s)
  ι := Q.coact
  ι_mem_hom := Q.coassoc
  d_mem_hom s := by
    rw [cobarComplex_d]
    exact cobarD_mem_hom Q s
  injective s := extComodule_isInjective _
  ι_injective := by
    intro x y h
    have hx := LinearMap.congr_fun (contr_coact Q) x
    have hy := LinearMap.congr_fun (contr_coact Q) y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy]
    exact congrArg (contr C N) h
  exact_zero := by
    rw [cobarComplex_d]
    exact ker_cobarD Q 0
  exact s := by
    rw [cobarComplex_d, cobarComplex_d]
    exact ker_cobarD Q (s + 1)

end Cobar

section Restrict

variable {C M : Type} [AddCommGroup C] [Module (ZMod 2) C] [Coalgebra (ZMod 2) C]
  [Module.Flat (ZMod 2) C] [AddCommGroup M] [Module (ZMod 2) M] (P : LeftComodule (ZMod 2) C M)
  (V : Submodule (ZMod 2) M)
  (hV : ∀ x ∈ V, P.coact x ∈ LinearMap.range (V.subtype.lTensor C))

omit [Coalgebra (ZMod 2) C] in
theorem lTensor_subtype_injective : Function.Injective (V.subtype.lTensor C) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ V.injective_subtype

/-- The coaction of `P` restricted to a submodule `V` it carries into `C ⊗ V`. -/
def restrictCoact : V →ₗ[ZMod 2] C ⊗[ZMod 2] V :=
  (LinearEquiv.ofInjective _ (lTensor_subtype_injective V)).symm.toLinearMap ∘ₗ
    (P.coact ∘ₗ V.subtype).codRestrict _ (fun x => hV x x.2)

theorem lTensor_restrictCoact (x : V) :
    V.subtype.lTensor C (restrictCoact P V hV x) = P.coact x := by
  have h := LinearEquiv.ofInjective_apply (f := V.subtype.lTensor C)
    (h := lTensor_subtype_injective V)
    ((LinearEquiv.ofInjective _ (lTensor_subtype_injective V)).symm
      ⟨P.coact x, hV x x.2⟩)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The subcomodule `V` of `P`. -/
def restrictComodule : LeftComodule (ZMod 2) C V where
  coact := restrictCoact P V hV
  coassoc := by
    have hinj : Function.Injective ((V.subtype.lTensor C).lTensor C) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (lTensor_subtype_injective V)
    have hk : V.subtype.lTensor C ∘ₗ restrictCoact P V hV = P.coact ∘ₗ V.subtype :=
      LinearMap.ext (lTensor_restrictCoact P V hV)
    refine LinearMap.ext fun x => hinj ?_
    calc (V.subtype.lTensor C).lTensor C (extCoact C V (restrictCoact P V hV x))
        = extCoact C M (V.subtype.lTensor C (restrictCoact P V hV x)) :=
          (LinearMap.congr_fun (extCoact_natural V.subtype) _).symm
      _ = extCoact C M (P.coact x) := by rw [lTensor_restrictCoact]
      _ = P.coact.lTensor C (P.coact x) := LinearMap.congr_fun P.coassoc x
      _ = P.coact.lTensor C (V.subtype.lTensor C (restrictCoact P V hV x)) := by
          rw [lTensor_restrictCoact]
      _ = (V.subtype.lTensor C).lTensor C
          ((restrictCoact P V hV).lTensor C (restrictCoact P V hV x)) := by
          rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hk]
  counit_coact := by
    refine LinearMap.ext fun x => V.injective_subtype ?_
    calc V.subtype (contr C V (restrictCoact P V hV x))
        = contr C M (V.subtype.lTensor C (restrictCoact P V hV x)) :=
          (LinearMap.congr_fun (contr_natural V.subtype) _).symm
      _ = contr C M (P.coact x) := by rw [lTensor_restrictCoact]
      _ = V.subtype x := LinearMap.congr_fun P.counit_coact x

end Restrict

/-- `A(1)_*` is flat over `𝔽₂` (a vector space). -/
abbrev flatOne : Module.Flat (ZMod 2) (DualTwo.FiniteDual 1) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Module.Free (ZMod 2) (DualTwo.FiniteDual 1) :=
    Module.Free.of_divisionRing (ZMod 2) (DualTwo.FiniteDual 1)
  Module.Flat.of_free

attribute [local instance] flatOne

open AOne

/-- `e₀ = ξ₁ ∈ K(2)`. -/
abbrev e0 : KoszulAlgebra 2 := Ideal.Quotient.mk (koszulIdeal 2) (X (Sum.inl 0))

/-- `e₁ = ξ̄₂ ∈ K(2)`. -/
abbrev e1 : KoszulAlgebra 2 := Ideal.Quotient.mk (koszulIdeal 2) (X (Sum.inl 1))

/-- `vᵢ ∈ K(2)`. -/
abbrev vv (i : Fin 2) : KoszulAlgebra 2 := Ideal.Quotient.mk (koszulIdeal 2) (X (Sum.inr i))

/-- `A(1)_* ⊗ K(2)`. -/
abbrev AK : Type := DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2

theorem coact_e0 : aOneCoaction e0 = u ⊗ₜ 1 + 1 ⊗ₜ e0 := by
  rw [aOneCoaction, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp; rfl

theorem coact_e1 : aOneCoaction e1 = w ⊗ₜ 1 + u ⊗ₜ (e0 ^ 2) + 1 ⊗ₜ e1 := by
  rw [aOneCoaction, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp; rfl

theorem coact_vv (i : Fin 2) : aOneCoaction (vv i) = 1 ⊗ₜ vv i := by
  rw [aOneCoaction, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp

theorem coact_one : aOneCoaction 1 = 1 := aOneCoaction.toRingHom.map_one

theorem counitOne_w : counitOne w = 0 := by
  rw [w_eq]
  simp [map_add, map_pow, counitOne_u, counitOne_v]

theorem coact_e0_sq : aOneCoaction (e0 ^ 2) = (u ^ 2) ⊗ₜ 1 + 1 ⊗ₜ (e0 ^ 2) := by
  rw [show aOneCoaction (e0 ^ 2) = aOneCoaction e0 ^ 2 from aOneCoaction.toRingHom.map_pow _ _,
    coact_e0, add_sq_two (B := AK), Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, one_pow]

theorem aOneCoaction_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) (DualTwo.FiniteDual 1)
      (DualTwo.FiniteDual 1) (KoszulAlgebra 2)).toAlgHom.comp
      ((Algebra.TensorProduct.map comulOne (AlgHom.id (ZMod 2) (KoszulAlgebra 2))).comp
        aOneCoaction) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (DualTwo.FiniteDual 1)) aOneCoaction).comp
      aOneCoaction := by
  refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
  rcases i with i | i
  · fin_cases i
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      erw [coact_e0]
      simp [coact_e0, comulOne_one, Algebra.TensorProduct.one_def, comulOne_u, tmul_add, add_tmul,
        coact_one]
      abel
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      erw [coact_e1]
      simp [coact_e0_sq, coact_e1, comulOne_one, Algebra.TensorProduct.one_def, comulOne_u,
        comulOne_w, tmul_add, add_tmul, coact_one]
      abel
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    erw [coact_vv]
    simp [coact_vv, comulOne_one, Algebra.TensorProduct.one_def]

theorem aOneCoaction_counit :
    (Algebra.TensorProduct.lid (ZMod 2) (KoszulAlgebra 2)).toAlgHom.comp
      ((Algebra.TensorProduct.map counitOne (AlgHom.id (ZMod 2) (KoszulAlgebra 2))).comp
        aOneCoaction) = AlgHom.id (ZMod 2) (KoszulAlgebra 2) := by
  refine Ideal.Quotient.algHom_ext (ZMod 2) (MvPolynomial.algHom_ext fun i => ?_)
  rcases i with i | i
  · fin_cases i
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      erw [coact_e0]
      simp [counitOne_u]
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      erw [coact_e1]
      simp [counitOne_u, counitOne_w]
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    erw [coact_vv]
    simp

/-- `K(2) = A(1)_* ⊗ 𝔽₂[v₀, v₁]` as a left `A(1)_*`-comodule, coaction `aOneCoaction`. -/
def kComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (KoszulAlgebra 2) where
  coact := aOneCoaction.toLinearMap
  coassoc := congr(($aOneCoaction_coassoc).toLinearMap)
  counit_coact := congr(($aOneCoaction_counit).toLinearMap)

theorem coact_mul (x y : KoszulAlgebra 2) :
    aOneCoaction (x * y) = aOneCoaction x * aOneCoaction y := aOneCoaction.toRingHom.map_mul x y

theorem coact_add (x y : KoszulAlgebra 2) :
    aOneCoaction (x + y) = aOneCoaction x + aOneCoaction y := map_add aOneCoaction x y

theorem delta_mul (x y : KoszulAlgebra 2) : koszulDifferential 2 (x * y) =
    x * koszulDifferential 2 y + y * koszulDifferential 2 x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul]
  show Ideal.Quotient.mk _ (mkDerivation (ZMod 2) _ (p * q)) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl

theorem delta_one : koszulDifferential 2 1 = 0 := by
  have h := delta_mul 1 1
  rw [mul_one, one_mul] at h
  simpa using h

theorem delta_e0 : koszulDifferential 2 e0 = vv 0 := by
  rw [KoComparisonSanity.koszulDifferential_mk]
  simp [KoComparisonSanity.koszulDerivation]

theorem delta_e1 : koszulDifferential 2 e1 = vv 1 := by
  rw [KoComparisonSanity.koszulDifferential_mk]
  simp [KoComparisonSanity.koszulDerivation]

theorem delta_vv (i : Fin 2) : koszulDifferential 2 (vv i) = 0 := by
  rw [KoComparisonSanity.koszulDifferential_mk]
  simp [KoComparisonSanity.koszulDerivation]

theorem delta_e0_sq : koszulDifferential 2 (e0 ^ 2) = 0 := by
  rw [pow_two, delta_mul, ← two_mul, two_eq_zero, zero_mul]

/-- `1 ⊗ δ` is a derivation of `A(1)_* ⊗ K(2)`. -/
theorem lTensor_delta_mul (a b : AK) :
    (koszulDifferential 2).lTensor _ (a * b) =
      a * (koszulDifferential 2).lTensor _ b + b * (koszulDifferential 2).lTensor _ a := by
  induction a using TensorProduct.induction_on with
  | zero =>
    rw [MulZeroClass.zero_mul (M₀ := AK), MulZeroClass.zero_mul (M₀ := AK), map_zero,
      MulZeroClass.mul_zero (M₀ := AK), add_zero]
  | add a a' ha ha' =>
    rw [Distrib.right_distrib (R := AK), map_add, ha, ha', map_add, Distrib.right_distrib (R := AK),
      Distrib.left_distrib (R := AK)]; abel
  | tmul c k =>
    induction b using TensorProduct.induction_on with
    | zero =>
      rw [MulZeroClass.zero_mul (M₀ := AK), MulZeroClass.mul_zero (M₀ := AK), map_zero,
        MulZeroClass.mul_zero (M₀ := AK), add_zero]
    | add b b' hb hb' =>
      rw [Distrib.left_distrib (R := AK), map_add, hb, hb', map_add, Distrib.left_distrib (R := AK),
        Distrib.right_distrib (R := AK)]; abel
    | tmul c' k' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, delta_mul, tmul_add]
      rw [mul_comm c' c]

theorem delta_coact_gen (i : Fin 2 ⊕ Fin 2) :
    (koszulDifferential 2).lTensor _ (aOneCoaction (Ideal.Quotient.mk _ (X i))) =
      aOneCoaction (koszulDifferential 2 (Ideal.Quotient.mk _ (X i))) := by
  rcases i with i | i
  · fin_cases i
    · erw [coact_e0, delta_e0, coact_vv]
      simp [delta_one, delta_e0]
    · erw [coact_e1, delta_e1, coact_vv]
      simp [delta_one, delta_e0_sq, delta_e1]
  · erw [coact_vv, delta_vv]
    simp [delta_vv]

/-- `(1 ⊗ δ) ∘ ν = ν ∘ δ`: `δ` is a comodule map of `K(2)`. -/
theorem delta_coact (x : KoszulAlgebra 2) :
    (koszulDifferential 2).lTensor _ (aOneCoaction x) = aOneCoaction (koszulDifferential 2 x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : Ideal.Quotient.mk (koszulIdeal 2) (C a) = a • (1 : KoszulAlgebra 2) := by
      rw [Algebra.smul_def (A := KoszulAlgebra 2), mul_one]; rfl
    rw [h1, map_smul aOneCoaction a 1, LinearMap.map_smul, LinearMap.map_smul, delta_one,
      smul_zero]
    erw [coact_one]
    rw [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, delta_one, tmul_zero, smul_zero]
    exact (map_zero aOneCoaction.toLinearMap).symm
  | add p q hp hq =>
    rw [map_add, coact_add, map_add, hp, hq, map_add, coact_add]
  | mul_X p i hp =>
    rw [map_mul, coact_mul, lTensor_delta_mul, hp, delta_coact_gen, delta_mul, coact_add,
      coact_mul, coact_mul]

/-- The image of a weighted-homogeneous polynomial under an algebra map sending each variable
into the piece of its weight, for a multiplicative family of pieces. -/
theorem aeval_mem {ι B : Type} [CommRing B] [Algebra (ZMod 2) B] (M : ℕ → Submodule (ZMod 2) B)
    (one_mem : (1 : B) ∈ M 0) (mul_mem : ∀ a b (x y : B), x ∈ M a → y ∈ M b → x * y ∈ M (a + b))
    (wt : ι → ℕ) (f : MvPolynomial ι (ZMod 2) →ₐ[ZMod 2] B) (hf : ∀ i, f (X i) ∈ M (wt i))
    {p : MvPolynomial ι (ZMod 2)} {σ : ℕ} (hp : IsWeightedHomogeneous wt p σ) : f p ∈ M σ := by
  have hmono (d : ι →₀ ℕ) : f (monomial d 1) ∈ M (Finsupp.weight wt d) := by
    induction d using Finsupp.induction_linear with
    | zero => simpa using one_mem
    | add d d' hd hd' =>
      rw [← mul_one (1 : ZMod 2), ← monomial_mul, map_mul, map_add]
      exact mul_mem _ _ _ _ hd hd'
    | single i k =>
      rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
      induction k with
      | zero => simpa using one_mem
      | succ k ih => rw [pow_succ, add_mul, one_mul]; exact mul_mem _ _ _ _ ih (hf i)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← hp (mem_support_iff.1 hd), show monomial d (coeff d p) = coeff d p • monomial d 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact Submodule.smul_mem _ _ (hmono d)

/-- `A(1)_* ⊗ N` inside `A(1)_* ⊗ B`. -/
abbrev tens {B : Type} [AddCommGroup B] [Module (ZMod 2) B] (N : Submodule (ZMod 2) B) :
    Submodule (ZMod 2) (DualTwo.FiniteDual 1 ⊗[ZMod 2] B) :=
  LinearMap.range (N.subtype.lTensor (DualTwo.FiniteDual 1))

theorem tmul_mem_tens {B : Type} [AddCommGroup B] [Module (ZMod 2) B] (N : Submodule (ZMod 2) B)
    (c : DualTwo.FiniteDual 1) {k : B} (hk : k ∈ N) : c ⊗ₜ k ∈ tens N :=
  ⟨c ⊗ₜ ⟨k, hk⟩, rfl⟩

theorem tens_mul_mem {B : Type} [CommRing B] [Algebra (ZMod 2) B]
    (N : ℕ → Submodule (ZMod 2) B) (hN : ∀ a b (x y : B), x ∈ N a → y ∈ N b → x * y ∈ N (a + b))
    (a b : ℕ) (x y : DualTwo.FiniteDual 1 ⊗[ZMod 2] B) (hx : x ∈ tens (N a))
    (hy : y ∈ tens (N b)) : x * y ∈ tens (N (a + b)) := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨t', rfl⟩ := hy
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, MulZeroClass.zero_mul (M₀ := DualTwo.FiniteDual 1 ⊗[ZMod 2] B)]
    exact zero_mem _
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, Distrib.right_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] B)]
    exact add_mem h₁ h₂
  | tmul c k =>
    induction t' using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, MulZeroClass.mul_zero (M₀ := DualTwo.FiniteDual 1 ⊗[ZMod 2] B)]
      exact zero_mem _
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, Distrib.left_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] B)]
      exact add_mem h₁ h₂
    | tmul c' k' =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_tens _ _ (hN _ _ _ _ k.2 k'.2)

theorem tens_one_mem {B : Type} [CommRing B] [Algebra (ZMod 2) B] (N : Submodule (ZMod 2) B)
    (h : (1 : B) ∈ N) : (1 : DualTwo.FiniteDual 1 ⊗[ZMod 2] B) ∈ tens N := by
  rw [Algebra.TensorProduct.one_def]
  exact tmul_mem_tens _ _ h

theorem koszulDegree_mul (a b : ℕ) (x y : KoszulAlgebra 2) (hx : x ∈ koszulDegree 2 a)
    (hy : y ∈ koszulDegree 2 b) : x * y ∈ koszulDegree 2 (a + b) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p * q, IsWeightedHomogeneous.mul hp hq,
    map_mul (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2)) p q⟩

theorem one_mem_koszulDegree : (1 : KoszulAlgebra 2) ∈ koszulDegree 2 0 :=
  ⟨1, isWeightedHomogeneous_one (ZMod 2) _, map_one (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2))⟩

theorem X_mem_koszulDegree (i : Fin 2 ⊕ Fin 2) :
    Ideal.Quotient.mk (koszulIdeal 2) (X i) ∈
      koszulDegree 2 (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1) i) :=
  ⟨X i, isWeightedHomogeneous_X (ZMod 2) _ i, rfl⟩

theorem coact_X_mem (i : Fin 2 ⊕ Fin 2) :
    (aOneCoaction.comp (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2))) (X i) ∈
      tens (koszulDegree 2 (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1) i)) := by
  rcases i with i | i
  · fin_cases i
    · erw [coact_e0]
      exact add_mem (tmul_mem_tens _ _ one_mem_koszulDegree)
        (tmul_mem_tens _ _ (X_mem_koszulDegree (.inl 0)))
    · erw [coact_e1]
      refine add_mem (add_mem (tmul_mem_tens _ _ one_mem_koszulDegree)
        (tmul_mem_tens _ _ ?_)) (tmul_mem_tens _ _ (X_mem_koszulDegree (.inl 1)))
      rw [pow_two]
      exact koszulDegree_mul 0 0 _ _ (X_mem_koszulDegree (.inl 0)) (X_mem_koszulDegree (.inl 0))
  · erw [coact_vv]
    exact tmul_mem_tens _ _ (X_mem_koszulDegree (.inr i))

/-- The coaction of `K(2)` preserves the `v`-degree. -/
theorem coact_mem_koszulDegree (σ : ℕ) (x : KoszulAlgebra 2) (hx : x ∈ koszulDegree 2 σ) :
    aOneCoaction x ∈ tens (koszulDegree 2 σ) := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact aeval_mem (B := AK) (fun n => tens (koszulDegree 2 n)) (tens_one_mem _ one_mem_koszulDegree)
    (tens_mul_mem _ koszulDegree_mul) (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1))
    (aOneCoaction.comp (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2))) coact_X_mem hp

/-- The coaction of `K(2)` carries `Ω^σ` into `A(1)_* ⊗ Ω^σ`. -/
theorem coact_mem_syzygy (σ : ℕ) (x : KoszulAlgebra 2) (hx : x ∈ aOneSyzygy σ) :
    aOneCoaction x ∈ tens (aOneSyzygy σ) := by
  obtain ⟨t, ht⟩ := coact_mem_koszulDegree σ x hx.1
  have hex : Function.Exact (Submodule.inclusion (inf_le_left : aOneSyzygy σ ≤ koszulDegree 2 σ))
      (koszulDifferential 2 ∘ₗ (koszulDegree 2 σ).subtype) := by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y, y.2, hy⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.2.2
  obtain ⟨t', rfl⟩ := (Module.Flat.lTensor_exact (DualTwo.FiniteDual 1) hex t).1 (by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ht, delta_coact,
      LinearMap.mem_ker.1 hx.2]
    exact map_zero aOneCoaction)
  refine ⟨t', ?_⟩
  rw [← ht, ← LinearMap.lTensor_comp_apply, Submodule.subtype_comp_inclusion]
  rfl

theorem coactOne_X0 : coactOne (X 0) = 1 ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_zero,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]

theorem coactOne_X1 : coactOne (X 1) = 1 ⊗ₜ X 1 + (u ^ 2) ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    map_add, Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq, add_right_inj]
  rfl

theorem coactOne_X2 : coactOne (X 2) = 1 ⊗ₜ X 2 + u ⊗ₜ X 1 + w ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val, map_add,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]
  rfl

theorem phi_X0 : phi (Ideal.Quotient.mk barIdeal (X 0)) = vv 0 := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp [aOneGen]

theorem phi_X1 : phi (Ideal.Quotient.mk barIdeal (X 1)) = e0 ^ 2 * vv 0 + vv 1 := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp [aOneGen]

theorem phi_X2 : phi (Ideal.Quotient.mk barIdeal (X 2)) = e1 * vv 0 + e0 * vv 1 := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp [aOneGen]

/-- `φ` is a map of `A(1)_*`-comodule algebras: `ν ∘ φ = (1 ⊗ φ) ∘ (π ⊗ 1)ν` on `R_*`. -/
theorem coact_phi : aOneCoaction.comp (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal)) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (DualTwo.FiniteDual 1))
      (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal))).comp coactOne := by
  refine MvPolynomial.algHom_ext fun i => ?_
  match i with
  | 0 =>
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [phi_X0, coactOne_X0, coact_vv, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, phi_X0]
    rfl
  | 1 =>
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [phi_X1, coactOne_X1, coact_add, coact_mul, coact_e0_sq, coact_vv, coact_vv, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, phi_X1, phi_X0]
    rw [Distrib.right_distrib (R := AK), Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, tmul_add]
    simp only [AlgHom.coe_id, id_eq]
    abel
  | 2 =>
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [phi_X2, coactOne_X2, coact_add, coact_mul, coact_mul, coact_e0, coact_e1, coact_vv,
      coact_vv, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, phi_X2, phi_X1, phi_X0]
    rw [Distrib.right_distrib (R := AK), Distrib.right_distrib (R := AK),
      Distrib.right_distrib (R := AK), Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [AlgHom.coe_id, id_eq, mul_one, one_mul, tmul_add]
    abel

theorem map_id_eq_lTensor {B B' : Type} [CommRing B] [Algebra (ZMod 2) B] [CommRing B']
    [Algebra (ZMod 2) B'] (F : B →ₐ[ZMod 2] B') (t : DualTwo.FiniteDual 1 ⊗[ZMod 2] B) :
    Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (DualTwo.FiniteDual 1)) F t =
      F.toLinearMap.lTensor _ t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c b => rfl

theorem coactOne_X_mem (i : Fin 3) : coactOne (X i) ∈ tens (piece ((1 : Fin 3 → ℕ) i)) := by
  rw [Pi.one_apply]
  match i with
  | 0 =>
    rw [coactOne_X0]
    exact tmul_mem_tens _ _ (isHomogeneous_X (ZMod 2) 0)
  | 1 =>
    rw [coactOne_X1]
    exact add_mem (tmul_mem_tens _ _ (isHomogeneous_X (ZMod 2) 1))
      (tmul_mem_tens _ _ (isHomogeneous_X (ZMod 2) 0))
  | 2 =>
    rw [coactOne_X2]
    exact add_mem (add_mem (tmul_mem_tens _ _ (isHomogeneous_X (ZMod 2) 2))
      (tmul_mem_tens _ _ (isHomogeneous_X (ZMod 2) 1)))
      (tmul_mem_tens _ _ (isHomogeneous_X (ZMod 2) 0))

/-- The coaction `(π ⊗ 1) ∘ ν` of `R_*` preserves `R^σ`. -/
theorem coactOne_mem_piece (σ : ℕ) (p : RStar) (hp : p ∈ piece σ) :
    coactOne p ∈ tens (piece σ) :=
  aeval_mem (B := DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar) (fun n => tens (piece n))
    (tens_one_mem _ (isHomogeneous_one (Fin 3) (ZMod 2)))
    (tens_mul_mem _ fun _ _ _ _ hx hy => IsHomogeneous.mul hx hy) 1 coactOne coactOne_X_mem hp

/-- `im(φ^σ) ⊂ K(2)`. -/
abbrev phiRange (σ : ℕ) : Submodule (ZMod 2) (KoszulAlgebra 2) := LinearMap.range (phiPiece σ)

/-- `im(φ^σ)` is a subcomodule of `K(2)`. -/
theorem coact_mem_phiRange (σ : ℕ) (x : KoszulAlgebra 2) (hx : x ∈ phiRange σ) :
    aOneCoaction x ∈ tens (phiRange σ) := by
  obtain ⟨⟨r, hr⟩, rfl⟩ := hx
  obtain ⟨p, hp, rfl⟩ := hr
  obtain ⟨t, ht⟩ := coactOne_mem_piece σ p hp
  let r : piece σ →ₗ[ZMod 2] barPiece σ :=
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.restrict
      fun q hq => Submodule.mem_map_of_mem hq
  let g : piece σ →ₗ[ZMod 2] phiRange σ :=
    LinearMap.codRestrict _ (phiPiece σ ∘ₗ r) fun q => ⟨r q, rfl⟩
  refine ⟨g.lTensor _ t, ?_⟩
  have h1 : (phiRange σ).subtype ∘ₗ g =
      (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal)).toLinearMap ∘ₗ (piece σ).subtype :=
    LinearMap.ext fun q => rfl
  rw [← LinearMap.lTensor_comp_apply, h1, LinearMap.lTensor_comp_apply, ht, ← map_id_eq_lTensor,
    ← AlgHom.comp_apply, ← coact_phi]
  rfl

section Quotient

variable (I : Submodule (ZMod 2) (KoszulAlgebra 2)) (hI : ∀ x ∈ I, aOneCoaction x ∈ tens I)

/-- The coaction of `K(2)/I` for a subcomodule `I`. -/
def quotCoact :
    KoszulAlgebra 2 ⧸ I →ₗ[ZMod 2] DualTwo.FiniteDual 1 ⊗[ZMod 2] (KoszulAlgebra 2 ⧸ I) :=
  I.liftQ (I.mkQ.lTensor _ ∘ₗ aOneCoaction.toLinearMap) fun x hx => by
    obtain ⟨t, ht⟩ := hI x hx
    have h0 : I.mkQ ∘ₗ I.subtype = 0 :=
      LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero I).2 y.2
    rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← ht,
      ← LinearMap.lTensor_comp_apply, h0, LinearMap.lTensor_zero, LinearMap.zero_apply]

theorem quotCoact_mk (x : KoszulAlgebra 2) :
    quotCoact I hI (I.mkQ x) = I.mkQ.lTensor _ (aOneCoaction x) := rfl

/-- `K(2)/I` as a left `A(1)_*`-comodule. -/
def quotComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (KoszulAlgebra 2 ⧸ I) where
  coact := quotCoact I hI
  coassoc := by
    refine Submodule.linearMap_qext I (LinearMap.ext fun x => ?_)
    show extCoact _ _ (quotCoact I hI (I.mkQ x)) =
      (quotCoact I hI).lTensor _ (quotCoact I hI (I.mkQ x))
    have hk : extCoact (DualTwo.FiniteDual 1) (KoszulAlgebra 2) (aOneCoaction x) =
        aOneCoaction.toLinearMap.lTensor _ (aOneCoaction x) :=
      LinearMap.congr_fun kComodule.coassoc x
    have hq : quotCoact I hI ∘ₗ I.mkQ = I.mkQ.lTensor _ ∘ₗ aOneCoaction.toLinearMap := rfl
    rw [quotCoact_mk, ← LinearMap.comp_apply (extCoact _ _), extCoact_natural,
      LinearMap.comp_apply, hk, ← LinearMap.lTensor_comp_apply, ← hq, LinearMap.lTensor_comp_apply]
  counit_coact := by
    refine Submodule.linearMap_qext I (LinearMap.ext fun x => ?_)
    show contr _ _ (quotCoact I hI (I.mkQ x)) = I.mkQ x
    rw [quotCoact_mk, ← LinearMap.comp_apply (contr _ _), contr_natural, LinearMap.comp_apply]
    exact congrArg I.mkQ (LinearMap.congr_fun kComodule.counit_coact x)

end Quotient

/-- `Ω^σ_{A(1)_*}(E(ξ₁²)) ⊂ K(2)` as a subcomodule. -/
def omegaComodule (σ : ℕ) : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (aOneSyzygy σ) :=
  restrictComodule kComodule (aOneSyzygy σ) (coact_mem_syzygy σ)

theorem quot_mem_cok (σ : ℕ) (y : KoszulAlgebra 2 ⧸ phiRange σ) (hy : y ∈ cokernelPhi σ) :
    quotCoact (phiRange σ) (coact_mem_phiRange σ) y ∈ tens (cokernelPhi σ) := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨t, ht⟩ := coact_mem_syzygy σ x hx
  refine ⟨(psi σ).lTensor _ t, ?_⟩
  rw [← LinearMap.lTensor_comp_apply]
  show _ = quotCoact (phiRange σ) (coact_mem_phiRange σ) ((phiRange σ).mkQ x)
  rw [quotCoact_mk, ← ht, ← LinearMap.lTensor_comp_apply]
  rfl

/-- `cok(φ^σ) ⊂ K(2)/im(φ^σ)` as a subcomodule. -/
def cokComodule (σ : ℕ) : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (cokernelPhi σ) :=
  restrictComodule (quotComodule (phiRange σ) (coact_mem_phiRange σ)) (cokernelPhi σ)
    (quot_mem_cok σ)

theorem omega_coact_spec (σ : ℕ) (x : aOneSyzygy σ) :
    (aOneSyzygy σ).subtype.lTensor _ ((omegaComodule σ).coact x) = aOneCoaction x :=
  lTensor_restrictCoact kComodule (aOneSyzygy σ) (coact_mem_syzygy σ) x

theorem cok_coact_spec (σ : ℕ) (y : cokernelPhi σ) :
    (cokernelPhi σ).subtype.lTensor _ ((cokComodule σ).coact y) =
      quotCoact (phiRange σ) (coact_mem_phiRange σ) y :=
  lTensor_restrictCoact (quotComodule (phiRange σ) (coact_mem_phiRange σ)) (cokernelPhi σ)
    (quot_mem_cok σ) y

/-- `ψ^σ : Ω^σ → cok(φ^σ)` is a comodule map. -/
theorem psi_comod (σ : ℕ) :
    (cokComodule σ).coact ∘ₗ psi σ = (psi σ).lTensor _ ∘ₗ (omegaComodule σ).coact := by
  refine LinearMap.ext fun x => lTensor_subtype_injective (C := DualTwo.FiniteDual 1)
    (cokernelPhi σ) ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cok_coact_spec, ← LinearMap.lTensor_comp_apply]
  have h : (cokernelPhi σ).subtype ∘ₗ psi σ = (phiRange σ).mkQ ∘ₗ (aOneSyzygy σ).subtype := rfl
  rw [h, LinearMap.lTensor_comp_apply, omega_coact_spec]
  exact quotCoact_mk (phiRange σ) (coact_mem_phiRange σ) x.1

section CobarMap

variable {R : Type} [CommRing R] {C : Type} [AddCommGroup C] [Module R C] [Coalgebra R C]
  {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  (Q : LeftComodule R C N) (Q' : LeftComodule R C N') (f : N →ₗ[R] N')

/-- `1 ⊗ f : C^{⊗s} ⊗ N → C^{⊗s} ⊗ N'`. -/
def cobarMap : (s : ℕ) → cobarTens R C N s →ₗ[R] cobarTens R C N' s
  | 0 => f
  | s + 1 => (cobarMap s).lTensor C

theorem cobarMap_comm (hf : Q'.coact ∘ₗ f = f.lTensor C ∘ₗ Q.coact) (s : ℕ) :
    cobarD Q' s ∘ₗ cobarMap f s = cobarMap f (s + 1) ∘ₗ cobarD Q s := by
  induction s with
  | zero => exact hf
  | succ s ih =>
    rw [cobarD_succ, cobarD_succ, LinearMap.sub_comp, LinearMap.comp_sub]
    show extCoact C _ ∘ₗ (cobarMap f s).lTensor C - (cobarD Q' s).lTensor C ∘ₗ
        (cobarMap f s).lTensor C = ((cobarMap f s).lTensor C).lTensor C ∘ₗ extCoact C _ -
        (cobarMap f (s + 1)).lTensor C ∘ₗ (cobarD Q s).lTensor C
    rw [extCoact_natural]
    congr 1
    rw [← LinearMap.lTensor_comp, ih, LinearMap.lTensor_comp]

/-- The chain map `C^{⊗(s+1)} ⊗ N → C^{⊗(s+1)} ⊗ N'` of cobar resolutions induced by a comodule
map `f`. -/
def cobarChainMap (hf : Q'.coact ∘ₗ f = f.lTensor C ∘ₗ Q.coact) :
    cobarComplex Q ⟶ cobarComplex Q' :=
  CochainComplex.ofHom (fun s => (ModuleCat.ofHom (cobarMap f (s + 1)) :
    (cobarComplex Q).X s ⟶ (cobarComplex Q').X s)) fun s =>
    ModuleCat.hom_ext (by
      show ((cobarComplex Q').d s (s + 1)).hom ∘ₗ cobarMap f (s + 1) =
        cobarMap f (s + 1 + 1) ∘ₗ ((cobarComplex Q).d s (s + 1)).hom
      rw [cobarComplex_d, cobarComplex_d]
      exact cobarMap_comm Q Q' f hf (s + 1))

end CobarMap

/-- `Ω^σ_{A(1)_*}(E(ξ₁²))` with the coaction of `K(2)` and its cobar resolution. -/
def omegaAOne (σ : ℕ) : AOneComodule (aOneSyzygy σ) LinearMap.id aOneCoaction.toLinearMap where
  comul_mk := coalgebraOne_comul_mk
  counit_mk := coalgebraOne_counit_mk
  comod := omegaComodule σ
  coact_eq x hx := by
    rw [LinearMap.lTensor_id]
    exact lTensor_restrictCoact kComodule (aOneSyzygy σ) (coact_mem_syzygy σ) ⟨x, hx⟩
  resolution := cobarResolution (omegaComodule σ)

/-- `cok(φ^σ)` with the coaction induced from `K(2)` and its cobar resolution. -/
def cokAOne (σ : ℕ) : AOneComodule (cokernelPhi σ) (LinearMap.range (phiPiece σ)).mkQ
    aOneCoaction.toLinearMap where
  comul_mk := coalgebraOne_comul_mk
  counit_mk := coalgebraOne_counit_mk
  comod := cokComodule σ
  coact_eq _ hx :=
    lTensor_restrictCoact (quotComodule (phiRange σ) (coact_mem_phiRange σ)) (cokernelPhi σ)
      (quot_mem_cok σ) ⟨_, hx⟩
  resolution := cobarResolution (cokComodule σ)

/-- `ψ^σ` lifted to cobar resolutions, for every `σ`. -/
def psiLift (σ : ℕ) : PsiLift σ where
  omega := omegaAOne σ
  cok := cokAOne σ
  lift := cobarChainMap (omegaComodule σ) (cokComodule σ) (psi σ) (psi_comod σ)
  lift_hom s := extCoact_natural (cobarMap (psi σ) s)
  lift_ι := (psi_comod σ).symm

/-- The source's case `σ = 2` (Bruner–Rognes, Definition 3.23, `σ ≥ 2`): the `A(1)_*`-comodules
`Ω² = Ω²_{A(1)_*}(E(ξ₁²)) ⊂ A(1)_* ⊗ 𝔽₂[v₀, v₁]` (coaction the coproduct of `A(1)_*`, induced
from `A_*`) and `cok(φ²)`, the image of `Ω²` in `K(2)/φ(R̄²)` with the induced coaction, their
cobar injective resolutions, and the chain map `1 ⊗ ψ²` of cobar resolutions lifting the
projection `ψ² : Ω² → cok(φ²)`. -/
def psiLiftTwo : PsiLift 2 := psiLift 2

theorem coactOne_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) (DualTwo.FiniteDual 1)
      (DualTwo.FiniteDual 1) RStar).toAlgHom.comp
      ((Algebra.TensorProduct.map comulOne (AlgHom.id (ZMod 2) RStar)).comp coactOne) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (DualTwo.FiniteDual 1)) coactOne).comp
      coactOne := by
  refine MvPolynomial.algHom_ext fun i => ?_
  match i with
  | 0 => simp [coactOne_X0, comulOne_one, Algebra.TensorProduct.one_def]
  | 1 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X1]
    simp [coactOne_X0, coactOne_X1, comulOne_one, Algebra.TensorProduct.one_def, comulOne_u_sq,
      tmul_add, add_tmul]
    abel
  | 2 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X2]
    simp [coactOne_X0, coactOne_X1, coactOne_X2, comulOne_one, Algebra.TensorProduct.one_def,
      comulOne_u, comulOne_w, tmul_add, add_tmul]
    abel

theorem coactOne_counit :
    (Algebra.TensorProduct.lid (ZMod 2) RStar).toAlgHom.comp
      ((Algebra.TensorProduct.map counitOne (AlgHom.id (ZMod 2) RStar)).comp coactOne) =
    AlgHom.id (ZMod 2) RStar := by
  refine MvPolynomial.algHom_ext fun i => ?_
  match i with
  | 0 => simp [coactOne_X0]
  | 1 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X1]
    simp [counitOne_u]
  | 2 =>
    simp only [AlgHom.comp_apply]
    rw [coactOne_X2]
    simp [counitOne_u, counitOne_w]

/-- `R_*` as a left `A(1)_*`-comodule, coaction `(π ⊗ 1) ∘ ν`. -/
def rStarComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) RStar where
  coact := coactOne.toLinearMap
  coassoc := congr(($coactOne_coassoc).toLinearMap)
  counit_coact := congr(($coactOne_counit).toLinearMap)

section Descend

variable {C M Q : Type} [AddCommGroup C] [Module (ZMod 2) C] [Coalgebra (ZMod 2) C]
  [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup Q] [Module (ZMod 2) Q]
  (P : LeftComodule (ZMod 2) C M) (π : M →ₗ[ZMod 2] Q) (hπ : LinearMap.range π = ⊤)
  (hker : ∀ m, π m = 0 → π.lTensor C (P.coact m) = 0)

include hπ in

/-- A linear section of a surjection of `𝔽₂`-vector spaces. -/
def sectionOf : Q →ₗ[ZMod 2] M :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Classical.choose (π.exists_rightInverse_of_surjective hπ)

include hπ in
theorem comp_sectionOf : π ∘ₗ sectionOf π hπ = LinearMap.id :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Classical.choose_spec (π.exists_rightInverse_of_surjective hπ)

include hπ in
theorem exists_eq_of_range (q : Q) : ∃ m, π m = q :=
  ⟨sectionOf π hπ q, LinearMap.congr_fun (comp_sectionOf π hπ) q⟩

/-- The coaction descended along `π`: `(1 ⊗ π) ∘ ν ∘ s` for a section `s`. -/
def descendCoact : Q →ₗ[ZMod 2] C ⊗[ZMod 2] Q :=
  π.lTensor C ∘ₗ P.coact ∘ₗ sectionOf π hπ

include hker in
theorem descendCoact_comp : descendCoact P π hπ ∘ₗ π = π.lTensor C ∘ₗ P.coact := by
  refine LinearMap.ext fun m => ?_
  have h : π (sectionOf π hπ (π m) - m) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply π, comp_sectionOf, LinearMap.id_apply, sub_self]
  have h2 := hker _ h
  rw [map_sub, map_sub, sub_eq_zero] at h2
  exact h2

include hker in
/-- The quotient comodule `Q` of `P` along a surjection `π` whose kernel the coaction carries
into `C ⊗ ker π`. -/
def descendComodule : LeftComodule (ZMod 2) C Q where
  coact := descendCoact P π hπ
  coassoc := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨m, rfl⟩ := exists_eq_of_range π hπ q
    have hk : extCoact C M (P.coact m) = P.coact.lTensor C (P.coact m) :=
      LinearMap.congr_fun P.coassoc m
    have hq := descendCoact_comp P π hπ hker
    show extCoact C Q (descendCoact P π hπ (π m)) =
      (descendCoact P π hπ).lTensor C (descendCoact P π hπ (π m))
    rw [← LinearMap.comp_apply (descendCoact P π hπ) π, hq, LinearMap.comp_apply,
      ← LinearMap.comp_apply (extCoact C Q), extCoact_natural, LinearMap.comp_apply, hk,
      ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hq]
  counit_coact := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨m, rfl⟩ := exists_eq_of_range π hπ q
    show contr C Q (descendCoact P π hπ (π m)) = π m
    rw [← LinearMap.comp_apply (descendCoact P π hπ) π, descendCoact_comp P π hπ hker,
      LinearMap.comp_apply, ← LinearMap.comp_apply (contr C Q), contr_natural,
      LinearMap.comp_apply]
    exact congrArg π (LinearMap.congr_fun P.counit_coact m)

include hker in
theorem descendComodule_coact (m : M) :
    (descendComodule P π hπ hker).coact (π m) = π.lTensor C (P.coact m) :=
  LinearMap.congr_fun (descendCoact_comp P π hπ hker) m

end Descend

theorem w_sq : w ^ 2 = 0 := by
  rw [w_eq, add_sq_two, v_sq, ← pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, u_pow_four]
  simp

/-- `x₇⁴` is primitive: `ν(x₇⁴) = 1 ⊗ x₇⁴`. -/
theorem coactOne_X2_pow_four : coactOne (X 2 ^ 4) = 1 ⊗ₜ (X 2 ^ 4 : RStar) := by
  have hu : (u ^ 2) ^ 2 = 0 := by rw [← pow_mul]; exact u_pow_four
  rw [show coactOne (X 2 ^ 4) = coactOne (X 2) ^ 4 from coactOne.toRingHom.map_pow _ _,
    coactOne_X2, show 4 = 2 * 2 from rfl, pow_mul]
  simp only [add_sq_two (B := DualTwo.FiniteDual 1 ⊗[ZMod 2] RStar),
    Algebra.TensorProduct.tmul_pow, w_sq, hu, zero_tmul, add_zero, one_pow]
  rw [← pow_mul]

/-- `(1 ⊗ q) ∘ ν` kills `(x₇⁴)`. -/
theorem lTensor_mk_coactOne_of_mem {x : RStar} (hx : x ∈ barIdeal) :
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.lTensor _ (coactOne x) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have hz : Ideal.Quotient.mk barIdeal (X 2 ^ 4 : RStar) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  rw [← map_id_eq_lTensor, map_mul, map_mul, coactOne_X2_pow_four,
    Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, hz, tmul_zero,
    MulZeroClass.mul_zero (M₀ := DualTwo.FiniteDual 1 ⊗[ZMod 2] RBar)]

/-- `R̄_* = R_*/(x₇⁴)` as a left `A(1)_*`-comodule, the coaction descended from `(π ⊗ 1) ∘ ν`. -/
def rBarComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) RBar :=
  descendComodule rStarComodule (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap
    (LinearMap.range_eq_top.2 (Ideal.Quotient.mkₐ_surjective (ZMod 2) barIdeal))
    fun _ hm => lTensor_mk_coactOne_of_mem (Ideal.Quotient.eq_zero_iff_mem.1 hm)

theorem rBar_coact_mk (x : RStar) :
    rBarComodule.coact (Ideal.Quotient.mk barIdeal x) =
      (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.lTensor _ (coactOne x) :=
  descendComodule_coact _ _ _ _ x

/-- The coaction of `R̄_*` preserves `R̄^τ`. -/
theorem coact_mem_barPiece (τ : ℕ) (y : RBar) (hy : y ∈ barPiece τ) :
    rBarComodule.coact y ∈ tens (barPiece τ) := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨t, ht⟩ := coactOne_mem_piece τ p hp
  let r : piece τ →ₗ[ZMod 2] barPiece τ :=
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap.restrict
      fun q hq => Submodule.mem_map_of_mem hq
  refine ⟨r.lTensor _ t, ?_⟩
  have h1 : (barPiece τ).subtype ∘ₗ r =
      (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap ∘ₗ (piece τ).subtype := rfl
  rw [← LinearMap.lTensor_comp_apply, h1, LinearMap.lTensor_comp_apply, ht]
  exact (rBar_coact_mk p).symm

/-- `R̄^τ ⊂ R̄_*` as a subcomodule. -/
def barPieceComodule (τ : ℕ) : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (barPiece τ) :=
  restrictComodule rBarComodule (barPiece τ) (coact_mem_barPiece τ)

theorem barPiece_coact_spec (τ : ℕ) (x : barPiece τ) :
    (barPiece τ).subtype.lTensor _ ((barPieceComodule τ).coact x) = rBarComodule.coact x :=
  lTensor_restrictCoact rBarComodule (barPiece τ) (coact_mem_barPiece τ) x

/-- The `A(1)_*`-comodule `R̄^τ ⊂ R̄_* = R_*/(x₇⁴)`, coaction induced from `(π ⊗ 1) ∘ ν` along
`q : R_* → R̄_*`, with its cobar injective resolution: the parameters `D` of `Ē₁` and `XFour`. -/
def barAOne (τ : ℕ) : AOneComodule (barPiece τ)
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap where
  comul_mk := coalgebraOne_comul_mk
  counit_mk := coalgebraOne_counit_mk
  comod := barPieceComodule τ
  coact_eq x hx := (barPiece_coact_spec τ ⟨_, hx⟩).trans (rBar_coact_mk x)
  resolution := cobarResolution (barPieceComodule τ)

theorem phi_mk_mem_koszulDegree (σ : ℕ) (p : RStar) (hp : p ∈ piece σ) :
    phi (Ideal.Quotient.mk barIdeal p) ∈ koszulDegree 2 σ :=
  aeval_mem (koszulDegree 2) one_mem_koszulDegree koszulDegree_mul 1
    (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal)) (fun i => by
      rw [Pi.one_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      match i with
      | 0 => rw [phi_X0]; exact X_mem_koszulDegree (.inr 0)
      | 1 =>
        rw [phi_X1, pow_two]
        exact add_mem (koszulDegree_mul 0 1 _ _ (koszulDegree_mul 0 0 _ _
          (X_mem_koszulDegree (.inl 0)) (X_mem_koszulDegree (.inl 0)))
          (X_mem_koszulDegree (.inr 0))) (X_mem_koszulDegree (.inr 1))
      | 2 =>
        rw [phi_X2]
        exact add_mem (koszulDegree_mul 0 1 _ _ (X_mem_koszulDegree (.inl 1))
          (X_mem_koszulDegree (.inr 0)))
          (koszulDegree_mul 0 1 _ _ (X_mem_koszulDegree (.inl 0)) (X_mem_koszulDegree (.inr 1))))
    hp

theorem delta_phi_mk (p : RStar) :
    koszulDifferential 2 (phi (Ideal.Quotient.mk barIdeal p)) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk barIdeal (C a) = algebraMap (ZMod 2) RBar a from rfl,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, delta_one, smul_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, map_mul, delta_mul, hp, mul_zero, add_zero]
    match i with
    | 0 => rw [phi_X0, delta_vv, mul_zero]
    | 1 => rw [KoComparisonSanity.phi_x6_isCycle, mul_zero]
    | 2 => rw [KoComparisonSanity.phi_x7_isCycle, mul_zero]

/-- `φ` carries `R̄^σ` into `Ω^σ` (the well-definedness of `φ^σ`). -/
theorem phi_mem_syzygy (σ : ℕ) (x : RBar) (hx : x ∈ barPiece σ) : phi x ∈ aOneSyzygy σ := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨phi_mk_mem_koszulDegree σ p hp, LinearMap.mem_ker.2 (delta_phi_mk p)⟩

/-- `φ^σ : R̄^σ → Ω^σ`. -/
def phiBar (σ : ℕ) : barPiece σ →ₗ[ZMod 2] aOneSyzygy σ :=
  (phiPiece σ).codRestrict (aOneSyzygy σ) fun x => phi_mem_syzygy σ x x.2

/-- `φ^σ : R̄^σ → Ω^σ` is a comodule map. -/
theorem phiBar_comod (σ : ℕ) :
    (omegaComodule σ).coact ∘ₗ phiBar σ = (phiBar σ).lTensor _ ∘ₗ (barPieceComodule σ).coact := by
  refine LinearMap.ext fun x => lTensor_subtype_injective (C := DualTwo.FiniteDual 1)
    (aOneSyzygy σ) ?_
  obtain ⟨_, ⟨p, hp, rfl⟩⟩ := x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, omega_coact_spec, ← LinearMap.lTensor_comp_apply]
  have h : (aOneSyzygy σ).subtype ∘ₗ phiBar σ = phi.toLinearMap ∘ₗ (barPiece σ).subtype := rfl
  rw [h, LinearMap.lTensor_comp_apply, barPiece_coact_spec]
  have h2 := AlgHom.congr_fun coact_phi p
  simp only [AlgHom.comp_apply] at h2
  rw [map_id_eq_lTensor] at h2
  rw [show ((⟨_, ⟨p, hp, rfl⟩⟩ : barPiece σ) : RBar) = Ideal.Quotient.mk barIdeal p from rfl,
    rBar_coact_mk, ← LinearMap.lTensor_comp_apply]
  exact h2

/-- The chain map `1 ⊗ φ^σ` of cobar resolutions lifting `φ^σ : R̄^σ → Ω^σ`: the fields
`phiLift`, `phiLift_hom`, `phiLift_ι` of `XFour (barAOne) (psiLift σ)`. -/
def phiChainMap (σ : ℕ) : (barAOne σ).resolution.X ⟶ (psiLift σ).omega.resolution.X :=
  cobarChainMap (barPieceComodule σ) (omegaComodule σ) (phiBar σ) (phiBar_comod σ)

theorem phiChainMap_hom (σ s : ℕ) : ((phiChainMap σ).f s).hom ∈
    ((barAOne σ).resolution.comod s).hom ((psiLift σ).omega.resolution.comod s) :=
  extCoact_natural (cobarMap (phiBar σ) s)

theorem phiChainMap_ι (σ : ℕ) (x : barPiece σ) : ∃ hx : phiPiece σ x ∈ aOneSyzygy σ,
    ((phiChainMap σ).f 0).hom ((barAOne σ).resolution.ι x) =
      (psiLift σ).omega.resolution.ι ⟨phiPiece σ x, hx⟩ :=
  ⟨(phiBar σ x).2, (LinearMap.congr_fun (phiBar_comod σ) x).symm⟩

/-- `φ^σ` lifted to cobar resolutions, for every `σ`: the chain map `1 ⊗ φ^σ` from the cobar
resolution of `R̄^σ` to that of `Ω^σ`. -/
def phiLift (σ : ℕ) : PhiLift barAOne (psiLift σ) where
  phiLift := phiChainMap σ
  phiLift_hom := phiChainMap_hom σ
  phiLift_ι := phiChainMap_ι σ

/-- The source's case `σ = 2` (Bruner–Rognes, §3.4, opening paragraph, with `σ ≥ 2` from
Definition 3.23): the `A(1)_*`-comodules `R̄² ⊂ R̄_* = R_*/(x₇⁴)` (coaction descended from
`R_*`) and `Ω² ⊂ A(1)_* ⊗ 𝔽₂[v₀, v₁]`, their cobar injective resolutions, and the chain map
`1 ⊗ φ²` lifting the comodule map `φ² : R̄² → Ω²`, `x₄ ↦ v₀`, `x₆ ↦ ξ₁²v₀ + v₁`,
`x₇ ↦ ξ̄₂v₀ + ξ₁v₁`: the datum from which `φ²_*` and the notation `a x₄²` are formed. -/
def phiLiftTwo : PhiLift barAOne (psiLift 2) := phiLift 2

end HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.KoComparison
