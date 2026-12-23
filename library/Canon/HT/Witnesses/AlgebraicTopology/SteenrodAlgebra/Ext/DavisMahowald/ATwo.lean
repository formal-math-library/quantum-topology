import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.ATwo
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.ATwo.Sanity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

noncomputable section

open MvPolynomial TensorProduct SteenrodAlgebra SteenrodAlgebra.DavisMahowald

namespace HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.ATwo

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
  · simp [Sanity.xiBar_zero]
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
  simp [Fin.sum_univ_two, Sanity.xiBar_zero, Sanity.xiBar_one, neg_eq_self]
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
      · rw [Sanity.xiBar_one, map_neg, Even.neg_pow (by decide)]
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
  rwa [PNat.one_coe, Sanity.xiBar_one, map_pow, map_neg, show 2 ^ (1 + 2 - 1) = 4 from rfl,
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

theorem coactOne_X0 : coactOne (X 0) = 1 ⊗ₜ X 0 := Sanity.coactOne_x4

theorem coactOne_X1 : coactOne (X 1) = 1 ⊗ₜ X 1 + (u ^ 2) ⊗ₜ X 0 := by
  rw [Sanity.coactOne_x6, map_pow]; rfl

theorem coactOne_X2 : coactOne (X 2) = 1 ⊗ₜ X 2 + u ⊗ₜ X 1 + w ⊗ₜ X 0 := by
  rw [Sanity.coactOne_x7]; rfl

theorem counitOne_w : counitOne w = 0 := by
  rw [w_eq]
  simp [map_add, map_pow, counitOne_u, counitOne_v]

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

theorem eq_single_of_weight (d : Fin 3 →₀ ℕ) (h : Finsupp.weight 1 d = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  have hs : d 0 + d 1 + d 2 = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  by_cases h0 : d 0 = 1
  · refine ⟨0, Finsupp.ext fun j => ?_⟩
    fin_cases j <;> simp <;> omega
  · by_cases h1 : d 1 = 1
    · refine ⟨1, Finsupp.ext fun j => ?_⟩
      fin_cases j <;> simp <;> omega
    · refine ⟨2, Finsupp.ext fun j => ?_⟩
      fin_cases j <;> simp <;> omega

theorem coactOne_X_mem (i : Fin 3) :
    coactOne (X i) ∈ LinearMap.range ((piece 1).subtype.lTensor (DualTwo.FiniteDual 1)) := by
  match i with
  | 0 => exact ⟨1 ⊗ₜ Sanity.xs 0, by rw [coactOne_X0]; rfl⟩
  | 1 => exact ⟨1 ⊗ₜ Sanity.xs 1 + (u ^ 2) ⊗ₜ Sanity.xs 0, by rw [coactOne_X1]; simp; rfl⟩
  | 2 =>
    exact ⟨1 ⊗ₜ Sanity.xs 2 + u ⊗ₜ Sanity.xs 1 + w ⊗ₜ Sanity.xs 0, by
      rw [coactOne_X2]; simp; rfl⟩

theorem coactOne_mem_piece_one (x : RStar) (hx : x ∈ piece 1) :
    rStarComodule.coact x ∈ LinearMap.range ((piece 1).subtype.lTensor (DualTwo.FiniteDual 1)) := by
  have hx' : IsHomogeneous x 1 := hx
  show coactOne x ∈ _
  rw [x.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨i, rfl⟩ := eq_single_of_weight d (hx' (mem_support_iff.1 hd))
  rw [show monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) x) =
      algebraMap (ZMod 2) RStar (coeff (Finsupp.single i 1) x) * X i by
    rw [algebraMap_eq, X, C_mul_monomial, mul_one], map_mul, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ _ (coactOne_X_mem i)

/-- `R^1 = 𝔽₂{x₄, x₆, x₇}` as a left `A(1)_*`-comodule: `ν(x₄) = 1 ⊗ x₄`,
`ν(x₆) = 1 ⊗ x₆ + ξ₁² ⊗ x₄`, `ν(x₇) = 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄`. -/
def pieceOneComodule : LeftComodule (ZMod 2) (DualTwo.FiniteDual 1) (piece 1) :=
  restrictComodule rStarComodule (piece 1) coactOne_mem_piece_one

/-- The `A(1)_*`-comodule `R^1 = 𝔽₂{x₄, x₆, x₇} ⊂ R_*` of Bruner–Rognes, equation (3.1), with the
coalgebra `A(1)_*` induced from `A_*`, the coaction `(π ⊗ 1) ∘ ν` and its cobar injective
resolution `R^1 → A(1)_* ⊗ R^1 → A(1)_* ⊗ A(1)_* ⊗ R^1 → ⋯`; it computes the `σ = 1` row
`E₁^{1,s} = Ext^{s-1}_{A(1)_*}(𝔽₂, R^1)` of the Davis–Mahowald spectral sequence. -/
def aOneComodulePieceOne : AOneComodule (piece 1) LinearMap.id coactOne.toLinearMap where
  comul_mk := coalgebraOne_comul_mk
  counit_mk := coalgebraOne_counit_mk
  comod := pieceOneComodule
  coact_eq x hx := by
    rw [LinearMap.lTensor_id]
    exact lTensor_restrictCoact rStarComodule (piece 1) coactOne_mem_piece_one ⟨x, hx⟩
  resolution := cobarResolution pieceOneComodule

/-- The `A(1)_*`-comodule `R̄^1 = 𝔽₂{x₄, x₆, x₇} ⊂ R̄_* = R_*/(x₇⁴)` with coaction induced from
`(π ⊗ 1) ∘ ν` along `q : R_* → R̄_*`, the parameters of `e1Bar`: `R^1` transported along
`q : R^1 ≃ R̄^1`, with the cobar resolution; its `coact_eq` is the primitivity of `x₇⁴` modulo
`x₇⁴`. It computes the `σ = 1` row `Ē₁^{1,s} = Ext^{s-1}_{A(1)_*}(𝔽₂, R̄^1)`. -/
def aOneComoduleBarPieceOne : AOneComodule (barPiece 1)
    (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap :=
  Sanity.barPieceOneComodule aOneComodulePieceOne

end HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.ATwo
