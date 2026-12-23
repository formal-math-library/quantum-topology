import Canon.AlgebraicGeometry.DModule.OrderFiltration
import Canon.RingTheory.FilteredRing.AssociatedGraded
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

universe u

open Polynomial

namespace Algebra

/-- Degenerate case `D_X^0 = O_X`: multiplication by `X` on `ℚ[X]` has order `≤ 0`.
Catches: an index shifted down (`D_X^i` = order `< i`, so `D_X^0 = 0`).
Catalogue: rt-con-order-filtration-ring-differential-operators. -/
theorem exists_mulLeft_X_mem_diffOpOrderFiltration_zero :
    ∃ P ∈ diffOpOrderFiltration ℚ ℚ[X] 0,
      (P : Module.End ℚ ℚ[X]) = LinearMap.mulLeft ℚ (X : ℚ[X]) := by
  have h : LinearMap.mulLeft ℚ (X : ℚ[X]) ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) 1 :=
    (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
      rw [diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply]
      ring
  exact ⟨⟨_, Submodule.mem_iSup_of_mem 1 h⟩, h, rfl⟩

/-- `∂ = d/dX` lies in `D_X^1`: `[[∂, b], c] = 0`.
Catches: an index shifted down (`D_X^1` = order `0`, no vector fields).
Catalogue: rt-con-order-filtration-ring-differential-operators. -/
theorem exists_derivative_mem_diffOpOrderFiltration_one :
    ∃ P ∈ diffOpOrderFiltration ℚ ℚ[X] 1, (P : Module.End ℚ ℚ[X]) = derivative := by
  have h : (derivative : Module.End ℚ ℚ[X]) ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) 2 :=
    (mem_diffOpOrderLT_succ _ _ _).2 fun b => (mem_diffOpOrderLT_succ _ _ _).2 fun c => by
      rw [diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply, derivative_mul]
      ring
  exact ⟨⟨_, Submodule.mem_iSup_of_mem 2 h⟩, h, rfl⟩

/-- Non-instance: `∂ ∉ D_X^0` (`[∂, X] = 1 ≠ 0`).
Catches: an index shifted up (`D_X^0` = order `≤ 1`, containing vector fields).
Catalogue: rt-con-order-filtration-ring-differential-operators. -/
theorem derivative_not_mem_diffOpOrderFiltration_zero :
    ∀ P ∈ diffOpOrderFiltration ℚ ℚ[X] 0, (P : Module.End ℚ ℚ[X]) ≠ derivative := by
  intro P hP hPd
  have h : (P : Module.End ℚ ℚ[X]) ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) (0 + 1) := hP
  rw [hPd, mem_diffOpOrderLT_succ] at h
  have h0 := h X
  rw [diffOpOrderLT_zero, Submodule.mem_bot] at h0
  have := congrArg (fun f : Module.End ℚ ℚ[X] => f 1) h0
  simp [diffOpCommutator] at this

/-- `J^1 = J`.
Catches: `J^p` read as `J^(p+1)` or `J^(p-1)`.
Catalogue: rt-con-formal-neighborhood-ideal-filtration-j-p-closed-subvariety. -/
theorem stableFiltration_top_N_one {A : Type*} [CommRing A] (J : Ideal A) :
    (J.stableFiltration (⊤ : Submodule A A)).N 1 = J := by
  rw [Ideal.stableFiltration_N, pow_one, Ideal.smul_eq_mul, Ideal.mul_top]

/-- Degenerate case: `J^0 = O_X`.
Catches: `J^0` taken to be `J` or `0` instead of `O_X`.
Catalogue: rt-con-formal-neighborhood-ideal-filtration-j-p-closed-subvariety. -/
theorem stableFiltration_top_N_zero {A : Type*} [CommRing A] (J : Ideal A) :
    (J.stableFiltration (⊤ : Submodule A A)).N 0 = ⊤ := by
  rw [Ideal.stableFiltration_N, pow_zero, Ideal.one_eq_top, Submodule.top_smul]

namespace DiffOpRing

/-- `Λ_0` is the image of `ι`, as a set-theoretic range. -/
theorem mem_F_zero_iff {R A Λ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring Λ]
    [Algebra R Λ] (L : DiffOpRing R A Λ) (x : Λ) : x ∈ L.F 0 ↔ x ∈ Set.range L.ι := by
  rw [L.zero_eq]; exact Iff.rfl

/-- `Λ_i Λ_j ⊆ Λ_{i+j}` elementwise. -/
theorem mul_mem_F {R A Λ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring Λ]
    [Algebra R Λ] (L : DiffOpRing R A Λ) {i j : ℕ} {x y : Λ} (hx : x ∈ L.F i)
    (hy : y ∈ L.F j) : x * y ∈ L.F (i + j) :=
  L.mul_le i j (Submodule.mul_mem_mul hx hy)

/-- `Λ = O_X` with `Λ_i = O_X` for all `i` (`D_{X/S}` for `X = S`). -/
def self (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] : DiffOpRing R A A where
  ι := AlgHom.id R A
  F := fun _ => ⊤
  mono := fun _ _ _ => le_rfl
  mul_le := fun _ _ => le_top
  exhaustive := fun x => ⟨0, Submodule.mem_top⟩
  zero_eq := (LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩).symm
  commutator_mem := fun _ _ _ _ => Submodule.mem_top
  fg_gr := fun _ => ⟨∅, by simp, le_sup_right⟩
  gen := fun _ => le_sup_right

/-- `Λ = ℚ[t] = Sym(ℚ)` over a point, `Λ_i` the polynomials of degree `≤ i`. -/
def polynomial : DiffOpRing ℚ ℚ ℚ[X] where
  ι := Algebra.ofId ℚ ℚ[X]
  F := fun i => degreeLE ℚ (i : WithBot ℕ)
  mono := fun i j h => degreeLE_mono (by exact_mod_cast h)
  mul_le := fun i j => Submodule.mul_le.2 fun x hx y hy => by
    rw [mem_degreeLE] at hx hy ⊢
    exact (degree_mul_le x y).trans (by push_cast; exact add_le_add hx hy)
  exhaustive := fun x => ⟨x.natDegree, by simp [mem_degreeLE]⟩
  zero_eq := by
    ext x
    simp only [mem_degreeLE, Nat.cast_zero, degree_le_zero_iff, LinearMap.mem_range,
      AlgHom.toLinearMap_apply, Algebra.ofId_apply, algebraMap_eq]
    exact ⟨fun h => ⟨x.coeff 0, h.symm⟩, fun ⟨c, hc⟩ => by rw [← hc, coeff_C_zero]⟩
  commutator_mem := fun _ _ _ _ => by rw [mul_comm, sub_self]; exact zero_mem _
  fg_gr := fun i => ⟨{X ^ (i + 1)}, by simp [mem_degreeLE], fun p hp => by
    rw [mem_degreeLE] at hp
    have hmem : C (p.coeff (i + 1)) * X ^ (i + 1) ∈ Submodule.span ℚ {z : ℚ[X] |
        ∃ a : ℚ, ∃ y ∈ ({X ^ (i + 1)} : Finset ℚ[X]), z = Algebra.ofId ℚ ℚ[X] a * y} :=
      Submodule.subset_span ⟨p.coeff (i + 1), X ^ (i + 1), Finset.mem_singleton_self _,
        by rw [Algebra.ofId_apply, algebraMap_eq]⟩
    have hlow : p - C (p.coeff (i + 1)) * X ^ (i + 1) ∈ degreeLE ℚ (i : WithBot ℕ) := by
      rw [mem_degreeLE, degree_le_iff_coeff_zero]
      intro m hm
      have him : i < m := by exact_mod_cast hm
      rw [coeff_sub, coeff_C_mul_X_pow]
      rcases eq_or_ne m (i + 1) with rfl | hne
      · simp
      · rw [if_neg hne, sub_zero]
        exact (degree_le_iff_coeff_zero p _).1 hp m (by exact_mod_cast (by omega : i + 1 < m))
    have := Submodule.add_mem_sup hmem hlow
    rwa [add_sub_cancel] at this⟩
  gen := fun i p hp => by
    rw [mem_degreeLE, degree_le_iff_coeff_zero] at hp
    rw [← X_mul_divX_add p]
    refine add_mem (Submodule.mem_sup_left (Submodule.mul_mem_mul ?_ ?_))
      (Submodule.mem_sup_right ?_)
    · rw [mem_degreeLE, degree_X]; exact_mod_cast le_rfl
    · rw [mem_degreeLE, degree_le_iff_coeff_zero]
      intro m hm
      have him : i < m := by exact_mod_cast hm
      rw [coeff_divX]
      exact hp (m + 1) (by exact_mod_cast (by omega : i + 1 < m + 1))
    · rw [mem_degreeLE]
      exact degree_C_le.trans (by exact_mod_cast Nat.zero_le i)

/-- Helper filtration on `ℚ[ε]`: `ℚ` in degree `0`, all of `ℚ[ε]` from degree `1` on. -/
def dualF : ℕ → Submodule ℚ (DualNumber ℚ)
  | 0 => LinearMap.range (Algebra.ofId ℚ (DualNumber ℚ)).toLinearMap
  | _ + 1 => ⊤

/-- `Λ = ℚ[ε] = Sym(ℚ)/(ε²)` over a point, `Λ_0 = ℚ`, `Λ_i = ℚ[ε]` for `i ≥ 1`. -/
def dualNumber : DiffOpRing ℚ ℚ (DualNumber ℚ) where
  ι := Algebra.ofId ℚ (DualNumber ℚ)
  F := dualF
  mono := monotone_nat_of_le_succ fun n => by cases n <;> simp [dualF]
  mul_le := fun i j => by
    rcases i with _ | i <;> rcases j with _ | j
    · refine Submodule.mul_le.2 fun x hx y hy => ?_
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul (Algebra.ofId ℚ (DualNumber ℚ)) a b⟩
    all_goals exact le_top
  exhaustive := fun x => ⟨1, Submodule.mem_top⟩
  zero_eq := rfl
  commutator_mem := fun _ _ _ _ => by rw [mul_comm, sub_self]; exact zero_mem _
  fg_gr := fun i => by
    rcases i with _ | i
    · refine ⟨{DualNumber.eps}, fun _ _ => Submodule.mem_top, fun x _ => ?_⟩
      have hx : x = Algebra.ofId ℚ (DualNumber ℚ) x.snd * DualNumber.eps +
          Algebra.ofId ℚ (DualNumber ℚ) x.fst := by
        ext <;> simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
      rw [hx]
      exact Submodule.add_mem_sup
        (Submodule.subset_span ⟨x.snd, DualNumber.eps, Finset.mem_singleton_self _, rfl⟩)
        ⟨x.fst, rfl⟩
    · exact ⟨∅, by simp, le_sup_right⟩
  gen := fun i => by
    rcases i with _ | i
    · refine fun x _ => Submodule.mem_sup_left ?_
      have h1 : (1 : DualNumber ℚ) ∈ dualF 0 := ⟨1, map_one (Algebra.ofId ℚ (DualNumber ℚ))⟩
      rw [← mul_one x]
      exact Submodule.mul_mem_mul Submodule.mem_top h1
    · exact le_sup_right

/-- `ℚ`-algebra maps `ℚ → ℚ[ε]` land in `ℚ = Λ_0`: `(ι c).snd = 0`. -/
theorem snd_algHom_dualNumber (f : ℚ →ₐ[ℚ] DualNumber ℚ) (c : ℚ) : (f c).snd = 0 := by
  have h : f c = algebraMap ℚ (DualNumber ℚ) c := f.commutes c
  rw [h, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]

/-- Degenerate case: `Λ = O_X` (`Λ_i = O_X`) satisfies 2.1.1-2.1.6 (`D_{X/S}` for `X = S`).
Catches: axioms too strong for the degenerate `Λ = O_X` (e.g. `Gr_1 ≠ 0` required).
Catalogue: rt-def-sheaf-rings-differential-operators-2. -/
theorem exists_self (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    ∃ L : DiffOpRing R A A, ∀ i, L.F i = ⊤ :=
  ⟨self R A, fun _ => rfl⟩

/-- `Sym(ℚ) = ℚ[t]` with the degree filtration satisfies 2.1.1-2.1.6.
Catches: `Gr_i` asked to be free of rank `0`, or `O_X` central in the wrong sense; fails if `Λ_i Λ_j
⊆ Λ_{i+j}` is misindexed.
Catalogue: rt-def-sheaf-rings-differential-operators-2. -/
theorem exists_polynomial :
    ∃ L : DiffOpRing ℚ ℚ ℚ[X], ∀ i, L.F i = degreeLE ℚ (i : WithBot ℕ) :=
  ⟨polynomial, fun _ => rfl⟩

/-- Non-instance (2.1.2): `Λ_0` is the image of `O_X`, so `ε ∉ Λ_0` for every `Λ` on `ℚ[ε]`.
Catches: `Λ_0` not tied to the image of `O_X` (condition 2.1.2 dropped).
Catalogue: rt-def-sheaf-rings-differential-operators-2. -/
theorem eps_not_mem_zero (L : DiffOpRing ℚ ℚ (DualNumber ℚ)) : DualNumber.eps ∉ L.F 0 := by
  intro h
  obtain ⟨c, hc⟩ := (L.mem_F_zero_iff _).1 h
  have := snd_algHom_dualNumber L.ι c
  rw [hc, DualNumber.snd_eps] at this
  exact one_ne_zero this

/-- Non-instance (2.1.6, generation in degree one): if `Λ_1 = Λ_0` on `ℚ[ε]` then `ε ∉ Λ_2`.
Catches: condition 2.1.6 (generation in degree one) dropped.
Catalogue: rt-def-sheaf-rings-differential-operators-2. -/
theorem eps_not_mem_two_of_le (L : DiffOpRing ℚ ℚ (DualNumber ℚ)) (h : L.F 1 ≤ L.F 0) :
    DualNumber.eps ∉ L.F 2 := fun hε =>
  L.eps_not_mem_zero (sup_le ((mul_le_mul' h h).trans (L.mul_le 0 0)) h (L.gen 1 hε))

/-- `c • t^n = 0` in `Sym_A(A) = A[t]` (`t = ι 1`) only for `c = 0`. -/
theorem smul_ι_one_pow_eq_zero_iff {A : Type*} [CommRing A] (c : A) (n : ℕ) :
    c • SymmetricAlgebra.ι A A 1 ^ n = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have := congrArg (fun s => (SymmetricAlgebra.lift (LinearMap.toSpanSingleton A A[X] X) s).coeff n)
    h
  simpa [SymmetricAlgebra.lift_ι_apply] using this

/-- `Sym^n(A) ⊆ Sym_A(A)` is `A t^n`. -/
theorem mem_range_ι_pow_iff {A : Type*} [CommRing A] (n : ℕ) (s : SymmetricAlgebra A A) :
    s ∈ LinearMap.range (SymmetricAlgebra.ι A A) ^ n ↔
      ∃ c : A, c • SymmetricAlgebra.ι A A 1 ^ n = s := by
  have hr : LinearMap.range (SymmetricAlgebra.ι A A) =
      Submodule.span A {SymmetricAlgebra.ι A A 1} := by
    ext s
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine exists_congr fun c => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hr, Submodule.span_pow, Set.singleton_pow, Submodule.mem_span_singleton]

/-- Degenerate case: `Λ = O_X` is almost polynomial, with `Gr_1 = 0` and `Gr = Sym(0) = O_X`.
Catches: `Gr_1 ≠ 0` demanded, excluding the degenerate `Λ = O_X`.
Catalogue: rt-def-almost-polynomial-sheaf-rings-differential-operators. -/
theorem isAlmostPolynomial_self (A : Type u) [CommRing A] : (self A A).IsAlmostPolynomial := by
  have hbot : LinearMap.range (SymmetricAlgebra.ι A (Fin 0 → A)) = ⊥ :=
    LinearMap.range_eq_bot.2 <| LinearMap.ext fun m => by
      rw [Subsingleton.elim m 0, map_zero, LinearMap.zero_apply]
  let alg : (⊤ : AddSubgroup A) →+ SymmetricAlgebra A (Fin 0 → A) :=
    (algebraMap A (SymmetricAlgebra A (Fin 0 → A))).toAddMonoidHom.comp (⊤ : AddSubgroup A).subtype
  refine ⟨Fin 0 → A, inferInstance, inferInstance, inferInstance, inferInstance,
    { ι := AlgHom.id A A
      F := fun _ => ⊤
      mono := fun _ _ _ => le_rfl
      mul_mem := fun _ _ => AddSubgroup.mem_top _
      exhaustive := fun x => ⟨0, AddSubgroup.mem_top x⟩
      mem_zero_iff := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => AddSubgroup.mem_top x⟩
      symbol := fun n => if n = 0 then alg else 0
      symbol_ι := fun a => by simp [alg]
      symbol_mul := fun {m n} x y => by
        rcases m with _ | m <;> rcases n with _ | n <;> simp [alg]
      symbol_eq_zero_iff := fun n x => by
        rcases n with _ | n
        · simp [alg, SymmetricAlgebra.algebraMap_eq_zero_iff]
        · rw [if_neg (Nat.succ_ne_zero n), AddMonoidHom.zero_apply]
          exact ⟨fun _ => Or.inr ⟨0, n.succ_pos, AddSubgroup.mem_top _⟩, fun _ => rfl⟩
      mem_pow_iff := fun n s => by
        rcases n with _ | n
        · rw [pow_zero, Submodule.mem_one]
          exact ⟨fun ⟨y, hy⟩ => ⟨⟨y, AddSubgroup.mem_top y⟩, by simpa [alg] using hy⟩,
            fun ⟨x, hx⟩ => ⟨x, by simpa [alg] using hx⟩⟩
        · rw [hbot, pow_succ, Submodule.mul_bot, Submodule.mem_bot]
          exact ⟨fun h => ⟨0, by simp [h]⟩, fun ⟨x, hx⟩ => by simpa using hx.symm⟩ },
    rfl, fun _ => Submodule.top_toAddSubgroup.symm⟩

/-- The symbol `σ_n(p) = p_n t^n` of `Λ = ℚ[t] = Sym(ℚ)`. -/
def polySymbol (n : ℕ) : (polynomial.F n).toAddSubgroup →+ SymmetricAlgebra ℚ ℚ where
  toFun x := (x : ℚ[X]).coeff n • SymmetricAlgebra.ι ℚ ℚ 1 ^ n
  map_zero' := by simp
  map_add' x y := by simp [add_smul]

/-- `σ_n(p) = p_n t^n`. -/
theorem polySymbol_apply (n : ℕ) (x : (polynomial.F n).toAddSubgroup) :
    polySymbol n x = (x : ℚ[X]).coeff n • SymmetricAlgebra.ι ℚ ℚ 1 ^ n := rfl

/-- The symbols of `Λ = ℚ[t] = Sym(ℚ)`, `σ_n(p) = p_n t^n`. -/
def polynomialAlmostPolynomial : AlmostPolynomial ℚ ℚ ℚ[X] ℚ where
  ι := Algebra.ofId ℚ ℚ[X]
  F := fun i => (polynomial.F i).toAddSubgroup
  mono := fun _ _ h => (Submodule.toAddSubgroup_le _ _).2 (polynomial.mono h)
  mul_mem := fun hx hy => polynomial.mul_mem_F hx hy
  exhaustive := polynomial.exhaustive
  mem_zero_iff := polynomial.mem_F_zero_iff
  symbol := polySymbol
  symbol_ι a := by
    rw [polySymbol_apply]
    simp [Algebra.ofId_apply, algebraMap_eq, Algebra.algebraMap_eq_smul_one]
  symbol_mul {m n} x y := by
    rw [polySymbol_apply, polySymbol_apply, polySymbol_apply]
    show ((x : ℚ[X]) * y).coeff (m + n) • _ = _
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 x.2))
      (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 y.2)), smul_mul_smul_comm, pow_add]
  symbol_eq_zero_iff n x := by
    rw [polySymbol_apply]
    have hx := mem_degreeLE.1 x.2
    rw [smul_ι_one_pow_eq_zero_iff]
    refine ⟨fun h => ?_, ?_⟩
    · rcases n with _ | n
      · left
        have hC := eq_C_of_degree_le_zero (show degree (x : ℚ[X]) ≤ 0 by exact_mod_cast hx)
        rw [hC, h, C_0]
      · refine Or.inr ⟨n, n.lt_succ_self, mem_degreeLE.2 ?_⟩
        rw [degree_le_iff_coeff_zero]
        intro m hm
        have hnm : n < m := by exact_mod_cast hm
        rcases eq_or_ne m (n + 1) with rfl | hne
        · exact h
        · exact (degree_le_iff_coeff_zero _ _).1 hx m (by exact_mod_cast (by omega : n + 1 < m))
    · rintro (h | ⟨m, hm, hxm⟩)
      · rw [h, coeff_zero]
      · exact coeff_eq_zero_of_degree_lt
          ((mem_degreeLE.1 hxm).trans_lt (by exact_mod_cast hm))
  mem_pow_iff n s := by
    rw [mem_range_ι_pow_iff]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨C c * X ^ n, mem_degreeLE.2 (degree_C_mul_X_pow_le n c)⟩, by
        rw [polySymbol_apply]
        show (C c * X ^ n).coeff n • _ = _
        rw [coeff_C_mul_X_pow, if_pos rfl]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩

/-- `Λ = ℚ[t] = Sym(ℚ)` with the degree filtration is almost polynomial, with `M = Gr_1 = ℚ`.
Catches: `Gr_1(Λ) = 0` demanded instead of locally free.
Catalogue: rt-def-almost-polynomial-sheaf-rings-differential-operators. -/
theorem isAlmostPolynomial_polynomial : polynomial.IsAlmostPolynomial :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, polynomialAlmostPolynomial,
    rfl, fun _ => rfl⟩

/-- Non-instance: `ℚ[ε]` (`Gr = ℚ ⊕ ℚε`, `ε² = 0`) is not almost polynomial: `Gr_1 ≅ ℚ` but
`Gr_2 = 0 ≠ Sym²(ℚ)`.
Catches: `Gr(Λ) = Sym(Gr_1)` dropped (only `Gr_1` locally free asked).
Catalogue: rt-def-almost-polynomial-sheaf-rings-differential-operators. -/
theorem not_isAlmostPolynomial_dualNumber : ¬ dualNumber.IsAlmostPolynomial := by
  rintro ⟨M, _, _, _, _, P, hι, hF⟩
  have hε1 : DualNumber.eps ∈ P.F 1 := by
    rw [hF]; exact (Submodule.mem_top : DualNumber.eps ∈ (⊤ : Submodule ℚ (DualNumber ℚ)))
  have hsq : P.symbol 1 ⟨_, hε1⟩ * P.symbol 1 ⟨_, hε1⟩ = 0 := by
    rw [← P.symbol_mul]
    have : (⟨DualNumber.eps * DualNumber.eps, P.mul_mem hε1 hε1⟩ : P.F (1 + 1)) = 0 :=
      Subtype.ext DualNumber.eps_mul_eps
    rw [this, map_zero]
  have hs := (P.mem_pow_iff 1 (P.symbol 1 ⟨_, hε1⟩)).2 ⟨_, rfl⟩
  rw [pow_one] at hs
  obtain ⟨m, hm⟩ := hs
  have hm0 : m = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℚ m).1 fun φ => ?_
    have := congrArg (SymmetricAlgebra.lift φ) hsq
    rw [← hm, map_mul, SymmetricAlgebra.lift_ι_apply, map_zero] at this
    exact mul_self_eq_zero.1 this
  rw [hm0, map_zero] at hm
  rcases (P.symbol_eq_zero_iff 1 _).1 hm.symm with h | ⟨j, hj, hmem⟩
  · have := congrArg TrivSqZeroExt.snd h
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
    exact one_ne_zero this
  · obtain rfl := Nat.lt_one_iff.1 hj
    rw [hF 0] at hmem
    exact eps_not_mem_zero _ hmem

/-- Degenerate case: `O_X` is a `Λ`-module for `Λ = O_X`.
Catches: coherence asked for more than finite generation over `O_X`.
Catalogue: rt-def-lambda-module. -/
theorem isLambdaModule_self (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (self R A).IsLambdaModule A :=
  ⟨{1}, (AddSubgroup.eq_top_iff' _).2 fun x => AddSubgroup.subset_closure
    (show ∃ (a : A) (y : A), y ∈ ({1} : Finset A) ∧ x = (self R A).ι a • y from
      ⟨x, 1, Finset.mem_singleton_self _, by simp [self]⟩)⟩

/-- Non-instance: `Λ = ℚ[t]` is a finitely generated `Λ`-module but not a `Λ`-module in
Simpson's sense, as it is not coherent over `O_X = ℚ`.
Catches: finite generation over `Λ` in place of coherence over `O_X`.
Catalogue: rt-def-lambda-module. -/
theorem not_isLambdaModule_polynomial : ¬ polynomial.IsLambdaModule ℚ[X] := by
  rintro ⟨s, hs⟩
  have hι (a : ℚ) : polynomial.ι a = C a := by
    simp [polynomial, Algebra.ofId_apply, algebraMap_eq]
  have hle : AddSubgroup.closure {z | ∃ (a : ℚ) (y : ℚ[X]), y ∈ s ∧ z = polynomial.ι a • y} ≤
      (degreeLE ℚ ((s.sup natDegree : ℕ) : WithBot ℕ)).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, smul_eq_mul, hι, C_mul']
    refine Submodule.smul_mem _ a (mem_degreeLE.2 (degree_le_natDegree.trans ?_))
    exact_mod_cast Finset.le_sup (f := natDegree) hy
  have := hle (hs.ge (AddSubgroup.mem_top (X ^ (s.sup natDegree + 1))))
  rw [Submodule.mem_toAddSubgroup, mem_degreeLE, degree_X_pow] at this
  exact absurd (by exact_mod_cast this : s.sup natDegree + 1 ≤ s.sup natDegree) (by omega)

/-- `D_X^{<n}` on `X = 𝔸¹_ℚ`, the operators of order `< n`. -/
abbrev weylOrd (n : ℕ) : Submodule ℚ[X] (Module.End ℚ ℚ[X]) :=
  diffOpOrderLT (AlgHom.id ℚ ℚ[X]) n

/-- The commutator `[P, b]` on `ℚ[X]`, as a product in `End_ℚ(ℚ[X])`. -/
theorem weyl_commutator_eq (P : Module.End ℚ ℚ[X]) (b : ℚ[X]) :
    diffOpCommutator (AlgHom.id ℚ ℚ[X]) P b = P * lmul ℚ ℚ[X] b - lmul ℚ ℚ[X] b * P := rfl

/-- Multiplication by `a` is `a • 1` in `End_ℚ(ℚ[X])`. -/
theorem weyl_lmul_eq (a : ℚ[X]) : lmul ℚ ℚ[X] a = a • (1 : Module.End ℚ ℚ[X]) := rfl

/-- Order `< n` implies order `< n + 1`. -/
theorem weylOrd_le_succ : ∀ n, weylOrd n ≤ weylOrd (n + 1)
  | 0 => bot_le
  | n + 1 => fun _ hP => (mem_diffOpOrderLT_succ _ _ _).2 fun b =>
      weylOrd_le_succ n ((mem_diffOpOrderLT_succ _ _ _).1 hP b)

/-- The order filtration on `ℚ[X]` is monotone. -/
theorem weylOrd_mono : Monotone weylOrd := monotone_nat_of_le_succ weylOrd_le_succ

/-- `[P Q, c] = P [Q, c] + [P, c] Q`. -/
theorem weyl_commutator_mul (P Q : Module.End ℚ ℚ[X]) (c : ℚ[X]) :
    diffOpCommutator (AlgHom.id ℚ ℚ[X]) (P * Q) c =
      P * diffOpCommutator (AlgHom.id ℚ ℚ[X]) Q c +
        diffOpCommutator (AlgHom.id ℚ ℚ[X]) P c * Q := by
  simp only [weyl_commutator_eq, mul_sub, sub_mul, mul_assoc]; abel

/-- Orders add under composition on `ℚ[X]`. -/
theorem weyl_mul_mem (m : ℕ) : ∀ (n : ℕ) (P Q : Module.End ℚ ℚ[X]), P ∈ weylOrd (m + 1) →
    Q ∈ weylOrd (n + 1) → P * Q ∈ weylOrd (m + n + 1) := by
  induction m with
  | zero =>
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ
      simp only [mem_diffOpOrderLT_succ, diffOpOrderLT_zero, Submodule.mem_bot] at hP hQ ⊢
      intro c
      rw [weyl_commutator_mul, hQ, hP, mul_zero, zero_mul, add_zero]
    | succ n ihn =>
      intro P Q hP hQ c
      rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hP
      rw [weyl_commutator_mul, (Submodule.mem_bot _).1 (hP c), zero_mul, add_zero]
      exact ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ c
      rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hQ
      rw [weyl_commutator_mul, (Submodule.mem_bot _).1 (hQ c), mul_zero, zero_add]
      exact ihm 0 _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP c) hQ
    | succ n ihn =>
      intro P Q hP hQ c
      have h2 := ihm (n + 1) _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP c) hQ
      rw [show m + (n + 1) + 1 = m + 1 + (n + 1) by omega] at h2
      rw [weyl_commutator_mul]
      exact add_mem (ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)) h2

/-- Multiplication operators have order `0`. -/
theorem weyl_smul_one_mem (a : ℚ[X]) : a • (1 : Module.End ℚ ℚ[X]) ∈ weylOrd 1 :=
  Submodule.smul_mem _ a <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [weyl_commutator_eq, one_mul, mul_one, sub_self]; exact zero_mem _

/-- An operator of order `0` is multiplication by `P 1`. -/
theorem weyl_eq_smul_one {P : Module.End ℚ ℚ[X]} (hP : P ∈ weylOrd 1) :
    P = P 1 • (1 : Module.End ℚ ℚ[X]) := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun f : Module.End ℚ ℚ[X] => f 1)
    ((Submodule.mem_bot _).1 ((mem_diffOpOrderLT_succ _ _ _).1 hP x))
  simp only [weyl_commutator_eq, LinearMap.sub_apply, Module.End.mul_apply, coe_lmul_eq_mul,
    LinearMap.mul_apply', mul_one, LinearMap.zero_apply, sub_eq_zero] at h
  rw [h, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_comm]

/-- `∂ = d/dX` as an element of `End_ℚ(ℚ[X])`. -/
abbrev weylD : Module.End ℚ ℚ[X] := derivative

/-- `∂` has order `≤ 1`. -/
theorem weylD_mem : weylD ∈ weylOrd 2 :=
  (mem_diffOpOrderLT_succ _ _ _).2 fun b => (mem_diffOpOrderLT_succ _ _ _).2 fun c => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply, derivative_mul]
    ring

/-- `∂^j` has order `≤ j`. -/
theorem weylD_pow_mem (j : ℕ) : weylD ^ j ∈ weylOrd (j + 1) := by
  induction j with
  | zero => rw [pow_zero, ← one_smul ℚ[X] (1 : Module.End ℚ ℚ[X])]; exact weyl_smul_one_mem 1
  | succ j ih => rw [pow_succ]; exact weyl_mul_mem j 1 _ _ ih weylD_mem

/-- `P ↦ [P, X]`, `ℚ[X]`-linear. -/
def weylCommX : Module.End ℚ ℚ[X] →ₗ[ℚ[X]] Module.End ℚ ℚ[X] where
  toFun P := diffOpCommutator (AlgHom.id ℚ ℚ[X]) P X
  map_add' P Q := LinearMap.ext fun x => by
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq]; ring
  map_smul' c P := LinearMap.ext fun x => by
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, smul_eq_mul,
      RingHom.id_apply]; ring

/-- `[∂^{j+1}, X] = (j + 1) ∂^j`. -/
theorem weylCommX_D_pow (j : ℕ) :
    weylCommX (weylD ^ (j + 1)) = C ((j : ℚ) + 1) • weylD ^ j := by
  refine LinearMap.ext fun x => ?_
  simp only [weylCommX, diffOpCommutator, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq,
    LinearMap.smul_apply, Module.End.pow_apply, smul_eq_mul]
  rw [mul_comm X x, iterate_derivative_mul_X, Nat.add_sub_cancel, nsmul_eq_mul, C_add, C_1]
  simp only [map_natCast, Nat.cast_add, Nat.cast_one]; ring

/-- Commuting with `X` means commuting with `ℚ[X]`, i.e. order `0`. -/
theorem weyl_mem_one_of_commX {T : Module.End ℚ ℚ[X]} (hT : weylCommX T = 0) :
    T ∈ weylOrd 1 := by
  let S : Subalgebra ℚ ℚ[X] := (Subalgebra.centralizer ℚ {T}).comap (lmul ℚ ℚ[X])
  have hX : X ∈ S := by
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have := hT
    simp only [weylCommX, LinearMap.coe_mk, AddHom.coe_mk, weyl_commutator_eq, sub_eq_zero] at this
    exact this
  have hS : ∀ b, b ∈ S := fun b => (adjoin_le (Set.singleton_subset_iff.2 hX) :
    adjoin ℚ {X} ≤ S) (by rw [adjoin_X]; trivial)
  refine (mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
  have := hS b
  rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at this
  rw [diffOpOrderLT_zero, Submodule.mem_bot, weyl_commutator_eq, this T rfl, sub_self]

/-- `c, g ↦ (c, g 0, g 1, …)`. -/
def weylCons (c : ℚ[X]) (g : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => c
  | j + 1 => g j

/-- Every operator of order `≤ n` on `ℚ[X]` is `∑_{j ≤ n} a_j ∂^j`. -/
theorem weyl_exists_eq_sum (n : ℕ) : ∀ P ∈ weylOrd (n + 1),
    ∃ a : ℕ → ℚ[X], P = ∑ j ∈ Finset.range (n + 1), a j • weylD ^ j := by
  induction n with
  | zero =>
    intro P hP
    exact ⟨fun _ => P 1, by rw [Finset.sum_range_one, pow_zero]; exact weyl_eq_smul_one hP⟩
  | succ n ih =>
    intro P hP
    obtain ⟨b, hb⟩ := ih (weylCommX P) ((mem_diffOpOrderLT_succ _ _ _).1 hP X)
    set g : ℕ → ℚ[X] := fun j => C ((j : ℚ) + 1)⁻¹ * b j
    set Q := ∑ j ∈ Finset.range (n + 1), g j • weylD ^ (j + 1)
    have hQ : weylCommX Q = weylCommX P := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, weylCommX_D_pow, smul_smul, mul_comm, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ (by positivity), C_1, one_mul]
    have hPQ := weyl_eq_smul_one (weyl_mem_one_of_commX (by rw [map_sub, hQ, sub_self] :
      weylCommX (P - Q) = 0))
    refine ⟨weylCons ((P - Q) 1) g, ?_⟩
    rw [Finset.sum_range_succ', pow_zero]
    simp only [weylCons]
    rw [← hPQ]; abel

/-- Operators of finite order lie in `D_X`. -/
theorem weylOrd_le_diffOp (n : ℕ) : weylOrd n ≤ diffOpAlong (AlgHom.id ℚ ℚ[X]) :=
  le_iSup (fun m => diffOpOrderLT (AlgHom.id ℚ ℚ[X]) m) n

/-- `ι a = diffOpOfFun a` acts as `a • 1`. -/
theorem coe_diffOpOfFun (a : ℚ[X]) :
    (diffOpOfFun ℚ ℚ[X] a : Module.End ℚ ℚ[X]) = a • 1 := rfl

/-- `∂ ∈ D_X`. -/
def weylΔ : diffOp ℚ ℚ[X] := ⟨weylD, weylOrd_le_diffOp 2 weylD_mem⟩

/-- `Δ^j` acts as `∂^j`. -/
theorem coe_weylΔ_pow (j : ℕ) :
    ((weylΔ ^ j : diffOp ℚ ℚ[X]) : Module.End ℚ ℚ[X]) = weylD ^ j :=
  SubmonoidClass.coe_pow _ _

/-- `ι a * y` acts as `a • y`. -/
theorem coe_diffOpOfFun_mul (a : ℚ[X]) (y : diffOp ℚ ℚ[X]) :
    ((diffOpOfFun ℚ ℚ[X] a * y : diffOp ℚ ℚ[X]) : Module.End ℚ ℚ[X]) =
      a • (y : Module.End ℚ ℚ[X]) := by
  rw [Subalgebra.coe_mul, coe_diffOpOfFun, smul_mul_assoc, one_mul]

/-- `D_X^i` as a `ℚ`-submodule of `D_X`, the operators of order `< i + 1`. -/
abbrev weylF (i : ℕ) : Submodule ℚ (diffOp ℚ ℚ[X]) :=
  ((weylOrd (i + 1)).restrictScalars ℚ).comap (diffOp ℚ ℚ[X]).val.toLinearMap

/-- `D_X^i` is order `< i + 1`. -/
theorem weyl_mem_F_iff (i : ℕ) (x : diffOp ℚ ℚ[X]) :
    x ∈ weylF i ↔ (x : Module.End ℚ ℚ[X]) ∈ weylOrd (i + 1) := Iff.rfl

/-- `a ∂^j ∈ D_X^i` for `j ≤ i`. -/
theorem weyl_term_mem {i j : ℕ} (a : ℚ[X]) (h : j ≤ i) :
    diffOpOfFun ℚ ℚ[X] a * weylΔ ^ j ∈ weylF i := by
  rw [weyl_mem_F_iff, coe_diffOpOfFun_mul, coe_weylΔ_pow]
  exact Submodule.smul_mem _ a (weylOrd_mono (by omega) (weylD_pow_mem j))

/-- `weyl_exists_eq_sum` inside `D_X`. -/
theorem weyl_exists_eq_sum' (n : ℕ) (x : diffOp ℚ ℚ[X]) (hx : x ∈ weylF n) :
    ∃ a : ℕ → ℚ[X], x = ∑ j ∈ Finset.range (n + 1), diffOpOfFun ℚ ℚ[X] (a j) * weylΔ ^ j := by
  obtain ⟨a, ha⟩ := weyl_exists_eq_sum n _ hx
  refine ⟨a, Subtype.ext ?_⟩
  rw [show (x : Module.End ℚ ℚ[X]) = _ from ha, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by rw [coe_diffOpOfFun_mul, coe_weylΔ_pow]

/-- `D_X` on `X = 𝔸¹_ℚ` (the first Weyl algebra `ℚ⟨X, ∂⟩`, Grothendieck's operators on `ℚ[X]`)
with `ι = diffOpOfFun` and its order filtration `D_X^i` satisfies 2.1.1-2.1.6,
`Gr(D_X) = ℚ[X][ξ] = Sym(T_X)`: Simpson's example `D_{X/S}` for `X = 𝔸¹` smooth over
`S = Spec ℚ` (Simpson, *Moduli of representations of the fundamental group I*, §2, pdf p. 32).
-/
def weylAlgebra : DiffOpRing ℚ ℚ[X] (diffOp ℚ ℚ[X]) where
  ι := diffOpOfFun ℚ ℚ[X]
  F := weylF
  mono := fun i j h x hx => (weyl_mem_F_iff _ _).2
    (weylOrd_mono (by omega) ((weyl_mem_F_iff _ _).1 hx))
  mul_le := fun i j => Submodule.mul_le.2 fun x hx y hy => by
    rw [weyl_mem_F_iff, Subalgebra.coe_mul]
    exact weyl_mul_mem i j _ _ hx hy
  exhaustive := fun x => by
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ weylOrd_mono.directed_le).1 x.2
    exact ⟨n, (weyl_mem_F_iff _ _).2 (weylOrd_le_succ n hn)⟩
  zero_eq := by
    ext x
    rw [weyl_mem_F_iff, LinearMap.mem_range]
    refine ⟨fun h => ⟨(x : Module.End ℚ ℚ[X]) 1, Subtype.ext ?_⟩, ?_⟩
    · rw [AlgHom.toLinearMap_apply, coe_diffOpOfFun]; exact (weyl_eq_smul_one h).symm
    · rintro ⟨a, rfl⟩
      rw [AlgHom.toLinearMap_apply, coe_diffOpOfFun]; exact weyl_smul_one_mem a
  commutator_mem := fun i a x hx => by
    have h := (mem_diffOpOrderLT_succ _ _ _).1 ((weyl_mem_F_iff _ _).1 hx) a
    rw [weyl_commutator_eq] at h
    rw [weyl_mem_F_iff, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, ← neg_sub]
    exact neg_mem h
  fg_gr := fun i => by
    refine ⟨{weylΔ ^ (i + 1)}, ?_, fun x hx => ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff, SetLike.mem_coe, weyl_mem_F_iff,
        coe_weylΔ_pow]
      exact weylD_pow_mem (i + 1)
    obtain ⟨a, rfl⟩ := weyl_exists_eq_sum' (i + 1) x hx
    rw [Finset.sum_range_succ]
    exact add_mem
      (Submodule.mem_sup_right
        (sum_mem fun j hj => weyl_term_mem _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
      (Submodule.mem_sup_left
        (Submodule.subset_span ⟨a (i + 1), _, Finset.mem_singleton_self _, rfl⟩))
  gen := fun i x hx => by
    obtain ⟨a, rfl⟩ := weyl_exists_eq_sum' (i + 1) x hx
    have hΔ (b : ℚ[X]) : diffOpOfFun ℚ ℚ[X] b * weylΔ ∈ weylF 1 := by
      simpa using weyl_term_mem (i := 1) (j := 1) b le_rfl
    have hpow {j : ℕ} (hj : j ≤ i) : weylΔ ^ j ∈ weylF i := by
      simpa using weyl_term_mem (i := i) (j := j) 1 hj
    have h0 : diffOpOfFun ℚ ℚ[X] (a 0) * weylΔ ^ 0 ∈ weylF i := weyl_term_mem (a 0) (Nat.zero_le i)
    rw [Finset.sum_range_succ']
    refine add_mem (Submodule.mem_sup_left (sum_mem fun j hj => ?_)) (Submodule.mem_sup_right h0)
    rw [pow_succ', ← mul_assoc]
    exact Submodule.mul_mem_mul (hΔ _) (hpow (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))

/-- `D_X = Algebra.diffOp ℚ ℚ[X]` on `X = 𝔸¹_ℚ`, with `ι = diffOpOfFun` and the order
filtration `Λ_i = D_X^i` (`diffOpOrderFiltration`), is a sheaf of rings of differential operators
(2.1.1-2.1.6).
Catches: axioms that `D_X` with its order filtration violates.
Catalogue: rt-def-sheaf-rings-differential-operators-2. -/
theorem exists_weylAlgebra : ∃ L : DiffOpRing ℚ ℚ[X] (diffOp ℚ ℚ[X]),
    L.ι = diffOpOfFun ℚ ℚ[X] ∧
      ∀ i, (L.F i : Set (diffOp ℚ ℚ[X])) = diffOpOrderFiltration ℚ ℚ[X] i :=
  ⟨weylAlgebra, rfl, fun _ => rfl⟩

/-- `ad_X^n` kills the operators of order `< n`. -/
theorem weylCommX_pow_eq_zero : ∀ (n : ℕ) {P : Module.End ℚ ℚ[X]}, P ∈ weylOrd n →
    (weylCommX ^ n) P = 0
  | 0, P, hP => by rw [pow_zero, Module.End.one_apply]; exact (Submodule.mem_bot _).1 hP
  | n + 1, P, hP => by
    rw [pow_succ, Module.End.mul_apply]
    exact weylCommX_pow_eq_zero n ((mem_diffOpOrderLT_succ _ _ _).1 hP X)

/-- `ad_X^k ∂^{k+r} = (k+r)!/r! ∂^r`. -/
theorem weylCommX_pow_D_pow : ∀ k r : ℕ,
    (weylCommX ^ k) (weylD ^ (k + r)) = C (((k + r).descFactorial k : ℕ) : ℚ) • weylD ^ r
  | 0, r => by rw [pow_zero, Module.End.one_apply, Nat.descFactorial_zero, Nat.cast_one, C_1,
      one_smul, zero_add]
  | k + 1, r => by
    rw [pow_succ, Module.End.mul_apply, show k + 1 + r = k + r + 1 by omega, weylCommX_D_pow,
      map_smul, weylCommX_pow_D_pow k r, smul_smul, ← C_mul, Nat.succ_descFactorial_succ]
    push_cast
    ring_nf

/-- The order-`n` leading coefficient `a_n` of `P = ∑ a_j ∂^j`, `(ad_X^n P)(1) / n!`. -/
def weylLc (n : ℕ) : Module.End ℚ ℚ[X] →ₗ[ℚ[X]] ℚ[X] where
  toFun P := C ((n.factorial : ℚ)⁻¹) * (weylCommX ^ n) P 1
  map_add' P Q := by rw [map_add, LinearMap.add_apply, mul_add]
  map_smul' c P := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
      mul_left_comm]

/-- `a_n = 0` on the operators of order `< n`. -/
theorem weylLc_eq_zero {n : ℕ} {P : Module.End ℚ ℚ[X]} (hP : P ∈ weylOrd n) : weylLc n P = 0 := by
  show C _ * (weylCommX ^ n) P 1 = 0
  rw [weylCommX_pow_eq_zero n hP, LinearMap.zero_apply, mul_zero]

/-- `a_n(c ∂^n) = c`. -/
theorem weylLc_smul_D_pow (n : ℕ) (c : ℚ[X]) : weylLc n (c • weylD ^ n) = c := by
  have h := weylCommX_pow_D_pow n 0
  rw [Nat.add_zero, pow_zero, Nat.descFactorial_self] at h
  show C _ * (weylCommX ^ n) (c • weylD ^ n) 1 = c
  rw [map_smul, h, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul,
    smul_eq_mul, mul_one, mul_left_comm, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, mul_one]

/-- An operator of order `≤ n` is `a_n ∂^n` plus one of order `< n`. -/
theorem weyl_sub_lc_mem (n : ℕ) {P : Module.End ℚ ℚ[X]} (hP : P ∈ weylOrd (n + 1)) :
    P - weylLc n P • weylD ^ n ∈ weylOrd n := by
  obtain ⟨a, rfl⟩ := weyl_exists_eq_sum n P hP
  have hlow : ∑ j ∈ Finset.range n, a j • weylD ^ j ∈ weylOrd n :=
    sum_mem fun j hj => Submodule.smul_mem _ _
      (weylOrd_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) (weylD_pow_mem j))
  rw [Finset.sum_range_succ, map_add, weylLc_eq_zero hlow, zero_add, weylLc_smul_D_pow,
    add_sub_cancel_right]
  exact hlow

/-- Order `< p` times order `< q` has order `< p + q - 1`. -/
theorem weyl_mul_mem_sub_one {p q : ℕ} {P Q : Module.End ℚ ℚ[X]} (hP : P ∈ weylOrd p)
    (hQ : Q ∈ weylOrd q) : P * Q ∈ weylOrd (p + q - 1) := by
  rcases p with _ | p
  · rw [(Submodule.mem_bot _).1 hP, zero_mul]; exact zero_mem _
  rcases q with _ | q
  · rw [(Submodule.mem_bot _).1 hQ, mul_zero]; exact zero_mem _
  rw [show p + 1 + (q + 1) - 1 = p + q + 1 by omega]
  exact weyl_mul_mem p q P Q hP hQ

/-- Leading coefficients multiply, `a_{m+n}(P Q) = a_m(P) a_n(Q)`. -/
theorem weylLc_mul {m n : ℕ} {P Q : Module.End ℚ ℚ[X]} (hP : P ∈ weylOrd (m + 1))
    (hQ : Q ∈ weylOrd (n + 1)) : weylLc (m + n) (P * Q) = weylLc m P * weylLc n Q := by
  set a := weylLc m P
  set b := weylLc n Q
  obtain ⟨A, hA⟩ : ∃ A : Module.End ℚ ℚ[X], A = a • 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Module.End ℚ ℚ[X], B = b • 1 := ⟨_, rfl⟩
  have hP' : P - A * weylD ^ m ∈ weylOrd m := by
    rw [hA, smul_one_mul]; exact weyl_sub_lc_mem m hP
  have hQ' : Q - B * weylD ^ n ∈ weylOrd n := by
    rw [hB, smul_one_mul]; exact weyl_sub_lc_mem n hQ
  have hcomm : A * (weylD ^ m * B - B * weylD ^ m) ∈ weylOrd m := by
    have := (mem_diffOpOrderLT_succ _ _ _).1 (weylD_pow_mem m) b
    rw [weyl_commutator_eq, weyl_lmul_eq, ← hB] at this
    rw [hA, smul_one_mul]; exact Submodule.smul_mem _ a this
  have hAD : A * weylD ^ m ∈ weylOrd (m + 1) := by
    rw [hA, smul_one_mul]; exact Submodule.smul_mem _ a (weylD_pow_mem m)
  have e : ∀ U V : Module.End ℚ ℚ[X], P * Q - A * B * (U * V) =
      A * (U * B - B * U) * V + A * U * (Q - B * V) + (P - A * U) * Q := by
    intro U V
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  have hmem : P * Q - A * B * (weylD ^ m * weylD ^ n) ∈ weylOrd (m + n) := by
    rw [e]
    refine add_mem (add_mem ?_ ?_) ?_
    · have := weyl_mul_mem_sub_one hcomm (weylD_pow_mem n)
      rwa [show m + (n + 1) - 1 = m + n by omega] at this
    · have := weyl_mul_mem_sub_one hAD hQ'
      rwa [show m + 1 + n - 1 = m + n by omega] at this
    · have := weyl_mul_mem_sub_one hP' hQ
      rwa [show m + (n + 1) - 1 = m + n by omega] at this
  have hAB : A * B * (weylD ^ m * weylD ^ n) = (a * b) • weylD ^ (m + n) := by
    rw [hA, hB, mul_assoc, smul_one_mul, smul_one_mul, smul_smul, pow_add]
  rw [← sub_add_cancel (P * Q) (A * B * (weylD ^ m * weylD ^ n)), map_add, weylLc_eq_zero hmem,
    zero_add, hAB, weylLc_smul_D_pow]

/-- `t = ι(1) ∈ Sym_{ℚ[X]}(ℚ[X])`, the symbol `ξ` of `∂`. -/
abbrev weylT : SymmetricAlgebra ℚ[X] ℚ[X] := SymmetricAlgebra.ι ℚ[X] ℚ[X] 1

/-- The principal symbol `σ_n(∑ a_j ∂^j) = a_n ξ^n` of `D_X` on `𝔸¹_ℚ`. -/
def weylSymbol (n : ℕ) : diffOpOrderFiltration ℚ ℚ[X] n →+ SymmetricAlgebra ℚ[X] ℚ[X] where
  toFun x := weylLc n x.1.1 • weylT ^ n
  map_zero' := by
    show weylLc n 0 • _ = 0
    rw [map_zero, zero_smul]
  map_add' x y := by
    show weylLc n (x.1.1 + y.1.1) • _ = _
    rw [map_add, add_smul]

/-- `σ_n(P) = a_n(P) ξ^n`. -/
theorem weylSymbol_apply (n : ℕ) (x : diffOpOrderFiltration ℚ ℚ[X] n) :
    weylSymbol n x = weylLc n x.1.1 • weylT ^ n := rfl

/-- The symbols of `D_X` on `𝔸¹_ℚ`: `Gr(D_X) = Sym_{ℚ[X]}(Θ) = ℚ[X][ξ]`, `Θ = ℚ[X] ∂`. -/
def weylAlmostPolynomial : AlmostPolynomial ℚ ℚ[X] (diffOp ℚ ℚ[X]) ℚ[X] where
  ι := diffOpOfFun ℚ ℚ[X]
  F := diffOpOrderFiltration ℚ ℚ[X]
  mono := fun _ _ h => weylAlgebra.mono h
  mul_mem := fun hx hy => weylAlgebra.mul_mem_F hx hy
  exhaustive := weylAlgebra.exhaustive
  mem_zero_iff := weylAlgebra.mem_F_zero_iff
  symbol := weylSymbol
  symbol_ι a := by
    rw [weylSymbol_apply]
    show weylLc 0 (diffOpOfFun ℚ ℚ[X] a : Module.End ℚ ℚ[X]) • weylT ^ 0 = _
    rw [coe_diffOpOfFun, show (a • 1 : Module.End ℚ ℚ[X]) = a • weylD ^ 0 by rw [pow_zero],
      weylLc_smul_D_pow, pow_zero, Algebra.algebraMap_eq_smul_one]
  symbol_mul {m n} x y := by
    rw [weylSymbol_apply, weylSymbol_apply, weylSymbol_apply]
    show weylLc (m + n) (x.1.1 * y.1.1) • weylT ^ (m + n) = _
    rw [weylLc_mul (P := x.1.1) (Q := y.1.1) x.2 y.2, smul_mul_smul_comm, pow_add]
  symbol_eq_zero_iff n x := by
    rw [weylSymbol_apply]
    rw [smul_ι_one_pow_eq_zero_iff]
    refine ⟨fun h => ?_, ?_⟩
    · have h' := weyl_sub_lc_mem n (P := x.1.1) x.2
      rw [h, zero_smul, sub_zero] at h'
      rcases n with _ | n
      · exact Or.inl (Subtype.ext ((Submodule.mem_bot _).1 h'))
      · exact Or.inr ⟨n, n.lt_succ_self, h'⟩
    · rintro (h | ⟨m, hm, hxm⟩)
      · rw [show x.1.1 = 0 from congrArg Subtype.val h, map_zero]
      · exact weylLc_eq_zero (weylOrd_mono (by omega : m + 1 ≤ n) hxm)
  mem_pow_iff n s := by
    rw [mem_range_ι_pow_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨⟨_, weyl_term_mem c (le_refl n)⟩, ?_⟩
      rw [weylSymbol_apply]
      show weylLc n ((diffOpOfFun ℚ ℚ[X] c * weylΔ ^ n : diffOp ℚ ℚ[X]) : Module.End ℚ ℚ[X]) •
        weylT ^ n = _
      rw [coe_diffOpOfFun_mul, coe_weylΔ_pow, weylLc_smul_D_pow]
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩

/-- `D_{X/S}` for `X = 𝔸¹_ℚ` over `S = Spec ℚ` is almost polynomial, with
`Gr_1 = Θ_X = ℚ[X] ∂` (`M = ℚ[X]`) and symbol `∑ a_j ∂^j ↦ a_n ξ^n`.
Catches: a notion that `D_X` on `𝔸¹` fails; `Gr_1 = 0` demanded.
Catalogue: rt-def-almost-polynomial-sheaf-rings-differential-operators. -/
theorem isAlmostPolynomial_weylAlgebra : weylAlgebra.IsAlmostPolynomial :=
  ⟨ℚ[X], inferInstance, inferInstance, inferInstance, inferInstance, weylAlmostPolynomial,
    rfl, fun _ => rfl⟩

/-- Test (`Λ = D_X` on `𝔸¹_ℚ`): `O_X = ℚ[X]` with `∂ = d/dX` is a `Λ`-module (an
`O_X`-coherent `D_X`-module).
Catches: a notion that excludes `O_X` with `d/dX` (flat connections are `Λ`-modules).
Catalogue: rt-def-lambda-module. -/
theorem isLambdaModule_weylAlgebra_polynomial : weylAlgebra.IsLambdaModule ℚ[X] :=
  ⟨{1}, (AddSubgroup.eq_top_iff' _).2 fun x => AddSubgroup.subset_closure
    ⟨x, 1, Finset.mem_singleton_self _, (mul_one x).symm⟩⟩

/-- Non-instance (`Λ = D_X` on `𝔸¹_ℚ`): `D_X` itself is a coherent `D_X`-module but not a
`Λ`-module, as it is not coherent over `O_X` (`∂^{N+1}` is not an `O_X`-combination of
operators of order `≤ N`).
Catches: coherent `D_X`-modules in place of `O_X`-coherent ones.
Catalogue: rt-def-lambda-module. -/
theorem not_isLambdaModule_weylAlgebra_diffOp : ¬ weylAlgebra.IsLambdaModule (diffOp ℚ ℚ[X]) := by
  classical
  rintro ⟨s, hs⟩
  choose f hf using weylAlgebra.exhaustive
  set N := s.sup f
  have hle : AddSubgroup.closure {z | ∃ (a : ℚ[X]) (y : diffOp ℚ ℚ[X]), y ∈ s ∧
      z = weylAlgebra.ι a • y} ≤ diffOpOrderFiltration ℚ ℚ[X] N := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, y, hy, rfl⟩
    have h := weylAlgebra.mul_mem_F ((weylAlgebra.mem_F_zero_iff _).2 ⟨a, rfl⟩)
      (weylAlgebra.mono (Finset.le_sup (f := f) hy) (hf y))
    rw [zero_add] at h
    exact h
  have h := hle (hs.ge (AddSubgroup.mem_top (weylΔ ^ (N + 1))))
  have h0 := weylLc_eq_zero (n := N + 1)
    (P := ((weylΔ ^ (N + 1) : diffOp ℚ ℚ[X]) : Module.End ℚ ℚ[X])) h
  rw [coe_weylΔ_pow, ← one_smul ℚ[X] (weylD ^ (N + 1)), weylLc_smul_D_pow] at h0
  exact one_ne_zero h0

end DiffOpRing

end Algebra

namespace Module

/-- `∂ ∈ D_{≤1}(O)`: `[∂, a] = a'`.
Catches: the scalar symbol forced to `0` (only `O_X`-linear operators).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem derivative_mem_atiyahAlgebra :
    (derivative : Module.End ℚ ℚ[X]) ∈ atiyahAlgebra ℚ ℚ[X] ℚ[X] := fun a =>
  ⟨derivative a, fun x => by rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, derivative_mul]; ring⟩

/-- Degenerate case `O_X ⊆ D_{≤1}(L)`: multiplication by `b` has commutators `0`.
Catches: `O_X ⊄ D_{≤1}(L)` (e.g. a nonzero symbol demanded).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem mulLeft_mem_atiyahAlgebra (b : ℚ[X]) :
    LinearMap.mulLeft ℚ b ∈ atiyahAlgebra ℚ ℚ[X] ℚ[X] := fun a =>
  ⟨0, fun x => by simp only [LinearMap.mulLeft_apply, smul_eq_mul, zero_mul]; ring⟩

/-- Non-instance: `∂²` has order `2`, not in `D_{≤1}(O)`: `[∂², X] = 2∂` is not a scalar.
Catches: order `≤ 2`, or all `k`-linear operators, in place of order `≤ 1`.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem derivative_comp_derivative_not_mem_atiyahAlgebra :
    (derivative ∘ₗ derivative : Module.End ℚ ℚ[X]) ∉ atiyahAlgebra ℚ ℚ[X] ℚ[X] := by
  intro h
  obtain ⟨c, hc⟩ := h X
  have := congrArg (fun p : ℚ[X] => p.coeff 0) (hc X)
  norm_num [derivative_mul, smul_eq_mul] at this

section Twist

variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup L] [Module A L]
  [Module k L] [IsScalarTower k A L]

/-- `O_X → D_{≤1}(L)`, `b ↦ b` acting on `L`. -/
def atiyahUnit : A →ₗ[A] atiyahAlgebra k A L :=
  LinearMap.toSpanSingleton A (atiyahAlgebra k A L)
    ⟨1, fun _ => ⟨0, fun x => by simp only [Module.End.one_apply, sub_self, zero_smul]⟩⟩

/-- The relation of the `c`-twisted Atiyah algebra, `(a, P) ~ 0` iff
`(a, P) = (c b, -b)`. -/
theorem mem_atiyahAlgebraTwist_rel_iff (c : k) (a : A) (P : atiyahAlgebra k A L) :
    (Submodule.Quotient.mk (a, P) : AtiyahAlgebraTwist k A L c) = 0 ↔
      ∃ b : A, c • b = a ∧ -atiyahUnit k A L b = P := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact exists_congr fun b => Prod.ext_iff

/-- Degenerate case `c = 1`: the `1`-twisted Atiyah algebra is `D_{≤1}(L)`, the class of
`(a, P)` going to `a + P`.
Catches: a twist that at `c = 1` is not `D_{≤1}(L)` (e.g. pushout along `b ↦ 0`).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_atiyahAlgebraTwist_one_equiv :
    ∃ e : AtiyahAlgebraTwist k A L 1 ≃ₗ[A] atiyahAlgebra k A L,
      ∀ a P, e (Submodule.Quotient.mk (a, P)) = atiyahUnit k A L a + P := by
  let φ := LinearMap.coprod (atiyahUnit k A L) LinearMap.id
  have hφ : Function.Surjective φ := fun P =>
    ⟨(0, P), show atiyahUnit k A L 0 + P = P by rw [map_zero, zero_add]⟩
  have hker : LinearMap.ker φ = LinearMap.range (LinearMap.prod ((1 : k) • LinearMap.id)
      (-atiyahUnit k A L)) := by
    ext ⟨a, P⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have h' : atiyahUnit k A L a + P = 0 := h
      exact ⟨a, Prod.ext (one_smul k a)
        (show -atiyahUnit k A L a = P from neg_eq_of_add_eq_zero_right h')⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
      show atiyahUnit k A L ((1 : k) • b) + -atiyahUnit k A L b = 0
      rw [one_smul, add_neg_cancel]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ),
    fun a P => rfl⟩

/-- Degenerate case `c = 0`: the `0`-twisted Atiyah algebra is split,
`O_X × D_{≤1}(L) / O_X` (for `L` invertible on `X` smooth, `O_X ⊕ Θ_X`, the Atiyah algebra of
the trivial bundle).
Catches: the twist ignored (pushout along `b ↦ b` for every `c`).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_atiyahAlgebraTwist_zero_equiv :
    ∃ e : AtiyahAlgebraTwist k A L 0 ≃ₗ[A]
        A × (atiyahAlgebra k A L ⧸ LinearMap.range (atiyahUnit k A L)),
      ∀ a P, e (Submodule.Quotient.mk (a, P)) = (a, Submodule.Quotient.mk P) := by
  let φ := LinearMap.prodMap (LinearMap.id : A →ₗ[A] A) (LinearMap.range (atiyahUnit k A L)).mkQ
  have hφ : Function.Surjective φ := fun ⟨a, Q⟩ => by
    obtain ⟨P, rfl⟩ := Submodule.mkQ_surjective _ Q
    exact ⟨(a, P), rfl⟩
  have hker : LinearMap.ker φ = LinearMap.range (LinearMap.prod ((0 : k) • LinearMap.id)
      (-atiyahUnit k A L)) := by
    ext ⟨a, P⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have ha : a = 0 := congrArg Prod.fst h
      obtain ⟨b, hb⟩ := LinearMap.mem_range.1
        ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd h))
      exact ⟨-b, Prod.ext (show (0 : k) • -b = a by rw [zero_smul, ha])
        (show -atiyahUnit k A L (-b) = P by rw [map_neg, neg_neg, hb]; rfl)⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
      exact Prod.ext (zero_smul k b)
        ((Submodule.Quotient.mk_eq_zero _).2 (neg_mem (LinearMap.mem_range_self _ b)))
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ),
    fun a P => rfl⟩

end Twist

/-- Non-integral twist `c = 1/2` on the trivial bundle of `𝔸¹_ℚ`: `O_X` embeds (the class of
`(1, 0)` is not `0`) and its unit is identified with twice the identity operator, `1 ↦ 2`.
Catches: the twist ignored or inverted (`b ↦ b` or `b ↦ c⁻¹ b`).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwist_half :
    (Submodule.Quotient.mk (1, 0) : AtiyahAlgebraTwist ℚ ℚ[X] ℚ[X] (1 / 2)) =
        Submodule.Quotient.mk (0, atiyahUnit ℚ ℚ[X] ℚ[X] 2) ∧
      (Submodule.Quotient.mk (1, 0) : AtiyahAlgebraTwist ℚ ℚ[X] ℚ[X] (1 / 2)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · refine (Submodule.Quotient.eq _).2 (LinearMap.mem_range.2 ⟨2, Prod.ext ?_ ?_⟩)
    · show (1 / 2 : ℚ) • (2 : ℚ[X]) = 1 - 0
      rw [sub_zero, Algebra.smul_def, ← map_ofNat C 2, algebraMap_eq, ← C_mul]
      norm_num
    · show -atiyahUnit ℚ ℚ[X] ℚ[X] 2 = 0 - atiyahUnit ℚ ℚ[X] ℚ[X] 2
      exact (zero_sub (atiyahUnit ℚ ℚ[X] ℚ[X] 2)).symm
  · obtain ⟨b, hb, hP⟩ := (mem_atiyahAlgebraTwist_rel_iff _ _ _ _ _ _).1 h
    have h0 := congrArg (fun P : atiyahAlgebra ℚ ℚ[X] ℚ[X] => (P : Module.End ℚ ℚ[X]) 1) hP
    simp only [atiyahUnit, LinearMap.toSpanSingleton_apply, NegMemClass.coe_neg,
      SetLike.val_smul, LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply,
      smul_eq_mul, mul_one, ZeroMemClass.coe_zero, LinearMap.zero_apply, neg_eq_zero] at h0
    rw [h0, smul_zero] at hb
    exact zero_ne_one hb

section Anchor

variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup L] [Module A L]
  [Module k L] [IsScalarTower k A L] [FaithfulSMul A L]

/-- The anchor's defining property, `[P, a] = σ_P(a)` acting on `L`. -/
theorem atiyahAlgebraAnchor_spec (P : atiyahAlgebra k A L) (a : A) (x : L) :
    (P : Module.End k L) (a • x) = a • (P : Module.End k L) x +
      atiyahAlgebraAnchor k A L P a • x :=
  sub_eq_iff_eq_add'.1 (Classical.choose_spec (P.2 a) x)

/-- The anchor is the unique scalar symbol. -/
theorem atiyahAlgebraAnchor_eq {P : atiyahAlgebra k A L} {a c : A}
    (h : ∀ x, (P : Module.End k L) (a • x) - a • (P : Module.End k L) x = c • x) :
    atiyahAlgebraAnchor k A L P a = c :=
  eq_of_smul_eq_smul fun x => by
    rw [← h x, atiyahAlgebraAnchor_spec, add_sub_cancel_left]

omit [FaithfulSMul A L] in
/-- `D_{≤1}(L)` is closed under the commutator. -/
theorem lie_mem_atiyahAlgebra {P Q : Module.End k L} (hP : P ∈ atiyahAlgebra k A L)
    (hQ : Q ∈ atiyahAlgebra k A L) : P * Q - Q * P ∈ atiyahAlgebra k A L := fun a => by
  obtain ⟨p, hp⟩ := hP a
  obtain ⟨q, hq⟩ := hQ a
  obtain ⟨p', hp'⟩ := hP q
  obtain ⟨q', hq'⟩ := hQ p
  refine ⟨p' - q', fun x => ?_⟩
  have eP := fun y => sub_eq_iff_eq_add'.1 (hp y)
  have eQ := fun y => sub_eq_iff_eq_add'.1 (hq y)
  have eP' := fun y => sub_eq_iff_eq_add'.1 (hp' y)
  have eQ' := fun y => sub_eq_iff_eq_add'.1 (hq' y)
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  rw [eQ x, eP x, map_add, map_add, eP (Q x), eP' x, eQ (P x), eQ' x]
  module

/-- The anchor is a Lie algebra map, `σ_{[P, Q]} = [σ_P, σ_Q]` (`D_{≤1}(L)` under the commutator to
the vector fields `Θ_X` under their bracket).
Catches: an anchor that is not a Lie map (of the wrong sign, `P ↦ -σ_P`, or rescaled).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraAnchor_lie (P Q : atiyahAlgebra k A L) (a : A) :
    atiyahAlgebraAnchor k A L ⟨_, lie_mem_atiyahAlgebra k A L P.2 Q.2⟩ a =
      atiyahAlgebraAnchor k A L P (atiyahAlgebraAnchor k A L Q a) -
        atiyahAlgebraAnchor k A L Q (atiyahAlgebraAnchor k A L P a) :=
  atiyahAlgebraAnchor_eq k A L fun x => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, atiyahAlgebraAnchor_spec, map_add]
    module

/-- The bracket on representatives. -/
theorem atiyahAlgebraTwistBracket_mk (c : k) (x y : A × atiyahAlgebra k A L) :
    atiyahAlgebraTwistBracket k A L c (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (atiyahAlgebraAnchor k A L x.2 y.1 - atiyahAlgebraAnchor k A L y.2 x.1,
        ⟨_, lie_mem_atiyahAlgebra k A L x.2.2 y.2.2⟩) :=
  rfl

/-- Degenerate case (the unit relation): in `D(L^{⊗c})` the class of `1 ∈ O_X` is the unit.
Catches: the relation `1_U = 1 ∈ O_X` dropped from `D(L^{⊗c})`.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem diffOpTwist_mk_one (c : k) :
    RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (Submodule.Quotient.mk ((1 : A), 0) :
      AtiyahAlgebraTwist k A L c)) = (1 : DiffOpTwist k A L c) := by
  refine (RingQuot.mkAlgHom_rel k ?_).trans (map_one _)
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Degenerate case `c = 0`: `D(L^{⊗0})` acts on `O_X` (not on `L`), the class of `(a, P)` acting
by `a + σ_P`: the twist by `0` is the trivial bundle, `D(L^{⊗0}) → D(O_X)`.
Catches: a bracket or Lie-algebroid relation of the wrong sign, under which `D(L^{⊗0})` does not act
on `O_X`.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_diffOpTwist_zero_algHom :
    ∃ ρ : DiffOpTwist k A L 0 →ₐ[k] Module.End k A, ∀ (a : A) (P : atiyahAlgebra k A L),
      ρ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (Submodule.Quotient.mk (a, P)))) =
        a • 1 + (atiyahAlgebraAnchor k A L P : A →ₗ[k] A) := by
  let δ : Derivation k A A →ₗ[A] Module.End k A :=
    { toFun := fun D => D
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φA : (A × atiyahAlgebra k A L) →ₗ[A] Module.End k A :=
    LinearMap.coprod (LinearMap.toSpanSingleton A _ 1) (δ ∘ₗ atiyahAlgebraAnchor k A L)
  let φ1 : AtiyahAlgebraTwist k A L 0 →ₗ[A] Module.End k A := Submodule.liftQ _ φA (by
    rintro _ ⟨b, rfl⟩
    refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
    have h1 (a : A) : atiyahAlgebraAnchor k A L
        ⟨1, fun _ => ⟨0, fun x => by simp only [Module.End.one_apply, sub_self, zero_smul]⟩⟩ a =
          0 :=
      atiyahAlgebraAnchor_eq k A L fun x => by simp
    simp [φA, δ, h1])
  let φ := φ1.restrictScalars k
  have hφ (x : A × atiyahAlgebra k A L) :
      φ (Submodule.Quotient.mk x) = x.1 • 1 + (atiyahAlgebraAnchor k A L x.2 : A →ₗ[k] A) := rfl
  refine ⟨RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k φ, fun x y h => ?_⟩, fun a P => ?_⟩
  · rcases h with ⟨u, v, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨f, u, rfl, rfl⟩
    · induction u using Submodule.Quotient.induction_on with | _ u => ?_
      induction v using Submodule.Quotient.induction_on with | _ v => ?_
      simp only [map_sub, map_mul, TensorAlgebra.lift_ι_apply, atiyahAlgebraTwistBracket_mk, hφ]
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, Derivation.coeFn_coe, atiyahAlgebraAnchor_lie,
        map_add, Derivation.leibniz, smul_eq_mul, sub_mul]
      ring
    · simp [hφ]
    · induction u using Submodule.Quotient.induction_on with | _ u => ?_
      rw [← Submodule.Quotient.mk_smul]
      simp only [map_mul, TensorAlgebra.lift_ι_apply, hφ]
      refine LinearMap.ext fun x => ?_
      simp [mul_smul, smul_eq_mul, mul_add]
  · simp [RingQuot.liftAlgHom_mkAlgHom_apply, hφ]

/-- `D_{≤1}(L^{⊗1}) → End_k(L)`, the class of `(a, P)` going to `a + P`. -/
def diffOpTwistOneLin : AtiyahAlgebraTwist k A L 1 →ₗ[k] Module.End k L :=
  (Submodule.liftQ _ (LinearMap.coprod (LinearMap.toSpanSingleton A _ 1)
    (atiyahAlgebra k A L).subtype) (by
      rintro _ ⟨b, rfl⟩
      refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
      simp only [one_smul, LinearMap.prod_apply, LinearMap.id_coe, LinearMap.coe_neg,
        Function.prod_apply, id_eq, Pi.neg_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.coprod_apply, Submodule.subtype_apply, NegMemClass.coe_neg, SetLike.val_smul,
        add_neg_cancel, LinearMap.zero_apply])).restrictScalars k

omit [FaithfulSMul A L] in
/-- `diffOpTwistOneLin` on representatives. -/
theorem diffOpTwistOneLin_mk (x : A × atiyahAlgebra k A L) :
    diffOpTwistOneLin k A L (Submodule.Quotient.mk x) = x.1 • 1 + x.2 :=
  rfl

/-- `diffOpTwistOneLin` sends the bracket to the commutator. -/
theorem diffOpTwistOneLin_bracket (u v : AtiyahAlgebraTwist k A L 1) :
    diffOpTwistOneLin k A L u * diffOpTwistOneLin k A L v -
        diffOpTwistOneLin k A L v * diffOpTwistOneLin k A L u =
      diffOpTwistOneLin k A L (atiyahAlgebraTwistBracket k A L 1 u v) := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  rw [atiyahAlgebraTwistBracket_mk, diffOpTwistOneLin_mk, diffOpTwistOneLin_mk,
    diffOpTwistOneLin_mk]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_add, atiyahAlgebraAnchor_spec, sub_smul]
  module

omit [FaithfulSMul A L] in
/-- `diffOpTwistOneLin` sends the Lie algebroid relation `f · ξ = f ξ` to an equation. -/
theorem diffOpTwistOneLin_smul (f : A) (u : AtiyahAlgebraTwist k A L 1) :
    diffOpTwistOneLin k A L (Submodule.Quotient.mk (f, 0)) * diffOpTwistOneLin k A L u =
      diffOpTwistOneLin k A L (f • u) := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  rw [← Submodule.Quotient.mk_smul, diffOpTwistOneLin_mk, diffOpTwistOneLin_mk,
    diffOpTwistOneLin_mk]
  refine LinearMap.ext fun x => ?_
  simp only [ZeroMemClass.coe_zero, add_zero, smul_one_mul, smul_add, LinearMap.add_apply,
    LinearMap.smul_apply, End.one_apply, Prod.smul_fst, smul_eq_mul, mul_smul, Prod.smul_snd,
    SetLike.val_smul]

/-- The `k`-algebra map `D(L^{⊗1}) → End_k(L)` lifting `diffOpTwistOneLin`. -/
def diffOpTwistOneAlgHom : DiffOpTwist k A L 1 →ₐ[k] Module.End k L :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (diffOpTwistOneLin k A L), fun x y h => by
    rcases h with ⟨u, v, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨f, u, rfl, rfl⟩
    · rw [map_sub, map_mul, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
        TensorAlgebra.lift_ι_apply]
      exact diffOpTwistOneLin_bracket k A L u v
    · rw [TensorAlgebra.lift_ι_apply, map_one, diffOpTwistOneLin_mk]
      simp only [one_smul, ZeroMemClass.coe_zero, add_zero]
    · rw [map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
        TensorAlgebra.lift_ι_apply]
      exact diffOpTwistOneLin_smul k A L f u⟩

/-- `a + P` is a differential operator on `L` (of order `≤ 1`) for `P ∈ D_{≤1}(L)`. -/
theorem smul_one_add_mem_diffOp (a : A) (P : atiyahAlgebra k A L) :
    a • 1 + (P : Module.End k L) ∈ Module.diffOp k A L := by
  refine ⟨2, fun b => ?_⟩
  have h : (a • 1 + (P : Module.End k L)) * DistribSMul.toLinearMap k L b -
      DistribSMul.toLinearMap k L b * (a • 1 + (P : Module.End k L)) =
        atiyahAlgebraAnchor k A L P b • 1 := LinearMap.ext fun x => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, DistribSMul.toLinearMap_apply, map_add,
      atiyahAlgebraAnchor_spec]
    module
  rw [h]
  refine fun b' => (Submodule.mem_bot k).2 (LinearMap.ext fun x => ?_)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, DistribSMul.toLinearMap_apply, LinearMap.zero_apply, smul_comm b']
  exact sub_self _

/-- `diffOpTwistOneAlgHom` on the generators. -/
theorem diffOpTwistOneAlgHom_ι (u : AtiyahAlgebraTwist k A L 1) :
    diffOpTwistOneAlgHom k A L (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k u)) =
      diffOpTwistOneLin k A L u :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (TensorAlgebra.lift_ι_apply _ u)

/-- `diffOpTwistOneAlgHom` lands in `D(L) = Module.diffOp k A L`. -/
theorem diffOpTwistOneAlgHom_mem (x : DiffOpTwist k A L 1) :
    diffOpTwistOneAlgHom k A L x ∈ Module.diffOp k A L := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  have h : Algebra.adjoin k (Set.range (TensorAlgebra.ι k)) ≤
      (Module.diffOp k A L).comap ((diffOpTwistOneAlgHom k A L).comp (RingQuot.mkAlgHom k _)) :=
    Algebra.adjoin_le fun _ ⟨u, hu⟩ => by
      subst hu
      show diffOpTwistOneAlgHom k A L (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k u)) ∈
        Module.diffOp k A L
      rw [diffOpTwistOneAlgHom_ι]
      induction u using Submodule.Quotient.induction_on with | _ u => ?_
      exact smul_one_add_mem_diffOp k A L u.1 u.2
  rw [TensorAlgebra.adjoin_range_ι] at h
  exact h Algebra.mem_top

/-- Degenerate case `c = 1`: `D(L^{⊗1})` acts on `L`, the class of `(a, P)` acting by `a + P`, and
lands in `D(L) = Module.diffOp k A L`.
Catches: a bracket on `D_{≤1}(L^{⊗1})` that is not the commutator of operators on `L` (e.g. the
zero bracket); an `f · ξ = f ξ` or unit relation not satisfied by `L`.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_diffOpTwist_one_algHom :
    ∃ ρ : DiffOpTwist k A L 1 →ₐ[k] Module.End k L, (∀ (a : A) (P : atiyahAlgebra k A L),
      ρ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (Submodule.Quotient.mk (a, P)))) =
        a • 1 + (P : Module.End k L)) ∧ ∀ x, ρ x ∈ Module.diffOp k A L :=
  ⟨diffOpTwistOneAlgHom k A L, fun _ _ => diffOpTwistOneAlgHom_ι k A L _,
    diffOpTwistOneAlgHom_mem k A L⟩

/-- Degenerate case `c = 1`: through the identification `D_{≤1}(L^{⊗1}) ≅ D_{≤1}(L)` of
`exists_atiyahAlgebraTwist_one_equiv`, the bracket is the commutator `P Q - Q P`.
Catches: a bracket that at `c = 1` is not the commutator (such as the zero bracket, or the anchor terms dropped); anchor terms of the wrong sign.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem exists_atiyahAlgebraTwist_one_equiv_bracket :
    ∃ e : AtiyahAlgebraTwist k A L 1 ≃ₗ[A] atiyahAlgebra k A L,
      (∀ a P, e (Submodule.Quotient.mk (a, P)) = atiyahUnit k A L a + P) ∧
        ∀ u v, (e (atiyahAlgebraTwistBracket k A L 1 u v) : Module.End k L) =
          (e u : Module.End k L) * e v - e v * e u := by
  obtain ⟨e, he⟩ := exists_atiyahAlgebraTwist_one_equiv k A L
  refine ⟨e, he, fun u v => ?_⟩
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  rw [atiyahAlgebraTwistBracket_mk, he, he, he]
  refine LinearMap.ext fun x => ?_
  simp only [atiyahUnit, LinearMap.toSpanSingleton_apply, sub_smul, Submodule.coe_add,
    AddSubgroupClass.coe_sub, SetLike.val_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, End.one_apply, End.mul_apply, map_add,
    atiyahAlgebraAnchor_spec]
  module

end Anchor

/-- On `𝔸¹_ℚ`: the anchor of `∂ ∈ D_{≤1}(O)` is the vector field `∂`.
Catches: an anchor that is not `P ↦ [P, -]` (zero, or of the wrong sign).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraAnchor_derivative (a : ℚ[X]) :
    atiyahAlgebraAnchor ℚ ℚ[X] ℚ[X] ⟨derivative, derivative_mem_atiyahAlgebra⟩ a = derivative a :=
  eq_of_smul_eq_smul fun x : ℚ[X] => by
    have h : derivative (a * x) - a * derivative x =
        atiyahAlgebraAnchor ℚ ℚ[X] ℚ[X] ⟨derivative, derivative_mem_atiyahAlgebra⟩ a • x :=
      Classical.choose_spec (derivative_mem_atiyahAlgebra a) x
    rw [← h, smul_eq_mul, derivative_mul]
    ring

/-- On `𝔸¹_ℚ`, for any twist `c`: `[∂, X] = 1` in `D_{≤1}(L^{⊗c})`.
Catches: a zero bracket, or the anchor terms of the wrong sign (`[∂, X] = -1`).
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistBracket_derivative_X (c : ℚ) :
    atiyahAlgebraTwistBracket ℚ ℚ[X] ℚ[X] c
        (Submodule.Quotient.mk (0, ⟨derivative, derivative_mem_atiyahAlgebra⟩))
        (Submodule.Quotient.mk (X, 0)) =
      Submodule.Quotient.mk (1, 0) := by
  have hmk (x y : ℚ[X] × atiyahAlgebra ℚ ℚ[X] ℚ[X]) : atiyahAlgebraTwistBracket ℚ ℚ[X] ℚ[X] c
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk (atiyahAlgebraAnchor ℚ ℚ[X] ℚ[X] x.2 y.1 -
          atiyahAlgebraAnchor ℚ ℚ[X] ℚ[X] y.2 x.1,
          ⟨_, lie_mem_atiyahAlgebra ℚ ℚ[X] ℚ[X] x.2.2 y.2.2⟩) := rfl
  rw [hmk]
  congr 1
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [atiyahAlgebraAnchor_derivative]
  · simp

/-- Example on `𝔸¹_ℚ` at the non-integral twist `c = 1/2`: the anchor of the class of `(0, ∂)` in
`D_{≤1}(L^{⊗1/2})` sends `X` to `+1`.
Catches: no anchor on the twist, the zero anchor, or the anchor of the wrong sign.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistAnchor_half_derivative :
    ∀ h : (derivative : Module.End ℚ ℚ[X]) ∈ atiyahAlgebra ℚ ℚ[X] ℚ[X],
      atiyahAlgebraTwistAnchor ℚ ℚ[X] ℚ[X] (1 / 2)
        (Submodule.Quotient.mk (0, ⟨derivative, h⟩)) X = 1 := fun _ =>
  (atiyahAlgebraAnchor_derivative X).trans derivative_X

section TwistAnchor

variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup L] [Module A L]
  [Module k L] [IsScalarTower k A L] [FaithfulSMul A L]

/-- The twisted anchor on representatives, the class of `(a, P)` going to `σ_P`; on the
classes of `(0, P)` it is the untwisted `atiyahAlgebraAnchor`. -/
theorem atiyahAlgebraTwistAnchor_mk (c : k) (a : A) (P : atiyahAlgebra k A L) :
    atiyahAlgebraTwistAnchor k A L c (Submodule.Quotient.mk (a, P)) =
      atiyahAlgebraAnchor k A L P :=
  rfl

/-- Degenerate case: the twisted anchor kills `O_X` (the classes of `(a, 0)`), as the extension
`0 → O_X → D_{≤1}(L^{⊗c}) → Θ_X → 0` asks.
Catches: a twisted anchor that counts the `O_X`-part of a representative.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistAnchor_unit (c : k) (a : A) :
    atiyahAlgebraTwistAnchor k A L c (Submodule.Quotient.mk (a, 0)) = 0 :=
  (atiyahAlgebraTwistAnchor_mk k A L c a 0).trans (map_zero _)

/-- The twisted anchor is a Lie algebra map: `σ_{[ξ, η]} = [σ_ξ, σ_η]` for the bracket
`atiyahAlgebraTwistBracket` of `D_{≤1}(L^{⊗c})`, any `c`.
Catches: a twisted anchor of the wrong sign (`ξ ↦ -σ_ξ`), or rescaled.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
theorem atiyahAlgebraTwistAnchor_bracket (c : k) (u v : AtiyahAlgebraTwist k A L c) (a : A) :
    atiyahAlgebraTwistAnchor k A L c (atiyahAlgebraTwistBracket k A L c u v) a =
      atiyahAlgebraTwistAnchor k A L c u (atiyahAlgebraTwistAnchor k A L c v a) -
        atiyahAlgebraTwistAnchor k A L c v (atiyahAlgebraTwistAnchor k A L c u a) := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  rw [atiyahAlgebraTwistBracket_mk, atiyahAlgebraTwistAnchor_mk, atiyahAlgebraTwistAnchor_mk,
    atiyahAlgebraTwistAnchor_mk]
  exact atiyahAlgebraAnchor_lie k A L u.2 v.2 a

end TwistAnchor

end Module

namespace AlgebraicGeometry.IndAffine

/-- `∂` followed by the projection `ℚ[X] → ℚ[X]/J`. -/
abbrev quotDerivative (J : Ideal ℚ[X]) : ℚ[X] →ₗ[ℚ] ℚ[X] ⧸ J :=
  (Ideal.Quotient.mkₐ ℚ J).toLinearMap ∘ₗ derivative

/-- `∂ mod J` has order `≤ 1` along `ℚ[X] → ℚ[X]/J`. -/
theorem quotDerivative_mem_diffOpOrderLT (J : Ideal ℚ[X]) :
    quotDerivative J ∈ Algebra.diffOpOrderLT (Ideal.Quotient.mkₐ ℚ J) 2 :=
  (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => (Algebra.mem_diffOpOrderLT_succ _ _ _).2
    fun c => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        LinearMap.zero_apply, derivative_mul, map_add, map_mul]
      ring

/-- Test (scheme case `X = 𝔸¹`, `J = ⊥`): `∂` has order `≤ 1` in `(D_X)_X`.
Catches: an order index shifted down in `diffOpOrderLE` (`∂` of order `≤ 0`).
Catalogue: rt-con-ring-differential-operators. -/
theorem quotDerivative_mem_diffOpOrderLE_one :
    quotDerivative ⊥ ∈ diffOpOrderLE ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) () 1 :=
  Submodule.mem_inf.2 ⟨quotDerivative_mem_diffOpOrderLT ⊥, Submodule.mem_iSup_of_mem ()
    fun a ha => by rw [(Submodule.mem_bot _).1 ha, map_zero]⟩

/-- Test (scheme case): `∂` is a section of `D_X` on `X = 𝔸¹`.
Catches: `(D_X)_X` missing the vector fields of a scheme.
Catalogue: rt-con-ring-differential-operators. -/
theorem quotDerivative_mem_diffOp :
    quotDerivative ⊥ ∈ diffOp ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) () :=
  Submodule.mem_iSup_of_mem 1 quotDerivative_mem_diffOpOrderLE_one

/-- Test (scheme case): the second-order `∂²` is a section of `D_X` on `X = 𝔸¹`.
Catches: `(D_X)_{Y_i}` truncated to first order (no union over the order filtration).
Catalogue: rt-con-ring-differential-operators. -/
theorem quotDerivative_sq_mem_diffOp :
    (Ideal.Quotient.mkₐ ℚ (⊥ : Ideal ℚ[X])).toLinearMap ∘ₗ derivative ∘ₗ derivative ∈
      diffOp ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) () := by
  refine Submodule.mem_iSup_of_mem 2 (Submodule.mem_inf.2 ⟨?_, Submodule.mem_iSup_of_mem ()
    fun a ha => by rw [(Submodule.mem_bot _).1 ha, map_zero]⟩)
  refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => (Algebra.mem_diffOpOrderLT_succ _ _ _).2
    fun c => (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun d => ?_
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext fun x => ?_
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    LinearMap.zero_apply, derivative_mul, map_add, map_mul]
  ring

/-- Non-instance: on the reduced two-point ind-scheme `X = {0, 1}` (`J = (X(X-1))`), `∂ mod J`
is a differential operator `ℚ[X] → ℚ[X]/J` but kills no `J_j`, so it is not in `(D_X)_X`.
Catches: the condition that the operator kill some `J_j` dropped (no colimit over `Y' ⊇ Y`).
Catalogue: rt-con-ring-differential-operators. -/
theorem quotDerivative_not_mem_diffOp_twoPoints :
    quotDerivative (Ideal.span {X * (X - 1)}) ∉
      diffOp ℚ (fun _ : Unit => Ideal.span {(X * (X - 1) : ℚ[X])}) () := by
  intro h
  have hV := (iSup_le fun n => inf_le_right :
    diffOp ℚ (fun _ : Unit => Ideal.span {(X * (X - 1) : ℚ[X])}) () ≤ _) h
  rw [ciSup_unique] at hV
  have h0 := hV (X * (X - 1)) (Ideal.mem_span_singleton_self _)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨g, hg⟩ := h0
  have := congrArg (eval 0) hg
  simp [derivative_mul] at this

/-- Along `R → R/⊥`, `mk ∘ P` has order `< n` iff `P` does. -/
theorem mkBot_comp_mem_diffOpOrderLT_iff {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] :
    ∀ (n : ℕ) (P : Module.End k R), (Ideal.Quotient.mkₐ k (⊥ : Ideal R)).toLinearMap ∘ₗ P ∈
      Algebra.diffOpOrderLT (Ideal.Quotient.mkₐ k (⊥ : Ideal R)) n ↔
        P ∈ Algebra.diffOpOrderLT (AlgHom.id k R) n
  | 0, P => by
    simp only [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine ⟨fun h => LinearMap.ext fun x => ?_, fun h => by rw [h, LinearMap.comp_zero]⟩
    have := LinearMap.congr_fun h x
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  | n + 1, P => by
    simp only [Algebra.mem_diffOpOrderLT_succ]
    refine forall_congr' fun b => ?_
    rw [← mkBot_comp_mem_diffOpOrderLT_iff n]
    have : Algebra.diffOpCommutator (Ideal.Quotient.mkₐ k (⊥ : Ideal R))
        ((Ideal.Quotient.mkₐ k (⊥ : Ideal R)).toLinearMap ∘ₗ P) b =
          (Ideal.Quotient.mkₐ k (⊥ : Ideal R)).toLinearMap ∘ₗ
            Algebra.diffOpCommutator (AlgHom.id k R) P b :=
      LinearMap.ext fun x => by simp [Algebra.diffOpCommutator, map_mul]
    rw [this]

/-- Test (scheme case, `J = ⊥`): an operator `P ∈ D_X` lies in `D_X^n` iff `mk ∘ P` lies in the
order-`n` piece of `(D_X)_X` of the ind-affine presentation, i.e. `IndAffine.diffOpOrderLE`
recovers `Algebra.diffOp` with its order filtration.
Catches: an ind-affine order filtration not recovering the scheme's (the case `J = ⊥`).
Catalogue: rt-con-ring-differential-operators. -/
theorem mem_diffOpOrderFiltration_iff_mem_diffOpOrderLE_bot {k R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] (n : ℕ) (P : Algebra.diffOp k R) :
    P ∈ Algebra.diffOpOrderFiltration k R n ↔
      (Ideal.Quotient.mkₐ k (⊥ : Ideal R)).toLinearMap ∘ₗ (P : Module.End k R) ∈
        diffOpOrderLE k (fun _ : Unit => (⊥ : Ideal R)) () n := by
  refine ⟨fun h => Submodule.mem_inf.2 ⟨(mkBot_comp_mem_diffOpOrderLT_iff (n + 1) _).2 h,
    Submodule.mem_iSup_of_mem () fun a ha => ?_⟩,
      fun h => (mkBot_comp_mem_diffOpOrderLT_iff (n + 1) _).1 (Submodule.mem_inf.1 h).1⟩
  rw [(Submodule.mem_bot _).1 ha, map_zero]

/-- Test (scheme case, `J = ⊥`): the ring of differential operators of the ind-affine
presentation is `Γ(X, D_X) = Algebra.diffOp k R`.
Catches: a continuity condition that excludes operators of a scheme (at `J = ⊥`).
Catalogue: rt-con-ring-differential-operators. -/
theorem globalDiffOp_bot {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] :
    globalDiffOp k (fun _ : Unit => (⊥ : Ideal R)) = Algebra.diffOp k R :=
  Subalgebra.ext fun P => ⟨fun h => h.1, fun h => ⟨h, fun _ => ⟨{()}, fun a ha => by
    simp only [Submodule.mem_iInf, Ideal.mem_bot] at ha
    rw [ha () (Finset.mem_singleton_self _), map_zero]; exact zero_mem _⟩⟩⟩

/-- Non-instance: on the reduced two-point ind-scheme `X = {0, 1}` (`J = (X(X-1))`), `∂` is a
differential operator on `ℚ[X]` but does not preserve `J`, so it is not in the ring of
differential operators on `X`.
Catches: the continuity condition on `globalDiffOp` dropped.
Catalogue: rt-con-ring-differential-operators. -/
theorem derivative_not_mem_globalDiffOp_twoPoints :
    (derivative : Module.End ℚ ℚ[X]) ∉
      globalDiffOp ℚ (fun _ : Unit => Ideal.span {(X * (X - 1) : ℚ[X])}) := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs⟩ := h ()
  have h0 := hs (X * (X - 1)) (by
    simp only [Submodule.mem_iInf]; exact fun _ _ => Ideal.mem_span_singleton_self _)
  rw [Ideal.mem_span_singleton] at h0
  obtain ⟨g, hg⟩ := h0
  have := congrArg (eval 0) hg
  simp [derivative_mul] at this

/-- `∂` as an element of the ring of differential operators on `X = 𝔸¹` (`J = ⊥`). -/
def derivativeGlobal : globalDiffOp ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) :=
  ⟨derivative, by
    rw [globalDiffOp_bot]
    exact Algebra.DiffOpRing.weylOrd_le_diffOp 2 Algebra.DiffOpRing.weylD_mem⟩

/-- The ideal `globalDiffOpKer k J` divided out is exactly the operators vanishing on `X`,
`P(R) ⊆ ⨅ j, J_j`: by continuity these already form a two-sided ideal of `globalDiffOp k J`.
Catches: the kernel not the operators vanishing on `X` (`⊥`, or a larger span).
Catalogue: rt-con-ring-differential-operators. -/
theorem mem_globalDiffOpKer_iff {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (J : ι → Ideal R) (P : globalDiffOp k J) :
    P ∈ globalDiffOpKer k J ↔ ∀ a, (P : Module.End k R) a ∈ ⨅ j, J j := by
  refine ⟨fun h => ?_, fun h => TwoSidedIdeal.subset_span h⟩
  let I : TwoSidedIdeal (globalDiffOp k J) :=
    .mk' {P | ∀ a, (P : Module.End k R) a ∈ ⨅ j, J j} (fun _ => zero_mem _)
      (fun hP hQ a => add_mem (hP a) (hQ a)) (fun hP a => neg_mem (hP a))
      (fun {c _} hP a => by
        simp only [Submodule.mem_iInf] at hP ⊢
        intro i
        obtain ⟨s, hs⟩ := c.2.2 i
        exact hs _ (by simp only [Submodule.mem_iInf]; exact fun j _ => hP a j))
      (fun {_ Q} hP a => hP (Q.1 a))
  have hI : globalDiffOpKer k J ≤ I := TwoSidedIdeal.span_le.2 fun Q hQ => by
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']; exact hQ
  have := hI h
  rwa [TwoSidedIdeal.mem_mk'] at this

/-- Two operators in `globalDiffOp k J` have the same class in the ring of
differential operators on `X` iff their difference maps `R` into `⨅ j, J_j`. -/
theorem mk'_eq_mk'_iff {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R] (J : ι → Ideal R)
    (P Q : globalDiffOp k J) : (globalDiffOpKer k J).ringCon.mk' P =
      (globalDiffOpKer k J).ringCon.mk' Q ↔ ∀ a, ((P - Q : globalDiffOp k J) : Module.End k R) a ∈
        ⨅ j, J j :=
  (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff _ _ _).trans (mem_globalDiffOpKer_iff J _))

/-- Degenerate case (the empty ind-scheme, no `J_j` at all): the ring of differential operators
on `X = ∅` is `0`, although every differential operator on `ℚ[X]` is continuous for the empty
presentation.
Catches: nothing divided out, so `D_∅ = D(ℚ[X]) ≠ 0`.
Catalogue: rt-con-ring-differential-operators. -/
theorem subsingleton_globalDiffOp_empty :
    Subsingleton (globalDiffOpKer ℚ (Empty.elim : Empty → Ideal ℚ[X])).ringCon.Quotient :=
  ⟨fun x y => by
    obtain ⟨P, rfl⟩ :=
      (globalDiffOpKer ℚ (Empty.elim : Empty → Ideal ℚ[X])).ringCon.mk'_surjective x
    obtain ⟨Q, rfl⟩ :=
      (globalDiffOpKer ℚ (Empty.elim : Empty → Ideal ℚ[X])).ringCon.mk'_surjective y
    exact (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2
      (TwoSidedIdeal.subset_span fun a => (Submodule.mem_iInf _).2 fun j => j.elim))⟩

/-- Degenerate case (the empty ind-scheme `X = Spec(ℚ[X]/⊤)`, `J = ⊤`): the ring of differential
operators on `X = ∅` is `0`.
Catches: nothing divided out, so `D_∅ ≠ 0` for `J = ⊤`.
Catalogue: rt-con-ring-differential-operators. -/
theorem subsingleton_globalDiffOp_top :
    Subsingleton (globalDiffOpKer ℚ (fun _ : Unit => (⊤ : Ideal ℚ[X]))).ringCon.Quotient :=
  ⟨fun x y => by
    obtain ⟨P, rfl⟩ :=
      (globalDiffOpKer ℚ (fun _ : Unit => (⊤ : Ideal ℚ[X]))).ringCon.mk'_surjective x
    obtain ⟨Q, rfl⟩ :=
      (globalDiffOpKer ℚ (fun _ : Unit => (⊤ : Ideal ℚ[X]))).ringCon.mk'_surjective y
    exact (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2
      (TwoSidedIdeal.subset_span fun a => (Submodule.mem_iInf _).2 fun _ => Submodule.mem_top))⟩

/-- On `X = 𝔸¹` (`J = ⊥`), `∂` has order `≤ 1` in the ring of differential operators.
Catches: the filtration shifted (`∂` not of order `≤ 1`).
Catalogue: rt-con-ring-differential-operators. -/
theorem exists_derivative_mem_globalDiffOpOrderFiltration_one :
    (globalDiffOpKer ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X]))).ringCon.mk' derivativeGlobal ∈
      globalDiffOpOrderFiltration ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) 1 :=
  ⟨derivativeGlobal, Algebra.DiffOpRing.weylD_mem, rfl⟩

/-- Non-instance: on `X = 𝔸¹` (`J = ⊥`), `∂` does not have order `0`, not even modulo the
operators vanishing on `X`.
Catches: the filtration shifted up (`∂` of order `≤ 0`).
Catalogue: rt-con-ring-differential-operators. -/
theorem derivative_not_mem_globalDiffOpOrderFiltration_zero :
    (globalDiffOpKer ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X]))).ringCon.mk' derivativeGlobal ∉
      globalDiffOpOrderFiltration ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) 0 := by
  rintro ⟨P, hP, hPd⟩
  have hPQ : P = derivativeGlobal := by
    have h := (mk'_eq_mk'_iff _ P derivativeGlobal).1 hPd
    simp only [ciInf_const, Ideal.mem_bot] at h
    exact sub_eq_zero.1 (Subtype.ext (LinearMap.ext h))
  exact Algebra.derivative_not_mem_diffOpOrderFiltration_zero ⟨P.1, P.2.1⟩ hP (by rw [hPQ]; rfl)

/-- On `X = 𝔸¹` (`J = ⊥`), `∂²` has order `≤ 2` in the ring of differential operators, by the
ring filtration (`IsRingFiltration`) from `∂` of order `≤ 1`.
Catches: pieces that are not multiplicative (`D^1 D^1 ⊄ D^2`).
Catalogue: rt-con-ring-differential-operators. -/
theorem derivativeGlobal_sq_mem_globalDiffOpOrderFiltration_two :
    (globalDiffOpKer ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X]))).ringCon.mk'
        (derivativeGlobal * derivativeGlobal) ∈
      globalDiffOpOrderFiltration ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X])) 2 := by
  have h := SetLike.mul_mem_graded exists_derivative_mem_globalDiffOpOrderFiltration_one
    exists_derivative_mem_globalDiffOpOrderFiltration_one
  rwa [← map_mul] at h

/-- `gr D_X` of the ring of differential operators on `X = 𝔸¹` (`J = ⊥`), formed through the
`IsRingFiltration` instance: the symbol of `∂²` is the square of the symbol of `∂`,
`σ₂(∂²) = σ₁(∂)²`.
Catches: a ring filtration whose `gr` is not multiplicative in the order.
Catalogue: rt-con-ring-differential-operators. -/
theorem symbol_derivativeGlobal_mul_self :
    FilteredRing.symbol (globalDiffOpOrderFiltration ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X]))) 1
        ⟨_, exists_derivative_mem_globalDiffOpOrderFiltration_one⟩ *
      FilteredRing.symbol (globalDiffOpOrderFiltration ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X]))) 1
        ⟨_, exists_derivative_mem_globalDiffOpOrderFiltration_one⟩ =
      FilteredRing.symbol (globalDiffOpOrderFiltration ℚ (fun _ : Unit => (⊥ : Ideal ℚ[X]))) 2
        ⟨_, derivativeGlobal_sq_mem_globalDiffOpOrderFiltration_two⟩ := by
  refine (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ?_))
  refine (monomial_mul_monomial 1 1 _ _).trans ?_
  rw [← map_mul]

/-- Test (scheme case, `J = ⊥`): `Γ(X, D_X) = Algebra.diffOp k R`, the map from the continuous
operators being bijective.
Catches: a map `P ↦ (mk_i ∘ P)_i` that forgets `P` (zero, not injective), or a `Γ(X, D_X)` larger
than `D_X` for a scheme.
Catalogue: rt-con-ring-differential-operators. -/
theorem globalDiffOpToGlobalSections_bot_bijective {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] : Function.Bijective (globalDiffOpToGlobalSections k
      (fun _ : Unit => (⊥ : Ideal R)) fun _ _ => ⟨(), le_rfl, le_rfl⟩) := by
  let e := (AlgEquiv.quotientBot k R).toLinearMap
  refine ⟨fun P Q h => Subtype.ext (LinearMap.ext fun x => ?_), fun F => ?_⟩
  · have := LinearMap.congr_fun (congrFun (congrArg Subtype.val h) ()) x
    simpa [globalDiffOpToGlobalSections, Ideal.Quotient.eq, sub_eq_zero] using this
  · have hF : e ∘ₗ F.1 () ∈ Algebra.diffOp k R := by
      refine Submodule.iSup_induction (motive := fun Q => e ∘ₗ Q ∈ Algebra.diffOp k R) _
        (F.2.1 ()) (fun n Q hQ => ?_) (by simp) (fun _ _ h₁ h₂ => by
          rw [LinearMap.comp_add]; exact add_mem h₁ h₂)
      have h := (Submodule.mem_inf.1 hQ).1
      have hQe : Q = (Ideal.Quotient.mkₐ k (⊥ : Ideal R)).toLinearMap ∘ₗ (e ∘ₗ Q) :=
        LinearMap.ext fun x => ((AlgEquiv.quotientBot k R).symm_apply_apply (Q x)).symm
      rw [hQe] at h
      exact Submodule.mem_iSup_of_mem (n + 1) ((mkBot_comp_mem_diffOpOrderLT_iff _ _).1 h)
    refine ⟨⟨e ∘ₗ F.1 (), by rw [globalDiffOp_bot]; exact hF⟩, Subtype.ext (funext fun u => ?_)⟩
    cases u
    exact LinearMap.ext fun x => (AlgEquiv.quotientBot k R).symm_apply_apply (F.1 () x)

/-- Degenerate case (the empty ind-scheme, no `J_j` at all): `Γ(X, D_X) = 0`.
Catches: `Γ(∅, D) ≠ 0` (a limit over a nonempty index, or extra data).
Catalogue: rt-con-ring-differential-operators. -/
theorem subsingleton_diffOpGlobalSections_empty :
    Subsingleton (diffOpGlobalSections ℚ (Empty.elim : Empty → Ideal ℚ[X])) :=
  ⟨fun _ _ => Subtype.ext (funext fun i => i.elim)⟩

/-- Degenerate case (the empty ind-scheme `X = Spec(ℚ[X]/⊤)`, `J = ⊤`): `Γ(X, D_X) = 0`.
Catches: `Γ(∅, D) ≠ 0` for the presentation `J = ⊤`.
Catalogue: rt-con-ring-differential-operators. -/
theorem subsingleton_diffOpGlobalSections_top :
    Subsingleton (diffOpGlobalSections ℚ (fun _ : Unit => (⊤ : Ideal ℚ[X]))) :=
  have : Subsingleton (ℚ[X] ⧸ (⊤ : Ideal ℚ[X])) := Ideal.Quotient.subsingleton_iff.2 rfl
  ⟨fun _ _ => Subtype.ext (funext fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- Non-instance (`Γ(X, D_X) = lim_i (D_X)_{Y_i}` is a limit, not a product): for the point
`Spec ℚ[X]` presented twice (`ι = Bool`, both `J_b = ⊥`), the family `(mk, 0)` has both entries
in `(D_X)_{Y_b}` but is not compatible, so it is not a global section.
Catches: independent families (a product) in place of compatible ones (a limit).
Catalogue: rt-con-ring-differential-operators. -/
theorem not_mem_diffOpGlobalSections_twoCopies :
    (fun b : Bool => if b then 0 else (Ideal.Quotient.mkₐ ℚ (⊥ : Ideal ℚ[X])).toLinearMap) ∉
      diffOpGlobalSections ℚ (fun _ : Bool => (⊥ : Ideal ℚ[X])) := by
  intro h
  have h1 : Ideal.Quotient.mk (⊥ : Ideal ℚ[X]) 1 = 0 :=
    LinearMap.congr_fun (h.2 true false le_rfl) 1
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h1
  exact one_ne_zero h1

end AlgebraicGeometry.IndAffine
