/-
Modules over the integral Laurent polynomials that are finite modulo a prime.
-/
import Canon.Lemmas.CyclicCover.ShiftFinite
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Ideal.Operations

/-!
# Finiteness modulo a prime

Let `M` be a finitely generated module over `ℤ[T;T⁻¹]` and `p` a prime.  The algebraic input of
the lemma of Casson and Gordon on finite cyclic covers of an infinite cyclic cover is the
equivalence, for such modules, of being finite modulo `p` and being killed by a Laurent
polynomial that is not divisible by `p`.

## Main results

* `LaurentPolynomial.exists_smul_eq_zero_of_forall_mem_smul_top`: the determinant trick, read
  through a homomorphism to a domain.
* `LaurentPolynomial.exists_smul_eq_zero_of_finite_quotient`: a finitely generated module that
  is finite modulo `p` is killed by a polynomial that is nonzero modulo `p`.
* `LaurentPolynomial.exists_smul_eq_zero_of_surjective_sub_one`: so is one on which `T - 1` is
  surjective.
* `LaurentPolynomial.finite_of_prime_nsmul_eq_zero`: a finitely generated module killed by `p`
  and by such a polynomial is finite.
* `AddSubgroup.IsShiftFG.finite_torsion_and_quotient`,
  `AddSubgroup.IsShiftFG.finite_rat_of_finite_quotient`: the same for shift finitely generated
  groups.
* `LaurentPolynomial.finite_rat_of_smul_eq_zero`: the rationalisation of a finitely generated
  module killed by a nonzero polynomial is finite dimensional.
-/

open LaurentPolynomial

namespace LaurentPolynomial

/-- **The determinant trick through a homomorphism.**  If `a` carries a finitely generated module
`M` into `I • M`, and a homomorphism `ε` to a domain kills `I` and not `a`, then some element
that `ε` does not kill annihilates `M`. -/
theorem exists_smul_eq_zero_of_forall_mem_smul_top {R S M : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [AddCommGroup M] [Module R M] [Module.Finite R M] (ε : R →+* S) (I : Ideal R)
    (hI : ∀ b ∈ I, ε b = 0) {a : R} (ha : ε a ≠ 0)
    (h : ∀ x : M, a • x ∈ I • (⊤ : Submodule R M)) : ∃ r : R, ε r ≠ 0 ∧ ∀ x : M, r • x = 0 := by
  obtain ⟨q, hq, -, hcoeff, hq0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R
      (algebraMap R (Module.End R M) a) I (by rintro _ ⟨x, rfl⟩; exact h x)
  rw [Polynomial.aeval_algebraMap_apply] at hq0
  refine ⟨Polynomial.aeval a q, ?_, fun x => by
    simpa [Module.algebraMap_end_apply] using congrArg (fun g : Module.End R M => g x) hq0⟩
  have hmap : q.map ε = Polynomial.X ^ q.natDegree := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy k q.natDegree with hk | hk | hk
    · rw [if_neg hk.ne]
      exact hI _ (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hk) (hcoeff k))
    · rw [if_pos hk, hk, hq.coeff_natDegree, map_one]
    · rw [if_neg hk.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  have h1 : ε (Polynomial.aeval a q) = (q.map ε).eval (ε a) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map, Algebra.algebraMap_self,
      RingHom.comp_id]
  rw [h1, hmap, Polynomial.eval_pow, Polynomial.eval_X]
  exact pow_ne_zero _ ha

private theorem T_one_smul_T_neg_one_smul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R[T;T⁻¹] M] (x : M) : (T 1 : R[T;T⁻¹]) • (T (-1) : R[T;T⁻¹]) • x = x := by
  rw [← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]

private theorem T_neg_one_smul_T_one_smul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R[T;T⁻¹] M] (x : M) : (T (-1) : R[T;T⁻¹]) • (T 1 : R[T;T⁻¹]) • x = x := by
  rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (p : ℕ) [Fact p.Prime]

/-- If `T - 1` is surjective on a finitely generated module, then a Laurent polynomial whose
value at `1` is prime to `p` annihilates it; in particular it is nonzero modulo `p`. -/
theorem exists_smul_eq_zero_of_surjective_sub_one [Module.Finite ℤ[T;T⁻¹] M]
    (h : ∀ x : M, ∃ y : M, (T 1 : ℤ[T;T⁻¹]) • y - y = x) :
    ∃ r : ℤ[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) r ≠ 0 ∧
      ∀ x : M, r • x = 0 := by
  let red : ℤ[T;T⁻¹] →+* (ZMod p)[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
  let ε : ℤ[T;T⁻¹] →+* ZMod p := (eval₂ (RingHom.id _) 1).comp red
  have hε : ε (T 1) = 1 := by
    simp [ε, red, mapRingHom_T]
  obtain ⟨r, hr, h0⟩ := exists_smul_eq_zero_of_forall_mem_smul_top (M := M) ε
    (Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) (fun b hb => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
      rw [map_mul, map_sub, hε, map_one, sub_self, zero_mul]) (a := 1) (by simp) fun x => by
      obtain ⟨y, rfl⟩ := h x
      rw [one_smul]
      have hy : (T 1 : ℤ[T;T⁻¹]) • y - y = (T 1 - 1 : ℤ[T;T⁻¹]) • y := by rw [sub_smul, one_smul]
      rw [hy]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  exact ⟨r, fun h0' => hr (by simp only [ε, RingHom.comp_apply]; rw [show red r = 0 from h0',
    map_zero]), h0⟩

/-- A finitely generated module that is finite modulo `p` is annihilated by a Laurent polynomial
that is nonzero modulo `p`. -/
theorem exists_smul_eq_zero_of_finite_quotient [Module.Finite ℤ[T;T⁻¹] M] {s : Finset M}
    (hs : ∀ x : M, ∃ y ∈ s, ∃ v : M, x = y + p • v) :
    ∃ r : ℤ[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) r ≠ 0 ∧
      ∀ x : M, r • x = 0 := by
  classical
  let red : ℤ[T;T⁻¹] →+* (ZMod p)[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
  let I : Ideal ℤ[T;T⁻¹] := Ideal.span {(p : ℤ[T;T⁻¹])}
  let P : Submodule ℤ[T;T⁻¹] M := I • ⊤
  have hP : ∀ v : M, p • v ∈ P := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℤ[T;T⁻¹]]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have : Finite (M ⧸ P) := Finite.of_surjective (fun y : ↥s => Submodule.Quotient.mk (p := P) y.1)
    fun x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
      obtain ⟨y, hy, v, rfl⟩ := hs x
      exact ⟨⟨y, hy⟩, ((Submodule.Quotient.eq P).2 (by simpa using hP v)).symm⟩
  -- multiplication by `T` permutes the finite quotient, so a power of it is the identity
  let e : Equiv.Perm (M ⧸ P) :=
    { toFun := fun x => (T 1 : ℤ[T;T⁻¹]) • x
      invFun := fun x => (T (-1) : ℤ[T;T⁻¹]) • x
      left_inv := T_neg_one_smul_T_one_smul
      right_inv := T_one_smul_T_neg_one_smul }
  obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite e)
  have hpow : ∀ (j : ℕ) (x : M ⧸ P), (e ^ j) x = (T (j : ℤ) : ℤ[T;T⁻¹]) • x := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      show (T 1 : ℤ[T;T⁻¹]) • (T (j : ℤ) : ℤ[T;T⁻¹]) • x = _
      rw [← mul_smul, ← T_add, add_comm, Nat.cast_succ]
  have ha : red (T (m : ℤ) - 1) ≠ 0 := by
    intro h
    rw [map_sub, show red (T (m : ℤ)) = T (m : ℤ) from mapRingHom_T _ _, map_one, sub_eq_zero] at h
    have h1 := congrArg (fun f : (ZMod p)[T;T⁻¹] => f.coeff (m : ℤ)) h
    simp [← T_zero, T_apply] at h1
    omega
  have hmem : ∀ x : M, (T (m : ℤ) - 1 : ℤ[T;T⁻¹]) • x ∈ P := fun x => by
    have h1 := (hpow m (Submodule.Quotient.mk x)).symm
    rw [hm1, Equiv.Perm.one_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1
    rwa [sub_smul, one_smul]
  exact exists_smul_eq_zero_of_forall_mem_smul_top red I (fun b hb => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
    rw [map_mul, map_natCast, ← map_natCast C p, ZMod.natCast_self, map_zero, zero_mul]) ha hmem

/-- A finitely generated module killed by `p` and by a Laurent polynomial that is nonzero modulo
`p` is finite. -/
theorem finite_of_prime_nsmul_eq_zero [Module.Finite ℤ[T;T⁻¹] M] (hp : ∀ x : M, p • x = 0)
    {r : ℤ[T;T⁻¹]} (hr : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) r ≠ 0)
    (h : ∀ x : M, r • x = 0) : Finite M := by
  let red : ℤ[T;T⁻¹] →+* (ZMod p)[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule hp
  have hcomm : ∀ (f : ℤ[T;T⁻¹]) (c : ZMod p) (x : M), f • c • x = c • f • x := fun f c x => by
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, smul_comm]
  let τ : M ≃ₗ[ZMod p] M :=
    { toFun := fun x => (T 1 : ℤ[T;T⁻¹]) • x
      map_add' := smul_add _
      map_smul' := hcomm _
      invFun := fun x => (T (-1) : ℤ[T;T⁻¹]) • x
      left_inv := T_neg_one_smul_T_one_smul
      right_inv := T_one_smul_T_neg_one_smul }
  let _ : Module (ZMod p)[T;T⁻¹] M := moduleOfLinearEquiv τ
  have := moduleOfLinearEquiv_isScalarTower τ
  -- the action of an integral polynomial factors through its reduction
  have hred : ∀ (f : ℤ[T;T⁻¹]) (x : M), red f • x = f • x := by
    have hT : ∀ (n : ℤ) (x : M), (T n : (ZMod p)[T;T⁻¹]) • x = (T n : ℤ[T;T⁻¹]) • x := by
      intro n
      induction n using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [add_comm, T_add, T_add, mul_smul, mul_smul, ih, moduleOfLinearEquiv_T_smul]
        rfl
      | pred n ih =>
        intro x
        have h1 : ∀ y : M, (T (-1) : (ZMod p)[T;T⁻¹]) • y = (T (-1) : ℤ[T;T⁻¹]) • y := fun y => by
          obtain ⟨z, rfl⟩ := τ.surjective y
          conv_lhs => rw [← moduleOfLinearEquiv_T_smul τ z, T_neg_one_smul_T_one_smul]
          exact (T_neg_one_smul_T_one_smul (R := ℤ) z).symm
        rw [sub_eq_add_neg, add_comm, T_add, T_add, mul_smul, mul_smul, ih, h1]
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add a b ha hb => intro x; rw [map_add, add_smul, add_smul, ha, hb]
    | C_mul_T n c =>
      intro x
      have hC : (C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) := map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) c
      have hTr : red (T n) = T n := mapRingHom_T _ _
      rw [map_mul, hC, map_intCast, hTr, mul_smul, mul_smul, hT, Int.cast_smul_eq_zsmul,
        Int.cast_smul_eq_zsmul]
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℤ[T;T⁻¹]) (M := M)
  have : Module.Finite (ZMod p)[T;T⁻¹] M := by
    classical
    refine ⟨⟨(Finset.univ.image g), ?_⟩⟩
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range g) := by rw [hg]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by simpa using hy)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
    | smul a y _ hy => rw [← hred]; exact Submodule.smul_mem _ _ (hy trivial)
  have hfin : Module.Finite (ZMod p) M :=
    finite_of_smul_eq_zero hr fun x => (hred r x).trans (h x)
  exact Module.finite_iff_finite.1 hfin

/-- The rationalisation `V` of a finitely generated module killed by a nonzero Laurent polynomial
is finite dimensional. -/
theorem finite_rat_of_smul_eq_zero {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℚ V]
    {t : N →+ N} (ht : Function.Bijective t) (hfg : (⊤ : AddSubgroup N).IsShiftFG t)
    (h : letI := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
      ∃ r : ℤ[T;T⁻¹], r ≠ 0 ∧ ∀ x : N, r • x = 0)
    (τ : V ≃ₗ[ℚ] V) (j : N →+ V) (hj : ∀ m : N, j (t m) = τ (j m))
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : N, (n : ℚ) • v = j m)
    (hker : ∀ m : N, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • m = 0) : Module.Finite ℚ V := by
  let _ : Module ℤ[T;T⁻¹] N := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
  have hT : ∀ x : N, (T 1 : ℤ[T;T⁻¹]) • x = t x := fun x =>
    moduleOfLinearEquiv_T_smul (AddEquiv.ofBijective t ht).toIntLinearEquiv x
  have : Module.Finite ℤ[T;T⁻¹] N := Module.Finite.of_isShiftFG_top hT hfg
  have := LaurentPolynomial.isNoetherianRing ℤ
  have := Module.finitePresentation_of_finite ℤ[T;T⁻¹] N
  obtain ⟨r, hr, h0⟩ := h
  have htor : Module.IsTorsion ℤ[T;T⁻¹] N := fun {x} =>
    ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, h0 x⟩
  obtain ⟨Δ, hΔ⟩ := Module.exists_isOrder_laurent_int N
  exact (LaurentPolynomial.associated_mapRingHom_toLaurent_charpoly τ j
    (fun m => by rw [hT, hj]) hsurj hker hΔ
    (hΔ.ne_zero_iff_isTorsion_of_finitePresentation.2 htor)).1

end LaurentPolynomial

namespace AddSubgroup.IsShiftFG

variable {H : Type*} [AddCommGroup H] {t : H →+ H} (p : ℕ) [Fact p.Prime]

/-- If a shift finitely generated group has a bijective endomorphism `t` with `t - 1` surjective,
its `p`-torsion and its quotient by `p` are finite. -/
theorem finite_torsion_and_quotient (hfg : (⊤ : AddSubgroup H).IsShiftFG t)
    (ht : Function.Bijective t) (hsurj : ∀ x : H, ∃ y, t y - y = x) :
    Finite {x : H // p • x = 0} ∧ ∃ s : Finset H, ∀ x : H, ∃ y ∈ s, ∃ v, x = y + p • v := by
  classical
  let _ : Module ℤ[T;T⁻¹] H := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
  have hT : ∀ x : H, (T 1 : ℤ[T;T⁻¹]) • x = t x := fun x =>
    moduleOfLinearEquiv_T_smul (AddEquiv.ofBijective t ht).toIntLinearEquiv x
  have : Module.Finite ℤ[T;T⁻¹] H := Module.Finite.of_isShiftFG_top hT hfg
  have := LaurentPolynomial.isNoetherianRing ℤ
  obtain ⟨r, hr, h0⟩ := exists_smul_eq_zero_of_surjective_sub_one p fun x : H => by
    obtain ⟨y, hy⟩ := hsurj x
    exact ⟨y, (congrArg (· - y) (hT y)).trans hy⟩
  constructor
  · let K : Submodule ℤ[T;T⁻¹] H :=
      { carrier := {x | p • x = 0}
        add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, smul_add] at *; simp [ha, hb]
        zero_mem' := smul_zero _
        smul_mem' := fun c x hx => by
          simp only [Set.mem_ofPred_eq] at *
          rw [smul_comm, hx, smul_zero] }
    have : Finite K := finite_of_prime_nsmul_eq_zero p (fun x => Subtype.ext x.2) hr fun x =>
      Subtype.ext (h0 x.1)
    exact this
  · let P : Submodule ℤ[T;T⁻¹] H := LinearMap.range (LinearMap.lsmul ℤ[T;T⁻¹] H (p : ℤ[T;T⁻¹]))
    have : Finite (H ⧸ P) := finite_of_prime_nsmul_eq_zero p (fun x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
      exact (Submodule.Quotient.mk_eq_zero P).2 ⟨x, Nat.cast_smul_eq_nsmul _ p x⟩) hr fun x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
      rw [← Submodule.Quotient.mk_smul, h0, Submodule.Quotient.mk_zero]
    have := Fintype.ofFinite (H ⧸ P)
    refine ⟨Finset.univ.image (Quotient.out : H ⧸ P → H), fun x => ⟨_,
      Finset.mem_image_of_mem _ (Finset.mem_univ (Submodule.Quotient.mk x)), ?_⟩⟩
    have h : x - Quotient.out (Submodule.Quotient.mk x : H ⧸ P) ∈ P :=
      (Submodule.Quotient.eq P).1 (Quotient.out_eq _).symm
    obtain ⟨v, hv⟩ := h
    exact ⟨v, by rw [← Nat.cast_smul_eq_nsmul ℤ[T;T⁻¹]]; exact eq_add_of_sub_eq' hv.symm⟩

/-- The rationalisation `V` of a shift finitely generated group that is finite modulo `p` is
finite dimensional. -/
theorem finite_rat_of_finite_quotient {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hfg : (⊤ : AddSubgroup H).IsShiftFG t) (ht : Function.Bijective t) {s : Finset H}
    (hs : ∀ x : H, ∃ y ∈ s, ∃ v, x = y + p • v) (τ : V ≃ₗ[ℚ] V) (j : H →+ V)
    (hj : ∀ m : H, j (t m) = τ (j m))
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : H, (n : ℚ) • v = j m)
    (hker : ∀ m : H, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • m = 0) : Module.Finite ℚ V := by
  refine finite_rat_of_smul_eq_zero ht hfg ?_ τ j hj hsurj hker
  let _ : Module ℤ[T;T⁻¹] H := moduleOfLinearEquiv (AddEquiv.ofBijective t ht).toIntLinearEquiv
  have : Module.Finite ℤ[T;T⁻¹] H := Module.Finite.of_isShiftFG_top (fun x =>
    moduleOfLinearEquiv_T_smul (AddEquiv.ofBijective t ht).toIntLinearEquiv x) hfg
  obtain ⟨r, hr, h0⟩ := exists_smul_eq_zero_of_finite_quotient p hs
  exact ⟨r, fun h => hr (by rw [h, map_zero]), h0⟩

end AddSubgroup.IsShiftFG
