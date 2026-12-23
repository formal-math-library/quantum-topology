/-
Lusztig's integral form is a lattice, and its value at a root of unity for `𝔰𝔩₂` has the
enveloping algebra as a quotient.
-/
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Canon.Lemmas.QuantumGroup.IntegralFree.Free
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius.SlTwo
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallGenerators
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreGenerator

/-!
# The divided power form of a quantum group, generically and at a root of unity

* `Checks.LusztigQuantumGroup.exists_basis_span_eq_lusztigForm`: for a Cartan datum of finite type
  Lusztig's form is the `ℤ[q, q⁻¹]`-span of a basis of the quantum group over `ℚ(q)`.  So it is
  free, and the quantum group is its base change.
* `Checks.LusztigQuantumGroup.free_restrictedUq`: at every unit of every commutative ring the
  specialised form is free.
* `Checks.LusztigQuantumGroup.exists_ker_eq_span_sl_two`: at a complex root of unity of odd order
  `ℓ > 1` the quotient of the specialised form of `𝔰𝔩₂` by `E`, `F` and `K - 1` is the enveloping
  algebra of `𝔰𝔩₂`, with the classes of `E^(ℓ)` and `F^(ℓ)` as `e` and `f`.
-/

namespace Checks.LusztigQuantumGroup

open QuantumGroup QuantumGroup.CartanDatum

universe u v

section Lattice

variable {I : Type u} [Fintype I] {Λ : Type v} [AddCommGroup Λ] {C : CartanDatum I}

/-- For a Cartan datum of finite type Lusztig's form is a lattice in the quantum group: the span
over `ℤ[q, q⁻¹]` of a basis over `ℚ(q)`. -/
theorem exists_basis_span_eq_lusztigForm (hC : C.IsFiniteType) (R : LatticeDatum C Λ) :
    ∃ (ι : Type (max u v))
      (b : Module.Basis ι (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) R)),
      Subalgebra.toSubmodule (Uq.lusztigForm ℤ ℚ R) =
        Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) := by
  obtain ⟨ι, b, hb, hspan⟩ := Uq.exists_linearIndependent_span_eq_lusztigForm hC R
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) R) :=
    Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have hle : (Uq.lusztigForm ℤ ℚ R : Set (Uq (RatFunc ℚ) (genericParameter ℚ) R)) ⊆
      Submodule.span (RatFunc ℚ) (Set.range b) := fun x hx =>
    Submodule.span_le_restrictScalars (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) _ (hspan ▸ hx)
  have htop : ⊤ ≤ Submodule.span (RatFunc ℚ) (Set.range b) := by
    rw [← Algebra.top_toSubmodule, ← Uq.adjoin_generators, Algebra.adjoin_eq_span]
    refine Submodule.span_le.2 (Set.Subset.trans ?_ hle)
    refine (Submonoid.closure_le (S := (Uq.lusztigForm ℤ ℚ R).toSubmonoid)).2 ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · have h : dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 ∈ Uq.lusztigForm ℤ ℚ R :=
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))
      rwa [dividedPower_one] at h
    · have h : dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 ∈ Uq.lusztigForm ℤ ℚ R :=
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))
      rwa [dividedPower_one] at h
    · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
  exact ⟨ι, Module.Basis.mk hb htop, by rw [Module.Basis.coe_mk, hspan]⟩

/-- For a Cartan datum of finite type the specialised form is free over the coefficient ring. -/
theorem free_restrictedUq (hC : C.IsFiniteType) (R : LatticeDatum C Λ) (B : Type*) [CommRing B]
    (ζ : Bˣ) : Module.Free B (RestrictedUq R B ζ) := by
  let _ := specializationAlgebra B ζ
  have := Uq.free_lusztigForm hC R
  exact inferInstanceAs (Module.Free B
    (TensorProduct (laurentSubalgebra ℤ ℚ) B (Uq.lusztigForm ℤ ℚ R)))

end Lattice

section SlTwo

open UniversalEnvelopingAlgebra (ι lift)
open LieAlgebra.SpecialLinear (single)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {q : ℂˣ} {ℓ : ℕ}

/-- The elements `E`, `F` and `K - 1` of the restricted quantum group of `𝔰𝔩₂`. -/
def smallRelators (q : ℂˣ) : Set (RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q) :=
  {RestrictedUq.E _ ℂ q 0 1, RestrictedUq.F _ ℂ q 0 1,
    RestrictedUq.K _ ℂ q (Finsupp.single 0 1) - 1}

/-- The quotient map of the restricted quantum group of `𝔰𝔩₂` by `E`, `F` and `K - 1` kills the
small quantum group. -/
theorem killsSmall_mk (hodd : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    RestrictedUq.KillsSmall ((TwoSidedIdeal.span (smallRelators q)).ringCon.mkₐ (α := ℂ)) ℓ := by
  set J := TwoSidedIdeal.span (smallRelators q) with hJ
  have h0 : ∀ x ∈ smallRelators q, J.ringCon.mkₐ (α := ℂ) x = 0 := fun x hx =>
    Quotient.sound' (TwoSidedIdeal.subset_span hx)
  refine ⟨h1, hodd, fun i => ?_, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [show (typeA 1).d i = 1 from rfl, pow_one]
    exact IsPrimitiveRoot.coe_units_iff.1 hq
  · rw [Subsingleton.elim i 0]
    exact h0 _ (Or.inl rfl)
  · rw [Subsingleton.elim i 0]
    exact h0 _ (Or.inr (Or.inl rfl))
  · have hK : J.ringCon.mkₐ (α := ℂ) (RestrictedUq.K _ ℂ q (Finsupp.single 0 1)) = 1 := by
      have h := h0 _ (Or.inr (Or.inr rfl))
      rwa [map_sub, map_one, sub_eq_zero] at h
    have hmul : ∀ μ ν : Fin 1 →₀ ℤ, J.ringCon.mkₐ (α := ℂ) (RestrictedUq.K _ ℂ q (μ + ν)) =
        J.ringCon.mkₐ (α := ℂ) (RestrictedUq.K _ ℂ q μ) *
          J.ringCon.mkₐ (α := ℂ) (RestrictedUq.K _ ℂ q ν) := fun μ ν => by
      rw [← map_mul, RestrictedUq.K_mul_K]
    have hzero : J.ringCon.mkₐ (α := ℂ) (RestrictedUq.K _ ℂ q 0) = 1 := by
      rw [RestrictedUq.K_zero, map_one]
    have hμ : μ = μ 0 • Finsupp.single 0 1 := Finsupp.unique_ext (by simp)
    rw [hμ]
    induction μ 0 using Int.induction_on with
    | zero => rw [zero_smul, hzero]
    | succ n ih => rw [add_smul, hmul, ih, one_smul, hK, one_mul]
    | pred n ih =>
      have h := hmul ((-(n : ℤ) - 1) • Finsupp.single 0 1) (Finsupp.single 0 1)
      rw [hK, mul_one] at h
      rw [← h, sub_smul, one_smul, sub_add_cancel, ih]

/-- A map that kills the small quantum group of `𝔰𝔩₂` gives an action of `𝔰𝔩₂` through the images of
`E^(ℓ)` and `F^(ℓ)`. -/
theorem exists_lieHom {A : Type*} [Ring A] [Algebra ℂ A]
    {φ : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q →ₐ[ℂ] A}
    (hφ : RestrictedUq.KillsSmall φ ℓ) :
    ∃ σ : Matrix.ToLieAlgebra ℂ (typeA 1).cartan →ₗ⁅ℂ⁆ A,
      σ ((typeA 1).serreGenerator (.E 0)) = φ (RestrictedUq.E _ ℂ q 0 ℓ) ∧
        σ ((typeA 1).serreGenerator (.F 0)) = φ (RestrictedUq.F _ ℂ q 0 ℓ) := by
  have h2 : ∀ i j, (typeA 1).cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim j i, (typeA 1).cartan_diag]
  obtain ⟨σ, hσ, -, hσE, hσF⟩ := CartanMatrix.exists_serre_lift (typeA 1).cartan
    (fun i => φ (RestrictedUq.kBinomial _ ℂ q i 0 ℓ)) (fun i => φ (RestrictedUq.E _ ℂ q i ℓ))
    (fun i => φ (RestrictedUq.F _ ℂ q i ℓ))
    (fun i j => by rw [Subsingleton.elim j i, sub_self])
    (fun i j => by rw [Subsingleton.elim j i, if_pos rfl, hφ.e_mul_f, add_sub_cancel_left])
    (fun i j => by
      rw [hφ.h_mul_e, mul_add, add_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def,
        Int.cast_smul_eq_zsmul])
    (fun i j => by
      rw [hφ.h_mul_f, mul_sub, sub_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def,
        Int.cast_smul_eq_zsmul])
    (fun i j => by rw [Subsingleton.elim j i, h2]; simp)
    (fun i j => by rw [Subsingleton.elim j i, h2]; simp)
  exact ⟨{ σ with map_lie' := fun {x y} => (hσ x y).trans (Ring.lie_def _ _).symm }, hσE 0, hσF 0⟩

/-- **The quotient of Lusztig's quantum group of `𝔰𝔩₂` by `E`, `F` and `K - 1`**, at a complex root
of unity `q` of odd order `ℓ > 1`, is the enveloping algebra of `𝔰𝔩₂`, the classes of `E^(ℓ)` and
`F^(ℓ)` being `e` and `f`. -/
theorem exists_ker_eq_span_sl_two (hodd : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ π : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
      Function.Surjective π ∧
        π (RestrictedUq.E _ ℂ q 0 ℓ) = ι ℂ (single 0 1 zero_ne_one 1) ∧
        π (RestrictedUq.F _ ℂ q 0 ℓ) = ι ℂ (single 1 0 one_ne_zero 1) ∧
          TwoSidedIdeal.ker π = TwoSidedIdeal.span (smallRelators q) := by
  obtain ⟨Fr, hFr⟩ := exists_isQuantumFrobenius_typeA_one hodd h1 hq
  obtain ⟨φ, hφE, hφF, -⟩ := exists_lieEquiv_sl_two
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  set e : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := single 0 1 zero_ne_one 1
  set f : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := single 1 0 one_ne_zero 1
  have he : (e : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.single]
  have hf : (f : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, Matrix.single]
  have hE : φ ((typeA 1).serreGenerator (.E 0)) = e := Subtype.ext (hφE.trans he.symm)
  have hF : φ ((typeA 1).serreGenerator (.F 0)) = f := Subtype.ext (hφF.trans hf.symm)
  let π : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    (lift ℂ ((ι ℂ).comp φ.toLieHom)).comp
      (Fr : (typeA 1).lusztigQuantumGroup ℂ q →ₐ[ℂ] (typeA 1).Enveloping)
  have hπE : π (RestrictedUq.E _ ℂ q 0 ℓ) = ι ℂ e := by
    have h := hFr.1 0 ℓ
    rw [if_pos (by rw [hord]), hord, Nat.div_self (by omega), pow_one, Nat.factorial_one,
      Nat.cast_one, inv_one, one_smul] at h
    refine (congrArg (lift ℂ ((ι ℂ).comp φ.toLieHom)) h).trans ?_
    rw [← hE]
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _
  have hπF : π (RestrictedUq.F _ ℂ q 0 ℓ) = ι ℂ f := by
    have h := hFr.2 0 ℓ
    rw [if_pos (by rw [hord]), hord, Nat.div_self (by omega), pow_one, Nat.factorial_one,
      Nat.cast_one, inv_one, one_smul] at h
    refine (congrArg (lift ℂ ((ι ℂ).comp φ.toLieHom)) h).trans ?_
    rw [← hF]
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _
  have hπE1 : π (RestrictedUq.E _ ℂ q 0 1) = 0 := by
    have h := hFr.1 0 1
    rw [if_neg (by rw [hord, Nat.dvd_one]; omega)] at h
    exact (congrArg (lift ℂ ((ι ℂ).comp φ.toLieHom)) h).trans (map_zero _)
  have hπF1 : π (RestrictedUq.F _ ℂ q 0 1) = 0 := by
    have h := hFr.2 0 1
    rw [if_neg (by rw [hord, Nat.dvd_one]; omega)] at h
    exact (congrArg (lift ℂ ((ι ℂ).comp φ.toLieHom)) h).trans (map_zero _)
  have hπK : ∀ μ, π (RestrictedUq.K _ ℂ q μ) = 1 := fun μ =>
    (congrArg (lift ℂ ((ι ℂ).comp φ.toLieHom)) (map_K_eq_one Fr μ)).trans (map_one _)
  refine ⟨π, fun a => show a ∈ π.range from ?_, hπE, hπF, le_antisymm (fun x hx => ?_) ?_⟩
  · have hι : ∀ x, ι ℂ x ∈ π.range := fun x => by
      have hx : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • ⁅e, f⁆ +
          (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • e + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • f := by
        have hx : (x : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := x.2
        rw [Matrix.trace_fin_two] at hx
        have h11 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
          linear_combination hx
        refine Subtype.ext ?_
        change (x : Matrix (Fin 2) (Fin 2) ℂ) =
          _ • ⁅(e : Matrix (Fin 2) (Fin 2) ℂ), (f : Matrix (Fin 2) (Fin 2) ℂ)⁆ +
            _ • (e : Matrix (Fin 2) (Fin 2) ℂ) + _ • (f : Matrix (Fin 2) (Fin 2) ℂ)
        rw [he, hf, Ring.lie_def]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h11]
      have hEm : ι ℂ e ∈ π.range := ⟨_, hπE⟩
      have hFm : ι ℂ f ∈ π.range := ⟨_, hπF⟩
      rw [hx, map_add, map_add, map_smul, map_smul, map_smul, LieHom.map_lie, Ring.lie_def]
      exact add_mem (add_mem (Subalgebra.smul_mem _ (sub_mem (mul_mem hEm hFm)
        (mul_mem hFm hEm)) _) (Subalgebra.smul_mem _ hEm _)) (Subalgebra.smul_mem _ hFm _)
    induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
    | hr r => exact π.range.algebraMap_mem r
    | hι x => exact hι x
    | hmul a b ha hb => exact mul_mem ha hb
    | hadd a b ha hb => exact add_mem ha hb
  · have hk := killsSmall_mk hodd h1 hq
    obtain ⟨σ, hσE, hσF⟩ := exists_lieHom hk
    have key : (lift ℂ (σ.comp φ.symm.toLieHom)).comp π =
        (TwoSidedIdeal.span (smallRelators q)).ringCon.mkₐ (α := ℂ) := by
      refine AlgHom.ext_of_adjoin_eq_top
        (RestrictedUq.adjoin_order_generators h1 hodd hk.primitive) ?_
      rintro x ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
      · rw [Subsingleton.elim i 0, AlgHom.comp_apply, hπE1, map_zero, hk.map_E_one]
      · rw [Subsingleton.elim i 0, AlgHom.comp_apply, hπE, UniversalEnvelopingAlgebra.lift_ι_apply,
          ← hE, ← hσE]
        exact congrArg σ (φ.symm_apply_apply _)
      · rw [Subsingleton.elim i 0, AlgHom.comp_apply, hπF1, map_zero, hk.map_F_one]
      · rw [Subsingleton.elim i 0, AlgHom.comp_apply, hπF, UniversalEnvelopingAlgebra.lift_ι_apply,
          ← hF, ← hσF]
        exact congrArg σ (φ.symm_apply_apply _)
      · rw [AlgHom.comp_apply, hπK, map_one, hk.map_K]
    have h := (AlgHom.congr_fun key x).symm
    rw [AlgHom.comp_apply, (TwoSidedIdeal.mem_ker π).1 hx, map_zero] at h
    exact Quotient.exact' h
  · refine TwoSidedIdeal.span_le.2 ?_
    rintro x (rfl | rfl | rfl)
    · exact (TwoSidedIdeal.mem_ker π).2 hπE1
    · exact (TwoSidedIdeal.mem_ker π).2 hπF1
    · exact (TwoSidedIdeal.mem_ker π).2 (by rw [map_sub, hπK, map_one, sub_self])

end SlTwo

end Checks.LusztigQuantumGroup
