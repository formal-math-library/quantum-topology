/-
Crystal bases of an integrable module, with Kashiwara's operators given by their values.
-/
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Canon.Lemmas.Crystal.CrystalBasisString
import Canon.Lemmas.Crystal.UqStringSum
import Canon.Lemmas.Links3.CrystalBase.Conditions

/-!
# The crystal bases of an integrable module

Kashiwara and Saito define the operators `ẽ_i`, `f̃_i` of an integrable module `M` of the quantum
group by their values on the vectors `F_i^(n) u`, with `u` of weight `ν` killed by `E_i` and
`n ≤ ⟨h_i, ν⟩`, and then say when a pair `(L, B)` is a crystal base of `M`.

## Main results

* `QuantumGroup.exists_basis_span_iff`: a submodule `L` over a subring `A` of a field `K` is the
  `A`-span of a `K`-basis of the whole space `V` if and only if it is free and `K ⊗ L → V` is
  bijective.
* `QuantumGroup.isCrystalBasis_iff_of_integrable`: for all operators with the values that Kashiwara
  and Saito give, a pair is a crystal basis of `M` if and only if it satisfies their six conditions.
-/

namespace QuantumGroup

open Crystal
open scoped Pointwise

section Lattice

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {k : Type*} [CommRing k] [Algebra k K] (A : Subalgebra k K)

/-- A submodule `L` over a subring `A` of a field `K` is the `A`-span of a `K`-basis of the space if
and only if `L` is a free `A`-module and the natural map from `K ⊗ L` to the space is bijective. -/
theorem exists_basis_span_iff (L : Submodule A V) :
    (∃ S : Set V, LinearIndependent K (fun x : S => (x : V)) ∧ Submodule.span K S = ⊤ ∧
      L = Submodule.span A S) ↔
    Module.Free A L ∧ IsBaseChange K L.subtype := by
  constructor
  · rintro ⟨S, hS, hS', rfl⟩
    let b : Module.Basis S K V := Module.Basis.mk hS (by rw [Subtype.range_coe, hS'])
    have hb : Set.range b = S := by
      rw [Module.Basis.coe_mk, Subtype.range_coe]
    let b' : Module.Basis S A (Submodule.span A S) :=
      (b.restrictScalars A).map (LinearEquiv.ofEq _ _ (by rw [hb]))
    have hb' : ∀ s : S, (b' s : V) = b s := fun s => by
      rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.restrictScalars_apply]
    refine ⟨Module.Free.of_basis b', ?_⟩
    have h := (IsBaseChange.of_basis A b).comp_equiv b'.repr
    convert h using 1
    refine b'.ext fun s => ?_
    rw [Submodule.subtype_apply, hb', LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  · rintro ⟨hL, hbc⟩
    let c := Module.Free.chooseBasis A L
    let b := hbc.basis c
    have hb : ∀ j, b j = (c j : V) := hbc.basis_apply c
    refine ⟨Set.range b, b.linearIndependent.linearIndepOn_id, b.span_eq, ?_⟩
    have h : Set.range b = L.subtype '' Set.range c := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hb)
    rw [h, ← Submodule.map_span, c.span_eq, Submodule.map_subtype_top]

end Lattice

section Integrable

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- A module that is the sum of its weight spaces and on which all `E_i` and `F_i` are locally
nilpotent is of type 1. -/
theorem isTypeOne_of_iSup_weightSpace (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (hV : ⨆ wt : Λ →+ ℤ, weightSpace q R V wt = ⊤)
    (hnE : ∀ (i : I) (v : V), ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ (i : I) (v : V), ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) : IsTypeOne q R V := by
  rw [IsTypeOne, eq_top_iff, ← hV]
  refine iSup_le fun wt x hx => ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  · exact Submodule.subset_span
      ⟨wt, fun i => Uq.dvd_weight_root hq i (hnE i) (hnF i) hx hx0, hx⟩

/-- On an integrable module a linear operator that agrees with the shift by `d` along the
`i`-strings on all `F_i^(n) u`, with `u` of weight `ν` killed by `E_i` and `n ≤ ⟨h_i, ν⟩`, is that
shift. -/
theorem eq_stringShift_of_weight_strings (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (d : ℤ) (T : Module.End k V)
    (hT : ∀ (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) → ∀ u ∈ weightSpace q R V ν,
      Uq.E k q R i • u = 0 → T (Uq.dividedF q R V i n u) = Uq.dividedF q R V i (n + d) u) :
    T = Uq.stringShift q R V i d := by
  refine LinearMap.ext_on hV ?_
  rintro x ⟨wt, -, hx⟩
  obtain ⟨N, u, rfl, hu⟩ := Uq.exists_string_of_stable hq i hV hnE hnF ⊤
    (fun _ _ => trivial) (fun _ _ => trivial) trivial hx
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨-, huw, huE, hul, -⟩ := hu m
  rcases eq_or_ne (u m) 0 with h0 | h0
  · rw [h0, map_zero, map_zero, map_zero]
  · obtain ⟨l, hml, hl⟩ := hul h0
    have hle : (C.d i : ℤ) * m ≤ (wt + m • R.pairing i) (R.root i) := by
      rw [hl]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hml) (Int.natCast_nonneg _)
    rw [hT _ m hle _ huw huE, Uq.stringShift_dividedF i (Uq.zpow_ne_one_of_not_root hq i) hV hnE hnF
      d m (Uq.mem_stringHead i hml huE ?_)]
    rw [huw (R.root i), hl, zpow_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

end Integrable

section Disjoint

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {L : Submodule regularAtZero V}

/-- Let `L` be the sum of its parts in independent subspaces `W ν`.  An element of `L` which is
congruent modulo `q L` to elements of two different parts lies in `q L`. -/
theorem mk_eq_zero_of_mem_of_mem {ω : Type*} {W : ω → Submodule (RatFunc ℚ) V} (hW : iSupIndep W)
    (hL : L = ⨆ ν, L ⊓ (W ν).restrictScalars regularAtZero) {ν μ : ω} (hνμ : μ ≠ ν) {x y : L}
    (hx : (x : V) ∈ W ν) (hy : (y : V) ∈ W μ)
    (hxy : (Submodule.Quotient.mk x :
      ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = Submodule.Quotient.mk y) :
    (Submodule.Quotient.mk x :
      ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0 := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at hxy
  obtain ⟨z, hz, hzxy⟩ := hxy
  have hz' : z ∈ (L ⊓ (W ν).restrictScalars regularAtZero) ⊔
      ⨆ (κ) (_ : κ ≠ ν), L ⊓ (W κ).restrictScalars regularAtZero := by
    rw [← iSup_split_single (fun κ => L ⊓ (W κ).restrictScalars regularAtZero), ← hL]
    exact hz
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz'
  have hle : ⨆ (κ) (_ : κ ≠ ν), L ⊓ (W κ).restrictScalars regularAtZero ≤
      (⨆ (κ) (_ : κ ≠ ν), W κ).restrictScalars regularAtZero :=
    iSup₂_le fun κ hκ v hv => (le_iSup₂ (f := fun κ (_ : κ ≠ ν) => W κ) κ hκ) hv.2
  have h0 : (x : V) - (RatFunc.X : RatFunc ℚ) • z₁ = 0 := by
    refine Submodule.disjoint_def.mp (hW ν) _
      (sub_mem hx (Submodule.smul_mem _ _ hz₁.2)) ?_
    have h1 : (x : V) - (RatFunc.X : RatFunc ℚ) • z₁ = y + (RatFunc.X : RatFunc ℚ) • z₂ := by
      have h2 : (RatFunc.X : RatFunc ℚ) • (z₁ + z₂) = (x : V) - y := hzxy
      rw [smul_add] at h2
      rw [sub_eq_iff_eq_add, add_assoc, add_comm (_ • z₂), h2, add_sub_cancel]
    rw [h1]
    exact add_mem ((le_iSup₂ (f := fun κ (_ : κ ≠ ν) => W κ) μ hνμ) hy)
      (Submodule.smul_mem _ _ (hle hz₂))
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact ⟨z₁, hz₁.1, (sub_eq_zero.mp h0).symm⟩

end Disjoint

section CrystalBasis

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M] [Module ℚ M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
variable (L : Submodule regularAtZero M)
variable (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))

/-- **The crystal bases of an integrable module are those of Kashiwara and Saito.**  Let `M` be the
sum of its weight spaces `M_ν`, with all `E_i` and `F_i` locally nilpotent, and let `e i` and `f i`
be any operators on `M` with the values of the source: for `u` in `M_ν` killed by `E_i` and
`0 ≤ n ≤ ⟨h_i, ν⟩`, `f i` sends `F_i^(n) u` to `F_i^(n+1) u`, and `e i` sends it to `F_i^(n-1) u`.
Then `(L, B)` is a crystal basis of `M` if and only if

* `L` is free over the functions regular at `q = 0`, and `ℚ(q) ⊗ L → M` is bijective;
* `B` is a basis of `L / q L` over `ℚ`;
* `L` is the direct sum of the `L ∩ M_ν`, and every member of `B` comes from exactly one of them;
* `e i` and `f i` preserve `L`, and the maps that they induce on `L / q L` send `B` into `B ∪ {0}`;
* `b' = f i b` if and only if `b = e i b'`, for `b` and `b'` in `B`. -/
theorem isCrystalBasis_iff_of_integrable
    (hM : ⨆ ν : Λ →+ ℤ, weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν = ⊤)
    (hnE : ∀ (i : I) (x : M), ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i ^ N • x = 0)
    (hnF : ∀ (i : I) (x : M), ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i ^ N • x = 0)
    (e f : I → Module.End (RatFunc ℚ) M)
    (hf : ∀ (i : I) (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * n ≤ ν (R.root i) →
      ∀ u ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν,
        Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i • u = 0 →
        f i ((qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n)⁻¹ •
            Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i ^ n • u) =
          (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n + 1))⁻¹ •
            Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i ^ (n + 1) • u)
    (he₀ : ∀ (i : I) (ν : Λ →+ ℤ), 0 ≤ ν (R.root i) →
      ∀ u ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν,
        Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i • u = 0 → e i u = 0)
    (he : ∀ (i : I) (ν : Λ →+ ℤ) (n : ℕ), (C.d i : ℤ) * (n + 1 : ℕ) ≤ ν (R.root i) →
      ∀ u ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν,
        Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i • u = 0 →
        e i ((qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n + 1))⁻¹ •
            Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i ^ (n + 1) • u) =
          (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n)⁻¹ •
            Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R i ^ n • u) :
    IsCrystalBasis R M L B ↔
      (Module.Free regularAtZero L ∧ IsBaseChange (RatFunc ℚ) L.subtype) ∧
      ((LinearIndependent ℚ
          fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) ∧
        Submodule.span ℚ B = ⊤) ∧
      ((iSupIndep fun ν : Λ →+ ℤ => L ⊓ (weightSpace
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν).restrictScalars
            regularAtZero) ∧
        ⨆ ν : Λ →+ ℤ, L ⊓ (weightSpace
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν).restrictScalars
            regularAtZero = L ∧
        ∀ b ∈ B, ∃! ν : Λ →+ ℤ, ∃ x : L,
          (x : M) ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M ν ∧
          Submodule.Quotient.mk x = b) ∧
      ∃ e' f' : I → ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) →
          ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L),
        (∀ (i : I) (x : L), ∃ y : L, (y : M) = e i x ∧
          e' i (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        (∀ (i : I) (x : L), ∃ y : L, (y : M) = f i x ∧
          f' i (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        (∀ i, ∀ b ∈ B, (e' i b ∈ B ∨ e' i b = 0) ∧ (f' i b ∈ B ∨ f' i b = 0)) ∧
        ∀ i, ∀ b ∈ B, ∀ b' ∈ B, (b' = f' i b ↔ b = e' i b') := by
  have hV := isTypeOne_of_iSup_weightSpace mk0_X_zpow_ne_one hM hnE hnF
  have hfK : f = fun i => Uq.kashiwaraF _ R M i := funext fun i => by
    refine eq_stringShift_of_weight_strings mk0_X_zpow_ne_one i hV (hnE i) (hnF i) 1 _
      fun ν n hn u hu hE => ?_
    rw [Uq.dividedF_natCast_apply, hf i ν n hn u hu hE, ← Nat.cast_succ, Uq.dividedF_natCast_apply]
  have heK : e = fun i => Uq.kashiwaraE _ R M i := funext fun i => by
    refine eq_stringShift_of_weight_strings mk0_X_zpow_ne_one i hV (hnE i) (hnF i) (-1) _
      fun ν n hn u hu hE => ?_
    rcases n with _ | n
    · rw [Nat.cast_zero, zero_add, Uq.dividedF_neg_one, LinearMap.zero_apply, Uq.dividedF_eq,
        Crystal.dividedPowerInt_zero, Module.End.one_apply]
      exact he₀ i ν (by simpa using hn) u hu hE
    · rw [Uq.dividedF_natCast_apply, he i ν n hn u hu hE, Nat.cast_add, Nat.cast_one,
        add_neg_cancel_right, Uq.dividedF_natCast_apply]
  subst hfK heK
  have hind : iSupIndep (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M) :=
    iSupIndep_weightSpace fun n hn h =>
      mk0_X_zpow_ne_one n (by exact_mod_cast hn) (by rw [zpow_natCast, h])
  constructor
  · intro h
    have hq : ∀ T : Module.End (RatFunc ℚ) M, ∀ hT : ∀ x ∈ L, T x ∈ L,
        Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) ≤
          (Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)).comap
            ((T.restrictScalars regularAtZero).restrict hT) := by
      rintro T hT x ⟨z, hz, hzx⟩
      refine ⟨T z, hT z hz, ?_⟩
      have hzx' : (RatFunc.X : RatFunc ℚ) • z = x := hzx
      change (RatFunc.X : RatFunc ℚ) • T z = T x
      rw [← map_smul, hzx']
    refine ⟨(exists_basis_span_iff _ L).mp h.lattice, ⟨h.basis_indep, h.basis_span⟩,
      ⟨Published3.CrystalBase.iSupIndep_inf_restrictScalars hind, h.weight_sum.symm,
        fun b hb => ?_⟩,
      fun i => Submodule.mapQ _ _ _ (hq _ (h.stable_e i)),
      fun i => Submodule.mapQ _ _ _ (hq _ (h.stable_f i)),
      fun i x => ⟨⟨_, h.stable_e i x x.2⟩, rfl, rfl⟩,
      fun i x => ⟨⟨_, h.stable_f i x x.2⟩, rfl, rfl⟩, fun i b hb => ?_, fun i b hb b' hb' => ?_⟩
    · obtain ⟨ν, x, hx, rfl⟩ := h.basis_mem b hb
      refine ⟨ν, ⟨x, hx, rfl⟩, ?_⟩
      rintro μ ⟨y, hy, hyx⟩
      by_contra hμ
      exact h.basis_indep.ne_zero ⟨_, hb⟩
        (mk_eq_zero_of_mem_of_mem hind h.weight_sum hμ hx hy hyx.symm)
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      exact ⟨h.e_basis i x hb, h.f_basis i x hb⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b'
      rw [eq_comm, eq_comm (a := Submodule.Quotient.mk x)]
      exact h.f_eq_iff i x y hb hb'
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨-, h4, h5⟩, e', f', he', hf', h6, h7⟩
    have hLe : ∀ i, ∀ x ∈ L,
        Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x ∈ L := by
      intro i x hx
      obtain ⟨y, hy, -⟩ := he' i ⟨x, hx⟩
      exact hy ▸ y.2
    have hLf : ∀ i, ∀ x ∈ L,
        Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x ∈ L := by
      intro i x hx
      obtain ⟨y, hy, -⟩ := hf' i ⟨x, hx⟩
      exact hy ▸ y.2
    have he'' : ∀ i (x : L), e' i (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨_, hLe i x x.2⟩ := fun i x => by
      obtain ⟨y, hy, hyx⟩ := he' i x
      rw [hyx]
      exact congrArg _ (Subtype.ext hy)
    have hf'' : ∀ i (x : L), f' i (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨_, hLf i x x.2⟩ := fun i x => by
      obtain ⟨y, hy, hyx⟩ := hf' i x
      rw [hyx]
      exact congrArg _ (Subtype.ext hy)
    refine ⟨(exists_basis_span_iff _ L).mpr h1, h2, h3, fun b hb => (h5 b hb).exists, h4.symm, hLe,
      hLf, fun i x hx => ?_, fun i x hx => ?_, fun i x y hx hy => ?_⟩
    · rw [← he'']
      exact (h6 i _ hx).1
    · rw [← hf'']
      exact (h6 i _ hx).2
    · rw [← he'', ← hf'', eq_comm, h7 i _ hx _ hy, eq_comm]

end CrystalBasis

end QuantumGroup
