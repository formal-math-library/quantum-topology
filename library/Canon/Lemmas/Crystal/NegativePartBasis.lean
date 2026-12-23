/-
Crystal bases of the negative part, with Kashiwara's operators given by their values.
-/
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.CrystalBasisDefinition
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.QuantumGroup.WeightGrading

/-!
# The crystal bases of the negative part

Kashiwara and Saito define the operators `ẽ_i`, `f̃_i` of the negative part of the quantum group by
their values on the elements `f_i^(n) u` with `e'_i (u) = 0`, and then say when a pair `(L, B)` is a
crystal base.

## Main results

* `QuantumGroup.LusztigAlgebraB.isCrystalBasis_iff_of_dividedPower`: for all operators with these
  values, a pair is a crystal basis of the negative part if and only if it satisfies their six
  conditions.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open Crystal
open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (L : Submodule regularAtZero (LusztigAlgebraB C))
variable (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))

/-- **The crystal bases of the negative part are those of Kashiwara and Saito.**  Let `e i` and
`f i` be any operators on the negative part with the values of the source: for `e'_i (u) = 0` and
`n ≥ 0`, `f i` sends `θ_i^(n) u` to `θ_i^(n+1) u`, and `e i` sends it to `θ_i^(n-1) u`, which is `0`
for `n = 0`.  Then `(L, B)` is a crystal basis if and only if

* `L` is free over the functions regular at `q = 0`, and the map from `ℚ(q) ⊗ L` to the negative
  part is bijective;
* `B` is a basis of `L / q L` over `ℚ`;
* `L` is the direct sum of its parts in the weight spaces, and every member of `B` comes from
  exactly one of them;
* `e i` and `f i` preserve `L`; the maps that they induce on `L / q L` send `B` into `B ∪ {0}` and
  into `B`; and `b = f i (e i b)` for every `b` in `B` with `e i b ≠ 0`. -/
theorem isCrystalBasis_iff_of_dividedPower
    (e f : I → Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hf : ∀ (i : I) (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      f i ((qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n)⁻¹ •
          theta C i ^ n * u) =
        (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n + 1))⁻¹ •
          theta C i ^ (n + 1) * u)
    (he₀ : ∀ (i : I) (u : LusztigAlgebraB C), der C i u = 0 → e i u = 0)
    (he : ∀ (i : I) (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      e i ((qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n + 1))⁻¹ •
          theta C i ^ (n + 1) * u) =
        (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n)⁻¹ •
          theta C i ^ n * u) :
    IsCrystalBasis C L B ↔
      (Module.Free regularAtZero L ∧ IsBaseChange (RatFunc ℚ) L.subtype) ∧
      ((LinearIndependent ℚ
          fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) ∧
        Submodule.span ℚ B = ⊤) ∧
      ((iSupIndep fun ν => L ⊓ (weightSpace C ν).restrictScalars regularAtZero) ∧
        ⨆ ν, L ⊓ (weightSpace C ν).restrictScalars regularAtZero = L ∧
        ∀ b ∈ B, ∃! ν, ∃ x : L, (x : LusztigAlgebraB C) ∈ weightSpace C ν ∧
          Submodule.Quotient.mk x = b) ∧
      ∃ e' f' : I → ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) →
          ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L),
        (∀ (i : I) (x : L), ∃ y : L, (y : LusztigAlgebraB C) = e i x ∧
          e' i (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        (∀ (i : I) (x : L), ∃ y : L, (y : LusztigAlgebraB C) = f i x ∧
          f' i (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        (∀ i, ∀ b ∈ B, (e' i b ∈ B ∨ e' i b = 0) ∧ f' i b ∈ B) ∧
        ∀ i, ∀ b ∈ B, e' i b ≠ 0 → b = f' i (e' i b) := by
  have hfK : f = fun i => kashiwaraF C i := funext fun i => eq_kashiwaraF C i _ <| by
    simpa only [dividedPowerB, Ring.inverse_eq_inv] using hf i
  have heK : e = fun i => kashiwaraE C i := funext fun i => eq_kashiwaraE C i _ (he₀ i) <| by
    simpa only [dividedPowerB, Ring.inverse_eq_inv] using he i
  subst hfK heK
  have hind := iSupIndep_weightSpace C
  constructor
  · intro h
    have hq : ∀ T : Module.End (RatFunc ℚ) (LusztigAlgebraB C), ∀ hT : ∀ x ∈ L, T x ∈ L,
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
      fun i x => ⟨⟨_, h.stable_f i x x.2⟩, rfl, rfl⟩, fun i b hb => ?_, fun i b hb hb' => ?_⟩
    · obtain ⟨ν, x, hx, rfl⟩ := h.basis_mem b hb
      refine ⟨ν, ⟨x, hx, rfl⟩, ?_⟩
      rintro μ ⟨y, hy, hyx⟩
      by_contra hμ
      exact h.basis_indep.ne_zero ⟨_, hb⟩
        (mk_eq_zero_of_mem_of_mem hind h.weight_sum hμ hx hy hyx.symm)
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      exact ⟨h.e_basis i x hb, h.f_basis i x hb⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      exact (h.f_e_basis i x hb hb').symm
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨-, h4, h5⟩, e', f', he', hf', h6, h7⟩
    have hLe : ∀ i, ∀ x ∈ L, kashiwaraE C i x ∈ L := by
      intro i x hx
      obtain ⟨y, hy, -⟩ := he' i ⟨x, hx⟩
      exact hy ▸ y.2
    have hLf : ∀ i, ∀ x ∈ L, kashiwaraF C i x ∈ L := by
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
    refine ⟨(exists_basis_span_iff _ L).mpr h1, h2, h3, hLe, hLf, fun i x hx => ?_,
      fun i x hx => ?_, h4.symm, fun b hb => (h5 b hb).exists, fun i x hx hx' => ?_⟩
    · rw [← he'']
      exact (h6 i _ hx).1
    · rw [← hf'']
      exact (h6 i _ hx).2
    · rw [← he''] at hx'
      have h8 := h7 i _ hx hx'
      rw [he'', hf''] at h8
      exact h8.symm

end LusztigAlgebraB

end QuantumGroup
