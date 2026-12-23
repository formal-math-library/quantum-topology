/-
The trace of endomorphisms of finite rank.
-/
import Canon.RepresentationTheory.Smooth.Coefficient
import Mathlib.Algebra.Module.LinearMap.FiniteRange

/-!
# The trace of an endomorphism of finite rank

`LinearMap.finiteRankTrace` may be computed on every finite-dimensional space containing the
range, is linear, and does not change when two maps one of which has finite rank are exchanged.
So a commutator of two endomorphisms, one of finite rank, has trace zero.

## Main results

* `CurveField.finiteRankTrace_eq_trace_restrict`, `CurveField.finiteRankTrace_comp_comm`.
-/

namespace CurveField

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The trace may be computed on any finite-dimensional space containing the range. -/
theorem finiteRankTrace_eq_trace_restrict (T : V →ₗ[k] V) (U : Submodule k V)
    [FiniteDimensional k U] (hU : ∀ v, T v ∈ U) :
    T.finiteRankTrace = LinearMap.trace k U (T.restrict fun v _ => hU v) := by
  have : FiniteDimensional k T.range :=
    Submodule.finiteDimensional_of_le (S₂ := U) (by rintro _ ⟨v, rfl⟩; exact hU v)
  let i : T.range →ₗ[k] U := Submodule.inclusion (by rintro _ ⟨v, rfl⟩; exact hU v)
  let s : U →ₗ[k] T.range := T.rangeRestrict ∘ₗ U.subtype
  have h1 : T.restrict (fun v _ => hU v) = i ∘ₗ s := LinearMap.ext fun v => Subtype.ext rfl
  have h2 : T.restrict (fun v (_ : v ∈ T.range) => T.mem_range_self v) = s ∘ₗ i :=
    LinearMap.ext fun v => Subtype.ext rfl
  rw [LinearMap.finiteRankTrace, h1, h2, LinearMap.trace_comp_comm']

/-- The trace is additive. -/
theorem finiteRankTrace_add {S T : V →ₗ[k] V} (hS : S.HasFiniteRange) (hT : T.HasFiniteRange) :
    (S + T).finiteRankTrace = S.finiteRankTrace + T.finiteRankTrace := by
  have := Module.Finite.of_fg hS.fg_range
  have := Module.Finite.of_fg hT.fg_range
  have h1 : ∀ v, S v ∈ S.range ⊔ T.range := fun v => Submodule.mem_sup_left (S.mem_range_self v)
  have h2 : ∀ v, T v ∈ S.range ⊔ T.range := fun v => Submodule.mem_sup_right (T.mem_range_self v)
  have h3 : ∀ v, (S + T) v ∈ S.range ⊔ T.range := fun v => add_mem (h1 v) (h2 v)
  rw [finiteRankTrace_eq_trace_restrict _ _ h1, finiteRankTrace_eq_trace_restrict _ _ h2,
    finiteRankTrace_eq_trace_restrict _ _ h3, ← map_add]
  rfl

/-- The trace commutes with scalars. -/
theorem finiteRankTrace_smul {T : V →ₗ[k] V} (hT : T.HasFiniteRange) (c : k) :
    (c • T).finiteRankTrace = c * T.finiteRankTrace := by
  have := Module.Finite.of_fg hT.fg_range
  have h : ∀ v, (c • T) v ∈ T.range := fun v => T.range.smul_mem c (T.mem_range_self v)
  rw [finiteRankTrace_eq_trace_restrict _ _ h,
    finiteRankTrace_eq_trace_restrict _ _ (T.mem_range_self), ← smul_eq_mul, ← map_smul]
  rfl

/-- The trace of zero. -/
@[simp]
theorem finiteRankTrace_zero : (0 : V →ₗ[k] V).finiteRankTrace = 0 := by
  have h := finiteRankTrace_smul (LinearMap.HasFiniteRange.zero (K := k) (V := V) (V₂ := V)) 0
  simpa using h

/-- The trace of a difference. -/
theorem finiteRankTrace_sub {S T : V →ₗ[k] V} (hS : S.HasFiniteRange) (hT : T.HasFiniteRange) :
    (S - T).finiteRankTrace = S.finiteRankTrace - T.finiteRankTrace := by
  have h := finiteRankTrace_add (hS.sub hT) hT
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The trace of a finite sum. -/
theorem finiteRankTrace_sum {ι : Type*} (s : Finset ι) {T : ι → V →ₗ[k] V}
    (hT : ∀ i ∈ s, (T i).HasFiniteRange) :
    (∑ i ∈ s, T i).finiteRankTrace = ∑ i ∈ s, (T i).finiteRankTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, finiteRankTrace_add
      (hT i (Finset.mem_insert_self i s)), ih fun j hj => hT j (Finset.mem_insert_of_mem hj)]
    rw [← LinearMap.mem_finiteRange_iff_hasFiniteRange]
    exact sum_mem fun j hj => LinearMap.mem_finiteRange_iff_hasFiniteRange.2
      (hT j (Finset.mem_insert_of_mem hj))

/-- **Two maps, one of finite rank, may be exchanged under the trace.** -/
theorem finiteRankTrace_comp_comm (a : W →ₗ[k] V) {b : V →ₗ[k] W} (hb : b.HasFiniteRange) :
    (a ∘ₗ b).finiteRankTrace = (b ∘ₗ a).finiteRankTrace := by
  have := Module.Finite.of_fg hb.fg_range
  have hab : ∀ v, (a ∘ₗ b) v ∈ b.range.map a := fun v => ⟨_, b.mem_range_self v, rfl⟩
  have hba : ∀ w, (b ∘ₗ a) w ∈ b.range := fun w => b.mem_range_self _
  let a' : b.range →ₗ[k] b.range.map a := a.restrict fun w hw => Submodule.mem_map_of_mem hw
  let b' : b.range.map a →ₗ[k] b.range := b.restrict fun v _ => b.mem_range_self v
  rw [finiteRankTrace_eq_trace_restrict _ _ hab, finiteRankTrace_eq_trace_restrict _ _ hba,
    show (a ∘ₗ b).restrict (fun v _ => hab v) = a' ∘ₗ b' from rfl,
    show (b ∘ₗ a).restrict (fun w _ => hba w) = b' ∘ₗ a' from rfl, LinearMap.trace_comp_comm']

/-- The same with the finite rank on the left. -/
theorem finiteRankTrace_comp_comm' {a : W →ₗ[k] V} (ha : a.HasFiniteRange) (b : V →ₗ[k] W) :
    (a ∘ₗ b).finiteRankTrace = (b ∘ₗ a).finiteRankTrace :=
  (finiteRankTrace_comp_comm b ha).symm

end CurveField
