import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Compact graded vector spaces

A family `X` of vector spaces is compact when every family of maps into the degreewise direct sum
of other families factors through finitely many summands.  This holds exactly when finitely many
members of `X` are non-zero and each is finite dimensional.

## Main results

* `GradedVect.forall_exists_finset_iff`: the criterion for compactness.
-/

universe w v u

open scoped DirectSum

namespace GradedVect

variable {k : Type u} [Field k] {ι : Type w} (X : ι → Type v) [∀ i, AddCommGroup (X i)]
  [∀ i, Module k (X i)]

/-- Maps out of a family of finite total dimension into degreewise direct sums factor through
finitely many summands. -/
theorem exists_finset_of_finite [∀ i, FiniteDimensional k (X i)]
    (h : {i | Nontrivial (X i)}.Finite) {α : Type*} {Y : α → ι → Type*}
    [∀ a i, AddCommGroup (Y a i)] [∀ a i, Module k (Y a i)]
    (f : ∀ i, X i →ₗ[k] ⨁ a, Y a i) : ∃ s : Finset α, ∀ i x a, f i x a ≠ 0 → a ∈ s := by
  classical
  have hs : ∀ i, ∃ s : Finset α, ∀ x a, f i x a ≠ 0 → a ∈ s := fun i => by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := k) (M := X i)
    refine ⟨t.biUnion fun x => DFinsupp.support (f i x), fun x a ha => ?_⟩
    by_contra hn
    refine ha ?_
    clear ha
    have hx : x ∈ Submodule.span k (t : Set (X i)) := ht ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      by_contra hne
      exact hn (Finset.mem_biUnion.2 ⟨y, hy, DFinsupp.mem_support_iff.2 hne⟩)
    | zero => simp
    | add y z _ _ hy hz => simp [map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, DirectSum.smul_apply, hy, smul_zero]
  choose s hs using hs
  refine ⟨h.toFinset.biUnion s, fun i x a ha => Finset.mem_biUnion.2 ⟨i, ?_, hs i x a ha⟩⟩
  rw [Set.Finite.mem_toFinset]
  by_contra hi
  have : Subsingleton (X i) := not_nontrivial_iff_subsingleton.1 hi
  exact ha (by simp [Subsingleton.elim x 0])

/-- If maps into degreewise direct sums factor through finitely many summands, the family has
finite total dimension. -/
theorem finite_of_exists_finset
    (H : ∀ (α : Type (max w v)) (f : ∀ i, X i →ₗ[k] (α →₀ k)),
      ∃ s : Finset α, ∀ i x a, f i x a ≠ 0 → a ∈ s) :
    {i | Nontrivial (X i)}.Finite ∧ ∀ i, FiniteDimensional k (X i) := by
  classical
  let b := fun i => Module.Free.chooseBasis k (X i)
  let B := fun i => Module.Free.ChooseBasisIndex k (X i)
  obtain ⟨s, hs⟩ := H (Σ i, B i) fun i =>
    (Finsupp.lmapDomain k k (Sigma.mk i)).comp (b i).repr.toLinearMap
  have key : ∀ a : Σ i, B i, a ∈ s := by
    rintro ⟨i, j⟩
    refine hs i (b i j) ⟨i, j⟩ ?_
    simp [Finsupp.mapDomain_single]
  refine ⟨(s.finite_toSet.image Sigma.fst).subset fun i hi => ?_, fun i => ?_⟩
  · obtain ⟨j⟩ : Nonempty (B i) := by
      have : Nontrivial (X i) := hi
      exact (b i).index_nonempty
    exact ⟨⟨i, j⟩, key _, rfl⟩
  · have : Finite (B i) := Finite.of_injective (fun j : B i => (⟨⟨i, j⟩, key _⟩ : s))
      fun j j' h => by simpa using h
    exact Module.Finite.of_basis (b i)

/-- A family of vector spaces is compact exactly when its total dimension is finite. -/
theorem forall_exists_finset_iff :
    (∀ (α : Type (max w v)) (Y : α → ι → Type (max u v)) (_ : ∀ a i, AddCommGroup (Y a i))
      (_ : ∀ a i, Module k (Y a i)) (f : ∀ i, X i →ₗ[k] ⨁ a, Y a i),
        ∃ s : Finset α, ∀ i x a, f i x a ≠ 0 → a ∈ s) ↔
      {i | Nontrivial (X i)}.Finite ∧ ∀ i, FiniteDimensional k (X i) := by
  classical
  refine ⟨fun H => finite_of_exists_finset X fun α f => ?_,
    fun ⟨h, hf⟩ α Y _ _ f => exists_finset_of_finite X h f⟩
  let e : (α →₀ k) →ₗ[k] ⨁ _ : α, ULift.{v} k :=
    (finsuppLEquivDirectSum k (ULift.{v} k) α).toLinearMap.comp
      (Finsupp.mapRange.linearMap (ULift.moduleEquiv (R := k) (M := k)).symm.toLinearMap)
  obtain ⟨s, hs⟩ := H α (fun _ _ => ULift.{v} k) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) fun i => e.comp (f i)
  refine ⟨s, fun i x a ha => hs i x a ?_⟩
  intro h
  apply ha
  have := congrArg ULift.down h
  simpa [e, finsuppLEquivDirectSum, finsuppLequivDFinsupp, Finsupp.toDFinsupp] using this

end GradedVect
