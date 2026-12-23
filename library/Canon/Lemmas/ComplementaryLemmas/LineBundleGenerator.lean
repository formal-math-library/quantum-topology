/-
Families of sections that generate a line bundle without relations.
-/
import Canon.Lemmas.AffineGroupScheme.Connected
import Mathlib.RingTheory.PicardGroup

/-!
# Generators of a line bundle on a connected scheme

If the members of a finite family generate a line bundle on a connected affine scheme, and no two of
them have common multiples except zero, then one of them is a free generator and the others vanish.

## Main results

* `ComplementaryLemmas.LineBundleGenerator.exists_generator`: the free generator.
* `ComplementaryLemmas.LineBundleGenerator.exists_generator_quotient`: the same for a quotient.
-/

noncomputable section

open Module TensorProduct AlgebraicGeometry.AffineGroupScheme.ConnectedExample

namespace ComplementaryLemmas.LineBundleGenerator

variable {A L ι : Type*} [CommRing A] [AddCommGroup L] [Module A L] [Finite ι]

theorem apply_smul_comm [Module.Invertible A L] (φ : Dual A L) (x y : L) : φ x • y = φ y • x := by
  have h := congrArg (TensorProduct.lid A L ∘ φ.rTensor L)
    (Module.Invertible.tmul_comm (R := A) (m₁ := x) (m₂ := y))
  simpa using h

/-- A family without relations that generates a line bundle on a connected scheme has only one
member that is not zero. -/
theorem exists_generator [Module.Invertible A L] [ConnectedSpace (PrimeSpectrum A)] {v : ι → L}
    (hv : ⊤ ≤ Submodule.span A (Set.range v))
    (h : ∀ i j, i ≠ j → ∀ a c : A, a • v i = c • v j → a • v i = 0) :
    ∃ i, (∀ j, j ≠ i → v j = 0) ∧ ∀ a : A, a • v i = 0 → a = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨hA, hidem⟩ := (connectedSpace_primeSpectrum_iff A).1 ‹_›
  have key (t : Dual A L ⊗[A] L) : ∃ φ : ι → Dual A L, ∑ i, φ i (v i) = contractLeft A L t := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨φ, hφ⟩ := hx
      obtain ⟨ψ, hψ⟩ := hy
      exact ⟨φ + ψ, by simp [Finset.sum_add_distrib, hφ, hψ]⟩
    | tmul φ x =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
        (hv (Submodule.mem_top (x := x)))
      exact ⟨fun i ↦ c i • φ, by simp [← hc]⟩
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := A) (M := L)).2 1
  obtain ⟨φ, hφ⟩ := key t
  rw [ht] at hφ
  have h1 (i j) (hij : i ≠ j) : φ i (v i) • v j = 0 := by
    have h2 := apply_smul_comm (φ i) (v i) (v j)
    exact h j i hij.symm _ _ h2
  have h2 (i) : IsIdempotentElem (φ i (v i)) := by
    have h3 : φ i (v i) * ∑ j, φ j (v j) = φ i (v i) * φ i (v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)
      rw [← smul_eq_mul, ← map_smul, h1 i j hj.symm, map_zero]
    rw [hφ, mul_one] at h3
    exact h3.symm
  obtain ⟨i, hi⟩ : ∃ i, φ i (v i) ≠ 0 := by
    by_contra! h3
    simp [h3] at hφ
  have hi := (hidem _ (h2 i)).resolve_left hi
  refine ⟨i, fun j hj ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← one_smul A (v j), ← hi, h1 i j hj.symm]
  · rw [← mul_one a, ← hi, ← smul_eq_mul, ← map_smul, ha, map_zero]

/-- A line bundle that is a quotient of submodules. -/
theorem exists_generator_quotient {V : Type*} [AddCommGroup V] [Module A V] {M K : Submodule A V}
    [ConnectedSpace (PrimeSpectrum A)] (hL : Module.Invertible A (M ⧸ K.submoduleOf M))
    [Fintype ι] {w : ι → V} (hw : ∀ i, w i ∈ M) (hv : ∀ x ∈ M, ∃ c : ι → A, x - ∑ i, c i • w i ∈ K)
    (h : ∀ i j, i ≠ j → ∀ a c : A, a • w i - c • w j ∈ K → a • w i ∈ K) :
    ∃ i, (∀ j, j ≠ i → w j ∈ K) ∧ ∀ a : A, a • w i ∈ K → a = 0 := by
  let v (i : ι) : M ⧸ K.submoduleOf M := Submodule.Quotient.mk ⟨w i, hw i⟩
  have hmem (i) (a : A) : a • v i = 0 ↔ a • w i ∈ K := by
    rw [← Submodule.Quotient.mk_smul]
    exact Submodule.Quotient.mk_eq_zero _
  have hspan : ⊤ ≤ Submodule.span A (Set.range v) := fun x _ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, hc⟩ := hv x x.2
    have h1 : (K.submoduleOf M).mkQ x = ∑ i, c i • v i := by
      have h2 : ∑ i, c i • v i = (K.submoduleOf M).mkQ (∑ i, c i • ⟨w i, hw i⟩) := by
        rw [map_sum]
        rfl
      rw [h2]
      refine (Submodule.Quotient.eq _).2 ?_
      change M.subtype (x - ∑ i, c i • ⟨w i, hw i⟩) ∈ K
      simpa using hc
    change (K.submoduleOf M).mkQ x ∈ _
    rw [h1]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨i, hi, hi'⟩ := exists_generator hspan fun i j hij a c hac ↦ (hmem i a).2 (h i j hij a c
    ((Submodule.Quotient.eq (K.submoduleOf M)).1 hac))
  refine ⟨i, fun j hj ↦ ?_, fun a ha ↦ hi' a ((hmem i a).2 ha)⟩
  have := (hmem j 1).1 (by rw [hi j hj, smul_zero])
  rwa [one_smul] at this

end ComplementaryLemmas.LineBundleGenerator
