/-
Direct sums of maps of complexes indexed by labels, on generators.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Labelled sums

For sets of generators `α i` indexed by labels, the space spanned by `Σ i, α i` is the direct sum
of the spaces spanned by the `α i`.  A family of maps gives the map `sum` on it, and if every map
of the family is injective, or surjective with a bound, on homology, then so is the sum
(`mem_range_of_sum`, `exists_cycle_of_sum`).
-/

namespace FloerAnalysis.LabelledSum

open Finsupp

variable {ι : Type*} {α β : ι → Type*}

/-- The inclusion of the copy with the label `i`. -/
noncomputable def incl (α : ι → Type*) (i : ι) :
    (α i →₀ ZMod 2) →ₗ[ZMod 2] ((Σ j, α j) →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (Sigma.mk i)

/-- The component with the label `i`. -/
noncomputable def proj (α : ι → Type*) (i : ι) :
    ((Σ j, α j) →₀ ZMod 2) →ₗ[ZMod 2] (α i →₀ ZMod 2) :=
  Finsupp.lcomapDomain (Sigma.mk i) sigma_mk_injective

/-- The map on the sum given by a family of maps. -/
noncomputable def sum (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)) :
    ((Σ i, α i) →₀ ZMod 2) →ₗ[ZMod 2] ((Σ i, β i) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p => incl β p.1 (φ p.1 (Finsupp.single p.2 1))

/-- The component of an element. -/
theorem proj_apply (i : ι) (v : (Σ j, α j) →₀ ZMod 2) (x : α i) : proj α i v x = v ⟨i, x⟩ :=
  rfl

/-- The value of an included element at its label. -/
theorem incl_apply (i : ι) (u : α i →₀ ZMod 2) (x : α i) : incl α i u ⟨i, x⟩ = u x :=
  Finsupp.mapDomain_apply (f := Sigma.mk i) sigma_mk_injective u x

/-- An included element has its component. -/
theorem proj_incl (i : ι) (u : α i →₀ ZMod 2) : proj α i (incl α i u) = u :=
  Finsupp.ext fun x => Finsupp.mapDomain_apply (f := Sigma.mk i) sigma_mk_injective u x

/-- An included element vanishes at the other labels. -/
theorem incl_apply_of_ne {i j : ι} (h : j ≠ i) (u : α i →₀ ZMod 2) (x : α j) :
    incl α i u ⟨j, x⟩ = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Sigma.mk i) u ⟨j, x⟩
    (by rintro ⟨y, hy⟩; exact h (congrArg Sigma.fst hy).symm)

/-- An included element has zero components at the other labels. -/
theorem proj_incl_of_ne {i j : ι} (h : j ≠ i) (u : α i →₀ ZMod 2) :
    proj α j (incl α i u) = 0 :=
  Finsupp.ext fun x => incl_apply_of_ne h u x

/-- An element is the sum of its components. -/
theorem eq_sum_incl (v : (Σ j, α j) →₀ ZMod 2) (s : Finset ι) (hs : ∀ p ∈ v.support, p.1 ∈ s) :
    v = ∑ i ∈ s, incl α i (proj α i v) := by
  classical
  refine Finsupp.ext fun ⟨j, x⟩ => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · exact (Finsupp.mapDomain_apply (f := Sigma.mk j) sigma_mk_injective (proj α j v) x).symm
  · exact fun i _ hij => incl_apply_of_ne hij.symm _ x
  · intro hj
    have hv : v ⟨j, x⟩ = 0 := Finsupp.notMem_support_iff.1 fun h => hj (hs _ h)
    exact (Finsupp.mapDomain_apply (f := Sigma.mk j) sigma_mk_injective (proj α j v) x).trans hv

/-- The sum on an included element. -/
theorem sum_incl (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)) (i : ι)
    (u : α i →₀ ZMod 2) : sum φ (incl α i u) = incl β i (φ i u) := by
  suffices h : sum φ ∘ₗ incl α i = incl β i ∘ₗ φ i from LinearMap.congr_fun h u
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [sum, incl]

/-- The components of a sum of maps. -/
theorem proj_sum (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)) (i : ι)
    (v : (Σ j, α j) →₀ ZMod 2) : proj β i (sum φ v) = φ i (proj α i v) := by
  classical
  set s := v.support.image Sigma.fst
  have hv := eq_sum_incl v s fun p hp => Finset.mem_image_of_mem _ hp
  conv_lhs => rw [hv]
  simp only [map_sum, sum_incl]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun j _ hji => proj_incl_of_ne hji.symm _)
      (fun h => absurd hi h), proj_incl]
  · have h0 : proj α i v = 0 := Finsupp.ext fun x => by
      rw [proj_apply, Finsupp.zero_apply, ← Finsupp.notMem_support_iff]
      exact fun h => hi (Finset.mem_image_of_mem Sigma.fst h)
    rw [h0, map_zero]
    exact Finset.sum_eq_zero fun j hj => proj_incl_of_ne (fun (h : i = j) => hi (h.symm ▸ hj)) _

/-- The component of an element with bounded support is bounded. -/
theorem proj_mem_supported {i : ι} {s : Set (Σ j, α j)} {v : (Σ j, α j) →₀ ZMod 2}
    (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) s) :
    proj α i v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | ⟨i, x⟩ ∈ s} := by
  rw [Finsupp.mem_supported'] at hv ⊢
  exact fun x hx => hv _ hx

/-- An included element with bounded support is bounded. -/
theorem incl_mem_supported {i : ι} {s : Set (Σ j, α j)} {u : α i →₀ ZMod 2}
    (hu : u ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | ⟨i, x⟩ ∈ s}) :
    incl α i u ∈ Finsupp.supported (ZMod 2) (ZMod 2) s := by
  rw [Finsupp.mem_supported'] at hu ⊢
  rintro ⟨j, x⟩ hx
  by_cases h : j = i
  · subst h
    exact (Finsupp.mapDomain_apply (f := Sigma.mk j) sigma_mk_injective u x).trans (hu x hx)
  · exact incl_apply_of_ne h u x

variable {dA : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (α i →₀ ZMod 2)}
  {dB : ∀ i, (β i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)}
  {φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)}

/-- A sum of maps injective on homology is injective on homology. -/
theorem mem_range_of_sum
    (h : ∀ i u, dA i u = 0 → φ i u ∈ LinearMap.range (dB i) → u ∈ LinearMap.range (dA i))
    {v : (Σ j, α j) →₀ ZMod 2} (hv : sum dA v = 0)
    (him : sum φ v ∈ LinearMap.range (sum dB)) : v ∈ LinearMap.range (sum dA) := by
  classical
  obtain ⟨e, he⟩ := him
  rw [eq_sum_incl v _ fun p hp => Finset.mem_image_of_mem Sigma.fst hp]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨u, hu⟩ := h i (proj α i v) (by rw [← proj_sum, hv, map_zero])
    ⟨proj β i e, by rw [← proj_sum, he, proj_sum]⟩
  exact ⟨incl α i u, by rw [sum_incl, hu]⟩

/-- A sum of maps surjective on homology within bounds is surjective within the bound. -/
theorem exists_cycle_of_sum {s : Set (Σ i, α i)} {t : Set (Σ i, β i)}
    (h : ∀ i, ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | (⟨i, x⟩ : Σ i, β i) ∈ t},
      dB i b = 0 → ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | (⟨i, x⟩ : Σ i, α i) ∈ s},
        dA i a = 0 ∧ φ i a - b ∈ LinearMap.range (dB i))
    {b : (Σ j, β j) →₀ ZMod 2} (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) t)
    (hdb : sum dB b = 0) :
    ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) s,
      sum dA a = 0 ∧ sum φ a - b ∈ LinearMap.range (sum dB) := by
  classical
  choose a ha hda e he using fun i => h i (proj β i b) (proj_mem_supported hb)
    (by rw [← proj_sum, hdb, map_zero])
  set S := b.support.image Sigma.fst
  have hsum := eq_sum_incl b S fun p hp => Finset.mem_image_of_mem Sigma.fst hp
  refine ⟨∑ i ∈ S, incl α i (a i), Submodule.sum_mem _ fun i _ => incl_mem_supported (ha i),
    ?_, ∑ i ∈ S, incl β i (e i), ?_⟩
  · simp [map_sum, sum_incl, hda]
  · conv_rhs => rw [hsum]
    simp only [map_sum, sum_incl, he, map_sub, Finset.sum_sub_distrib]

end FloerAnalysis.LabelledSum
