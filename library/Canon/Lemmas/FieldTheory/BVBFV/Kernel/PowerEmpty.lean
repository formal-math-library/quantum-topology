/-
Linear functionals of smooth forms: continuity along sequences, and the empty manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.ProductForm
import Canon.Lemmas.Manifold.SmoothFormTopology.FormSpace

/-!
# Two lemmas for the kernel theorem

On a closed manifold a linear functional of smooth forms is continuous when it is so along
sequences that tend to zero.  On the empty manifold the kernel theorem holds trivially.

## Main results

* `BVBFV.Kernel.continuous_of_tendsto_zero`: continuity along sequences.
* `BVBFV.Kernel.exists_current_of_isEmpty`: the kernel theorem on the empty manifold.
-/

open scoped ContDiff Topology Manifold
open Filter Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.Kernel

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

/-- A linear functional of the smooth forms of a closed manifold is continuous when it tends to zero
along the sequences that do. -/
theorem continuous_of_tendsto_zero [CompactSpace X] {q : ℕ} (T : FormSpace (𝓡 n) X q →ₗ[ℝ] ℂ)
    (h : ∀ a : ℕ → FormSpace (𝓡 n) X q, Tendsto a atTop (𝓝 0) →
      Tendsto (fun j => T (a j)) atTop (𝓝 0)) : Continuous T := by
  have : FirstCountableTopology (FormSpace (𝓡 n) X q) :=
    SmoothForms.firstCountableTopology (E := EuclideanSpace ℝ (Fin n)) (X := X) (V := ℝ) (k := q)
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_seq_tendsto h

/-- The kernel theorem on the empty manifold. -/
theorem exists_current_of_isEmpty [IsEmpty X] {m : ℕ} {d : Fin m → ℕ}
    (B : MultilinearMap ℝ (fun k => FormSpace (𝓡 n) X (d k)) ℂ) :
    ∃ T : FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) (∑ k, d k) →ₗ[ℝ] ℂ,
      Continuous T ∧ ∀ β : ∀ k, FormSpace (𝓡 n) X (d k),
        T ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ = B β := by
  obtain rfl | hm := m.eq_zero_or_pos
  · obtain ⟨w, hw⟩ := exists_vectors (E := EuclideanSpace ℝ (Fin n)) (d := d) fun k => k.elim0
    let ev : FormSpace (ModelWithCorners.pi fun _ : Fin 0 => 𝓡 n) (Fin 0 → X) (∑ k, d k) →ₗ[ℝ] ℝ :=
      { toFun := fun η => η.1 Fin.elim0 w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨(LinearMap.toSpanSingleton ℝ ℂ (B 0)).comp ev, ?_, fun β => ?_⟩
    · exact (FormSpace.continuous_eval Fin.elim0 w).smul continuous_const
    · have h1 : ev ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ = 1 :=
        hw fun k => (β k).1 k.elim0
      exact ((congrArg (· • B 0) h1).trans (one_smul ℝ _)).trans
        (congrArg B (Subsingleton.elim 0 β))
  · refine ⟨0, continuous_const, fun β => ?_⟩
    have h0 : β ⟨0, hm⟩ = 0 := Subtype.ext (funext fun x => isEmptyElim x)
    exact (B.map_coord_zero _ h0).symm

end BVBFV.Kernel
