import Canon.CobordismSingularities.Structured.Proofs.Collar.CompactClasses

/-!
# Setting up the extension of identifications

The classes of frames over the points of the doubles are values of the family.  A closed
neighbourhood of the boundary of the simplex contains two nested closed neighbourhoods and a
cut-off supported in the smaller one.

## Main results

* `CobordismSingularities.Collar.pointClasses_subset`: the classes over the points are values.
* `CobordismSingularities.Collar.exists_boundary_cutoff`: nested neighbourhoods and cut-off.
-/

open Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Structured.Excision (ConfigShape)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {L : Set (FrameClass X)}

/-- The classes of frames over any point lie in every set holding those of the values. -/
theorem pointClasses_subset (hL : ∀ p, classFrameClass X (value σ p) ∈ L) (x : Point n a.len) :
    pointClasses σ x ⊆ L := by
  rintro b ⟨β, z, ⟨p, hp, hv, -⟩, -, -, rfl⟩
  have h := hL ⟨p, σ.family.mem_total_of_mem_part hp⟩
  rw [hv] at h
  exact h

/-- A closed set which is a neighbourhood of the boundary of the simplex contains two nested
closed ones, with a cut-off supported in the smaller, `1` on the boundary. -/
theorem exists_boundary_cutoff {l : ℕ} {Q : Set (TopologicalSimplex l)}
    (hQ : ∀ s : TopologicalSimplex l, (∃ j, s.1 j = 0) → Q ∈ 𝓝 s) :
    ∃ (H₁ H₂ : Set (TopologicalSimplex l)) (θ : C(TopologicalSimplex l, ℝ)),
      IsClosed H₁ ∧ IsClosed H₂ ∧ {s : TopologicalSimplex l | ∃ j, s.1 j = 0} ⊆ interior H₂ ∧
      H₂ ⊆ interior H₁ ∧ H₁ ⊆ interior Q ∧ (∀ s, θ s ∈ Icc 0 1) ∧
      (∀ s : TopologicalSimplex l, (∃ j, s.1 j = 0) → θ s = 1) ∧ ∀ s, θ s ≠ 0 → s ∈ H₂ := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hB : IsClosed {s : TopologicalSimplex l | ∃ j, s.1 j = 0} := by
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  obtain ⟨W₁, hW₁, hB₁, hQ₁⟩ := normal_exists_closure_subset hB isOpen_interior fun s hs ↦
    mem_interior_iff_mem_nhds.2 (hQ s hs)
  obtain ⟨W₂, hW₂, hB₂, h₂₁⟩ := normal_exists_closure_subset hB hW₁ hB₁
  obtain ⟨θ, h₀, h₁, hθ⟩ := exists_continuous_zero_one_of_isClosed hW₂.isClosed_compl hB
    (disjoint_compl_left.mono_right hB₂)
  refine ⟨closure W₁, closure W₂, θ, isClosed_closure, isClosed_closure,
    hB₂.trans (interior_maximal subset_closure hW₂),
    h₂₁.trans (interior_maximal subset_closure hW₁), hQ₁, hθ, fun s hs ↦ h₁ hs,
    fun s hs ↦ subset_closure (not_not.1 fun h ↦ hs (h₀ h))⟩

end CobordismSingularities.Collar
