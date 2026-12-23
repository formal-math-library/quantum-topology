import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrSimplexPart
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset

/-!
# The labels of objects

A family of bordisms with a single interval in the first direction is empty or has a point over
every point of the family of boxes, in the coordinates from that direction on. The part over one
point is compact, so a structure with labels in a discrete space takes only finitely many of
them: those over that point.

## Main results

* `CobordismSingularities.Constancy.finite_labels`: finitely many labels.
* `CobordismSingularities.Constancy.finite_tupleLabels`: the same for an entry of a tuple.
-/

open Set Bundle HigherBord

namespace CobordismSingularities.Constancy

variable {r n d l m : ℕ} {k : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] [DiscreteTopology X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A structured simplex with a single interval in the first direction takes finitely many
labels of a discrete space. -/
theorem finite_labels (σ : StrSimplex F E r n d k l) (hd : 0 < d) (hk : k ⟨0, hd⟩ = 0) :
    (range σ.base).Finite := by
  by_cases hne : σ.M = ∅
  · have : IsEmpty σ.M := by rw [hne]; exact Set.instIsEmptyElemEmptyCollection _
    rw [range_eq_empty]
    exact finite_empty
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hK : IsCompact ({x₀.2} : Set ((Fin d → ℝ) × ExtSimplex l)) := isCompact_singleton
  have hsub : ({x₀.2} : Set ((Fin d → ℝ) × ExtSimplex l)) ⊆ boxFamily σ.I :=
    singleton_subset_iff.2 (σ.subset_box x₀ hx₀)
  have hfib := σ.proper _ hsub hK
  have hcpt : IsCompact (Subtype.val ⁻¹' (Prod.snd ⁻¹' {x₀.2}) : Set σ.M) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact hfib
  refine (hcpt.image σ.continuous_base).finite_of_discrete.subset ?_
  rintro _ ⟨y, rfl⟩
  let τ := σ.labelPart (isClopen_discrete {σ.base y})
  have hy : y.1 ∈ τ.M := ⟨y.2, rfl⟩
  have hmem : ∀ x ∈ τ.M, ∃ j, (τ.I ⟨0, hd⟩).a j x.2.2 ≤ x.2.1 ⟨0, hd⟩ ∧
      x.2.1 ⟨0, hd⟩ ≤ (τ.I ⟨0, hd⟩).b j x.2.2 := fun x hx => by
    have hb := τ.subset_box x hx ⟨0, hd⟩
    have hl : Fin.last (k ⟨0, hd⟩) = 0 := Fin.ext (by simp [hk])
    rw [hl] at hb
    exact ⟨0, hb.1.le, hb.2.le⟩
  rcases τ.eq_empty_or_image_upperCoords_eq ⟨0, hd⟩ hmem
    (fun x _ i' hi' => absurd hi' (by simp [Fin.lt_def])) with h | h
  · exact absurd (h ▸ hy : y.1 ∈ (∅ : Set _)) (notMem_empty _)
  · obtain ⟨x, ⟨hx, hxl⟩, he⟩ :=
      h.superset (mem_image_of_mem (upperCoords ⟨0, hd⟩) (σ.subset_box x₀ hx₀))
    refine ⟨⟨x, hx⟩, ?_, hxl⟩
    show x.2 = x₀.2
    have he' : upperCoords (l := l) ⟨0, hd⟩ x.2 = upperCoords ⟨0, hd⟩ x₀.2 := he
    exact Prod.ext (funext fun j => congrFun (congrArg Prod.fst he') ⟨j, Nat.zero_le _⟩)
      ((congrArg Prod.snd he' :) : _)

/-- An entry of a tuple with a single interval in the first direction takes finitely many labels
of a discrete space. -/
theorem finite_tupleLabels (p : StableStrTuple F E n d m k l) (hd : 0 < d) (hk : k ⟨0, hd⟩ = 0)
    (β : Fin m) : ((fun z : GraphInf F E d l => z.2.proj) '' p.1.2 β).Finite := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := hr β
  refine (finite_labels σ hd hk).subset ?_
  rw [← hG]
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact ⟨⟨q.1.1, q.2.1⟩, rfl⟩

end CobordismSingularities.Constancy
