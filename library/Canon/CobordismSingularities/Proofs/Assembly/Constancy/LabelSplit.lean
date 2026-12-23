import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.StrSimplexPart
import Mathlib.Topology.DiscreteSubset

/-!
# Splitting a bordism by its labels

The part of a structured bordism with labels in an open and closed set is a structured bordism.
So a bordism with finitely many discrete labels is the union of a tuple with one label in each
entry.

## Main results

* `CobordismSingularities.Constancy.exists_restrict`: the part with labels in a set.
* `CobordismSingularities.Constancy.exists_split_labels`: the tuple.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Constancy

variable {r n d l : ℕ} {k : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The part of a structured simplex with labels in an open and closed set. -/
theorem exists_restrict (σ : StrSimplex F E r n d k l) {U : Set X} (hU : IsClopen U) :
    ∃ τ : StrSimplex F E r n d k l, τ.I = σ.I ∧
      τ.graphInf = σ.graphInf ∩ {z | z.2.proj ∈ U} := by
  let τ₀ := σ.labelPart hU
  have hvert : ∀ x ∈ τ₀.M, verticalSpace τ₀.M x = verticalSpace σ.M x := fun x hx => by
    obtain ⟨W, hW, hxW, he⟩ := σ.exists_isOpen_labels hU.2 hx.1 hx.2
    exact (verticalSpace_congr_inter hW hxW he).symm
  let τ := StrSimplex.ofContinuous τ₀ (fun x => σ.base ⟨x.1, x.2.1⟩)
    (σ.continuous_base.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun x => (LinearEquiv.ofEq _ _ (hvert x.1 x.2)).trans (σ.triv ⟨x.1, x.2.1⟩))
    (by
      let φ : verticalBundle τ₀.M → verticalBundle σ.M :=
        fun q => ⟨q.1, q.2.1.1, hvert q.1.1 q.2.1 ▸ q.2.2⟩
      have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
      exact σ.continuous_triv.comp hφ)
  refine ⟨τ, rfl, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨q.1, q.2.1.1, hvert q.1.1 q.2.1 ▸ q.2.2⟩, rfl⟩, q.2.1.2⟩
  · rintro ⟨⟨q, rfl⟩, hl⟩
    exact ⟨⟨q.1, ⟨q.2.1, hl⟩, (hvert q.1.1 ⟨q.2.1, hl⟩).symm ▸ q.2.2⟩, rfl⟩

variable [DiscreteTopology X]

/-- A bordism with finitely many discrete labels is the union of a tuple of parts with one label
each. -/
theorem exists_split_labels (p : StableStrTuple F E n d 1 k l)
    (hfin : ((fun z : GraphInf F E d l => z.2.proj) '' p.1.2 0).Finite) :
    ∃ (m : ℕ) (e : Fin m → X) (q : StableStrTuple F E n d m k l), q.1.1 = p.1.1 ∧
      (∀ β, q.1.2 β = p.1.2 0 ∩ {z | z.2.proj = e β}) ∧ ⋃ β, q.1.2 β = p.1.2 0 := by
  obtain ⟨m, e, he⟩ := hfin.fin_embedding
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  choose τ hτI hτG using fun β : Fin m => exists_restrict σ (isClopen_discrete ({e β} : Set X))
  refine ⟨m, e, ⟨(p.1.1, fun β => p.1.2 0 ∩ {z | z.2.proj = e β}),
    ⟨r, fun β => ⟨τ β, (hτI β).trans hI, ?_⟩⟩, fun β β' hne => ?_⟩, rfl, fun _ => rfl, ?_⟩
  · show (τ β).graphInf = p.1.2 0 ∩ {z | z.2.proj = e β}
    rw [hτG, hG]
    rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, ⟨hz, hzl⟩, rfl⟩ ⟨z', ⟨hz', hzl'⟩, heq⟩
    obtain ⟨v, rfl⟩ := (hG ▸ hz : z ∈ σ.graphInf)
    obtain ⟨v', rfl⟩ := (hG ▸ hz' : z' ∈ σ.graphInf)
    have hx : v'.1.1 = v.1.1 := Total.toInf_injective heq
    refine hne (e.injective ?_)
    rw [← (hzl : _ = e β), ← (hzl' : _ = e β')]
    exact congrArg σ.base (Subtype.ext hx.symm)
  · refine Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 h
      exact hβ.1
    · obtain ⟨β, hβ⟩ : z.2.proj ∈ Set.range e := he ▸ Set.mem_image_of_mem _ h
      exact Set.mem_iUnion.2 ⟨β, h, hβ.symm⟩

end CobordismSingularities.Constancy
