import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# Edges from marked points along a given path

A graph has a leg along a path when it has a one-valent vertex without a colour at the start of the
path, and the edge there runs along the path for a while.  Only the graph near this piece matters.

## Main definitions and results

* `BordismPresentation.StringNets.HasLegAlong`: a leg along a path.
* `BordismPresentation.StringNets.HasLegAlong.of_agreeOutside`: it depends on the graph near it.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u a

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- There is a one-valent vertex without a colour at the start of `γ`, whose edge has the colour
`X`, is stored from this vertex on and runs along `γ` until the time `ε`. -/
def HasLegAlong (G : GraphData C S) (γ : ℝ → S) (X : C) (ε : ℝ) : Prop :=
  ∃ (p : Fin G.numVertices) (e : Fin G.numEdges), G.vertex p = γ 0 ∧
    G.halfEdges p = [(e, true)] ∧ G.vertexColour p = 0 ∧ G.colour e = X ∧
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧ ContinuousOn ψ (Icc 0 ε) ∧
      MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) ε, G.edge e (ψ t) = γ t

variable {γ : ℝ → S} {X : C} {ε ε' : ℝ}

/-- A leg runs along every shorter piece. -/
theorem HasLegAlong.mono {G : GraphData C S} (h : HasLegAlong G γ X ε) (hε : ε' ≤ ε) :
    HasLegAlong G γ X ε' := by
  obtain ⟨p, e, h₁, h₂, h₃, h₄, ψ, h0, hm, hc, hI, hψ⟩ := h
  have hs : Icc 0 ε' ⊆ Icc 0 ε := Icc_subset_Icc_right hε
  exact ⟨p, e, h₁, h₂, h₃, h₄, ψ, h0, hm.mono hs, hc.mono hs, hI.mono_left hs,
    fun t ht => hψ t (hs ht)⟩

/-- A leg is on the graph. -/
theorem HasLegAlong.mem_support {G : GraphData C S} (h : HasLegAlong G γ X ε) {t : ℝ}
    (ht : t ∈ Icc 0 ε) : γ t ∈ G.support := by
  obtain ⟨-, e, -, -, -, -, ψ, -, -, -, hI, hψ⟩ := h
  exact hψ t ht ▸ .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (hI ht)⟩)

/-- A graph with marked points has legs along the given arcs. -/
theorem isMarkedGraph_iff {A : Type a} {P : Set S} {v : A → ℝ → S} {V : A → C}
    {G : GraphData C S} : IsMarkedGraph P v V G ↔
      (∀ a, ∃ ε ∈ Ioc (0 : ℝ) 1, HasLegAlong G (v a) (V a) ε) ∧
        ∀ x ∈ P, x ∈ G.support → ∃ a, v a 0 = x := by
  refine ⟨fun h => ⟨fun a => ?_, h.2⟩, fun h => ⟨fun a => ?_, h.2⟩⟩
  · obtain ⟨p, e, h₁, h₂, h₃, h₄, ε, hε, h'⟩ := h.leg a
    exact ⟨ε, hε, p, e, h₁, h₂, h₃, h₄, h'⟩
  · obtain ⟨ε, hε, p, e, h₁, h₂, h₃, h₄, h'⟩ := h.1 a
    exact ⟨p, e, h₁, h₂, h₃, h₄, ε, hε, h'⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {K : Set S}

/-- A leg meets no vertex after its start. -/
theorem HasLegAlong.notMem_vertex {G : ColouredGraph C σ U}
    (h : HasLegAlong G.toGraphData γ X ε) {t : ℝ} (ht : t ∈ Ioo 0 ε) :
    γ t ∉ range G.vertex := by
  obtain ⟨-, e, -, -, -, -, ψ, h0, hm, -, hI, hψ⟩ := h
  have hε : 0 ≤ ε := (ht.1.trans ht.2).le
  rw [← hψ t (Ioo_subset_Icc_self ht)]
  exact (G.edge_mem e _ ⟨h0 ▸ hm ⟨le_rfl, hε⟩ (Ioo_subset_Icc_self ht) ht.1,
    (hm (Ioo_subset_Icc_self ht) ⟨hε, le_rfl⟩ ht.2).trans_le (hI ⟨hε, le_rfl⟩).2⟩).2

/-- **A leg depends on the graph near it only.** -/
theorem HasLegAlong.of_agreeOutside {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'}
    (h : HasLegAlong G.toGraphData γ X ε) (hε : 0 < ε)
    (ha : G.AgreeOutside G'.toGraphData K) (hK : Disjoint (γ '' Icc 0 ε) K) :
    HasLegAlong G'.toGraphData γ X ε := by
  obtain ⟨p, e, hp, hpe, hpc, heX, ψ, h0, hm, hc, hI, hψ⟩ := h
  have hl : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hr : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  have hψε : 0 < ψ ε := h0 ▸ hm hl hr hε
  have hout : ∀ t ∈ Icc 0 (ψ ε), G.edge e t ∉ K := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hε.le hc (h0.symm ▸ ht)
    exact hψ s hs ▸ disjoint_left.1 hK (mem_image_of_mem γ hs)
  obtain ⟨p', hp', he, hcol, -⟩ := ha.1.2 p (hp ▸ disjoint_left.1 hK (mem_image_of_mem γ hl))
  obtain ⟨e', φ, hφX, hφm, hφc, hφI, hφ⟩ := ha.1.1 e 0 ⟨le_rfl, zero_le_one⟩ (ψ ε) (hI hr) hψε hout
  have hφ0 : φ 0 = 0 := by
    have h1 : φ 0 < 1 := (hφm ⟨le_rfl, hψε.le⟩ ⟨hψε.le, le_rfl⟩ hψε).trans_le
      (hφI ⟨hψε.le, le_rfl⟩).2
    refine ((hφI ⟨le_rfl, hψε.le⟩).1.eq_or_lt.resolve_right fun h => ?_).symm
    refine (G'.edge_mem e' _ ⟨h, h1⟩).2 ⟨p', ?_⟩
    rw [hφ 0 ⟨le_rfl, hψε.le⟩, hp', hp, ← hψ 0 hl, h0]
  have hsrc : (e', true) ∈ G'.halfEdges p' := (G'.mem_halfEdges _ _).2 (G'.vertex_injective (by
    rw [← G'.edge_zero, hp', hp, ← hψ 0 hl, h0, ← hφ 0 ⟨le_rfl, hψε.le⟩, hφ0]))
  obtain ⟨a, ha'⟩ : ∃ a, G'.halfEdges p' = [a] := List.length_eq_one_iff.1 (by
    simpa [GraphData.ends, hpe] using (congrArg List.length he).symm)
  obtain rfl : (e', true) = a := by simpa [ha'] using hsrc
  refine ⟨p', e', hp'.trans hp, ha', ?_, hφX.trans heX, φ ∘ ψ, by simp [h0, hφ0], ?_, ?_, ?_,
    fun t ht => ?_⟩
  · rw [← hcol, hpc, Limits.zero_comp]
  all_goals have hψI : MapsTo ψ (Icc 0 ε) (Icc 0 (ψ ε)) := fun t ht =>
    ⟨(hI ht).1, hm.monotoneOn ht hr ht.2⟩
  · exact hφm.comp hm hψI
  · exact hφc.comp hc hψI
  · exact hφI.comp hψI
  · exact (hφ _ (hψI ht)).trans (hψ t ht)

end BordismPresentation.StringNets
