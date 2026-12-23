/-
Tree claspers in star charts are tame, given maps of the models.
-/
import Canon.Bridge.Proofs.Clasper.KnotMoveModel
import Canon.Bridge.Proofs.Clasper.Model.ForthYSurgery
import Canon.Bridge.Proofs.Clasper.TreeCompare

/-!
# Tameness of trees in star charts

An admissible tree in star charts becomes an admissible tree of the other part of the library inside the
neighbourhood its charts cover, and a taming map of that tree reglues the framed link of the first
inside a compact part of the neighbourhood.

## Main results

* `Clasper.ForthModel.exists_gluing_id_off`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Given maps of the models, the framed link of an admissible tree in star charts is reglued
inside its neighbourhood. -/
theorem ForthModel.exists_gluing_id_off (S : ForthModel) {γ : Set M} {G : GraphClasper o γ}
    {U : Set M} {τ : Fin G.numEdges × Bool → Circle × ℂ → M} (hT : G.IsTree)
    (hA : G.IsAdmissible) (hU : G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)))
    (hl : Canon.IsFramedLinkTubes o.toOther τ) :
    ∃ σ f, Canon.IsFramedSurgeryGluing o.toOther o.toOther τ σ f ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ p ∉ K, f p = p := by
  obtain ⟨ends, twist, χ, hχ, hN, hτ⟩ := hU
  obtain ⟨P, e, i, Φ, hk, hne, -, hadj, -, -, hreg, hor, -, -, ⟨K, hK, hKN, hfix⟩, hcar⟩ :=
    hχ.exists_toOther S hl hτ
  have hPT : P.IsTree := (G.isTree_iff_other P hχ (fun v w _ => hadj v w) hne.symm).1 hT
  have hPA : P.IsAdmissible := (G.isAdmissible_iff_other P hχ (fun v => by
    rw [hk]
    cases e v with
    | inl l => simp [kindOf]
    | inr c => cases c <;> simp [kindOf]) fun v w _ => hadj v w).1 hA
  obtain ⟨σ, f, g, hf⟩ := hcar.exists_gluing_id_off hor hPT hPA (K := P.region ∪ K)
    subset_union_left fun x hx => hfix x fun h => hx (.inr h)
  exact ⟨σ, f, g, P.region ∪ K, P.isCompact_region.union hK,
    hN ▸ union_subset hreg hKN, hf⟩

end Clasper
