/-
Values of an additive functional of paths on the edges of two triangulations.
-/
import Canon.Lemmas.Triangulation.Realization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Tactic.Abel

/-!
# Edge values along a carried map of triangulations

An additive homotopy invariant function of paths gives a value to every edge of a triangulation.
Along a map of the realisations under which the homeomorphisms are homotopic, the values at points
whose segments the map carries face to face differ by a gauge.

## Main definitions

* `TriangulationB.HasEdgeValues`: the values of a function of paths on the edges.

## Main results

* `TriangulationB.exists_gauge_of_carried`
-/

open AbstractSimplicialComplex

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {G : Type*} [AddCommGroup G]

/-- The function `d` has the values of the function `ψ` of paths at the paths in simplices between
their vertices. -/
def HasEdgeValues (T : TriangulationB M) (ψ : ∀ {x y : M}, Path x y → G)
    (d : Fin T.numVertices → Fin T.numVertices → G) : Prop :=
  ∀ s ∈ T.faces, ∀ a b (γ : Path (T.complex.vertex a) (T.complex.vertex b)), a ∈ s → b ∈ s →
    (∀ t, (γ t : Fin T.numVertices → ℝ) ∈ closedFace s) →
      ψ (γ.map T.toHomeomorph.continuous) = d a b

/-- Across a map of the realisations under which the homeomorphisms are homotopic, and points
whose segments it carries face to face, edge values change by a gauge. -/
theorem exists_gauge_of_carried {T T' : TriangulationB M}
    {c : C(T'.complex.stdRealization, T.complex.stdRealization)}
    (hH : ContinuousMap.Homotopic (T'.toHomeomorph : C(T'.complex.stdRealization, M))
      ((T.toHomeomorph : C(T.complex.stdRealization, M)).comp c))
    (ψ : ∀ {x y : M}, Path x y → G)
    (hψ : ∀ {x y : M} (γ γ' : Path x y), γ.Homotopic γ' → ψ γ = ψ γ')
    (hψ' : ∀ {x y z : M} (γ : Path x y) (γ' : Path y z), ψ (γ.trans γ') = ψ γ + ψ γ')
    {d : Fin T.numVertices → Fin T.numVertices → G}
    {d' : Fin T'.numVertices → Fin T'.numVertices → G} (hd : T.HasEdgeValues ψ d)
    (hd' : T'.HasEdgeValues ψ d') {U : Type*} (a : U → Fin T'.numVertices)
    (b : U → Fin T.numVertices) (p : U → T'.complex.stdRealization)
    (hp : ∀ u, ∃ s ∈ T'.faces, ∃ t ∈ T.faces, a u ∈ s ∧ b u ∈ t ∧
      (p u : Fin T'.numVertices → ℝ) ∈ closedFace s ∧
        (c (p u) : Fin T.numVertices → ℝ) ∈ closedFace t) :
    ∃ l : U → G, ∀ u w, ∀ s ∈ T'.faces, ∀ t ∈ T.faces, a u ∈ s → a w ∈ s → b u ∈ t → b w ∈ t →
      (p u : Fin T'.numVertices → ℝ) ∈ closedFace s →
      (p w : Fin T'.numVertices → ℝ) ∈ closedFace s →
      (∀ y : T'.complex.stdRealization,
        (y : Fin T'.numVertices → ℝ) ∈ segment ℝ (p u : Fin T'.numVertices → ℝ) (p w) →
          (c y : Fin T.numVertices → ℝ) ∈ closedFace t) →
      d (b u) (b w) = d' (a u) (a w) + l w - l u := by
  classical
  obtain ⟨H⟩ := hH
  have line : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)},
      s ∈ K.faces → ∀ {y z : K.stdRealization}, (y : Fin n → ℝ) ∈ closedFace s →
        (z : Fin n → ℝ) ∈ closedFace s →
        ∃ q : Path y z, ∀ t, (q t : Fin n → ℝ) ∈ closedFace s ∧
          (q t : Fin n → ℝ) ∈ segment ℝ (y : Fin n → ℝ) z := fun {n K s} hs {y z} hy hz => by
    have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • (y : Fin n → ℝ) + (t : ℝ) • (z : Fin n → ℝ) ∈
        closedFace s := fun t =>
      convex_closedFace s hy hz (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
    exact ⟨K.linePath y z fun t => closedFace_subset_realization K hs (hmem t), fun t =>
      ⟨hmem t, 1 - t, t, sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩⟩
  have hvertex : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)} {v},
      v ∈ s → (K.vertex v : Fin n → ℝ) ∈ closedFace s := fun {n K s v} hv => by
    rw [coe_vertex]
    exact single_mem_closedFace hv
  have hown : ∀ {n : ℕ} {s : Finset (Fin n)} {y z r : Fin n → ℝ},
      y ∈ closedFace s → z ∈ closedFace s → r ∈ segment ℝ y z → r ∈ closedFace s :=
    fun {n s y z r} hy hz hr => (convex_closedFace s).segment_subset hy hz hr
  choose s hs t ht has hbt hps hct using hp
  choose A hA using fun u => line (K := T'.complex) (hs u) (hvertex (has u)) (hps u)
  choose B hB using fun u => line (K := T.complex) (ht u) (hct u) (hvertex (hbt u))
  refine ⟨fun u => ψ ((A u).map T'.toHomeomorph.continuous) + ψ (H.evalAt (p u)) +
    ψ ((B u).map T.toHomeomorph.continuous),
    fun u w σ' hσ' σ hσ hau haw hbu hbw hpu hpw hcσ => ?_⟩
  obtain ⟨L, hL⟩ := line (K := T'.complex) hσ' hpu hpw
  have hcu := hcσ (p u) (left_mem_segment ℝ _ _)
  have hcw := hcσ (p w) (right_mem_segment ℝ _ _)
  obtain ⟨e', he'⟩ := line (K := T'.complex) hσ' (hvertex hau) (hvertex haw)
  obtain ⟨e, he⟩ := line (K := T.complex) hσ (hvertex hbu) (hvertex hbw)
  have h₁ : (e'.trans (A w)).Homotopic ((A u).trans L) :=
    T'.complex.homotopic_of_mem_closedFace hσ' _ _
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [(he' _).1, hown (s := σ') (hvertex haw) hpw (hA w _).2])
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hown (s := σ') (hvertex hau) hpu (hA u _).2, (hL _).1])
  have h₂ : ((L.map c.continuous).trans (B w)).Homotopic ((B u).trans e) :=
    T.complex.homotopic_of_mem_closedFace hσ _ _
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hcσ _ (hL _).2, hown (s := σ) hcw (hvertex hbw) (hB w _).2])
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hown (s := σ) hcu (hvertex hbu) (hB u _).2, (he _).1])
  have k₁ := hψ _ _ (h₁.map (T'.toHomeomorph : C(T'.complex.stdRealization, M)))
  have k₂ := hψ _ _ (h₂.map (T.toHomeomorph : C(T.complex.stdRealization, M)))
  rw [Path.map_trans, Path.map_trans, hψ', hψ'] at k₁ k₂
  have k₃ := hψ _ _ (Path.Homotopic.map_trans_evalAt H L)
  rw [hψ', hψ'] at k₃
  have d₁ := hd σ hσ (b u) (b w) e hbu hbw fun t => (he t).1
  have d₂ := hd' σ' hσ' (a u) (a w) e' hau haw fun t => (he' t).1
  beta_reduce at d₁ d₂ ⊢
  rw [← d₁, ← d₂]
  have hL₂ : ψ (L.map (map_continuous ((T.toHomeomorph :
      C(T.complex.stdRealization, M)).comp c))) =
      ψ ((L.map c.continuous).map T.toHomeomorph.continuous) := rfl
  rw [hL₂] at k₃
  have e₁ := eq_sub_of_add_eq k₁
  have e₂ := eq_sub_of_add_eq' k₂.symm
  have e₃ := eq_sub_of_add_eq' k₃.symm
  rw [e₁, e₂, e₃]
  abel

end TriangulationB
