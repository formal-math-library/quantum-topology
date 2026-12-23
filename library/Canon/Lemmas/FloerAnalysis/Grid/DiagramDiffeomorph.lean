/-
Diagrams of links carried along diffeomorphisms of the three-manifold.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.HeegaardCodeDiffeomorph
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Manifold3.LinkDiagram

/-!
# Diagrams carried along diffeomorphisms

A homeomorphism of the ambient space carries pointed Heegaard diagrams and link diagrams to
diagrams of the image, and a diffeomorphism that preserves orientation carries the complex
structure of the surface along.  So a diagram of a link gives one of every isotopic link.

## Main results

* `Manifold3.IsPointedHeegaardDiagram.map_homeomorph`.
* `Manifold3.IsLinkDiagram.map_homeomorph`.
* `HeegaardFloer.IsComplexHeegaardDiagram.map_diffeomorph`.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

section Pointed

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- Pointed Heegaard diagrams are carried along homeomorphisms. -/
theorem IsPointedHeegaardDiagram.map_homeomorph
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (e : M ≃ₜ N) :
    IsPointedHeegaardDiagram g k (e '' H₁) (e '' H₂) (fun i => e ∘ α i) (fun j => e ∘ β j)
      (e ∘ w) := by
  have he : IsEmbedding (e : M → N) := e.isEmbedding
  have hsub : ∀ {c : Circle → M}, range c ⊆ H₁ ∩ H₂ → range (e ∘ c) ⊆ e '' H₁ ∩ e '' H₂ :=
    fun hc => by rw [range_comp, ← image_inter e.injective]; exact image_mono hc
  have hdisj : ∀ {γ : Fin (g + k - 1) → Circle → M},
      (Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) →
      Pairwise fun i i' => Disjoint (range (e ∘ γ i)) (range (e ∘ γ i')) := fun hγ i i' hii' => by
    simpa only [range_comp] using (disjoint_image_iff e.injective).2 (hγ hii')
  have hbound : ∀ {A B : Set M} {c : Circle → M},
      (∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ A ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = c u) →
      ∃ F : closedBall (0 : ℂ) 1 → N, IsEmbedding F ∧ range F ⊆ e '' A ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ e '' B ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (e ∘ c) u := by
    rintro A B c ⟨F, hF, hA, hB, hc⟩
    exact ⟨e ∘ F, he.comp hF, by rw [range_comp]; exact image_mono hA,
      fun z => (e.injective.mem_set_image).trans (hB z), fun z u hzu => congrArg e (hc z u hzu)⟩
  have hcomp : ∀ {γ : Fin (g + k - 1) → Circle → M},
      (∀ x ∈ (H₁ ∩ H₂) \ circleSet γ,
        ∃! i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ circleSet γ) x) →
      ∀ x ∈ (e '' H₁ ∩ e '' H₂) \ circleSet (fun i => e ∘ γ i),
        ∃! i, (e ∘ w) i ∈ connectedComponentIn
          ((e '' H₁ ∩ e '' H₂) \ circleSet (fun i => e ∘ γ i)) x := by
    intro γ hγ x hx
    rw [circleSet_comp, ← image_inter e.injective, ← image_sdiff e.injective] at hx ⊢
    obtain ⟨p, hp, rfl⟩ := hx
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding he rfl]
    exact (existsUnique_congr fun i => e.injective.mem_set_image).2 (hγ p hp)
  exact
  { isHeegaardSplitting := h.isHeegaardSplitting.image e
    lower_isEmbedding := fun i => he.comp (h.lower_isEmbedding i)
    upper_isEmbedding := fun i => he.comp (h.upper_isEmbedding i)
    lower_subset := fun i => hsub (h.lower_subset i)
    upper_subset := fun i => hsub (h.upper_subset i)
    lower_disjoint := hdisj h.lower_disjoint
    upper_disjoint := hdisj h.upper_disjoint
    lower_bounds := fun i => hbound (h.lower_bounds i)
    upper_bounds := fun i => hbound (h.upper_bounds i)
    transverse := fun p hp => by
      rw [circleSet_comp, circleSet_comp, ← image_inter e.injective] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨c, hc⟩ := h.transverse q hq
      rw [circleSet_comp, circleSet_comp, ← image_inter e.injective]
      exact ⟨_, hc.imageChart he⟩
    basepoint_pos := h.basepoint_pos
    basepoint_injective := e.injective.comp h.basepoint_injective
    basepoint_mem := fun i => by
      rw [circleSet_comp, circleSet_comp, ← image_inter e.injective, ← image_union,
        ← image_sdiff e.injective]
      exact mem_image_of_mem e (h.basepoint_mem i)
    lower_component := hcomp h.lower_component
    upper_component := hcomp h.upper_component }

end Pointed

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] {g k l : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
  {w z : Fin k → M} {L : Knot.Link I M l} {L' : Knot.Link I' N l}

/-- A diagram of a link is carried along a homeomorphism to a diagram of the image link. -/
theorem IsLinkDiagram.map_homeomorph (h : IsLinkDiagram g k H₁ H₂ α β w z L) (e : M ≃ₜ N)
    (he : ∀ i t, e (L i t) = L' i t) :
    IsLinkDiagram g k (e '' H₁) (e '' H₂) (fun i => e ∘ α i) (fun j => e ∘ β j) (e ∘ w) (e ∘ z)
      L' := by
  have hcar : L'.carrier = e '' L.carrier := by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun t => (he i t).symm)
  have hdiscs : ∀ {A B : Set M} {γ : Fin (g + k - 1) → Circle → M},
      (∃ D : Fin k → closedBall (0 : ℂ) 1 → M,
        (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ circleSet γ) ∧
        (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
        (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ i (x : closedBall (0 : ℂ) 1),
          D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        L.carrier ∩ A ⊆ ⋃ i, range (D i)) →
      ∃ D : Fin k → closedBall (0 : ℂ) 1 → N,
        (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ e '' A \ circleSet fun i => e ∘ γ i) ∧
        (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
        (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ e '' B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ i (x : closedBall (0 : ℂ) 1),
          D i x ∈ L'.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        L'.carrier ∩ e '' A ⊆ ⋃ i, range (D i) := by
    rintro A B γ ⟨D, hD, hdis, hB, hL, hcov⟩
    refine ⟨fun i => e ∘ D i, fun i => ⟨e.isEmbedding.comp (hD i).1, ?_⟩, fun i j hij => ?_,
      fun i x => e.injective.mem_set_image.trans (hB i x), fun i x => ?_, ?_⟩
    · rw [range_comp, circleSet_comp, ← image_sdiff e.injective]
      exact image_mono (hD i).2
    · simpa only [range_comp] using (disjoint_image_iff e.injective).2 (hdis hij)
    · rw [hcar]
      exact e.injective.mem_set_image.trans (hL i x)
    · rw [hcar, ← image_inter e.injective]
      simp only [range_comp, ← image_iUnion]
      exact image_mono hcov
  refine ⟨⟨h.isPointed.1.map_homeomorph e, h.isPointed.2.map_homeomorph e⟩, fun i => ?_, ?_, ?_,
    hdiscs h.lower_arcs, hdiscs h.upper_arcs⟩
  · obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨c, d, s, t, ε, hε, by rw [← he, hs]; rfl, by rw [← he, ht]; rfl, fun u hu' => ?_⟩
    simp only [← he, e.injective.mem_set_image]
    exact hu u hu'
  · simpa only [range_comp] using (disjoint_image_iff e.injective).2 h.disjoint_basepoints
  · rw [hcar, ← image_inter e.injective, ← image_inter e.injective, h.carrier_inter, image_union,
      range_comp, range_comp]

end Link

end Manifold3

namespace HeegaardFloer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
  {w : Fin k → M} {ι : S → M} {o : Manifold.Orientation I M} {o' : Manifold.Orientation I N}

/-- A diagram with a complex structure on its surface is carried along a diffeomorphism which
preserves orientation. -/
theorem IsComplexHeegaardDiagram.map_diffeomorph
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (φ : M ≃ₘ^∞⟮I, I⟯ N)
    (hφ : o.Preserves o' φ) :
    IsComplexHeegaardDiagram o' g k (φ '' H₁) (φ '' H₂) (fun i => φ ∘ α i) (fun j => φ ∘ β j)
      (φ ∘ w) (φ ∘ ι) := by
  have hP := h.isPointed.map_homeomorph φ.toHomeomorph
  have hc := h.complexStructure
  refine ⟨hP, ⟨hP.isHeegaardSplitting, φ.toHomeomorph.isEmbedding.comp hc.isEmbedding,
      φ.contMDiff.comp hc.contMDiff, fun x => ?_, ?_, fun c c' s t ε hv hv' hX => ?_⟩,
    fun i => (h.lower_isSmoothEmbedding i).diffeomorph_comp φ,
    fun j => (h.upper_isSmoothEmbedding j).diffeomorph_comp φ, fun i j s t hst => ?_⟩
  · rw [mfderiv_comp x (φ.mdifferentiable (by simp) _) (hc.contMDiff.mdifferentiable (by simp) x)]
    exact ((φ.mfderivToContinuousLinearEquiv (by simp) (ι x)).injective.comp
      (hc.injective_mfderiv x))
  · rw [range_comp, hc.range_eq]
    exact image_inter φ.injective
  · refine hc.frame c c' s t ε hv hv' ?_
    have := hX.map_diffeomorph φ.symm hφ.diffeomorph_symm
    have key : ∀ A : Set M, φ.symm '' (φ '' A) = A := fun A => φ.toEquiv.symm_image_image A
    rw [key, key] at this
    simpa [Function.comp_def] using this
  · obtain ⟨ε, hε⟩ := h.exists_crossing i j s t (φ.injective hst)
    exact ⟨ε, hε.map_diffeomorph φ hφ⟩

end HeegaardFloer
