/-
Every pointed Heegaard diagram becomes nice by moves of its upper circles.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# The algorithm on an arbitrary pointed Heegaard diagram

The circles of a pointed Heegaard diagram are smooth for a suitable smooth structure on the
Heegaard surface, with smooth crossings, so the algorithm of the other part of the library applies.

## Main results

* `Bridge.exists_upperMoves_isNiceDiagram`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

open Canon.Floer.Heegaard

variable {M : Type*} [TopologicalSpace M] {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- A crossing chart of the image of two sets gives a chart of the two sets. -/
theorem exists_chart_of_isCrossingChart {X : Type*} [TopologicalSpace X] {ι : X → M}
    (hι : IsEmbedding ι) {A B : Set X} {p : X} {S : Set M} (hr : range ι = S)
    {c : OpenPartialHomeomorph S ℂ}
    (hc : Manifold3.IsCrossingChart S (ι '' A) (ι '' B) (ι p) c) :
    ∃ c' : OpenPartialHomeomorph X ℂ, p ∈ c'.source ∧ c' p = 0 ∧
      ∀ z ∈ c'.source, (z ∈ A ↔ (c' z).im = 0) ∧ (z ∈ B ↔ (c' z).re = 0) := by
  subst hr
  let c' : OpenPartialHomeomorph X ℂ := hι.toHomeomorph.transOpenPartialHomeomorph c
  have hz : ∀ z, hι.toHomeomorph z ∈ c.source → (c (hι.toHomeomorph z) ∈ ball (0 : ℂ) 1 ∧
      ((c.symm (c (hι.toHomeomorph z)) : range ι) : M) = ι z) := fun z h => by
    refine ⟨hc.target_eq ▸ c.map_source h, ?_⟩
    rw [c.left_inv h]
    rfl
  have h0 : hι.toHomeomorph p = c.symm 0 := Subtype.ext hc.symm_zero.symm
  have h0t : (0 : ℂ) ∈ c.target := hc.target_eq ▸ mem_ball_self one_pos
  refine ⟨c', ?_, ?_, fun z hzs => ?_⟩
  · show hι.toHomeomorph p ∈ c.source
    rw [h0]
    exact c.map_target h0t
  · show c (hι.toHomeomorph p) = 0
    rw [h0]
    exact c.right_inv h0t
  · obtain ⟨hb, he⟩ := hz z hzs
    have h := hc.2.2 _ hb
    rw [he, hι.injective.mem_set_image, hι.injective.mem_set_image] at h
    exact h

variable [T2Space M]

/-- Every pointed Heegaard diagram becomes nice and admissible by moves of its upper circles. -/
theorem exists_upperMoves_isNiceDiagram
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    ∃ β', Relation.ReflTransGen (IsUpperMove g k H₁ H₂ w) (α, β) (α, β') ∧
      Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β' w ∧
      Manifold3.IsNiceDiagram (H₁ ∩ H₂) α β' (range w) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β' (range w) := by
  obtain ⟨e⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter
  let ι : frontier (Manifold3.handlebody g) → M := fun x => (e.symm x : M)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range ι = H₁ ∩ H₂ := by
    rw [show ι = Subtype.val ∘ e.symm from rfl, range_comp, e.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  have : CompactSpace (frontier (Manifold3.handlebody g)) := isCompact_iff_compactSpace.1
    ((Manifold3.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (Manifold3.isClosed_handlebody g).frontier_subset)
  have hX : Canon.IsSurfaceOfType g 0 (frontier (Manifold3.handlebody g)) := by
    obtain ⟨φ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
    exact (Surface.isSurfaceOfType_standard g).of_homeomorph φ.symm
  have hpull : ∀ {γ : Circle → M}, IsEmbedding γ → range γ ⊆ H₁ ∩ H₂ →
      ∃ a : Circle → frontier (Manifold3.handlebody g), IsEmbedding a ∧ ι ∘ a = γ := by
    intro γ hγ hs
    choose a ha using fun u => (hr ▸ hs (mem_range_self u) : γ u ∈ range ι)
    have he : ι ∘ a = γ := funext ha
    refine ⟨a, IsEmbedding.of_comp ?_ hι.continuous (he ▸ hγ), he⟩
    rw [hι.continuous_iff, he]
    exact hγ.continuous
  choose a hae ha using fun i => hpull (h.lower_isEmbedding i) (h.lower_subset i)
  choose b hbe hb using fun i => hpull (h.upper_isEmbedding i) (h.upper_subset i)
  choose v hv using fun i => (hr ▸ (h.basepoint_mem i).1 : w i ∈ range ι)
  obtain rfl : w = ι ∘ v := (funext hv).symm
  have hA : ∀ i, range (α i) = ι '' range (a i) := fun i => by rw [← range_comp, ha]
  have hB : ∀ i, range (β i) = ι '' range (b i) := fun i => by rw [← range_comp, hb]
  have hcsA : Manifold3.circleSet α = ι '' ⋃ i, range (a i) := by
    rw [image_iUnion]; exact iUnion_congr hA
  have hcsB : Manifold3.circleSet β = ι '' ⋃ i, range (b i) := by
    rw [image_iUnion]; exact iUnion_congr hB
  have hd : ∀ {γ : Fin (g + k - 1) → Circle → M} {c}, (∀ i, range (γ i) = ι '' range (c i)) →
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Pairwise fun i j => Disjoint (range ((c : Fin (g + k - 1) → Circle → _) i)) (range (c j)) :=
    fun {γ c} hc hγ i j hij => (disjoint_image_iff hι.injective).1
      (hc i ▸ hc j ▸ hγ hij)
  obtain ⟨_, _, o, hsa, hsb, ht⟩ := exists_smooth_curveSystem hX a b v hae hbe
    (hd hA h.lower_disjoint) (hd hB h.upper_disjoint) fun p hp => by
      obtain ⟨c, hc⟩ := h.transverse (ι p) ⟨hcsA ▸ mem_image_of_mem ι hp.1,
        hcsB ▸ mem_image_of_mem ι hp.2⟩
      rw [hcsA, hcsB] at hc
      exact exists_chart_of_isCrossingChart hι hr hc
  have hpre : ∀ {A : Set (frontier (Manifold3.handlebody g))} {C : Set M}, C = ι '' A →
      (∀ x ∈ (H₁ ∩ H₂) \ C, ∃! i, (ι ∘ v) i ∈ connectedComponentIn ((H₁ ∩ H₂) \ C) x) →
      ∀ z ∈ Aᶜ, ∃! i, v i ∈ connectedComponentIn Aᶜ z := by
    intro A C hC hu z hz
    subst hC
    have := hu (ι z) ⟨hr ▸ mem_range_self z, fun h' => hz (hι.injective.mem_set_image.1 h')⟩
    simpa only [← hr, CurveSystem.connectedComponentIn_range_sdiff hι A hz, comp_apply,
      hι.injective.mem_set_image] using this
  let H : PointedHeegaardDiagram :=
    { surface := frontier (Manifold3.handlebody g)
      orientation := o
      genus := g
      numBasepoints := k
      isSurfaceOfGenus := hX
      numBasepoints_pos := h.basepoint_pos
      curves := ⟨fun i => range (a i), fun i => range (b i), v⟩
      alpha_circle := hsa
      beta_circle := hsb
      alpha_disjoint := hd hA h.lower_disjoint
      beta_disjoint := hd hB h.upper_disjoint
      isTransverse := ht
      base_mem_complement := fun i hi => (h.basepoint_mem i).2 (by
        rw [hcsA, hcsB, ← image_union]
        exact mem_image_of_mem ι hi)
      existsUnique_base_alpha := hpre hcsA h.lower_component
      existsUnique_base_beta := hpre hcsB h.upper_component }
  exact exists_moves_isNiceDiagram (H := H) hι hr hA hB h

end Bridge

end
