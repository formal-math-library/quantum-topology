/-
Nice diagrams read back along an embedding of the surface.
-/
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Niceness along an embedding

A diagram whose image under an embedding of the surface is nice is nice: every region of the
diagram goes onto a region of the image, and every crossing chart of the image comes from one of
the diagram with the same quarters.

## Main results

* `FloerAnalysis.INV.isPolygonRegion_of_image`: polygons read back.
* `FloerAnalysis.INV.isNiceDiagram_of_image`: niceness read back.
-/

open Set Topology Function HeegaardFloer Manifold3

namespace FloerAnalysis.INV

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M} {S : Set X}

/-- A region whose image under an embedding is a polygon with `n` corners is a polygon with `n`
corners. -/
theorem isPolygonRegion_of_image (hf : IsEmbedding f) {A B : Set X} {n : ℕ} {y : X}
    (hy : y ∈ S \ (A ∪ B))
    (h : IsPolygonRegion (f '' S) (f '' A) (f '' B) n
      (f '' connectedComponentIn (S \ (A ∪ B)) y)) :
    IsPolygonRegion S A B n (connectedComponentIn (S \ (A ∪ B)) y) := by
  obtain ⟨-, ⟨e⟩, c, hc, hn⟩ := h
  let P : ↥(A ∩ B) → ↥(f '' A ∩ f '' B) := fun p =>
    ⟨f p, mem_image_of_mem f p.2.1, mem_image_of_mem f p.2.2⟩
  have hP : Bijective (Prod.map P (id : ZMod 4 → ZMod 4)) := by
    refine Bijective.prodMap ⟨fun p q hpq => Subtype.ext (hf.injective (congrArg Subtype.val hpq)),
      fun p' => ?_⟩ bijective_id
    obtain ⟨p', hp'⟩ := p'
    rw [← image_inter hf.injective] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    exact ⟨⟨p, hp⟩, rfl⟩
  let back : ↥(A ∩ B) → OpenPartialHomeomorph S ℂ := fun p =>
    (hf.homeomorphImage S).transOpenPartialHomeomorph (c (P p))
  have hsymm : ∀ p z, f ((back p).symm z : X) = ((c (P p)).symm z : M) := fun p z =>
    congrArg Subtype.val ((hf.homeomorphImage S).apply_symm_apply ((c (P p)).symm z))
  have hcorner : ∀ p j, f '' cornerSet (back p) j = cornerSet (c (P p)) j := fun p j => by
    unfold cornerSet
    rw [image_image]
    exact image_congr fun z _ => hsymm p z
  refine ⟨⟨y, hy, rfl⟩, ⟨(hf.homeomorphImage _).trans e⟩, back, fun p => ?_, ?_⟩
  · refine ⟨(hc (P p)).1, hf.injective ((hsymm p 0).trans (hc (P p)).2.1), fun z hz => ?_⟩
    have h' := (hc (P p)).2.2 z hz
    rwa [← hsymm p z, hf.injective.mem_set_image, hf.injective.mem_set_image] at h'
  · rw [show {d : ↥(A ∩ B) × ZMod 4 |
        cornerSet (back d.1) d.2 ⊆ connectedComponentIn (S \ (A ∪ B)) y} =
      Prod.map P id ⁻¹' {d | cornerSet (c d.1) d.2 ⊆
        f '' connectedComponentIn (S \ (A ∪ B)) y} from ?_, encard_preimage_of_bijective hP, hn]
    ext d
    rw [mem_ofPred_eq, ← image_subset_image_iff hf.injective, hcorner]
    rfl

/-- A diagram whose image under an embedding is nice is nice. -/
theorem isNiceDiagram_of_image (hf : IsEmbedding f) {n : ℕ} {α β : Fin n → Circle → X}
    {b : Set X}
    (h : IsNiceDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b)) :
    IsNiceDiagram S α β b := by
  intro y hy hd
  have e := BordismB.image_connectedComponentIn_of_isEmbedding
    (S₁ := S \ (circleSet α ∪ circleSet β)) hf rfl y
  have h' := h (f y)
  rw [circleSet_comp, circleSet_comp, ← image_sdiff_union hf.injective, ← e,
    disjoint_image_iff hf.injective] at h'
  exact (h' (mem_image_of_mem f hy) hd).imp (isPolygonRegion_of_image hf hy)
    (isPolygonRegion_of_image hf hy)

end FloerAnalysis.INV
