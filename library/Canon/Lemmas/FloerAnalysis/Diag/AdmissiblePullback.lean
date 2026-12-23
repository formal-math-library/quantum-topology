/-
Admissibility read back along an embedding of the surface.
-/
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Admissibility along an embedding

A diagram whose image under an embedding of the surface is admissible is admissible: a domain of
the diagram extends to a domain of the image, since every crossing chart of the image comes from
one of the diagram.

## Main results

* `FloerAnalysis.Diag.isPeriodicDomain_image`: a domain extended along an embedding.
* `FloerAnalysis.Diag.isAdmissibleDiagram_of_image`: admissibility read back.
-/

open Set Topology Function HeegaardFloer

namespace FloerAnalysis.Diag

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M} {S A B b : Set X}

/-- A function whose restriction along an embedding is a periodic domain is a periodic domain of
the image. -/
theorem isPeriodicDomain_image (hf : IsEmbedding f) {φ : M → ℤ}
    (h : Manifold3.IsPeriodicDomain S A B b (φ ∘ f)) :
    Manifold3.IsPeriodicDomain (f '' S) (f '' A) (f '' B) (f '' b) φ := by
  refine ⟨?_, forall_mem_image.2 h.2.1, ?_⟩
  · rw [← Manifold3.image_sdiff_union hf.injective]
    rintro _ ⟨x, hx, rfl⟩ y hy
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding hf rfl] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact h.1 x hx y hy
  · intro p' hp' c' hc' q' hq'
    rw [← image_inter hf.injective] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    set c : OpenPartialHomeomorph S ℂ := (hf.homeomorphImage S).transOpenPartialHomeomorph c'
    have hsymm : ∀ z, f (c.symm z : X) = (c'.symm z : M) := fun z =>
      congrArg Subtype.val ((hf.homeomorphImage S).apply_symm_apply (c'.symm z))
    have hc : Manifold3.IsCrossingChart S A B p c := by
      refine ⟨hc'.1, hf.injective ((hsymm 0).trans hc'.2.1), fun z hz => ?_⟩
      have h' := hc'.2.2 z hz
      rwa [← hsymm z, hf.injective.mem_set_image, hf.injective.mem_set_image] at h'
    have hq : ∀ j, ∃ x ∈ cornerSet c j, f x = q' j := fun j => by
      obtain ⟨z, hz, e⟩ := hq' j
      exact ⟨_, mem_image_of_mem _ hz, (hsymm z).trans e⟩
    choose q hqm hqe using hq
    have h' := h.2.2 p hp c hc q hqm
    simp only [comp_apply, hqe] at h'
    exact h'

/-- A diagram whose image under an embedding is admissible is admissible. -/
theorem isAdmissibleDiagram_of_image (hf : IsEmbedding f) {n : ℕ} {α β : Fin n → Circle → X}
    (h : Manifold3.IsAdmissibleDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b)) :
    Manifold3.IsAdmissibleDiagram S α β b := by
  intro φ hφ h0 y hy
  classical
  have he : extend f φ 0 ∘ f = φ := funext fun x => hf.injective.extend_apply φ 0 x
  have hφ' := isPeriodicDomain_image hf (φ := extend f φ 0) (by rwa [he])
  have hset : f '' S \ (Manifold3.circleSet (fun i => f ∘ α i) ∪
      Manifold3.circleSet fun i => f ∘ β i) =
      f '' (S \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) := by
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp,
      Manifold3.image_sdiff_union hf.injective]
  have := h (extend f φ 0) (by rwa [Manifold3.circleSet_comp, Manifold3.circleSet_comp])
    (by rw [hset]; exact forall_mem_image.2 fun x hx => (congrFun he x).ge.trans' (h0 x hx))
    (f y) (by rw [hset]; exact mem_image_of_mem f hy)
  exact (congrFun he y).symm.trans this

end FloerAnalysis.Diag
