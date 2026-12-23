import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.Lemmas.ComplementaryLemmas.DualPoints.ReversedOrder
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTransport
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation

/-!
# Reordering the vertices of a triangulated bordism

The vertices of a triangulated bordism can be put into any order that keeps those of the ends.  The
smoothed coordinates are renumbered with the vertices.

## Main results

* `DefectTQFT.BordismTriangulation.exists_reorder`: triangulated bordisms.
* `DefectTQFT.SmoothedBordism.exists_reorder`: the same with smoothed coordinates.
-/

open Function Set
open scoped Manifold ContDiff

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {α : Type*} [LinearOrder α]

/-- The vertices of a triangulated bordism can be put into the order of a key that keeps the order
of the vertices of the ends. -/
theorem BordismTriangulation.exists_reorder (t : BordismTriangulation W τ₁ τ₂)
    {e : Fin t.toTriangulation.numVertices → α} (he : Injective e)
    (h₁ : StrictMono (e ∘ t.inVertex)) (h₂ : StrictMono (e ∘ t.outVertex)) :
    ∃ (t' : BordismTriangulation W τ₁ τ₂)
      (σ : Fin t.toTriangulation.numVertices ≃ Fin t'.toTriangulation.numVertices),
      StrictMono (e ∘ σ.symm) ∧
      (∀ s, s.image σ ∈ t'.toTriangulation.faces ↔ s ∈ t.toTriangulation.faces) ∧
      (∀ x v, coordinates t'.toTriangulation x (σ v) = coordinates t.toTriangulation x v) ∧
      (∀ v, t'.inVertex v = σ (t.inVertex v)) ∧ (∀ v, t'.outVertex v = σ (t.outVertex v)) ∧
      (t.IsFull → t'.IsFull) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono e he
  have hT := ComplementaryLemmas.ReversedOrder.isOfClass_reindex t.isOfClass σ
  obtain ⟨ε, hε⟩ :=
    hT.exists_signedChain_isFundamentalCycle W.orientation finrank_euclideanSpace_fin
  have hmem := fun s => mem_reindex_faces t.toTriangulation σ (t := s)
  have himage : ∀ {k : ℕ} (f : Fin k → Fin t.toTriangulation.numVertices) (s : Finset (Fin k)),
      (s.image fun v => σ (f v)) ∈ (reindex t.toTriangulation σ).faces ↔
        s.image f ∈ t.toTriangulation.faces := fun f s => by
    rw [← mem_reindex_faces t.toTriangulation σ, Finset.image_image]
    rfl
  have happly : ∀ y' : (reindex t.toTriangulation σ).complex.stdRealization,
      (reindex t.toTriangulation σ).toHomeomorph y' =
        t.toTriangulation.toHomeomorph ⟨_, comp_mem t.toTriangulation σ y'⟩ := fun y' =>
    reindex_apply t.toTriangulation σ _ y' fun _ => rfl
  refine ⟨⟨reindex t.toTriangulation σ, hT, ε, hε, σ ∘ t.inVertex, σ ∘ t.outVertex,
    fun a b hab => hσ _ _ (h₁ hab), fun a b hab => hσ _ _ (h₂ hab),
    fun s hs => (himage _ s).2 (t.inVertex_mem s hs),
    fun s hs => (himage _ s).2 (t.outVertex_mem s hs),
    fun y y' r hr hy => (happly y').trans (t.inVertex_apply y _ r hr hy),
    fun y y' r hr hy => (happly y').trans (t.outVertex_apply y _ r hr hy)⟩, σ, fun a b hab => ?_,
    hmem, fun x v => congrArg (coordinates t.toTriangulation x) (σ.symm_apply_apply v),
    fun _ => rfl, fun _ => rfl, fun h => ⟨fun s hs => h.inVertex_reflect s ((himage _ s).1 hs),
      fun s hs => h.outVertex_reflect s ((himage _ s).1 hs),
      fun a b hab => h.ne a b (σ.injective hab), fun a b hab => h.notMem a b ((hmem _).1 ?_)⟩⟩
  · refine lt_of_not_ge fun h => ?_
    rcases h.lt_or_eq with h | h
    · exact hab.not_gt ((σ.apply_symm_apply b).symm.trans_lt
        ((hσ _ _ h).trans_eq (σ.apply_symm_apply a)))
    · exact hab.ne' (σ.symm.injective (he h))
  · rw [Finset.image_insert, Finset.image_singleton]
    exact hab

/-- The vertices of a bordism with smoothed coordinates can be put into the order of a key that
keeps the order of the vertices of the ends. -/
theorem SmoothedBordism.exists_reorder {s₁ : SmoothedTriangulation X} {s₂ : SmoothedTriangulation Y}
    (u : SmoothedBordism W s₁ s₂) {e : Fin u.toTriangulation.numVertices → α} (he : Injective e)
    (h₁ : StrictMono (e ∘ u.inVertex)) (h₂ : StrictMono (e ∘ u.outVertex)) :
    ∃ (u' : SmoothedBordism W s₁ s₂)
      (σ : Fin u.toTriangulation.numVertices ≃ Fin u'.toTriangulation.numVertices),
      StrictMono (e ∘ σ.symm) ∧
      (∀ s, s.image σ ∈ u'.toTriangulation.faces ↔ s ∈ u.toTriangulation.faces) ∧
      (∀ x v, coordinates u'.toTriangulation x (σ v) = coordinates u.toTriangulation x v) ∧
      (∀ x v, u'.coord x (σ v) = u.coord x v) ∧
      (∀ v, u'.inVertex v = σ (u.inVertex v)) ∧ (∀ v, u'.outVertex v = σ (u.outVertex v)) ∧
      (u.toBordismTriangulation.IsFull → u'.toBordismTriangulation.IsFull) := by
  obtain ⟨t, σ, h1, h2, h3, h4, h5, h6⟩ := u.toBordismTriangulation.exists_reorder he h₁ h₂
  refine ⟨⟨t, fun x => u.coord x ∘ σ.symm, ?_⟩, σ, h1, h2, h3,
    fun x v => congrArg (u.coord x) (σ.symm_apply_apply v), h4, h5, h6⟩
  exact u.isSmoothed.comap (t' := t) (g := id) contMDiff_id h3 (φ₁ := id) (φ₂ := id)
    (e₁ := Equiv.refl _) (e₂ := Equiv.refl _) h4 h5 ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨1, one_pos, fun _ _ => rfl⟩

end DefectTQFT
