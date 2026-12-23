/-
Cells of a sub-diagram on path components, by their labels.
-/
import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusLabels
import Canon.Lemmas.HigherFusion.GappedBoundary.FusEmbeddingPoint

/-!
# Cells of a union of path components, by their labels

* `HigherFusion.FusCells.injective_mapπ₀`: an inclusion of path components into a Kan complex is
  injective on path components.
* `HigherFusion.FusCells.exists_vertex_eq`: if it is surjective on path components, it is on
  vertices.
* `HigherFusion.FusCells.exists_equiv_of_labels`: two sets with surjective labellings by one set
  that identify the same labels are in bijection over the labels.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink

noncomputable section

universe u v

namespace HigherFusion.FusCells

variable {A X : SSet.{u}} {i : A ⟶ X}

/-- An inclusion of path components into a Kan complex is injective on path components. -/
theorem injective_mapπ₀ (hi : IsComponentInclusion i) [SSet.KanComplex X] :
    Function.Injective (SSet.mapπ₀ i) := by
  intro a b h
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (K := X) h
  obtain ⟨c, hc⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) (e.src_eq.symm ▸ ⟨a, rfl⟩)
  refine SSet.π₀.sound (SSet.Edge.mk c (hi.injective _ ?_) (hi.injective _ ?_))
  · exact (NatTrans.naturality_apply i _ c).trans ((congrArg _ hc).trans e.src_eq)
  · exact (NatTrans.naturality_apply i _ c).trans ((congrArg _ hc).trans e.tgt_eq)

/-- An inclusion of path components that is surjective on path components is surjective on
vertices. -/
theorem exists_vertex_eq (hi : IsComponentInclusion i)
    (h : Function.Surjective (SSet.mapπ₀ i)) (x : X _⦋0⦌) : ∃ a, i.app (op ⦋0⦌) a = x := by
  obtain ⟨c, hc⟩ := h (SSet.π₀.mk x)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  exact (hi.mem_range_of_π₀_eq hc).1 ⟨a, rfl⟩

/-- Two sets labelled surjectively by one set, with the same labels identified, are in bijection
over the labels. -/
theorem exists_equiv_of_labels {S : Sort v} {Q Q' : Type u} (g : S → Q) (g' : S → Q')
    (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (h : ∀ s t, g s = g t ↔ g' s = g' t) : ∃ e : Q ≃ Q', ∀ s, e (g s) = g' s := by
  refine ⟨Equiv.ofBijective (fun q => g' (hg q).choose) ⟨fun p q hpq => ?_, fun q' => ?_⟩,
    fun s => (h _ _).1 (hg (g s)).choose_spec⟩
  · exact ((hg p).choose_spec.symm.trans ((h _ _).2 hpq)).trans (hg q).choose_spec
  · obtain ⟨s, rfl⟩ := hg' q'
    exact ⟨g s, (h _ _).1 (hg (g s)).choose_spec⟩

end HigherFusion.FusCells
