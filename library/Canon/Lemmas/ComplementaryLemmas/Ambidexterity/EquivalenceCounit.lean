import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Comparison
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FiberAdjunctionExists
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.InverseAdjoint

/-!
# The functors between the fibres along an equivalence

Let `q : C ⟶ X` be an inner fibration with Cartesian and coCartesian lifts of edges.  For an
equivalence `f : x ⟶ y` of `X` the unit and the counit of `f_! ⊣ f^*` are invertible.
-/

universe u

open CategoryTheory SSet Simplicial

namespace ComplementaryLemmas

open InfinityCat.TwoCells

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌} {f : SSet.Edge x y}

attribute [local instance] homCategoryQCat

/-- The pullback functor along an equivalence has an inverse. -/
theorem exists_inverse_pull (hq : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 0 s = q.app _ c →
      ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ q.app _ e = s ∧ SSet.IsCartesianEdge q e)
    (hq' : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 1 s = q.app _ c →
      ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ q.app _ e = s ∧ IsCocartesianEdge q e)
    (F : FiberAdjunction q f) (hf : Nonempty (SSet.Edge.InvStruct f)) :
    ∃ G : fiberQCat q x ⟶ fiberQCat q y,
      Nonempty (F.pull ≫ G ≅ 𝟙 _) ∧ Nonempty (G ≫ F.pull ≅ 𝟙 _) := by
  obtain ⟨I⟩ := hf
  obtain ⟨G⟩ := nonempty_fiberAdjunction I.inv hq hq'
  obtain ⟨Hx⟩ := nonempty_fiberAdjunction (SSet.Edge.id x) hq hq'
  obtain ⟨Hy⟩ := nonempty_fiberAdjunction (SSet.Edge.id y) hq hq'
  obtain ⟨φ, -⟩ := exists_isPullbackComparison I.homInvId F G Hx
  obtain ⟨ψ, -⟩ := exists_isPullbackComparison I.invHomId G F Hy
  obtain ⟨α, -⟩ := exists_isPullbackUnit Hx
  obtain ⟨β, -⟩ := exists_isPullbackUnit Hy
  exact ⟨G.pull, ⟨ψ.symm ≪≫ β⟩, ⟨φ.symm ≪≫ α⟩⟩

/-- The unit and the counit of the adjunction along an equivalence are invertible. -/
theorem isIso_unit_and_counit (hq : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 0 s = q.app _ c →
      ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ q.app _ e = s ∧ SSet.IsCartesianEdge q e)
    (hq' : ∀ (c : C _⦋0⦌) (s : X _⦋1⦌), X.δ 1 s = q.app _ c →
      ∃ e : C _⦋1⦌, C.δ 1 e = c ∧ q.app _ e = s ∧ IsCocartesianEdge q e)
    (F : FiberAdjunction q f) (hf : Nonempty (SSet.Edge.InvStruct f)) :
    IsIso F.adj.unit ∧ IsIso F.adj.counit := by
  obtain ⟨G, ⟨e⟩, ⟨e'⟩⟩ := exists_inverse_pull hq hq' F hf
  exact ⟨isIso_unit_of_inverse F.adj e e', isIso_counit_of_inverse F.adj e e'⟩

end ComplementaryLemmas
