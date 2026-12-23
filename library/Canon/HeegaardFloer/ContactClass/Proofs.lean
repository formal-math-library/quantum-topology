/-
The isotopy invariance of the contact class.
-/
import Canon.HeegaardFloer.ContactClass.Statements
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ContactDiagrams
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.SignedDiagrams

/-!
# Isotopy invariance of the contact class, proved

All contact diagrams of a contact structure have the same classes, over the field with two elements
and over the integers, and isotopic structures have the same contact diagrams.

## Main result

* `HeegaardFloer.contactClass_eq_of_isContactIsotopic_proved`
-/

open FloerAnalysis Manifold3 FurtherProofs.ContactClass StatementNotions
open scoped Manifold DirectSum

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass}
  {α α' : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Contact diagrams whose distinguished generators have the same classes over the integers have a
common contact class. -/
theorem exists_isSignedContactElement {D : ContactDiagram X α s} {D' : ContactDiagram X α' s}
    (h : KeepsClasses D.vertex D.generator.1 D'.vertex D'.generator.1)
    (o : D.vertex.diagram.Orientations) : ∃ o' c, ∀ c', (IsSignedContactElement D o c' ↔ c' = c) ∧
      (IsSignedContactElement D' o' c' ↔ c' = c) := by
  obtain ⟨a, ha, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass_integral D.vertex
    D.generator.1 D.isContactDiagram (isAdmissible_of_isContactDiagram D.isContactDiagram)
    D.generator.2 o
  obtain ⟨_, h⟩ := h D.generator.2
  obtain ⟨o', a', ha', he⟩ := h.le ⟨o, a, ha, rfl⟩
  exact ⟨o', _, fun c' => ⟨⟨fun ⟨_, hb, hc⟩ => HasClass.unique hb ha ▸ hc, fun hc => ⟨a, ha, hc⟩⟩,
    fun ⟨_, hb, hc⟩ => (HasClass.unique hb ha' ▸ hc).trans he.symm,
    fun hc => ⟨a', ha', hc.trans he⟩⟩⟩

/-- A contact structure has contact diagrams in its own `Spin^c` structure and in no other one. -/
theorem nonempty_contactDiagram_iff (hα : IsContactForm X.orientation α) :
    Nonempty (ContactDiagram X α s) ↔ IsContactSpinClass X.orientation α s := by
  obtain ⟨D, x, hw, -, hx, hs⟩ := exists_isContactDiagram_basepoint hα X.basepoint
  obtain ⟨n, rfl⟩ := exists_vertex_eq hx hw s
  refine ⟨fun ⟨E⟩ => ?_, fun h => ⟨n, ⟨x, hs s h⟩, hx⟩⟩
  obtain ⟨v, hv, hαv⟩ := exists_field_pos hα
  have h₀ : IsContactSpinClass X.orientation α (Manifold.VectorFieldClass.mk v hv) :=
    ⟨hα, v, hv, hαv, rfl⟩
  obtain ⟨h1, -⟩ := keepsClasses_of_isContactDiagram hα E.isContactDiagram hx E.generator.2
  exact (SpinClass.existsUnique_mem_spinGenerators' n.diagram x).unique h1 (hs _ h₀) ▸ h₀

end FurtherProofs.ContactClass

namespace HeegaardFloer

/-- The contact class is well defined and does not change under isotopies of the contact structure.

Route: Ozsváth and Szabó, *Heegaard Floer homology and contact structures*, Theorem 1.3, in the form
of Honda, Kazez and Matić, *On the contact class in Heegaard Floer homology*, Theorem 3.1.  They
quote two theorems of Giroux: every contact structure has a supporting open book, which is
`ContactOpenBook.exists_supportingOpenBook`, and two open books of one structure have a common
positive stabilisation, from which they deduce the independence of the open book.  Departure:
neither the second theorem is used nor what they cite for a stabilisation, the homology of connected
sums and of the trefoil and the exact sequence and adjunction inequality for the maps of surgeries.
Over the field with two elements loops dual to the arcs of the second book are threaded through the
first one (`exists_isThreadedLoops_of_isSupportingOpenBook`); half twists along arcs of its pages,
each of which keeps the class, bring them into one page, and two books with a common ribbon have the
same class (`hasCarriedDiagrams`).  Over the integers the Legendrian spines of both books lie
together in the page of a third one, whose dual loops both reach by half twists and isotopies
(`exists_reachesLoops`).  The moves of Heegaard diagrams on the way lead the homology on windows
about the strips to each other (`followsPage_joinsWindows`), and the distinguished generator spans
it, so its class is kept up to sign
(`FurtherProofs.ContactClass.keepsClasses_of_isContactDiagram`).  Isotopic structures have the
same contact diagrams (`FloerTheory.ContactIsotopy.isContactDiagram_iff`). -/
theorem contactClass_eq_of_isContactIsotopic_proved (X : BasedThreeManifold) :
    let hat : Flavour := ⟨{0}, .inl rfl⟩
    let X' := reversedBased X.orientation X.basepoint
    (∀ α, IsContactForm X.orientation α →
      (∃ c : ⨁ s, FloerLimit X' hat s,
        (∀ c' : ⨁ s, FloerLimit X' hat s, IsContactElement X α c' ↔ c' = c) ∧
          ∀ s, IsContactSpinClass X.orientation α s ∨ c s = 0) ∧
      ∀ s, (Nonempty (ContactDiagram X α s) ↔ IsContactSpinClass X.orientation α s) ∧
        ∀ D D' : ContactDiagram X α s, Nonempty D.vertex.diagram.Orientations ∧
          ∀ o : D.vertex.diagram.Orientations, ∃ o' c, ∀ c',
            (IsSignedContactElement D o c' ↔ c' = c) ∧
              (IsSignedContactElement D' o' c' ↔ c' = c)) ∧
    ∀ α α', IsContactIsotopic X.orientation α α' →
      (∀ c c' : ⨁ s, FloerLimit X' hat s,
        IsContactElement X α c → IsContactElement X α' c' → c = c') ∧
      ∀ s, (IsContactSpinClass X.orientation α s ↔ IsContactSpinClass X.orientation α' s) ∧
        ∀ (D : ContactDiagram X α s) (D' : ContactDiagram X α' s)
          (o : D.vertex.diagram.Orientations), ∃ o' c, ∀ c',
            (IsSignedContactElement D o c' ↔ c' = c) ∧
              (IsSignedContactElement D' o' c' ↔ c' = c) := by
  have H := hasCarriedDiagrams X.orientation X.basepoint
  refine ⟨fun α hα => ⟨exists_isContactElement hα (H α), fun s => ⟨nonempty_contactDiagram_iff hα,
    fun D D' => ⟨D.vertex.diagram.nonempty_orientations, exists_isSignedContactElement
      (keepsClasses_of_isContactDiagram hα D.isContactDiagram D'.isContactDiagram)⟩⟩⟩,
    fun α α' hi => ?_⟩
  obtain ⟨hα, hα'⟩ : IsContactForm X.orientation α ∧ IsContactForm X.orientation α' := by
    obtain ⟨-, -, A, -, hA, hA0, hA1⟩ := hi
    exact ⟨hA0 ▸ hA 0, hA1 ▸ hA 1⟩
  have hD := FloerTheory.ContactIsotopy.isContactDiagram_iff hi
  have hs (s : X.SpinClass) :
      IsContactSpinClass X.orientation α s ↔ IsContactSpinClass X.orientation α' s := by
    rw [← nonempty_contactDiagram_iff hα, ← nonempty_contactDiagram_iff hα']
    exact ⟨fun ⟨D⟩ => ⟨D.vertex, D.generator, (hD _ _).1 D.isContactDiagram⟩,
      fun ⟨D⟩ => ⟨D.vertex, D.generator, (hD _ _).2 D.isContactDiagram⟩⟩
  refine ⟨fun c c' hc hc' => ?_, fun s => ⟨hs s, fun D D' => exists_isSignedContactElement
    (keepsClasses_of_isContactDiagram hα D.isContactDiagram ((hD _ _).2 D'.isContactDiagram))⟩⟩
  obtain ⟨c₀, h₀, -⟩ := exists_isContactElement hα (H α)
  exact ((h₀ c).1 hc).trans ((h₀ c').1 ((isContactElement_iff hi c').2 hc')).symm

end HeegaardFloer
