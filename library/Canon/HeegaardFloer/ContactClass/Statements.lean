/-
The isotopy invariance of the contact class: statement.
-/
import Canon.Manifold3.ContactSpinClass
import Canon.StatementNotions.ContactElement
import Canon.StatementNotions.SignedContactElement

/-!
# Isotopy invariance of the contact class

The contact class lives in the hat group of `-Y` with a chosen point, the direct limit of the groups
of the diagrams of `(-Y, w)`.  Over the integers the diagrams have systems of coherent orientations
and the isomorphisms between their groups are determined up to sign, so the contact class is an
element up to sign.

## Main statement

* `HeegaardFloer.contactClass_eq_of_isContactIsotopic`: the classes of isotopic structures are
  equal over the field with two elements and equal up to sign over the integers.
-/

open scoped DirectSum

namespace HeegaardFloer

open FloerAnalysis Manifold3 StatementNotions

/-- **Isotopy invariance of the contact class.**  Let `X = (Y, w)` be a closed connected oriented
three-manifold with a point.

Over the field with two elements every positive contact structure of `Y` has exactly one contact
class in `ĤF(-Y, w)`, whatever the supporting open book, the arcs and the analytic data; it lies in
the summand of the `Spin^c` structure of the contact structure, and isotopic contact structures have
the same class.

Over the integers a contact structure has contact diagrams in its `Spin^c` structure and in no other
one.  Such a diagram has systems of coherent orientations, and for each of them exactly one contact
class up to sign.  Isotopic contact structures have the same `Spin^c` structure, and any other
contact diagram, also one of an isotopic contact structure, has the same class for some system of
orientations.

Catalogue: qt-thm-w-isotopy-invariance-of-the-ozsvathszabo-contact-c
Convention: the well-definedness that the text takes as given is asserted; ĤF is formed at a point `w`, as the direct limit over the Heegaard pairs of `(-Y, w)`; over ℤ its elements are taken up to sign and for all systems of orientations together.
First proved or stated (we believe): Ozsváth, Szabó (2002), Heegaard Floer homologies and contact structures; Honda, Kazez, Matić (2006), On the contact class in Heegaard Floer homology; Hedden, Tovstopyat-Nelip (2022), On naturality of the Ozsváth–Szabó contact invariant. -/
theorem contactClass_eq_of_isContactIsotopic (X : BasedThreeManifold) :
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
              (IsSignedContactElement D' o' c' ↔ c' = c) :=
  sorry

end HeegaardFloer
