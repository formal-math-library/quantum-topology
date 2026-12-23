/-
The independence of the contact class from the compatible open book: statement.
-/
import Canon.FloerApplications.ContactIndependence

/-!
# Independence of the contact class from the open book

The class of an open book with connected binding and pages of genus at least two is an element of
the hat group over the integers of `-Y` up to sign, the direct limit of the groups of the diagrams
of `-Y` with a chosen point.

## Main statement

* `FarFloer.ContactIndependence.openBookClass_eq`: all such open books that support one contact
  structure give one class.
-/

open scoped Manifold ContDiff Polynomial

namespace FarFloer.ContactIndependence

open HeegaardFloer FloerAnalysis StatementNotions

/-- **Independence of the contact class from the compatible open book.**  Let `α` define a
positive contact structure on the closed oriented three-manifold `Y` with a point `w`.  There is
one element `c` of `ĤF(-Y; ℤ)/{±1}`, in the summand of the canonical `Spin^c` structure `s` of the
contact structure, that is the class of every open book with connected binding and pages of genus at
least two that supports the structure, with `w` off the binding.  Here such a book has page-framed
surgeries on its binding, with closed fibres of the genus of the page; on each diagram of `-Y₀`, for
orientations in the canonical class, the group `HF⁺(-Y₀, k)` over `ℤ` is infinite cyclic and the
homogeneous class over a generator exists and is unique up to sign; and for each surgery the image of
that class under the two-handle turned around is `c`, whatever the diagrams.

Catalogue: qt-thm-w-independence-of-the-ozsvathszabo-contact-class-f
Convention: Y is connected, as binding and pages make it; what the text takes as given is asserted to exist; for two books the point `w` is taken off both bindings.
First proved or stated (we believe): Ozsváth, Szabó (2002), Heegaard Floer homologies and contact structures. -/
theorem openBookClass_eq (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (_hα : Manifold3.IsContactForm X.orientation α) :
    ∃ (s : X.SpinClass) (c : SignedFloerLimit (reversedBased X.orientation X.basepoint) s),
      ∀ (K : Knot.Link (𝓡 3) X.carrier 1) (π : X.carrier → ℂ) (g : ℕ),
        Manifold3.IsSupportingOpenBook X.orientation α K π → 2 ≤ g →
        Surface.IsOfType ↥({q | π q = 1} \ Set.range (K 0)) g 0 1 →
        X.basepoint ∉ Set.range (K 0) →
        Nonempty (BindingSurgery X K π) ∧
        ∀ S : BindingSurgery X K π,
          Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0 ∧
          (∀ (n₀ : FloerVertex (reversedBased S.result.orientation S.result.basepoint)
                ⟨{0}, .inl rfl⟩ S.canonicalClass)
              (o₀ : n₀.diagram.Orientations),
            n₀.diagram.IsCanonicalOrientation o₀ S.canonicalClass →
            Nonempty (n₀.diagram.integralHomology o₀ n₀.path ⟨Set.Ici 0, .inr (.inl rfl)⟩
                (n₀.diagram.spinGenerators S.canonicalClass) ≃+ ℤ) ∧
              ∃ a : n₀.diagram.integralHomology o₀ n₀.path ⟨{0}, .inl rfl⟩
                  (n₀.diagram.spinGenerators S.canonicalClass),
                ∀ b, b = a ∨ b = -a ↔ n₀.diagram.IsHomogeneousGenerator o₀ n₀.path
                  (n₀.diagram.spinGenerators S.canonicalClass) b) ∧
          IsOpenBookClass α S c :=
  sorry

end FarFloer.ContactIndependence
