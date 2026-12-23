/-
An example that seems to contradict the independence of the contact class from the open book.
-/
import Canon.FloerApplications.ContactIndependence.Statements
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.SphereBooks

/-!
# An example on the contact class and the open book

The printed claim is that the image `F̂_W(c₀)` of the homogeneous class `c₀` of the fibred manifold
under the map of the two-handle turned around is, up to sign, the same for all open books of one
contact structure with connected binding and pages of genus at least two.

**The witness.**  Let `K` be the binding of an open book of the three-sphere with pages of genus
`g ≥ 2` that supports a contact structure with nonzero class.  One more twist along the boundary of
the page gives an open book of an integral homology sphere `X`, with binding `K'`.  The surgeries on
`K` and `K'` that are framed by the page have one result `Y₀`.  The class `c = F̂_W(c₀)` of the new
book is not homogeneous: the group `ĤF(-X)` is graded by the integers, but `ĤF(-Y₀, k)` only modulo
`2 g - 2`, and `c` has nonzero parts in two degrees that differ by `2 g - 2`.  One sees them in the
three-sphere: the handles from `-Y₀` to `-X` and on to the sphere make up the handle on `K`, blown
up at a point, and both basic classes of the blow-up carry `c₀` to the nonzero class of the old
book.

Every contact structure has supporting open books with connected binding and pages of any large
genus `g'`.  The class of such a book is homogeneous modulo `2 g' - 2`, and for `g' > g` the class
`c` is not.

## Main results

* `FarFloer.ContactIndependence.openBookClass_eq_refuted`: an example that seems to
  contradict the printed claim, which an expert has yet to check.
-/

open scoped Manifold ContDiff Polynomial

namespace FarFloer.ContactIndependence

open HeegaardFloer FloerAnalysis StatementNotions

/-- **An example that seems to contradict the printed claim**, which an expert has yet to check.  Read
as the image of the homogeneous class under the whole map of the two-handle, the contact class
depends on the open book.  This is the negation of
`FarFloer.ContactIndependence.openBookClass_eq`.

Route: an open book of the three-sphere with one more twist (`exists_twistedSphere`); the modulus
of its class divides `2 g - 2` (`FurtherProofs.OpenBook.dvd_of_twistedSurgery`), while that of a
book with pages of genus `g'` is a multiple of `2 g' - 2`
(`FurtherProofs.OpenBook.hasHomogeneousTriple_of_eq`). -/
theorem openBookClass_eq_refuted : ¬ ∀ (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (_hα : Manifold3.IsContactForm X.orientation α),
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
  FurtherProofs.OpenBook.not_openBookClass_eq

end FarFloer.ContactIndependence
