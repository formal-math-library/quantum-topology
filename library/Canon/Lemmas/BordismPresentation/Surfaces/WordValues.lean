/-
Every object of the bordism bicategory is equivalent to the value of a word in the circle.
-/
import Canon.Lemmas.BordismPresentation.Surfaces.Words
import Canon.Lemmas.Bordism.Oriented.BordismData

/-!
# Closed one-manifolds are equivalent to values of words

The cylinders of an orientation-preserving diffeomorphism and of its inverse form an equivalence
of the oriented bordism bicategory.  Every closed oriented one-manifold is diffeomorphic to a
disjoint union of circles, so every object of `BordismBicat 1` is equivalent to the value of a
binary word in the circle.

## Main results

* `BordismPresentation.nonempty_equivalence_of_tight`: diffeomorphic manifolds are equivalent
  objects.
* `BordismPresentation.exists_nonempty_equivalence_evalWord`: every object is equivalent to the
  value of a word.
-/

open CategoryTheory Bicategory BordismB Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation

/-- Objects of the bordism bicategory whose manifolds are diffeomorphic, with orientations
preserved, are equivalent: the cylinders of the diffeomorphism and of its inverse are inverse up
to isomorphism. -/
theorem nonempty_equivalence_of_tight {m : ℕ} {X Y : CobBicat m} (φ : Tight X Y) :
    Nonempty (Bicategory.Equivalence (B := (BordismBicat m).carrier) X Y) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (B := (BordismBicat m).carrier)
    (cancelMarks (Tight.trans_symm φ)).symm (cancelMarks (Tight.symm_trans φ))⟩

/-- **Every closed oriented one-manifold is equivalent to a word of circles.**  If the one
generator has the circle as value, every object of the oriented bordism bicategory is equivalent
to the value of a binary word. -/
theorem exists_nonempty_equivalence_evalWord {o : PUnit.{1} → (BordismBicat 1).carrier}
    (ho : o PUnit.unit = (circle : ClosedOrientedManifold 1)) (X : (BordismBicat 1).carrier) :
    ∃ w : FreeMonoidalCategory PUnit.{1},
      Nonempty (Bicategory.Equivalence ((BordismBicat 1).evalWord o w) X) := by
  obtain rfl : o = fun _ => (circle : ClosedOrientedManifold 1) := funext fun _ => ho
  obtain ⟨k, φ, d, hd, -⟩ := Surfaces.exists_isGeometric_circlesWord X
  exact ⟨Surfaces.circlesWord k, nonempty_equivalence_of_tight (⟨d, hd⟩ :
    Tight (CobBicat.of (Surfaces.circles (Surfaces.circlesWord k))) X)⟩

end BordismPresentation
