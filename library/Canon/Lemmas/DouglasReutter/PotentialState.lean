import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.GradedWords.CopiesPrefusion
import Canon.Lemmas.Bicategory.GradedWords.Lines

/-!
# The state of a potential in graded 2-vector spaces

In the 2-category of 2-vector spaces graded by a group `Q`, a function `φ` on the vertices of a
complex gives a state: an edge `(x, y)` carries the degree `(φ x)⁻¹ * φ y` and a triangle the
line.  Different edges can so carry different objects, which the states of lines of the
2-category with one object cannot show.

## Main definitions

* `DouglasReutter.potentialState`: the state of a potential.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe u v u₁

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {Q : Type u} [Group Q] {k : Type v} [Field k] {V : Type u₁} [LinearOrder V]

/-- The state of the full simplex on `V` in the 2-vector spaces graded by `Q` whose object on
the edge `(x, y)` is the degree `(φ x)⁻¹ * φ y`. -/
def potentialState (b : Bichar PUnit.{1} k) (φ : V → Q) :
    State (Copies.semistrict (MonoidHom.id Q) b) (⊤ : PreAbstractSimplicialComplex V) where
  obj e := ⟨(φ e.1.1)⁻¹ * φ e.1.2⟩
  hom t := Copies.ofEq
    (show (φ t.1.1)⁻¹ * φ t.1.2.1 * ((φ t.1.2.1)⁻¹ * φ t.1.2.2) = (φ t.1.1)⁻¹ * φ t.1.2.2 by
      rw [mul_assoc, mul_inv_cancel_left])
    (line PUnit.unit)
  isSimple_obj _ := Copies.isSimple _
  simple_hom _ := Copies.simple_ofEq_line _ _

/-- The object of the state of a potential on an edge. -/
theorem potentialState_obj (b : Bichar PUnit.{1} k) (φ : V → Q)
    (e : (⊤ : PreAbstractSimplicialComplex V).OrdEdge) :
    ((potentialState b φ).obj e).as = (φ e.1.1)⁻¹ * φ e.1.2 :=
  rfl

end DouglasReutter
