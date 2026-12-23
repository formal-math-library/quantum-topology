/-
The signature of a morphism of 4-dimensional relative 2-handlebodies.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Kirby.DiagramSignature
import Canon.Lemmas.Kirby.SignatureInvariance

/-!
# The signature of a relative 2-handlebody

The signature of a diagram of a Kirby tangle is unchanged by 2-deformations, so it is a function
of the morphisms of `Kirby.HandlebodyCat`.

## Main definitions

* `Kirby.HandlebodyCat.signature W`: the signature of the 2-handlebody `W`.
-/

open CategoryTheory

noncomputable section

namespace Kirby.HandlebodyCat

/-- The signature `σ(W)` of a relative 2-handlebody: the signature of the intersection form on the
second homology of its 4-manifold.  `Kirby.HandlebodyCat.exists_intersectionForm_signature` proves
this for every 4-manifold built of 1-handles and 2-handles whose Kirby tangle is `W`.  The signature
is read on any Kirby diagram of `W`, all giving the same value.

See more: bbrp-algebraic-presentation-4 p.41 -/
def signature {X Y : HandlebodyCat} (W : X ⟶ Y) : ℤ :=
  Quotient.liftOn (tangle W) KirbyDiagram.signature fun _ _ h => h.signature_eq

theorem signature_ofTangle {X Y : HandlebodyCat} {W : X ⟶ Y}
    {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)} (h : tangle W = KirbyTangleCat.homMk D) :
    signature W = D.signature := by
  rw [signature, h]
  rfl

end Kirby.HandlebodyCat

end
