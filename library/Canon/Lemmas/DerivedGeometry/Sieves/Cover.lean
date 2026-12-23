import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.Sieves.Basic

/-!
# The covering sieves of derived stacks

The sieves that test whether a prestack is a derived stack are those of an étale faithfully flat
arrow out of an animated algebra and those of the legs of a finite product with that algebra at
its vertex, the empty sieve among them when that algebra is the empty product.

## Main definitions

* `DerivedGeometry.IsEtaleCover`: the covering sieves on an animated algebra.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A covering sieve on `b`: the sieve of an étale faithfully flat arrow out of `b`, or that of the
legs of a finite product diagram with vertex `b`. -/
def IsEtaleCover (b : (animatedAlgebras k) _⦋0⦌) (R : (slice b).Subcomplex) : Prop :=
  (∃ v : (slice b) _⦋0⦌, animatedAlgebras.IsEtale (sliceEdge v).edge ∧
      animatedAlgebras.IsFaithfullyFlat (sliceEdge v).edge ∧ R = sieve fun _ : Unit => v) ∨
  ∃ (n : ℕ) (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k)
      (v : ULift.{u + 1} (Fin n) → (slice b) _⦋0⦌), IsProductDiagram F ∧
    F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) = b ∧
    (∀ i, (sliceEdge (v i)).edge = (productLeg F i).edge) ∧ R = sieve v

/-- Covering sieves are left fibrations over the arrows. -/
theorem IsEtaleCover.leftFibrations_ι {b : (animatedAlgebras k) _⦋0⦌} {R : (slice b).Subcomplex}
    (h : IsEtaleCover b R) : leftFibrations R.ι := by
  have := animatedAlgebras.quasicategory k
  rcases h with ⟨v, -, -, rfl⟩ | ⟨n, F, v, -, -, -, rfl⟩ <;>
    exact leftFibrations_sieve_ι _

end DerivedGeometry

end
