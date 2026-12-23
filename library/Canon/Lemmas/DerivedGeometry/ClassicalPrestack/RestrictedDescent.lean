import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleConerve
import Canon.Lemmas.InfinityCat.LocalOverPullback

/-!
# Derived stacks restricted to algebras have classical descent

The restriction of a derived stack along the discrete embedding of commutative algebras satisfies
descent along étale coverings, given that the embedding takes their Čech conerves to augmented
Čech conerves of étale faithfully flat edges.

## Main result

* `DerivedGeometry.hasClassicalEtaleDescent_restriction`.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **The restriction of a derived stack to algebras has étale descent.** -/
theorem hasClassicalEtaleDescent_restriction {Y : Over (animatedAlgebras k)}
    (hY : IsDerivedStack Y)
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k)) :
    HasClassicalEtaleDescent
      (Over.mk (pullback.snd Y.hom (animatedAlgebras.ofAlgebraFunctor k))) := by
  intro F hF
  obtain ⟨A, B, f, he, hf, hX⟩ := hconerve F hF
  exact (IsLocalOver.pullback_iff _ _ _).2 (hY.2.2 A B f he hf _ hX)

end DerivedGeometry
