/-
The oriented three-dimensional bordism bicategory is presented by the anomaly-free modular
presentation.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# The bordism bicategory and the anomaly-free modular presentation

* `BordismB.BordismBicat.exists_equivalence_free_anomalyFreeModularPresentation`: the bicategory
  of oriented bordisms of dimensions one, two and three is equivalent, as a symmetric monoidal
  bicategory, to the free symmetric monoidal bicategory on the anomaly-free modular
  presentation.
-/

open CategoryTheory Bicategory

namespace BordismB

namespace BordismBicat

/-- The oriented bordism bicategory of dimensions one, two and three is presented by the
anomaly-free modular presentation `O`: there is a free symmetric monoidal bicategory generated
by `O`, and for every such free bicategory `F` there is a symmetric monoidal homomorphism from `F`
to the bordism bicategory (closed oriented 1-manifolds, oriented surfaces between them, classes
of oriented 3-manifolds with corners between those) which is an equivalence of symmetric monoidal
bicategories.

Catalogue: qt-thm-bord-or-1-2-3-is-symmetric-monoidally-equivalent-to-f-o
First proved or stated (we believe): Bartlett, Douglas, Schommer-Pries, Vicary (2014), Extended 3-dimensional bordism as the theory of modular objects [stated, conditional on an unpublished paper]; Haïoun (2024), Defining extended TQFTs via handle attachments [part of the proof]; Sytilidis (2025), On surgery presentations of bordism bicategories [thesis, part of the proof]. -/
theorem exists_equivalence_free_anomalyFreeModularPresentation :
    (∃ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F) ∧
      ∀ F : SymMonBicat.{0, 0, 0}, anomalyFreeModularPresentation.{0}.IsFree F →
        ∃ H : SymmetricMonoidalHomomorphism F (BordismBicat 1), H.IsEquivalence :=
  sorry

end BordismBicat

end BordismB
