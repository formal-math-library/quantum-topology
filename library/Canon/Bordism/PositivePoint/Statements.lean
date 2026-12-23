/-
Oriented extended field theories of dimension two are classified by Calabi–Yau objects.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.PositivePoint
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauValue
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.UniqueSerreTrivialisation
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Oriented extended field theories of dimension two and Calabi–Yau objects

* `BordismB.exists_equivalence_symBicat_calabiYauBicategory`: for every symmetric monoidal
  bicategory `C`, the bicategory of symmetric monoidal homomorphisms from the oriented bordism
  bicategory of dimensions zero, one and two to `C` is equivalent to the bigroupoid of
  Calabi–Yau objects of `C`, by the value on the positive point.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

namespace BordismB

/-- The oriented cobordism hypothesis in dimension two: the oriented fully extended field
theories of dimension two with values in a symmetric monoidal bicategory `C` are classified by
the Calabi–Yau objects of `C`, through their value on the positive point.

Let `B` be the oriented bordism bicategory of dimensions zero, one and two (finite sets of
signed points, oriented 1-dimensional bordisms between them and classes of oriented 2-dimensional
bordisms with corners between those, under disjoint union).  Its positive point `pt₊` is fully
dualizable and has a unique trivialisation of its Serre automorphism, the one which `B` carries:
for every choice of the duality data there is exactly one.  So Calabi–Yau objects `P` of `B` on
`pt₊` exist, and each is `pt₊` with a choice of duality data and that trivialisation.

For such a `P` and every symmetric monoidal bicategory `C`, the symmetric monoidal homomorphisms
`B → C`, their transformations and their modifications form a bicategory, and its evaluation at
`pt₊` is a homomorphism `Φ` to the bigroupoid `CY(C)` of Calabi–Yau objects of `C`, which is an
equivalence of bicategories.  Here `Φ` is specified on all cells:

* it sends a homomorphism `Z` to the value `(Z pt₊, λ_Z)`, where `λ_Z` is the image under `Z` of
  the trivialisation of `P`, composed with the comparison `S_{Z pt₊} ≅ Z S_{pt₊}`;
* it sends a transformation and a modification to their components at `pt₊`;
* its comparisons for identities and composites are identity 2-cells.

The equalities of cells are between cells of `C` whose sources and targets are equal by the first
clause.

Catalogue: qt-thm-newst-145
Convention: the trivialisation of the positive point is the unique one for the duality data, which are arbitrary; `λ_Z` is formed with the images of these data under the constraints of `Z`.
First proved or stated (we believe): Lurie (2009), On the classification of topological field theories [stated with proof sketch]; Schommer-Pries (2009), The classification of two-dimensional extended topological field theories [presentation used in the proof]; Hesse (2017), Group actions on bicategories and topological quantum field theories [first proof of the two-dimensional form]. -/
theorem exists_equivalence_symBicat_calabiYauBicategory :
    (BordismBicat 0).HasUniqueSerreTrivialisation point ∧
      (∃ P : (BordismBicat 0).CalabiYauObject, P.dual.pair.left = point) ∧
      ∀ P : (BordismBicat 0).CalabiYauObject, P.dual.pair.left = point →
        ∀ C : SymMonBicat.{w, v, u},
          ∃ Φ : Pseudofunctor (SymmetricMonoidalHomomorphism (BordismBicat 0) C)
              C.CalabiYauObject,
            Φ.IsEquivalence ∧
              (∀ Z : SymmetricMonoidalHomomorphism (BordismBicat 0) C,
                Φ.obj Z = Z.calabiYauValue P) ∧
              (∀ {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 0) C}
                (θ : SymmetricMonoidalTransformation Z Z'),
                HEq (Φ.map θ).1 (θ.app P.dual.pair.left)) ∧
              (∀ {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 0) C}
                {θ θ' : SymmetricMonoidalTransformation Z Z'} (m : θ.Modification θ'),
                HEq (Φ.map₂ m).hom (m.app P.dual.pair.left)) ∧
              (∀ Z : SymmetricMonoidalHomomorphism (BordismBicat 0) C,
                HEq (Φ.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj P.dual.pair.left)))) ∧
              ∀ {Z Z' Z'' : SymmetricMonoidalHomomorphism (BordismBicat 0) C}
                (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
                HEq (Φ.mapComp θ θ').hom.hom
                  (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) :=
  sorry

end BordismB
