import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.ENat.Basic
import Mathlib.Logic.Relation
import Mathlib.Topology.Category.TopCat.Basic

universe u v w v₁ v₂ u₁ u₂

open CategoryTheory Topology

namespace TopCat

/-- A space `X` is an `n`-type (`n`-truncated) if its homotopy groups `πₖ(X, x)` are trivial for
all `k > n` and all basepoints `x`; `n = ⊤` imposes nothing, and the empty space is an `n`-type
for every `n`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.1,
unnumbered.
Catalogue: qt-def-homotopy-hypothesis-2. -/
def IsNType (n : ℕ∞) (X : TopCat.{u}) : Prop :=
  ∀ k : ℕ, n < k → ∀ x : X, Subsingleton (π_ k X x)

/-- The category of `n`-types: the full subcategory of `TopCat` on the `n`-types, all continuous
maps between them.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.1,
unnumbered.
Catalogue: qt-def-homotopy-hypothesis-2. -/
abbrev NType (n : ℕ∞) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := TopCat.{u}) (IsNType n)

/-- The weak equivalences of the homotopy theory of `n`-types: the weak homotopy equivalences
(bijective on `π₀` and on every `πₖ(X, x)`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.1,
unnumbered.
Catalogue: qt-def-homotopy-hypothesis-2. -/
def NType.weakEquivalences (n : ℕ∞) : MorphismProperty (NType.{u} n) :=
  fun _ _ f ↦ (TopCat.Hom.hom ((ObjectProperty.ι _).map f)).IsWeakHomotopyEquiv

end TopCat

namespace CategoryTheory.MorphismProperty

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Relative categories `(C, W₁)` and `(D, W₂)` are equivalent homotopy theories (homotopy
equivalent relative categories): there are functors `F : C ⥤ D` and `G : D ⥤ C` preserving weak
equivalences such that `F ⋙ G` and `G ⋙ F` are joined to the identity functors by finite zigzags
of natural transformations whose components are weak equivalences.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.1,
unnumbered.
Catalogue: qt-def-homotopy-hypothesis-2. -/
def HomotopyEquivalent (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) : Prop :=
  ∃ (F : C ⥤ D) (G : D ⥤ C), W₁ ≤ W₂.inverseImage F ∧ W₂ ≤ W₁.inverseImage G ∧
    Relation.EqvGen (fun F₁ F₂ : C ⥤ C ↦ ∃ α : F₁ ⟶ F₂, ∀ X, W₁ (α.app X)) (F ⋙ G) (𝟭 C) ∧
    Relation.EqvGen (fun G₁ G₂ : D ⥤ D ↦ ∃ α : G₁ ⟶ G₂, ∀ Y, W₂ (α.app Y)) (G ⋙ F) (𝟭 D)

end CategoryTheory.MorphismProperty

namespace CategoryTheory

/-- The homotopy hypothesis in dimension `n` for a model `(G, W)` of `n`-groupoids: `(G, W)` is
an equivalent homotopy theory to the `n`-types in `TopCat.{u}` with the weak homotopy
equivalences.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27.1,
unnumbered.
Catalogue: qt-def-homotopy-hypothesis-2. -/
def HomotopyHypothesis (n : ℕ∞) {G : Type w} [Category.{v} G] (W : MorphismProperty G) : Prop :=
  W.HomotopyEquivalent (TopCat.NType.weakEquivalences.{u} n)

end CategoryTheory
