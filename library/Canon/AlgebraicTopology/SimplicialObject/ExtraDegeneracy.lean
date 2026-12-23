/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/ExtraDegeneracy.lean
  Copyright (c) 2022 Joël Riou. Authors: Joël Riou
-/
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialObject.Op
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type u} [Category.{v} C]

/-- The reversal of an augmented simplicial object: the simplicial object `X ∘ rev`, where
`rev : Δ → Δ` reverses the order of each `[n]`, with the same augmentation. Its face `dᵢ` is
`d_{n-i}` of `X` and its degeneracy `sᵢ` is `s_{n-i}` of `X`.
Original citation: Riehl, Categorical Homotopy Theory, §4.5.
See more: Lurie, Kerodon, Remark 1.4.2.3 (Tag 003P).
See more: Schwede, Symmetric spectra, §3, unnumbered (p. 429).
Catalogue: ht-def-extra-degeneracy-contracting-homotopy. -/
def rev (X : SimplicialObject.Augmented C) : SimplicialObject.Augmented C where
  left := SimplicialObject.opFunctor.obj X.left
  right := X.right
  hom :=
    { app n := X.hom.app n
      naturality _ _ f := X.hom.naturality (SimplexCategory.rev.map f.unop).op }

@[simp] lemma rev_left (X : SimplicialObject.Augmented C) :
    X.rev.left = SimplicialObject.opFunctor.obj X.left := rfl

@[simp] lemma rev_right (X : SimplicialObject.Augmented C) : X.rev.right = X.right := rfl

@[simp] lemma rev_hom_app (X : SimplicialObject.Augmented C) (n : SimplexCategoryᵒᵖ) :
    X.rev.hom.app n = X.hom.app n := rfl

/-- A forwards contracting homotopy (extra degeneracy `s_{n+1} : Xₙ → Xₙ₊₁`, `n ≥ -1`) of an
augmented simplicial object `X`: a backwards contracting homotopy (Mathlib's `ExtraDegeneracy`,
the maps `s₋₁`) of the reversed augmented simplicial object `X.rev`.
Original citation: Riehl, Categorical Homotopy Theory, §4.5.
See more: Dugger, A primer on homotopy colimits, §3.10, Definition 3.11; Stevenson, Décalage and Kan's
simplicial loop group functor, arXiv:1112.0474, Definition 3; Shulman, Homotopy limits and colimits
and enriched homotopy theory, arXiv:math/0610194.
See more: Schwede, Symmetric spectra, §3, unnumbered (used in the statement of Proposition 3.7).
Catalogue: ht-def-extra-degeneracy-contracting-homotopy. -/
abbrev ForwardsExtraDegeneracy (X : SimplicialObject.Augmented C) : Type v :=
  ExtraDegeneracy X.rev

/-- A sinklike contracting homotopy of an augmented simplicial object `X → X₋₁`: maps
`S : Xₙ → Xₙ₊₁` for `n ≥ -1` (the map `s'` in degree `-1`, `s n` in degree `n ≥ 0`) such that,
for `a ∈ Xₙ`, `dᵢ(Sa) = S(dᵢa)` for `0 ≤ i ≤ n`, `d_{n+1}(Sa) = a`, and `S(sᵢa) = sᵢ(Sa)` for
`0 ≤ i ≤ n`; here `d₀ : X₀ → X₋₁` is the augmentation. Laws are written in diagrammatic order.
See more: Dugger, A primer on homotopy colimits, Definition 3.11.
Catalogue: ht-def-contracting-homotopy. -/
structure SinklikeContractingHomotopy (X : SimplicialObject.Augmented C) where
  /-- `S : X₋₁ → X₀`. -/
  s' : X.right ⟶ X.left _⦋0⦌
  /-- `S : Xₙ → Xₙ₊₁` for `n ≥ 0`. -/
  s : ∀ n : ℕ, X.left _⦋n⦌ ⟶ X.left _⦋n + 1⦌
  /-- `d₀(Sa) = a` for `a ∈ X₋₁` (the case `d_{n+1}(Sa) = a`, `n = -1`). -/
  s'_comp_ε : s' ≫ X.hom.app (op ⦋0⦌) = 𝟙 X.right
  /-- `d₀(Sa) = S(d₀a)` for `a ∈ X₀`, where `d₀ a` is the augmentation. -/
  s₀_comp_δ₀ : s 0 ≫ X.left.δ 0 = X.hom.app (op ⦋0⦌) ≫ s'
  /-- `d_{n+1}(Sa) = a` for `a ∈ Xₙ`, `n ≥ 0`. -/
  s_comp_δ_last : ∀ n : ℕ, s n ≫ X.left.δ (Fin.last (n + 1)) = 𝟙 _
  /-- `dᵢ(Sa) = S(dᵢa)` for `a ∈ Xₙ₊₁`, `0 ≤ i ≤ n + 1`. -/
  s_comp_δ : ∀ (n : ℕ) (i : Fin (n + 2)),
    s (n + 1) ≫ X.left.δ i.castSucc = X.left.δ i ≫ s n
  /-- `S(sᵢa) = sᵢ(Sa)` for `a ∈ Xₙ`, `0 ≤ i ≤ n`. -/
  s_comp_σ : ∀ (n : ℕ) (i : Fin (n + 1)),
    s n ≫ X.left.σ i.castSucc = X.left.σ i ≫ s (n + 1)

end CategoryTheory.SimplicialObject.Augmented

namespace TopCat

/-- The Čech complex `Č(f)` of a map of spaces `f : X → Y`: the simplicial space with
`Č(f)ₙ = X ×_Y ⋯ ×_Y X` (`n + 1` factors), face `dᵢ` omitting the `i`-th coordinate, degeneracy
`sⱼ` repeating the `j`-th, augmented over `Y` by `f`. It is Mathlib's augmented Čech nerve of
the arrow `f` in `TopCat`.
See more: Dugger, A primer on homotopy colimits, Example 3.14.
Catalogue: ht-con-ech-complex-ech-nerve. -/
noncomputable abbrev cechComplex {X Y : TopCat.{u}} (f : X ⟶ Y) :
    SimplicialObject.Augmented TopCat.{u} :=
  (Arrow.mk f).augmentedCechNerve

end TopCat
