import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelModel
import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated

universe v u v₁ u₁

open CategoryTheory Limits HomotopicalAlgebra

namespace SymmetricSequence

variable (C : Type u) [Category.{v} C]

/-- The positive level equivalences: maps `f` of symmetric sequences in `C` (the underlying
sequences of symmetric spectra in `C`) with `fₙ : Xₙ ⟶ Yₙ` a weak equivalence of `C` for every
`n > 0`; `f₀` is arbitrary.
See more: Schwede, Symmetric spectra, Definition 3.10 (first bullet).
Catalogue: ht-def-positive-level-equivalence. -/
def positiveLevelEquivalences [CategoryWithWeakEquivalences C] :
    MorphismProperty (SymmetricSequence C) :=
  HomotopicalAlgebra.levelWeakEquivalences fun n : {n : ℕ // 0 < n} => eval C n.1

/-- The positive level fibrations: maps `f` of symmetric sequences in `C` with `fₙ : Xₙ ⟶ Yₙ` a
fibration of `C` (forgetting the `Σₙ`-action) for every `n > 0`; `f₀` is arbitrary.
See more: Schwede, Symmetric spectra, Definition 3.10 (second bullet).
Catalogue: ht-def-positive-level-fibration. -/
def positiveLevelFibrations [CategoryWithFibrations C] :
    MorphismProperty (SymmetricSequence C) :=
  HomotopicalAlgebra.levelFibrations fun n : {n : ℕ // 0 < n} => eval C n.1

section Strict

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C]
  [HasPullbacks C] [∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), HasLimitsOfShape (SingleObj H) C]
  [SimplicialCategory C]

/-- The positive strict fibrations (for `E n = EΣₙ`): maps `f` of symmetric sequences in `C` with
`fₙ : Xₙ ⟶ Yₙ` a mixed `Σₙ`-fibration, i.e. a strict fibration of `Σₙ`-objects in `C`
(`Action.strictFibrations` relative to `E n`), for every `n > 0`; `f₀` is arbitrary.
See more: Schwede, Symmetric spectra, Definition 3.10 (third bullet).
Catalogue: ht-def-positive-strict-fibration. -/
def positiveStrictFibrations (E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))) :
    MorphismProperty (SymmetricSequence C) := fun _ _ f =>
  ∀ n, 0 < n → Action.strictFibrations C _ (E n) ((levelAction C n).map f)

end Strict

variable {C} {Sp : Type u₁} [Category.{v₁} Sp] (U : Sp ⥤ SymmetricSequence C)

/-- The positive projective cofibrations of `Sp` (meant: symmetric spectra in `C`, `U` the
underlying symmetric sequence): the projective cofibrations (maps with the left lifting property
in `Sp` against every level acyclic fibration) whose level `0` part `f₀ : X₀ ⟶ Y₀` is an
isomorphism of `C`.
See more: Schwede, Symmetric spectra, Definition 3.10 (fourth bullet).
Catalogue: ht-def-positive-projective-cofibration. -/
def positiveProjectiveCofibrations [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] :
    MorphismProperty Sp :=
  levelProjectiveCofibrations (fun n : ℕ => U ⋙ eval C n) ⊓
    (MorphismProperty.isomorphisms C).inverseImage (U ⋙ eval C 0)

/-- The positive projective level acyclic cofibrations: the positive projective cofibrations
that are positive level equivalences. (Schwede: exactly the `f` with `f₀` an isomorphism and
every latching map `νₙ f`, `n > 0`, an acyclic cofibration of the weak model structure on
`Σₙ C`.)
See more: Schwede, Symmetric spectra, Definition 3.10, closing sentence.
Catalogue: ht-def-characterization-of-positive-level-acyclic-cofibrations. -/
def positiveProjectiveLevelAcyclicCofibrations [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations C] : MorphismProperty Sp :=
  positiveProjectiveCofibrations U ⊓ (positiveLevelEquivalences C).inverseImage U

section Flat

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C]
  [HasPullbacks C] [∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), HasLimitsOfShape (SingleObj H) C]
  [SimplicialCategory C]

/-- The positive flat cofibrations of `Sp` (for `E n = EΣₙ`): the flat cofibrations, here the maps
with the left lifting property in `Sp` against every strict fibration that is a level
equivalence, whose level `0` part `f₀ : X₀ ⟶ Y₀` is an isomorphism of `C`.
See more: Schwede, Symmetric spectra, Definition 3.10 (fifth bullet).
Catalogue: ht-def-positive-flat-cofibration. -/
def positiveFlatCofibrations (E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))) :
    MorphismProperty Sp :=
  ((strictFibrations C E).inverseImage U ⊓
      HomotopicalAlgebra.levelWeakEquivalences fun n : ℕ => U ⋙ eval C n).llp ⊓
    (MorphismProperty.isomorphisms C).inverseImage (U ⋙ eval C 0)

/-- The positive flat level acyclic cofibrations: the positive flat cofibrations that are
positive level equivalences. (Schwede: exactly the `f` with `f₀` an isomorphism and every latching
map `νₙ f`, `n > 0`, an acyclic cofibration of the mixed model structure on `Σₙ C`.)
See more: Schwede, Symmetric spectra, Definition 3.10, closing sentence.
Catalogue: ht-def-characterization-of-positive-level-acyclic-cofibrations. -/
def positiveFlatLevelAcyclicCofibrations (E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))) :
    MorphismProperty Sp :=
  positiveFlatCofibrations U E ⊓ (positiveLevelEquivalences C).inverseImage U

end Flat

end SymmetricSequence
