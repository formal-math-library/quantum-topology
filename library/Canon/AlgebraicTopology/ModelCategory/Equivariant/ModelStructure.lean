import Canon.AlgebraicTopology.ModelCategory.Equivariant.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe w v u

open CategoryTheory Limits HomotopicalAlgebra

namespace Action

variable (C : Type u) [Category.{v} C] (G : Type w) [Group G]

/-- The `G`-cofibrations: the maps of `G`-objects with the left lifting property against every
strong `G`-fibration that is also a strong `G`-equivalence (the strong acyclic fibrations).
See more: Schwede, Symmetric spectra, Definition 3.1 (sixth bullet).
Catalogue: ht-def-g-cofibration-for-the-strong-mixed-equivariant-model-structu. -/
def equivariantCofibrations [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] : MorphismProperty (Action C G) :=
  (strongFibrations C G ⊓ strongWeakEquivalences C G).llp

/-- The free `G`-cofibrations: the maps of `G`-objects with the left lifting property against
every weak `G`-fibration that is also a weak `G`-equivalence (the maps whose underlying map is an
acyclic fibration of `C`).
See more: Schwede, Symmetric spectra, Definition 3.1 (seventh bullet).
Catalogue: ht-def-free-g-cofibration-for-the-weak-equivariant-model-structure. -/
def freeCofibrations [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] :
    MorphismProperty (Action C G) :=
  (underlyingFibrations C G ⊓ underlyingWeakEquivalences C G).llp

/-- `GC` with the strong (genuine) equivariant model structure: weak equivalences the strong
`G`-equivalences, fibrations the strong `G`-fibrations, cofibrations the `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
def StrongModel := Action C G

/-- Auxiliary: `GC` with the classes of the mixed structure for any `G`-simplicial set `E`: weak
equivalences the weak `G`-equivalences, fibrations `strictFibrations C G E` (square (3.2) tested
against `map(E, −)^H`), cofibrations the `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1
(auxiliary; the printed notion is `MixedModelEG`).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
@[nolint unusedArguments]
def MixedModel (_E : Action SSet.{v} G) := Action C G

/-- `GC` with the mixed equivariant model structure: weak equivalences the weak
`G`-equivalences, fibrations the strict `G`-fibrations (`strictFibrationsEG`, with
`X^{hH} = map(EG, X)^H` and `EG = simplicialEG G`), cofibrations the `G`-cofibrations. `[Small.{v} G]` places `EG` in `SSet.{v}`.
Not proved: that `simplicialEG G` is weakly contractible; its freeness is proved
(`simplicialEG_free`).
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
def MixedModelEG [Small.{v} G] := MixedModel C G (simplicialEG G)

/-- `GC` with the weak (naive) equivariant model structure: weak equivalences the weak
`G`-equivalences, fibrations the weak `G`-fibrations, cofibrations the free `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
def WeakModel := Action C G

namespace StrongModel

/-- The category structure of `StrongModel C G`: that of `GC`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
instance category : Category (StrongModel C G) := inferInstanceAs (Category (Action C G))

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C]

/-- Weak equivalences of the strong structure: the strong `G`-equivalences.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences (StrongModel C G) :=
  ⟨strongWeakEquivalences C G⟩

/-- Fibrations of the strong structure: the strong `G`-fibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
instance categoryWithFibrations : CategoryWithFibrations (StrongModel C G) :=
  ⟨strongFibrations C G⟩

/-- Cofibrations of the strong structure: the `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
instance categoryWithCofibrations : CategoryWithCofibrations (StrongModel C G) :=
  ⟨equivariantCofibrations C G⟩

end StrongModel

namespace MixedModel

variable (E : Action SSet.{v} G)

/-- Auxiliary: the category structure of `MixedModel C G E`: that of `GC`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1
(auxiliary; the printed notion is `MixedModelEG.categoryEG`).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance category : Category (MixedModel C G E) := inferInstanceAs (Category (Action C G))

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C]

/-- Auxiliary: weak equivalences of `MixedModel C G E`: the weak (underlying) `G`-equivalences.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1
(auxiliary; the printed notion is `MixedModelEG.categoryWithWeakEquivalencesEG`).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences (MixedModel C G E) :=
  ⟨underlyingWeakEquivalences C G⟩

/-- Auxiliary: fibrations of `MixedModel C G E`: `strictFibrations C G E`, for any `E`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1
(auxiliary; the printed notion is `MixedModelEG.categoryWithFibrationsEG`).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryWithFibrations [HasTerminal C] [HasPullbacks C] [SimplicialCategory C] :
    CategoryWithFibrations (MixedModel C G E) :=
  ⟨strictFibrations C G E⟩

/-- Auxiliary: cofibrations of `MixedModel C G E`: the `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1
(auxiliary; the printed notion is `MixedModelEG.categoryWithCofibrationsEG`).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryWithCofibrations : CategoryWithCofibrations (MixedModel C G E) :=
  ⟨equivariantCofibrations C G⟩

end MixedModel

namespace MixedModelEG

variable [Small.{v} G]

/-- The category structure of `MixedModelEG C G`: that of `GC`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryEG : Category (MixedModelEG C G) := inferInstanceAs (Category (Action C G))

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C]

/-- Weak equivalences of the mixed structure: the weak (underlying) `G`-equivalences.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryWithWeakEquivalencesEG : CategoryWithWeakEquivalences (MixedModelEG C G) :=
  inferInstanceAs (CategoryWithWeakEquivalences (MixedModel C G (simplicialEG G)))

/-- Fibrations of the mixed structure: the strict `G`-fibrations `strictFibrationsEG C G`, square
(3.2) tested against `X^{hH} = map(EG, X)^H` with `EG = simplicialEG G`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryWithFibrationsEG [HasTerminal C] [HasPullbacks C] [SimplicialCategory C] :
    CategoryWithFibrations (MixedModelEG C G) :=
  inferInstanceAs (CategoryWithFibrations (MixedModel C G (simplicialEG G)))

/-- Cofibrations of the mixed structure: the `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
instance categoryWithCofibrationsEG : CategoryWithCofibrations (MixedModelEG C G) :=
  inferInstanceAs (CategoryWithCofibrations (MixedModel C G (simplicialEG G)))

end MixedModelEG

namespace WeakModel

/-- The category structure of `WeakModel C G`: that of `GC`.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
instance category : Category (WeakModel C G) := inferInstanceAs (Category (Action C G))

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]

/-- Weak equivalences of the weak structure: the weak (underlying) `G`-equivalences.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences (WeakModel C G) :=
  ⟨underlyingWeakEquivalences C G⟩

/-- Fibrations of the weak structure: the weak (underlying) `G`-fibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
instance categoryWithFibrations : CategoryWithFibrations (WeakModel C G) :=
  ⟨underlyingFibrations C G⟩

/-- Cofibrations of the weak structure: the free `G`-cofibrations.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
instance categoryWithCofibrations : CategoryWithCofibrations (WeakModel C G) :=
  ⟨freeCofibrations C G⟩

end WeakModel

end Action
