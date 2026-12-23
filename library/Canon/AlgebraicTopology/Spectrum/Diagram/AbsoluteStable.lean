import Canon.AlgebraicTopology.Spectrum.Diagram.StableModel
import Canon.AlgebraicTopology.Spectrum.Diagram.Linear

open CategoryTheory Limits HomotopicalAlgebra OnePoint unitInterval PointedTop MatrixGroupSpectrum

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

/-- `φ : K ∧ L → M` exhibits `M` as the smash product `K ∧ L`: every based pairing `K ∧ L → N`
is `g ∘ φ` for a unique based map `g : M → N`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 17.5.
Catalogue: ht-def-the-prespectrum-x-a-and-the-map-a. -/
def PointedTop.Pairing.IsUniversal {K L M : PointedTop.{0}} (φ : Pairing K L M) : Prop :=
  ∀ (N : PointedTop.{0}) (ψ : Pairing K L N), ∃! g : M ⟶ N, ∀ k l, g.1 (φ.toFun k l) = ψ.toFun k l

namespace WSpace

/-- Evaluation `X ↦ X(A)` of W-spaces at `A ∈ W`, as a space (basepoint forgotten).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 48,
prose, before Theorem 17.2).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
def eval (A : FiniteCW.{0}) : WT ⥤ TopCat.{0} :=
  inducedFunctor _ ⋙ (evaluation FiniteCW.{0} PointedTop.{0}).obj A ⋙ toPointedTopCat ⋙
    Under.forget _

/-- The absolute level equivalences: `f(A)` is a weak homotopy equivalence for every `A ∈ W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 48,
prose, before Theorem 17.2).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
def absoluteLevelEquivalences : MorphismProperty WT :=
  letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨TopCat.weakHomotopyEquivalences⟩
  levelEquivalencesOn eval Set.univ

/-- The absolute level fibrations: `f(A)` is a Serre fibration for every `A ∈ W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 48,
prose, before Theorem 17.2).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
def absoluteLevelFibrations : MorphismProperty WT :=
  letI : CategoryWithFibrations TopCat.{0} := ⟨fun _ _ f => TopCat.IsSerreFibration f⟩
  levelFibrationsOn eval Set.univ

/-- The absolute q-cofibrations: the left lifting property against the absolute level acyclic
fibrations (`absoluteLevelFibrations ⊓ absoluteLevelEquivalences`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 48,
prose, before Theorem 17.2).
Catalogue: ht-def-absolute-level-and-absolute-stable-classes-of-maps-of-w-spac. -/
def absoluteQCofibrations : MorphismProperty WT :=
  letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨TopCat.weakHomotopyEquivalences⟩
  letI : CategoryWithFibrations TopCat.{0} := ⟨fun _ _ f => TopCat.IsSerreFibration f⟩
  qCofibrationsOn eval Set.univ

variable (hS : ∀ n, IsFiniteCW ((sphere ℝ).level n))

end WSpace
