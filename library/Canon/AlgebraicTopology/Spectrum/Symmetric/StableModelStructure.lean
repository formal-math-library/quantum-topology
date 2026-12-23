import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift
import Canon.AlgebraicTopology.Spectrum.Symmetric.TopologicalModel
import Canon.AlgebraicTopology.Spectrum.Diagram.Linear

universe u v w w'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra OnePoint
  unitInterval

namespace SSet.SymmetricSpectrum

/-- A stable trivial cofibration of symmetric spectra of simplicial sets: a stable cofibration
(left lifting property against every level trivial fibration) that is a stable equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.1.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
def stableTrivialCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  stableCofibrations ⊓ fun _ _ f => IsStableEquivalence f

/-- A symmetric spectrum `X` of simplicial sets is stably cofibrant if the unique map `∗ → X` from
the trivial spectrum is a stable cofibration: HSS's name for `IsProjective` (LevelCofibration),
whose defining clause is exactly this one.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.1.
Catalogue: ht-def-cofibration-in-the-stable-model-structure-on-symmetric-spect. -/
def IsStablyCofibrant (X : SSet.SymmetricSpectrum.{u}) : Prop :=
  IsProjective X

/-- A stable trivial fibration of symmetric spectra of simplicial sets: a stable fibration (right
lifting property against every stable trivial cofibration) that is a stable equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.3.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
def stableTrivialFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  stableFibrations ⊓ fun _ _ f => IsStableEquivalence f

/-- A symmetric spectrum `X` of simplicial sets is stably fibrant if the unique map `X → ∗` to the
trivial spectrum (levelwise `Xₙ → ∗`) is a stable fibration.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.3.
Catalogue: ht-def-fibration-in-the-stable-model-structure-on-symmetric-spectra. -/
def IsStablyFibrant (X : SSet.SymmetricSpectrum.{u}) : Prop :=
  stableFibrations (⟨fun _ => toUnit _, fun _ => toUnit_unique _ _, fun _ _ => toUnit_unique _ _,
    fun _ => toUnit_unique _ _⟩ : X ⟶ trivial)

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

variable {X Y : SymmetricSpectrum.{u}}

/-- Level `n` of `Ω(sh X)`, the loops `S¹ → X_{1+n}` at `∞`, compact-open topology.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.10 (with construction (4.9)).
Catalogue: ht-def-stable-fibration. -/
abbrev LoopShift (X : SymmetricSpectrum.{u}) (n : ℕ) : Type u :=
  {f : C(sphere 1, (X.shift 1).X n) // f ∞ = (X.shift 1).base n}

/-- `λ̃ₙ : Xₙ → Ω X_{1+n}`, `x ↦ (t ↦ χ_{n,1} · σₙ(x, t))`, as a continuous map (`Xₙ` is
compactly generated and `σₙ` is k-continuous).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.10 (with construction (4.9)).
Catalogue: ht-def-stable-fibration. -/
def adjointSuspensionToShiftMap (X : SymmetricSpectrum.{u}) (n : ℕ) : C(X.X n, X.LoopShift n) where
  toFun := X.adjointSuspensionToShift n
  continuous_toFun := by
    have := X.cg n
    refine continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg => ?_
    have hc : Continuous fun p : K × sphere 1 => X.suspensionToShift n p.2 (g p.1) :=
      (X.shuffleHomeo n 1).continuous.comp (X.kcont_σ n (i := CompHaus.of (K × sphere 1))
        ⟨fun p => (g p.1, p.2), (hg.comp continuous_fst).prodMk continuous_snd⟩)
    exact (ContinuousMap.curry ⟨_, hc⟩).continuous.subtype_mk
      fun k => (X.adjointSuspensionToShift n (g k)).2

/-- `Ω(sh f)ₙ : Ω X_{1+n} → Ω Y_{1+n}`, `ω ↦ f_{1+n} ∘ ω`.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.10 (with construction (4.9)).
Catalogue: ht-def-stable-fibration. -/
def loopShiftMap (f : X ⟶ Y) (n : ℕ) : C(X.LoopShift n, Y.LoopShift n) where
  toFun ω := ⟨(Hom.app f (1 + n)).comp ω.1, (congrArg (Hom.app f (1 + n)) ω.2).trans (f.base _)⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _

/-- The square (4.9) at level `n`, `λ̃ₙ : Xₙ → Ω X_{1+n}`, `fₙ`, `Ω f_{1+n}`,
`λ̃ₙ : Yₙ → Ω Y_{1+n}`, is homotopy cartesian (`ContinuousMap.IsHomotopyPullback`, which includes
commutativity; the square always commutes, since `f` is equivariant and commutes with the
structure maps).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.10 (with construction (4.9)).
Catalogue: ht-def-stable-fibration. -/
def IsHomotopyCartesianAt (f : X ⟶ Y) (n : ℕ) : Prop :=
  ContinuousMap.IsHomotopyPullback (X.adjointSuspensionToShiftMap n) (Hom.app f n)
    (loopShiftMap f n) (Y.adjointSuspensionToShiftMap n)

/-- A stable fibration of symmetric spectra of spaces (Schwede's form): a level fibration `f`
such that in every level `n` the square (4.9) comparing `fₙ` with `Ω(sh f)ₙ` along `λ̃` is
homotopy cartesian (the `Σₙ`-actions forgotten).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.10 (with construction (4.9)).
Catalogue: ht-def-stable-fibration. -/
def homotopyCartesianStableFibrations : MorphismProperty SymmetricSpectrum.{u} := fun _ _ f =>
  levelFibrations f ∧ ∀ n, IsHomotopyCartesianAt f n

open SSet.modelCategoryQuillen in
/-- A positive stable fibration of symmetric spectra of spaces: a positive level fibration (every
`fₙ`, `n > 0`, a Serre fibration, i.e. `Sing fₙ` a Kan fibration) such that the square (4.9) is
homotopy cartesian in every level `n > 0`; level `0` is unconstrained.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.10 (with construction (4.9)).
Catalogue: ht-def-stable-fibration. -/
def positiveStableFibrations : MorphismProperty SymmetricSpectrum.{u} := fun _ _ f =>
  (∀ n, 0 < n → Fibration (SSet.SymmetricSpectrum.Hom.app (singFunctor.map f) n)) ∧
    ∀ n, 0 < n → IsHomotopyCartesianAt f n

end SymmetricSpectrum
