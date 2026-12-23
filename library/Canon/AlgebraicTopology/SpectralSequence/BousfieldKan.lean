import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Canon.Lemmas.ComplementaryLemmas.SequentialTower.SpectralObject
import Canon.Lemmas.ComplementaryLemmas.TotTower.Spectrum
import Mathlib.AlgebraicTopology.CechNerve

noncomputable section

universe u

open CategoryTheory Limits Opposite ComplementaryLemmas
open scoped Simplicial

namespace CategoryTheory.CosimplicialObject

/-- The Bousfield–Kan spectral sequence of a cosimplicial spectrum `Y`: the spectral sequence of its
tower of total spectra, a cohomological spectral sequence from page `1` on, indexed by
`(p, q) = (s, -t)`. The stages of the tower are formed without codegeneracies, so that the first
page is `E₁^{s,t} = π_t Yˢ` for every `Y`, fibrant or not.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
Catalogue: ht-con-bousfield-kan-spectral-sequence. -/
def BousfieldKanSpectralSequence (Y : CosimplicialObject SequentialSpectrum.{u}) :
    CohomologicalSpectralSequence AddCommGrpCat.{u} 1 :=
  SequentialTower.spectralSequence (totSpectrumTower Y)

/-- The homomorphism `π_n Tot Y → π_n Tot^{s-1} Y`, where `Tot^{s-1} Y` uses the levels of `Y` below
`s`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
-/
def toTotStage (Y : CosimplicialObject SequentialSpectrum.{u}) (n : ℤ) (s : ℕ) :
    (totSpectrum Y ⊤).homotopyGroup n →* (totSpectrum Y s).homotopyGroup n :=
  (totSpectrumMap Y le_top).homotopyGroupMap n

/-- Complete convergence of the Bousfield–Kan spectral sequence of a cosimplicial spectrum `Y` to
`π_n Tot Y`. The total spectrum `Tot Y` is formed level by level, which gives the right homotopy
groups if from a common level on all `Yˢ` are `Ω`-spectra, as the spectra `O^top(U)` are.
An element of `π_n Tot Y` is the same as a compatible family of elements of the groups
`π_n Totˢ Y`. The group `E_∞^{s,n+s}` consists of the elements of `π_n Totˢ Y` that for every
`k ≥ s` come from an element of `π_n Totᵏ Y` that vanishes in `π_n Totˢ⁻¹ Y`, and each of them comes
from an element of `π_n Tot Y` that vanishes in `π_n Totˢ⁻¹ Y`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
Catalogue: ht-con-bousfield-kan-spectral-sequence. -/
structure BousfieldKanSpectralSequence.ConvergesCompletely
    (Y : CosimplicialObject SequentialSpectrum.{u}) (n : ℤ) : Prop where
  /-- An element of `π_n Tot Y` that vanishes in every `π_n Totˢ Y` is zero. -/
  eq_one (x : (totSpectrum Y ⊤).homotopyGroup n) : (∀ s, Y.toTotStage n s x = 1) → x = 1
  /-- Compatible elements of the groups `π_n Totˢ Y` come from an element of `π_n Tot Y`. -/
  exists_lift (x : ∀ s : ℕ, (totSpectrum Y s).homotopyGroup n) :
    (∀ s, (totSpectrumMap Y (Nat.cast_le.2 (Nat.le_succ s))).homotopyGroupMap n (x (s + 1)) = x s) →
      ∃ y, ∀ s, Y.toTotStage n s y = x s
  /-- Every element of `E_∞^{s,n+s}` comes from an element of `π_n Tot Y` of filtration `s`. -/
  exists_of_infinite (s : ℕ) (x : (totSpectrum Y (s + 1 : ℕ)).homotopyGroup n) :
    (∀ (k : ℕ) (h : s + 1 ≤ k), ∃ y : (totSpectrum Y k).homotopyGroup n,
      (totSpectrumMap Y (Nat.cast_le.2 h)).homotopyGroupMap n y = x ∧
        (totSpectrumMap Y (Nat.cast_le.2 (s.le_succ.trans h))).homotopyGroupMap n y = 1) →
      ∃ y, Y.toTotStage n (s + 1) y = x ∧ Y.toTotStage n s y = 1

end CategoryTheory.CosimplicialObject

/-- The underlying spectrum of an `E_∞`-ring.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
-/
def EInfinityModel.spectrum (M : EInfinityModel.{u}) : M.Obj ⥤ SequentialSpectrum.{0} :=
  M.ring ⋙ { obj A := A.spectrum, map φ := RepresentedTheory.Hom.spectrum φ } ⋙
    FurtherTheory.underlyingSpectrum

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
  {M : EInfinityModel.{u}} (L : Lift O M) (f : Arrow EtaleSite.{u})
  [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]

/-- The cosimplicial spectrum `[s] ↦ O^top(U ×_X ⋯ ×_X U)` (`s + 1` factors), for a map `f : U → X`
of the étale site: `O^top` applied to the Čech nerve of `f`. With `U = ∐ Uᵢ` it is
`∏_{i₀,…,i_s} O^top(U_{i₀} ×_X ⋯ ×_X U_{i_s})`.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
Catalogue: ht-con-bousfield-kan-spectral-sequence. -/
def Lift.cechObject : CosimplicialObject SequentialSpectrum.{0} :=
  f.cechNerve.rightOp ⋙ L.obj ⋙ M.spectrum

/-- The map `O^top(X) → Tot O^top(U ×_X ⋯ ×_X U)`, from the restrictions to the fibre products.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
-/
def Lift.toTotCech : M.spectrum.obj (L.obj.obj (op f.right)) ⟶ totSpectrum (L.cechObject f) ⊤ :=
  toTotSpectrum ((Functor.constComp _ (op f.right) (L.obj ⋙ M.spectrum)).inv ≫
    Functor.whiskerRight f.augmentedCechNerve.rightOp.hom (L.obj ⋙ M.spectrum)) ⊤

/-- The spectral sequence that computes `O^top(X)` from an étale cover `f : U → X`: the
Bousfield–Kan spectral sequence of the cosimplicial spectrum `O^top(U ×_X ⋯ ×_X U)`. On the first
page `E₁^{s,t} = π_t O^top(U ×_X ⋯ ×_X U)` (`s + 1` factors).
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
Catalogue: ht-con-bousfield-kan-spectral-sequence. -/
def Lift.BousfieldKanSpectralSequence : CohomologicalSpectralSequence AddCommGrpCat.{0} 1 :=
  (L.cechObject f).BousfieldKanSpectralSequence

/-- The spectral sequence of `f : U → X` converges completely to `π_n O^top(X)`: `O^top(X)` has the
same `n`-th homotopy group as the total spectrum, to whose homotopy the spectral sequence converges.
See more: Behrens, Topological modular and automorphic forms, §1.3, unnumbered (p. 10), eq. (1.3.4).
Catalogue: ht-con-bousfield-kan-spectral-sequence. -/
structure Lift.BousfieldKanSpectralSequence.ConvergesCompletely (n : ℤ) : Prop where
  /-- Descent: `π_n O^top(X) → π_n Tot O^top(U ×_X ⋯ ×_X U)` is an isomorphism. -/
  bijective : Function.Bijective ((L.toTotCech f).homotopyGroupMap n)
  /-- The spectral sequence converges completely to the homotopy of the total spectrum. -/
  total : CosimplicialObject.BousfieldKanSpectralSequence.ConvergesCompletely (L.cechObject f) n

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf
