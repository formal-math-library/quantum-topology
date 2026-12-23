import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.AlgebraicTopology.StableHomotopy.TrivialAction
import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Mathlib.Topology.Homotopy.Equiv

/-!
# Spectra of higher super lines

Freed–Hopkins Definition 6.41 names the spectrum `I_{ℤ(1)}`, the homotopy fixed points of its
twists by `γ = 1 - σ` and by `γ + (σ - 1)`, the spectrum `I_{ℂˣ}` and the spaces of `I_{ℤ(1)}`;
the twist by `γ + (σ - 1) = 0` has the trivial action, and pulling back along `Bℤ/2 → pt` gives
the map (6.44). The homotopy fixed points are characterised here by their adjunction (6.14) with
the trivial action.

## Main definitions

* `GSpectrum.IsHomotopyFixedPointSpectrum X ev`: the class `ev` exhibits a spectrum as the
  homotopy fixed points of `X`.
* `GSpectrum.SuperLineSpectra J`: the spectra of higher super lines.
* `GSpectrum.IsPullbackToHermitian ev f`: the map `f` is `I_{ℤ(1)} → I_{ℤ(1)H}` of (6.44).
-/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum

/-- A spectrum is an `Ω`-spectrum when the adjoints `X_n → Ω X_{n+1}` of its structure maps are
homotopy equivalences. -/
def HasLoopSpaces (X : SequentialSpectrum.{0}) : Prop :=
  ∀ n, ∃ e : ContinuousMap.HomotopyEquiv (X.space n) (Path (X.base (n + 1)) (X.base (n + 1))),
    ∀ (x : X.space n) (t : I), e.toFun x t = X.structMap n (t, x)

end SequentialSpectrum

namespace GSpectrum

/-- The class `ev` exhibits the spectrum `F` as the homotopy fixed point spectrum `X^{hℤ/2}`:
composition with it is a bijection `[A, F] → [A, X]^{hℤ/2}` for every spectrum `A`, the adjunction
(6.14) of the homotopy fixed points with the trivial action. -/
def IsHomotopyFixedPointSpectrum {X : GSpectrum.{0} ℤˣ} {F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) X) : Prop :=
  ∀ A : SequentialSpectrum.{0}, Function.Bijective fun f : SequentialSpectrum.HomotopyClasses A F =>
    (Action.trivialHomotopyFunctor ℤˣ).map f ≫ ev

/-- The spectra of higher super lines of a spectrum `J = I_{ℤ(1)}` (Definition 6.41). The spectrum
`J` itself is that of higher complex super lines, and, as it is an `Ω`-spectrum, its `k`-th space
`J.space k` is the space of complex super `k`-lines. The spectrum `real` of higher real super
lines is `(J^γ)^{hℤ/2}`, the spectrum `hermitian` of higher Hermitian super lines is
`(J^γ ∧ S^{σ-1})^{hℤ/2}`, and the spectrum `flatComplex` of higher flat complex super lines is
`I_{ℂˣ}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.53
See more: freed-hopkins-reflection-positivity-invertible-phases p.53
Convention: a homotopy fixed point spectrum is given with the class that exhibits it, by the adjunction (6.14), which determines it up to isomorphism; `J^γ` is the twist of `J` with the trivial action and `∧ S^{σ-1}` the twist by `δ = σ - 1`; `J` is required to be an `Ω`-spectrum, so that its spaces are those of its homotopy type; the index `k` is a natural number, the spaces for `k < 0` being the loop spaces of the `0`-th one. -/
structure SuperLineSpectra (J : SequentialSpectrum.{0}) where
  /-- The spectrum of higher real super lines. -/
  real : SequentialSpectrum.{0}
  /-- The class that exhibits `real` as homotopy fixed points. -/
  realCounit : BorelHomotopyClasses ((trivial ℤˣ).obj real) (gammaTwist ((trivial ℤˣ).obj J))
  /-- The spectrum of higher Hermitian super lines. -/
  hermitian : SequentialSpectrum.{0}
  /-- The class that exhibits `hermitian` as homotopy fixed points. -/
  hermitianCounit : BorelHomotopyClasses ((trivial ℤˣ).obj hermitian)
    (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))
  /-- The spectrum of higher flat complex super lines. -/
  flatComplex : SequentialSpectrum.{0}
  /-- The character of `flatComplex`. -/
  character : flatComplex.homotopyGroup 0 →* ℂˣ
  /-- The spectra are those that Definition 6.41 names. -/
  isSuperLines : J.IsAndersonDual 0 ∧ J.HasLoopSpaces ∧ IsHomotopyFixedPointSpectrum realCounit ∧
    IsHomotopyFixedPointSpectrum hermitianCounit ∧ flatComplex.IsBrownComenetzDual character

/-- The evaluation `Ω^σ Y ∧ S^σ → Y`, an equivariant map. -/
def signSphereEval (Y : GSpectrum.{0} ℤˣ) : Y.signLoop.smashSign ⟶ Y :=
  ⟨Y.toSequentialSpectrum.loopCounit, fun n g => Quot.ind fun q => by
    let P : Path (Y.base n) (Y.base n) := q.1
    show Y.act n g (P (signReflection g (signReflection g q.2))) = Y.act n g (P q.2)
    rw [signReflection_signReflection]⟩

/-- The canonical identification `J ≅ J^γ ∧ S^{σ-1}` in `ho Sh_{ℤ/2}`, for the trivial action on
`J`: the unit `J → Ω(J ∧ S¹)` followed by the inverse of the evaluation of `S^σ`. -/
def barStarClass (J : SequentialSpectrum.{0}) :
    BorelHomotopyClasses ((trivial ℤˣ).obj J) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))) :=
  (toBorelHomotopyCategory ℤˣ).map (loopUnit ((trivial ℤˣ).obj J)) ≫
    (Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ)
      (loopMap (signSphereEval ((trivial ℤˣ).obj J).suspension))
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_loopCounit _))).inv

/-- Under the correspondence of maps to `F` with equivariant classes to the twist, the map `f`
corresponds to the canonical identification of `J` with `J^γ ∧ S^{σ-1}`. -/
def IsBarStarAdjunct {J F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
    (f : SequentialSpectrum.HomotopyClasses J F) : Prop :=
  (Action.trivialHomotopyFunctor ℤˣ).map f ≫ ev = barStarClass J

/-- The map `f` is the pullback map `I_{ℤ(1)} → I_{ℤ(1)H}` of (6.44), for `J = I_{ℤ(1)}` and a
class `ev` exhibiting `F` as `I_{ℤ(1)H} = (J^γ ∧ S^{σ-1})^{hℤ/2}`: under the adjunction of the
homotopy fixed points with the trivial action it corresponds to the canonical equivalence of `J`,
with the trivial action, and `J^γ ∧ S^{σ-1}`. This is pulling back along `Bℤ/2 → pt` followed by
the identification of `Map(Bℤ/2₊, J)` with the homotopy fixed points of the trivial action.

See more: freed-hopkins-reflection-positivity-invertible-phases p.54
See more: freed-hopkins-reflection-positivity-invertible-phases p.53
See more: freed-hopkins-reflection-positivity-invertible-phases p.54
Convention: a homotopy fixed point spectrum is given with the class that exhibits it, by the adjunction (6.14), under which pulling back along `Bℤ/2 → pt` is the adjunct of the identity of `J`; the map is a class in the homotopy category of spectra, and it is unique. -/
def IsPullbackToHermitian {J F : SequentialSpectrum.{0}}
    (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
    (f : SequentialSpectrum.HomotopyClasses J F) : Prop :=
  IsHomotopyFixedPointSpectrum ev ∧ IsBarStarAdjunct ev f

end GSpectrum

end
