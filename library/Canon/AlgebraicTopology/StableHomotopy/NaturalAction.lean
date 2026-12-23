import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.RepresentationTheory.RepresentationRingZTwoClasses
import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.SignLoopFunctor

/-!
# Natural actions of `ℤ/2` on spectra

Freed–Hopkins §6.3.1 attach to a virtual real representation `V` of `ℤ/2` of virtual dimension
zero an action of `ℤ/2` on every spectrum, natural in the spectrum: on `X` it is `S^V ∧ X`. Such
a `V` is `k (σ - 1)` for a single integer `k`, so the action is built from the twists by
`δ = σ - 1` and `γ = 1 - σ`, made into functors.

## Main definitions

* `GSpectrum.gammaTwistFunctor`, `GSpectrum.deltaTwistFunctor`: the two twists as functors.
* `GSpectrum.naturalAction V hV`: the functor `X ↦ S^V ∧ X` from spectra to `ℤ/2`-spectra.
-/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

/-- The map `X ∧ S^σ → Y ∧ S^σ` of an equivariant map of `ℤ/2`-spectra. -/
def smashSignMap {X Y : GSpectrum.{0} ℤˣ} (j : X ⟶ Y) : X.smashSign ⟶ Y.smashSign :=
  Hom.mk (X := X.smashSign) (Y := Y.smashSign) (SequentialSpectrum.suspensionMap j.hom)
    fun n g => Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext (j.hom_act n g p.1) rfl)

/-- The suspension of a composite is the composite of the suspensions, point by point. -/
theorem suspensionMap_app_comp {X Y Z : SequentialSpectrum.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    ∀ z, SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap (f ≫ g)) n z =
      SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap g) n
        (SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap f) n z) :=
  Quot.ind fun _ => rfl

/-- The suspension of the identity is the identity, point by point. -/
theorem suspensionMap_app_id (X : SequentialSpectrum.{0}) (n : ℕ) :
    ∀ z, SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap (𝟙 X)) n z = z :=
  Quot.ind fun _ => rfl

/-- The twist `X ↦ X^δ` as a functor: a map acts on the loops in `X ∧ S^σ` point by point. -/
def deltaTwistFunctor : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ where
  obj X := X.deltaTwist
  map j := loopMap (smashSignMap j)
  map_id X := hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
    suspensionMap_app_id X.toSequentialSpectrum n _))
  map_comp j j' := hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
    suspensionMap_app_comp j.hom j'.hom n _))

/-- The twist `X ↦ X^γ` as a functor: a map acts on the maps `S^σ → X ∧ S¹` point by point. -/
def gammaTwistFunctor : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ where
  obj X := X.gammaTwist
  map j := signLoopMap (suspensionMap j)
  map_id X := hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
    suspensionMap_app_id X.toSequentialSpectrum n _))
  map_comp j j' := hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
    suspensionMap_app_comp j.hom j'.hom n _))

/-- The functor applying an endofunctor of `ℤ/2`-spectra `n` times, starting from a spectrum with
the trivial action. -/
def iterateFromTrivial (T : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ) :
    ℕ → SequentialSpectrum.{0} ⥤ GSpectrum.{0} ℤˣ
  | 0 => trivial ℤˣ
  | n + 1 => iterateFromTrivial T n ⋙ T

/-- The functor `X ↦ S^{k δ} ∧ X` on spectra with the trivial action, for an integer `k`: the
twist by `δ` is applied `k` times, or the twist by `γ = -δ` is applied `-k` times. -/
def deltaMultiple : ℤ → SequentialSpectrum.{0} ⥤ GSpectrum.{0} ℤˣ
  | .ofNat n => iterateFromTrivial deltaTwistFunctor n
  | .negSucc n => iterateFromTrivial gammaTwistFunctor (n + 1)

/-- The integer `k` with `V = k (σ - 1)`, for a virtual representation `V` of `ℤ/2` of virtual
dimension zero; there is exactly one. -/
def deltaCoefficient (V : FDRep.realRepresentationRing (Multiplicative (ZMod 2)))
    (hV : FDRep.GrothendieckRing.traceHom 1
      (V : FDRep.GrothendieckRing (Multiplicative (ZMod 2))) = 0) : ℤ :=
  (show ∃ k : ℤ, V = k • FDRep.realRepresentationRing.gammaDelta.2 from
    (FDRep.realRepresentationRing.existsUnique_eq_zsmul_delta V hV).exists).choose

/-- The natural `ℤ/2`-action on spectra of a virtual real representation `V` of `ℤ/2` of virtual
dimension zero: the functor that sends a spectrum `X`, with no action, to the spectrum `S^V ∧ X`
with the action of `ℤ/2` through `S^V`, and a map of spectra to the equivariant map it induces.
Forgetting the action gives back `X` up to a natural weak equivalence, so this is a section of
the forgetful functor in homotopy.

See more: freed-hopkins-reflection-positivity-invertible-phases p.48
See more: freed-hopkins-reflection-positivity-invertible-phases p.48
Convention: spectra are sequential spectra and a spectrum with a `ℤ/2`-action is a naive `ℤˣ`-spectrum, up to Borel weak equivalence; virtual dimension is the character at the unit; as `V = k (σ - 1)` for exactly one integer `k`, `S^V` is the `k`-th smash power of `S^δ` (of `S^γ` if `k < 0`), the twists being `GSpectrum.deltaTwist` and `GSpectrum.gammaTwist`; the action on `S^V` through `BO` and one-point compactification is that of these representation spheres. -/
def naturalAction (V : FDRep.realRepresentationRing (Multiplicative (ZMod 2)))
    (hV : FDRep.GrothendieckRing.traceHom 1
      (V : FDRep.GrothendieckRing (Multiplicative (ZMod 2))) = 0) :
    SequentialSpectrum.{0} ⥤ GSpectrum.{0} ℤˣ :=
  deltaMultiple (deltaCoefficient V hV)

end GSpectrum
