import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.SignLoopFunctor
import Canon.Lemmas.StableHomotopy.HalfLoop
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Canon.Lemmas.StableHomotopy.SmashSpace
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for the twists `X^γ` and `X^δ`

The relations `γ + σ = 1` and `δ + 1 = σ` between the virtual representations hold for the
twists of every `ℤ/2`-spectrum `X`, with no condition on `X`: the evaluation maps
`X^γ ∧ S^σ → X ∧ S¹` and `X^δ ∧ S¹ → X ∧ S^σ` are Borel weak equivalences, and so are the maps
`X ∧ S¹ → (X ∧ S^σ)^γ` and `X ∧ S^σ → (X ∧ S¹)^δ`.  Both twists have the homotopy groups of `X`,
and on them the generator of `ℤ/2` acts by its action on the homotopy groups of `X` followed by
the inversion; in particular it acts by the inversion on the homotopy groups of the twists of a
spectrum with the trivial action, and it does not act trivially on the spheres `S^γ` and `S^δ`.
Both twists commute with the suspension: the interchange maps `X^γ ∧ S¹ → (X ∧ S¹)^γ` and
`X^δ ∧ S¹ → (X ∧ S¹)^δ` are Borel weak equivalences, so `Σ^k (X^γ)` and `(Σ^k X)^γ` are isomorphic
in `ho Sh_{ℤ/2}` for every `k`.

The two twists are not interchangeable. Each evaluation map is equivariant for its own twist
only, and on the sphere spectrum the generator moves the loop that runs around in the first half
of the time and then rests (`SequentialSpectrum.halfLoop`) to different loops in `S^γ` and in
`S^δ`.
-/

namespace GSpectrum

open CategoryTheory
open scoped unitInterval

/-- The generator `-1` of `ℤˣ` acts on the interval by the reflection `t ↦ 1 - t`. -/
theorem signReflection_neg_one (t : I) : signReflection (-1) t = unitInterval.symm t := rfl

/-- The unit of `ℤˣ` acts trivially on the interval. -/
theorem signReflection_one (t : I) : signReflection 1 t = t := rfl

/-- The reflection has no fixed end point: it exchanges `0` and `1`. -/
theorem signReflection_neg_one_zero : signReflection (-1) 0 = 1 := unitInterval.symm_zero

variable (X : GSpectrum.{0} ℤˣ)

/-- The underlying spectrum of `X ∧ S^σ` is the suspension `X ∧ S¹` of the underlying spectrum. -/
theorem smashSign_toSequentialSpectrum :
    X.smashSign.toSequentialSpectrum = X.toSequentialSpectrum.suspension := rfl

/-- On `X ∧ S^σ` the group acts diagonally, through `X` and through the reflection:
`g • [x, t] = [g • x, g • t]`. -/
theorem smashSign_act_mk (n : ℕ) (g : ℤˣ) (x : X.space n) (t : I) :
    X.smashSign.act n g (X.toSequentialSpectrum.suspensionMk n (x, t)) =
      X.toSequentialSpectrum.suspensionMk n (X.act n g x, signReflection g t) := rfl

/-- On `X ∧ S¹` the group acts through `X` alone: `g • [x, t] = [g • x, t]`. -/
theorem suspension_act_mk (n : ℕ) (g : ℤˣ) (x : X.space n) (t : I) :
    X.suspension.act n g (X.toSequentialSpectrum.suspensionMk n (x, t)) =
      X.toSequentialSpectrum.suspensionMk n (X.act n g x, t) := rfl

/-- The underlying spectrum of `X^γ` is the loop spectrum of the suspension of `X`. -/
theorem gammaTwist_toSequentialSpectrum :
    (gammaTwist X).toSequentialSpectrum = X.toSequentialSpectrum.suspension.loop := rfl

/-- The underlying spectrum of `X^δ` is the loop spectrum of the suspension of `X`. -/
theorem deltaTwist_toSequentialSpectrum :
    (deltaTwist X).toSequentialSpectrum = X.toSequentialSpectrum.suspension.loop := rfl

/-- The action on `X^γ`: `(g • p) t = g • p (g • t)`, the group acting on the suspension `X ∧ S¹`
through `X` and on the loop parameter by the reflection. -/
theorem gammaTwist_act_apply (n : ℕ) (g : ℤˣ)
    (p : Path (X.suspension.base n) (X.suspension.base n)) (t : I) :
    (show Path (X.suspension.base n) (X.suspension.base n) from (gammaTwist X).act n g p) t =
      X.suspension.act n g (p (signReflection g t)) := rfl

/-- The action on `X^δ`: `(g • p) t = g • p t`, the group acting on `X ∧ S^σ` diagonally. -/
theorem deltaTwist_act_apply (n : ℕ) (g : ℤˣ)
    (p : Path (X.smashSign.base n) (X.smashSign.base n)) (t : I) :
    (show Path (X.smashSign.base n) (X.smashSign.base n) from (deltaTwist X).act n g p) t =
      X.smashSign.act n g (p t) := rfl

/-- The map `X → Ω^σ (X ∧ S^σ)`, `x ↦ (t ↦ [x, t])`, is equivariant. -/
def signLoopUnit : X ⟶ X.smashSign.signLoop :=
  Hom.mk (X := X) (Y := X.smashSign.signLoop) X.toSequentialSpectrum.loopUnit fun n g x =>
    Path.ext (funext fun t =>
      (congrArg (fun s => X.toSequentialSpectrum.suspensionMk n (X.act n g x, s))
        (signReflection_signReflection g t)).symm)

/-- Maps out of `S^σ` invert the smash product with `S^σ`: the map `X → Ω^σ (X ∧ S^σ)` is a Borel
weak equivalence, so `Ω^σ (X ∧ S^σ)` and `X` are isomorphic in `ho Sh_{ℤ/2}`. -/
theorem borelWeakEquivalences_signLoopUnit : borelWeakEquivalences ℤˣ (signLoopUnit X) :=
  SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum

/-- The map `X → Ω (X ∧ S¹)`, `x ↦ (t ↦ [x, t])`, is equivariant. -/
def circleLoopUnit : X ⟶ X.suspension.loop :=
  Hom.mk (X := X) (Y := X.suspension.loop) X.toSequentialSpectrum.loopUnit fun _ _ _ => rfl

/-- Loops invert the suspension: the map `X → Ω (X ∧ S¹)` is a Borel weak equivalence. -/
theorem borelWeakEquivalences_circleLoopUnit : borelWeakEquivalences ℤˣ (circleLoopUnit X) :=
  SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum

/-- Under the map `X → Ω (X ∧ S¹)` of underlying spectra, which is a weak equivalence, the
generator `-1` acts on `X^γ` by its action on `X` followed by the reversal of loops: the sphere
`S^γ` is the sphere `S⁰` on which `-1` acts by a map of degree `-1`. -/
theorem gammaTwist_act_neg_one_loopUnit (n : ℕ) (x : X.space n) :
    (gammaTwist X).act n (-1) (SequentialSpectrum.Hom.app X.toSequentialSpectrum.loopUnit n x) =
      Path.symm (SequentialSpectrum.Hom.app X.toSequentialSpectrum.loopUnit n (X.act n (-1) x)) :=
  rfl

/-- Under the map `X → Ω (X ∧ S¹)` of underlying spectra, the generator `-1` acts on `X^δ` by
its action on `X` followed by the reversal of loops. -/
theorem deltaTwist_act_neg_one_loopUnit (n : ℕ) (x : X.space n) :
    (deltaTwist X).act n (-1) (SequentialSpectrum.Hom.app X.toSequentialSpectrum.loopUnit n x) =
      Path.symm (SequentialSpectrum.Hom.app X.toSequentialSpectrum.loopUnit n (X.act n (-1) x)) :=
  rfl

section Swap

variable (Y : SequentialSpectrum.{0})

/-- The class `[[x, s], t]` in `(Y_n ∧ S¹) ∧ S¹`. -/
def doubleMk (n : ℕ) (x : Y.space n) (s t : I) : Y.suspension.suspension.space n :=
  Quot.mk _ (Quot.mk _ (x, s), t)

theorem doubleMk_eq_base (n : ℕ) (x : Y.space n) (s t : I)
    (h : x = Y.base n ∨ s ∈ ({0, 1} : Set I) ∨ t ∈ ({0, 1} : Set I)) :
    doubleMk Y n x s t = Y.suspension.suspension.base n := by
  rcases h with h | h | h
  · exact Y.suspension.smashSpace_eq_base 0 (Or.inl (Y.smashSpace_eq_base 0 (Or.inl h)))
  · exact Y.suspension.smashSpace_eq_base 0 (Or.inl (Y.smashSpace_eq_base 0 (Or.inr h)))
  · exact Y.suspension.smashSpace_eq_base 0 (Or.inr h)

/-- The map `[x, s] ↦ [[x, t], s]` from `Y_n ∧ S¹` to `(Y_n ∧ S¹) ∧ S¹`, for a fixed `t`. -/
def swapInner (n : ℕ) (t : I) (z : Y.suspension.space n) : Y.suspension.suspension.space n :=
  Quot.lift (fun r : Y.space n × I => doubleMk Y n r.1 t r.2)
    (fun r r' h => (doubleMk_eq_base Y n r.1 t r.2 (h.1.imp id Or.inr)).trans
      (doubleMk_eq_base Y n r'.1 t r'.2 (h.2.imp id Or.inr)).symm) z

theorem swapInner_eq_base (n : ℕ) (q : Y.suspension.space n × I)
    (h : Y.suspension.IsCollapsed I {0, 1} n q) :
    swapInner Y n q.2 q.1 = Y.suspension.suspension.base n := by
  obtain ⟨z, t⟩ := q
  rcases h with h | h
  · rw [show z = Y.suspension.base n from h]
    exact doubleMk_eq_base Y n (Y.base n) t 0 (Or.inl rfl)
  · induction z using Quot.ind with
    | _ r => exact doubleMk_eq_base Y n r.1 t r.2 (Or.inr (Or.inl h))

/-- The exchange of the two circle coordinates of `(Y ∧ S¹) ∧ S¹`: `[[x, s], t] ↦ [[x, t], s]`. -/
def swapCircles : Y.suspension.suspension ⟶ Y.suspension.suspension where
  app n := ⟨Quot.lift (fun q : Y.suspension.space n × I => swapInner Y n q.2 q.1)
      (fun q q' h => (swapInner_eq_base Y n q h.1).trans (swapInner_eq_base Y n q' h.2).symm),
    continuous_quot_lift _ (Topology.IsQuotientMap.continuous_lift_prod_left
      (f := (Quot.mk _ : Y.space n × I → Y.suspension.space n)) isQuotientMap_quot_mk
      (continuous_quot_mk.comp ((continuous_quot_mk.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))))⟩
  app_base _ := rfl
  app_structMap n s := Quot.ind fun q => by
    obtain ⟨z, t⟩ := q
    induction z using Quot.ind with
    | _ r => rfl

theorem swapCircles_swapCircles : swapCircles Y ≫ swapCircles Y = 𝟙 _ :=
  SequentialSpectrum.hom_ext fun n => Quot.ind fun q => by
    obtain ⟨z, t⟩ := q
    induction z using Quot.ind with
    | _ r => rfl

/-- The map `Y ∧ S¹ → Ω ((Y ∧ S¹) ∧ S¹)`, `[x, s] ↦ (t ↦ [[x, t], s])`: the loop runs in the
inner circle coordinate. -/
def innerLoopUnit : Y.suspension ⟶ Y.suspension.suspension.loop :=
  Y.suspension.loopUnit ≫ SequentialSpectrum.loopMap (swapCircles Y)

theorem weakEquivalences_innerLoopUnit :
    SequentialSpectrum.weakEquivalences (innerLoopUnit Y) := by
  have h : SequentialSpectrum.loopMap (swapCircles Y) ≫ SequentialSpectrum.loopMap (swapCircles Y) =
      𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun n p => Path.ext (funext fun t => ?_)
    exact congrArg (fun f : Y.suspension.suspension ⟶ Y.suspension.suspension =>
      SequentialSpectrum.Hom.app f n (p t)) (swapCircles_swapCircles Y)
  have hiso : IsIso (SequentialSpectrum.loopMap (swapCircles Y)) := ⟨⟨_, h, h⟩⟩
  exact MorphismProperty.comp_mem _ _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
    (SequentialSpectrum.weakEquivalences_of_isIso _)

end Swap

/-- The equivariant map `X ∧ S¹ → (X ∧ S^σ)^γ`, `[x, s] ↦ (t ↦ [[x, t], s])`. -/
def toGammaTwistSmashSign : X.suspension ⟶ gammaTwist X.smashSign :=
  Hom.mk (X := X.suspension) (Y := gammaTwist X.smashSign) (innerLoopUnit X.toSequentialSpectrum)
    fun n g => Quot.ind fun r => Path.ext (funext fun t =>
      (congrArg (fun u => doubleMk X.toSequentialSpectrum n (X.act n g r.1) u r.2)
        (signReflection_signReflection g t)).symm)

/-- The twist by `γ = 1 - σ` undoes the smash product with `S^σ` up to a suspension:
`(X ∧ S^σ)^γ` is isomorphic to `X ∧ S¹` in the homotopy category of Borel `ℤ/2`-spectra, by a map
that is a Borel weak equivalence. This is the relation `S^γ ∧ S^σ = S¹` that characterises the
sphere `S^γ`. -/
theorem borelWeakEquivalences_toGammaTwistSmashSign :
    borelWeakEquivalences ℤˣ (toGammaTwistSmashSign X) :=
  weakEquivalences_innerLoopUnit X.toSequentialSpectrum

/-- The equivariant map `X ∧ S^σ → (X ∧ S¹)^δ`, `[x, s] ↦ (t ↦ [[x, t], s])`. -/
def toDeltaTwistSuspension : X.smashSign ⟶ deltaTwist X.suspension :=
  Hom.mk (X := X.smashSign) (Y := deltaTwist X.suspension) (innerLoopUnit X.toSequentialSpectrum)
    fun _ _ => Quot.ind fun _ => rfl

/-- The twist by `δ = σ - 1` turns a suspension into the smash product with `S^σ`:
`(X ∧ S¹)^δ` is isomorphic to `X ∧ S^σ` in the homotopy category of Borel `ℤ/2`-spectra, by a map
that is a Borel weak equivalence. This is the relation `S^δ ∧ S¹ = S^σ` that characterises the
sphere `S^δ`. -/
theorem borelWeakEquivalences_toDeltaTwistSuspension :
    borelWeakEquivalences ℤˣ (toDeltaTwistSuspension X) :=
  weakEquivalences_innerLoopUnit X.toSequentialSpectrum

/-- Both twists have the homotopy type of `X` itself: the map `X → Ω (X ∧ S¹)` to the underlying
spectrum of `X^γ` is a weak equivalence of spectra. The spheres `S^γ` and `S^δ` have virtual
dimension `0`. -/
theorem weakEquivalences_loopUnit_gammaTwist :
    SequentialSpectrum.weakEquivalences (X := X.toSequentialSpectrum)
      (Y := (gammaTwist X).toSequentialSpectrum) X.toSequentialSpectrum.loopUnit :=
  SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum

/-- The map `X → Ω (X ∧ S¹)` to the underlying spectrum of `X^δ` is a weak equivalence of
spectra. -/
theorem weakEquivalences_loopUnit_deltaTwist :
    SequentialSpectrum.weakEquivalences (X := X.toSequentialSpectrum)
      (Y := (deltaTwist X).toSequentialSpectrum) X.toSequentialSpectrum.loopUnit :=
  SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum

/-- The underlying spectrum of `X^γ` receives a weak equivalence from that of `X`, the map
`x ↦ (t ↦ [x, t])`: the twist by `γ` does not change the homotopy groups. -/
theorem exists_weakEquivalences_gammaTwist :
    ∃ f : X.toSequentialSpectrum ⟶ (gammaTwist X).toSequentialSpectrum,
      f = X.toSequentialSpectrum.loopUnit ∧ SequentialSpectrum.weakEquivalences f :=
  ⟨_, rfl, SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum⟩

/-- The underlying spectrum of `X^δ` receives a weak equivalence from that of `X`, the map
`x ↦ (t ↦ [x, t])`: the twist by `δ` does not change the homotopy groups. -/
theorem exists_weakEquivalences_deltaTwist :
    ∃ f : X.toSequentialSpectrum ⟶ (deltaTwist X).toSequentialSpectrum,
      f = X.toSequentialSpectrum.loopUnit ∧ SequentialSpectrum.weakEquivalences f :=
  ⟨_, rfl, SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum⟩

/-- The evaluation map `Ω^σ Z ∧ S^σ → Z`, `[p, t] ↦ p t`, is equivariant. -/
def signLoopCounit (Z : GSpectrum.{0} ℤˣ) : Z.signLoop.smashSign ⟶ Z :=
  Hom.mk (X := Z.signLoop.smashSign) (Y := Z) Z.toSequentialSpectrum.loopCounit fun n g =>
    Quot.ind fun r => congrArg (fun t => Z.act n g ((show Path (Z.base n) (Z.base n) from r.1) t))
      (signReflection_signReflection g r.2)

/-- The smash product with `S^σ` inverts the maps out of `S^σ`: the evaluation map
`Ω^σ Z ∧ S^σ → Z` is a Borel weak equivalence, for every `ℤ/2`-spectrum `Z`. -/
theorem borelWeakEquivalences_signLoopCounit (Z : GSpectrum.{0} ℤˣ) :
    borelWeakEquivalences ℤˣ (signLoopCounit Z) :=
  SequentialSpectrum.weakEquivalences_loopCounit Z.toSequentialSpectrum

/-- The evaluation map `ΩZ ∧ S¹ → Z`, `[p, t] ↦ p t`, is equivariant. -/
def circleLoopCounit (Z : GSpectrum.{0} ℤˣ) : Z.loop.suspension ⟶ Z :=
  Hom.mk (X := Z.loop.suspension) (Y := Z) Z.toSequentialSpectrum.loopCounit fun _ _ =>
    Quot.ind fun _ => rfl

/-- The evaluation map `ΩZ ∧ S¹ → Z` is a Borel weak equivalence. -/
theorem borelWeakEquivalences_circleLoopCounit (Z : GSpectrum.{0} ℤˣ) :
    borelWeakEquivalences ℤˣ (circleLoopCounit Z) :=
  SequentialSpectrum.weakEquivalences_loopCounit Z.toSequentialSpectrum

/-- The relation `S^σ ∧ S^γ = S¹`, for the twist of every `ℤ/2`-spectrum `X`: the evaluation map
`X^γ ∧ S^σ → X ∧ S¹`, `[p, t] ↦ p t`, is an equivariant map and a Borel weak equivalence, so
`X^γ ∧ S^σ` and `X ∧ S¹` are isomorphic in `ho Sh_{ℤ/2}`. As the smash product with `S^σ` is
invertible there, this determines `X^γ` up to isomorphism. -/
theorem borelWeakEquivalences_signLoopCounit_suspension :
    borelWeakEquivalences ℤˣ
      (show (gammaTwist X).smashSign ⟶ X.suspension from signLoopCounit X.suspension) :=
  borelWeakEquivalences_signLoopCounit X.suspension

/-- The relation `S¹ ∧ S^δ = S^σ`, for the twist of every `ℤ/2`-spectrum `X`: the evaluation map
`X^δ ∧ S¹ → X ∧ S^σ`, `[p, t] ↦ p t`, is an equivariant map and a Borel weak equivalence, so
`X^δ ∧ S¹` and `X ∧ S^σ` are isomorphic in `ho Sh_{ℤ/2}`. As the suspension is invertible there,
this determines `X^δ` up to isomorphism. -/
theorem borelWeakEquivalences_circleLoopCounit_smashSign :
    borelWeakEquivalences ℤˣ
      (show (deltaTwist X).suspension ⟶ X.smashSign from circleLoopCounit X.smashSign) :=
  borelWeakEquivalences_circleLoopCounit X.smashSign

/-- The evaluation map `X^γ ∧ S^σ → X ∧ S¹`, `[p, t] ↦ p t`, underlies an equivariant map that is
a Borel weak equivalence. The group acts on the source through `X^γ` and through the reflection
of `S^σ`, and on the target through `X` alone. The evaluation map is not equivariant for the
twist by `δ` in place of the twist by `γ`. -/
theorem exists_hom_loopCounit_gammaTwist :
    ∃ f : (gammaTwist X).smashSign ⟶ X.suspension,
      f.hom = X.toSequentialSpectrum.suspension.loopCounit ∧ borelWeakEquivalences ℤˣ f :=
  ⟨signLoopCounit X.suspension, rfl, borelWeakEquivalences_signLoopCounit X.suspension⟩

/-- The evaluation map `X^δ ∧ S¹ → X ∧ S^σ`, `[p, t] ↦ p t`, underlies an equivariant map that is
a Borel weak equivalence. The group acts on the source through `X^δ` alone, and on the target
through `X` and through the reflection of `S^σ`. The evaluation map is not equivariant for the
twist by `γ` in place of the twist by `δ`. -/
theorem exists_hom_loopCounit_deltaTwist :
    ∃ f : (deltaTwist X).suspension ⟶ X.smashSign,
      f.hom = X.toSequentialSpectrum.suspension.loopCounit ∧ borelWeakEquivalences ℤˣ f :=
  ⟨circleLoopCounit X.smashSign, rfl, borelWeakEquivalences_circleLoopCounit X.smashSign⟩

/-- The relation `S^σ ∧ S^γ = S¹` in the homotopy category: `X^γ ∧ S^σ` and `X ∧ S¹` are
isomorphic in `ho Sh_{ℤ/2}`, for every `ℤ/2`-spectrum `X`. As the smash product with `S^σ` is
invertible there, this determines `X^γ` up to isomorphism. -/
theorem nonempty_iso_smashSign_gammaTwist :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (gammaTwist X).smashSign ≅
      (toBorelHomotopyCategory ℤˣ).obj X.suspension) :=
  ⟨Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _
    (borelWeakEquivalences_signLoopCounit X.suspension)⟩

/-- The relation `S¹ ∧ S^δ = S^σ` in the homotopy category: `X^δ ∧ S¹` and `X ∧ S^σ` are
isomorphic in `ho Sh_{ℤ/2}`, for every `ℤ/2`-spectrum `X`. As the suspension is invertible there,
this determines `X^δ` up to isomorphism. -/
theorem nonempty_iso_suspension_deltaTwist :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (deltaTwist X).suspension ≅
      (toBorelHomotopyCategory ℤˣ).obj X.smashSign) :=
  ⟨Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _
    (borelWeakEquivalences_circleLoopCounit X.smashSign)⟩

/-- The twist by `γ` of `X ∧ S^σ` is `X ∧ S¹` in the homotopy category `ho Sh_{ℤ/2}`. -/
theorem nonempty_iso_gammaTwist_smashSign :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (gammaTwist X.smashSign) ≅
      (toBorelHomotopyCategory ℤˣ).obj X.suspension) :=
  ⟨(Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _
    (borelWeakEquivalences_toGammaTwistSmashSign X)).symm⟩

/-- The twist by `δ` of `X ∧ S¹` is `X ∧ S^σ` in the homotopy category `ho Sh_{ℤ/2}`. -/
theorem nonempty_iso_deltaTwist_suspension :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (deltaTwist X.suspension) ≅
      (toBorelHomotopyCategory ℤˣ).obj X.smashSign) :=
  ⟨(Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _
    (borelWeakEquivalences_toDeltaTwistSuspension X)).symm⟩

/-- The action of an element of `ℤˣ` on a `ℤ/2`-spectrum, as a map of the underlying spectra. -/
def actHom (g : ℤˣ) : X.toSequentialSpectrum ⟶ X.toSequentialSpectrum where
  app n := ⟨X.act n g, (X.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
  app_base n := X.act_base n g
  app_structMap n t x := X.act_structMap n g t x

/-- A self-map of `Ω (X ∧ S¹)` that on the image of `X` is the action of `-1` on `X` followed by
the reversal of loops induces, on the homotopy groups `π_k X ≃ π_k Ω (X ∧ S¹)`, the action of
`-1` on `π_k X` followed by the inversion. -/
theorem homotopyGroupMap_eq_inv_of_loopUnit_comp
    (a : X.toSequentialSpectrum.suspension.loop ⟶ X.toSequentialSpectrum.suspension.loop)
    (ha : X.toSequentialSpectrum.loopUnit ≫ a =
      X.actHom (-1) ≫ X.toSequentialSpectrum.loopUnit ≫
        SequentialSpectrum.loopInv X.toSequentialSpectrum.suspension)
    (k : ℤ) (w : X.toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap a k
        (SequentialSpectrum.Hom.homotopyGroupMap X.toSequentialSpectrum.loopUnit k w) =
      (SequentialSpectrum.Hom.homotopyGroupMap X.toSequentialSpectrum.loopUnit k
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actHom (-1)) k w))⁻¹ := by
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, ha,
    SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.Hom.homotopyGroupMap_comp,
    SequentialSpectrum.homotopyGroupMap_loopInv]

/-- The twist by `γ` changes the sign of the involution on homotopy groups: under the isomorphism
`π_k X ≃ π_k X^γ` induced by the weak equivalence `X → Ω (X ∧ S¹)`, the generator `-1` acts on
`π_k X^γ` by its action on `π_k X` followed by the inversion. -/
theorem homotopyGroupMap_actHom_gammaTwist (k : ℤ) (w : X.toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap ((gammaTwist X).actHom (-1)) k
        (SequentialSpectrum.Hom.homotopyGroupMap X.toSequentialSpectrum.loopUnit k w) =
      (SequentialSpectrum.Hom.homotopyGroupMap X.toSequentialSpectrum.loopUnit k
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actHom (-1)) k w))⁻¹ :=
  homotopyGroupMap_eq_inv_of_loopUnit_comp X ((gammaTwist X).actHom (-1)) rfl k w

/-- The twist by `δ` changes the sign of the involution on homotopy groups: under the isomorphism
`π_k X ≃ π_k X^δ` induced by the weak equivalence `X → Ω (X ∧ S¹)`, the generator `-1` acts on
`π_k X^δ` by its action on `π_k X` followed by the inversion. -/
theorem homotopyGroupMap_actHom_deltaTwist (k : ℤ) (w : X.toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap ((deltaTwist X).actHom (-1)) k
        (SequentialSpectrum.Hom.homotopyGroupMap X.toSequentialSpectrum.loopUnit k w) =
      (SequentialSpectrum.Hom.homotopyGroupMap X.toSequentialSpectrum.loopUnit k
        (SequentialSpectrum.Hom.homotopyGroupMap (X.actHom (-1)) k w))⁻¹ :=
  homotopyGroupMap_eq_inv_of_loopUnit_comp X ((deltaTwist X).actHom (-1)) rfl k w

/-- On the homotopy groups of the twist `J^γ` of a spectrum `J` with the trivial action, the
generator `-1` of `ℤ/2` acts by the inversion `z ↦ z⁻¹`. -/
theorem homotopyGroupMap_actHom_gammaTwist_trivial (J : SequentialSpectrum.{0}) (k : ℤ)
    (z : (gammaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap ((gammaTwist ((trivial ℤˣ).obj J)).actHom (-1)) k z =
      z⁻¹ := by
  obtain ⟨w, rfl⟩ := (SequentialSpectrum.weakEquivalences_loopUnit J k).2 z
  have h : SequentialSpectrum.Hom.homotopyGroupMap (((trivial ℤˣ).obj J).actHom (-1)) k w = w :=
    SequentialSpectrum.Hom.homotopyGroupMap_id k w
  exact (homotopyGroupMap_actHom_gammaTwist ((trivial ℤˣ).obj J) k w).trans
    (congrArg (fun v => (SequentialSpectrum.Hom.homotopyGroupMap J.loopUnit k v)⁻¹) h)

/-- On the homotopy groups of the twist `J^δ` of a spectrum `J` with the trivial action, the
generator `-1` of `ℤ/2` acts by the inversion `z ↦ z⁻¹`. -/
theorem homotopyGroupMap_actHom_deltaTwist_trivial (J : SequentialSpectrum.{0}) (k : ℤ)
    (z : (deltaTwist ((trivial ℤˣ).obj J)).toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap ((deltaTwist ((trivial ℤˣ).obj J)).actHom (-1)) k z =
      z⁻¹ := by
  obtain ⟨w, rfl⟩ := (SequentialSpectrum.weakEquivalences_loopUnit J k).2 z
  have h : SequentialSpectrum.Hom.homotopyGroupMap (((trivial ℤˣ).obj J).actHom (-1)) k w = w :=
    SequentialSpectrum.Hom.homotopyGroupMap_id k w
  exact (homotopyGroupMap_actHom_deltaTwist ((trivial ℤˣ).obj J) k w).trans
    (congrArg (fun v => (SequentialSpectrum.Hom.homotopyGroupMap J.loopUnit k v)⁻¹) h)

section Sphere

/-- The point of the `0`-th space `S⁰` of the sphere spectrum that is not the base point. -/
def spherePoint : SequentialSpectrum.sphereSpectrum.{0}.space 0 :=
  SequentialSpectrum.SmashSphere.mk (fun _ => 0) ⟨true⟩

theorem spherePoint_ne_base : spherePoint ≠ SequentialSpectrum.sphereSpectrum.{0}.base 0 :=
  fun h => by
    rcases SequentialSpectrum.SmashSphere.mk_eq_base_iff.1 h with ⟨i, -⟩ | h
    · exact i.elim0
    · exact Bool.noConfusion (congrArg ULift.down h)

/-- The loop `t ↦ [x, t]` in `S⁰ ∧ S¹`, for the point `x` of `S⁰` that is not the base point, is
not its own reverse. -/
theorem loopUnit_spherePoint_ne_symm :
    SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 spherePoint ≠
      Path.symm
        (SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 spherePoint) :=
  fun h => by
    have h4 : ((1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have key := congrArg (fun p : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
      (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) => p ⟨1 / 4, h4⟩) h
    have hne : ¬ SequentialSpectrum.sphereSpectrum.{0}.IsCollapsed I {0, 1} 0
        (spherePoint, (⟨1 / 4, h4⟩ : I)) := by
      rintro (h' | h' | h')
      · exact spherePoint_ne_base h'
      · exact absurd (congrArg Subtype.val h') (by norm_num)
      · exact absurd (congrArg Subtype.val (Set.mem_singleton_iff.1 h')) (by norm_num)
    have h2 := SequentialSpectrum.smashSpace_mk_injective_of_not_isCollapsed _ I {0, 1} 0 hne key
    have h3 : ((1 / 4 : ℝ)) = 1 - 1 / 4 := congrArg (fun q : _ × I => (q.2 : ℝ)) h2
    norm_num at h3

/-- The sphere `S^γ`, the twist of the sphere spectrum with the trivial action: the generator of
`ℤ/2` does not act trivially on it, although it acts trivially on the sphere spectrum. -/
theorem gammaTwist_trivial_sphereSpectrum_act_ne :
    ∃ p : (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).space 0,
      (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p ≠ p :=
  ⟨SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 spherePoint,
    fun h => loopUnit_spherePoint_ne_symm h.symm⟩

/-- The sphere `S^δ`, the twist of the sphere spectrum with the trivial action: the generator of
`ℤ/2` does not act trivially on it. -/
theorem deltaTwist_trivial_sphereSpectrum_act_ne :
    ∃ p : (deltaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).space 0,
      (deltaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p ≠ p :=
  ⟨SequentialSpectrum.Hom.app SequentialSpectrum.sphereSpectrum.{0}.loopUnit 0 spherePoint,
    fun h => loopUnit_spherePoint_ne_symm h.symm⟩

/-- The two twists are not interchangeable: they act differently on the same loops. On the sphere
spectrum with the trivial action, let `p` be the loop in `S⁰ ∧ S¹` that runs once around in the
first half of the time and then rests. In `S^γ` the generator of `ℤ/2` sends `p` to the loop that
rests first, which is at the base point at the time `1/8`; in `S^δ` it sends `p` to the loop that
runs around backwards in the first half of the time, which is at `[x, 3/4]` at the time `1/8`. -/
theorem gammaTwist_trivial_sphereSpectrum_act_ne_deltaTwist :
    ∃ p : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
        (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0),
      (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p ≠
        (deltaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0})).act 0 (-1) p := by
  have h8 : ((1 / 8 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 : ((1 / 4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨SequentialSpectrum.halfLoop SequentialSpectrum.sphereSpectrum.{0} 0 spherePoint,
    fun h => ?_⟩
  have key := congrArg (fun q : Path (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0)
    (SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0) => q ⟨1 / 8, h8⟩) h
  have l : ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act 0 (-1)
      (SequentialSpectrum.halfLoop SequentialSpectrum.sphereSpectrum.{0} 0 spherePoint
        (signReflection (-1) ⟨1 / 8, h8⟩)) =
      SequentialSpectrum.sphereSpectrum.{0}.suspension.base 0 :=
    (congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act 0 (-1))
      (SequentialSpectrum.halfLoop_apply_of_lt _ 0 spherePoint _ (by
        show (1 / 2 : ℝ) < 1 - 1 / 8
        norm_num))).trans
      (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).suspension.act_base 0 (-1))
  have r : ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign.act 0 (-1)
      (SequentialSpectrum.halfLoop SequentialSpectrum.sphereSpectrum.{0} 0 spherePoint
        ⟨1 / 8, h8⟩) =
      SequentialSpectrum.sphereSpectrum.{0}.suspensionMk 0
        (spherePoint, unitInterval.symm ⟨1 / 4, h4⟩) :=
    congrArg (((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign.act 0 (-1))
      (SequentialSpectrum.halfLoop_apply_of_le _ 0 spherePoint ⟨1 / 8, h8⟩ ⟨1 / 4, h4⟩
        (by norm_num) (by norm_num))
  exact SequentialSpectrum.suspensionMk_ne_base spherePoint_ne_base
    (fun h0 => absurd (congrArg Subtype.val h0) (by
      show ¬ ((1 : ℝ) - 1 / 4 = 0)
      norm_num))
    (fun h1 => absurd (congrArg Subtype.val h1) (by
      show ¬ ((1 : ℝ) - 1 / 4 = 1)
      norm_num))
    (r.symm.trans (key.symm.trans l))

end Sphere

section Interchange

variable (Z : SequentialSpectrum.{0})

/-- The interchange map `ΩZ ∧ S¹ → Ω (Z ∧ S¹)`, `[p, t] ↦ (s ↦ [p s, t])`, of a spectrum `Z`. -/
def loopSuspensionInterchange : Z.loop.suspension ⟶ Z.suspension.loop :=
  Z.loop.suspension.loopUnit ≫ SequentialSpectrum.loopMap
    (swapCircles Z.loop ≫ SequentialSpectrum.suspensionMap Z.loopCounit)

theorem loopSuspensionInterchange_app_mk (n : ℕ) (p : Path (Z.base n) (Z.base n)) (t s : I) :
    (show Path (Z.suspension.base n) (Z.suspension.base n) from
      SequentialSpectrum.Hom.app (loopSuspensionInterchange Z) n (Quot.mk _ (p, t))) s =
      Quot.mk _ (p s, t) := rfl

/-- The interchange map `ΩZ ∧ S¹ → Ω (Z ∧ S¹)` is a weak equivalence of spectra. -/
theorem weakEquivalences_loopSuspensionInterchange :
    SequentialSpectrum.weakEquivalences (loopSuspensionInterchange Z) := by
  have h : swapCircles Z.loop ≫ swapCircles Z.loop = 𝟙 _ := swapCircles_swapCircles Z.loop
  have hiso : IsIso (swapCircles Z.loop) := ⟨⟨_, h, h⟩⟩
  exact MorphismProperty.comp_mem _ _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2 (MorphismProperty.comp_mem _ _ _
      (SequentialSpectrum.weakEquivalences_of_isIso _)
      (SequentialSpectrum.weakEquivalences_suspensionMap _
        (SequentialSpectrum.weakEquivalences_loopCounit Z))))

end Interchange

/-- The equivariant map `X^γ ∧ S¹ → (X ∧ S¹)^γ`, `[p, t] ↦ (s ↦ [p s, t])`. -/
def gammaTwistSuspension : (gammaTwist X).suspension ⟶ gammaTwist X.suspension :=
  Hom.mk (X := (gammaTwist X).suspension) (Y := gammaTwist X.suspension)
    (loopSuspensionInterchange X.suspension.toSequentialSpectrum)
    fun _ _ => Quot.ind fun _ => Path.ext (funext fun _ => rfl)

/-- The twist by `γ` commutes with the suspension: the map `X^γ ∧ S¹ → (X ∧ S¹)^γ` is a Borel weak
equivalence, so the suspension of the twist and the twist of the suspension are isomorphic in
`ho Sh_{ℤ/2}`. -/
theorem borelWeakEquivalences_gammaTwistSuspension :
    borelWeakEquivalences ℤˣ (gammaTwistSuspension X) :=
  weakEquivalences_loopSuspensionInterchange X.suspension.toSequentialSpectrum

/-- The equivariant map `X^δ ∧ S¹ → (X ∧ S¹)^δ`, `[p, t] ↦ (s ↦ [[x, t], u])` where
`p s = [x, u]`. -/
def deltaTwistSuspension : (deltaTwist X).suspension ⟶ deltaTwist X.suspension :=
  Hom.mk (X := (deltaTwist X).suspension) (Y := deltaTwist X.suspension)
    (loopSuspensionInterchange X.smashSign.toSequentialSpectrum ≫
      SequentialSpectrum.loopMap (swapCircles X.toSequentialSpectrum))
    fun n g => Quot.ind fun r => Path.ext (funext fun s => by
      have key : ∀ (z : X.smashSign.space n) (t : I),
          SequentialSpectrum.Hom.app (swapCircles X.toSequentialSpectrum) n
              (Quot.mk _ (X.smashSign.act n g z, t)) =
            X.suspension.smashSign.act n g
              (SequentialSpectrum.Hom.app (swapCircles X.toSequentialSpectrum) n
                (Quot.mk _ (z, t))) :=
        Quot.ind fun _ _ => rfl
      exact key ((show Path (X.smashSign.base n) (X.smashSign.base n) from r.1) s) r.2)

/-- The twist by `δ` commutes with the suspension: the map `X^δ ∧ S¹ → (X ∧ S¹)^δ` is a Borel weak
equivalence. -/
theorem borelWeakEquivalences_deltaTwistSuspension :
    borelWeakEquivalences ℤˣ (deltaTwistSuspension X) := by
  have h : SequentialSpectrum.loopMap (swapCircles X.toSequentialSpectrum) ≫
      SequentialSpectrum.loopMap (swapCircles X.toSequentialSpectrum) = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun n p => Path.ext (funext fun t => ?_)
    exact congrArg (fun f : X.toSequentialSpectrum.suspension.suspension ⟶
        X.toSequentialSpectrum.suspension.suspension =>
      SequentialSpectrum.Hom.app f n (p t)) (swapCircles_swapCircles X.toSequentialSpectrum)
  have hiso : IsIso (SequentialSpectrum.loopMap (swapCircles X.toSequentialSpectrum)) :=
    ⟨⟨_, h, h⟩⟩
  have hw : SequentialSpectrum.weakEquivalences
      (SequentialSpectrum.loopMap (swapCircles X.toSequentialSpectrum)) :=
    SequentialSpectrum.weakEquivalences_of_isIso _
  exact MorphismProperty.comp_mem _ _ _
    (weakEquivalences_loopSuspensionInterchange X.smashSign.toSequentialSpectrum) hw

/-- The suspension of an equivariant map of `ℤ/2`-spectra. -/
def suspendHom {X Y : GSpectrum.{0} ℤˣ} (j : X ⟶ Y) : X.suspension ⟶ Y.suspension :=
  ⟨SequentialSpectrum.suspensionMap j.hom, fun n g => Quot.ind fun p =>
    congrArg (Quot.mk _) (Prod.ext (j.hom_act n g p.1) rfl)⟩

/-- Iterated suspensions preserve the existence of a Borel weak equivalence. -/
theorem exists_borelWeakEquivalences_iterate_suspension {X Y : GSpectrum.{0} ℤˣ} (j : X ⟶ Y)
    (hj : borelWeakEquivalences ℤˣ j) (k : ℕ) :
    ∃ f : GSpectrum.suspension^[k] X ⟶ GSpectrum.suspension^[k] Y,
      borelWeakEquivalences ℤˣ f := by
  induction k generalizing X Y with
  | zero => exact ⟨j, hj⟩
  | succ k ih =>
    exact ih (suspendHom j) (SequentialSpectrum.weakEquivalences_suspensionMap j.hom hj)

/-- The twist by `γ` commutes with every iterated suspension: there is a Borel weak equivalence
`Σ^k (X^γ) → (Σ^k X)^γ`. -/
theorem exists_borelWeakEquivalences_iterate_suspension_gammaTwist (k : ℕ) :
    ∃ f : GSpectrum.suspension^[k] (gammaTwist X) ⟶ gammaTwist (GSpectrum.suspension^[k] X),
      borelWeakEquivalences ℤˣ f := by
  induction k generalizing X with
  | zero => exact ⟨𝟙 _, SequentialSpectrum.weakEquivalences.id_mem _⟩
  | succ k ih =>
    obtain ⟨f₁, hf₁⟩ := exists_borelWeakEquivalences_iterate_suspension (gammaTwistSuspension X)
      (borelWeakEquivalences_gammaTwistSuspension X) k
    obtain ⟨f₂, hf₂⟩ := ih X.suspension
    exact ⟨f₁ ≫ f₂, SequentialSpectrum.weakEquivalences.comp_mem _ _ hf₁ hf₂⟩

/-- The shifted twist `Σ^k (X^γ)` and the twist of the shift `(Σ^k X)^γ` are isomorphic in the
homotopy category `ho Sh_{ℤ/2}` of Borel `ℤ/2`-spectra, for every `k`. -/
theorem nonempty_iso_iterate_suspension_gammaTwist (k : ℕ) :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (GSpectrum.suspension^[k] (gammaTwist X)) ≅
      (toBorelHomotopyCategory ℤˣ).obj (gammaTwist (GSpectrum.suspension^[k] X))) := by
  obtain ⟨f, hf⟩ := exists_borelWeakEquivalences_iterate_suspension_gammaTwist X k
  exact ⟨Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) f hf⟩

/-- The twist by `δ` commutes with every iterated suspension: there is a Borel weak equivalence
`Σ^k (X^δ) → (Σ^k X)^δ`. -/
theorem exists_borelWeakEquivalences_iterate_suspension_deltaTwist (k : ℕ) :
    ∃ f : GSpectrum.suspension^[k] (deltaTwist X) ⟶ deltaTwist (GSpectrum.suspension^[k] X),
      borelWeakEquivalences ℤˣ f := by
  induction k generalizing X with
  | zero => exact ⟨𝟙 _, SequentialSpectrum.weakEquivalences.id_mem _⟩
  | succ k ih =>
    obtain ⟨f₁, hf₁⟩ := exists_borelWeakEquivalences_iterate_suspension (deltaTwistSuspension X)
      (borelWeakEquivalences_deltaTwistSuspension X) k
    obtain ⟨f₂, hf₂⟩ := ih X.suspension
    exact ⟨f₁ ≫ f₂, SequentialSpectrum.weakEquivalences.comp_mem _ _ hf₁ hf₂⟩

/-- The relation `γ + δ = 0`, read on the twists of every `ℤ/2`-spectrum `X`: the twist by `γ` of
the twist by `δ` is isomorphic to `X` in `ho Sh_{ℤ/2}`, through the Borel weak equivalences
`(X^δ)^γ = Ω^σ (Ω (X ∧ S^σ) ∧ S¹) → Ω^σ (X ∧ S^σ) ← X`. -/
theorem nonempty_iso_gammaTwist_deltaTwist :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (gammaTwist (deltaTwist X)) ≅
      (toBorelHomotopyCategory ℤˣ).obj X) := by
  have ha : borelWeakEquivalences ℤˣ
      (show gammaTwist (deltaTwist X) ⟶ X.smashSign.signLoop from
        signLoopMap (circleLoopCounit X.smashSign)) :=
    (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (borelWeakEquivalences_circleLoopCounit X.smashSign)
  exact ⟨Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _ ha ≪≫
    (Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _
      (borelWeakEquivalences_signLoopUnit X)).symm⟩

/-- The relation `δ + γ = 0`, read on the twists of every `ℤ/2`-spectrum `X`: the twist by `δ` of
the twist by `γ` is isomorphic to `X` in `ho Sh_{ℤ/2}`, through the Borel weak equivalences
`(X^γ)^δ = Ω (Ω^σ (X ∧ S¹) ∧ S^σ) → Ω (X ∧ S¹) ← X`. -/
theorem nonempty_iso_deltaTwist_gammaTwist :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj (deltaTwist (gammaTwist X)) ≅
      (toBorelHomotopyCategory ℤˣ).obj X) := by
  have ha : borelWeakEquivalences ℤˣ
      (show deltaTwist (gammaTwist X) ⟶ X.suspension.loop from
        loopMap (signLoopCounit X.suspension)) :=
    (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (borelWeakEquivalences_signLoopCounit X.suspension)
  exact ⟨Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _ ha ≪≫
    (Localization.isoOfHom (borelWeakEquivalences ℤˣ).Q (borelWeakEquivalences ℤˣ) _
      (borelWeakEquivalences_circleLoopUnit X)).symm⟩

end GSpectrum
