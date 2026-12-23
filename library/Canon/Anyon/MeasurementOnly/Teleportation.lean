import Canon.Anyon.MeasurementOnly.Charge
import Canon.Anyon.MeasurementOnly.Measurement

/-!
# Anyonic teleportation by forced measurement

An anyon `A` of charge `a`, which may be entangled with other anyons `y`, and a vacuum pair
`B`, `C` of charges `a*`, `a`. Measuring the charges of the pairs `A B` and `B C` alternately
until `A B` is found in the vacuum moves the state of `A` to `C`. The cited page moves it the
other way, from `C` to `A`; below, "before teleportation" and "teleported" follow the page.

## Main definitions

* `Anyon.leftVacuumPairState`, `Anyon.rightVacuumPairState`: the state before teleportation and
  the teleported state, with a pair created from the vacuum at `A B` and at `B C`.
* `Anyon.teleportState`: these two states, indexed by the pair in the vacuum.
* `Anyon.teleportPairProj`: the projections of the two measured pairs.
* `Anyon.forcedMeasurement`: the alternating protocol.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {a : C} [Simple a]

/-- The combined state `|a,ā;0⟩₁₂ |0,a;ψ⟩_(12)3` from which teleportation starts in the source:
a normalised pair `d_a^{-1/2} coev` created from the vacuum at the anyons `A B`, on the left of the
anyon `C`, which carries `ψ`. The anyons `y` with which `C` may be entangled are untouched. Such
states are exactly those in which a measurement of `A B` is sure to find the vacuum
(`Anyon.existsUnique_leftVacuumPairState_iff`).

Convention: `A`, `B`, `C` are the source's anyons `1`, `2`, `3`; the other anyons are written as one object `y` on their left.

See more: bfn-measurement-only-topological p.3 -/
noncomputable def leftVacuumPairState (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)) :=
  ψ ≫ y ◁ ((λ_ a).inv ≫ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ▷ a ≫
    (α_ a p.dual a).hom)

/-- The teleported state: `ψ` on the anyon `A` and, on its right, the normalised pair
`d_a^{-1/2} coev'` at the anyons `B C`. It is exactly the source's post-measurement state
`d_a Π₀^(23)` of `Anyon.leftVacuumPairState`
(`Anyon.dim_smul_teleportPairProj_leftVacuumPairState`). Such states are exactly those in which a
measurement of `B C` is sure to find the vacuum (`Anyon.existsUnique_rightVacuumPairState_iff`).
With a unit vector `κ` chosen for the pair `B C` the teleported state is the phase `ϰ_a` times the
state with `ψ` on `A` and `κ` at `B C` (`Anyon.exists_phase_teleportState_false`, the state at
`false`).

Convention: `A`, `B`, `C` are the source's anyons `1`, `2`, `3`, the others one object `y` on their left. The pair is the cup `coev'` that the zigzag ties to `coev`, so this is `ϰ_a |ā,a;0⟩₂₃ |a,0;ψ⟩_1(23)` as a whole, the phase `ϰ_a` absorbed: an independently chosen ket for the pair `B C` differs by `ϰ_a`.

See more: bfn-measurement-only-topological p.3
See more: bfn-measurement-only-topological p.4 -/
noncomputable def rightVacuumPairState (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)) :=
  ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev'))

/-- The two states between which teleportation moves `ψ`, indexed by the pair that is in the
vacuum: at `true` the pair `A B`, with `ψ` on `C`, and at `false` the pair `B C`, with `ψ` on `A`.
The state at `false` is `d_a` times the vacuum projection of `B C` applied to that at `true`, and
the same with `A B` the other way (`Anyon.teleportPairProj_unit_teleportState_not`); with a unit
vector `κ` chosen for the pair `B C`, the state at `false` is the phase `ϰ_a` times the state with
`ψ` on `A` and `κ` at `B C`, and `ϰ_a` is `d_a` times the overlap of the two pairs, as in the source
(`Anyon.exists_phase_teleportState_false`).

Convention: `A`, `B`, `C` are the source's anyons `1`, `2`, `3`; `true` has the pair at `1 2`, `false` at `2 3`. The kets carry no separate `ϰ_a`, which the source puts before the second: the zigzag ties `coev'` to `coev` and absorbs it, with no one gauge for both orders of a self-dual `a`.

See more: bfn-measurement-only-topological p.3
See more: bfn-measurement-only-topological p.4
See more: standard textbooks -/
noncomputable def teleportState (p : UnitaryDual a) {t y : C} :
    Bool → (t ⟶ y ⊗ a) → (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)))
  | true, ψ => leftVacuumPairState p ψ
  | false, ψ => rightVacuumPairState p ψ

/-- The effect on the states of the outcome `c` in a measurement of the charge of the pair `A B`
(at `true`, the pair whose vacuum outcome is wanted) or of the pair `B C` (at `false`):
composition with the charge projection on the two factors and the identity on the others. The vacuum
outcome of `A B` takes the state with the pair `B C` in the vacuum to `1/d` times the other one
(`Anyon.teleportPairProj_input_vacuum`). The effect is the orthogonal projection on the states in
which the measured pair has the charge `c` (`Anyon.teleportPairProj_eq_iff`).

Convention: the two measured pairs are named by Booleans, `true` for `A B` and `false` for `B C`.

See more: bfn-measurement-only-topological p.2
See more: bfn-measurement-only-topological p.4 -/
noncomputable def teleportPairProj (p : UnitaryDual a) {t y : C} :
    Bool → SimpleClass C → (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) →
      (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)))
  | true, c, φ => φ ≫ y ◁
      ((α_ a p.dual a).inv ≫ chargeProj c (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom)
  | false, c, φ => φ ≫ y ◁ (a ◁ chargeProj c (p.dual ⊗ a))

open Classical in
/-- Forced measurement as an adaptive series of measurements of two pairs of anyons: `true` is
the pair for which the vacuum outcome is desired and `false` the pair that starts in the vacuum.
Measure the desired pair; if the outcome is the vacuum, halt; otherwise measure the initial pair,
whatever its outcome, then the desired pair again, and so on, halting at the first vacuum outcome
of the desired pair. Its complete records are the strings `f₁, e₂, f₂, …, eₙ, fₙ` in which `fₙ` is
the first vacuum among the `f` (`Anyon.forcedMeasurement_complete_iff`).

Convention: `true` is the pair to be forced to vacuum, `false` the pair starting in vacuum, whichever anyons they are: in the source's `Π^(23←12)` true is `23` and false `12`, in `Π^(12←23)` true is `12`. The initial `e₁ = 0` is no entry of a record; the operator of a record is `applyHistory`.

See more: bfn-measurement-only-topological p.5
See more: bfn-measurement-only-topological p.4
See more: bfn-measurement-only-topological p.6 -/
noncomputable def forcedMeasurement (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] :
    AdaptiveProtocol Bool (SimpleClass C) :=
  ⟨fun h =>
    if h.length % 2 = 0 then some true
    else if h.getLast? = some (SimpleClass.unit ℂ C) then none
    else some false⟩

end Anyon
