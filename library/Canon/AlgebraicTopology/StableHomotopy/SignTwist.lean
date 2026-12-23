import Canon.AlgebraicTopology.StableHomotopy.EquivariantSmash
import Canon.Lemmas.StableHomotopy.Loop

/-!
# The twists `X^γ` and `X^δ` of a `ℤ/2`-spectrum

For the real sign representation `σ` of `ℤ/2` and the virtual representations `γ = 1 - σ` and
`δ = σ - 1`, Freed–Hopkins §6.2.3 define `X^γ = S^γ ∧ X` and `X^δ = S^δ ∧ X` for a
`ℤ/2`-spectrum `X`. The group `ℤ/2` is `ℤˣ = {1, -1}`; the sphere `S^σ` is the interval `[0, 1]`
with its end points identified, on which `-1` acts by the reflection `t ↦ 1 - t`. The sphere
`S^{-σ}` is the dual of `S^σ`, so smashing with it is modelled by the loops `Ω^σ` on which `-1`
acts through the reflection of the loop parameter as well; likewise `S^{-1}` is modelled by `Ω`.

## Main definitions

* `GSpectrum.signReflection`: the action of `ℤˣ` on `[0, 1]` by the reflection.
* `GSpectrum.smashSign X`: the `ℤ/2`-spectrum `X ∧ S^σ`.
* `GSpectrum.loop Y`: the loop spectrum `ΩY` of a naive `G`-spectrum, with the pointwise action.
* `GSpectrum.signLoop Y`: the loop spectrum `Ω^σ Y` of a `ℤ/2`-spectrum, on which `-1` acts on a
  loop through `Y` and through the reflection of the loop parameter.
* `GSpectrum.gammaTwist X`: the twist `X^γ`; `GSpectrum.deltaTwist X`: the twist `X^δ`.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace GSpectrum

/-- The action of `ℤˣ = {1, -1}` on the interval `[0, 1]` in which `-1` acts by the reflection
`t ↦ 1 - t`. On `[0, 1]` with its end points identified it is the action on the sphere `S^σ`, the
one-point compactification of the real sign representation `σ`, on which `-1` acts by `x ↦ -x`. -/
def signReflection : ℤˣ →* Equiv.Perm I where
  toFun g := if g = 1 then 1 else
    ⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact Equiv.ext fun t => (unitInterval.symm_symm t).symm

theorem signReflection_apply (g : ℤˣ) (t : I) :
    signReflection g t = if g = 1 then t else unitInterval.symm t := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rfl

theorem continuous_signReflection : Continuous fun p : ℤˣ × I => signReflection p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact continuous_id
    · exact unitInterval.continuous_symm

theorem signReflection_mem (g : ℤˣ) (t : I) (ht : t ∈ ({0, 1} : Set I)) :
    signReflection g t ∈ ({0, 1} : Set I) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ht
  · rcases ht with rfl | rfl
    · exact Or.inr unitInterval.symm_zero
    · exact Or.inl unitInterval.symm_one

theorem signReflection_signReflection (g : ℤˣ) (t : I) :
    signReflection g (signReflection g t) = t := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact unitInterval.symm_symm t

/-- The `ℤ/2`-spectrum `X ∧ S^σ`: the smash product of a naive `ℤ/2`-spectrum with the sphere
`S^σ = [0, 1]/{0, 1}` of the sign representation, on which `-1` acts by `t ↦ 1 - t`; the group
acts diagonally. -/
def smashSign (X : GSpectrum.{0} ℤˣ) : GSpectrum.{0} ℤˣ :=
  X.smashPair I {0, 1} signReflection continuous_signReflection signReflection_mem 0

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The loop spectrum `ΩY` of a naive `G`-spectrum: the `n`-th space is the space of loops of `Y_n`
at the base point, and `G` acts on a loop pointwise, `(g • p) t = g • p t`. -/
def loop (Y : GSpectrum.{u} G) : GSpectrum.{u} G where
  toSequentialSpectrum := Y.toSequentialSpectrum.loop
  act n g p :=
    { toFun := fun t => Y.act n g (p t)
      continuous_toFun := (Y.continuous_act n).comp (continuous_const.prodMk p.continuous)
      source' := by rw [p.source]; exact Y.act_base n g
      target' := by rw [p.target]; exact Y.act_base n g }
  act_one n p := Path.ext (funext fun t => Y.act_one n (p t))
  act_mul n g h p := Path.ext (funext fun t => Y.act_mul n g h (p t))
  continuous_act n := Path.continuous_uncurry_iff.1 ((Y.continuous_act n).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  act_base n g := Path.ext (funext fun _ => Y.act_base n g)
  act_structMap n g s p := Path.ext (funext fun t => Y.act_structMap n g s (p t))

/-- The loop spectrum `Ω^σ Y` of a naive `ℤ/2`-spectrum, the spectrum of pointed maps from the
sphere `S^σ` of the sign representation: the `n`-th space is the space of loops of `Y_n` at the
base point, and the group acts on a loop by conjugation, through `Y` and through the reflection
of the loop parameter: `(g • p) t = g • p (g • t)`, so that `((-1) • p) t = (-1) • p (1 - t)`. -/
def signLoop (Y : GSpectrum.{0} ℤˣ) : GSpectrum.{0} ℤˣ where
  toSequentialSpectrum := Y.toSequentialSpectrum.loop
  act n g p :=
    { toFun := fun t => Y.act n g (p (signReflection g t))
      continuous_toFun := (Y.continuous_act n).comp (continuous_const.prodMk
        (p.continuous.comp (continuous_signReflection.comp (continuous_const.prodMk continuous_id))))
      source' := by
        rcases signReflection_mem g 0 (Or.inl rfl) with h | h <;> rw [h]
        · rw [p.source]; exact Y.act_base n g
        · rw [p.target]; exact Y.act_base n g
      target' := by
        rcases signReflection_mem g 1 (Or.inr rfl) with h | h <;> rw [h]
        · rw [p.source]; exact Y.act_base n g
        · rw [p.target]; exact Y.act_base n g }
  act_one n p := Path.ext (funext fun t => Y.act_one n (p t))
  act_mul n g h p := Path.ext (funext fun t => by
    show Y.act n (g * h) (p (signReflection (g * h) t)) =
      Y.act n g (Y.act n h (p (signReflection h (signReflection g t))))
    rw [Y.act_mul, mul_comm g h, map_mul]
    rfl)
  continuous_act n := continuous_prod_of_discrete_left.2 fun g =>
    Path.continuous_uncurry_iff.1 ((Y.continuous_act n).comp (continuous_const.prodMk
      (continuous_eval.comp (continuous_fst.prodMk (continuous_signReflection.comp
        (continuous_const.prodMk continuous_snd))))))
  act_base n g := Path.ext (funext fun _ => Y.act_base n g)
  act_structMap n g s p := Path.ext (funext fun t =>
    Y.act_structMap n g s (p (signReflection g t)))

/-- The twist `X^γ = S^γ ∧ X` of a `ℤ/2`-spectrum `X` by the virtual representation
`γ = 1 - σ`, where `σ` is the real sign representation of `ℤ/2` and `1` the trivial
one-dimensional representation. For the sphere spectrum it is `S^γ`, the equivariant Thom spectrum
of `γ` (`GSpectrum.exists_iso_gammaTwist_equivariantThomSpectrum`), and `X^γ` is the smash product
of `X` with it (`GSpectrum.nonempty_iso_gammaTwist_smashProduct`, for the form `GSpectrum.signThom`
of `S^γ` by `GSpectrum.nonempty_iso_signThom_gammaTwist`). Smashing with `S^σ` is an equivalence of
`ho Sh_{ℤ/2}` (`GSpectrum.isEquivalence_hoSmashSign`), so `S^σ ∧ X^γ ≅ S¹ ∧ X` determines `X^γ`
(`GSpectrum.nonempty_iso_gammaTwist_iff`).

See more: freed-hopkins-reflection-positivity-invertible-phases p.47
See more: standard textbooks
Convention: `ℤ/2` is `ℤˣ`; a `ℤ/2`-spectrum is a naive one; `S^γ ∧ X` is the object of `ho Sh_{ℤ/2}` with `S^σ ∧ S^γ ∧ X ≅ S¹ ∧ X`, modelled for every `X` by `Ω^σ (X ∧ S¹)`, the pointed maps from `S^σ` into the suspension of `X`, as the dual of `S^σ` is `S^{-σ}`. -/
def gammaTwist (X : GSpectrum.{0} ℤˣ) : GSpectrum.{0} ℤˣ :=
  X.suspension.signLoop

/-- The twist `X^δ = S^δ ∧ X` of a `ℤ/2`-spectrum `X` by the virtual representation `δ = σ - 1`,
where `σ` is the real sign representation of `ℤ/2` and `1` the trivial one-dimensional
representation. It is the smash product of `X` with `S⁻¹ ∧ S^σ`
(`GSpectrum.nonempty_iso_deltaTwist_smashProduct`), and the `ℤ/2`-spectrum `Y` with
`S¹ ∧ Y ≃ S^σ ∧ X`, by `GSpectrum.nonempty_iso_deltaTwist_iff`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.47
See more: standard textbooks
Convention: `ℤ/2` is `ℤˣ`; a `ℤ/2`-spectrum is a naive one; `S^δ ∧ X` is the object of `ho Sh_{ℤ/2}` with `S¹ ∧ S^δ ∧ X ≅ S^σ ∧ X`, modelled for every `X` by `Ω (X ∧ S^σ)`, the loop spectrum of the smash product with `S^σ`, as smashing with `S^{-1}` is taking loops. -/
def deltaTwist (X : GSpectrum.{0} ℤˣ) : GSpectrum.{0} ℤˣ :=
  X.smashSign.loop

end GSpectrum
