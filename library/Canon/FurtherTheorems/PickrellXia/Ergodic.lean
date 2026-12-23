/-
Ergodic actions on measure classes, and mapping classes acting on representations.
-/
import Canon.FurtherTheorems.PickrellXia
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Ergodic actions on measure classes

A measure class is given by its null sets.  A group acts ergodically on it, if it keeps the class
and if every measurable set that it keeps is null or has a null complement.  The group of pointed
mapping classes of a surface acts on the representations of the fundamental group.

## Main definitions

* `FurtherTheorems.PickrellXia.IsErgodicOn Γ N C`: the group `Γ` acts ergodically on the set `C` with
  the null sets `N`.
* `FurtherTheorems.PickrellXia.representationAction o x G`: the action of `Mod(S, x)` on the
  representations of `π₁(S, x)` in `G`.
-/

open MeasureTheory
open scoped Manifold Pointwise

namespace FurtherTheorems.PickrellXia

/-- The group `Γ`, which acts on `X`, acts **ergodically** on the subset `C` of `X` with its measure
class.  The class is given by its null sets `N`, which are those of a `σ`-finite measure on `X`.
The group keeps the class and the set `C`, and a measurable subset of `C` that it keeps is null or
has a null complement in `C`.

See more: pickrell-xia-ergodicity-mapping-class p.1
See more: thurston-gt3m-notes p.123
Convention: a measure class is given by its null sets; the set `C` is measurable and may be null. -/
structure IsErgodicOn (Γ : Type*) {X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    (N : Set X → Prop) (C : Set X) : Prop where
  /-- The null sets are those of a measure. -/
  exists_measure : ∃ μ : Measure X, SigmaFinite μ ∧ ∀ A, N A ↔ μ A = 0
  /-- The set is measurable. -/
  measurableSet : MeasurableSet C
  /-- The group keeps the measure class. -/
  null_smul_iff (g : Γ) (A : Set X) : N (g • A) ↔ N A
  /-- The group keeps the set. -/
  smul_eq (g : Γ) : g • C = C
  /-- A measurable subset that the group keeps is null or has a null complement. -/
  null_or_null_diff ⦃A : Set X⦄ (hAC : A ⊆ C) (hA : MeasurableSet A) (h : ∀ g : Γ, g • A = A) :
    N A ∨ N (C \ A)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (x : S) (G : Type*) [Group G]

/-- The **action of pointed mapping classes on representations** of the fundamental group in `G`:
the class of a homeomorphism `f` takes a representation `φ` of `π₁(S, x)` to `φ ∘ f⁻¹`, where `f⁻¹`
stands for the automorphism that it induces.

See more: pickrell-xia-ergodicity-mapping-class p.1
See more: goldman-symplectic-nature p.2
Convention: the inverse makes this an action from the left; the source leaves the order of composition open. -/
@[reducible]
noncomputable def representationAction :
    MulAction (Surface.HomeoMod o {x}) (FundamentalGroup.Concat S x →* G) where
  smul f φ := φ.comp (fundamentalGroupAction o x f⁻¹).toMonoidHom
  one_smul φ := by
    change φ.comp (fundamentalGroupAction o x 1⁻¹).toMonoidHom = φ
    rw [inv_one, map_one]
    rfl
  mul_smul f g φ := by
    change φ.comp (fundamentalGroupAction o x (f * g)⁻¹).toMonoidHom = _
    rw [mul_inv_rev, map_mul]
    rfl

end FurtherTheorems.PickrellXia
