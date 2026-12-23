import Canon.AlgebraicTopology.Spectrum.Global.Burnside
import Mathlib.Algebra.Group.TypeTags.Finite

open CategoryTheory

noncomputable section

namespace BurnsideWidening

/-- The two-point set on which `n ∈ ℤ` acts by the `n`-th power of the transposition, as an
object of the Burnside category `B_ℤ` of the infinite cyclic group: the generator swaps the two
points, so the action is not trivial. -/
def twoPointObject : BurnsideCategory.{0} (Multiplicative ℤ) :=
  letI : MulAction (Multiplicative ℤ) (Fin 2) :=
    MulAction.compHom (Fin 2) (zpowersHom (Equiv.Perm (Fin 2)) (Equiv.swap 0 1))
  ⟨Action.FintypeCat.ofMulAction (Multiplicative ℤ) (FintypeCat.of (Fin 2))⟩

/-- In `B_ℤ`, the generator `1 ∈ ℤ` moves the point `0` of the two-point object to `1`. -/
theorem twoPointObject_generator_moves :
    (twoPointObject.obj.ρ (Multiplicative.ofAdd (1 : ℤ))).hom
        (show twoPointObject.obj.V from (0 : Fin 2)) =
      (show twoPointObject.obj.V from (1 : Fin 2)) := by
  change (zpowersHom (Equiv.Perm (Fin 2)) (Equiv.swap 0 1) (Multiplicative.ofAdd 1)) 0 =
    (1 : Fin 2)
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  exact Equiv.swap_apply_left 0 1

/-- The span `X ← ∅ → X` on the two-point object `X` is a 1-morphism of `B_ℤ` whose left leg is
not an isomorphism: `B_G` at the infinite group `ℤ` has spans, not maps, as 1-morphisms. -/
theorem exists_hom_left_not_isIso :
    ∃ S : BurnsideCategory.Hom twoPointObject twoPointObject, ¬ IsIso S.of.l := by
  let e : Action.trivial (Multiplicative ℤ) (FintypeCat.of PEmpty) ⟶ twoPointObject.obj :=
    ⟨FintypeCat.homMk PEmpty.elim, fun _ => by ext x; exact x.elim⟩
  refine ⟨⟨⟨_, e, e, trivial, trivial⟩⟩, ?_⟩
  intro h
  exact PEmpty.elim ((@inv _ _ _ _ e h).hom (show twoPointObject.obj.V from (0 : Fin 2)))

/-- The witness of the width: `B_G` at `G = ℤ` has a 1-morphism from the two-point object to
itself that is a span and not a map, while `ℤ` is not finite, the source's assumption on `G`. -/
theorem widening :
    (∃ S : BurnsideCategory.Hom twoPointObject twoPointObject, ¬ IsIso S.of.l) ∧
      ¬ Finite (Multiplicative ℤ) :=
  ⟨exists_hom_left_not_isIso, not_finite_iff_infinite.mpr inferInstance⟩

end BurnsideWidening
