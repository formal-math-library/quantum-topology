/-
The constants as a complex with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Truncation

/-!
# The complex of constants

The elements of a group `G`, as constant functions on a space, form a complex with local conditions
with zero differential.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.constants U G`
-/

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v

variable (U : Type u) (G : Type v) [AddCommGroup G]

/-- The elements of `G` if `n = 0`, and zero otherwise. -/
def constantsDegree (n : ℤ) : AddSubgroup G where
  carrier := {g | n ≠ 0 → g = 0}
  zero_mem' _ := rfl
  add_mem' hg hh hn := by rw [hg hn, hh hn, add_zero]
  neg_mem' hg hn := by rw [hg hn, neg_zero]

/-- The elements of `G` that as constant functions vanish on `V`. -/
def constantsVanishing (V : Set U) : AddSubgroup G where
  carrier := {g | V.Nonempty → g = 0}
  zero_mem' _ := rfl
  add_mem' hg hh hV := by rw [hg hV, hh hV, add_zero]
  neg_mem' hg hV := by rw [hg hV, neg_zero]

/-- The **constants** with values in `G` on the space `U`, as a complex with local conditions. -/
abbrev constants : LocalComplex.{u, v} U :=
  ofVanishing 0 (constantsDegree G) (constantsVanishing U G) (fun _ => rfl) (fun _ => zero_mem _)
    (fun _ _ h _ hg hV => hg (hV.mono h)) (fun _ => zero_mem _)
    (eq_top_iff.2 fun _ _ hV => (Set.not_nonempty_empty hV).elim)

variable {U G} {V : Set U} {n m : ℤ} {g : G}

theorem mem_constants : g ∈ (constants U G).P V n m ↔
    (n ≠ 0 → g = 0) ∧ (m < 0 → V.Nonempty → g = 0) :=
  mem_ofVanishing (d_degree := fun _ => zero_mem _) (d_vanish := fun _ => zero_mem _)

end FurtherNotions.DeligneWeight.LocalComplex
