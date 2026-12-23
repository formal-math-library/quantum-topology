import Canon.Lemmas.Complexity.PolyTime.Cases
import Canon.Lemmas.Complexity.PolyTime.List

/-!
# Families indexed by a finite type, in polynomial time

A family `f : ι → X` of values of a coded type, indexed by a finite type, is written as the list
of its values along a fixed enumeration of `ι` (`Complexity.PCode.instPi`). A function into such
families is computed in polynomial time as soon as each of its components is
(`Complexity.PolyTime.pi`), each component of a family is computed in polynomial time
(`Complexity.PolyTime.apply`), and a sum over a fixed finite set is computed in polynomial time
when the addition is (`Complexity.PolyTime.finsetSum_of_add`).
-/

namespace Complexity

open PCode

variable {α β : Type} [PCode α] [PCode β] {ι : Type} [Fintype ι] {X : Type} [PCode X]

/-- A family indexed by a finite type is written as the list of its values along an enumeration
of the indices. -/
noncomputable instance PCode.instPi (ι : Type) [Fintype ι] (X : Type) [PCode X] :
    PCode (ι → X) :=
  PCode.ofInjective (fun f : ι → X => (Finset.univ : Finset ι).toList.map f) fun _ _ h =>
    funext fun i => List.map_inj_left.1 h i (Finset.mem_toList.2 (Finset.mem_univ i))

/-- The size of a family is the sum of the sizes of its values, one more for each. -/
theorem PCode.size_pi (f : ι → X) : size f = ∑ i, (size (f i) + 1) := by
  have key : ∀ L : List ι, size (L.map f) = (L.map fun i => size (f i) + 1).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.map_cons, size_cons, ih, List.map_cons, List.sum_cons]; omega
  exact (key _).trans (Finset.sum_map_toList _ _)

/-- Every function on an empty type is computed in polynomial time. -/
theorem PolyTime.of_isEmpty [IsEmpty α] (f : α → β) : PolyTime f :=
  PolyTime.of_polyFun (polyFun_const []) fun a => isEmptyElim a

/-- A function `f` is computed in polynomial time if `fun a => some (f a)` is. -/
theorem PolyTime.of_optionSome {f : α → β} (hf : PolyTime fun a => some (f a)) : PolyTime f := by
  cases isEmpty_or_nonempty α with
  | inl h => exact PolyTime.of_isEmpty f
  | inr h =>
    obtain ⟨a₀⟩ := h
    exact (hf.getD (polyTime_const (f a₀))).congr fun a => rfl

/-- A function into the families indexed by a finite type is computed in polynomial time if
each of its components is. -/
@[fun_prop]
theorem PolyTime.pi {f : α → ι → X} (hf : ∀ i, PolyTime fun a => f a i) :
    PolyTime fun a i => f a i := by
  have key : ∀ L : List ι, PolyTime fun a => L.map (f a) := by
    intro L
    induction L with
    | nil => exact polyTime_const []
    | cons i L ih => exact (hf i).cons ih
  exact key Finset.univ.toList

/-- Each component of a function into the families indexed by a finite type that is computed in
polynomial time is computed in polynomial time. -/
theorem PolyTime.apply {f : α → ι → X} (hf : PolyTime f) (i : ι) : PolyTime fun a => f a i := by
  have key : ∀ L : List ι, i ∈ L → (PolyTime fun a => L.map (f a)) → PolyTime fun a => f a i := by
    intro L
    induction L with
    | nil => exact fun h => absurd h List.not_mem_nil
    | cons j L ih =>
      intro hi hL
      by_cases hij : i = j
      · subst hij
        exact PolyTime.of_optionSome (hL.head?.congr fun a => rfl)
      · exact ih ((List.mem_cons.1 hi).resolve_left hij) (hL.tail.congr fun a => rfl)
  exact key _ (Finset.mem_toList.2 (Finset.mem_univ i)) hf

/-- The value of a family at a fixed index is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_apply (i : ι) : PolyTime fun f : ι → X => f i :=
  PolyTime.apply polyTime_id i

/-- The sum, over a fixed finite set, of functions computed in polynomial time, for an addition
computed in polynomial time. -/
theorem PolyTime.finsetSum_of_add {Y : Type} [PCode Y] [AddCommMonoid Y]
    (hadd : PolyTime fun p : Y × Y => p.1 + p.2) {κ : Type*} (s : Finset κ) {f : κ → α → Y}
    (hf : ∀ i ∈ s, PolyTime (f i)) : PolyTime fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (polyTime_const 0).congr fun a => Finset.sum_empty.symm
  | insert i s hi ih =>
    exact (hadd.comp ((hf i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))).congr
        fun a => (Finset.sum_insert (f := fun j => f j a) hi).symm

end Complexity
