/-
Distributions of a list over a list of rooms.
-/
import Canon.ChainFactorization.CellularGluing
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup

/-!
# Distributions

`ChainFactorization.distributions room r` lists the ways to cut `r` into one piece for each entry
of `room`, empty at `false`.

* `ChainFactorization.mem_distributions`: the pieces are those with flattening `r`, empty at
  `false` entries.
* `ChainFactorization.nodup_distributions`: each way occurs once.
* `ChainFactorization.distributions_map`: distributing commutes with maps of the entries.
-/

namespace ChainFactorization

variable {E F : Type*}

/-- A piece may be non-empty only at a `true` entry. -/
abbrev FitsRoom (room : List Bool) (pieces : List (List E)) : Prop :=
  List.Forall₂ (fun b p => b = false → p = []) room pieces

/-- **Membership**: the pieces flatten to `r` and fit the room. -/
theorem mem_distributions {room : List Bool} {r : List E} {pieces : List (List E)} :
    pieces ∈ distributions room r ↔ FitsRoom room pieces ∧ pieces.flatten = r := by
  induction room generalizing r pieces with
  | nil =>
    cases r <;> cases pieces <;> simp [distributions, FitsRoom]
  | cons b room ih =>
    cases b
    · simp only [distributions, List.mem_map, ih]
      constructor
      · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
        exact ⟨List.Forall₂.cons (fun _ => rfl) hp, by simp⟩
      · rintro ⟨hp, rfl⟩
        cases hp with
        | cons h hp =>
          obtain rfl := h rfl
          exact ⟨_, ⟨hp, rfl⟩, rfl⟩
    · simp only [distributions, List.mem_flatMap, List.mem_range, List.mem_map, ih]
      constructor
      · rintro ⟨i, hi, p, ⟨hp, hflat⟩, rfl⟩
        exact ⟨List.Forall₂.cons (by simp) hp, by simp [hflat]⟩
      · rintro ⟨hp, rfl⟩
        cases hp with
        | @cons _ q _ qs h hp =>
          refine ⟨q.length, ?_, qs, ⟨hp, ?_⟩, ?_⟩
          · simp only [List.flatten_cons, List.length_append]
            omega
          · simp
          · simp

/-- The number of pieces is that of the rooms. -/
theorem length_of_mem_distributions {room : List Bool} {r : List E} {pieces : List (List E)}
    (h : pieces ∈ distributions room r) : pieces.length = room.length :=
  (mem_distributions.1 h).1.length_eq.symm

/-- **Each distribution occurs once.** -/
theorem nodup_distributions (room : List Bool) (r : List E) : (distributions room r).Nodup := by
  induction room generalizing r with
  | nil => cases r <;> simp [distributions]
  | cons b room ih =>
    cases b
    · exact (ih r).map fun _ _ h => (List.cons.inj h).2
    · simp only [distributions]
      refine List.nodup_flatMap.2 ⟨fun i _ => (ih _).map fun _ _ h => (List.cons.inj h).2, ?_⟩
      refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun i hi j hj hij p hpi hpj => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hpi
      obtain ⟨c, -, hc⟩ := List.mem_map.1 hpj
      have h := congrArg List.length (List.cons.inj hc).1
      simp only [List.length_take, List.mem_range] at h hi hj
      omega

/-- Distributions commute with maps of the entries. -/
theorem distributions_map (f : E → F) (room : List Bool) (r : List E) :
    distributions room (r.map f) = (distributions room r).map (List.map (List.map f)) := by
  induction room generalizing r with
  | nil => cases r <;> simp [distributions]
  | cons b room ih =>
    cases b
    · simp [distributions, ih, List.map_map, Function.comp_def]
    · simp only [distributions, List.length_map, ← List.map_drop, ← List.map_take, ih,
        List.map_flatMap, List.map_map, Function.comp_def, List.map_cons]

end ChainFactorization
