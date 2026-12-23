import Mathlib.Algebra.Colimit.Module

/-!
# Direct limits of modules: zero components, a greatest index, zero transition maps

Three remarks on the direct limit `Module.DirectLimit G f` of modules `G i` along linear maps
`f i j : G i → G j`.

## Main statements

* `Module.DirectLimit.subsingleton_of_forall_subsingleton`: over a non-empty directed set, the
  direct limit of zero modules is zero.
* `Module.DirectLimit.bijective_of_of_isTop`: if the index set of a directed system has a
  greatest element `t`, the canonical map `G t → Module.DirectLimit G f` is bijective.
* `Module.DirectLimit.subsingleton_of_forall_self_eq_zero`: if the maps `f i i` are zero, the
  direct limit is zero.
-/

namespace Module.DirectLimit

variable {R : Type*} [Semiring R] {ι : Type*} [Preorder ι] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

/-- Over a non-empty directed set, the direct limit of zero modules is zero. -/
theorem subsingleton_of_forall_subsingleton [Nonempty ι] [IsDirectedOrder ι]
    (h : ∀ i, Subsingleton (G i)) : Subsingleton (DirectLimit G f) :=
  subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨i, x, rfl⟩ := exists_of z
    rw [Subsingleton.elim x 0, map_zero]

/-- If the index set of a directed system of modules has a greatest element `t`, the direct
limit is the module at `t`: the canonical map from it is bijective. -/
theorem bijective_of_of_isTop [DirectedSystem G (f · · ·)] [IsDirectedOrder ι] {t : ι}
    (ht : IsTop t) : Function.Bijective (of R ι G f t) := by
  have : Nonempty ι := ⟨t⟩
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · obtain ⟨j, hj, hxy⟩ := exists_eq_of_of_eq h
    have h' := congrArg (f j t (ht j)) hxy
    rw [DirectedSystem.map_map' (f := f), DirectedSystem.map_map' (f := f)] at h'
    have hx := DirectedSystem.map_self' (f := f) x
    have hy := DirectedSystem.map_self' (f := f) y
    exact hx.symm.trans (h'.trans hy)
  · obtain ⟨i, x, rfl⟩ := exists_of z
    exact ⟨f i t (ht i) x, of_f⟩

/-- If every map `f i i` of the family is zero, the direct limit is zero. -/
theorem subsingleton_of_forall_self_eq_zero [Nonempty ι] [IsDirectedOrder ι]
    (h : ∀ i, f i i le_rfl = 0) : Subsingleton (DirectLimit G f) :=
  subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨i, x, rfl⟩ := exists_of z
    rw [← of_f (hij := le_refl i), h i, LinearMap.zero_apply, map_zero]

end Module.DirectLimit
