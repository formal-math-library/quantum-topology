/-
The linear maps of decorated cobordisms between the spaces of the non-semisimple TQFT.
-/
import Canon.CGP.StateSpace
import Canon.Lemmas.CGP.StateMapExists

/-!
# The map of a decorated cobordism

A decorated cobordism from `S` to `T` carries fillings of `S` to fillings of `T` by gluing, and so
induces exactly one linear map of the spaces of the two surfaces.

## Main definitions

* `tqftMap M`: that map, the value of the functor `V` at `M`.
-/

open scoped Manifold ContDiff
open CGP

noncomputable section

variable {r : ℕ} [NeZero r]

/-- The linear map `V(M) : V(∂₋M) → V(∂₊M)`, `[W] ↦ [M ∘ W]`, of a decorated cobordism `M`: the
one linear map which `M` induces.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.14 -/
def tqftMap {S T : DecoratedSurface r} (M : DecoratedCobordism S T) :
    StateSpace r S →ₗ[ℂ] StateSpace r T :=
  (exists_isStateMap M).choose

/-- `V(M)` is induced by `M`. -/
theorem isStateMap_tqftMap {S T : DecoratedSurface r} (M : DecoratedCobordism S T) :
    IsStateMap M (tqftMap M) :=
  (exists_isStateMap M).choose_spec

/-- A linear map induced by `M` is `V(M)`. -/
theorem CGP.IsStateMap.eq_tqftMap {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {f : StateSpace r S →ₗ[ℂ] StateSpace r T} (hf : IsStateMap M f) : f = tqftMap M := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W => LinearMap.ext_ring ?_)
  have := W.1.2
  obtain ⟨X, hX⟩ := W.2.exists_isGluing M
  exact (hf _ W.2 X hX).trans (isStateMap_tqftMap M _ W.2 X hX).symm

end
