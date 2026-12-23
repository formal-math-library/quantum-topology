/-
Monads on infinity-categories and their modules.
-/
import Canon.InfinityCat.EndomorphismMonoidal
import Canon.InfinityCat.LeftModules

/-!
# Monads on infinity-categories

A monad on an infinity-category `C` is an algebra object of `Fun(C, C)` under composition, and
its modules are the left modules over it in `C`, on which `Fun(C, C)` acts by evaluation.

## Main definitions

* `InfinityCat.monads C`: the infinity-category of monads on `C`.
* `InfinityCat.monadEndofunctor C T`: the endofunctor underlying a monad.
* `InfinityCat.monadModules C T`: the infinity-category `LMod_T(C)`.
* `InfinityCat.monadModulesForget C T`: the forgetful map from it to `C`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable (C : SSet.{u})

/-- The infinity-category `Alg(Fun(C, C))` of *monads* on `C`: the algebra objects of the
composition monoidal structure on the endofunctors of `C`.  A monad is a vertex.

See more: lurie-ha p.657
Convention: algebra objects are taken in the model over `N(Δᵒᵖ)`; `C` may be any simplicial set. -/
noncomputable abbrev monads : SSet.{u} :=
  algebraObjects (compositionMonoidal C)

variable {C}

/-- An object of the composition monoidal structure over `[1]` has one entry. -/
theorem len_eq_one_of_mem (v : (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) _⦋0⦌)
    (i : Fin 1) :
    ((show Export.RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from v.1).chain.obj i).len
      = 1 := by
  obtain ⟨θ, hθ⟩ := v.2
  exact (congrArg (fun σ : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 =>
    ((σ.obj i).unop.shape 0).len) hθ).symm

/-- The endofunctor of `C` given by an object of the composition monoidal structure over `[1]`:
the single entry of its family. -/
noncomputable def endofunctorOfVertex
    (v : (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) _⦋0⦌) : C ⟶ C :=
  (homVertexEquiv C C).symm
    ((show Export.RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from v.1).family ⦋0⦌ (𝟙 _)
      (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one (len_eq_one_of_mem v _).symm)))

variable (C)

/-- The endofunctor underlying a monad `T` on `C`: its value at `[1]`.

See more: lurie-ha p.657
Convention: read off the family of one endofunctor that the algebra takes at `[1]`, as a map from `C` to itself. -/
noncomputable def monadEndofunctor (T : (monads C) _⦋0⦌) : C ⟶ C :=
  endofunctorOfVertex ((algebraForget (compositionMonoidal C)).app _ T)

/-- The infinity-category `LMod_T(C)` of *modules over a monad* `T` on `C`: the left modules
over the algebra `T` in `C`, on which the endofunctors act by evaluation.

See more: lurie-ha p.657
Convention: left modules are taken in the model over `N(Δᵒᵖ)`, as the strict fibre over `T` of the modules mapping to algebras. -/
noncomputable abbrev monadModules (T : (monads C) _⦋0⦌) : SSet.{u} :=
  leftModulesOver (compositionMonoidal C) (evaluationAction C) T

/-- The forgetful map `LMod_T(C) → C` that sends a module over a monad to its underlying object:
the marked entry at `[0]`.

See more: lurie-ha p.657 -/
noncomputable def monadModulesForget (T : (monads C) _⦋0⦌) : monadModules C T ⟶ C :=
  leftModulesForget (compositionMonoidal C) (evaluationAction C) T ≫ evaluationUnderlying C

end InfinityCat
