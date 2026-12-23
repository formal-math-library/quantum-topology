/-
The tautological functor of the empty smoothing on dotted cobordisms is Khovanov's topological
field theory.
-/
import Canon.Lemmas.BarNatan.DottedEval
import Canon.Lemmas.BarNatan.DottedDisks
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The morphisms out of the empty smoothing

Let `O₀` be a smoothing without boundary points and without loops, such as the empty collection
of circles.  In the category `BarNatan.Cob3Dotl R 0` of dotted cobordisms, the families of disks
bounded by the loops of a smoothing `O'`, with one dot on some of them, form a basis of the
morphisms from `O₀` to `O'` (`BarNatan.dottedDisksBasis`): the evaluation of Khovanov's
topological field theory identifies the morphisms from `O₀` to `O'` with the free module on the
states of `O'`, the dotted disk standing for `v₋` and the disk without dot for `v₊`
(`BarNatan.dottedEvalEquiv`).  These identifications are natural: the functor that sends `O'`
to the morphisms from `O₀` to `O'` is isomorphic to Khovanov's topological field theory
(`BarNatan.dottedRepresentableIso`).
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The evaluation of the morphisms out of a smoothing without loops is bijective. -/
theorem dottedEval_bijective_of_isEmpty (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop] :
    Function.Bijective (dottedEval R O₀ O') := by
  classical
  exact dottedEval_bijective (fun T => Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T))
    (fun T => dottedEval_homMk_of_disks _ (DottedCobordism.dotDisks_rel T)
      (DottedCobordism.dotDisks_genus T) (DottedCobordism.dotDisks_closed T) T
      (DottedCobordism.dotDisks_dots T))
    (Cob3Dotl.span_dotDisks R O₀ O')

/-- The morphisms from a smoothing `O₀` without loops to `O'` in `Cob3Dotl R 0` are the free
module on the states of `O'`, by the evaluation. -/
noncomputable def dottedEvalEquiv (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop] :
    (Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O') ≃ₗ[R] (Finset O'.Loop → R) :=
  LinearEquiv.ofBijective (dottedEval R O₀ O') (dottedEval_bijective_of_isEmpty R O₀ O')

/-- The equivalence of `dottedEvalEquiv` sends the family of disks with dots on the loops of
`T` to the basis vector of the state `T`. -/
theorem dottedEvalEquiv_homMk_dotDisks (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop]
    (T : Finset O'.Loop) :
    dottedEvalEquiv R O₀ O' (Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T)) =
      Pi.single T 1 := by
  classical
  exact dottedEval_homMk_of_disks _ (DottedCobordism.dotDisks_rel T)
    (DottedCobordism.dotDisks_genus T) (DottedCobordism.dotDisks_closed T) T
    (DottedCobordism.dotDisks_dots T)

/-- **The dotted disks form a basis.**  The families of disks bounded by the loops of `O'`, one
for each set of loops that carry a dot, form a basis of the module of the morphisms from a
smoothing `O₀` without loops to `O'` in `Cob3Dotl R 0`. -/
noncomputable def dottedDisksBasis (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop] :
    Module.Basis (Finset O'.Loop) R (Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O') :=
  Module.Basis.ofEquivFun (dottedEvalEquiv R O₀ O')

/-- The vectors of the basis of `dottedDisksBasis` are the families of dotted disks. -/
theorem dottedDisksBasis_apply (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop] (T : Finset O'.Loop) :
    dottedDisksBasis R O₀ O' T = Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T) := by
  classical
  rw [dottedDisksBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq,
    dottedEvalEquiv_homMk_dotDisks]

/-- The module of the morphisms from a smoothing without loops to a smoothing with `n` loops
has rank `2 ^ n`. -/
theorem finrank_hom_of_isEmpty [Nontrivial R] (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop] :
    Module.finrank R (Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O') = 2 ^ Fintype.card O'.Loop := by
  rw [Module.finrank_eq_card_basis (dottedDisksBasis R O₀ O'), Fintype.card_finset]

/-- Over a non-trivial ring the families of disks with different sets of dotted disks are
different morphisms: in particular the disk without dot is not the dotted disk. -/
theorem Cob3Dotl.homMk_dotDisks_injective [Nontrivial R] (O₀ O' : Smoothing 0)
    [IsEmpty O₀.Loop] :
    Function.Injective fun T : Finset O'.Loop =>
      Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T) := by
  intro T T' h
  refine (dottedDisksBasis R O₀ O').injective ?_
  rw [dottedDisksBasis_apply, dottedDisksBasis_apply]
  exact h

/-- **The tautological functor of the empty smoothing is Khovanov's topological field
theory.**  For a smoothing `O₀` without loops, the functor that sends a smoothing `O'` to the
module of the morphisms from `O₀` to `O'` in `Cob3Dotl R 0`, and a morphism to the composition
with it, is isomorphic to Khovanov's topological field theory on dotted cobordisms, by the
evaluation. -/
noncomputable def dottedRepresentableIso (O₀ : Smoothing 0) [IsEmpty O₀.Loop] :
    (linearCoyoneda R (Cob3Dotl R 0)).obj (Opposite.op (Cob3Dotl.of R O₀)) ≅ dottedFunctor R :=
  dottedEvalIso R O₀ fun O' => dottedEval_bijective_of_isEmpty R O₀ O'

/-- The isomorphism of `dottedRepresentableIso` is the evaluation. -/
theorem dottedRepresentableIso_hom_app (O₀ O' : Smoothing 0) [IsEmpty O₀.Loop]
    (f : Cob3Dotl.of R O₀ ⟶ Cob3Dotl.of R O') :
    ((dottedRepresentableIso R O₀).hom.app (Cob3Dotl.of R O')).hom f = dottedEval R O₀ O' f :=
  rfl

end BarNatan
