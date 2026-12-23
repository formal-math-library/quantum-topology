import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.MappingSpace
import Canon.HigherCat.HigherMorita
import Canon.HigherCat.Truncation.Sanity
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.HigherCat.AlgUpleElements
import Canon.Lemmas.HigherCat.BarDelta
import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.ExtensionHom
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.InfinityCat.ElementsTensor

/-!
# The composite algebras of an iterated delooping

An additive commutative monoid `A` is an infinity-category with `n` compatible tensor
products for every `n`: a set, with no morphisms other than identities, on which each tensor
product is the addition.  The only algebra in it is zero, a bimodule over zero in each
direction is an arbitrary element, and the relative tensor product over zero is the sum.  So
the uple space of composite algebras of `A` is the `n`-fold bar construction of `A`, constant
in the last direction, and the mapping space between two of its objects is the same space
with one tensor product less.

## Main statements

* `HigherCat.isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal`: a complete fold
  Segal space is the completion of its underlying fold Segal space.
* `HigherCat.isDeltaMonoidal_barDelta`, `HigherCat.isAlgUple_bar`: the tensor products of `A`
  and its uple space of composite algebras.
* `HigherCat.nonempty_mappingSpace_extension_bar_iso`: the mapping spaces of that space.
* `HigherCat.not_isCompleteNFoldSegal_extension_bar_group`: for a group other than zero it is
  not complete.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat NUpleSimplicialSpace

/-- The natural map from the underlying fold Segal space of a complete fold Segal space
exhibits the space as its own completion. -/
theorem isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal {n : ℕ}
    {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X) :
    IsCompletion ((underlyingSegalCounit (n + 1)).app X) :=
  have hU := isNFoldSegal_underlyingSegal (n + 1) X (fun k => hX.2.1 k.unop) hX.1.1
  ⟨hU, hX, isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (fun K => hU.1.kanComplex_obj 0 K.unop) (fun K => hX.2.1 K.unop)
    (isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) X (fun k => hX.2.1 k.unop)
      hX.1.2)⟩

/-- The monoidal infinity-categories underlying the nerve of the category of elements of a
functor on the opposite of `Δⁿ` have good relative tensor products: they have no morphisms
other than identities. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements {n : ℕ}
    (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u) (k : Fin n) {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1}
    (hr : IsUnderlyingMonoidal (elementsDeltaProj F) k r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, sq⟩ := id hr
  exact hasGoodRelativeTensorProducts_of_isPullback_elements F sq
    (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr)

variable (n : ℕ) (A : Type u) [AddCommMonoid A]

/-- An additive commutative monoid `A`, a set with no morphisms other than identities, is an
infinity-category with `n` compatible tensor products, each of them the addition, for every
`n`: its `n`-fold bar construction satisfies Segal's condition. -/
theorem isDeltaMonoidal_barDelta : IsDeltaMonoidal n (elementsDeltaProj (barDelta n A)) :=
  (DeltaMonoidalSanity.isDeltaMonoidal_nerveMap_π_iff n _).2 (barDelta_bijective_cells n A)

/-- The uple space of composite algebras of an additive commutative monoid `A` with `n`
tensor products: the `n`-fold bar construction of `A`, constant in the last direction. -/
theorem isAlgUple_bar :
    IsAlgUple (elementsDeltaProj (barDelta n A)) ((extensionFunctor n).obj (bar n A)) :=
  isAlgUple_elementsLevels _ (isDeltaMonoidal_barDelta n A)
    fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr

/-- The mapping space between two objects of the `(n + 1)`-fold bar construction of `A`,
constant in the last direction, is the `n`-fold bar construction of `A`, constant in the last
direction. -/
theorem nonempty_mappingSpace_extension_bar_iso
    (x y : Obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A))) :
    Nonempty (((extensionFunctor (n + 1)).obj (bar (n + 1) A)).mappingSpace x y ≅
      (extensionFunctor n).obj (bar n A)) :=
  ⟨eqToIso (homSpace_extension (bar (n + 1) A) x y) ≪≫
    (extensionFunctor n).mapIso (barHomIso A x y)⟩

/-- The iterated delooping of a commutative group other than zero, constant in the last
direction, is not a complete fold Segal space: every element of the group is invertible. -/
theorem not_isCompleteNFoldSegal_extension_bar_group (G : Type u) [AddCommGroup G]
    [Nontrivial G] :
    ¬ IsCompleteNFoldSegal ((extensionFunctor (n + 1)).obj (bar (n + 1) G)) := fun h =>
  not_isCompleteSegalSpace_bar_slice G (Fin.last n)
    (zeroAfter (Fin.last n) fun _ => ⦋1⦌) (fun j _ => by
      show (if Fin.last n < j then (⦋0⦌ : SimplexCategory) else ⦋1⦌).len = 1
      rw [if_neg (not_lt.2 (Fin.le_last j))])
    (((isCompleteNFoldSegal_extensionFunctor_obj_iff _).1 h).2.2 (Fin.last n) _)

end HigherCat
