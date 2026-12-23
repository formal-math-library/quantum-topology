import Canon.CategoryTheory.Monoidal.CentralFunctor
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal

/-!
# Central functors from a symmetric category, in the reverse convention

The library builds a tensor product on the modules over the image of the regular algebra of a
finite group by transport from the idempotent completion of the category of free modules, for
central functors in the convention in which the centre carries the reverse braiding
(`CategoryTheory.CentralFunctor`).  This file turns a central functor from the
finite-dimensional representations of a group, in the convention of
`CategoryTheory.BraidedCategory.CentralFunctor`, into one of that convention: the functor to
the centre is the same, and it is braided for the reverse braiding as well because its source
is symmetric.
-/

universe v₁ u₁ u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- A central functor from the finite-dimensional representations of `G`, seen as a central
functor in the convention in which the centre carries the reverse braiding: the same functor to
the centre, which is braided for the reverse braiding as well because its source is symmetric. -/
noncomputable def reverse : _root_.CategoryTheory.CentralFunctor (Rep.FinDim k G) D :=
  ⟨T.toCenter,
    @Functor.Braided.mk _ _ _ _ _ _ _ (reverseBraiding (Center D)) T.toCenter
      T.braided.toMonoidal fun X Y => by
        let _ := T.braided
        change Functor.LaxMonoidal.μ T.toCenter X Y ≫ T.toCenter.map (β_ X Y).hom =
          (β_ (T.toCenter.obj Y) (T.toCenter.obj X)).inv ≫ Functor.LaxMonoidal.μ T.toCenter Y X
        rw [SymmetricCategory.braiding_swap_eq_inv_braiding Y X, Iso.eq_inv_comp,
          ← Functor.LaxBraided.braided_assoc, ← T.toCenter.map_comp, Iso.hom_inv_id,
          T.toCenter.map_id, Category.comp_id]⟩

/-- The functor to the centre is unchanged. -/
theorem reverse_toFunctor : T.reverse.toFunctor = T.toCenter :=
  rfl

end CategoryTheory.BraidedCategory.CentralFunctor
