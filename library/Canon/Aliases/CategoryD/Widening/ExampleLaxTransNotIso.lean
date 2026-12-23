import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

namespace Aliases.CategoryD

open CategoryTheory Bicategory

/-- A lax transformation between pseudofunctors need not have invertible naturality 2-cells.
Take `F = G` the constant pseudofunctor with value the poset category `Fin 2 = {0 < 1}`, from the
locally discrete bicategory on `Fin 2` to `Cat`. There is a lax transformation `η : F ⟹ G` whose
component `η_a` at each object `a` is the constant functor with value `a` (so `η_0 ≠ η_1`), and
its naturality 2-cell `η_f : η_0 ≫ G f ⟶ F f ≫ η_1` at the 1-morphism `f : 0 ⟶ 1` is not an
isomorphism: its inverse would give an arrow `1 ⟶ 0` in `Fin 2`.
The source allows exactly this: the 2-morphisms `σ_f` of a lax transformation are not assumed to
be isomorphisms.
Catalogue: qt-def-lax-transformation. -/
theorem exists_laxTrans_naturality_not_isIso :
    ∃ η : Lax.LaxTrans ((Functor.const (Fin 2)).obj (Cat.of (Fin 2))).toPseudofunctor'.toLax
        ((Functor.const (Fin 2)).obj (Cat.of (Fin 2))).toPseudofunctor'.toLax,
      (∀ a : LocallyDiscrete (Fin 2),
        (η.app a).toFunctor = (Functor.const (Fin 2)).obj a.as) ∧
      ¬ IsIso (η.naturality (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1).toLoc) := by
  refine ⟨
    { app := fun a => ((Functor.const (Fin 2)).obj a.as).toCatHom
      naturality := fun f => Cat.Hom₂.ofNatTrans
        { app := fun _ => f.as
          naturality := fun _ _ _ => rfl }
      naturality_naturality := fun _ => by
        apply Cat.Hom₂.ext
        ext
        rfl
      naturality_id := fun _ => by
        apply Cat.Hom₂.ext
        ext
        rfl
      naturality_comp := fun _ _ => by
        apply Cat.Hom₂.ext
        ext
        rfl }, fun _ => rfl, ?_⟩
  intro h
  obtain ⟨g, -, -⟩ := h.out
  have e : (1 : Fin 2) ⟶ 0 := g.toNatTrans.app (by exact (0 : Fin 2))
  exact absurd (leOfHom e) (by decide)

end Aliases.CategoryD
