/-
A relation read from classes of higher arrows transposed along adjoint arrows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.CyclicRelation

/-!
# Transposing a relation along adjoint arrows

Let a relation of parallel morphisms be read from classes of higher arrows along a full functor
from the homotopy category of a complete 2-fold Segal space. If the 1-morphism of `d` is left
adjoint to that of `e`, the relation holds from the identity to a composite of the image of `d`
with a morphism `v` exactly when it holds from the image of `e` to `v`: selections of a unit are
selections of its right adjoint.

## Main results

* `FusionFieldTheory.Extension.relation_id_comp_iff`: the transposition.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (arr)

namespace FusionFieldTheory.Extension

universe u v u'

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X)
  {H : Type u'} [Category.{v} H] (Ψ : hoCat X ⥤ H) [Ψ.Full]
  (rel : ∀ {f g : H}, (f ⟶ g) → (f ⟶ g) → Prop)
  (hiso : ∀ {f g f' g' : H} (i : f ≅ f') (j : g ≅ g') (p q : f ⟶ g),
    rel (i.inv ≫ p ≫ j.hom) (i.inv ≫ q ≫ j.hom) ↔ rel p q)
  {x y : X.Obj}
  (hrel : ∀ p q : (X.homSpace x x).Obj,
    rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
  (hrel' : ∀ p q : (X.homSpace y x).Obj,
    rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
  {F G : H} (i : Ψ.obj (hoCat.mk x) ≅ F) (j : Ψ.obj (hoCat.mk y) ≅ G)
  {d : (X.homSpace x y).Obj} {e : (X.homSpace y x).Obj}

include hX hiso hrel hrel' in
/-- **Transposition along adjoint arrows.** For adjoint arrows `d` and `e` the relation holds from
the identity to a composite of the image of `d` with `v` exactly when it holds from the image of
`e` to `v`. -/
theorem relation_id_comp_iff (adj : Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX e))
    (v : G ⟶ F) :
    rel (𝟙 F) ((i.inv ≫ Ψ.map (hoCat.homMk d) ≫ j.hom) ≫ v) ↔
      rel (j.inv ≫ Ψ.map (hoCat.homMk e) ≫ i.hom) v := by
  obtain ⟨q, rfl⟩ := exists_map_homMk_eq hX Ψ j i v
  obtain ⟨c, hc⟩ := exists_homMk_eq hX (hoCat.homMk d ≫ hoCat.homMk q)
  have h₁ : i.inv ≫ Ψ.map (hoCat.homMk (X.idHom x)) ≫ i.hom = 𝟙 F := by
    rw [hoCat.homMk_idHom, CategoryTheory.Functor.map_id, Category.id_comp, i.inv_hom_id]
  have h₂ : i.inv ≫ Ψ.map (hoCat.homMk c) ≫ i.hom =
      (i.inv ≫ Ψ.map (hoCat.homMk d) ≫ j.hom) ≫
        (j.inv ≫ Ψ.map (hoCat.homMk q) ≫ i.hom) := by
    simp [hc]
  rw [← h₁, ← h₂, hiso, hrel, hiso, hrel']
  exact Dualizable.nontrivial_idHom_comp_iff (n := 0) hX adj hc

end FusionFieldTheory.Extension
