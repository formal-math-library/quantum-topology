/-
Transfers of arrows carried forward along pseudofunctors.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.DescentLabels

/-!
# Transfers carried forward

A transfer of the arrows among some objects is carried along a pseudofunctor that is an equivalence
on them. Isomorphic objects of a complete space are equivalent in its bicategory of cells.

## Main definitions and results

* `FusionFieldTheory.Dualizable.HomTransfer.mapPseudofunctor`
* `FusionFieldTheory.Boundary.nonempty_equivalence_pt`
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage homImageComp homImageId)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Dualizable.HomTransfer

universe w₃ v₃ u₃ w₂ v₂ u₂ w₁ v₁ u₁

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {ι : Type} {q : ι → T}
  {B : Type u₂} [Bicategory.{w₂, v₂} B] {B' : Type u₃} [Bicategory.{w₃, v₃} B']
  (F : Pseudofunctor B B') {p : ι → B} {p' : ι → B'} (hp : ∀ i, F.obj (p i) = p' i)
  [∀ i j, (homImage F (hp i) (hp j)).IsEquivalence]

/-- A transfer carried along a pseudofunctor which is an equivalence on the 1-morphisms between
the objects. -/
def mapPseudofunctor (Φ : HomTransfer q p) : HomTransfer q p' where
  equiv i j := (Φ.equiv i j).trans (homImage F (hp i) (hp j)).asEquivalence
  compIso {i j l} f g := (homImageComp F (hp i) (hp j) (hp l) (Φ.obj f) (Φ.obj g)).symm ≪≫
    (homImage F (hp i) (hp l)).mapIso (Φ.compIso f g)
  idIso i := (homImageId F (hp i)).symm ≪≫ (homImage F (hp i) (hp i)).mapIso (Φ.idIso i)
  compIso_natural_left {i j l f f'} φ g := by
    change (homImage F (hp i) (hp j)).map ((Φ.equiv i j).functor.map φ) ▷
        (homImage F (hp j) (hp l)).obj (Φ.obj g) ≫
        (homImageComp F (hp i) (hp j) (hp l) _ _).inv ≫
          (homImage F (hp i) (hp l)).map (Φ.compIso f' g).hom =
      ((homImageComp F (hp i) (hp j) (hp l) _ _).inv ≫
          (homImage F (hp i) (hp l)).map (Φ.compIso f g).hom) ≫
        (homImage F (hp i) (hp l)).map ((Φ.equiv i l).functor.map (φ ▷ g))
    rw [Category.assoc, ← Functor.map_comp, ← Φ.compIso_natural_left, Functor.map_comp,
      Iso.eq_inv_comp, ← reassoc_of% homImage_map_whiskerRight, Iso.hom_inv_id_assoc]
  compIso_natural_right {i j l} f {g g'} ψ := by
    change (homImage F (hp i) (hp j)).obj (Φ.obj f) ◁
        (homImage F (hp j) (hp l)).map ((Φ.equiv j l).functor.map ψ) ≫
        (homImageComp F (hp i) (hp j) (hp l) _ _).inv ≫
          (homImage F (hp i) (hp l)).map (Φ.compIso f g').hom =
      ((homImageComp F (hp i) (hp j) (hp l) _ _).inv ≫
          (homImage F (hp i) (hp l)).map (Φ.compIso f g).hom) ≫
        (homImage F (hp i) (hp l)).map ((Φ.equiv i l).functor.map (f ◁ ψ))
    rw [Category.assoc, ← Functor.map_comp, ← Φ.compIso_natural_right, Functor.map_comp,
      Iso.eq_inv_comp, ← reassoc_of% homImage_map_whiskerLeft, Iso.hom_inv_id_assoc]

end FusionFieldTheory.Dualizable.HomTransfer

namespace FusionFieldTheory.Boundary

universe u

/-- Isomorphic objects of a complete space are equivalent objects of its bicategory of cells. -/
theorem nonempty_equivalence_pt {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (e : (hoCat.mk x : hoCat X) ≅ hoCat.mk y) :
    Nonempty (Bicategory.Equivalence (pt hX x) (pt hX y)) := by
  obtain ⟨f, hf⟩ := exists_homMk_eq hX e.hom
  obtain ⟨g, hg⟩ := exists_homMk_eq hX e.inv
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (nonempty_comp_arr_iso_id hX f g (by rw [hf, hg, Iso.hom_inv_id])).some.symm
    (nonempty_comp_arr_iso_id hX g f (by rw [hf, hg, Iso.inv_hom_id])).some⟩

end FusionFieldTheory.Boundary

end
