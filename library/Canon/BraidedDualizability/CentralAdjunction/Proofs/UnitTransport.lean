import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositionTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Unitors

/-!
# The unit composites over an isomorphic identity algebra

The composites of a central algebra with the identity, moved to an algebra with an isomorphic
central structure, are still the unit constraints: their restriction to the algebra is the
identity, compatibly with the moved central isomorphisms.

* `BraidedDualizability.CentralStructureIso.exists_restriction_leftUnit_compositionFst`: the left
  unit composite.
* `BraidedDualizability.CentralStructureIso.exists_restriction_rightUnit_compositionSnd`: the
  right unit composite.
-/

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.CentralStructureIso

universe u v₁ v₂ u₁ u₂

section

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y] (P : X ⥤ Y)

/-- A moved middle isomorphism followed by the restriction to a factor: if `m` followed by `i` is
`l`, then `w = u ≫ v` followed by them is `u`, then `v`, then `l`. -/
theorem moved_eq {x y z : X} {w : x ⟶ y} {u : x ⟶ z} {v : z ⟶ y} (hk : u ≫ v = w) {S R : Y}
    {m : P.obj y ⟶ S} {i : S ⟶ R} {l : P.obj y ⟶ R} (hm : m ≫ i = l) :
    (P.map w ≫ m) ≫ i = P.map u ≫ P.map v ≫ l := by
  rw [Category.assoc, hm, ← P.map_comp_assoc, hk]

/-- A middle isomorphism that factors through the restriction to a factor, moved: if `m` is `i`
followed by `r`, then `m` followed by `w = u ≫ v` is `i`, then `r`, `u` and `v`. -/
theorem moved_eq' {x y z : X} {w : x ⟶ z} {u : x ⟶ y} {v : y ⟶ z} (hk : u ≫ v = w) {S R : Y}
    {m : S ⟶ P.obj x} {i : S ⟶ R} {r : R ⟶ P.obj x} (hm : m = i ≫ r) :
    m ≫ P.map w = i ≫ (r ≫ P.map u) ≫ P.map v := by
  rw [hm, Category.assoc, Category.assoc, ← P.map_comp, hk]

end

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  (C : Canon.CentralAlgebra A B)

/-- The left unit composite moved along an isomorphism of central structures out of the identity:
restricted to `C` it is the identity, its middle isomorphism is then the passage through the
isomorphism to the left central isomorphism, and its right central isomorphism is trivial. -/
theorem exists_restriction_leftUnit_compositionFst
    {t : Canon.CentralStructure k A.carrier A.carrier A.carrier}
    (e : CentralStructureIso (T := A.toTensorCat) (Canon.CentralAlgebra.id A).central t) :
    ∃ (ι : Canon.inclRight A.carrier C.carrier ⋙
        (e.compositionFst (Canon.CentralAlgebraComposition.leftUnit C)).proj ≅ 𝟭 C.carrier)
      (_ : NatTrans.IsMonoidal ι.hom),
      (∀ a : A.carrier,
        (e.compositionFst (Canon.CentralAlgebraComposition.leftUnit C)).middle.hom.app a ≫
            ι.hom.app ((C.central.left.obj a).1) =
          (e.compositionFst (Canon.CentralAlgebraComposition.leftUnit C)).proj.map
              ((((e.rightIso.inv.app a).f ≫ (e.leftIso.hom.app a).f) :
                (t.right.obj a).1 ⟶ (t.left.obj a).1) ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
            (e.compositionFst (Canon.CentralAlgebraComposition.leftUnit C)).leftIso.inv.app a) ∧
      ∀ b : B.carrier,
        (e.compositionFst (Canon.CentralAlgebraComposition.leftUnit C)).rightIso.hom.app b ≫
          ι.hom.app ((C.central.right.obj b).1) = 𝟙 _ := by
  obtain ⟨ι, hι, h₁, h₂⟩ := Canon.CentralAlgebraComposition.isLeftUnitor_leftUnit C
  refine ⟨ι, hι, fun a => ?_, h₂⟩
  generalize hγ : Canon.CentralAlgebraComposition.leftUnit C = γ at ι h₁
  have key : ∀ (x y z : A.carrier) (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ y),
      g ≫ h = 𝟙 y → (((f ≫ g) ×ₘ 𝟙 (𝟙_ C.carrier)) : (x, 𝟙_ C.carrier) ⟶ (z, 𝟙_ C.carrier)) ≫
        (h ×ₘ 𝟙 (𝟙_ C.carrier)) = (f ×ₘ 𝟙 (𝟙_ C.carrier)) := fun x y z f g h hgh =>
    Prod.ext (by simp [hgh]) (by simp)
  exact moved_eq γ.proj (key _ _ _ _ _ _ (congrArg Center.Hom.f (e.leftIso.hom_inv_id_app a)))
    (h₁ a)

/-- The right unit composite moved along an isomorphism of central structures out of the identity:
restricted to `C` it is the identity, its middle isomorphism is then the right central
isomorphism followed by the passage through the isomorphism, and its left central isomorphism is
trivial. -/
theorem exists_restriction_rightUnit_compositionSnd
    {t : Canon.CentralStructure k B.carrier B.carrier B.carrier}
    (e : CentralStructureIso (T := B.toTensorCat) (Canon.CentralAlgebra.id B).central t) :
    ∃ (ι : Canon.inclLeft C.carrier B.carrier ⋙
        (e.compositionSnd (Canon.CentralAlgebraComposition.rightUnit C)).proj ≅ 𝟭 C.carrier)
      (_ : NatTrans.IsMonoidal ι.hom),
      (∀ b : B.carrier,
        (e.compositionSnd (Canon.CentralAlgebraComposition.rightUnit C)).middle.hom.app b =
          ι.hom.app ((C.central.right.obj b).1) ≫
            (e.compositionSnd (Canon.CentralAlgebraComposition.rightUnit C)).rightIso.hom.app b ≫
              (e.compositionSnd (Canon.CentralAlgebraComposition.rightUnit C)).proj.map
                (𝟙 (𝟙_ C.carrier) ×ₘ (((e.rightIso.inv.app b).f ≫ (e.leftIso.hom.app b).f) :
                  (t.right.obj b).1 ⟶ (t.left.obj b).1))) ∧
      ∀ a : A.carrier,
        (e.compositionSnd (Canon.CentralAlgebraComposition.rightUnit C)).leftIso.hom.app a ≫
          ι.hom.app ((C.central.left.obj a).1) = 𝟙 _ := by
  obtain ⟨ι, hι, h₁, h₂⟩ := Canon.CentralAlgebraComposition.isRightUnitor_rightUnit C
  refine ⟨ι, hι, fun b => ?_, fun a => h₂ a⟩
  generalize hγ : Canon.CentralAlgebraComposition.rightUnit C = γ at ι h₁
  have key : ∀ (x y z : B.carrier) (f : x ⟶ y) (h : y ⟶ x) (g : x ⟶ z),
      f ≫ h = 𝟙 x → ((𝟙 (𝟙_ C.carrier) ×ₘ f) : (𝟙_ C.carrier, x) ⟶ (𝟙_ C.carrier, y)) ≫
        (𝟙 (𝟙_ C.carrier) ×ₘ (h ≫ g)) = (𝟙 (𝟙_ C.carrier) ×ₘ g) := fun x y z f h g hfh =>
    Prod.ext (by simp) (by simp [reassoc_of% hfh])
  exact moved_eq' γ.proj (key _ _ _ _ _ _ (congrArg Center.Hom.f (e.rightIso.hom_inv_id_app b)))
    (h₁ b)

end BraidedDualizability.CentralStructureIso
