import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Stalks of projective systems of étale presheaves

The functors that give the stalk `(lim_n (F_n)_x) ⊗_R E` of a projective system of presheaves of
`R`-modules are additive, and the map from a stalk of a direct image to a stalk is natural.

## Main results

* `ComplementaryLemmas.AdicSheaves.directImageStalkMap_naturality`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace ComplementaryLemmas.AdicSheaves

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R]

instance {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ((pointSmallEtale x).presheafFiber (A := ModuleCat.{u} R)).Additive where
  map_add {P Q f g} := by
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    intro U u
    simp [Preadditive.comp_add, Preadditive.add_comp]

instance : (lim : (ℕᵒᵖ ⥤ ModuleCat.{u} R) ⥤ _).Additive where
  map_add {F G f g} := by
    apply limit.hom_ext
    intro n
    simp [Preadditive.comp_add, Preadditive.add_comp]

instance {S : Type u} [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive

set_option backward.isDefEq.respectTransparency false in
/-- The map `(π_* P)_x → P_y` from a stalk of a direct image is natural in the presheaf `P`. -/
theorem directImageStalkMap_naturality (π : Y ⟶ X) (y : Y.GeometricPoint)
    {P Q : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (g : P ⟶ Q) :
    (pointSmallEtale (y.map π).hom).presheafFiber.map ((π.etaleDirectImage _).map g) ≫
        π.directImageStalkMap _ y Q =
      π.directImageStalkMap _ y P ≫ (pointSmallEtale y.hom).presheafFiber.map g := by
  apply GrothendieckTopology.Point.presheafFiber_hom_ext
  intro V v
  simp only [Hom.directImageStalkMap, Over.mk_left, Functor.id_obj, Functor.const_obj_obj,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

end ComplementaryLemmas.AdicSheaves
