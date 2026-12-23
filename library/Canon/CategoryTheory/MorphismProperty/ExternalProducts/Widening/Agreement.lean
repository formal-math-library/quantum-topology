import Canon.CategoryTheory.MorphismProperty.ExternalProducts
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Discrete.Basic

namespace CategoryTheory.MorphismProperty

open MonoidalCategory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃ u₄

variable {J : Type u₁} {K : Type u₂} {K' : Type u₃} {V : Type u₄} [Category.{v₁} J]
  [Category.{v₂} K] [Category.{v₃} K'] [Category.{v} V] [MonoidalCategory V]

/-- Smallness: the class `{A c ⊠ w}` is `w`-small when the index type of the family `A` and the
class `W` are. -/
theorem isSmall_externalProducts (P : J ⥤ K) (Q : J ⥤ K') {ι : Type u} [Small.{w} ι]
    (A : ι → K ⥤ V) (W : MorphismProperty (K' ⥤ V)) [IsSmall.{w} W] :
    IsSmall.{w} (externalProducts P Q A W) := by
  have : Small.{w} {f : Arrow (K' ⥤ V) // W f.hom} := inferInstanceAs (Small.{w} W.toSet)
  unfold externalProducts
  infer_instance

/-- On the one-object category with `V = Type`, `A = const Bool` and `W = {not}`, the class is
small in the lowest universe. -/
theorem isSmall_externalProducts_const_not :
    IsSmall.{0} (externalProducts (𝟭 (Discrete PUnit.{1})) (𝟭 (Discrete PUnit.{1}))
      (fun _ : Unit => ((Functor.const (Discrete PUnit.{1})).obj Bool : Discrete PUnit.{1} ⥤ Type))
      (ofHoms fun _ : Unit =>
        ((Functor.const (Discrete PUnit.{1})).map (TypeCat.ofHom not) :
          ((Functor.const (Discrete PUnit.{1})).obj Bool : Discrete PUnit.{1} ⥤ Type) ⟶
            (Functor.const (Discrete PUnit.{1})).obj Bool))) :=
  isSmall_externalProducts _ _ _ _

end CategoryTheory.MorphismProperty
