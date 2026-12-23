import Canon.CategoryTheory.Bicategory.Linear.Semisimple
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

namespace FiniteDirectSumWidening

open CategoryTheory Bicategory Limits

/-- The locally discrete 2-category on the two-object discrete category: objects `true` and
`false`, only identity 1-morphisms, and no 1-morphism between the two objects. -/
abbrev TwoPoints : Type := LocallyDiscrete (Discrete Bool)

/-- Between two 1-morphisms of `TwoPoints` there is exactly one 2-morphism. -/
abbrev uniqueHom {a b : TwoPoints} (f g : a ⟶ b) : Unique (f ⟶ g) where
  default := ⟨⟨Subsingleton.elim _ _⟩⟩
  uniq _ := Subsingleton.elim _ _

/-- The hom categories of `TwoPoints` are preadditive, every 2-morphism being zero. -/
instance homPreadditive (a b : TwoPoints) : Preadditive (a ⟶ b) where
  homGroup f g :=
    letI := uniqueHom f g
    (Equiv.ofUnique (f ⟶ g) PUnit.{1}).addCommGroup
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

/-- Every object of `TwoPoints` is a zero object: its identity is a zero object of its
endomorphism category. -/
theorem isZero_id (X : TwoPoints) : IsZero (𝟙 X) :=
  ⟨fun g => ⟨uniqueHom _ g⟩, fun g => ⟨uniqueHom g _⟩⟩

/-- The declaration holds in `TwoPoints`: every object is a finite direct sum (the empty one) of
objects satisfying any property, here the property that is never satisfied. -/
theorem isFiniteDirectSumOf_false (X : TwoPoints) : IsFiniteDirectSumOf (fun _ => False) X :=
  .zero (isZero_id X)

/-- The source's standing assumption fails of `TwoPoints`: it is not locally semisimple, since the
empty hom category from `true` to `false` has no zero object, hence no finite biproducts. -/
theorem not_isLocallySemisimple : ¬IsLocallySemisimple TwoPoints := fun h => by
  have := h.homBiproducts ⟨⟨true⟩⟩ ⟨⟨false⟩⟩
  let f : (⟨⟨true⟩⟩ : TwoPoints) ⟶ ⟨⟨false⟩⟩ := ⨁ (Fin.elim0 : Fin 0 → _)
  exact Bool.noConfusion f.as.down.down

end FiniteDirectSumWidening
