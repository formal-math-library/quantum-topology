import Canon.CategoryTheory.Monoidal.Fusion.Morita.OneMorphism
import Mathlib.Data.Complex.Basic

universe w v u

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction

example {k : Type w} [Field k] {A B : Fus.{w, v, u} k} (M : A.OneMorphism B) :
    MonoidalLeftAction B.carrier M.carrier :=
  M.left

example {k : Type w} [Field k] {A B : Fus.{w, v, u} k} (M : A.OneMorphism B) :
    MonoidalRightAction A.carrier M.carrier :=
  M.right

example {k : Type w} [Field k] {A B : MultiFus.{w, v, u} k} (M : A.OneMorphism B) :
    MonoidalLeftAction B.carrier M.carrier :=
  M.left

example {k : Type w} [Field k] {A B : MultiFus.{w, v, u} k} (M : A.OneMorphism B) :
    MonoidalRightAction A.carrier M.carrier :=
  M.right

/-- On a 1-morphism `M : A → B` of `Fus` in the printed direction, the target `B` acts on the
left: its unit object acts as the identity, `𝟙_B ⊙ m ≅ m` (Definition 1.7(iii): `M` is a
`(B, A)`-bimodule category). Over `Fus.Hom A B` the left action is `A`'s, and this statement does
not elaborate.
Catalogue: qt-def-fus. -/
theorem Fus.OneMorphism.nonempty_unit_actionObj_iso {k : Type w} [Field k]
    {A B : Fus.{w, v, u} k} (M : A.OneMorphism B) (m : M.carrier) :
    Nonempty (𝟙_ B.carrier ⊙ₗ m ≅ m) :=
  ⟨λₗ[B.carrier] m⟩

/-- On a 1-morphism `M : A → B` of `MultiFus` in the printed direction, the target `B` acts on
the left: `𝟙_B ⊙ m ≅ m` (Definition 1.7(iii), 1.10(iii): `M` is a finite semisimple
`(B, A)`-bimodule category).
Catalogue: qt-def-fus. -/
theorem MultiFus.OneMorphism.nonempty_unit_actionObj_iso {k : Type w} [Field k]
    {A B : MultiFus.{w, v, u} k} (M : A.OneMorphism B) (m : M.carrier) :
    Nonempty (𝟙_ B.carrier ⊙ₗ m ≅ m) :=
  ⟨λₗ[B.carrier] m⟩

/-- The printed direction is the same bimodule category read from the other side: a
1-morphism `A → B` of `Fus` in the printed direction is carried to `MultiFus` as a
`(B, A)`-bimodule, on the same carrier.
Catalogue: qt-def-fus. -/
theorem Fus.OneMorphism.toBimodule_carrier {k : Type w} [Field k] {A B : Fus.{w, v, u} k}
    (M : A.OneMorphism B) :
    ∃ N : A.toMultiFus.OneMorphism B.toMultiFus, N.carrier = M.carrier :=
  ⟨Fus.Hom.toBimodule M, rfl⟩

example {A B : MultiFus.{0, v, u} ℂ} (M : A.OneMorphism B) :
    MonoidalLeftAction B.carrier M.carrier :=
  M.left

example {A B : MultiFus.{0, v, u} ℚ} (M : A.OneMorphism B) :
    MonoidalLeftAction B.carrier M.carrier :=
  M.left

end CategoryTheory
