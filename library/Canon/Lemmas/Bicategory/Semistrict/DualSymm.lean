import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Right duals and left duals in a semistrict monoidal 2-category with adjoints

If every 1-morphism of a semistrict monoidal 2-category has a right adjoint, then a right dual of
an object is a left dual of it as well: the right adjoints of the unit and the counit of a dual
pair are the counit and the unit of the reversed pair.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.IsRightDual.symm`: the reversed pair.
* `CategoryTheory.Bicategory.SemistrictMonoidal.exists_isLeftDual_of_presemisimple`: on a
  presemisimple 2-category right duals of all objects give left duals of all objects.
-/

namespace CategoryTheory.Bicategory

universe w' w v u

/-- The 1-morphism of an equality of objects is left adjoint to that of the reversed equality. -/
def Adjunction.eqToHom {B : Type u} [Bicategory.{w, v} B] {a b : B} (h : a = b) :
    CategoryTheory.eqToHom h ⊣ CategoryTheory.eqToHom h.symm := by
  subst h
  exact .id a

namespace SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)

/-- The left tensor product by an object preserves adjunctions. -/
def leftAdjunction (A : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    (M.tensorLeft A).obj f ⊣ (M.tensorLeft A).obj g :=
  (StrictPseudofunctor.mk''
    { obj := M.tensorObj A
      map := (M.tensorLeft A).obj
      map₂ := (M.tensorLeft A).map
      map_id := M.tensorLeft_id A
      map_comp := M.tensorLeft_comp A
      map₂_whisker_left := fun f _ _ η => M.tensorLeft_whiskerLeft A f η
      map₂_whisker_right := fun η g => M.tensorLeft_whiskerRight A η g }).mapAdjunction adj

/-- The right tensor product by an object preserves adjunctions. -/
def rightAdjunction (A : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    (M.tensorRight A).obj f ⊣ (M.tensorRight A).obj g :=
  (StrictPseudofunctor.mk''
    { obj := fun X => M.tensorObj X A
      map := (M.tensorRight A).obj
      map₂ := (M.tensorRight A).map
      map_id := M.tensorRight_id A
      map_comp := M.tensorRight_comp A
      map₂_whisker_left := fun f _ _ η => M.tensorRight_whiskerLeft A f η
      map₂_whisker_right := fun η g => M.tensorRight_whiskerRight A η g }).mapAdjunction adj

variable {M}

/-- If every 1-morphism has a right adjoint, a right dual of an object is also a left dual. -/
theorem IsRightDual.symm (hadj : ∀ {a b : B} (f : a ⟶ b), ∃ g : b ⟶ a, Nonempty (f ⊣ g))
    {A A' : B} (h : M.IsRightDual A A') : M.IsRightDual A' A := by
  obtain ⟨e, i, ⟨φ⟩, ⟨ψ⟩⟩ := h
  obtain ⟨e', ⟨he⟩⟩ := hadj i
  obtain ⟨i', ⟨hi⟩⟩ := hadj e
  have a₁ := (Adjunction.eqToHom (M.tensorObj_unit_right A).symm).comp
    ((M.leftAdjunction A he).comp ((Adjunction.eqToHom (M.tensorObj_assoc A A' A).symm).comp
      ((M.rightAdjunction A hi).comp (Adjunction.eqToHom (M.tensorObj_unit_left A)))))
  have a₂ := (Adjunction.eqToHom (M.tensorObj_unit_left A').symm).comp
    ((M.rightAdjunction A' he).comp ((Adjunction.eqToHom (M.tensorObj_assoc A' A A')).comp
      ((M.leftAdjunction A' hi).comp (Adjunction.eqToHom (M.tensorObj_unit_right A')))))
  have b₁ := conjugateIsoEquiv (.id A) a₁ φ
  have b₂ := conjugateIsoEquiv a₂ (.id A') ψ
  simp only [Strict.assoc] at b₁ b₂
  exact ⟨e', i', ⟨b₂⟩, ⟨b₁⟩⟩

/-- On a presemisimple 2-category every object has a left dual if every object has a right
dual. -/
theorem exists_isLeftDual_of_presemisimple {k : Type w'} [Field k]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    (hB : Presemisimple k B)
    (hM : ∀ A : B, ∃ A' : B, M.IsRightDual A A') (A : B) : ∃ A' : B, M.IsRightDual A' A :=
  (hM A).imp fun _ h => h.symm fun f => (hB.2.1 f).1

end SemistrictMonoidal

end CategoryTheory.Bicategory
