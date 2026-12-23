/-
The monoidal structure of the matrix model `Canon.FusionMat.Basic`, for fusion rules and
F-symbols that satisfy the pentagon equation, with a unit label.
-/
import Canon.Lemmas.FusionMat.Pentagon
import Canon.Lemmas.FusionMat.Unitor
import Mathlib.CategoryTheory.Monoidal.Linear

universe u v

open CategoryTheory

namespace FusionMat

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
  (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)] (F G : S → S → S → S → S → S → k) (e : S)

/-- The laws that make fusion rules `N`, F-symbols `F`, inverse F-symbols `G` and a unit label
`e` the data of a monoidal structure on the matrix model: `F` vanishes outside the admissible
labels, satisfies the pentagon equation, has the blockwise inverse `G` and is normalised at
`e`, and `e` is a left and right unit for the fusion rules. -/
def Coherent : Prop :=
  FSymbol.Supported N F ∧ FSymbol.Pentagon F ∧ FSymbol.IsInverse N F G ∧
    FSymbol.Normalized N e F ∧ (∀ s u, N e s u ↔ s = u) ∧ (∀ s u, N s e u ↔ s = u)

/-- The monoidal structure of the matrix model with fusion rules `N`, unit label `e` and
F-symbols `F` with blockwise inverse `G`: the tensor product is `tensorObj N` on objects and
`tensorHom N` on morphisms, the unit object is `unitObj e`, the associativity isomorphisms have
the F-symbols `F` as entries, and the unit isomorphisms are `lUnitorHom N e` and
`rUnitorHom N e`. -/
@[instance_reducible]
noncomputable def monoidalCategory (h : Coherent N F G e) : MonoidalCategory (Obj k S) :=
  letI : MonoidalCategoryStruct (Obj k S) :=
    { tensorObj := tensorObj N
      whiskerLeft := fun X _ _ f => tensorHom N (𝟙 X) f
      whiskerRight := fun f Y => tensorHom N f (𝟙 Y)
      tensorHom := tensorHom N
      tensorUnit := unitObj e
      associator := fun X Y Z =>
        ⟨assocHom N F X Y Z, assocInv N G X Y Z, assocHom_assocInv N h.1 h.2.2.1 X Y Z,
          assocInv_assocHom N h.1 h.2.2.1 X Y Z⟩
      leftUnitor := fun X =>
        ⟨lUnitorHom N e X, lUnitorInv N e X, lUnitorHom_lUnitorInv N h.2.2.2.2.1 X,
          lUnitorInv_lUnitorHom N h.2.2.2.2.1 X⟩
      rightUnitor := fun X =>
        ⟨rUnitorHom N e X, rUnitorInv N e X, rUnitorHom_rUnitorInv N h.2.2.2.2.2 X,
          rUnitorInv_rUnitorHom N h.2.2.2.2.2 X⟩ }
  MonoidalCategory.ofTensorHom (id_tensorHom_id := tensorHom_id N)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (tensorHom_comp N f₁ g₁ f₂ g₂).symm)
    (associator_naturality := assocHom_naturality N F)
    (leftUnitor_naturality := lUnitorHom_naturality N e)
    (rightUnitor_naturality := rUnitorHom_naturality N e)
    (pentagon := pentagon N h.1 h.2.1)
    (triangle := triangle N h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

end FusionMat
