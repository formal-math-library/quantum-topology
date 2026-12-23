import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Denumerable

/-!
# A functor that keeps colimit objects and not colimit cocones

The functor `X ↦ PLift (Nonempty X) × ℕ` on types sends a type with an element to a copy of `ℕ`
and an empty type to an empty type.  It keeps the initial object, and the image of a sum `A ⊕ B`
is in bijection with the sum of the images, since `ℕ ⊕ ℕ` is in bijection with `ℕ`.  The bijection
is not the comparison map: the two inclusions of the sum of two points both go to the identity of
`ℕ`, so the image of the coproduct cocone is no colimit cocone and the functor does not preserve
finite colimits.

## Main results

* `CategoryTheory.nonemptyProdNat`: the functor.
* `CategoryTheory.isEmpty_nonemptyProdNat_obj_pempty`,
  `CategoryTheory.nonempty_nonemptyProdNat_obj_sum_equiv`: it keeps the empty type and, up to a
  bijection, sums.
* `CategoryTheory.not_preservesFiniteColimits_nonemptyProdNat`: it does not preserve finite
  colimits.
-/

namespace CategoryTheory

open Limits

/-- The functor on types that sends `X` to `PLift (Nonempty X) × ℕ`: a copy of `ℕ` if `X` has an
element, the empty type otherwise. -/
def nonemptyProdNat : Type ⥤ Type where
  obj X := PLift (Nonempty X) × ℕ
  map f := ↾fun x => (⟨x.1.down.map f⟩, x.2)

/-- The functor `nonemptyProdNat` sends the empty type to an empty type. -/
theorem isEmpty_nonemptyProdNat_obj_pempty : IsEmpty (nonemptyProdNat.obj PEmpty) :=
  ⟨fun x => x.1.down.elim fun e => e.elim⟩

/-- The image of a sum under `nonemptyProdNat` is in bijection with the sum of the images. -/
theorem nonempty_nonemptyProdNat_obj_sum_equiv (A B : Type) :
    Nonempty (nonemptyProdNat.obj (A ⊕ B) ≃ nonemptyProdNat.obj A ⊕ nonemptyProdNat.obj B) := by
  change Nonempty (PLift (Nonempty (A ⊕ B)) × ℕ ≃
    (PLift (Nonempty A) × ℕ) ⊕ (PLift (Nonempty B) × ℕ))
  have hc : ∀ p : Prop, Countable (PLift p) := fun p =>
    have : Subsingleton (PLift p) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
    inferInstance
  have := hc (Nonempty A)
  have := hc (Nonempty B)
  have := hc (Nonempty (A ⊕ B))
  by_cases hA : Nonempty A
  · have : Nonempty (PLift (Nonempty A)) := ⟨⟨hA⟩⟩
    have : Nonempty (PLift (Nonempty (A ⊕ B))) := ⟨⟨hA.map Sum.inl⟩⟩
    exact nonempty_equiv_of_countable
  · by_cases hB : Nonempty B
    · have : Nonempty (PLift (Nonempty B)) := ⟨⟨hB⟩⟩
      have : Nonempty (PLift (Nonempty (A ⊕ B))) := ⟨⟨hB.map Sum.inr⟩⟩
      exact nonempty_equiv_of_countable
    · have : IsEmpty (PLift (Nonempty A)) := ⟨fun x => hA x.down⟩
      have : IsEmpty (PLift (Nonempty B)) := ⟨fun x => hB x.down⟩
      have : IsEmpty (PLift (Nonempty (A ⊕ B))) :=
        ⟨fun x => x.down.elim fun s => s.elim (fun a => hA ⟨a⟩) fun b => hB ⟨b⟩⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩

/-- The functor `nonemptyProdNat` does not preserve finite colimits: the image of the coproduct
cocone of two points has the identity of `ℕ` for both legs. -/
theorem not_preservesFiniteColimits_nonemptyProdNat :
    ¬ PreservesFiniteColimits nonemptyProdNat := by
  intro h
  have hc := mapIsColimitOfPreservesOfIsColimit nonemptyProdNat _ _
    (Types.binaryCoproductColimit PUnit PUnit)
  have h3 := ((Types.binaryCofan_isColimit_iff _).1 ⟨hc⟩).2.2
  exact (Set.disjoint_left.1 h3.disjoint)
    (a := ((⟨⟨Sum.inl PUnit.unit⟩⟩, 0) : PLift (Nonempty (PUnit ⊕ PUnit)) × ℕ))
    ⟨(⟨⟨PUnit.unit⟩⟩, 0), rfl⟩ ⟨(⟨⟨PUnit.unit⟩⟩, 0), rfl⟩

end CategoryTheory
