/-
Primitive elements of a free group as the orbit of a generator.
-/
import Canon.GroupTheory.PrimitiveElement
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Primitive elements as the orbit of a generator

The members of every free basis of a group, whatever set indexes it, are primitive, and the
primitive elements of a free group are the images of any one generator under the automorphisms of
the group.
-/

universe u v

namespace Checks.PrimitiveElement

open IsFreeGroup

variable {G : Type u} [Group G] {ι : Type v}

/-- A member of a free basis is primitive, also when the basis is indexed by a type of another
universe. -/
theorem isPrimitiveElement_apply (b : FreeGroupBasis ι G) (i : ι) : IsPrimitiveElement (b i) :=
  ⟨Set.range b, b.reindex (Equiv.ofInjective b b.injective), ⟨b i, i, rfl⟩, by
    rw [FreeGroupBasis.reindex_apply, Equiv.ofInjective_symm_apply]⟩

/-- The primitive elements are the images of one generator under the automorphisms. -/
theorem isPrimitiveElement_iff_exists_mulEquiv (b : FreeGroupBasis ι G) (i : ι) (g : G) :
    IsPrimitiveElement g ↔ ∃ e : G ≃* G, e (b i) = g := by
  classical
  constructor
  · rintro ⟨κ, c, k, rfl⟩
    let f : ι ≃ κ := Equiv.ofFreeGroupEquiv (b.repr.symm.trans c.repr)
    refine ⟨b.repr.trans ((FreeGroup.freeGroupCongr (f.trans (Equiv.swap (f i) k))).trans
      c.repr.symm), c.repr.injective ?_⟩
    simp
  · rintro ⟨e, rfl⟩
    exact isPrimitiveElement_apply (b.map e) i

end Checks.PrimitiveElement
