import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Fin

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalBasicWidening

/-- The discrete monoidal category of the symmetric group `S₃` admits no braiding: a braiding
would give `a * b = b * a` for two transpositions. -/
theorem isEmpty_braidedCategory_discrete_perm :
    IsEmpty (BraidedCategory (Discrete (Equiv.Perm (Fin 3)))) :=
  ⟨fun B => absurd
    (Discrete.eq_of_hom (B.braiding (Discrete.mk (Equiv.swap 0 1)) (Discrete.mk (Equiv.swap 1 2))).hom)
    (by decide)⟩

/-- The identity functor of a monoidal category that admits no braiding is a quasitensor
equivalence: the declaration is wider than the source's definition. -/
theorem isQuasitensorEquivalence_id_and_isEmpty_braidedCategory :
    (𝟭 (Discrete (Equiv.Perm (Fin 3)))).IsQuasitensorEquivalence ∧
      IsEmpty (BraidedCategory (Discrete (Equiv.Perm (Fin 3)))) :=
  ⟨⟨inferInstance, fun _ _ => ⟨Iso.refl _⟩⟩, isEmpty_braidedCategory_discrete_perm⟩

end CategoryTheory.MonoidalBasicWidening
