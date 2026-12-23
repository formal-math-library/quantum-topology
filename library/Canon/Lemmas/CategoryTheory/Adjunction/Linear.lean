import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Left adjoints of linear functors

## Main result

* `CategoryTheory.Adjunction.left_adjoint_linear`: they are linear.
-/

namespace CategoryTheory.Adjunction

/-- A left adjoint of a linear functor is linear. -/
lemma left_adjoint_linear {k C D : Type*} [Semiring k] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [F.Additive] [G.Additive] [G.Linear k] : F.Linear k where
  map_smul f r := (adj.homEquiv _ _).injective (by simp [homEquiv_unit])

end CategoryTheory.Adjunction
