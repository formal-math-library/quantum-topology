import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Adjoints and actions of the integers

Let the integers act on two categories by functors `T n` and `T' n`. If a functor commutes with the
actions, so do its adjoints.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory

variable {C C' : Type*} [Category* C] [Category* C'] {T : ℤ → C ⥤ C} {T' : ℤ → C' ⥤ C'}

/-- The functors of an action of the integers are adjoint to those of the opposite integers. -/
def twistAdj (T₀ : T 0 ≅ 𝟭 C) (Tadd : ∀ m n, T (m + n) ≅ T m ⋙ T n) {m n : ℤ} (h : m + n = 0) :
    T m ⊣ T n :=
  (CategoryTheory.Equivalence.mk (T m) (T n) (T₀.symm ≪≫ eqToIso (by rw [h]) ≪≫ Tadd m n)
    ((Tadd n m).symm ≪≫ eqToIso (by rw [add_comm, h]) ≪≫ T₀)).toAdjunction

variable (T₀ : T 0 ≅ 𝟭 C) (Tadd : ∀ m n, T (m + n) ≅ T m ⋙ T n) (T₀' : T' 0 ≅ 𝟭 C')
  (Tadd' : ∀ m n, T' (m + n) ≅ T' m ⋙ T' n) {F : C ⥤ C'} (e : ∀ n, T n ⋙ F ≅ F ⋙ T' n)
  {G : C' ⥤ C}

/-- A left adjoint of a functor that commutes with the actions commutes with them. -/
def twistLeftAdjoint (adj : G ⊣ F) (n : ℤ) : T' n ⋙ G ≅ G ⋙ T n :=
  ((twistAdj T₀' Tadd' (add_neg_cancel n)).comp adj).leftAdjointUniq
    ((adj.comp (twistAdj T₀ Tadd (add_neg_cancel n))).ofNatIsoRight (e (-n)))

/-- A right adjoint of a functor that commutes with the actions commutes with them. -/
def twistRightAdjoint (adj : F ⊣ G) (n : ℤ) : T' n ⋙ G ≅ G ⋙ T n :=
  (adj.comp (twistAdj T₀' Tadd' (neg_add_cancel n))).rightAdjointUniq
    (((twistAdj T₀ Tadd (neg_add_cancel n)).comp adj).ofNatIsoLeft (e (-n)))

/-- A left adjoint of a linear functor is linear. -/
theorem linear_leftAdjoint {k : Type*} [Semiring k] [Preadditive C] [Linear k C] [Preadditive C']
    [Linear k C'] (adj : F ⊣ G) [G.Additive] [G.Linear k] : F.Linear k where
  map_smul f c := (adj.homEquiv _ _).injective (by simp [adj.homEquiv_unit])

end ComplementaryLemmas
