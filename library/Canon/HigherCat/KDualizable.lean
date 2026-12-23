import Canon.HigherCat.Duals

/-!
# Dualizability up to a given degree

Dualizability of a symmetric monoidal higher category is graded by a degree `k`: duals are
asked of the objects, and adjoints of the morphisms in the degrees below `k`. For a symmetric
monoidal n-uple simplicial space `A`, a functor out of Segal's category `Γ`, this is read as
in `HigherCat.HasDuals`: duals of objects are adjoints for the 1-morphisms of the delooping of
`A`, and the morphisms of positive degree are those of the underlying n-uple simplicial space
`A⟨1⟩`.

## Main definitions

* `HigherCat.IsKDualizable k A`: duals for objects and adjoints for the morphisms of degree
  less than `k`.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A symmetric monoidal n-uple simplicial space `A` is `k`-dualizable when every object of
`A⟨1⟩` has a left and a right dual, meaning that the delooping of `A` admits adjoints for
1-morphisms, and moreover the underlying n-uple simplicial space `A⟨1⟩` admits adjoints for
`j`-morphisms for every `j` with `0 < j < k`: duals for the objects, and adjoints for every
morphism whose degree is below `k`.

See more: brochier-jordan-snyder-dualizability p.2
Convention: duals for objects are adjoints for the 1-morphisms of the delooping; `A` may be any functor from `Γ`, the notion being meant for symmetric monoidal ones and for `1 ≤ k ≤ n`; for `k = 0` duals of objects are still asked, as for `k = 1`. -/
def IsKDualizable (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  AdmitsAdjoints 1 (deloopingSpace A) ∧ ∀ j : ℕ, 0 < j → j < k → AdmitsAdjoints j (A.obj (1 : ℕ))

end HigherCat
