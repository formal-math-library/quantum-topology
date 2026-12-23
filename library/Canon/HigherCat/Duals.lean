import Canon.HigherCat.Adjoints
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.GammaSmash
import Canon.HigherCat.SegalFunctor

/-!
# Deloopings, duals and fully dualizable objects of symmetric monoidal n-fold Segal spaces

A monoidal category is a 2-category with one object, and an object of it has a dual exactly when,
as a 1-morphism of that 2-category, it has an adjoint. The same device is used here for a
symmetric monoidal n-uple simplicial space `A`, a functor out of Segal's category `Γ`. Its bar
construction is the (n+1)-uple simplicial space obtained by restricting `A` along Segal's functor
from the opposite of the simplex category to `Γ`, and duals of objects of `A` are adjoints in it.
The bar constructions of the functors `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)` are the values of a functor out of
`Γ` again, the connected delooping `B A` of `A`, which can therefore be delooped again.

## Main definitions

* `HigherCat.deloopingSpace A`: the bar construction of a `Γ`-object, an (n+1)-uple simplicial
  space.
* `HigherCat.delooping A`: the connected delooping `B A` of a `Γ`-object, a `Γ`-object of
  (n+1)-uple simplicial spaces.
* `HigherCat.iteratedDelooping k A`: the `k`-fold delooping `B^k A`.
* `HigherCat.HasDuals A`: duals for objects and adjoints for all morphisms.
* `HigherCat.IsFullyDualizable A x`: `x` comes from a symmetric monoidal object with duals.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The functor splitting a multi-index of length `n + 1` into its first entry and the
multi-index of the remaining `n` entries. -/
def unconsFunctor (n : ℕ) :
    (Fin n.succ → SimplexCategory) ⥤ SimplexCategory × (Fin n → SimplexCategory) :=
  Functor.prod' (Pi.eval (fun _ : Fin n.succ => SimplexCategory) 0)
    (Functor.pi' fun j => Pi.eval (fun _ : Fin n.succ => SimplexCategory) j.succ)

/-- The bar construction as a functor of the `Γ`-object: a functor `A` from Segal's category `Γ`
to n-uple simplicial spaces is restricted along Segal's functor from the opposite simplex category
to `Γ`, and the resulting simplicial object in n-uple simplicial spaces is read as an (n+1)-uple
simplicial space, with the simplicial direction as the new first direction. A natural
transformation goes to the map of (n+1)-uple simplicial spaces with the same components. -/
def deloopingSpaceFunctor (n : ℕ) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤ NUpleSimplicialSpace.{u} n.succ :=
  (Functor.whiskeringLeft _ _ _).obj SegalGamma.ofSimplex ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      ((unconsFunctor n).op ⋙ (prodOpEquiv SimplexCategory).functor)

/-- The bar construction of a functor `A` from Segal's category `Γ` to n-uple simplicial spaces:
the (n+1)-uple simplicial space whose level `(l, k_1, …, k_n)` is the level `(k_1, …, k_n)` of
`A⟨l⟩`, the new first direction being `A` restricted along Segal's functor from the opposite
simplex category to `Γ`, under which a monotone map `f` goes to the pointed map sending `j` to
the least `i` with `j ≤ f i`, and to the base point if there is none. When `A` is symmetric
monoidal this is the higher category with essentially one object whose 1-morphisms are the
objects of `A⟨1⟩`, composed by the monoidal product: its objects form the level `(0, …, 0)` of
`A⟨0⟩`, which is weakly contractible and need not be one point. -/
def deloopingSpace (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.{u} n.succ :=
  (deloopingSpaceFunctor n).obj A

/-- The connected delooping `B A` of a functor `A` from Segal's category `Γ` to n-uple simplicial
spaces, as a functor from `Γ` to (n+1)-uple simplicial spaces: its value at `⟨m⟩` is the bar
construction of the functor `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`, so that the level `(l, k_1, …, k_n)` of
`(B A)⟨m⟩` is the level `(k_1, …, k_n)` of `A(⟨l⟩ ∧ ⟨m⟩)`, and a pointed map `g` from `⟨m⟩` to
`⟨m'⟩` acts through the maps `⟨l⟩ ∧ g`. For a symmetric monoidal `A` the value at `⟨1⟩`, the
underlying (n+1)-uple simplicial space of `B A`, is the bar construction of `A`: it has
essentially one object, its 1-morphisms from that object to itself are the objects of `A`, and
the functor out of `Γ` is the symmetric monoidal structure that `B A` inherits from `A`. When
`A` is a symmetric monoidal n-fold Segal space whose levels are Kan complexes, `B A` is a
symmetric monoidal (n+1)-fold Segal space. It need not be complete when `A` is: for a discrete
group `A` its space of objects is a point, and that of the completion is the classifying space. So
`B A` presents the `(∞, n + 1)`-category with one object up to isomorphism whose loops are `A`; as
a complete Segal space that category is the completion of `B A`.

For Calaque and Scheimbauer a delooping of a complete `A` has, like `B A`, a contractible space of
objects, and is not completed in the new direction (`HigherCat.isKMonoidal_one_deloopingSpace`).
Lurie's delooping is the completion. For complete `A` it exists
(`HigherCat.exists_completion_delooping`), has one object up to equivalence and the loops `A`
(`HigherCat.completion_delooping_singleObject_loops`), and has the same symmetric monoidal functors
to complete targets as `B A` (`HigherCat.isWeakEquivalence_funPrecomp_completion_delooping`). The
notions of dualizability below read adjoints in `B A`, and they stay the same when these are read in
the completion (`HigherCat.dualizable_iff_completion_delooping`).

See more: standard textbooks
See more: lurie-classification-tft-cobordism-hypothesis p.101
See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: calaque-scheimbauer-infinity-n-cobordisms p.24
Convention: `A` may be any functor from `Γ`, the sources' being symmetric monoidal; the cone of the functor to the trivial object is given by the bar construction, not completed, so that for complete `A` Lurie's delooping is the completion of this one, with no cone of a general functor defined; `⟨l⟩ ∧ ⟨m⟩` is `⟨l m⟩` with pairs in lexicographic order. -/
def delooping (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n.succ :=
  SegalGamma.smashRight ⋙ (Functor.whiskeringRight _ _ _).obj A ⋙ deloopingSpaceFunctor n

/-- The `k`-fold delooping `B^k A` of a functor `A` from Segal's category `Γ` to n-uple
simplicial spaces, a functor from `Γ` to (n+k)-uple simplicial spaces: `B^0 A` is `A`, and
`B^(k+1) A` is the connected delooping of `B^k A`. Each delooping puts its new direction first,
so the level `(l_k, …, l_1, k_1, …, k_n)` of `(B^k A)⟨m⟩` is the level `(k_1, …, k_n)` of
`A(⟨l_1⟩ ∧ ⋯ ∧ ⟨l_k⟩ ∧ ⟨m⟩)`. When `A` is a symmetric monoidal n-fold Segal space whose levels
are Kan complexes, `B^k A` is a symmetric monoidal (n+k)-fold Segal space.

See more: standard textbooks
See more: lurie-classification-tft-cobordism-hypothesis p.101
Convention: `A` may be any functor from `Γ`, the notion being meant for symmetric monoidal ones; the deloopings are not completed; the directions of `B^k A` are the `k` new ones, the last delooping first, followed by those of `A`. -/
def iteratedDelooping :
    (k : ℕ) → (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) →
      (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
  | 0, A => A
  | k + 1, A => delooping (iteratedDelooping k A)

/-- A symmetric monoidal n-uple simplicial space `A` has duals when every object of `A⟨1⟩` has a
left and a right dual, meaning that the bar construction of `A` admits adjoints for
1-morphisms, and moreover the underlying n-uple simplicial space `A⟨1⟩` has adjoints.

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: duals for objects are adjoints for the 1-morphisms of the bar construction, the underlying space of the delooping; `A` may be any functor from `Γ`, the source's being symmetric monoidal; for `n = 0` the 2-morphisms of the bar construction are paths and the second condition is empty. -/
def HasDuals (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  AdmitsAdjoints 1 (deloopingSpace A) ∧ HasAdjoints (A.obj (1 : ℕ))

/-- An object `x` of a symmetric monoidal n-uple simplicial space `A` is fully dualizable when it
is equivalent to the image of an object under a symmetric monoidal functor into `A` from a
symmetric monoidal n-fold Segal space that has duals: there are a functor `D` from `Γ` that is
symmetric monoidal and has duals, a natural transformation `F` from `D` to `A` and an object `d`
of `D⟨1⟩` such that `F d` and `x` are equivalent objects of `A⟨1⟩`.

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: the universal object with duals over `A` is not constructed; its essential image is taken as the union of the essential images of all natural transformations into `A` from symmetric monoidal objects with duals, complete or not; `A` itself may be any functor from `Γ`. -/
def IsFullyDualizable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (x : (A.obj (1 : ℕ)).Obj) :
    Prop :=
  ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (F : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj),
    IsSymmetricMonoidal D ∧ HasDuals D ∧
      IsEquivalentObj (A.obj (1 : ℕ))
        (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) x

end HigherCat
