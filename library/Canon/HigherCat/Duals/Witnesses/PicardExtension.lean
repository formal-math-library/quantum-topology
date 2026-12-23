import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.Extension

/-!
# Duals of a higher category regarded in a higher dimension

A symmetric monoidal `(∞, n)`-category can be regarded as an `(∞, n + 1)`-category with only
identity `(n + 1)`-morphisms. In the model of `Canon.HigherCat` this is the composition with
the extension functor, and it commutes with the bar construction and with the bisimplicial
spaces of `j`-morphisms and `(j + 1)`-morphisms. So the extension has duals exactly when the
given object has duals and admits adjoints for its `n`-morphisms, with paths as
`(n + 1)`-morphisms; a further extension changes nothing.

For a functor from Segal's category to spaces, having duals does therefore not depend on the
dimension in which it is regarded, and it implies that all objects are invertible: a symmetric
monoidal `∞`-groupoid that has duals when regarded as an `(∞, 1)`-category is a Picard
`∞`-groupoid.

## Main statements

* `HigherCat.deloopingSpace_comp_extensionFunctor`, `HigherCat.cells_extension`: the bar
  construction and the bisimplicial spaces of morphisms commute with the extension.
* `HigherCat.hasDuals_comp_extensionFunctor_iff`: duals of the extension.
* `HigherCat.hasDuals_comp_iteratedExtensionFunctor_succ_iff`: duals of the iterated
  extensions.
* `HigherCat.hasDuals_comp_iteratedExtensionFunctor_zero_iff`,
  `HigherCat.isInvertibleObj_of_hasDuals_comp_extensionFunctor`: the case of spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section Extension

variable {N : ℕ} (X : NUpleSimplicialSpace.{u} N)

/-- The bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms of the extension of an
n-uple simplicial space `X` is that of `X`, for every `j`: the extension adds an index at the
end and does not depend on it. -/
theorem cells_extension (j : ℕ) : X.extension.cells j = X.cells j :=
  rfl

/-- The extension of an n-uple simplicial space admits adjoints for `j`-morphisms exactly when
the space does. For `j = N` these are adjoints whose units and counits are paths, in both. -/
theorem admitsAdjoints_extension_iff (j : ℕ) :
    AdmitsAdjoints j X.extension ↔ AdmitsAdjoints j X :=
  Iff.rfl

/-- The extension of an n-uple simplicial space `X` with `N` indices has adjoints exactly when
`X` has adjoints and admits adjoints for its `N`-morphisms, the morphisms of the highest
dimension. -/
theorem hasAdjoints_extension_iff :
    HasAdjoints X.extension ↔ HasAdjoints X ∧ AdmitsAdjoints N X := by
  constructor
  · intro h
    refine ⟨fun j hj hjN => h j hj (Nat.lt_succ_of_lt hjN), ?_⟩
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exact admitsAdjoints_of_eq_zero_or_lt X (Or.inl h0)
    · exact h N h0 (Nat.lt_succ_self N)
  · rintro ⟨h, hN⟩ j hj hjN
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjN with hlt | rfl
    · exact h j hj hlt
    · exact hN

/-- A second extension never costs adjoints: the extension of an extension has adjoints when
the extension has. -/
theorem hasAdjoints_extension_extension_iff :
    HasAdjoints X.extension.extension ↔ HasAdjoints X.extension :=
  (hasAdjoints_extension_iff X.extension).trans
    (and_iff_left (admitsAdjoints_of_eq_zero_or_lt X (Or.inr (Nat.lt_succ_self N))))

end Extension

section Duals

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The bar construction commutes with the extension: the bar construction of `A` regarded one
dimension higher is the bar construction of `A`, regarded one dimension higher. -/
theorem deloopingSpace_comp_extensionFunctor :
    deloopingSpace (A ⋙ extensionFunctor n) = (deloopingSpace A).extension :=
  rfl

/-- A symmetric monoidal n-uple simplicial space `A`, regarded one dimension higher, has duals
exactly when `A` has duals and `A⟨1⟩` admits adjoints for its `n`-morphisms, with paths as
`(n + 1)`-morphisms. For `n = 0` the second condition is empty. -/
theorem hasDuals_comp_extensionFunctor_iff :
    HasDuals (A ⋙ extensionFunctor n) ↔ HasDuals A ∧ AdmitsAdjoints n (A.obj (1 : ℕ)) :=
  (and_congr Iff.rfl (hasAdjoints_extension_iff (A.obj (1 : ℕ)))).trans and_assoc.symm

/-- Regarding `A` two dimensions higher instead of one does not change whether it has duals. -/
theorem hasDuals_comp_extensionFunctor_comp_extensionFunctor_iff :
    HasDuals ((A ⋙ extensionFunctor n) ⋙ extensionFunctor (n + 1)) ↔
      HasDuals (A ⋙ extensionFunctor n) :=
  (hasDuals_comp_extensionFunctor_iff (A ⋙ extensionFunctor n)).trans
    (and_iff_left (admitsAdjoints_of_eq_zero_or_lt (A.obj (1 : ℕ)) (Or.inr (Nat.lt_succ_self n))))

end Duals

section Iterated

/-- The functor regarding an n-uple simplicial space as an (n+k)-uple simplicial space that is
constant in its last `k` indices: the `k`-fold extension. It regards an `(∞, n)`-category as an
`(∞, n + k)`-category. -/
def NUpleSimplicialSpace.iteratedExtensionFunctor (n : ℕ) :
    (k : ℕ) → NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} (n + k)
  | 0 => 𝟭 _
  | k + 1 => iteratedExtensionFunctor n k ⋙ extensionFunctor (n + k)

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- Whether `A` has duals when it is regarded in a higher dimension does not depend on that
dimension: regarded `k + 1` dimensions higher it has duals exactly when it has duals regarded
one dimension higher. -/
theorem hasDuals_comp_iteratedExtensionFunctor_succ_iff (k : ℕ) :
    HasDuals (A ⋙ iteratedExtensionFunctor n (k + 1)) ↔ HasDuals (A ⋙ extensionFunctor n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    refine Iff.trans ?_ ih
    exact (hasDuals_comp_extensionFunctor_iff (A ⋙ iteratedExtensionFunctor n (k + 1))).trans
      (and_iff_left (admitsAdjoints_of_eq_zero_or_lt
        (((iteratedExtensionFunctor n k).obj (A.obj (1 : ℕ)))) (Or.inr (Nat.lt_succ_self _))))

end Iterated

section Spaces

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)

/-- A functor from Segal's category to spaces, regarded as a functor to simplicial spaces that
are constant, has duals exactly when it has duals. -/
theorem hasDuals_comp_extensionFunctor_zero_iff :
    HasDuals (A ⋙ extensionFunctor 0) ↔ HasDuals A :=
  (hasDuals_comp_extensionFunctor_iff A).trans
    (and_iff_left (admitsAdjoints_of_eq_zero_or_lt (A.obj (1 : ℕ)) (Or.inl rfl)))

/-- A functor from Segal's category to spaces has duals, or not, in every dimension in which it
is regarded: a symmetric monoidal `∞`-groupoid has duals as an `(∞, k)`-category for one `k`
exactly when it has duals as an `(∞, k)`-category for every `k`. -/
theorem hasDuals_comp_iteratedExtensionFunctor_zero_iff (k : ℕ) :
    HasDuals (A ⋙ iteratedExtensionFunctor 0 k) ↔ HasDuals A := by
  cases k with
  | zero => exact Iff.rfl
  | succ k =>
    exact (hasDuals_comp_iteratedExtensionFunctor_succ_iff A k).trans
      (hasDuals_comp_extensionFunctor_zero_iff A)

/-- A symmetric monoidal `∞`-groupoid that has duals when it is regarded as an
`(∞, 1)`-category has only invertible objects: it is a Picard `∞`-groupoid. -/
theorem isInvertibleObj_of_hasDuals_comp_extensionFunctor
    (h : HasDuals (A ⋙ extensionFunctor 0)) (x : (A.obj (1 : ℕ)).Obj) : IsInvertibleObj A x :=
  isInvertibleObj_of_hasDuals A ((hasDuals_comp_extensionFunctor_zero_iff A).1 h) x

end Spaces

end HigherCat
