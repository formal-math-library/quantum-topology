import Canon.CobordismLow.DimensionOne
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints by recursion and duals in the sense of the homotopy category

An `(∞, n)`-category admits adjoints for 1-morphisms when its homotopy 2-category does, and for
`k`-morphisms, `k > 1`, when each of its `(∞, n - 1)`-categories of morphisms admits them for
`(k - 1)`-morphisms. A symmetric monoidal `(∞, n)`-category has duals when every object has a
dual in the symmetric monoidal homotopy category and, for `0 < k < n`, adjoints exist for
`k`-morphisms in this recursive sense.

## Main definitions

* `CobordismLurie.AdmitsAdjointsRec k X hX`: adjoints for `k`-morphisms, by recursion on `k`.
* `CobordismLurie.HasDualsRec C hC`: duals, for a symmetric monoidal complete n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie

variable {n : ℕ}

/-- The functor that puts a simplex at the first of `n` places and `⦋0⦌` at all others. -/
def firstIndexFunctor (n : ℕ) : (Fin 1 → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun i : Fin n =>
    if (i : ℕ) = 0 then Pi.eval (fun _ : Fin 1 => SimplexCategory) 0
    else (Functor.const _).obj ⦋0⦌

/-- An n-uple simplicial space read in its first direction only: the 1-uple simplicial space of
the levels `(a, 0, …, 0)`. -/
abbrev underlyingOne (n : ℕ) : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringLeft _ _ _).obj (firstIndexFunctor n).op

/-- The first direction of a complete n-fold Segal space is a Segal space. -/
theorem isNFoldSegal_underlyingOne {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) : IsNFoldSegal ((underlyingOne n).obj X) := by
  refine ⟨fun i k => ?_, fun i k l => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    cases n with
    | zero =>
      have hK := hX.2.1 (zeroIndex 0)
      have e : sliceFunctor (0 : Fin 1) k ⋙ firstIndexFunctor 0 =
          (Functor.const SimplexCategory).obj (zeroIndex 0) :=
        Functor.pi_ext _ _ fun j => j.elim0
      change IsSegalSpace ((sliceFunctor (0 : Fin 1) k ⋙ firstIndexFunctor 0).op ⋙ X)
      rw [e]
      have hc : ((Functor.const SimplexCategory).obj (zeroIndex 0)).op ⋙ X =
          (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (zeroIndex 0))) :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp
      rw [hc]
      exact isSegalSpace_const _
    | succ m =>
      have e : sliceFunctor (0 : Fin 1) k ⋙ firstIndexFunctor (m + 1) =
          sliceFunctor (0 : Fin (m + 1)) (zeroIndex _) := by
        refine Functor.pi_ext _ _ fun j => ?_
        induction j using Fin.cases with
        | zero => rfl
        | succ j => rfl
      change IsSegalSpace ((sliceFunctor (0 : Fin 1) k ⋙ firstIndexFunctor (m + 1)).op ⋙ X)
      rw [e]
      exact hX.1.1 0 _
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : freezeFunctor (0 : Fin 1) k = (Functor.const _).obj (zeroIndex 1) :=
      Functor.pi_ext _ _ fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl
    rw [e]
    have : IsIso (((((Functor.const (Fin 1 → SimplexCategory)).obj (zeroIndex 1)).op ⋙
        (underlyingOne n).obj X)).map (toZero l).op) :=
      inferInstanceAs (IsIso (((underlyingOne n).obj X).map (𝟙 _)))
    exact isWeakEquivalence_of_isIso _

/-- The first direction of a symmetric monoidal complete n-fold Segal space is a symmetric
monoidal Segal space. -/
theorem isSymmetricMonoidal_comp_underlyingOne {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) : IsSymmetricMonoidal (C ⋙ underlyingOne n) :=
  ⟨fun m => isNFoldSegal_underlyingOne (hC.2 m), fun m _ => hC.1.2 m _⟩

/-- An n-fold Segal space `X` admits adjoints for `k`-morphisms in the recursive sense, for
`0 < k < n`. For `k = 1`: every 1-morphism of the homotopy 2-category of `X` has a left adjoint
and a right adjoint in that bicategory. For `k + 1` with `k ≥ 1`: for all objects `a` and `b`
the `(n - 1)`-fold Segal space of morphisms from `a` to `b` admits adjoints for `k`-morphisms.

See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: stated for every n-fold Segal space, the source's being complete; outside the source's range `0 < k < n`, that is for `k = 0` and for `k ≥ n`, no adjoint is asked and the condition holds; in the bicategory `f ≫ g` is `f` followed by `g`. -/
def AdmitsAdjointsRec : {n : ℕ} → (k : ℕ) → (X : NUpleSimplicialSpace.{u} n) →
    IsNFoldSegal X → Prop
  | _ + 2, 1, X, hX => ∀ (a b : HomotopyBicategory X hX) (f : a ⟶ b),
      (∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
        ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r)
  | _ + 1, k + 2, X, hX => ∀ a b : X.Obj,
      AdmitsAdjointsRec (k + 1) (X.homSpace a b) (hX.homSpace a b)
  | _, _, _, _ => True

/-- A symmetric monoidal complete n-fold Segal space `C` has duals when every object has a dual
in the symmetric monoidal homotopy category, that of the symmetric monoidal Segal space
`⟨m⟩ ↦ C⟨m⟩_{•, 0, …, 0}`, and `C⟨1⟩` admits adjoints for `k`-morphisms in the recursive sense
for every `k` with `0 < k < n`.

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: the symmetric monoidal case, one dual being both a left and a right one; as the values are complete, paths in the levels `(1, 0, …, 0)` are invertible 2-morphisms, so arrows of this homotopy category are isomorphism classes of 1-morphisms; for `n = 0` only the fundamental groupoid is asked. -/
def HasDualsRec (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : IsSymmetricMonoidalComplete C) : Prop :=
  (∀ x : ((C ⋙ underlyingOne n).obj (1 : ℕ)).Obj,
      CobordismLow.IsDualizable (isSymmetricMonoidal_comp_underlyingOne hC) x) ∧
    ∀ k : ℕ, 0 < k → k < n → AdmitsAdjointsRec k (C.obj (1 : ℕ)) (isNFoldSegal_of_complete (hC.2 _))

end CobordismLurie
