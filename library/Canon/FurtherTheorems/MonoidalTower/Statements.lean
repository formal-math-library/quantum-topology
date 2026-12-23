/-
The symmetric monoidal structure of the bordism `(∞, d)`-categories: statement.
-/
import Canon.Bordism.Higher.BordGamma
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.FurtherTheorems.MonoidalTower

/-!
# The bordism `(∞, d)`-categories are symmetric monoidal

* `FurtherTheorems.MonoidalTower.isSymmetricMonoidalTower_bordGamma`: for `d ≤ n` the
  `(∞, d)`-category of `n`-dimensional bordisms is symmetric monoidal under disjoint union, and the
  tower of its deloopings consists of k-monoidal higher categories.
-/

open CategoryTheory HigherCat HigherBord

namespace FurtherTheorems.MonoidalTower

/-- **Disjoint union makes `Bord_n^(∞,d)` symmetric monoidal.**  Let `0 ≤ d ≤ n`.  The tuples of
disjoint `n`-dimensional bordisms cut along `d` directions form a `Γ`-object, whose maps take
disjoint unions.  It has a completion, and for every completion `A`, whose value at `⟨1⟩` is
`Bord_n^(∞,d)`, the following holds.

(1) The `Γ`-object `A` is a symmetric monoidal complete `d`-fold Segal space.

(2) There is a tower of k-monoidal complete `d`-fold Segal spaces, one for every `k ≥ 0`, that is a
symmetric monoidal structure on `Bord_n^(∞,d)`: each of them is the looping of the next.

(3) The k-th of them is weakly equivalent to the value at `⟨1⟩` of the k-fold delooping of `A`, so
that its monoidal products are disjoint unions.

For `d = 1 ≤ n` the objects of `Bord_n^(∞,1)` are closed `(n-1)`-manifolds and its 1-morphisms are
`n`-dimensional bordisms.

Catalogue: qt-thm-w-part-calaque-scheimbauer-fh-tft-1
Convention: the structure given by disjoint union is the Γ-object of Remark 7.3, and the layers of its tower are extracted from this Γ-object, as in Section 7.3 of the source (p.54, with p.29). -/
theorem isSymmetricMonoidalTower_bordGamma (n d : ℕ) (hd : d ≤ n) :
    Nonempty (BordGamma n d) ∧ ∀ A : BordGamma n d, IsSymmetricMonoidalComplete A.obj ∧
      ∃ X : ∀ k : ℕ, NUpleSimplicialSpace.{0} (d + k), X 0 = A.obj.obj (1 : ℕ) ∧
        IsSymmetricMonoidalTower X ∧ (∀ k : ℕ, IsKMonoidal k 0 (X k)) ∧
          ∀ k : ℕ, ∃ φ : (iteratedDelooping k A.obj).obj (1 : ℕ) ⟶ X k,
            ∀ K, IsWeakEquivalence (φ.app K) :=
  sorry

end FurtherTheorems.MonoidalTower
