import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.FieldTheory
import Canon.Bordism.Unoriented.Monoidal
import Canon.HigherCat.HoMonoidal

/-!
# A fully extended field theory restricts to an ordinary one

A fully extended unoriented field theory of dimension `n` is a symmetric monoidal functor `Z`
from the bordism `(∞, n)`-category to a symmetric monoidal `(∞, n)`-category `C`. Looping
`n - 1` times at the empty bordism and at its image, and passing to homotopy categories, gives a
symmetric monoidal functor between ordinary categories. The unoriented bordism category of
closed `(n - 1)`-manifolds is equivalent to the homotopy category of the `(∞, 1)`-category of
`n`-dimensional bordisms, which maps to the homotopy category of the looped `(∞, n)`-category;
composed with these two functors, the looped `Z` is an ordinary field theory of dimension `n`.

The dimension is written `n = 1 + k`; the bordism `(∞, 1)`-category and the bordism
`(∞, n)`-category are terms of `HigherBord.BordGamma`, value-by-value completions of the
`Γ`-objects of `n`-dimensional bordisms cut along one and along `n` directions; and the
symmetric monoidal structures of the homotopy categories are all those that
`HigherCat.InducedComparisons` exhibit as read off the `Γ`-objects.
-/

open CategoryTheory HigherCat Opposite Simplicial

namespace HigherBord

/-- Let `n = 1 + k ≥ 1`. There are a bordism `(∞, 1)`-category and a bordism `(∞, n)`-category
of unoriented `n`-dimensional bordisms. Let `A` and `B` be such bordism categories, and loop
`B` `k` times at the image `b` of the empty bordism; `A` is not looped, which is written as its
`0`-fold looping at the image `a` of the empty bordism. `A` and the looping of `B` are symmetric
monoidal Segal spaces, and symmetric monoidal structures read off them exist on their homotopy
categories. There are

* a functor `E` from the unoriented bordism category of closed `k`-manifolds to the homotopy
  category of `A`, which sends closed manifolds and classes of bordisms to their embedded copies,
  is an equivalence of categories and is symmetric monoidal for every structure read off `A`, and
* a functor `G` from the homotopy category of `A` to that of the looping of `B`, symmetric
  monoidal for all structures read off the two, such that the composite of `E` and `G` sends
  closed manifolds and classes of bordisms to their embedded copies, regarded as `k`-morphisms
  and `n`-morphisms from the empty bordism to itself,

with the following property. Let `C` be a symmetric monoidal complete `n`-fold Segal space and
`Z` a map of `Γ`-objects from `B` to `C`, a fully extended field theory. Then the `k`-fold
looping of `C` at the image of the empty bordism is a symmetric monoidal Segal space, structures
read off it exist, and for each of them the composite of `E`, `G` and the functor that the looping
of `Z` induces on homotopy categories is a symmetric monoidal functor in exactly one way that is
composed of a given structure of `E` and `G` and of the one that `Z` induces: an ordinary field
theory of dimension `n`.

Catalogue: qt-prop-extended-tft-restricts-to-an-ordinary-tft

Convention: monoidal structures on homotopy categories: any that InducedComparisons reads off the Γ-object, one exists; n = 1 + k; bordism categories: any terms of BordGamma, both exist; monoidal functors of Segal spaces: maps of Γ-objects; the two maps: fixed on embedded bordisms.
First proved or stated (we believe): Calaque, Scheimbauer (2019), A note on the (∞,n)-category of cobordisms [the idea is standard]. -/
theorem exists_isBordismComparison_braided (k : ℕ) :
    Nonempty (BordGamma (1 + k) (1 + 0)) ∧ Nonempty (BordGamma (1 + k) (1 + k)) ∧
    ∀ (A : BordGamma (1 + k) (1 + 0)) (a : (A.obj.obj (0 : ℕ)).Obj)
      (ha : ((A.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + 0) 0) = a)
      (B : BordGamma (1 + k) (1 + k)) (b : (B.obj.obj (0 : ℕ)).Obj)
      (hb : ((B.incl.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (PBordGamma.empty (1 + k) (1 + k) 0) = b),
      IsSymmetricMonoidal (loopGamma 0 A.obj a) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma 0 A.obj a))) ∧
      IsSymmetricMonoidal (loopGamma k B.obj b) ∧
      (∃ (_ : MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ))))
          (_ : SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))),
        Nonempty (InducedComparisons (loopGamma k B.obj b))) ∧
      ∃ (E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))
        (G : hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) ⥤
          hoCat ((loopGamma k B.obj b).obj (1 : ℕ))),
        IsBordismEquivalence A ha E ∧ E.IsEquivalence ∧
        IsBordismComparison A ha B hb E G ∧
        (∀ [MonoidalCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))]
            [SymmetricCategory (hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)))],
          Nonempty (InducedComparisons (loopGamma 0 A.obj a)) →
            Nonempty E.Braided ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))],
              Nonempty (InducedComparisons (loopGamma k B.obj b)) → Nonempty G.Braided) ∧
        ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)), IsSymmetricMonoidal C →
          (∀ m : SegalGamma, IsCompleteNFoldSegal (C.obj m)) →
          ∀ (Z : B.obj ⟶ C) (c : (C.obj (0 : ℕ)).Obj)
            (hc : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = c),
            IsSymmetricMonoidal (loopGamma k C c) ∧
            (∃ (_ : MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ))))
                (_ : SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))),
              Nonempty (InducedComparisons (loopGamma k C c))) ∧
            ∀ [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
                [MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
                [SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
                (cB : InducedComparisons (loopGamma k B.obj b))
                (cC : InducedComparisons (loopGamma k C c)) [(E ⋙ G).Braided],
              ∃! s : (E ⋙ G ⋙ hoCat.map ((loopGammaMap k Z hc).app (1 : ℕ))).Braided,
                IsInducedStructure cB cC (loopGammaMap k Z hc) (E ⋙ G) s :=
  sorry

end HigherBord
