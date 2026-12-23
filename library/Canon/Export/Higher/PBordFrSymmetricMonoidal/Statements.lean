import Canon.Bordism.Higher.Framed
import Canon.HigherCat.Gamma
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.UnderlyingEm

/-!
# Framed bordisms form a symmetric monoidal n-fold Segal space
-/

open CategoryTheory Simplicial HigherCat

namespace Export

/-- For every `n` the uncompleted `n`-fold simplicial space of `n`-framed bordisms is a symmetric
monoidal `n`-fold Segal space under disjoint union.  It is the value at `⟨1⟩` of the `Γ`-object of
tuples of disjoint framed bordisms; after replacing the levels by Kan complexes up to weak
equivalence, which is possible, it satisfies the Segal conditions in all `n` directions and is
symmetric monoidal.  Its deloopings form a compatible family: for every `m` an `(m + n)`-fold
Segal space, `(m - 1)`-connected for `m ≥ 1`, that is the one before when the last delooping
index is `⦋1⦌`, and is the space of bordisms for `m = 0`.  No completeness is asserted.

Catalogue: qt-thm-w-export-issymmetricmonoidalnfoldsegalspace-pbordfr

Convention: spaces are simplicial sets; the source's are Kan complexes and the levels of the spaces of smooth bordism families are not, so each condition is asserted of every diagram of Kan complexes that receives a levelwise weak equivalence from them, and one is asserted to exist. -/
theorem isSymmetricMonoidal_pBordFrGamma (n : ℕ) :
    Nonempty ((HigherBord.PBordFrGamma n n).obj (1 : ℕ) ≅ HigherBord.PBordFr n n) ∧
    (∀ (X : NUpleSimplicialSpace.{0} n) (j : HigherBord.PBordFr n n ⟶ X),
      (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (X.obj K)) → IsNFoldSegal X) ∧
    (∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : HigherBord.PBordFrGamma n n ⟶ P),
      (∀ a K, IsWeakEquivalence ((j.app a).app K)) ∧ ∀ a K, SSet.KanComplex ((P.obj a).obj K)) ∧
    ∀ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : HigherBord.PBordFrGamma n n ⟶ P),
      (∀ a K, IsWeakEquivalence ((j.app a).app K)) →
      (∀ a K, SSet.KanComplex ((P.obj a).obj K)) →
        IsSymmetricMonoidal P ∧
        (∀ m : ℕ,
          IsNFoldSegal (underlyingEm m P) ∧
          (1 ≤ m → IsJConnected (m - 1) (underlyingEm m P)) ∧
          Nonempty ((Functor.pi' (Fin.addCases
              (Fin.lastCases ((Functor.const (Fin (m + n) → SimplexCategory)).obj ⦋1⦌)
                (fun i => Pi.eval (fun _ : Fin (m + n) => SimplexCategory) (Fin.castAdd n i)))
              (fun i => Pi.eval (fun _ : Fin (m + n) => SimplexCategory) (Fin.natAdd m i)))).op ⋙
            underlyingEm (m + 1) P ≅ underlyingEm m P)) ∧
        Nonempty (underlyingEm 0 P ≅ (Functor.pi' fun i : Fin n =>
            Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (i.cast (Nat.zero_add n).symm)).op ⋙
          P.obj (1 : ℕ)) :=
  sorry

end Export
