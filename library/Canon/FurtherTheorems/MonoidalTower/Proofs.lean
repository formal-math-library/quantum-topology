import Canon.Bridge.Proofs.HigherBord.FieldTheory.Setup
import Canon.Lemmas.FurtherTheorems.MonoidalTower.StrictTower
import Canon.FurtherTheorems.MonoidalTower.Statements

/-!
# Proof: the bordism `(∞, d)`-categories are symmetric monoidal

Tuples of disjoint bordisms form a `Γ`-object whose completions are symmetric monoidal, and strict
models of the deloopings of a symmetric monoidal higher category form a tower.
-/

open CategoryTheory HigherCat HigherBord

namespace FurtherTheorems.MonoidalTower

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The completions of the `Γ`-object of disjoint bordisms exist, are symmetric monoidal and have a
tower of deloopings.

Route: follows Calaque and Scheimbauer, Sections 7.1 and 3.3. The Segal condition for bordisms, the
`Γ`-object of disjoint bordisms and its completion, Propositions 5.19 and 7.2, Remark 7.3 and
Lemma 3.7: `HigherBord.isSymmetricMonoidal_of_isCompletion_pBordGamma_proved`. The layers of a
`Γ`-object as a tower, Section 3.3: `isHybrid_iteratedDelooping`,
`isWeakEquivalence_toUnit_iteratedDelooping` and `exists_isSymmetricMonoidalTower`. Departure: the
source proves first that the layers built from bordisms in new directions are a tower (Theorem 7.4)
and identifies them with these deloopings afterwards (Proposition 7.9); strict models of the
deloopings are a tower without this. -/
theorem isSymmetricMonoidalTower_bordGamma_proved (n d : ℕ) (hd : d ≤ n) :
    Nonempty (BordGamma n d) ∧ ∀ A : BordGamma n d, IsSymmetricMonoidalComplete A.obj ∧
      ∃ X : ∀ k : ℕ, NUpleSimplicialSpace.{0} (d + k), X 0 = A.obj.obj (1 : ℕ) ∧
        IsSymmetricMonoidalTower X ∧ (∀ k : ℕ, IsKMonoidal k 0 (X k)) ∧
          ∀ k : ℕ, ∃ φ : (iteratedDelooping k A.obj).obj (1 : ℕ) ⟶ X k,
            ∀ K, IsWeakEquivalence (φ.app K) :=
  ⟨nonempty_bordGamma hd, fun A =>
    have hA : IsSymmetricMonoidalComplete A.obj := ⟨A.isSymmetricMonoidal_obj hd, fun m =>
      let ⟨_, _, _, _, _, hc⟩ := A.isCompletion
      (hc m).2.1⟩
    ⟨hA, exists_isSymmetricMonoidalTower hA⟩⟩

end FurtherTheorems.MonoidalTower
