import Canon.Bordism.Higher.Completion.Proofs
import Canon.CobordismGeneral.DualPart.Proofs.Completion

/-!
# Completions of objects weakly equivalent to the framed bordisms

A `Γ`-object that receives a levelwise weak equivalence from the framed bordisms, such as the
fibrewise bounded ones, has a completion after a levelwise weak equivalence, and every such
completion is a symmetric monoidal complete `n`-fold Segal space with duals.

## Main results

* `CobordismLurie.Framed.exists_isCompletion_of_framed`
* `CobordismLurie.Framed.isSymmetricMonoidalComplete_and_hasDuals_of_framed`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord

namespace CobordismLurie.Framed

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- A `Γ`-object that receives a levelwise weak equivalence from the framed bordisms has a
completion after a levelwise weak equivalence. -/
theorem exists_isCompletion_of_framed (t : PBordFrGamma n n ⟶ A)
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hn : 1 ≤ n) :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : A ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1) :=
    A ⋙ (Functor.whiskeringRight _ _ _).obj kanReplacement
  let j : A ⟶ P :=
    Functor.whiskerLeft A ((Functor.whiskeringRight _ _ _).map kanReplacementUnit)
  have hj : ∀ m K, IsWeakEquivalence ((j.app m).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  have hP : IsSymmetricMonoidal P :=
    (HigherBord.isSymmetricMonoidal_of_isCompletion_pBordGamma_proved (d + 1)).2.2.2.1 P (t ≫ j)
      (fun m K => (ht m K).comp (hj m K)) fun _ _ => kanComplex_kanReplacement_obj _
  obtain ⟨B, i, hi, -⟩ :=
    CobordismGeneral.DualPart.exists_isCompletion_isSymmetricMonoidalComplete hP
  exact ⟨P, B, j, i, hj, hi⟩

/-- A completion of a `Γ`-object that receives a levelwise weak equivalence from the framed
bordisms is symmetric monoidal complete and has duals. -/
theorem isSymmetricMonoidalComplete_and_hasDuals_of_framed (t : PBordFrGamma n n ⟶ A)
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hn : 1 ≤ n)
    {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (j : A ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B ∧ HasDuals B := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hc := isWeakEquivalence_framedComparison_app (d + 1)
  have hY := Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr (d + 1)
  have hj' : ∀ m K, IsWeakEquivalence (((t ≫ j).app m).app K) :=
    fun m K => (ht m K).comp (hj m K)
  have hB := isSymmetricMonoidalComplete_of_isCompletion (framedComparison (d + 1)) hc hY
    (t ≫ j) i hj' hi
  obtain ⟨B₀, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  have h : HasDualCells B :=
    (iff_of_isCompletion (H := HasDualCells)
      (fun f kX kY hf => hasDualCells_iff_of_isWeakEquivalence f kX kY hf) (t ≫ j) i
      (framedComparison (d + 1))
      (Functor.whiskerLeft toCanonGamma (Functor.curry.map η)) hj' hi hc fun m =>
        ⟨isNFoldSegal_of_canon (hY.isNFold m),
          isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
          isDwyerKanEquivalence_of_universal (hη.level m)⟩).2 (hasDualCells_pBordFr hη)
  exact ⟨hB, h.hasDuals fun m K => (hB.2 m).2.1 K.unop⟩

end CobordismLurie.Framed
