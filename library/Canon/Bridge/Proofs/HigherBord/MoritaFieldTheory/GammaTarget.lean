import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant

/-!
# The fibrant Morita `Γ`-object of the spaces of composite algebras

The spaces of composite algebras of the powers of a symmetric monoidal infinity-category give,
completed and replaced, an injectively fibrant symmetric monoidal Morita `Γ`-object together
with its completion map.

## Main results

* `HigherBord.exists_fibrant_isMoritaGamma`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge InfinityCat

namespace HigherBord

/-- The spaces of composite algebras give an injectively fibrant Morita `Γ`-object with its
completion map. -/
theorem exists_fibrant_isMoritaGamma {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : InfinityCat.IsSymmetricMonoidal q)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgGamma q n Y)
    (sY : ∀ m, IsNUpleSegal (Y.obj m))
    (hprod : ∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), HigherCat.IsWeakEquivalence
      (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K)) :
    ∃ (Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
      (i : Y ⋙ underlyingSegal (n + 1) ⟶ Alg),
      (∀ m, IsCompletion (i.app m)) ∧ HigherCat.IsSymmetricMonoidal Alg ∧
        IsMoritaGamma q n Alg ∧ Canon.IsInjectivelyFibrant (toGammaSpace Alg) ∧
        ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Alg.obj m) := by
  obtain ⟨B, i, hi, hB⟩ := exists_completion_underlyingSegal Y sY
  have hsm : HigherCat.IsSymmetricMonoidal B :=
    ⟨fun m => (hi m).2.1.1, fun m => hB _ _ _ _ (hprod m)⟩
  have kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K) := fun m K => (hi m).2.1.2.1 K.unop
  obtain ⟨Alg, r, hr, hfib, kA⟩ := exists_isInjectivelyFibrant B kB
  have hc : ∀ m, IsCompletion ((i ≫ r).app m) := fun m =>
    (hi m).of_levelwise_square (a := 𝟙 _) (Category.id_comp _).symm
      (fun _ => isWeakEquivalence_of_isIso _) (hr m) (hi m).1.kanComplex_level (kA m)
  exact ⟨Alg, i ≫ r, hc, (isSymmetricMonoidal_iff_of_levelwise r kB kA hr).1 hsm,
    ⟨hq, hgood, Y, i ≫ r, hY, hc⟩, hfib, fun m => canon_isCompleteNFoldSegalSpace (hc m).2.1⟩

end HigherBord
