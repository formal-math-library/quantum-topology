import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts

/-!
# Values of symmetric monoidal n-fold Segal spaces with complete underlying space

When the n-fold Segal space underlying a symmetric monoidal one is complete, so is every value:
the value at `⟨m⟩` is levelwise weakly equivalent to an `m`-fold product of the underlying space,
and complete n-fold Segal spaces are closed under finite products and such equivalences.

## Main statements

* `HigherCat.IsSymmetricMonoidal.isCompleteNFoldSegal_obj`
-/

universe u

open CategoryTheory Limits Opposite

namespace HigherCat

/-- All values of a symmetric monoidal (n+1)-fold Segal space are complete when its underlying
(n+1)-fold Segal space is complete. -/
theorem IsSymmetricMonoidal.isCompleteNFoldSegal_obj {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    (h : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (m : ℕ) :
    IsCompleteNFoldSegal (A.obj (m : SegalGamma)) := by
  let F : Fin m → NUpleSimplicialSpace.{u} (n + 1) := fun _ => A.obj (1 : ℕ)
  have hP : IsCompleteNFoldSegal (∏ᶜ F) :=
    ObjectProperty.prop_of_isLimit (P := IsCompleteNFoldSegal.{u} (n := n + 1))
      (limit.isLimit (Discrete.functor F)) fun _ => h
  refine (isCompleteNFoldSegal_iff_of_levelwise
    (Pi.lift (f := F) fun β : Fin m => A.map (SegalGamma.segalMorphism m β))
    (fun K => (hA.1 m).1.kanComplex K.unop) (fun K => hP.2.1 K.unop) fun K => ?_).2 hP
  have e : (Pi.lift (f := F) fun β : Fin m => A.map (SegalGamma.segalMorphism m β)).app K ≫
      piComparison ((evaluation _ _).obj K) F =
        Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K :=
    map_lift_piComparison ((evaluation _ _).obj K) F _ _
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) (e ▸ hA.2 m K)

end HigherCat
