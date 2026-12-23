import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.GammaLevels
import Canon.Lemmas.TensorCat.Functor
import Canon.Other.Proofs.Category.GammaCategory.Map

/-!
# The two homotopy categories as symmetric monoidal categories

For a symmetric monoidal Segal space of the library `Canon.GammaSpace`, the equivalence of its
homotopy category with that of the functor it gives on `Γ` is braided monoidal in both directions,
for every induced structure.

## Main definitions and results

* `HigherCat.Bridge.nonempty_braided_toOtherHo_inv`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon

namespace HigherCat.Bridge

variable {A : Canon.GammaSpace.{0} 1} (hA : A.IsSymmetricMonoidalNFoldSegalSpace)

/-- The functors between the homotopy categories of the values, as a map of diagrams. -/
noncomputable def hoDiagramMap :
    (hoGammaCategory (isSymmetricMonoidal_ofGammaSpace hA)).diagram ⟶
      (A.homotopyGammaCategory hA).diagram where
  app m := (toOtherHo hA m.card).toCatHom
  naturality m k f := by
    refine Cat.ext ((hoCat_map_comp_toOtherHo hA (fromCanonGamma.map f)).trans ?_)
    rw [toCanonGamma_map_fromCanonGamma]
    rfl

/-- The inverse of the equivalence of homotopy categories at `⟨1⟩` is braided monoidal, for every
induced structure. -/
theorem nonempty_braided_toOtherHo_inv [MonoidalCategory (hoCat ((ofGammaSpace A).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((ofGammaSpace A).obj (1 : ℕ)))]
    (hs : Nonempty (InducedComparisons (ofGammaSpace A))) :
    Nonempty (show A.HomotopyCategory hA ⥤ hoCat ((ofGammaSpace A).obj (1 : ℕ)) from
      (toOtherHo hA 1).inv).Braided := by
  let hY := isSymmetricMonoidal_ofGammaSpace hA
  let τ := hoDiagramMap hA
  have : (Canon.GammaCategory.underlyingMap τ).IsEquivalence := toOtherHo_isEquivalence hA 1
  let e := (Canon.GammaCategory.underlyingMap τ).asEquivalence
  let _ : e.functor.Braided := (inferInstance : (Canon.GammaCategory.underlyingMap τ).Braided)
  let bi : e.inverse.Braided := TensorCat.inverseBraided e
  obtain ⟨bf⟩ := @InducedComparisons.nonempty_braided_map _ _ (hoMonoidal hY) (hoSymmetric hY)
    hY.nonempty_inducedComparisons_hoMonoidal hY _ _ hs (𝟙 (ofGammaSpace A))
  let id' : (hoGammaCategory hY).Underlying ⥤ hoCat ((ofGammaSpace A).obj (1 : ℕ)) :=
    hoCat.map ((𝟙 (ofGammaSpace A) : ofGammaSpace A ⟶ ofGammaSpace A).app (1 : ℕ))
  have : id'.Braided := bf
  have h : e.inverse ⋙ id' =
      (show A.HomotopyCategory hA ⥤ hoCat ((ofGammaSpace A).obj (1 : ℕ)) from
        (toOtherHo hA 1).inv) := by
    exact congrArg (fun F => e.inverse ⋙ F) (hoCat.map_id ((ofGammaSpace A).obj (1 : ℕ)))
  rw [← h]
  exact ⟨(inferInstance : (e.inverse ⋙ id').Braided)⟩

end HigherCat.Bridge
