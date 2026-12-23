import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.DiagramIndex
import Canon.HigherCat.InftyNCat
import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# Morphisms of Γ-objects in the homotopy category as fractions

A `Γ`-object of complete `n`-fold Segal spaces is a diagram of Kan complexes on the product of
`Γ` with the multi-indices. These diagrams are closed under levelwise weak equivalences between
diagrams of Kan complexes, so that in any localisation at the levelwise weak equivalences every
morphism is a natural transformation followed by the inverse of a levelwise weak equivalence.

## Main results

* `CobordismGeneral.Models.exists_fraction`: morphisms of a localisation of a Kan saturated
  category of diagrams are fractions.
* `CobordismGeneral.Models.exists_fraction_gamma`: the case of `Γ`-objects of complete `n`-fold
  Segal spaces.
-/

universe v' u' v u w

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Models

/-- In a localisation of a Kan saturated category of diagrams at the levelwise weak equivalences
every morphism is a map followed by the inverse of a weak equivalence. -/
theorem exists_fraction {A : Type u} [Category.{v} A] {J : Type} [SmallCategory J]
    {U : A ⥤ J ⥤ SSet.{w}} [U.Full] [U.Faithful] (hU : IsKanSaturated U)
    {E : Type u'} [Category.{v'} E] (G : A ⥤ E) [G.IsLocalization (diagramEquivalences U)]
    {a b : A} (m : G.obj a ⟶ G.obj b) :
    ∃ (r : A) (f : a ⟶ r) (s : b ⟶ r), diagramEquivalences U s ∧ m ≫ G.map s = G.map f := by
  let W := diagramEquivalences U
  obtain ⟨m', rfl⟩ := (Localization.homEquiv W W.Q G).surjective m
  obtain ⟨x, hx⟩ := (homEquivComponent hU a b).symm.surjective m'
  obtain ⟨y, rfl⟩ := x.mk_surjective
  obtain ⟨g, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  refine ⟨replacement hU b, U.preimage (g ≫ (replacementIso hU b).inv), toReplacement hU b,
    toReplacement_mem hU b, ?_⟩
  rw [← Localization.homEquiv_map W W.Q G, ← Localization.homEquiv_map W W.Q G,
    ← Localization.homEquiv_comp, ← hx]
  refine congrArg _ ?_
  refine (congrArg (· ≫ _) (ofComponent_mk hU g)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Localization.Construction.wIso _ (toReplacement_mem hU b)).inv_hom_id).trans
      (Category.comp_id _))

/-- In a localisation of `Γ`-objects of complete `n`-fold Segal spaces at the levelwise weak
equivalences every morphism is a natural transformation followed by the inverse of a levelwise
weak equivalence. -/
theorem exists_fraction_gamma {n : ℕ} {E : Type u'} [Category.{v'} E]
    (G : (SegalGamma ⥤ InftyNCat.{w} n) ⥤ E)
    [G.IsLocalization ((levelwiseWeakEquivalences.{w} n).functorCategory SegalGamma)]
    {A B : SegalGamma ⥤ InftyNCat.{w} n} (m : G.obj A ⟶ G.obj B) :
    ∃ (R : SegalGamma ⥤ InftyNCat.{w} n) (f : A ⟶ R) (s : B ⟶ R),
      (∀ p, levelwiseWeakEquivalences.{w} n (s.app p)) ∧ m ≫ G.map s = G.map f := by
  let U := ObjectProperty.ι (IsCompleteNFoldSegal.{w} (n := n))
  have e : diagramEquivalences (indexFunctor U SegalGamma) =
      (levelwiseWeakEquivalences.{w} n).functorCategory SegalGamma := by
    rw [diagramEquivalences_index, diagramEquivalences_inftyNCat]
  have : G.IsLocalization (diagramEquivalences (indexFunctor U SegalGamma)) :=
    e.symm ▸ inferInstance
  obtain ⟨R, f, s, hs, h⟩ :=
    exists_fraction ((isKanSaturated_inftyNCat n).index (J := SegalGamma)) G m
  rw [e] at hs
  exact ⟨R, f, s, hs, h⟩

end CobordismGeneral.Models
