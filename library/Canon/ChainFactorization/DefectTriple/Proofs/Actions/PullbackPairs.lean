/-
Pairs of an object and an action with algebra part a value of a functor.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ActionsDetection
import Canon.ChainFactorization.DefectTriple.Proofs.RestrictionRealization
import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackColimit
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback

/-!
# Pairs with actions are detected on their two objects

Let a functor `a` give the algebra part.  The pairs of an object and an action with algebra part
its value restrict to the object and to the module colour of the action.  This restriction is
conservative, and a simplicial pair it splits has a realisation that it keeps.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5.

## Main results

* `FieldTheoryResults.DefectTriple.quasicategory_pairsWithActions`
* `FieldTheoryResults.DefectTriple.isConservative_pairsWithActions`
* `FieldTheoryResults.DefectTriple.hasPreservedRealization_pairsWithActions`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {An E V : SSet.{1}} [Quasicategory An] {p : E ⟶ NFin.{1}} {q : V ⟶ NFin.{1}}
  [IsSymmetricMonoidal q] [InnerFibration p] (a : An ⟶ FunBitensor algebraEnvelope p q)

omit [InnerFibration p] in
/-- Pairs with actions form a quasicategory. -/
theorem quasicategory_pairsWithActions :
    Quasicategory (pullback (restrictToAlgebraFamilies p q) a) := by
  have : InnerFibration (pullback.snd (restrictToAlgebraFamilies p q) a) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isIsofibration_restrictToAlgebraFamilies (p := p) (q := q)).2.2.1
  exact quasicategory_of_innerFibration (pullback.snd (restrictToAlgebraFamilies p q) a)

/-- **Pairs with actions are detected on the object and at the module colour.** -/
theorem isConservative_pairsWithActions :
    IsConservative (CartesianMonoidalCategory.lift (pullback.snd (restrictToAlgebraFamilies p q) a)
      (pullback.fst _ _ ≫ restrictToModuleColour p q)) := by
  intro x y e he
  have hiso := isIsofibration_restrictToAlgebraFamilies (p := p) (q := q)
  have := hiso.1
  have := hiso.2.1
  have hn : IsInvertibleEdge (e.map (pullback.snd (restrictToAlgebraFamilies p q) a)) :=
    isInvertibleEdge_of_edge_eq rfl (he.map (fst _ _))
  refine IsInvertibleEdge.of_isPullback hiso.2.2.1 (IsPullback.of_hasPullback _ _).flip e hn
    (isInvertibleEdge_actions (e.map (pullback.fst _ _)) ?_
      (isInvertibleEdge_of_edge_eq rfl (he.map (snd _ _))))
  refine isInvertibleEdge_of_edge_eq ?_ (hn.map a)
  exact (congrArg (fun φ : pullback (restrictToAlgebraFamilies p q) a ⟶ _ => φ.app _ e.edge)
    pullback.condition).symm

/-- **A simplicial pair with split restrictions has a realisation that they keep.** -/
theorem hasPreservedRealization_pairsWithActions
    (U : SimplicialObjectIn (pullback (restrictToAlgebraFamilies p q) a))
    (hU : IsGSplit (CartesianMonoidalCategory.lift
      (pullback.snd (restrictToAlgebraFamilies p q) a)
      (pullback.fst _ _ ≫ restrictToModuleColour p q)) U) :
    HasPreservedRealization (CartesianMonoidalCategory.lift
      (pullback.snd (restrictToAlgebraFamilies p q) a)
      (pullback.fst _ _ ≫ restrictToModuleColour p q)) U := by
  have := quasicategory_pairsWithActions (p := p) (q := q) a
  have hiso := isIsofibration_restrictToAlgebraFamilies (p := p) (q := q)
  have := hiso.1
  have := hiso.2.1
  obtain ⟨W, hW⟩ := hU
  let b : pullback (restrictToAlgebraFamilies p q) a ⟶ An := pullback.snd _ _
  let f := pullback.fst (restrictToAlgebraFamilies p q) a
  have hUn : IsSplitSimplicialObject (U ≫ b) := ⟨W ≫ fst _ _,
    (Category.assoc _ W _).symm.trans ((congrArg (· ≫ fst _ _) hW).trans
      ((Category.assoc _ _ _).trans (congrArg (U ≫ ·) (lift_fst _ _))))⟩
  have hUA : IsSplitSimplicialObject ((U ≫ f) ≫ restrictToAlgebraFamilies p q) := by
    obtain ⟨Wn, hWn⟩ := id hUn
    refine ⟨Wn ≫ a, ?_⟩
    rw [← Category.assoc, hWn]
    simp only [b, f, Category.assoc, pullback.condition]
    exact Category.assoc _ _ _
  have hUM : IsSplitSimplicialObject ((U ≫ f) ≫ restrictToModuleColour p q) :=
    ⟨W ≫ snd _ _, (Category.assoc _ W _).symm.trans ((congrArg (· ≫ snd _ _) hW).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (U ≫ ·) (lift_snd _ _)).trans (Category.assoc _ _ _).symm)))⟩
  obtain ⟨g, x, hg₀, hg, hgA, hgM⟩ := exists_isColimitCocone_actions (U ≫ f) hUA hUM
  obtain ⟨Wn, hWn⟩ := id hUn
  obtain ⟨h₁, x₁, hp₁, hh₁⟩ : ∃ h₁ x₁, ι₀ ≫ h₁ = U ≫ b ∧ IsColimitCocone h₁ x₁ :=
    let ⟨h, h₀, hh, _⟩ := exists_isColimitCocone_of_split (U ≫ b) Wn hWn
    ⟨h, _, h₀, hh⟩
  obtain ⟨h, z, hh₀, hh, ha, hz, hb⟩ := exists_isColimitCocone_pullback hiso
    (IsPullback.of_hasPullback _ _).flip U hp₁ hh₁
    (hh₁.comp_of_isSplit (hp₁ ▸ hUn) a) hg₀ hg hgA
  refine ⟨h, z, hh₀, hh, isColimitCocone_prod ?_ ?_⟩
  · rw [Category.assoc, lift_fst, ha]
    exact (congrArg (IsColimitCocone h₁) hz).mpr hh₁
  · rw [Category.assoc, lift_snd, ← Category.assoc]
    exact hb.map_of_map hg (by rw [← Category.assoc, hh₀, hg₀]) hgM

end FieldTheoryResults.DefectTriple

end
