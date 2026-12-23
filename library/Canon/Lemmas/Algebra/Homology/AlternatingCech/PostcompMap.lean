import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural

/-!
# Transformations applied after alternating Čech complexes

The comparison of the total complex with an additive functor applied after it is natural in that
functor, and total complexes are functorial in the functor to diagrams.

## Main results

* `CategoryTheory.AlternatingCech.totalOnMap_comp`
* `CategoryTheory.AlternatingCech.map_totalOn_comp_totalOnPostcompIso`
-/

universe w v v' v'' u u' u''

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- Total complexes are functorial in the functor to diagrams. -/
theorem totalOnMap_comp {Φ Φ' Φ'' : E ⥤ Finset ι ⥤ A} [Φ.Additive] [Φ'.Additive] [Φ''.Additive]
    (τ : Φ ⟶ Φ') (τ' : Φ' ⟶ Φ'') :
    totalOnMap hU (τ ≫ τ') = totalOnMap hU τ ≫ totalOnMap hU τ' := by
  ext K n : 3
  refine hom_ext fun s _ p _ ↦ ?_
  change mapObj U _ n ≫ _ = (mapObj U _ n ≫ mapObj U _ n) ≫ _
  rw [Category.assoc, mapObj_proj, mapObj_proj, ← Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ _) (mapObj_proj _ n s p)).symm
  rw [Category.assoc]
  rfl

variable {B : Type u''} [Category.{v''} B] [Preadditive B] [HasFiniteProducts B]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {H H' : A ⥤ B} [H.Additive] [H'.Additive]
  [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
    (Discrete.functor fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) H]
  [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
    (Discrete.functor fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) H']
  [(Φ ⋙ (Functor.whiskeringRight _ _ _).obj H).Additive]
  [(Φ ⋙ (Functor.whiskeringRight _ _ _).obj H').Additive]

/-- **Naturality in the functor applied after.** -/
theorem map_totalOn_comp_totalOnPostcompIso (σ : H ⟶ H') (K : CochainComplex E ℤ) :
    (NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app ((totalOn Φ hU).obj K) ≫
        (totalOnPostcompIso Φ hU H').hom.app K =
      (totalOnPostcompIso Φ hU H).hom.app K ≫
        (totalOnMap hU (Functor.whiskerLeft Φ ((Functor.whiskeringRight _ _ _).map σ))).app K := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ ?_
  change (σ.app (obj ((system Φ).obj K) U n) ≫ postcompHom Φ U H' K n) ≫ _ =
    (postcompHom Φ U H K n ≫ mapObj U _ n) ≫ _
  rw [Category.assoc, postcompHom_proj, Category.assoc, mapObj_proj]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (postcompHom_proj Φ H K n s p)).symm
  exact (σ.naturality _).symm

end CategoryTheory.AlternatingCech
