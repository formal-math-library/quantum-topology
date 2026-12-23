/-
Classification maps that are levelwise weak equivalences give localizations.
-/
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Bridge.Proofs.InfinityCat.RelativeCategoryLocalization
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Localizations through classification diagrams

Let `F` be a map from the nerve of a category `D` to a quasicategory `E` that inverts a class `W`
of arrows.  If the map it gives from the classification diagram of `(D, W)` to the classifying
diagram of `E` is a levelwise weak equivalence, then `F` is a localization at `W`: restriction
along it is an equivalence from the maps out of `E` to the maps out of the nerve that invert `W`.

See more: Mazel-Gee, *The universality of the Rezk nerve*, Theorem 3.8.

## Main results

* `InfinityCat.isLocalizationAt_of_classificationMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {D : Type u} [SmallCategory D] {W : MorphismProperty D} [W.IsMultiplicative]
  {E : SSet.{u}} [Quasicategory E] {F : nerve D ⟶ E}
  (hF : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ f))))
  (hweq : ∀ m, Canon.IsWeakEquivalence ((classificationMap F hF).app m))

include hweq

/-- A map that inverts the class and gives a levelwise weak equivalence of diagrams is a
localization at the class. -/
theorem isLocalizationAt_of_classificationMap :
    IsLocalizationAt (fun e : (nerve D) _⦋1⦌ => W (ComposableArrows.hom e)) F := by
  have hiff : ∀ {K Y : SSet.{u}} [Quasicategory Y] {f g : K ⟶ Y},
      AreNaturallyEquivalent f g ↔ NatEquiv f g := areNaturallyEquivalent_iff_vertexIso
  let S : (nerve D) _⦋1⦌ → Prop := fun e => W (ComposableArrows.hom e)
  have hS : InvertsEdges S F := fun e he => by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact (isInvertibleEdge_iff_edge _).1 (hF f he)
  refine isLocalizationAt_iff_isEquivalence_restriction.2 ⟨hS, fun V _ => ?_⟩
  set T := fullSubcomplex ((ihom (nerve D)).obj V) {G | InvertsEdges S (homOfVertex G)}
  have hle : Subcomplex.range ((pre F).app V) ≤ T := by
    refine range_le_fullSubcomplex _ fun w e he => ?_
    rw [homOfVertex_pre_app_vertex]
    exact isInvertibleEdge_app (homOfVertex w) (hS e he)
  let P : (ihom E).obj V ⟶ (T : SSet.{u}) := Subcomplex.lift ((pre F).app V) hle
  have hP : P ≫ T.ι = (pre F).app V := Subcomplex.lift_ι _ _
  have hinv : ∀ e, S e → ((ihom (T : SSet.{u})).obj V).IsInvertibleEdge
      ((swapVariables T.ι).app _ e) := fun e he =>
      CobordismGeneral.Localisation.isInvertibleEdge_of_components _ fun k => by
    have hk := (vertex_mem_fullSubcomplex_iff _).1 k.2
    refine Eq.subst (motive := fun z => V.IsInvertibleEdge z) ?_ (hk e he)
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, comp_const]
    change _ = ((β_ (T : SSet.{u}) (nerve D)).hom ≫ uncurry T.ι).app (op ⦋1⦌)
      ((T : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k, (nerve D).map (𝟙 _) e)
    rw [Functor.map_id_apply]
    rfl
  obtain ⟨g, hg⟩ := exists_factor_of_classificationMap hF hweq (swapVariables T.ι)
    fun x y f hf => isInvertibleEdge_mk' (hinv (ComposableArrows.mk₁ f) hf)
  let G : (T : SSet.{u}) ⟶ (ihom E).obj V := swapVariables g
  have hG : NatEquiv (G ≫ (pre F).app V) T.ι := by
    rw [← swapVariables_swapVariables (G ≫ (pre F).app V), ← swapVariables_swapVariables T.ι,
      swapVariables_comp_pre, swapVariables_swapVariables]
    exact natEquiv_swapVariables (hiff.1 hg)
  have hGP : AreNaturallyEquivalent (G ≫ P) (𝟙 _) := by
    refine areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_of_natEquiv ?_)
    rw [Category.assoc, hP, Category.id_comp]
    exact hG
  have hPG : NatEquiv (𝟙 ((ihom E).obj V)) (P ≫ G) := by
    rw [← swapVariables_swapVariables (𝟙 ((ihom E).obj V)),
      ← swapVariables_swapVariables (P ≫ G)]
    refine natEquiv_swapVariables (hiff.1
      (areNaturallyEquivalent_of_classificationMap hF hweq
        (hiff.2 ?_)))
    rw [← swapVariables_comp_pre, ← swapVariables_comp_pre, Category.id_comp, Category.assoc]
    refine natEquiv_swapVariables (natEquiv_symm ?_)
    have := natEquiv_comp_left P hG
    rwa [hP] at this
  exact ⟨P, hP, inferInstance, inferInstance, G, areNaturallyEquivalent_of_natEquiv hPG, hGP⟩

end InfinityCat

end
