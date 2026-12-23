import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CompactTests
import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Restriction
import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Exchange maps between Ind-completions

A transformation between functors preserving filtered colimits out of an Ind-completion is
invertible when it is so at the values.  So the exchange map of a square of such functors, whose
right adjoints preserve filtered colimits, is an equivalence as soon as at each value `c`
composition with it is bijective on maps out of each value `a` (Gaitsgory–Rozenblyum, *A study in
derived algebraic geometry* I.4, 5.2.2; Lurie, *Higher topos theory*, Proposition 5.3.5.10).

## Main results

* `InfinityCat.IsIndCompletion.isInvertibleTransformation_of_values`: the test at values.
* `InfinityCat.IsIndCompletion.isExchangeEquivalence_of_bijective`: the reduction to values.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A transformation between functors preserving filtered colimits out of an Ind-completion is
invertible when it is invertible at the values. -/
theorem IsIndCompletion.isInvertibleTransformation_of_values {A A' D : SSet.{u}} [Quasicategory D]
    {j : A ⟶ A'} (hj : IsIndCompletion.{w} j) (H : A' ⊗ Δ[1] ⟶ D)
    (h₀ : PreservesFilteredColimits.{w} (ι₀ ≫ H)) (h₁ : PreservesFilteredColimits.{w} (ι₁ ≫ H))
    (hH : ∀ a, IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (j.app _ a)) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleTransformation H := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hj
  refine hgen (fun x => IsInvertibleEdge
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))) hH
    fun K hK p c hfil hc hk => ?_
  have hh := isColimitCocone_of_sset hc
  refine IsColimitCocone.isInvertibleEdge_component H hh.1 ?_ ?_ fun k => ?_
  · exact h₀.isColimitCocone_comp hK hfil hh
  · exact h₁.isColimitCocone_comp hK hfil hh
  · rw [ι₀_coconeCylinder]
    exact hk k

attribute [local instance] TwoCells.homCategoryQCat in
open TwoCells in
/-- **The exchange map of a square between Ind-completions is tested on values.**  It is an
equivalence when the functors and right adjoints preserve filtered colimits and, at every value
`c`, composition with it is bijective on maps out of every value `a`. -/
theorem IsIndCompletion.isExchangeEquivalence_of_bijective {C D C' D' : SSet.QCat.{w + 1}}
    {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'} (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    {α : C.obj ⊗ Δ[1] ⟶ D'.obj} (α₀ : ι₀ ≫ α = (a ≫ F').hom) (α₁ : ι₁ ≫ α = (F ≫ b).hom)
    {A E : SSet.{w + 1}} {jA : A ⟶ C'.obj} (hjA : IsIndCompletion.{w} jA)
    (hst : SSet.IsStableCategory C'.obj) (hco : SSet.IsCocomplete.{w} C'.obj) (a₀ : A _⦋0⦌)
    {jE : E ⟶ D.obj} (hjE : IsIndCompletion.{w} jE)
    (hG : PreservesFilteredColimits.{w} G.hom) (ha : PreservesFilteredColimits.{w} a.hom)
    (hb : PreservesFilteredColimits.{w} b.hom) (hG' : PreservesFilteredColimits.{w} G'.hom)
    (h : ∀ (c : E _⦋0⦌) (x : A _⦋0⦌), Function.Bijective fun f :
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C'.obj) (jA.app _ x) ⟶
        Truncated.HomotopyCategory.mk (a.hom.app _ (G.hom.app _ (jE.app _ c))) =>
      f ≫ adj'.homotopyCategoryAdjunction.unit.app
          (Truncated.HomotopyCategory.mk (a.hom.app _ (G.hom.app _ (jE.app _ c)))) ≫
        (HoCat.functor G').map (HoCat.component α α₀ α₁ (G.hom.app _ (jE.app _ c))) ≫
        (HoCat.functor G').map ((HoCat.functor b).map
          (adj.homotopyCategoryAdjunction.counit.app
            (Truncated.HomotopyCategory.mk (jE.app _ c))))) :
    IsExchangeEquivalence adj adj' a b α := by
  have := C'.property
  obtain ⟨d, d₀, d₁, hd, hmate⟩ := adj.exists_isExchangeMap adj' a b α α₀ α₁
  refine ⟨d, hd, hjE.isInvertibleTransformation_of_values d (d₀ ▸ hG.comp ha) (d₁ ▸ hb.comp hG')
    fun c => (MapEdge.isInvertibleTransformation_iff_at d d₀ d₁ _).2 ?_⟩
  let u := (toHo.map (twoCell d d₀ d₁)).app (Truncated.HomotopyCategory.mk (jE.app _ c))
  have hu : u = adj'.homotopyCategoryAdjunction.unit.app
        (Truncated.HomotopyCategory.mk (a.hom.app _ (G.hom.app _ (jE.app _ c)))) ≫
      (HoCat.functor G').map (HoCat.component α α₀ α₁ (G.hom.app _ (jE.app _ c))) ≫
      (HoCat.functor G').map ((HoCat.functor b).map
        (adj.homotopyCategoryAdjunction.counit.app
          (Truncated.HomotopyCategory.mk (jE.app _ c)))) := by
    refine (congrArg (fun m => (toHo.map m).app _) hmate).trans ?_
    rw [toHo_mateEquiv_app, toHo_twoCell_app α α₀ α₁,
      show (toHo.map adj'.twoCellAdjunction.unit).app _ = _ from toHo_twoCell_app _ _ _ _,
      show (toHo.map adj.twoCellAdjunction.counit).app _ = _ from toHo_twoCell_app _ _ _ _]
    rfl
  have hi : IsIso u := hjA.isIso_of_bijective_comp hst hco a₀ u (by rw [hu]; exact h c)
  have e : u = HoCat.component d d₀ d₁ (jE.app _ c) := toHo_twoCell_app d d₀ d₁ _
  rw [e] at hi
  exact hi

end InfinityCat
