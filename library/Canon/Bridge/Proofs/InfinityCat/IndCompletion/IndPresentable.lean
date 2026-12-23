import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndLocal
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IsIndCompletion
import Canon.Bridge.Proofs.InfinityCat.Presheaves.AccessiblePresentable
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentable
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits

/-!
# Ind-categories of small categories with finite colimits are presentable

The Ind-category of a small infinity-category with finite colimits is a reflective full
subcategory of presheaves, so it is cocomplete, hence presentable.  In any Ind-completion the
values detect invertible edges, as they generate under filtered colimits.

See more: Lurie, *Higher topos theory*, Theorem 5.5.1.1 and Proposition 5.3.5.15.

## Main results

* `InfinityCat.IsIndCompletion.detectsInvertible`: the values detect invertible edges.
* `InfinityCat.hasColimitsOfShape_indCategory`: small colimits.
* `InfinityCat.exists_isPresentable_indCategory`: presentability.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Cardinal

noncomputable section

namespace InfinityCat

/-- The values of a functor exhibiting an Ind-completion detect invertible edges. -/
theorem IsIndCompletion.detectsInvertible {A D : SSet.{u}} [Quasicategory D] {j : A ⟶ D}
    (hj : IsIndCompletion.{w} j) (G : Set (D _⦋0⦌))
    (hG : ∀ a, ∃ g ∈ G, ∃ e : Edge g (j.app _ a), IsInvertibleEdge e) :
    DetectsInvertible G := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hj
  refine DetectsInvertible.of_closure (fun _ => True) fun P hGP hP x =>
    hgen (· ∈ P) (fun a => ?_) (fun K hK p c _ hc hk => ?_) x
  · obtain ⟨g, hg, e, he⟩ := hG a
    obtain ⟨c, hc, hc'⟩ := exists_isColimitCocone_point he
    rw [← hc']
    refine hP _ trivial _ _ (isColimitCocone_of_sset hc) fun k => ?_
    rw [ι₀_coconeCylinder, const_app_zero]
    exact hGP hg
  · refine hP K trivial _ _ (isColimitCocone_of_sset hc) fun k => ?_
    rw [ι₀_coconeCylinder]
    exact hk k

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- The Ind-category of a small category with finite colimits has small colimits. -/
theorem hasColimitsOfShape_indCategory (hC : SSet.HasFiniteColimits C) {K : SSet.{w + 1}}
    (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨S, _, hends, hS⟩ := exists_localSubcategory_eq_indCategory hC
  rw [hS]
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_localSubcategory Cardinal.isRegular_aleph0
    (fun U hU => hasColimitsOfShape_of_hasSmallColimits (hasSmallColimits_presheaves C) hU)
    hasSmallFillers_presheaves hends
  exact hasColimitsOfShape_of_isLeftAdjoint_ι hL
    (hasColimitsOfShape_of_hasSmallColimits (hasSmallColimits_presheaves C) hK)

/-- **The Ind-category of a small category with finite colimits is presentable.** -/
theorem exists_isPresentable_indCategory (hC : SSet.HasFiniteColimits C) :
    ∃ _ : Quasicategory (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}),
      IsPresentable.{w} (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}) := by
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨jI, -, hI⟩ := exists_isIndCompletion_indCategory hj
  have := hI.snd.fst
  exact ⟨inferInstance, isPresentable_indCategory C ℵ₀ Cardinal.isRegular_aleph0
    (hasSmallColimits_of_hasColimitsOfShape fun _ hK => hasColimitsOfShape_indCategory hC hK)⟩

end InfinityCat

end
