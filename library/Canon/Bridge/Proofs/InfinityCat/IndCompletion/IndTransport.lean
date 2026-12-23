import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndPresentable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndStable
import Canon.InfinityFoundations.IndCompletion.Proofs
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.Transport.UliftStableDescent

/-!
# Ind-completions of small categories

Let `j : A ⟶ D` exhibit `D` as the Ind-completion of a small infinity-category with finite
colimits, in any universe above the one of small simplicial sets.  A small model `C` of `A` lives
in the least such universe and `D` is equivalent to the lift of its Ind-category, by the universal
property and the recognition of Ind-categories.  So `D` is cocomplete, locally small and
presentable, and the values of `j` make it compactly generated; if `A` is stable, so is `D`.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11 and Theorem 5.5.1.1.

## Main results

* `InfinityCat.hasFiniteColimits_of_uliftIso`: finite colimits in a small model.
* `InfinityCat.IsIndCompletion.exists_uliftModel`: the equivalence with a lifted Ind-category.
* `InfinityCat.IsIndCompletion.isPresentable`: presentability.
* `InfinityCat.IsIndCompletion.isStableCategory`: stability.
* `InfinityCat.IsIndCompletion.isCompactlyGenerated`: compact generation.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet
open scoped Cardinal

noncomputable section

namespace InfinityCat

/-- A simplicial set isomorphic to the lift of one has finite colimits only if that one has. -/
theorem hasFiniteColimits_of_uliftIso {C : SSet.{u}} [Quasicategory C] {A : SSet.{max u v}}
    (e : SSet.uliftFunctor.{v}.obj C ≅ A) (hA : SSet.HasFiniteColimits A) :
    SSet.HasFiniteColimits C := by
  intro K _ p
  have hfin : (SSet.uliftFunctor.{v}.obj K).Finite := ⟨Finite.of_surjective
    (fun x : K.N => SSet.N.mk (X := SSet.uliftFunctor.{v}.obj K) (ULift.up x.simplex)
      ((mem_nonDegenerate_ulift_iff _).2 x.nonDegenerate))
    fun y => ⟨SSet.N.mk y.simplex.down ((mem_nonDegenerate_ulift_iff _).1 y.nonDegenerate), rfl⟩⟩
  obtain ⟨c, hc⟩ := hA _ (SSet.uliftFunctor.{v}.map p ≫ e.hom)
  have hp : (SSet.uliftFunctor.{v}.map p ≫ e.hom) ≫ e.inv = SSet.uliftFunctor.{v}.map p := by
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  let c₁ := (coconeSpaceMap e.inv (SSet.uliftFunctor.{v}.map p ≫ e.hom)).app _ c
  have hc₁ : SSet.IsColimitCocone c₁ :=
    (isHomInitial_iff_of_iso (asIso (coconeSpaceMap e.inv _)) c).2 hc
  obtain ⟨d, hd, hx⟩ := exists_cocone_of_ulift (p := p) (Iso.refl _)
    ((Category.id_comp _).trans hp) c₁
  exact ⟨d, (isColimitCocone_sset_ulift_iff hd hx).1 hc₁⟩

variable {A D : SSet.{max u (w + 1)}} {j : A ⟶ D} [∀ n, Small.{w} (A.obj n)]

/-- An Ind-completion of a small category is equivalent to the lift of the Ind-category of a
small model of it. -/
theorem IsIndCompletion.exists_uliftModel (hj : IsIndCompletion.{w} j) :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (_ : ∀ n, Small.{w} (C.obj n))
      (_ : SSet.uliftFunctor.{u}.obj C ≅ A)
      (F : SSet.uliftFunctor.{u}.obj
        (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}) ⟶ D),
      IsEquivalence F := by
  obtain ⟨C, hC, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w, u, w + 1} A
  have : ∀ n, Small.{w} (C.obj n) := hC
  obtain ⟨hAq, hDq, -⟩ := id hj
  have : Quasicategory C := (Ulift.quasicategory_iff.{u} C).1 (quasicategory_of_iso e.symm)
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ :=
    hj.of_iso e.symm (Iso.refl D) (f' := e.hom ≫ j) (by simp)
  obtain ⟨⟨y, hy⟩, hprop, -⟩ := InfinityFoundations.ind_completion_proved.{u, w} C hC
  obtain ⟨jI, -, huniv⟩ := hprop y hy
  obtain ⟨hres, hrec⟩ := huniv D hDq fun K hK hfil p => hcol K hK p hfil
  obtain ⟨-, -, T, -, hT⟩ := hres
  let X : SSet.{max u (w + 1)} :=
    SSet.uliftFunctor.{u}.obj (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1})
  let F : X ⟶ D := homOfVertex (T.app _ (SSet.diagramVertex (e.hom ≫ j))).1
  have hF : PreservesFilteredColimits.{w} F :=
    (vertex_mem_fullSubcomplex_iff _).1 (T.app _ (SSet.diagramVertex (e.hom ≫ j))).2
  have hjF : AreNaturallyEquivalent (SSet.uliftFunctor.{u}.map jI ≫ F) (e.hom ≫ j) := by
    rw [areNaturallyEquivalent_iff_vertexIso]
    have hv := vertexIso_app_of_areNaturallyEquivalent hT (SSet.diagramVertex (e.hom ≫ j))
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hv
    have h : ((pre (SSet.uliftFunctor.{u}.map jI)).app D).app _
        ((filteredColimitFunctors.{w} X D).ι.app _
          (T.app _ (SSet.diagramVertex (e.hom ≫ j)))) =
        homVertexEquiv _ D (SSet.uliftFunctor.{u}.map jI ≫ F) := by
      rw [← SSet.homOfVertex_pre_app_vertex]
      exact (SSet.diagramVertex_homOfVertex_eq _).symm
    exact h ▸ hv
  have hFe : IsEquivalence F := (hrec _ F ⟨hF, hjF⟩).2
    ⟨(isFullyFaithful_iff.2 hff), hcpt, fun P hP hcl x => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl x⟩
  exact ⟨C, inferInstance, hC, e, F, hFe⟩

/-- **An Ind-completion of a small category with finite colimits is presentable.** -/
theorem IsIndCompletion.isPresentable (hj : IsIndCompletion.{w} j) (hA : SSet.HasFiniteColimits A) :
    ∃ _ : Quasicategory D, IsPresentable.{w} D := by
  obtain ⟨C, _, _, e, F, hF⟩ := hj.exists_uliftModel
  obtain ⟨_, hI⟩ := exists_isPresentable_indCategory.{w} (hasFiniteColimits_of_uliftIso e hA)
  have := hF.2.1
  exact ⟨inferInstance, (IsEquivalence.isPresentable_iff hF).1
    ((isPresentable_ulift_iff.{w, u} (X := (indCategory C ℵ₀ Cardinal.isRegular_aleph0 :
      SSet.{w + 1}))).2 hI)⟩

/-- **An Ind-completion of a small stable category is stable.** -/
theorem IsIndCompletion.isStableCategory (hj : IsIndCompletion.{w} j)
    (hA : SSet.IsStableCategory A) : SSet.IsStableCategory D := by
  obtain ⟨C, _, _, e, F, hF⟩ := hj.exists_uliftModel
  have hC : SSet.IsStableCategory C :=
    isStableCategory_of_ulift.{u} (isStableCategory_of_iso e.symm hA)
  have hI := InfinityFoundations.isStableCategory_indCategory hC (hκ := Cardinal.isRegular_aleph0)
  have := hI.quasicategory
  have : Quasicategory D := hF.2.1
  exact isStableCategory_of_isEquivalence hF (isStableCategory_ulift.{u} hI)

/-- **An Ind-completion of a small category with finite colimits is compactly generated.** -/
theorem IsIndCompletion.isCompactlyGenerated (hj : IsIndCompletion.{w} j)
    (hA : SSet.HasFiniteColimits A) : IsCompactlyGenerated.{w} D := by
  obtain ⟨_, h₁, h₂, -⟩ := hj.isPresentable hA
  have : Small.{w} (Set.range (j.app (op ⦋0⦌))) := small_range _
  exact isCompactlyGenerated_of_detecting h₁ h₂ (Set.range (j.app (op ⦋0⦌)))
    (by rintro _ ⟨a, rfl⟩; exact hj.2.2.2.2.1 a)
    (hj.detectsInvertible _ fun a => ⟨_, ⟨a, rfl⟩, Edge.id _, isInvertibleEdge_id _⟩)

end InfinityCat

end
