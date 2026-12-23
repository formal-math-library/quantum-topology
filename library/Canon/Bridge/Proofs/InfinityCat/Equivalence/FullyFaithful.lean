import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Paths
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Equivalence.OfFullyFaithful

/-!
# Fully faithful and essentially surjective functors are equivalences

A functor of quasicategories factors as the constant invertible paths followed by their ends.
The ends form an inner fibration, which is surjective on vertices if the functor is essentially
surjective and a weak equivalence on spaces of maps if the functor is fully faithful; it is then
a trivial fibration and the functor is an equivalence.

## Main results

* `SSet.IsHomEquivalence.pathEnd`
* `InfinityCat.isEquivalence_of_isHomEquivalence`
* `InfinityCat.isEquivalence_of_isFullyFaithful_of_essSurj`
* `InfinityCat.IsEquivalence.isFullyFaithful`

See more: Lurie, *Higher topos theory*, Definitions 1.1.5.14 and 1.2.10.1.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {C D : SSet.{u}} [Quasicategory D] {F : C ⟶ D}

/-- The ends of the invertible paths of an equivalence on spaces of maps are one. -/
theorem IsHomEquivalence.pathEnd (hF : IsHomEquivalence F) :
    IsHomEquivalence (SSet.pathEnd F) := by
  let m : pathSpace_o F ⟶ pathSpace_o (𝟙 D) :=
    pathMap F (𝟙 D) rfl
  have hend : m ≫ SSet.pathEnd (𝟙 D) = SSet.pathEnd F :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      congrArg (fun p ↦ yonedaEquiv (ι₁ ≫ p)) (Category.comp_id s.path)
  have hm : IsHomEquivalence m := by
    refine .of_comp (g := pathStart (𝟙 D)) ?_ (.of_rlp (rlp_pathStart (𝟙 D)))
    exact (IsHomEquivalence.of_rlp (rlp_pathStart F)).comp hF
  exact hend ▸ hm.comp
    (.of_rlp (rlp_pathEnd (isCategoricalEquivalence_of_isIso (𝟙 D)).hasHomotopyLifts))

end SSet

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}

/-- A functor of quasicategories which is a weak equivalence on spaces of maps and essentially
surjective is an equivalence. -/
theorem isEquivalence_of_isHomEquivalence (hF : SSet.IsHomEquivalence F)
    (hs : ∀ d : D _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e) :
    IsEquivalence F := by
  have hst := rlp_pathStart F
  have : Quasicategory (pathSpace_o F) := quasicategory_of_rlp hst
  have := innerFibration_pathEnd F
  have hsurj : Function.Surjective ((pathEnd F).app (op ⦋0⦌)) := by
    intro d
    obtain ⟨c, e, he⟩ := hs d
    let t : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ D := snd _ _ ≫ yonedaEquiv.symm e.edge
    have h₀ : ι₀ ≫ t = yonedaEquiv.symm c ≫ F := by
      rw [yonedaEquiv_symm_comp, ← e.src_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm,
        ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      simp [stdSimplex.δ_one_eq_const]
    have h₁ : ι₁ ≫ t = yonedaEquiv.symm d := by
      rw [← e.tgt_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      simp [stdSimplex.δ_zero_eq_const]
    obtain ⟨l, -, hl, -⟩ := exists_hom_pathSpace (yonedaEquiv.symm c) (.ofCylinder t h₀ h₁)
      fun v ↦ by
        refine isEquivalenceEdge_of_edge_eq ?_ ((Export.Higher.isInvertibleEdge_iff e).1 he)
        refine (yonedaEquiv.apply_symm_apply e.edge).symm.trans ?_
        exact congrArg ((yonedaEquiv.symm e.edge).app (op ⦋1⦌))
          (by ext i; fin_cases i <;> rfl)
    exact ⟨yonedaEquiv l, by rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩
  have hend := rlp_of_isHomEquivalence hF.pathEnd hsurj
  have hc : IsCategoricalEquivalence_o (constPath F) := by
    refine IsCategoricalEquivalence_o.of_comp (isCategoricalEquivalence_of_rlp hst) ?_
    rw [show constPath F ≫ pathStart F = 𝟙 C from
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl]
    exact isCategoricalEquivalence_of_isIso _
  exact (isEquivalence_iff_isCategoricalEquivalence F).2
    (constPath_pathEnd F ▸ hc.comp (isCategoricalEquivalence_of_rlp hend))

/-- A fully faithful and essentially surjective functor of quasicategories is an equivalence. -/
theorem isEquivalence_of_isFullyFaithful_of_essSurj (hF : IsFullyFaithful F)
    (hs : ∀ d : D _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e) :
    IsEquivalence F :=
  isEquivalence_of_isHomEquivalence (isFullyFaithful_iff_isHomEquivalence.1 hF) hs

/-- An equivalence of quasicategories is fully faithful. -/
theorem IsEquivalence.isFullyFaithful (hF : IsEquivalence F) : IsFullyFaithful F := by
  refine isFullyFaithful_iff_isHomEquivalence.2 ?_
  have hend := rlp_pathEnd
    ((isEquivalence_iff_isCategoricalEquivalence F).1 hF).hasHomotopyLifts
  rw [← constPath_pathEnd F]
  refine SSet.IsHomEquivalence.comp ?_ (.of_rlp hend)
  refine .of_comp (g := pathStart F) ?_ (.of_rlp (rlp_pathStart F))
  rw [show constPath F ≫ pathStart F = 𝟙 C from
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl]
  exact .of_rlp (MorphismProperty.rlp_of_isIso (T := _) (𝟙 C))

end InfinityCat
