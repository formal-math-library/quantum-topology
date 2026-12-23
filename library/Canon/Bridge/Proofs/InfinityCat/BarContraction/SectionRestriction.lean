import Canon.Bridge.Proofs.InfinityCat.BarContraction.Main
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer

/-!
# Balanced functors restricted along the section

The section of the contraction of the bar construction with a regular module is, over `[0]`, the
pair of an equivalence onto the tensored infinity-category and a constant object.  So a functor
that is balanced and preserves colimits in each variable restricts along it to one that preserves
small colimits.

## Main results

* `InfinityCat.functorBar.preservesSmallColimits_section_comp`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.functorBar

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **Balanced functors restrict along the section to functors that preserve small colimits.** -/
theorem preservesSmallColimits_section_comp [Quasicategory E] (hp : IsDeltaMonoidal 1 p)
    (hB : IsDeltaMonoidal 1 qB) (hf : IsMonoidalFunctor p qB f)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {σ₀ : (deltaUnderlying 1 qB : SSet.{u}) ⟶ fibre (barToBase p
      (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra p (𝟙 A)))
        (NDelta.pt fun _ => ⦋0⦌)}
    (hfst : AreNaturallyEquivalent (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ fst _ _ ≫
        fibreMapTo (rightModuleOfFunctor.source qB f) (rightModuleOfFunctor.source_comp hf.1)
          (NDelta.addMarkedFirst_pt 0)) (𝟙 _))
    {a₀ : (fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    (hsnd : AreNaturallyEquivalent (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _ ≫
        leftModuleOfFunctor.fibreSource (Category.id_comp p) 0) (SSet.const a₀))
    {G : functorBar qB p f (𝟙 A) ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) G) :
    SSet.PreservesSmallColimits.{w} (σ₀ ≫ (fibre _ _).ι ≫ G) := by
  obtain ⟨-, H, hH, hGH⟩ := hG
  obtain ⟨-, hU, v, huv, hvu⟩ := rightModuleOfFunctor.isEquivalence_fibreSource hp hB hf
  obtain ⟨hM, hN, l, hul, -⟩ := leftModuleOfFunctor.isEquivalence_fibreSource hp hp
    (g := 𝟙 A) ⟨Category.id_comp p, fun e he => he⟩
  have hR := rightModuleOfFunctor.isEquivalence_fibreSource hp hB hf
  have := hR.1
  have : Quasicategory (deltaUnderlying 1 qB : SSet.{u}) := hU
  let X := σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ fst _ _
  let Y := σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _
  have hX : AreNaturallyEquivalent X v := by
    have h₁ := huv.comp_left X
    have h₂ := hfst.comp_right v
    simp only [X, Category.assoc, Category.comp_id] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have hY : AreNaturallyEquivalent Y (SSet.const (l.app _ a₀)) := by
    have h₁ := hul.comp_left Y
    have h₂ := hsnd.comp_right l
    simp only [Y, Category.assoc, Category.comp_id, const_comp] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have hv : SSet.PreservesSmallColimits.{w} v :=
    IsEquivalence.preservesSmallColimits ⟨hU, hR.1, _, hvu.symm, huv.symm⟩
  refine preservesSmallColimits_of_areNaturallyEquivalent hE
    (PresentableObj.preservesSmallColimits_comp hv (hH.1 (l.app _ a₀))) ?_
  refine AreNaturallyEquivalent.symm ((hGH.comp_left σ₀).trans ?_)
  have h := (Operators.areNaturallyEquivalent_lift hX hY).comp_right H
  have e : lift X Y = σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [X]) (by simp [Y])
  rw [e, Category.assoc] at h
  refine h.trans ?_
  rw [← Category.assoc v, comp_lift, Category.comp_id, comp_const]
  exact areNaturallyEquivalent_refl _

end InfinityCat.functorBar
