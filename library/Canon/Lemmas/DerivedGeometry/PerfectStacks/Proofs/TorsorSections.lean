import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Model
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.SymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBase

/-!
# Sheaves on a classifying stack from sections over the trivial torsors

Modules descend along flat covers, so restriction of quasi-coherent sheaves on a classifying stack
to the trivial torsors is an equivalence of symmetric monoidal infinity-categories with the
sections over them.  An inverse is symmetric monoidal.

See more: BFN, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.PerfectStacks.exists_sectionsEquivalence`: the inverse.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry.TrivialTorsors

noncomputable section

namespace DerivedGeometry.PerfectStacks

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Sheaves on a classifying stack are sections over the trivial torsors**, by a symmetric
monoidal equivalence whose composite with restriction is the identity. -/
theorem exists_sectionsEquivalence [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) :
    ∃ (s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints BG : SSet.{u + 1}))
      (hs : s ≫ Prestack.dgPoints.algebra BG = TrivialTorsors.resolutionsMap k H)
      (G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.qcohMonoidal hm BG).total),
      AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ BG.points)
          (s ≫ (Prestack.dgPoints BG).ι ≫ fst _ _) ∧
        IsSymMonFunctor (sectionsProj k H) (Prestack.qcohProj BG) G ∧
        InfinityCat.IsEquivalence G ∧
        AreNaturallyEquivalentOver (sectionsProj k H)
          (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s
            ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs))) (𝟙 _) := by
  have hA : InfinityCat.IsEquivalence (toAnimated k) := isEquivalence_toAnimated (k := k)
  have hdesc : ∀ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (j : moduleFamily k ⟶ X), IsCoCartesianFibration q → InfinityCat.IsEquivalence j →
        j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1} →
        ∀ c : DescentCone k, InfinityCat.IsEquivalence
          (coCartesianSectionsRestrict q (c.cone.hom ▷ NFin.{u + 1} ≫ 𝟙 _) c.inclusion.left) := by
    let : Algebra ℚ k := DivisionRing.toRatAlgebra
    intro X q j hq hj hw c
    rw [Category.comp_id]
    exact isEquivalence_restrict_descentCone hA (fun R S φ hφ X hX hX' =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hX').2.2.2.1) hq hj hw c
  obtain ⟨s, hs, hsη, hRe, hR⟩ := exists_restrict_torsorPoints_of_descent hA hdesc hη
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (Prestack.qcohMonoidal hm BG).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have := quasicategory_of_innerFibration (sectionsProj k H)
  have := quasicategory_of_innerFibration (Prestack.qcohMonoidal hm BG).proj
  obtain ⟨-, -, g, hg, hgc, hRg, hgR⟩ :=
    CatTransfer.exists_inverse_preserving hQ hS (hRe.isEquivalenceOver hQ hS hR.1)
  exact ⟨s, hs, g, hsη, ⟨hg, hgc⟩,
    ⟨inferInstance, inferInstance, _, hgR.areNaturallyEquivalent.symm,
      hRg.areNaturallyEquivalent.symm⟩, hgR⟩

end DerivedGeometry.PerfectStacks

end
