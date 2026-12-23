import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LoopsTorsorEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# Torsors on the fibres of the classifying stack over ordinary algebras

When the loops of the classifying stack at the trivial torsor are `G`, some extension of its
universal map to the locally trivial torsors is a weak equivalence on the fibre over every
ordinary algebra.

## Main results

* `DerivedGeometry.exists_torsorsMap_fibrewise`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  {Y : Over (animatedAlgebras k)}

/-- **Torsors are the fibres of the classifying stack over ordinary algebras**, its loops at the
trivial torsor being `G`. -/
theorem exists_torsorsMap_fibrewise (hT : InfinityCat.IsEquivalence (toAnimated k))
    {η : classifyingPoints k H ⟶ Y} (hη : IsUniversalMapTo IsDerivedStack η)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget Y.left) ≫ arrowSource Y.left)
      ((torsorArrows η).app _ (universalPair R))) :
    ∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y,
      AreNaturallyEquivalentOver Y.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
        ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
          (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
            (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
            Y.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
            ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
            ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  obtain ⟨ψ, hψ, hw, g, hg, h₁, h₂⟩ := exists_isEquivalenceOver_torsorsToRestriction hT
    (fun F hF ↦ ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra hT⟩) hη hloop
  refine ⟨ψ, hψ, fun A ↦ ?_⟩
  have hM : leftFibrations (restrictionToAlgebras Y).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) Y.hom
      (animatedAlgebras.ofAlgebraFunctor k) hη.2.1.1
  obtain ⟨-, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := h₁
  obtain ⟨-, Θ, hΘ₀, hΘ₁, hΘ, -⟩ := CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration hM) h₂
  rw [Category.id_comp] at hΦ hΘ
  let e : pullback (restrictionToAlgebras Y).hom (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) ≅
      pullback Y.hom (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
    pullbackLeftPullbackSndIso Y.hom (animatedAlgebras.ofAlgebraFunctor k) _ ≪≫
      pullback.congrHom rfl (SSet.const_comp _ _)
  have key := (isWeakEquivalence_fibre_of_homotopyInverse (torsorsToRestriction ψ).left hw g hg
    Φ hΦ₀ hΦ₁ hΦ Θ hΘ₀ hΘ₁ hΘ (nerveEquiv.symm A)).comp
      (HigherCat.isWeakEquivalence_of_isIso e.hom)
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp key
  have he : e.hom ≫ pullback.fst _ _ = pullback.fst (restrictionToAlgebras Y).hom _ ≫
      pullback.fst Y.hom (animatedAlgebras.ofAlgebraFunctor k) :=
    (Category.assoc _ _ _).trans ((congrArg
      ((pullbackLeftPullbackSndIso Y.hom (animatedAlgebras.ofAlgebraFunctor k) _).hom ≫ ·)
      ((congrArg (· ≫ pullback.fst _ _) (pullback.congrHom_hom _ _)).trans
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))).trans
          (pullbackLeftPullbackSndIso_hom_fst _ _ _))
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg _ he).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ pullback.fst Y.hom _) (pullback.lift_fst _ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst ψ.left _ (Over.w ψ)))

end DerivedGeometry

end
