import Canon.AlgebraicGeometry.Prestack.DeformationTheory.SplitExtension
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SquareCospan
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex

/-!
# Pullbacks along the zero section of a split square-zero extension

Animated algebras have finite limits, so every map `B ⟶ B ⊕ M` has a pullback along the zero
section.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_isPullbackSquare`: the pullback.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet InfinityCat DerivedGeometry FoundationalLemmas.Spectrification

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k]

variable (k) in
/-- The opposite of animated algebras has finite colimits: animated algebras have finite limits. -/
theorem hasFiniteColimits_op_animatedAlgebras :
    SSet.HasFiniteColimits (animatedAlgebras k : SSet.{u + 1}).op := by
  have := animatedAlgebras.quasicategory k
  intro K hK p
  obtain ⟨h, y, hp, hh⟩ := InfinityCat.hasColimitsOfShape_op
    (FurtherTheory.AnimatedColimits.hasSmallLimits k) (fun n => Countable.toSmall (K.obj n)) p
  obtain ⟨c, hc, ha⟩ := SSet.exists_coconeCylinder_eq (p := p) h y hp hh.1
  exact ⟨c, InfinityCat.IsColimitCocone.sset (by rwa [hc, ha])⟩

/-- **Every map `B ⟶ B ⊕ M` over `B` has a pullback along the zero section.** -/
theorem exists_isPullbackSquare (M : (animatedModules k) _⦋0⦌) {d : (animatedAlgebras k) _⦋2⦌}
    (h : SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 0 d) =
      homOfVertex ((augmentation k).app _ M)) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z =
        SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 d) ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ z =
        homOfVertex ((zeroSection k).app _ M) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := animatedAlgebras.quasicategory k
  have w : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
      SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 d) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ homOfVertex ((zeroSection k).app _ M) := by
    rw [const_comp, const_comp, yonedaEquiv_symm_app_one, ← evalAt_app_eq_homOfVertex_app]
    have e := congrArg (fun φ => φ.app _ M) (augmentation_source k)
    have e' := congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h
    rw [yonedaEquiv_symm_app_zero, ← evalAt_app_eq_homOfVertex_app] at e'
    exact congrArg SSet.const
      ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) d).trans (e'.trans e))
  obtain ⟨z, hz, hp⟩ := exists_pullbackSquare_extension (hasFiniteColimits_op_animatedAlgebras k)
    (isPushout_squareCospan.desc _ _ w)
  exact ⟨z, (congrArg (cospanRight ≫ ·) hz).trans (isPushout_squareCospan.inl_desc _ _ w),
    (congrArg (cospanLower ≫ ·) hz).trans (isPushout_squareCospan.inr_desc _ _ w), hp⟩

end ComplementaryLemmas.DeformationTheory
