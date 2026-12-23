import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

universe u

open CategoryTheory Limits Simplicial SSet SSet.HoOver

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.ProperSmooth

/-- If `p_!` and `p^*` preserve the weak equivalences over the bases, `HasDerivedPushPull P p`:
the total derived functors exist (pointwise) and are induced by `p_!`, `p^*`. -/
theorem hasDerivedPushPull_of_inverts (P : MorphismProperty SSet.{u}) {A B : SSet.{u}}
    (p : A ⟶ B)
    (h₁ : (weakEquivalencesOver P A).IsInvertedBy (Over.map p ⋙ (weakEquivalencesOver P B).Q))
    (h₂ : (weakEquivalencesOver P B).IsInvertedBy
      (Over.pullback p ⋙ (weakEquivalencesOver P A).Q)) :
    HasDerivedPushPull P p := by
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ h₁
  have := Functor.hasPointwiseRightDerivedFunctor_of_inverts _ h₂
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (lowerShriek P p)
    (Functor.totalLeftDerivedCounit _ _ _) h₁
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (upperStar P p)
    (Functor.totalRightDerivedUnit _ _ _) h₂
  refine ⟨(Functor.isLeftDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance,
    (Functor.isRightDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance⟩
  · exact fun _ _ f hf ↦ have := h₁ f hf; Functor.map_isIso (upperStar P p) _
  · exact fun _ _ f hf ↦ have := h₂ f hf; Functor.map_isIso (lowerShriek P p) _

/-- The derived push–pull adjunction along an identity `𝟙 A` exists for every class `P`:
`(𝟙 A)_! ≅ 𝟭` and `(𝟙 A)^* ≅ 𝟭`, so both invert the weak equivalences over `A`. -/
theorem hasDerivedPushPull_id (P : MorphismProperty SSet.{u}) (A : SSet.{u}) :
    HasDerivedPushPull P (𝟙 A) := by
  let Q := (weakEquivalencesOver P A).Q
  refine hasDerivedPushPull_of_inverts P (𝟙 A) ?_ ?_
  · exact (MorphismProperty.IsInvertedBy.iff_of_iso _
      (Functor.isoWhiskerRight (Over.mapId A) Q ≪≫ Functor.leftUnitor Q)).2
        (Localization.inverts Q (weakEquivalencesOver P A))
  · exact (MorphismProperty.IsInvertedBy.iff_of_iso _
      (Functor.isoWhiskerRight Over.pullbackId Q ≪≫ Functor.leftUnitor Q)).2
        (Localization.inverts Q (weakEquivalencesOver P A))

/-- `RFib(Δ¹)`, the homotopy category of the contravariant structure over `Δ¹` (test objects the
right fibrations over `Δ¹`), with `p = 𝟙 Δ¹`: the derived adjunction `Lp_! ⊣ Rp^*` of
Cisinski 4.4.8 exists, both functors being induced by the identity of `sSet/Δ¹`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 2.1.4.10; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Corollary 4.2.4; Nguyen,
Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Definition 2.38, `p = 1_A`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_rightFibrations_id_stdSimplex_one :
    HasDerivedPushPull (rightFibrations : MorphismProperty SSet.{0}) (𝟙 Δ[1]) :=
  hasDerivedPushPull_id _ _

end HT.Witnesses.AlgebraicTopology.Quasicategory.ProperSmooth
