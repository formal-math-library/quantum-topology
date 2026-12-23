import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferPresentation

/-!
# `g_* ⊣ g^!` with invertible unit along a closed immersion

The transfer bimodule of a closed immersion of smooth varieties is flat, its tensor products are
killed by the equations and near every point it is in the situation of Kashiwara's unit. So any
right adjoint of the direct image on holonomic complexes has invertible unit, and the comparison
of the right derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` with `g^!` is all that is left of the
adjunction.

## Main results

* `HolonomicPreservation.exists_holPush_adjunction_of_comparison`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands.ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (g : X ⟶ Y)
  [IsClosedImmersion (toSchemeHom g)]

/-- **`g_* ⊣ g^!` with invertible unit**, from the comparison of `g^!` with the right derived
functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)`. -/
theorem exists_holPush_adjunction_of_comparison
    [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y.obj))).IsLeftAdjoint]
    (hR : Nonempty ((holonomicComplexes Y.obj).ι ⋙
        DerivedCategory.kInjectiveDerived (transferBimoduleLeft g.hom).embeddingRestriction ≅
      (holonomicComplexes Y.obj).ι ⋙ shriekPullback g.hom)) :
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit :=
  have : IsClosedImmersion g.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom g))
  P.exists_holPush_adjunction g (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom)
    (isKashiwaraNear_transferBimoduleLeft g.hom)
    (isAnnihilated_sheafTensor_transferBimoduleLeft g.hom) hR

end ClassicalLanglands.ProperComparison.HolonomicPreservation

end
