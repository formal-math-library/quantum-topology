import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeResolution
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects

/-!
# The comonadic adjunction of a smooth local cover of the points

Pullback of D-modules to a smooth local cover of the points of a prestack in groupoids preserves
colimits, so with presentable sources it has a right adjoint, and the adjunction is comonadic:
every D-module is the limit, preserved by pullback, of cofree ones.  This is the form in which
the comparison of comonadic adjunctions consumes it.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Gaitsgory and Rozenblyum, *A study in
derived algebraic geometry*, I.3.1.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_comonadicAdjunction_dmodPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (z : Z.obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hG

/-- **Pullback of D-modules to a smooth local cover of the points is the left adjoint of a
comonadic adjunction.** -/
theorem exists_comonadicAdjunction_dmodPullback
    [hX₀ : Quasicategory (Prestack.QCoh X.deRham : SSet.{u + 1})]
    [hZ₀ : Quasicategory (Prestack.QCoh Z.deRham : SSet.{u + 1})]
    (hX : InfinityCat.IsPresentable.{u} (Prestack.QCoh X.deRham : SSet.{u + 1}))
    (hZ : HasSmallFillers.{u} (Prestack.QCoh Z.deRham : SSet.{u + 1})) :
    IsConservative (dmodPullback G) ∧
      ∃ g' : (⟨_, hZ₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩,
        Nonempty (Bicategory.Adjunction (a := (⟨_, hX₀⟩ : SSet.QCat.{u + 1})) (b := ⟨_, hZ₀⟩)
          (ObjectProperty.homMk (dmodPullback G)) g') ∧
        ∀ y : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌, ∃ (K : SSet.{u + 1})
          (c : K ⊗ Δ[1] ⟶ (Prestack.QCoh X.deRham : SSet.{u + 1}).op),
          IsColimitCocone c (opObjEquiv.symm y) ∧
          IsColimitCocone (c ≫ opFunctor.map (dmodPullback G))
            (opObjEquiv.symm ((dmodPullback G).app _ y)) ∧
          ∀ i : K _⦋0⦌, ∃ x, opObjEquiv ((ι₀ ≫ c).app _ i) = g'.hom.app _ x := by
  have hcons := isConservative_dmodPullback_of_reached G hG
  let f : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hZ₀⟩ := ObjectProperty.homMk (dmodPullback G)
  obtain ⟨g', ⟨adj⟩⟩ := exists_adjunction_of_overObjects f fun d =>
    exists_isStronglyFinal_overObjects hX hZ f.hom
      ((preservesSmallColimits_iff _).1
        (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap G))) d
  refine ⟨hcons, g', (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩, fun y => ?_⟩
  obtain ⟨K, c, hc, hcG, hx⟩ := InfinityCat.Adjunction.exists_limit_of_cofree adj hcons
    (hasPreservedTotalization_dmodPullback_of_reached G hG) y
  exact ⟨K, c, hc, hcG, fun i => (hx i).imp fun _ h => h.1⟩

end DerivedGeometry.ClassicalPrestack

end
