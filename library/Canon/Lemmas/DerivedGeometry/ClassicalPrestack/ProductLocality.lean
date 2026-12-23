import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Stackification commutes with the product with a prestack on ordinary algebras

Let `Z` be the derived stack of a prestack `P` on ordinary algebras.  Then the products of `P` and
of `Z` with another prestack on ordinary algebras have the same maps to derived stacks.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_prodLift`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.mappingFibration
  InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [Algebra ℚ k] {P : ClassicalPrestack k} {Z : Prestack k}

/-- **Stackification commutes with the product with a prestack on ordinary algebras**: if `Z` is the
derived stack of `P`, then `P × V` and `Z × V` have the same maps to derived stacks. -/
theorem isLocalAlong_prodLift {β : P.toPrestack ⟶ Z} (hβ : IsUniversalMapTo IsDerivedStack β.hom)
    (V : ClassicalPrestack k) {U : Over (animatedAlgebras k : SSet.{u + 1})}
    (hU : IsDerivedStack U) :
    IsLocalAlong (Prestack.prod.lift (toPrestackMap (fiberProductFst P.toFinal V.toFinal) ≫ β)
      (toPrestackMap (fiberProductSnd P.toFinal V.toFinal))).hom U := by
  have := animatedAlgebras.quasicategory k
  have hE := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let κ := Prestack.prod.lift (toPrestackMap (fiberProductFst P.toFinal V.toFinal) ≫ β)
    (toPrestackMap (fiberProductSnd P.toFinal V.toFinal))
  let D := V.toPrestack.obj
  have hD : leftFibrations D.hom := V.toPrestack.property
  let η : P.animatedPoints ⟶ Z.obj := P.toPrestackUnit ≫ β.hom
  have hη : IsUniversalMapTo IsDerivedStack η := ⟨hβ.1, hβ.2.1, fun W hW hW' =>
    (P.isLocalAlong_toPrestackUnit hW).comp (hβ.2.2 W hW hW')⟩
  have sq := LanglandsTheory.isPullback_pointsMap_prod P V
  -- the pairs of points in the extension of the second factor
  obtain ⟨φ, hφ₁, hφ₂⟩ := (IsPullback.of_hasPullback P.animatedPoints.hom D.hom).exists_lift
    (pointsMap (fiberProductFst P.toFinal V.toFinal))
    (pointsMap (fiberProductSnd P.toFinal V.toFinal) ≫ V.toPrestackUnit.left)
    ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k)
      sq.w)).trans (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·)
        (Over.w V.toPrestackUnit).symm).trans (Category.assoc _ _ _).symm))
  have h₁ := P.isLocalOver_pairs_extension sq.flip hD V.toPrestackUnit
    (fun W hW => V.isLocalAlong_toPrestackUnit hW) φ hφ₁ hφ₂ hU.1
  have h₂ : IsLocalOver U (pairsMap η.left (Over.w η) D.hom)
      (pullback.snd Z.obj.hom D.hom ≫ D.hom) :=
    (IsLocalOver.iff_of_eq (pairsMap_hom η.left (Over.w η) D.hom)).2
      (P.isLocalAlong_pairsMap_of_isUniversalMapTo hE
        (fun _ => inferInstance) η hη hU.1
        (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence hE hY hU) hD V.toPrestackUnit
        (fun W hW => V.isLocalAlong_toPrestackUnit hW) fun d =>
          ⟨nerveEquiv (V.pointsProjection.app _ d),
            congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
              (Equiv.symm_apply_apply _ _).symm⟩)
  rw [← pairsMap_hom η.left (Over.w η) D.hom] at h₁
  have h := h₁.comp h₂
  have hf : φ ≫ pairsMap η.left (Over.w η) D.hom = ((P.prod V).toPrestackUnit ≫ κ.hom).left := by
    have n₁ := congrArg CommaMorphism.left
      (toPrestackUnit_naturality (fiberProductFst P.toFinal V.toFinal))
    have n₂ := congrArg CommaMorphism.left
      (toPrestackUnit_naturality (fiberProductSnd P.toFinal V.toFinal))
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.left) hφ₁).trans ?_)
      refine Eq.trans ?_ ((congrArg ((P.prod V).toPrestackUnit.left ≫ ·)
        (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.hom.left) n₁.symm).trans
        (Category.assoc _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine hφ₂.trans (Eq.trans ?_ ((congrArg ((P.prod V).toPrestackUnit.left ≫ ·)
        (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))
      exact n₂.symm
  have e : (φ ≫ pairsMap η.left (Over.w η) D.hom) ≫ pullback.snd Z.obj.hom D.hom ≫ D.hom =
      (P.prod V).animatedPoints.hom := by
    rw [hf]
    exact Over.w ((P.prod V).toPrestackUnit ≫ κ.hom)
  have h' := (IsLocalOver.iff_of_eq e).1 h
  have h'' : IsLocalAlong ((P.prod V).toPrestackUnit ≫ κ.hom) U := by
    have : (P.prod V).toPrestackUnit ≫ κ.hom = Over.homMk _ e := Over.OverMorphism.ext hf.symm
    rw [this]
    exact h'
  exact IsLocalAlong.of_comp_left ((P.prod V).isLocalAlong_toPrestackUnit hU.1) h''

end DerivedGeometry.ClassicalPrestack

end
