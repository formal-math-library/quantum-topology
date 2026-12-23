import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.InfinityCat.ElementsIdentification

/-!
# Uniqueness of underlying schemes

A map over algebras between the points of two schemes is that of one map of schemes.  An
identification of the points of a prestack on ordinary algebras with those of a scheme is a
trivial fibration, so two underlying schemes of a prestack are isomorphic compatibly with the
identifications, and maps of underlying schemes transport along these isomorphisms.

## Main results

* `DerivedGeometry.IsUnderlyingScheme.rlp_monomorphisms`: the trivial fibration.
* `DerivedGeometry.IsUnderlyingScheme.exists_hom_of_over`,
  `DerivedGeometry.IsUnderlyingScheme.hom_ext`: maps to the points of another scheme.
* `DerivedGeometry.IsUnderlyingScheme.exists_iso`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X : Prestack k}
  {X₀ X₁ : Over (Spec (CommRingCat.of k))}
  {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {e' : (classicalPoints X.obj).left ⟶ schemePointsNerve X₁}

/-- The map of points on ordinary algebras lies over algebras. -/
theorem classicalPointsMap_algebra {X Y : Over (animatedAlgebras k)} (φ : X ⟶ Y) :
    classicalPointsMap φ ≫ classicalPointsAlgebra Y = classicalPointsAlgebra X :=
  (Subcomplex.lift_ι_assoc _ (range_classicalPointsMap_le φ) _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_snd _ _)))

/-- The identification with the points of the underlying scheme is a trivial fibration. -/
theorem IsUnderlyingScheme.rlp_monomorphisms (he : IsUnderlyingScheme X.obj X₀ e) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e :=
  InfinityCat.trivialFibrations_of_isEquivalence
    (ClosedSupport.leftFibrations_classicalPointsAlgebra X) he.1 he.2

/-- A map over algebras from the points of a prestack to those of a scheme factors through the
underlying scheme by a map of schemes. -/
theorem IsUnderlyingScheme.exists_hom_of_over (he : IsUnderlyingScheme X.obj X₀ e)
    (he' : e' ≫ schemePointsProjection X₁ = classicalPointsAlgebra X.obj) :
    ∃ i : X₀ ⟶ X₁, e ≫ nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map i)) = e' := by
  obtain ⟨τ, hτ, -⟩ := InfinityCat.existsUnique_natTrans_of_isEquivalence
    (ClosedSupport.leftFibrations_classicalPointsAlgebra X) he.1 he.2 he'
  obtain ⟨i, hi⟩ := Scheme.exists_hom_schemePoints τ
  exact ⟨i, hi ▸ hτ⟩

/-- Maps out of an identification are equal if they agree after it. -/
theorem IsUnderlyingScheme.hom_ext (he : IsUnderlyingScheme X.obj X₀ e) {i j : X₀ ⟶ X₁}
    (h : e ≫ nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map i)) =
      e ≫ nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map j))) : i = j := by
  have hij := (InfinityCat.existsUnique_natTrans_of_isEquivalence
    (ClosedSupport.leftFibrations_classicalPointsAlgebra X) he.1 he.2
    ((Category.assoc _ _ _).trans he.1)).unique h rfl
  exact Scheme.schemePoints_hom_ext fun R t => ConcreteCategory.congr_hom
    (NatTrans.congr_app hij R) t

/-- **Underlying schemes are unique up to a unique compatible isomorphism.** -/
theorem IsUnderlyingScheme.exists_iso (he : IsUnderlyingScheme X.obj X₀ e)
    (he' : IsUnderlyingScheme X.obj X₁ e') :
    ∃ i : X₀ ≅ X₁, e ≫ nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map i.hom)) = e' := by
  obtain ⟨τ, hτ⟩ := InfinityCat.exists_natIso_of_isEquivalence
    (ClosedSupport.leftFibrations_classicalPointsAlgebra X) he.1 he.2 he'.1 he'.2
  obtain ⟨i, hi⟩ := Scheme.exists_iso_schemePoints τ
  exact ⟨i, hi ▸ hτ⟩

end DerivedGeometry

end
