import Canon.AlgebraicGeometry.Perverse.SingularSupport.Sanity
import Canon.AlgebraicGeometry.Perverse.SingularSupport.SheafFamily
import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PointLift
import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PointSieves
import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PowerHomotopy
import Canon.Lemmas.ComplementaryLemmas.SheafFamily.Evaluation
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal

/-!
# Sums of skyscraper sheaves as a family of infinity-categories

Over an algebraically closed field the theory of sums of skyscraper sheaves comes from a family of
infinity-categories.  Its members are the families of complexes of rational vector spaces that are
indexed by the rational points.

For every theory the sheaves on a stack with a last affine chart are those on the chart.

## Main definitions

* `ComplementaryLemmas.PointFamilies.skyscraperFamily`
* `ComplementaryLemmas.PointFamilies.fibreIsoPower`: the members of the family.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory Opposite Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat FurtherTheory.DerivedInfinityCategory SingularSupportSanity

namespace ComplementaryLemmas.PointFamilies

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k]

/-- The point, as an affine scheme over the field. -/
def basePoint : AffineOver k :=
  ⟨𝟙_ (Over (Spec (.of k))), inferInstanceAs (IsAffine (Spec _))⟩

/-- The infinity-category of complexes of rational vector spaces. -/
abbrev vectorComplexes : SSet.{u + 1} :=
  derivedInfinityCategory (ModuleCat.{u} ℚ)

/-- The complexes of rational vector spaces form a stable infinity-category. -/
theorem isStableCategory_vectorComplexes : IsStableCategory vectorComplexes.{u} :=
  isStableCategory_derivedInfinityCategory _

/-- They have small colimits. -/
theorem isCocomplete_vectorComplexes : SSet.IsCocomplete.{u} vectorComplexes.{u} :=
  isCocomplete_derivedInfinityCategory _

/-- The rational points of an affine scheme carry complexes of rational vector spaces. -/
abbrev pointProj : pointFamily vectorComplexes.{u} (op (basePoint k)) ⟶ nerve (AffineOver k)ᵒᵖ :=
  pointFamily.proj _ _

variable {k} (S : AffineOver k)

/-- The complexes over an affine scheme are the families indexed by its rational points. -/
def fibreIsoPower :
    familyMember (pointProj k) S ≅ power vectorComplexes.{u} (RationalPoint S.obj) :=
  (pointFamily.fibreIso _ (op S)).symm ≪≫
    { hom := power.restrict fun x => (ObjectProperty.homMk x).op
      inv := power.restrict fun x => x.unop.hom
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- They form a stable infinity-category. -/
theorem isStableCategory_familyAt : IsStableCategory (familyMember (pointProj k) S) :=
  isStableCategory_of_iso (fibreIsoPower S).symm
    (power.isStableCategory isStableCategory_vectorComplexes)

/-- The homotopy category is that of the sums of skyscraper sheaves. -/
theorem exists_homotopyCategory : ∃ E : SatakeTheory.StableHomotopy (isStableCategory_familyAt S) ≌
    (skyscraperTheory k).Shv S.obj, ∃ _ : E.functor.CommShift ℤ, E.functor.IsTriangulated :=
  have := isStableCategory_vectorComplexes.{u}.quasicategory
  have := (isStableCategory_familyAt S).quasicategory
  power.exists_homotopyCategory _ (isEquivalence_of_isIso (fibreIsoPower S).hom)

variable (k) in
/-- **Sums of skyscraper sheaves** as a family of infinity-categories. -/
instance skyscraperFamily [IsAlgClosed k] : SheafFamily (skyscraperTheory k) :=
  have := isStableCategory_vectorComplexes.{u}.quasicategory
  have hD := isCocomplete_vectorComplexes.{u}
  { total := pointFamily _ _
    proj := pointProj k
    isCoCartesianFibration := pointFamily.isCoCartesianFibration_proj _ _
    isStable := isStableCategory_familyAt
    hasSmallColimits S := by
      have := (isStableCategory_familyAt S).quasicategory
      exact (isEquivalence_of_isIso (fibreIsoPower S).inv).hasSmallColimits_iff.1
        (power.hasSmallColimits hD)
    homotopyCategory S := (exists_homotopyCategory S).choose
    isTriangulated S := (exists_homotopyCategory S).choose_spec
    pullback f := pointFamily.exists_associatedFunctor f.op hD
    descent {S} R hR := by
      have := HomInitial.quasicategory_point.{u + 1}
      have : InnerFibration (pointProj k) := (pointFamily.isCoCartesianFibration_proj _ _).1
      refine (pointFamily.isEquivalence_restrict_sieve (D := vectorComplexes) R fun x => ?_).comp
        (isEquivalence_homOfLE_of_eq (by rw [whiskerRight_fst_assoc]; rfl) _)
      obtain ⟨T, f, hf, _, hx⟩ := hR (RationalPoint.image x.hom)
      obtain ⟨t, ht⟩ := RationalPoint.exists_lift f.hom x.hom hx
      have hx' : ObjectProperty.homMk t ≫ f = x := ObjectProperty.hom_ext _ ht
      exact hx' ▸ R.downward_closed hf _ }

end ComplementaryLemmas.PointFamilies

/-- If all affine charts of a stack map uniquely to one of them, then the sheaves on the stack are
the sheaves of the theory on that chart. -/
theorem ComplementaryLemmas.nonempty_stackSheaves_equivalence {k : Type u} [Field k]
    (P : MicrolocalSheafTheory.{w, v, u} k) [E : SheafFamily P] {𝒳 : ArtinStack (Spec (.of k))}
    {T : AffineChart 𝒳} (hT : Limits.IsTerminal T) :
    Nonempty (SatakeTheory.StableHomotopy (isStableCategory_stackSheaves P 𝒳) ≌
      P.Shv T.scheme.obj) :=
  let F := SatakeTheory.StableHomotopy.map (isStableCategory_stackSheaves P 𝒳) (E.isStable T.scheme)
    (familyLimit.eval E.proj (AffineChart.toAffine 𝒳) T)
  have : F.IsEquivalence := SatakeTheory.StableHomotopy.isEquivalence_map
    (familyLimit.isEquivalence_eval _ E.isCoCartesianFibration hT)
  ⟨F.asEquivalence.trans (E.homotopyCategory T.scheme)⟩

end
