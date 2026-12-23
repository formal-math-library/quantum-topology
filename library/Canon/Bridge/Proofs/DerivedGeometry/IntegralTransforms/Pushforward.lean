import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactSheaves

/-!
# Pushforward of sheaves along a map of perfect stacks, over any commutative ring

When the tensor product of modules over each simplicial algebra preserves small colimits in each
variable, sheaves on a perfect stack are presentably symmetric monoidal, and pullback along a map
of perfect stacks has a right adjoint; every right adjoint preserves small colimits and satisfies
the projection formula (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.preservesColimitsInEachVariable_qc`,
  `DerivedGeometry.Prestack.isPresentablySymmetricMonoidal_qc`.
* `DerivedGeometry.Prestack.exists_qcPushforward`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))

include hq hmod in
/-- **The tensor product of sheaves preserves small colimits in each variable.** -/
theorem isCompatibleWithColimitsOfShape_qcProj (Y : Prestack k) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (qcProj Y) := by
  obtain ⟨hS, hc, hdet⟩ := qc_stable_cocomplete hq Y
  have := hS.quasicategory
  exact isCompatibleWithColimitsOfShape_of_detects (isSymmetricMonoidal_qcProj hq Y)
    (fun y => hq.2 _) (isSymMonFunctor_qcEvaluation hq Y)
    (hasColimitsOfShape_of_isCocomplete hc hK) (fun y => hmod _ K hK) (hdet K hK)

include hq hmod in
/-- **Tensor products of sheaves preserve small colimits in each variable.** -/
theorem preservesColimitsInEachVariable_qc (V : Prestack k) (T) :
    (qcMonoidal hq V).IsTensorProduct T → PreservesColimitsInEachVariable.{u} T := by
  obtain ⟨hst, hco, -⟩ := qc_stable_cocomplete hq V
  have : Quasicategory (underlying (qcMonoidal hq V).proj : SSet.{u + 1}) := hst.quasicategory
  exact fun hT => (qcMonoidal hq V).preservesColimitsInEachVariable_of_compatible hco
    (fun K hK => isCompatibleWithColimitsOfShape_qcProj hq hmod V K hK) hT

include hq hmod in
/-- Sheaves with compactly generated underlying infinity-category are presentably symmetric
monoidal. -/
theorem isPresentablySymmetricMonoidal_qc {Y : Prestack k}
    (hY : InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1})) :
    (qcMonoidal hq Y).IsPresentablySymmetricMonoidal.{u} := by
  have : Quasicategory (underlying (qcMonoidal hq Y).proj : SSet.{u + 1}) := hY.1
  exact (qcMonoidal hq Y).isPresentablySymmetricMonoidal_of_compatible hY.isPresentable
    fun K hK => isCompatibleWithColimitsOfShape_qcProj hq hmod Y K hK

variable {X Y : Prestack k} (f : X ⟶ Y)

include hq in
/-- Pullback along a map of perfect stacks has a right adjoint. -/
theorem exists_adjunction_qcPullback (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    ∃ G, Nonempty (InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G) := by
  exact hY.compact.1.exists_adjunction hX.compact.1 _
    (preservesSmallColimits_qcPullback_of_commRing f)

variable {G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
  (adj : InfinityCat.Adjunction
    (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G)

include adj in
/-- A right adjoint of pullback along a map of perfect stacks preserves small colimits. -/
theorem preservesSmallColimits_of_qcAdjunction (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    SSet.PreservesSmallColimits.{u} G.hom := by
  exact Operators.preservesSmallColimits_of_adjunction_of_perfect
    (isSymmetricMonoidalFunctor_qcPullback hq f) hY.compact.1 hY.compact.2 hX.compact.1
    (fun x => (hX.compact.2 x).2)
    (qc_stable_cocomplete hq Y).1 (qc_stable_cocomplete hq X).1 adj

include hmod in
/-- Pullback along a map of perfect stacks satisfies the projection formula. -/
theorem satisfiesProjectionFormula_qcPullback (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    SatisfiesProjectionFormula (C := qcMonoidal hq Y) (D := qcMonoidal hq X)
      (isSymmetricMonoidalFunctor_qcPullback hq f) adj := by
  exact Operators.satisfiesProjectionFormula_of_perfect _ hY.compact.1 hY.compact.2 hX.compact.1
    (fun x => (hX.compact.2 x).2) (qc_stable_cocomplete hq Y).1 (qc_stable_cocomplete hq X).1 adj
    (isPresentablySymmetricMonoidal_qc hq hmod hY.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hX.compact.1)

omit adj in
include hmod in
/-- **Pushforward along a map of perfect stacks**: pullback has a right adjoint, and every right
adjoint preserves small colimits and satisfies the projection formula. -/
theorem exists_qcPushforward (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    ∃ (G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y))
      (adj : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula (C := qcMonoidal hq Y) (D := qcMonoidal hq X)
          (isSymmetricMonoidalFunctor_qcPullback hq f) adj := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_qcPullback hq f hX hY
  exact ⟨G, adj, preservesSmallColimits_of_qcAdjunction hq f adj hX hY,
    satisfiesProjectionFormula_qcPullback hq hmod f adj hX hY⟩

end DerivedGeometry.Prestack
