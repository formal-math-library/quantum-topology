import Canon.DerivedGeometry.IntegralTransforms.Proofs.Centre
import Canon.DerivedGeometry.SimplicialPerfectStack.Proofs.Examples
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreUniqueness
import Canon.Lemmas.InfinityCat.Operators.TensorIso

/-!
# The centre of the modules over a ring

Sheaves on `Spec k` are the modules over `k`.  They are an algebra over themselves, and for a
nonzero ring neither this algebra nor its centre is a point.  The proofs rest on the theorems for
perfect stacks, so this file is kept apart from the tests.

## Main results

* `FurtherTheory.CommEnvelopingAlgebraExamples.not_subsingleton_modules`
* `FurtherTheory.CommEnvelopingAlgebraExamples.not_subsingleton_hochschildCentre_modules`
-/

namespace FurtherTheory.CommEnvelopingAlgebraExamples

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- On a prestack with a point over a nonzero ring the kernels of the zero sheaf and of the
structure sheaf are not isomorphic. -/
theorem exists_not_iso [Nontrivial k] (W : Prestack k)
    (y : (simplicialPointsOf W : SSet.{u + 1}) _⦋0⦌)
    (hy : (simplicialPointsOf.algebra W).app _ y = nerveEquiv.symm (point.groundRing k)) :
    ∃ a b : (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) _⦋0⦌,
      ¬ Nonempty (hoObj b ≅ hoObj a) := by
  have hk : ∀ S : (QC W : SSet.{u + 1}) _⦋0⦌,
      ∃ a : (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) _⦋0⦌,
        (Limits.pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ a.1 = S.1 := fun S => by
    obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (qcProj W)
      (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌) S.1 (NDelta.corolla 1)
      (((vertex_mem_fibre_iff _ _ _).1 S.2).trans (NDelta.cut_corolla 1).symm)
    exact ⟨⟨a, (vertex_mem_fibre_iff _ _ _).2 ha₂⟩, ha₁⟩
  obtain ⟨a, ha⟩ := hk (SimplicialModuleTuple.freeSheaf PUnit.{u + 1} W)
  obtain ⟨b, hb⟩ := hk (SimplicialModuleTuple.freeSheaf PEmpty.{u + 1} W)
  refine ⟨a, b, fun ⟨i⟩ => ?_⟩
  have hW := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) W
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcProj W, hW⟩
  let π : (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) ⟶
      (QC W : SSet.{u + 1}) :=
    Subcomplex.lift ((deltaUnderlying 1 _).ι ≫ Limits.pullback.fst _ _) (range_le_fibre _ _ _ (by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
      erw [fibre_ι_comp, const_comp, NDelta.cut_corolla]))
  obtain ⟨g, hg⟩ := Operators.exists_isInvertibleEdge_of_iso (C := C) (x := π.app _ b)
    (y := π.app _ a) ((hoFunctor.map π).toFunctor.mapIso i)
  have hO : IsUnitVertex (qcProj W) (π.app _ a).1 :=
    (show (π.app _ a).1 = _ from ha) ▸ SimplicialModuleTuple.isUnitVertex_freeSheaves W
  refine SimplicialModuleTuple.not_isUnitVertex_zeroSheaf y hy rfl ?_
  exact (show (π.app _ b).1 = _ from hb) ▸
    IsUnitVertex.of_isInvertibleEdge hW.isCoCartesianFibration.1 hO hg

variable (k)

/-- Over a nonzero ring this algebra is not the zero algebra: it keeps the unit and zero apart. -/
theorem not_subsingleton_modules [Nontrivial k] :
    ¬ Subsingleton
      ((deltaUnderlying 1 (associativeMonoidal (qcProj (point k))) : SSet.{u + 1}) _⦋0⦌) := by
  intro h
  obtain ⟨y, hy, -⟩ := point.exists_evaluation_trivialFibration_at k
  obtain ⟨a, b, hab⟩ := exists_not_iso (point k) y hy
  exact hab ⟨eqToIso (congrArg hoObj (h.elim b a))⟩

/-- The centre of the modules over a nonzero ring is no point: it is equivalent to the sheaves on
the loops of `Spec k`, where the unit is not zero. -/
theorem not_subsingleton_hochschildCentre_modules [Nontrivial k] :
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌) (b : _) (H : _),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
        IsAlgebraOver B H (qcProj (point k)) (b ≫ qcPullback (toPoint (point k))) ∧
        ∀ {T M Z : SSet.{u + 1}} {p : T ⟶ NDelta.{u + 1} 1} {r : M ⟶ T} {F : Z ⟶ (ihom M).obj M},
          IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B)
            (underlyingAssociative _ H) p r F → ¬ Subsingleton (Z _⦋0⦌) := by
  have hX : IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
    ⟨point.isDerivedStack k, DerivedGeometry.FurtherTheory.isPerfectQC_point k⟩
  obtain ⟨B, b, H, _, _, hb, hH, -, -, h₀⟩ := qc_centre_eq_loops_proved hX
  refine ⟨B, b, H, hb, hH, fun h hs => ?_⟩
  obtain ⟨z, hz⟩ := h₀.through.exists_isEquivalence h.through
  obtain ⟨v, hv, -⟩ := point.exists_evaluation_trivialFibration_at k
  let s : point k ⟶ loopStack (point k) := fibreProduct.lift (𝟙 _) (𝟙 _) rfl
  obtain ⟨a, b, hab⟩ := exists_not_iso (loopStack (point k)) ((simplicialPointsMap s).app _ v) (by
    rw [← hv, ← NatTrans.comp_app_apply, simplicialPointsMap_algebra])
  have := InfinityCat.isEquivalence_hoFunctor_map hz
  exact hab ⟨(hoFunctor.map z).toFunctor.preimageIso
    (eqToIso (congrArg hoObj (hs.elim (z.app _ b) (z.app _ a))))⟩

end FurtherTheory.CommEnvelopingAlgebraExamples
