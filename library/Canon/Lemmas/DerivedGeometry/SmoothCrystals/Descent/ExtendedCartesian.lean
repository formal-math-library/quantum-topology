import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.CartesianPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.PointTuples

/-!
# Crystals of complexes supported in an open are Cartesian along restriction to its points

For a K-flat complex of D-modules supported in an affine open `W` and the universal map of a
classical point to the classical points in `W`, the family of modules of the complex at classical
points has a Cartesian edge: the crystal extended from `W` has Cartesian values along the tracks of
the reflection onto the points in `W`.

## Main results

* `DerivedGeometry.isCartesianEdge_moduleOneProj_of_val`;
* `DerivedGeometry.ReductionPoint.isCartesianEdge_crystalFamily`.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry InfinityCat SSet
open DerivedGeometry.SmoothCrystals (CrystalPoint)

noncomputable section

/-- An edge of single modules that is Cartesian in the family of modules is Cartesian over semifree
algebras. -/
theorem DerivedGeometry.isCartesianEdge_moduleOneProj_of_val {k : Type u} [CommRing k]
    {e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (moduleFamilyProj k) e.1) :
    SSet.IsCartesianEdge (moduleOneProj k) e := by
  have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he ⊢
  exact IsCoCartesianEdge.of_isPullback ((isPullback_moduleOneProj (k := k)).map opFunctor) he

namespace DerivedGeometry.ReductionPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (X : P.FullSubcategory)

/-- **Supported complexes are Cartesian along restriction to the points in the open.** -/
theorem isCartesianEdge_crystalFamily {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory)
    (hK : ∀ n, IsAffineOpen.IsSupported W (((forgetActionComplex X.obj).obj K.obj).X n))
    {z : ReductionPoint X.obj} {N : (landsIn W).FullSubcategory}
    {η : z ⟶ (landsIn W).ι.obj N} (hη : (landsIn W).ι.IsUniversalArrowTo η) :
    SSet.IsCartesianEdge (moduleFamilyProj k) ((crystalFamily X).app (op ⦋1⦌)
      (ComposableArrows.mk₁
        ((η, 𝟙 K) : ((z, K) : ReductionPoint X.obj × _) ⟶ ((landsIn W).ι.obj N, K)))) := by
  let g : ((z, K) : ReductionPoint X.obj × _) ⟶ ((landsIn W).ι.obj N, K) := (η, 𝟙 K)
  have : IsOpenImmersion ((crystalPoint X).map g).source.left :=
    isOpenImmersion_of_isUniversalArrowTo hW hη
  have ht : ((crystalPoint X).map g).tuple = 𝟙 ((DModuleTuple.single X).obj K) :=
    (DModuleTuple.single X).map_id K
  refine CrystalPoint.isCartesianEdge_affineFamily_crystalTuples (crystalPoint X) (crystalBase X)
    (crystalTuple_proj X) g ?_ (ha := rfl) ?_ hW (fun _ n => hK n) ?_
  · let p := Scheme.KFlatTuple.proj.{u} (P := P)
    have h : p.IsStronglyCocartesian (p.map (DModuleTuple.forget.map
        (𝟙 ((DModuleTuple.single X).obj K))))
        (DModuleTuple.forget.map (𝟙 ((DModuleTuple.single X).obj K))) := by
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    exact ht ▸ h
  · rw [ht]
    rfl
  · exact TopologicalSpace.Opens.ext
      (range_of_isUniversalArrowTo hW hη (reductionInclusion_lift z))

end DerivedGeometry.ReductionPoint

end
