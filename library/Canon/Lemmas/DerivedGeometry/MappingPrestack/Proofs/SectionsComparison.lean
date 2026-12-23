import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.ComapEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.GroundMapsAffineLine
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SheafFamily
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# From maps out of the ground ring into global sections to maps into the affine line

The universal edge of the global sections `s` from their pullback to a unit composes to an edge
to the structure sheaf.  Transport along its values carries a map from `k` to the value of `s` at
an algebra and a dg point over that algebra to a map from `k` to the algebra of the point, that is
to a point of the affine line.  So the maps from `k` to the values of `s` map, over dg algebras,
to the maps from `Z` to the affine line.

Route: gaitsgory-rozenblyum-vol1 p.181, with left fibrations in place of functors to spaces.

## Main results

* `DerivedGeometry.Prestack.exists_edge_to_structureSheaf`
* `DerivedGeometry.Prestack.exists_sectionsComparison`
* `DerivedGeometry.Prestack.exists_isEquivalenceOver_of_sectionsComparison`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits SSet InfinityCat
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- The universal edge from the pullback of the global sections to a unit composes to an edge to
the structure sheaf with an invertible one. -/
theorem exists_edge_to_structureSheaf (f : Z ⟶ point k)
    {O : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsUnitVertex (qcohProj Z) O.1) (hs : IsRightAdjointValueAt (underlyingPullback f) O s) :
    ∃ (δ : Edge ((underlyingPullback f).app _ s) O) (i : Edge O (structureSheaf Z))
      (w : Edge ((underlyingPullback f).app _ s) (structureSheaf Z)),
      SSet.IsHomTerminal _ (SSet.yonedaEquiv (overObjects.pointOfEdge δ)) ∧
        IsInvertibleEdge i ∧ Nonempty (Edge.CompStruct δ i w) := by
  have := quasicategory_dgAlgebra k
  have hP := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  have := hP.isCoCartesianFibration.1
  have : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_fibre (qcohProj Z) _
  obtain ⟨v, hv, rfl⟩ := hs
  obtain ⟨a, δ, ha, -, hδv⟩ := overObjects.exists_pointOfEdge_eq v
  subst ha
  obtain ⟨j⟩ := hO.nonempty_iso hP (isUnitVertex_structureSheaf Z)
  obtain ⟨i, hi⟩ := exists_isInvertibleEdge_of_iso j
  obtain ⟨w, hw⟩ := exists_compStruct δ i
  exact ⟨δ, i, w, hδv.symm ▸ hv, hi, hw⟩

/-- **Maps from the ground ring to the global sections give maps into the affine line**: a point
over an algebra goes to the composite with the values of the edge `w`, transported in the left
fibration of maps from the ground ring. -/
theorem exists_sectionsComparison (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : Z ⟶ point k)
    {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (w : Edge ((underlyingPullback f).app _ s) (structureSheaf Z)) :
    ∃ (L : Limits.pullback (groundMapsTo (valuesOnPoint s)).hom
          ((Over.pullback (toAnimated k)).obj Z.obj).hom ⊗ Δ[1] ⟶
          InfinityCat.altSlice (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k))
      (hL : (SSet.ι₁ ≫ L) ≫ InfinityCat.altSlice.forget _ =
        ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) ≫
          unitObjectsSection k)
      (u : (groundMapsTo (unitObjectsSection k)).left ⟶ ((Over.pullback (toAnimated k)).obj
        (Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj).left)
      (e : groundMapsTo (valuesOnPoint s) ⟶
        mappingFibration ((Over.pullback (toAnimated k)).obj Z.obj)
          ((Over.pullback (toAnimated k)).obj
            (Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj)),
      SSet.ι₀ ≫ L = pullback.fst _ _ ≫ pullback.fst _ _ ∧
      L ≫ InfinityCat.altSlice.forget _ =
        ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ▷ Δ[1]) ≫ edgeValues w ∧
      InfinityCat.IsEquivalenceOver (groundMapsTo (unitObjectsSection k)).hom
        ((Over.pullback (toAnimated k)).obj
          (Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj).hom u ∧
      (mappingFibration.uncurry e).left = pullback.lift (SSet.ι₁ ≫ L)
        ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) hL ≫
          u := by
  let T := groundMapsTo (valuesOnPoint s)
  let N := (Over.pullback (toAnimated k)).obj Z.obj
  let π : Limits.pullback T.hom N.hom ⟶ (dgPoints Z : SSet.{u + 1}) :=
    pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv
  have hπ : π ≫ dgPoints.algebra Z = pullback.snd T.hom N.hom ≫ N.hom :=
    (Category.assoc _ _ _).trans
      (congrArg (pullback.snd T.hom N.hom ≫ ·) (isPullback_dgPoints Z).isoPullback_inv_snd)
  have hv : (pullback.fst T.hom N.hom ≫ pullback.fst _ _) ≫ InfinityCat.altSlice.forget _ =
      SSet.ι₀ ≫ (π ▷ Δ[1]) ≫ edgeValues w := by
    rw [SSet.ι₀_comp_assoc, ι₀_edgeValues, sheafValues_underlyingPullback, ← Category.assoc π,
      hπ, ← pullback.condition, Category.assoc (pullback.fst T.hom N.hom) T.hom]
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (pullback.fst T.hom N.hom ≫ ·) pullback.condition
  have := quasicategory_moduleObjects (k := k)
  obtain ⟨L, hL, hL₀⟩ := SSet.leftFibrations.exists_homotopy_lift₀
    (InfinityCat.altSlice.leftFibrations_forget
      (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)) _ _ hv
  have hL₁ : (SSet.ι₁ ≫ L) ≫ InfinityCat.altSlice.forget _ =
      (π ≫ dgPoints.algebra Z) ≫ unitObjectsSection k := by
    rw [Category.assoc, hL, SSet.ι₁_comp_assoc, ι₁_edgeValues, sheafValues_structureSheaf]
    exact (Category.assoc _ _ _).symm
  obtain ⟨u, hu⟩ := exists_isEquivalenceOver_unitGroundMaps_line hT
  let φ : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ (Over.pullback (toAnimated k)).obj
      (Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj :=
    Over.homMk (pullback.lift (SSet.ι₁ ≫ L) (π ≫ dgPoints.algebra Z) hL₁ ≫ u)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu.1).trans
        ((pullback.lift_snd _ _ _).trans hπ)))
  obtain ⟨e, he⟩ :=
    mappingFibration.exists_uncurry_eq (leftFibrations_mapsFromGround (valuesOnPoint s)) φ
  exact ⟨L, hL₁, u, e, hL₀, hL, hu, congrArg CommaMorphism.left he⟩

/-- A comparison that is an equivalence over dg algebras gives the equivalence of the maps into
the affine line with the maps into global sections: as dg algebras model animated algebras, the
maps of prestacks may be read over dg algebras. -/
theorem exists_isEquivalenceOver_of_sectionsComparison
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} {W : Prestack k}
    {e : groundMapsTo (valuesOnPoint s) ⟶
      mappingFibration ((Over.pullback (toAnimated k)).obj Z.obj)
        ((Over.pullback (toAnimated k)).obj W.obj)}
    (he : InfinityCat.IsEquivalenceOver (groundMapsTo (valuesOnPoint s)).hom
      (mappingFibration ((Over.pullback (toAnimated k)).obj Z.obj)
        ((Over.pullback (toAnimated k)).obj W.obj)).hom e.left) :
    ∃ e', InfinityCat.IsEquivalenceOver
      ((Over.pullback (toAnimated k)).obj (mappingFibration Z.obj W.obj)).hom
      (groundMapsTo (valuesOnPoint s)).hom e' := by
  have := quasicategory_dgAlgebra k
  have hTl := leftFibrations_mapsFromGround (valuesOnPoint s)
  have hMl : SSet.leftFibrations (mappingFibration ((Over.pullback (toAnimated k)).obj Z.obj)
      ((Over.pullback (toAnimated k)).obj W.obj)).hom :=
    mappingFibration.leftFibrations_hom
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ _) W.2)
  obtain ⟨g, hg⟩ := he.exists_symm hTl hMl
  have := animatedAlgebras.quasicategory k
  have hc := mappingFibration.isEquivalenceOver_comap hT Z.2 W.2
    (N₁ := (Over.pullback (toAnimated k)).obj Z.obj)
    (g := Over.homMk (pullback.fst _ _) pullback.condition)
    (mappingFibration.isPullback_left (toAnimated k) Z.obj)
  exact ⟨_, hc.trans_of_leftFibrations
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) (mappingFibration.leftFibrations_hom W.2)) hTl hg⟩

end DerivedGeometry.Prestack

end
