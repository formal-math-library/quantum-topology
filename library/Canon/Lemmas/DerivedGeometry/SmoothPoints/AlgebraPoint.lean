import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SmoothPoints.MapPoint
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Smooth points of an affine

Over a `ℚ`-algebra the affine `Spec S` of the point of `Spec R` given by a map of dg algebras
`φ : R ⟶ S` is smooth over `Spec R` exactly when `φ` is flat and smooth on `H₀`.

## Main results

* `DerivedGeometry.Prestack.Spec.algebraPoint_mem_smoothPoints_iff`: smooth points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

/-- The map from an initial point to a smooth point is smooth. -/
theorem Prestack.IsSmoothPoint.isSmooth_of_isStronglyInitial {k : Type u} [CommRing k]
    {Y : Prestack k} {s y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) (hs : IsStronglyInitial s)
    (e : SSet.Edge s y) : animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
  obtain ⟨v, ε, hv, hε⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq hy (π := 𝟙 Y.points)
    (MorphismProperty.id_mem leftHornInclusions.rlp _) hs
  have hv' : IsStronglyInitial ((Limits.pullback.snd (𝟙 Y.points) τ).app _ v) :=
    (isStronglyInitial_app_iff_of_isIso (Limits.pullback.snd (𝟙 Y.points) τ) v).2 hv
  obtain ⟨j⟩ := hv'.nonempty_edge (sliceIdentity y)
  have hj := hv'.isInvertibleEdge (HomInitial.isStronglyInitial_identity y) j
  have hvy : τ.app _ ((Limits.pullback.snd (𝟙 Y.points) τ).app _ v) =
      (Limits.pullback.fst (𝟙 Y.points) τ).app _ v :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.pullback.condition (f := 𝟙 Y.points) (g := τ)) (op ⦋0⦌)) v).symm
  obtain ⟨t⟩ := hs.nonempty_compStruct ε ((j.map τ).ofEq hvy (SSet.yonedaEquiv_const y)) e
  let t' := t.map Y.proj
  have h := isSmooth_δ_one t'.simplex (by rw [t'.d₂]; exact hε) (by
    rw [t'.d₀]
    exact animatedAlgebras.isSmooth_of_isInvertibleEdge _ (((isInvertibleEdge_iff_edge
      ((j.map τ).ofEq hvy (SSet.yonedaEquiv_const y))).2
        ((isInvertibleEdge_iff_edge (j.map τ)).1 (hj.map τ))).map Y.proj))
  rw [t'.d₁] at h
  exact h

namespace Prestack.Spec

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- **Smooth points of an affine**: the affine of the point of `φ` is smooth over `Spec R` exactly
when `φ` is flat and smooth on `H₀`. -/
theorem algebraPoint_mem_smoothPoints_iff [Algebra ℚ k] :
    algebraPoint φ ∈ (smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R)))).obj (op ⦋0⦌) ↔
      IsFlatMap φ ∧ (zeroHomologyMap φ).toRingHom.Smooth := by
  let e := (algebraPointEdge φ).map (dgPoints.point (Spec ((toAnimated k).app _ (algebraVertex R))))
  have h : animatedAlgebras.IsSmooth
      ((Spec ((toAnimated k).app _ (algebraVertex R))).proj.app _ e.edge) ↔
        IsFlatMap φ ∧ (zeroHomologyMap φ).toRingHom.Smooth := by
    rw [← mapZeroHomology_eq_zeroHomologyMap, ← isSmooth_toAnimated_morphismEdge_iff φ]
    exact iff_of_eq (congrArg animatedAlgebras.IsSmooth (forget_sliceEdgeOfEdge _))
  rw [← h]
  exact ⟨fun hy => (isSmoothPoint_of_mem_smoothPoints ⟨_, hy⟩).isSmooth_of_isStronglyInitial
      (HomInitial.isStronglyInitial_identity _) e,
    fun he => mem_smoothPoints_of_isSmoothPoint (IsSmoothPoint.of_isSmooth_edge
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (isSmoothPoint_identityPoint _)
      e he)⟩

end Prestack.Spec

end DerivedGeometry

end
