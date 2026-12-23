import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor

/-!
# The diagonal over a point is affine

Over a prestack equivalent to the point, the fibre product of a prestack with itself is trivially
fibred over the pairs of its points.  So a map to it with both components the identity is affine
when the diagonal is, and so is the projection of its path replacement, also on dg points.

## Main results

* `DerivedGeometry.isAffineMorphism_of_comp_trivialFibrations`: lifts along trivial fibrations.
* `DerivedGeometry.IsAffineMorphism.of_isEquivalence_comp`: replacements of the source.
* `DerivedGeometry.IsAffineMorphism.of_isPullback_equivalence`: base change along equivalences.
* `DerivedGeometry.Prestack.isAffineMorphism_dgPointsMap_diagonalReplacement`: the diagonal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {X Z T W K K' Z' : SSet.{u}}

/-- A lift of an affine map along a trivial fibration is affine. -/
theorem isAffineMorphism_of_comp_trivialFibrations [Quasicategory W] [Quasicategory X] {D : X ⟶ T}
    {π : T ⟶ W} (hπ : SSet.trivialFibrations π) (h : IsAffineMorphism (D ≫ π)) :
    IsAffineMorphism D := by
  have hπl := leftFibrations_of_trivialFibrations hπ
  have := hπl.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration π
  have sq := IsPullback.of_hasPullback π (D ≫ π)
  have h₂ : SSet.trivialFibrations (pullback.snd π (D ≫ π)) :=
    trivialFibrations_of_isPullback sq hπ
  have := (leftFibrations_of_trivialFibrations h₂).innerFibration
  have : Quasicategory (pullback π (D ≫ π) : SSet.{u}) :=
    quasicategory_of_innerFibration (pullback.snd π (D ≫ π))
  have hfst : IsAffineMorphism (pullback.fst π (D ≫ π)) := h.of_isPullback sq.flip hπl
  have := (isAffineMorphism_of_section h₂ (σ := pullback.lift D (𝟙 X) (by simp))
    (pullback.lift_snd _ _ _)).comp hfst
  rwa [pullback.lift_fst] at this

/-- A left fibration is affine when its composite with an equivalence to its source is. -/
theorem IsAffineMorphism.of_isEquivalence_comp [Quasicategory T] {i : X ⟶ Z} {ρ : Z ⟶ T}
    (h : IsAffineMorphism (i ≫ ρ)) (hi : InfinityCat.IsEquivalence i) : IsAffineMorphism ρ := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  have hl := altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ T)
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hl hs]
  exact (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_pullback_map_snd hl rfl hi)).1 (h.exists_isStronglyInitial_pullback hl hs)

/-- The base change of an affine left fibration along an equivalence is affine. -/
theorem IsAffineMorphism.of_isPullback_equivalence [Quasicategory K] [Quasicategory K']
    {t' : Z' ⟶ Z} {ρ' : Z' ⟶ K'} {ρ : Z ⟶ K} {t : K' ⟶ K} (h : IsAffineMorphism ρ)
    (hρ : leftFibrations ρ) (ht : InfinityCat.IsEquivalence t) (sq : IsPullback t' ρ' ρ t) :
    IsAffineMorphism ρ' := by
  suffices h' : IsAffineMorphism (pullback.snd ρ t) by
    have hl : leftFibrations (pullback.snd ρ t) :=
      MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) ρ t hρ
    have := hl.innerFibration
    have : Quasicategory (pullback ρ t : SSet.{u}) :=
      quasicategory_of_innerFibration (pullback.snd ρ t)
    have := (isAffineMorphism_of_iso sq.isoPullback).comp h'
    rwa [IsPullback.isoPullback_hom_snd] at this
  refine isAffineMorphism_iff_forall_underObjects.2 fun z => ?_
  obtain ⟨i, hi, ei⟩ := exists_slice_vertex (t.app _ z)
  let τ := altSlice.forget (SSet.const (t.app _ z) : Δ[0] ⟶ K)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hl : (SSet.const i : Δ[0] ⟶ altSlice (SSet.const (t.app _ z) : Δ[0] ⟶ K)) ≫ τ =
      SSet.const z ≫ t := by
    rw [SSet.const_comp, SSet.const_comp, ei]
  let l := SSet.yonedaEquiv (pullback.lift _ _ hl)
  have hlz : (pullback.snd τ t).app _ l = z := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  have hli : IsStronglyInitial l := by
    obtain ⟨-, -, G, -, hG⟩ := id ht
    refine ((SSet.leftFibrations.isCoCartesianFibration hτ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback τ t) ht hG.symm).1.isStronglyInitial_of_app ?_
    rwa [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  rw [← hlz, ← exists_isStronglyInitial_pullback_iff
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) τ t hτ) hli]
  exact (SSet.leftFibrations.exists_isStronglyInitial_pullback_baseChange_iff hτ hρ ht).2
    (h.exists_isStronglyInitial_pullback hτ hi)

end DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y)

variable {f} (hY : InfinityCat.IsEquivalence Y.proj)
include hY

/-- A prestack equivalent to the point is trivially fibred. -/
theorem trivialFibrations_proj : SSet.trivialFibrations Y.proj := by
  have := animatedAlgebras.quasicategory k
  have hid : SSet.leftFibrations (𝟙 (animatedAlgebras k)) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  exact pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver Y.property hid
    (hY.isEquivalenceOver (SSet.leftFibrations.isCoCartesianFibration Y.property)
      (SSet.leftFibrations.isCoCartesianFibration hid) (Category.comp_id _))

/-- The self fibre product over a point is trivially fibred over the pairs of points. -/
theorem trivialFibrations_pairs (f : X ⟶ Y) :
    SSet.trivialFibrations
      (Limits.pullback.fst (imagesOfPair f.hom f.hom) (VerticalPath.ends Y.obj.hom)) := by
  have hp : SSet.trivialFibrations Y.proj := trivialFibrations_proj hY
  have hends : SSet.trivialFibrations (VerticalPath.ends Y.obj.hom) := by
    refine trivialFibrations_of_comp Y.property.leftFibrations_ends
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback Y.obj.hom Y.obj.hom).flip hp) ?_
    rw [VerticalPath.ends_fst]
    exact Y.property.rlp_monomorphisms_source
  exact trivialFibrations_of_isPullback (IsPullback.of_hasPullback _ _).flip hends

variable (hdiag : HasAffineDiagonal X.proj) {D : X ⟶ fibreProduct f f}
  (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X) (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
include hdiag hD₁ hD₂

/-- The diagonal over a point is affine. -/
theorem isAffineMorphism_points_diagonal : IsAffineMorphism (Hom.points D) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have : Quasicategory (Limits.pullback X.proj X.proj : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_diagonalObj X.property)
  refine isAffineMorphism_of_comp_trivialFibrations (trivialFibrations_pairs hY f) ?_
  have e : Hom.points D ≫
      Limits.pullback.fst (imagesOfPair f.hom f.hom) (VerticalPath.ends Y.obj.hom) =
        Limits.pullback.diagonal X.proj := by
    refine Limits.pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans
        ((congrArg Hom.points hD₁).trans (pullback.diagonal_fst _).symm)
    · exact (Category.assoc _ _ _).trans
        ((congrArg Hom.points hD₂).trans (pullback.diagonal_snd _).symm)
  rw [e]
  exact (hasAffineDiagonal_iff X.property).1 hdiag

/-- The path replacement of the diagonal over a point is affine on points. -/
theorem isAffineMorphism_points_diagonalReplacement :
    IsAffineMorphism (Hom.points (pathReplacement.proj D)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have : Quasicategory (pathReplacement D).points :=
    quasicategory_of_leftFibrations (pathReplacement D).property
  have : Quasicategory (fibreProduct f f).points :=
    quasicategory_of_leftFibrations (fibreProduct f f).property
  refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points (pathReplacement.incl D)) ?_ ?_
  · have := isAffineMorphism_points_diagonal hY hdiag hD₁ hD₂
    rwa [← pathReplacement.incl_proj D] at this
  · refine InfinityCat.IsEquivalence.of_comp_right
      (InfinityCat.isEquivalence_of_trivialFibration (Hom.points (fibreProduct.snd (𝟙 _) D))
        fun n => pathFibreProduct.trivialFibrations_snd_id D.hom (fibreProduct f f).property _
          (MorphismProperty.monomorphisms.infer_property _)) ?_
    rw [show Hom.points (pathReplacement.incl D) ≫ Hom.points (fibreProduct.snd (𝟙 _) D) = 𝟙 _
      from congrArg Hom.points (pathReplacement.incl_snd D)]
    exact isEquivalence_identity _

/-- **The path replacement of the diagonal over a point is affine** on dg points. -/
theorem isAffineMorphism_dgPointsMap_diagonalReplacement [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    IsAffineMorphism (dgPointsMap (pathReplacement.proj D)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (fibreProduct f f).points :=
    quasicategory_of_leftFibrations (fibreProduct f f).property
  have : Quasicategory (dgPoints (fibreProduct f f) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_dgPointsAlgebra _)
  exact (isAffineMorphism_points_diagonalReplacement hY hdiag hD₁ hD₂).of_isPullback_equivalence
    (pathReplacement.leftFibrations_points D) (isEquivalence_dgPoints_fst hT _)
    (isPullback_dgPointsMap _)

end DerivedGeometry.Prestack
