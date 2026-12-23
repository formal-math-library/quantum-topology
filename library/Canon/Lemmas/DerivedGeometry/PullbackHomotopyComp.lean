import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.DerivedGeometry.QCohPullback

/-!
# Pullback along composite homotopies

The transformation of a homotopy of maps of prestacks, restricted along a map into their source,
is the transformation of the restricted homotopy; that of a constant homotopy is constant, and at
a parameter it is pullback along the value of the homotopy there.

## Main results

* `DerivedGeometry.Prestack.pullbackHomotopy_precomp`
* `DerivedGeometry.Prestack.pullbackHomotopy_const`
* `DerivedGeometry.Prestack.lift_const_pullbackHomotopy`: the value at a parameter.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W X Y : Prestack k}

/-- Restriction of the homotopy of dg points along a map. -/
theorem dgPointsHomotopy_precomp (T : W ⟶ X) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) {h' : W.points ⊗ Δ[1] ⟶ Y.points}
    (hh' : h' ≫ Y.proj = fst _ _ ≫ W.proj) (e : h' = (Hom.points T ▷ Δ[1]) ≫ h) :
    dgPointsHomotopy h' hh' = (dgPointsMap T ▷ Δ[1]) ≫ dgPointsHomotopy h hh := by
  subst e
  rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, dgPointsHomotopy,
    Subcomplex.lift_ι, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    refine congrArg (fun m => m ▷ Δ[1] ≫ h) ?_
    rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst]
  · simp only [Category.assoc, lift_snd]
    rw [whiskerRight_fst_assoc, dgPointsMap_algebra]

/-- The homotopy of dg points of a constant homotopy. -/
theorem dgPointsHomotopy_const (f : X ⟶ Y) {h : X.points ⊗ Δ[1] ⟶ Y.points}
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (e : h = fst _ _ ≫ Hom.points f) :
    dgPointsHomotopy h hh = fst _ _ ≫ dgPointsMap f := by
  subst e
  rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, dgPointsMap,
    Subcomplex.lift_ι, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp [whiskerRight_fst_assoc]
  · simp

/-- The homotopy of dg points at a parameter. -/
theorem lift_id_const_dgPointsHomotopy (f : X ⟶ Y) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (hv : lift (𝟙 _) (SSet.const v) ≫ h = Hom.points f) :
    lift (𝟙 _) (SSet.const v) ≫ dgPointsHomotopy h hh = dgPointsMap f := by
  rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, dgPointsMap,
    Subcomplex.lift_ι, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_whiskerRight_assoc,
      Category.id_comp, ← hv]
    simp only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  · simp

variable [Algebra ℚ k]

/-- **The value of the transformation of a homotopy at a parameter.** -/
theorem lift_const_pullbackHomotopy (f : X ⟶ Y) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (hv : lift (𝟙 _) (SSet.const v) ≫ h = Hom.points f) :
    lift (𝟙 _) (SSet.const v) ≫ pullbackHomotopy h hh = underlyingPullback f := by
  rw [← cancel_mono (QCoh X).ι, Category.assoc, underlyingPullback, pullbackHomotopy,
    Subcomplex.lift_ι, Subcomplex.lift_ι, lift_whiskerRight_assoc, Category.id_comp]
  have hc : lift (QCoh Y).ι (SSet.const v) =
      (QCoh Y).ι ≫ lift (𝟙 (QCohTensor Y : SSet.{u + 1})) (SSet.const v) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  rw [hc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono (QCohTensor X).ι, Category.assoc, pullback_ι, pullbackHomotopyTensor,
    Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, pullbackHomotopyFamily,
      ← MonoidalClosed.curry_natural_left]
    conv_rhs => rw [← Category.assoc,
      ← MonoidalClosed.curry_uncurry ((QCohTensor Y).ι ≫ fst _ _)]
    rw [MonoidalClosed.curry_pre_app]
    refine congrArg MonoidalClosed.curry ?_
    rw [← lift_id_const_dgPointsHomotopy f h hh v hv]
    simp only [← Category.assoc]
    congr 1
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, lift_fst_assoc, Category.id_comp]
    rfl

/-- **Restriction of a homotopy.** -/
theorem pullbackHomotopy_precomp (T : W ⟶ X) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) {h' : W.points ⊗ Δ[1] ⟶ Y.points}
    (hh' : h' ≫ Y.proj = fst _ _ ≫ W.proj) (e : h' = (Hom.points T ▷ Δ[1]) ≫ h) :
    pullbackHomotopy h' hh' = pullbackHomotopy h hh ≫ underlyingPullback T := by
  rw [← cancel_mono (QCoh W).ι, Category.assoc, underlyingPullback, pullbackHomotopy,
    pullbackHomotopy, Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono (QCohTensor W).ι, Category.assoc, pullback_ι, pullbackHomotopyTensor,
    pullbackHomotopyTensor, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc, pullbackHomotopyFamily,
      pullbackHomotopyFamily, MonoidalClosed.curry_pre_app, dgPointsHomotopy_precomp T h hh hh' e]
    refine congrArg MonoidalClosed.curry ?_
    simp only [← Category.assoc]
    congr 1
  · simp

/-- **Constant homotopies.** -/
theorem pullbackHomotopy_const (f : X ⟶ Y) {h : X.points ⊗ Δ[1] ⟶ Y.points}
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (e : h = fst _ _ ≫ Hom.points f) :
    pullbackHomotopy h hh = fst _ _ ≫ underlyingPullback f := by
  rw [← cancel_mono (QCoh X).ι, Category.assoc, underlyingPullback, pullbackHomotopy,
    Subcomplex.lift_ι, Subcomplex.lift_ι, ← whiskerRight_fst_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono (QCohTensor X).ι, Category.assoc, pullback_ι, pullbackHomotopyTensor,
    Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, whiskerRight_fst]
    rw [pullbackHomotopyFamily, dgPointsHomotopy_const f hh e]
    conv_rhs => rw [← Category.assoc, ← Category.assoc,
      ← MonoidalClosed.curry_uncurry ((fst _ _ ≫ (QCohTensor Y).ι) ≫ fst _ _)]
    rw [MonoidalClosed.curry_pre_app]
    refine congrArg MonoidalClosed.curry ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    simp only [← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry (fst _ _)) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp only [Category.assoc, lift_snd, whiskerRight_snd]
    rfl

end DerivedGeometry.Prestack
