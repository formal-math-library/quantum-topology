/-
The lower handlebody of a plat in the complement of the plat.
-/
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatProjection
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.HeightFlip
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.LowCollar
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.MapComp

/-!
# The lower handlebody of a plat

The reflection in the plane followed by the plane diffeomorphism of a plat carries the upper
handlebody onto the part of the complement below the plane, reversing orientations. So a plane
skein that kills the empty skein of the handlebody at the inverse parameter gives, turned upside
down and moved by the plane diffeomorphism, a plane skein that acts as zero on the skein module of
the complement.

## Main results

* `Canon.PlatModel.platProjection_collarUnion_turned_eq_zero`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff
open Canon.Skein (thickeningOrientation flipMap flipHeight contMDiff_flipMap flipMap_injective
  isOrientationReversing_flipMap)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) {K : Knot}

/-- A point of space with its height negated, moved by the plane diffeomorphism. -/
def reflectedLift (q : E) : E := !₂[(f (q 0, q 1)).1, (f (q 0, q 1)).2, -q 2]

lemma contDiff_reflectedLift : ContDiff ℝ ∞ (reflectedLift f) := by
  have h := f.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [reflectedLift] <;> fun_prop

/-- The inverse of `reflectedLift`. -/
def reflectedDrop (q : E) : E := !₂[(f.symm (q 0, q 1)).1, (f.symm (q 0, q 1)).2, -q 2]

lemma contDiff_reflectedDrop : ContDiff ℝ ∞ (reflectedDrop f) := by
  have h := f.symm.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [reflectedDrop] <;> fun_prop

lemma reflectedDrop_reflectedLift : LeftInverse (reflectedDrop f) (reflectedLift f) := fun q => by
  ext i
  fin_cases i <;> simp [reflectedDrop, reflectedLift]

variable {f} (hf : f '' endPoints = endPoints)
include hf

/-- The point over a plane point off the four punctures at a height up to `1 / 4` is off the
plat. -/
lemma notMem_platSet_of_height {p : ℝ × ℝ} (hp : p ∉ endPoints) {z : ℝ} (hz : |z| ≤ 1 / 4) :
    (!₂[(f p).1, (f p).2, z] : E) ∉ platSet f := fun h => by
  rw [mem_platSet_iff_of_le hf (by simpa using (abs_le.1 hz).2),
    ← straighten_mem_image_iff hf (by simpa using hz),
    mem_straighten_cups_iff (by simpa using hz)] at h
  simp at h
  exact hp ((mem_endPoints_iff hf p).1 h)

/-- The reflected handlebody misses the plat. -/
lemma mapsTo_reflectedLift : MapsTo (reflectedLift f) upperHandlebody (platSet f)ᶜ := by
  intro q hq h
  have hz : 0 < q 2 := hq.1
  rw [mem_platSet_iff_of_le hf (by simp [reflectedLift]; linarith)] at h
  obtain ⟨a, ha, he⟩ := h
  have e2 := congrArg (fun v : E => v 2) he
  simp [reflectedLift, lowerMap_apply, planeLift_apply, straighten_apply] at e2
  have e0 := congrArg (fun v : E => (v 0, v 1)) he
  simp [reflectedLift, lowerMap_apply, planeLift_apply, straighten_apply] at e0
  have e : (verticalStretch (a 2) * a 0, a 1) = (q 0, q 1) :=
    Prod.ext e0.1 e0.2
  refine hq.2 ⟨!₂[a 0, a 1, q 2], ?_, ?_⟩
  · refine ⟨?_, by simpa using ha.2⟩
    have := ha.1
    simp [e2] at this ⊢
    exact this
  · have hv : verticalStretch (q 2) = verticalStretch (a 2) := by
      simp [verticalStretch, e2]
    ext i
    fin_cases i
    · simpa [straighten_apply, hv] using congrArg Prod.fst e
    · simpa [straighten_apply] using congrArg Prod.snd e
    · simp [straighten_apply]

variable (hK : K.1.image = platSet f)

/-- The upper handlebody as the part of the complement below the plane. -/
def lowerInclusion : upperHandlebody → K.sphereComplement :=
  complementMap hK (reflectedLift f) (mapsTo_reflectedLift hf)

lemma contMDiff_lowerInclusion : ContMDiff (𝓡 3) (𝓡 3) ∞ (lowerInclusion hf hK) :=
  contMDiff_complementMap hK _ (contDiff_reflectedLift f)

lemma injective_lowerInclusion : Injective (lowerInclusion hf hK) :=
  injective_complementMap hK _ (reflectedDrop_reflectedLift f)

omit hf in
lemma det_fderiv_reflectedLift_neg
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap) (q : E) :
    LinearMap.det (fderiv ℝ (reflectedLift f) q).toLinearMap < 0 := by
  have hs := contDiff_reflectedLift f
  have hd := (hs.differentiable (by simp) q).hasFDerivAt
  set L := fderiv ℝ f (q 0, q 1) with hL
  set π : E →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) with hπ
  have hf' : HasFDerivAt (fun v : E => f (v 0, v 1)) (L.comp π) q :=
    ((f.contDiff.differentiable (by simp)) (q 0, q 1)).hasFDerivAt.comp q π.hasFDerivAt
  have key : ∀ (v : E) (i : Fin 3), fderiv ℝ (reflectedLift f) q v i =
      ![(L (v 0, v 1)).1, (L (v 0, v 1)).2, -v 2] i := by
    intro v i
    have hi := DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hd)).fderiv v
    rw [ContinuousLinearMap.comp_apply] at hi
    refine hi.symm.trans ?_
    fin_cases i
    · exact DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hf')).fderiv v
    · exact DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hf')).fderiv v
    · exact DFunLike.congr_fun
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := q)).neg.fderiv v
  have h2 := hdet (q 0, q 1)
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at h2
  simp [LinearMap.toMatrix_apply, ← hL] at h2
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, key]
  linarith

lemma isOrientationPreserving_lowerInclusion
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap) :
    IsOrientationPreserving (-upperOrientation) K.complementOrientation
      (lowerInclusion hf hK) := by
  intro x
  have hs := contDiff_reflectedLift f
  have hx : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → E) x :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hr : PreservesOrientationAt (-standardOrientation 3) (standardOrientation 3)
      (reflectedLift f) (x : E) := by
    show PreservesOrientation (differential (𝓡 3) (𝓡 3) (reflectedLift f) _).toLinearMap
      (-euclideanOrientation 3) (euclideanOrientation 3)
    rw [show differential (𝓡 3) (𝓡 3) (reflectedLift f) (x : E) =
      fderiv ℝ (reflectedLift f) (x : E) from mfderiv_eq_fderiv]
    have hd := det_fderiv_reflectedLift_neg hdet (x : E)
    rcases preservesOrientation_or_neg (A := (fderiv ℝ (reflectedLift f) (x : E)).toLinearMap)
      (LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (f := (fderiv ℝ (reflectedLift f)
          (x : E)).toLinearMap) (by rw [LinearMap.det_toMatrix]; exact hd.ne.isUnit)).bijective
      (-euclideanOrientation 3) (euclideanOrientation 3) with h | h
    · exact h
    · have := (preservesOrientation_self_iff_det_pos _ _).1 h
      linarith
  have hcomp : PreservesOrientationAt (-upperOrientation) (ManifoldOrientation.sphere 3)
      (toSphereThree ∘ reflectedLift f ∘ Subtype.val) x :=
    (preservesOrientationAt_toSphereThree _).comp
      (hr.comp (preservesOrientationAt_neg_neg_iff.2
          (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) _ x))
        (hs.contMDiff.mdifferentiableAt (by simp)) hx)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((hs.contMDiff.mdifferentiableAt (by simp)).comp x hx)
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) hcomp
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_lowerInclusion hf hK).mdifferentiableAt (by simp))

lemma disjoint_lowerInclusion_upperInclusion :
    Disjoint (range (lowerInclusion hf hK)) (range (upperInclusion hf hK)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  have e' := congrArg (fun v : E => v 2) (toSphereThree_injective (congrArg Subtype.val e))
  simp [reflectedLift] at e'
  have h1 : 0 < (x : E) 2 := x.2.1
  have h2 : 0 < (y : E) 2 := y.2.1
  linarith

/-! ### Layers through the plane -/

/-- The plane less the four points over the heights `a - t / 16`, moved by the plane
diffeomorphism. -/
def throughLayer {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 16))
    (x : fourPuncturedPlane × openUnitInterval) : K.sphereComplement :=
  ⟨toSphereThree !₂[(f (x.1 : ℝ × ℝ)).1, (f (x.1 : ℝ × ℝ)).2, a - (x.2 : ℝ) / 16],
    fun ⟨_, hp, he⟩ => notMem_platSet_of_height hf x.1.2 (by
      have := x.2.2.1
      have := x.2.2.2
      obtain ⟨_, _⟩ := ha
      rw [abs_le]; constructor <;> linarith) (toSphereThree_injective he ▸ hK ▸ hp)⟩

lemma throughLayer_apply {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 16))
    (x : fourPuncturedPlane × openUnitInterval) :
    (throughLayer hf hK ha x : SphereThree) =
      toSphereThree (reflectedLift f (layerSpace (-a) (1 / 16) (planeCoordinates x))) := by
  show toSphereThree _ = _
  congr 1
  ext i
  fin_cases i <;> simp [reflectedLift, layerSpace, planeCoordinates]
  ring

lemma contMDiff_throughLayer_family {a : ℝ → ℝ} (hac : ContDiff ℝ ∞ a)
    (ha : ∀ s, a s ∈ Icc (0 : ℝ) (1 / 16)) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))) (𝓡 3) ∞
      fun p : ℝ × fourPuncturedPlane × openUnitInterval => throughLayer hf hK (ha p.1) p.2 := by
  refine fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1 ?_
  have h := f.contDiff
  refine (contMDiff_toSphereThree.comp ?_) x
  show ContMDiff _ _ ∞ ((fun q : ℝ × (ℝ × ℝ) × ℝ =>
      (!₂[(f q.2.1).1, (f q.2.1).2, a q.1 - q.2.2 / 16] : E)) ∘
    fun p : ℝ × fourPuncturedPlane × openUnitInterval => (p.1, planeCoordinates p.2))
  refine ContMDiff.comp (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_))
    (contMDiff_fst.prodMk_space (contMDiff_planeCoordinates.comp contMDiff_snd))
  fin_cases i <;> simp <;> fun_prop

lemma contMDiff_throughLayer {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 16)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ (throughLayer hf hK ha) := by
  refine fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1 ?_
  have hs : ContDiff ℝ ∞ (reflectedLift f ∘ layerSpace (-a) (1 / 16)) :=
    (contDiff_reflectedLift f).comp
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [layerSpace] <;> fun_prop)
  rw [show Subtype.val ∘ throughLayer hf hK ha =
    toSphereThree ∘ (reflectedLift f ∘ layerSpace (-a) (1 / 16)) ∘ planeCoordinates from
      funext fun y => throughLayer_apply hf hK ha y]
  exact (contMDiff_toSphereThree.comp (hs.contMDiff.comp contMDiff_planeCoordinates)) x

lemma injective_throughLayer {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 16)) :
    Injective (throughLayer hf hK ha) := fun x y e => by
  have e' := congrArg Subtype.val e
  rw [throughLayer_apply, throughLayer_apply] at e'
  have h := (reflectedDrop_reflectedLift f).injective (toSphereThree_injective e')
  have h0 := congrArg (fun v : E => v 0) h
  have h1 := congrArg (fun v : E => v 1) h
  have h2 := congrArg (fun v : E => v 2) h
  simp [layerSpace, planeCoordinates] at h0 h1 h2
  exact Prod.ext (Subtype.ext (Prod.ext h0 h1)) h2

omit hf hK in
/-- A map is immersive at a point when its composite with a second map is. -/
lemma injective_mfderiv_of_comp {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃] [ChartedSpace H₁ M₁]
    [ChartedSpace H₂ M₂] [ChartedSpace H₃ M₃] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃} {g : M₂ → M₃} {h : M₁ → M₂}
    {x : M₁} (hg : MDifferentiableAt I₂ I₃ g (h x)) (hh : MDifferentiableAt I₁ I₂ h x)
    (hi : Injective (mfderiv I₁ I₃ (g ∘ h) x)) : Injective (mfderiv I₁ I₂ h x) := by
  rw [mfderiv_comp x hg hh] at hi
  exact Injective.of_comp (f := mfderiv I₂ I₃ g (h x)) hi

omit hf hK in
/-- A composite of maps is immersive where both are. -/
lemma injective_mfderiv_comp {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃] [ChartedSpace H₁ M₁]
    [ChartedSpace H₂ M₂] [ChartedSpace H₃ M₃] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃} {g : M₂ → M₃} {h : M₁ → M₂}
    {x : M₁} (hg : MDifferentiableAt I₂ I₃ g (h x)) (hh : MDifferentiableAt I₁ I₂ h x)
    (hgi : Injective (mfderiv I₂ I₃ g (h x))) (hhi : Injective (mfderiv I₁ I₂ h x)) :
    Injective (mfderiv I₁ I₃ (g ∘ h) x) := by
  rw [mfderiv_comp x hg hh]
  exact hgi.comp hhi

omit hf hK in
/-- A smooth map of normed spaces with a smooth left inverse is immersive. -/
lemma injective_mfderiv_of_leftInverse {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {g : E₂ → E₁} {h : E₁ → E₂} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hgh : LeftInverse g h) (x : E₁) :
    Injective (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) h x) :=
  injective_mfderiv_of_comp (hg.contMDiff.mdifferentiableAt (by simp))
    (hh.contMDiff.mdifferentiableAt (by simp)) (by
      rw [hgh.comp_eq_id, mfderiv_id]
      exact injective_id)

lemma injective_mfderiv_throughLayer {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 16))
    (x : fourPuncturedPlane × openUnitInterval) :
    Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (throughLayer hf hK ha) x) := by
  have hl : ContDiff ℝ ∞ (reflectedLift f ∘ layerSpace (-a) (1 / 16)) :=
    (contDiff_reflectedLift f).comp
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [layerSpace] <;> fun_prop)
  have hdrop : ContDiff ℝ ∞ fun q : E => (((reflectedDrop f q 0, reflectedDrop f q 1),
      16 * (reflectedDrop f q 2 + a)) : (ℝ × ℝ) × ℝ) := by
    have h := contDiff_euclidean.1 (contDiff_reflectedDrop f)
    exact ((h 0).prodMk (h 1)).prodMk (contDiff_const.mul ((h 2).add contDiff_const))
  have hinv : LeftInverse (fun q : E => (((reflectedDrop f q 0, reflectedDrop f q 1),
      16 * (reflectedDrop f q 2 + a)) : (ℝ × ℝ) × ℝ))
        (reflectedLift f ∘ layerSpace (-a) (1 / 16)) := fun y => by
    simp only [comp_apply, reflectedDrop_reflectedLift f (layerSpace (-a) (1 / 16) y)]
    simp [layerSpace]
  have hc : ContMDiff Skein.TwicePuncturedDisc.spaceModel (𝓡 3) ∞
      (reflectedLift f ∘ layerSpace (-a) (1 / 16)) := hl.contMDiff
  refine injective_mfderiv_of_comp (g := (Subtype.val : K.sphereComplement → SphereThree))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_throughLayer hf hK ha).mdifferentiableAt (by simp)) ?_
  rw [show Subtype.val ∘ throughLayer hf hK ha =
    toSphereThree ∘ (reflectedLift f ∘ layerSpace (-a) (1 / 16)) ∘ planeCoordinates from
      funext fun y => throughLayer_apply hf hK ha y]
  refine injective_mfderiv_comp (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    ((hc.comp contMDiff_planeCoordinates).mdifferentiableAt (by simp))
    (mfderiv_toSphereThree_injective _)
    (injective_mfderiv_comp (hc.mdifferentiableAt (by simp))
      (contMDiff_planeCoordinates.mdifferentiableAt (by simp))
      (injective_mfderiv_of_leftInverse hdrop hl hinv _) ?_)
  have h := differential_planeCoordinates x
  rw [differential] at h
  rw [h]
  exact injective_id

/-! ### The plane diffeomorphism on skeins -/

omit hK

/-- The plane diffeomorphism of the plat on the four-punctured plane. -/
def planeMap (p : fourPuncturedPlane) : fourPuncturedPlane :=
  ⟨f p, fun h => p.2 ((mem_endPoints_iff hf p).1 h)⟩

lemma contMDiff_planeMap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (planeMap hf) :=
  (ContMDiff.subtypeVal_comp_iff fourPuncturedPlane _).1
    (f.contDiff.contMDiff.comp contMDiff_subtype_val)

lemma injective_planeMap : Injective (planeMap hf) := fun _ _ h =>
  Subtype.ext (f.injective (congrArg (Subtype.val : fourPuncturedPlane → ℝ × ℝ) h))

lemma isOrientationPreserving_planeMap
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap) :
    IsOrientationPreserving planarOrientation planarOrientation (planeMap hf) := fun p =>
  preservesOrientationAt_plane isOrientationPreserving_planarOrientation_val
    isOrientationPreserving_planarOrientation_val (contMDiff_planeMap hf) (g := f)
    (fun _ => rfl) p ((f.contDiff.differentiable (by simp)) _) (hdet _)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A plane skein at the inverse parameter that kills the empty skein of the handlebody gives,
turned upside down by `Φ` and moved by the plane diffeomorphism, one that acts as zero on the
skein module of the complement of the plat. -/
theorem platProjection_collarUnion_turned_eq_zero
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap)
    (Φ : SkeinAlgebra planarOrientation R A⁻¹ →ₗ[R] SkeinAlgebra planarOrientation R A)
    (hΦ : ∀ L, Φ (SkeinAlgebra.mk planarOrientation R A⁻¹ L) =
      SkeinAlgebra.mk planarOrientation R A (L.map contMDiff_flipMap flipMap_injective
        (isOrientationReversing_flipMap planarOrientation).injective_mfderiv))
    (hK : K.1.image = platSet f) (z : SkeinAlgebra planarOrientation R A⁻¹)
    (hz : collarUnion R A⁻¹ z (handlebodyVacuum R A⁻¹) = 0)
    (v : SkeinModule upperOrientation R A) :
    platProjection hf hK R A (collarUnion R A (SkeinAlgebra.inducedMap R A (contMDiff_planeMap hf)
      (injective_planeMap hf) (isOrientationPreserving_planeMap hf hdet) (Φ z)) v) = 0 := by
  have hid : IsOrientationReversing upperOrientation (-upperOrientation)
      (id : upperHandlebody → upperHandlebody) := by
    rw [IsOrientationReversing, neg_neg]
    exact isOrientationPreserving_id _
  obtain ⟨rev, hrev⟩ := SkeinModule.exists_reversingMap (R := R) (R' := R) (A := A⁻¹) (A' := A)
    rfl contMDiff_id injective_id hid
  let P := SkeinModule.union₂ R A (contMDiff_lowerInclusion hf hK)
    (injective_lowerInclusion hf hK) (isOrientationPreserving_lowerInclusion hf hK hdet)
    (contMDiff_upperInclusion hf hK) (injective_upperInclusion hf hK)
    (isOrientationPreserving_upperInclusion hf hK)
    (disjoint_lowerInclusion_upperInclusion hf hK)
  suffices key : ∀ (z : SkeinAlgebra planarOrientation R A⁻¹),
      platProjection hf hK R A (collarUnion R A (SkeinAlgebra.inducedMap R A
          (contMDiff_planeMap hf) (injective_planeMap hf)
          (isOrientationPreserving_planeMap hf hdet) (Φ z)) v) =
        P (rev (collarUnion R A⁻¹ z (handlebodyVacuum R A⁻¹))) v by
    rw [key, hz, map_zero, map_zero, LinearMap.zero_apply]
  clear hz z
  intro z
  induction z using SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r L =>
  simp only [map_smul, LinearMap.smul_apply]
  congr 1
  induction v using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r M =>
  simp only [map_smul]
  congr 1
  rw [hΦ, SkeinAlgebra.inducedMap_mk, collarUnion_mk, platProjection, SkeinModule.map_mk,
    collarUnion_handlebodyVacuum]
  refine Eq.trans ?_ (Eq.symm ((congrArg (fun w => P (rev w) (SkeinModule.mk _ R A M))
    (SkeinModule.map_mk ..)).trans ((congrArg (fun w => P w (SkeinModule.mk _ R A M))
      (hrev _)).trans (SkeinModule.union₂_mk ..))))
  refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
  set σ := Real.smoothTransition
  have hσ : ∀ s, σ s / 16 ∈ Icc (0 : ℝ) (1 / 16) := fun s =>
    ⟨by linarith [Real.smoothTransition.nonneg s], by linarith [Real.smoothTransition.le_one s]⟩
  have hM : ∀ s, IsHeightMap fun z => (1 - σ s) * id z + σ s * pushHeight z := fun s =>
    isHeightMap_id.combine isHeightMap_pushHeight (Real.smoothTransition.nonneg s)
      (Real.smoothTransition.le_one s)
  have hMc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - σ p.1) * id p.2 + σ p.1 * pushHeight p.2 := by
    have := isHeightMap_pushHeight.contDiff
    have : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    simp only [id]
    fun_prop
  set G : ℝ → upperHandlebody → K.sphereComplement := fun s =>
    upperInclusion hf hK ∘ heightMap (hM s) with hGdef
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × upperHandlebody => G p.1 p.2 :=
    (contMDiff_upperInclusion hf hK).comp (contMDiff_heightMap_family hMc hM)
  have hGi : ∀ s, Injective (G s) := fun s =>
    (injective_upperInclusion hf hK).comp (injective_heightMap _)
  have hGd : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (G s) x) := fun s =>
    ((isOrientationPreserving_upperInclusion hf hK).comp
      (isOrientationPreserving_heightMap (hM s))
      ((contMDiff_upperInclusion hf hK).mdifferentiable (by simp))
      ((contMDiff_heightMap _).mdifferentiable (by simp))).injective_mfderiv
  have hF : ∀ s, Injective (throughLayer hf hK (hσ s)) := fun s => injective_throughLayer hf hK _
  have hsep : ∀ s, Disjoint (range (throughLayer hf hK (hσ s))) (range (G s)) := fun s => by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    have e' := congrArg (fun v : E => v 2) (toSphereThree_injective (congrArg Subtype.val e))
    simp [heightShift, heightMap] at e'
    have hy : 0 < (y : E) 2 := y.2.1
    have h1 := sixteenth_lt_pushHeight hy
    have h2 := x.2.2.1
    rcases (show 0 ≤ σ s from Real.smoothTransition.nonneg s).eq_or_lt with h | h
    · rw [← h] at e'; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h,
        mul_nonneg (sub_nonneg.2 (show σ s ≤ 1 from Real.smoothTransition.le_one s)) hy.le]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → fourPuncturedPlane × openUnitInterval → K.sphereComplement,
      ∀ s, F s = throughLayer hf hK (hσ s) := ⟨_, fun _ => rfl⟩
  have hFc : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))) (𝓡 3) ∞
      fun p : ℝ × fourPuncturedPlane × openUnitInterval => F p.1 p.2 := by
    rw [show (fun p : ℝ × fourPuncturedPlane × openUnitInterval => F p.1 p.2) =
      fun p => throughLayer hf hK (hσ p.1) p.2 from funext fun p => congrFun (hFdef p.1) p.2]
    exact contMDiff_throughLayer_family hf hK (Real.smoothTransition.contDiff.div_const _) hσ
  have hFs : ∀ s, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ (F s) := fun s => by
    rw [hFdef]; exact contMDiff_throughLayer hf hK _
  have hFi : ∀ s, Injective (F s) := fun s => by rw [hFdef]; exact hF s
  have hFd : ∀ s x, Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (F s) x) := fun s x => by
    rw [hFdef]; exact injective_mfderiv_throughLayer hf hK _ x
  have hGs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (G s) := fun s =>
    (contMDiff_upperInclusion hf hK).comp (contMDiff_heightMap _)
  have hd : ∀ s, Disjoint (F s '' L.image) (G s '' M.image) := fun s => by
    rw [hFdef]; exact (hsep s).mono (image_subset_range _ _) (image_subset_range _ _)
  have he : ∀ s, Disjoint (L.map (hFs s) (hFi s) (hFd s)).image
      (M.map (hGs s) (hGi s) (hGd s)).image := fun s => by
    rw [FramedLink.image_map, FramedLink.image_map]; exact hd s
  have hi := FramedLink.isIsotopic_union_families L M (g := F) (g' := G) hFc hG hFi hGi hFd hGd hd
    (f₀ := F 0) (f₁ := F 1) (f₀' := G 0) (f₁' := G 1) rfl rfl rfl rfl (he 0) (he 1)
  refine .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ (.symm _ _ hi)
    (FramedLink.isIsotopic_of_support_eq ?_))
  · -- the upper end of the family
    simp only [FramedLink.support_map, FramedLink.support_union, image_union, image_image, hFdef]
    congr 1
    · refine image_congr fun x _ => ?_
      rw [← tangentMap_comp_at _ ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))
        ((contMDiff_layerMap _).mdifferentiableAt (by simp)),
        ← tangentMap_comp_at _ (((contMDiff_upperInclusion hf hK).comp
            (contMDiff_layerMap _)).mdifferentiableAt (by simp))
          ((Skein.contMDiff_thicken (contMDiff_planeMap hf)).mdifferentiableAt (by simp)),
        ← tangentMap_comp_at _ ((((contMDiff_upperInclusion hf hK).comp (contMDiff_layerMap _)).comp
            (Skein.contMDiff_thicken (contMDiff_planeMap hf))).mdifferentiableAt (by simp))
          (contMDiff_flipMap.mdifferentiableAt (by simp))]
      refine congrArg (fun g => tangentMap _ (𝓡 3) g x) (funext fun p => Subtype.ext ?_)
      refine congrArg toSphereThree ?_
      ext i
      fin_cases i <;> simp [layerMap, layerSpace, planeMap,
        flipMap, flipHeight, σ, Real.smoothTransition.one]
      ring
    · refine image_congr fun x _ => ?_
      rw [← tangentMap_comp_at _ ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))
        ((contMDiff_heightMap _).mdifferentiableAt (by simp))]
      refine congrArg (fun g => tangentMap _ (𝓡 3) g x) (funext fun p => ?_)
      refine congrArg (upperInclusion hf hK) (Subtype.ext ?_)
      simp [heightMap, heightShift, σ, Real.smoothTransition.one]
  · -- the lower end of the family
    simp only [FramedLink.support_map, FramedLink.support_union, image_image, hFdef]
    congr 1
    · refine image_congr fun x _ => ?_
      rw [← tangentMap_comp_at _ ((contMDiff_lowerInclusion hf hK).mdifferentiableAt (by simp))
          mdifferentiableAt_id,
        ← tangentMap_comp_at _ (((contMDiff_lowerInclusion hf hK).comp
            (contMDiff_id (n := ∞))).mdifferentiableAt (by simp))
          ((contMDiff_layerMap _).mdifferentiableAt (by simp))]
      refine congrArg (fun g => tangentMap _ (𝓡 3) g x) (funext fun p => Subtype.ext ?_)
      refine congrArg toSphereThree ?_
      ext i
      fin_cases i <;> simp [reflectedLift, layerMap, layerSpace, σ, Real.smoothTransition.zero]
      ring
    · refine image_congr fun x _ => ?_
      refine congrArg (fun g => tangentMap _ (𝓡 3) g x) (funext fun p => ?_)
      refine congrArg (upperInclusion hf hK) (Subtype.ext ?_)
      ext i
      fin_cases i <;> simp [heightMap, heightShift, σ, Real.smoothTransition.zero]

end Canon.PlatModel

end
