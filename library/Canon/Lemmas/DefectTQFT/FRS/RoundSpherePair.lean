/-
The two-point world sheet on the round sphere.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.DefectTQFT.FRS.PolarCap
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Manifold.Orientation.ModelChange

/-!
# The round sphere as a world sheet

The round sphere, charted over the half-plane and oriented by the outward normal, with a bulk
insertion at each pole, germ `-∂x` at the north and `∂x` at the south pole, is a world sheet.
The reflection in the plane `y = 0` reverses it and fixes both germs; with it two round spheres
lie over the sheet, at the heights `1` and `-1`.

## Main definitions

* `DefectTQFT.RoundSheets.flip`: the reflection of the sphere.
* `DefectTQFT.RoundSheets.spherePair φ hφ`: the sphere with two bulk insertions.
* `DefectTQFT.RoundSheets.incl`, `DefectTQFT.RoundSheets.doubleSurface`: the two spheres over it.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

universe w v u

namespace DefectTQFT.RoundSheets

/-- The reflection of space in the plane `y = 0`. -/
def spaceFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection

theorem det_spaceFlip : LinearMap.det (spaceFlip.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
  exact h1

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The reflection of the sphere in the plane `y = 0`. -/
def flip : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2 where
  toEquiv := Manifold.sphereEquiv spaceFlip
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) spaceFlip).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) spaceFlip.symm).of_le le_top

theorem reverses_flip : (ClosedOrientedManifold.sphere 2).orientation.Reverses
    (ClosedOrientedManifold.sphere 2).orientation flip := by
  have h : (Manifold.sphereOrientation 2).Reverses (Manifold.sphereOrientation 2)
      (Manifold.sphereEquiv spaceFlip) := by
    rw [Manifold.reverses_sphereEquiv_iff, det_spaceFlip]
    norm_num
  exact h

theorem spaceFlip_toE3 (p : ℝ × ℝ × ℝ) : spaceFlip (toE3 p) = toE3 (p.1, -p.2.1, p.2.2) := by
  unfold spaceFlip
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [toE3_apply, EuclideanSpace.inner_single_left]; ring

theorem flip_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    flip (ofSpace p) = ofSpace (p.1, -p.2.1, p.2.2) := by
  have hq : sqLength (p.1, -p.2.1, p.2.2) = sqLength p := by simp [sqLength]
  refine Subtype.ext ?_
  change spaceFlip (ofSpace p).1 = _
  rw [val_ofSpace hp, val_ofSpace (hq.symm ▸ hp), hq, map_smul, spaceFlip_toE3]

/-- The round sphere charted over the half-plane. -/
abbrev Sheet : Type := Manifold.OverHalfSpace 2 S2

/-- The identity of the sphere, as a map to the sphere charted over the half-plane. -/
def toSheet : S2 ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ Sheet := Manifold.OverHalfSpace.diffeomorph 2 S2 ∞

/-- The outward orientation of the sphere over the half-plane. -/
def sheetOrientation : Manifold.Orientation (𝓡∂ 2) Sheet :=
  Manifold.OverHalfSpace.orientation 2 (ClosedOrientedManifold.sphere 2).orientation

theorem preserves_toSheet :
    (ClosedOrientedManifold.sphere 2).orientation.Preserves sheetOrientation toSheet :=
  Manifold.ModelChange.preserves_equiv _ _ _

theorem reverses_toSheet_flip :
    (ClosedOrientedManifold.sphere 2).orientation.Reverses sheetOrientation (toSheet ∘ flip) :=
  fun x => Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_neg_neg_iff.2 preserves_toSheet (flip x)) (reverses_flip x)
    (toSheet.mdifferentiable (by simp) _) (flip.mdifferentiable (by simp) _)

theorem notMem_boundary_sheet (x : Sheet) : x ∉ (𝓡∂ 2).boundary Sheet := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
  simp

/-- The pole on the side `b`. -/
def polePt (b : Bool) : S2 := polarCap b (0, 0, heightSign b)

theorem polePt_eq (b : Bool) : polePt b = ofSpace (0, 0, 2 * heightSign b) := by
  cases b <;> norm_num [polePt, polarCap, shifted, heightSign]

theorem sqLength_polePt_pos (b : Bool) : 0 < sqLength (shifted b (0, 0, heightSign b)) :=
  sqLength_shifted_pos b (inHemisphere_pole b)

theorem flip_polePt (b : Bool) : flip (polePt b) = polePt b := by
  refine (flip_ofSpace (sqLength_polePt_pos b)).trans ?_
  simp [polePt, polarCap, shifted]

theorem polePt_injective : Function.Injective polePt := fun _ _ h =>
  (polarCap_injective (inHemisphere_pole _) (inHemisphere_pole _) h).1

/-- A vector of space, as a tangent vector at the pole on the side `b`. -/
def poleVec (b : Bool) (v : ℝ × ℝ × ℝ) : TangentSpace (𝓡 2) (polePt b) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (shifted b (0, 0, heightSign b)) v

theorem poleVec_eq (b : Bool) (v : ℝ × ℝ × ℝ) :
    poleVec b v = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) v :=
  (mfderiv_polarCap b (sqLength_polePt_pos b) v).symm

/-- A map of the sphere that is a linear map `L` of space seen through the radial projection has
`L` as differential. -/
theorem mfderiv_of_linear {F : S2 → S2} (hF : ContMDiff (𝓡 2) (𝓡 2) ∞ F)
    (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (h : ∀ p, 0 < sqLength p → F (ofSpace p) = ofSpace (L p)) {q : ℝ × ℝ × ℝ}
    (hq : 0 < sqLength q) (hLq : 0 < sqLength (L q)) (v : ℝ × ℝ × ℝ) :
    mfderiv (𝓡 2) (𝓡 2) F (ofSpace q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (L q) (L v) := by
  have hd := (contMDiffAt_ofSpace hq).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := mfderiv_comp_apply q (hF.mdifferentiable (by simp) _) hd v
  have he : (F ∘ ofSpace) =ᶠ[𝓝 q] (ofSpace ∘ L) :=
    (isOpen_sqLength_pos.eventually_mem hq).mono fun r hr => h r hr
  rw [he.mfderiv_eq] at h1
  refine h1.symm.trans ((mfderiv_comp_apply q
    ((contMDiffAt_ofSpace hLq).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    L.differentiableAt.mdifferentiableAt _).trans ?_)
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

/-- At a pole the reflection acts on tangent vectors as on space. -/
theorem mfderiv_flip_poleVec (b : Bool) (v : ℝ × ℝ × ℝ) :
    mfderiv (𝓡 2) (𝓡 2) flip (polePt b) (poleVec b v) = poleVec b (v.1, -v.2.1, v.2.2) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hp : 0 < sqLength (shifted b (0, 0, heightSign b)) := sqLength_polePt_pos b
  have hL : L (shifted b (0, 0, heightSign b)) = shifted b (0, 0, heightSign b) := by
    simp [L, shifted]
  refine (mfderiv_of_linear flip.contMDiff L (fun p hp' => flip_ofSpace hp') hp (by rw [hL]; exact hp) v).trans ?_
  rw [hL]
  rfl

/-- A vector at a pole of the sheet. -/
def sheetVec (b : Bool) (v : ℝ × ℝ × ℝ) : TangentSpace (𝓡∂ 2) (toSheet (polePt b)) :=
  mfderiv (𝓡 2) (𝓡∂ 2) toSheet (polePt b) (poleVec b v)

theorem isPositivePair_sheetVec {b : Bool} {v w : ℝ × ℝ × ℝ}
    (h : 0 < RibbonGraphB.det3 (shifted b (0, 0, heightSign b)) v w) :
    IsPositivePair sheetOrientation (toSheet (polePt b)) (sheetVec b v) (sheetVec b w) := by
  obtain ⟨hn, β, hβ, ho⟩ := positive_basis_ofSpace (sqLength_polePt_pos b) h
  obtain ⟨A, hA, hAo⟩ := preserves_toSheet (polePt b)
  refine ⟨β.map A, fun i => ?_, ?_⟩
  · refine ((Module.Basis.map_apply β A i).trans (hA (β i))).trans ?_
    rw [hβ]
    generalize Fin.cast _ i = j
    fin_cases j <;> rfl
  · refine ((Module.Basis.orientation_map β A).trans (congrArg _ ho)).trans (Eq.trans ?_ hAo)
    exact (DFunLike.congr_fun (Orientation.reindex_refl ℝ _) _).symm

theorem sheetVec_ne_zero {b : Bool} {v w : ℝ × ℝ × ℝ}
    (h : 0 < RibbonGraphB.det3 (shifted b (0, 0, heightSign b)) v w) : sheetVec b w ≠ 0 := by
  obtain ⟨β, hβ, -⟩ := isPositivePair_sheetVec h
  intro h0
  have h1 := β.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1)
  rw [hβ] at h1
  exact h1 (by simpa using h0)

theorem det3_germ (b : Bool) : 0 < RibbonGraphB.det3 (shifted b (0, 0, heightSign b))
    (0, 1, 0) (-heightSign b, 0, 0) := by
  cases b <;> norm_num [RibbonGraphB.det3, shifted, heightSign]

theorem det3_germ_neg (b : Bool) : 0 < RibbonGraphB.det3 (shifted b (0, 0, heightSign b))
    (-heightSign b, 0, 0) (0, -1, 0) := by
  cases b <;> norm_num [RibbonGraphB.det3, shifted, heightSign]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool → C}

/-- The round sphere with the bulk fields `φ b` at the poles, `b = true` for the north one, with
germ `-∂x` at the north and `∂x` at the south pole. -/
def spherePair (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    WorldSheet k A where
  carrier := Sheet
  orientation := sheetOrientation
  Bulk := Bool
  bulkPt b := toSheet (polePt b)
  bulkPt_interior _ := BoundarylessManifold.isInteriorPoint
  bulkPt_injective := toSheet.injective.comp polePt_injective
  bulkVec b := sheetVec b (-heightSign b, 0, 0)
  bulkVec_ne_zero b := sheetVec_ne_zero (det3_germ b)
  bulkLeft := l
  bulkRight := r
  bulkField := φ
  bulkField_mem := hφ
  Bdry := Empty
  bdryPt := Empty.elim
  bdryPt_boundary b := b.elim
  bdryPt_injective b := b.elim
  bdryVec b := b.elim
  bdryVec_ne_zero b := b.elim
  bdryVec_tangent b := b.elim
  bdryColour := Empty.elim
  bdrySource := Empty.elim
  bdryTarget := Empty.elim
  bdryField b := b.elim
  bdryField_mem b := b.elim
  segmentLabel x := absurd x.2.1 (notMem_boundary_sheet x.1)
  isLocallyConstant_segmentLabel := IsLocallyConstant.iff_eventually_eq _ |>.2 fun x =>
    absurd x.2.1 (notMem_boundary_sheet x.1)
  segmentLabel_near b := b.elim

/-- The two spheres over the sheet. -/
def incl : C(S2 ⊕ S2, Sheet × ℝ) where
  toFun := Sum.elim (fun p => (toSheet p, 1)) fun p => (toSheet (flip p), -1)
  continuous_toFun := (toSheet.continuous.prodMk continuous_const).sumElim
    ((toSheet.continuous.comp flip.continuous).prodMk continuous_const)

theorem contMDiff_incl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ incl :=
  (toSheet.contMDiff.prodMk contMDiff_const).sumElim
    ((toSheet.contMDiff.comp flip.contMDiff).prodMk contMDiff_const)

theorem injective_mfderiv_incl (s : S2 ⊕ S2) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) incl s) := by
  have hd := (contMDiff_incl.mdifferentiable (by simp)) s
  have hfst : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (Prod.fst ∘ incl) s) := by
    rcases s with p | p
    · rw [← Manifold.mfderiv_comp_inl]
      exact ((toSheet.isLocalDiffeomorph p).bijective_mfderiv (by simp)).1
    · rw [← Manifold.mfderiv_comp_inr]
      exact (((flip.trans toSheet).isLocalDiffeomorph p).bijective_mfderiv (by simp)).1
  intro v w h
  refine hfst ?_
  rw [mfderiv_comp s mdifferentiableAt_fst hd, mfderiv_fst]
  exact congrArg Prod.fst h

/-- The two spheres with the colours `U` above and `V` below at their poles. -/
def doubleSurface (l r : Bool → C) : DecoratedSurface C :=
  (polarSphere false l).sum (polarSphere false r)

instance : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := by
  have : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
  refine ⟨fun a b => sub_eq_zero.1 ?_⟩
  exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 _
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem preservesAt_fst_inl (p : S2) :
    ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).orientation.PreservesAt
      sheetOrientation (fun y => (incl y).1) (Sum.inl p) := by
  obtain ⟨L, hL, ho⟩ := preserves_toSheet p
  exact ⟨L, fun v => (hL v).trans (DFunLike.congr_fun
    (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ 2) (M := S2) (M' := S2)
      (fun y => (incl y).1) p) v), ho⟩

theorem preservesAt_fst_inr (p : S2) :
    ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).orientation.PreservesAt
      (-sheetOrientation) (fun y => (incl y).1) (Sum.inr p) := by
  obtain ⟨L, hL, ho⟩ := reverses_toSheet_flip p
  exact ⟨L, fun v => (hL v).trans (DFunLike.congr_fun
    (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ 2) (M := S2) (M' := S2)
      (fun y => (incl y).1) p) v), ho⟩

theorem mfderiv_fst_inl (b : Bool) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inl (polePt b)) (poleVec b (0, 1, 0)) =
      sheetVec b (0, 1, 0) := by
  exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ 2) (M := S2) (M' := S2)
    (fun y => (incl y).1) (polePt b)) (poleVec b (0, 1, 0))).symm

theorem mfderiv_fst_inr (b : Bool) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inr (polePt b)) (poleVec b (0, 1, 0)) =
      sheetVec b (0, -1, 0) := by
  refine (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ 2) (M := S2) (M' := S2)
    (fun y => (incl y).1) (polePt b)) (poleVec b (0, 1, 0))).symm.trans ?_
  refine (mfderiv_comp_apply _ (toSheet.mdifferentiable (by simp) _)
    (flip.mdifferentiable (by simp) _) _).trans ?_
  rw [mfderiv_flip_poleVec]
  show mfderiv (𝓡 2) (𝓡∂ 2) toSheet (flip (polePt b)) _ = _
  rw [flip_polePt]
  rfl

theorem mfderiv_polarCap_inl (b : Bool) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inl (polePt b))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0)) =
      sheetVec b (0, 1, 0) :=
  (congrArg (fun x => mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inl (polePt b)) x)
    (poleVec_eq b (0, 1, 0)).symm).trans (mfderiv_fst_inl b)

theorem mfderiv_polarCap_inr (b : Bool) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inr (polePt b))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0)) =
      sheetVec b (0, -1, 0) :=
  (congrArg (fun x => mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inr (polePt b)) x)
    (poleVec_eq b (0, 1, 0)).symm).trans (mfderiv_fst_inr b)

theorem isPositivePair_above (b : Bool) : IsPositivePair sheetOrientation (toSheet (polePt b))
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inl (polePt b))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0)))
    (sheetVec b (-heightSign b, 0, 0)) :=
  (mfderiv_polarCap_inl b).symm ▸ isPositivePair_sheetVec (det3_germ b)

theorem isPositivePair_below (b : Bool) : IsPositivePair sheetOrientation (toSheet (polePt b))
    (sheetVec b (-heightSign b, 0, 0))
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inr (polePt b))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0))) :=
  (mfderiv_polarCap_inr b).symm ▸ isPositivePair_sheetVec (det3_germ_neg b)

theorem tangentCoord_below (b : Bool) :
    tangentCoord (p := toSheet (polePt b))
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inr (polePt b))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0))) =
      -(1 : ℝ) • tangentCoord (p := toSheet (polePt b))
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) (Sum.inl (polePt b))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0))) := by
  refine (congrArg tangentCoord (mfderiv_polarCap_inr b)).trans (Eq.trans ?_
    (congrArg (fun x => -(1 : ℝ) • tangentCoord x) (mfderiv_polarCap_inl b)).symm)
  have h : sheetVec b (0, -1, 0) = (-1 : ℝ) • sheetVec b (0, 1, 0) := by
    rw [show ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • (0, 1, 0) by simp]
    simp only [sheetVec, poleVec]
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  exact congrArg tangentCoord h

end DefectTQFT.RoundSheets

end
