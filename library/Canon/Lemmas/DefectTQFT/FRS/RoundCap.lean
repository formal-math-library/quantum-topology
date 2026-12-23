/-
Space coordinates on the round sphere charted over the half-plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Coordinates on the round world sheet

The radial projection from space onto the round sphere charted over the half-plane, its inverse
`coord` on the unit sphere, and their behaviour on orientations.

## Main definitions

* `DefectTQFT.RoundSheets.spaceMap`: the projection.
* `DefectTQFT.RoundSheets.coord`: the coordinates of a point.
-/

open scoped Manifold ContDiff Topology
open BordismB Set DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

namespace DefectTQFT.RoundSheets

/-- The radial projection onto the sphere charted over the half-plane. -/
def spaceMap (p : ℝ × ℝ × ℝ) : Sheet :=
  toSheet (ofSpace p)

/-- The point of space of a point of the sphere. -/
def spacePoint (x : S2) : ℝ × ℝ × ℝ :=
  (x.1 0, x.1 1, x.1 2)

/-- The coordinates of a point of the sphere charted over the half-plane. -/
def coord (x : Sheet) : ℝ × ℝ × ℝ :=
  spacePoint (toSheet.symm x)

theorem toE3_spacePoint (x : S2) : toE3 (spacePoint x) = x.1 := by
  ext i
  fin_cases i <;> rfl

theorem sqLength_spacePoint (x : S2) : sqLength (spacePoint x) = 1 := by
  have h : ‖toE3 (spacePoint x)‖ = 1 := by
    rw [toE3_spacePoint]
    exact mem_sphere_zero_iff_norm.1 x.2
  rwa [norm_toE3, Real.sqrt_eq_one] at h

theorem ofSpace_spacePoint (x : S2) : ofSpace (spacePoint x) = x :=
  Subtype.ext ((val_ofSpace_of_sqLength (sqLength_spacePoint x)).trans (toE3_spacePoint x))

theorem sqLength_coord (x : Sheet) : sqLength (coord x) = 1 :=
  sqLength_spacePoint _

theorem spaceMap_coord (x : Sheet) : spaceMap (coord x) = x :=
  (congrArg toSheet (ofSpace_spacePoint _)).trans (toSheet.apply_symm_apply x)

theorem coord_spaceMap {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) : coord (spaceMap p) = p :=
  toE3_injective <| (toE3_spacePoint _).trans <|
    (congrArg Subtype.val (toSheet.symm_apply_apply (ofSpace p))).trans
      (val_ofSpace_of_sqLength hp)

theorem spaceMap_injOn {p q : ℝ × ℝ × ℝ} (hp : sqLength p = 1) (hq : sqLength q = 1)
    (h : spaceMap p = spaceMap q) : p = q :=
  ofSpace_injOn hp hq (toSheet.injective h)

theorem range_coord : range coord = {p | sqLength p = 1} :=
  Subset.antisymm (range_subset_iff.2 sqLength_coord) fun p hp => ⟨spaceMap p, coord_spaceMap hp⟩

theorem coord_injective : Function.Injective coord := fun x y h => by
  rw [← spaceMap_coord x, h, spaceMap_coord]

/-- The projection is smooth away from the origin. -/
theorem contMDiffAt_spaceMap {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ spaceMap p :=
  toSheet.contMDiff.contMDiffAt.comp p (contMDiffAt_ofSpace hp)

theorem mfderiv_spaceMap {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p v =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (ofSpace p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v) :=
  mfderiv_comp_apply p (toSheet.mdifferentiable (by simp) _)
    ((contMDiffAt_ofSpace hp).mdifferentiableAt (by simp)) v

/-- Vectors with positive determinant after the point go to a positive pair. -/
theorem isPositivePair_spaceMap {q v w : ℝ × ℝ × ℝ} (hq : 0 < sqLength q)
    (h : 0 < RibbonGraphB.det3 q v w) :
    IsPositivePair sheetOrientation (spaceMap q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap q v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap q w) := by
  obtain ⟨hn, β, hβ, ho⟩ := positive_basis_ofSpace hq h
  obtain ⟨A, hA, hAo⟩ := preserves_toSheet (ofSpace q)
  refine ⟨β.map A, fun i => ?_, ?_⟩
  · refine ((Module.Basis.map_apply β A i).trans (hA (β i))).trans ?_
    rw [hβ]
    generalize Fin.cast _ i = j
    fin_cases j
    · exact (mfderiv_spaceMap hq v).symm
    · exact (mfderiv_spaceMap hq w).symm
  · refine ((Module.Basis.orientation_map β A).trans (congrArg _ ho)).trans (Eq.trans ?_ hAo)
    exact (DFunLike.congr_fun (Orientation.reindex_refl ℝ _) _).symm

/-- The radial projection forgets positive factors. -/
theorem ofSpace_smul {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ofSpace (c • p) = ofSpace p := by
  have hs : sqLength (c • p) = c ^ 2 * sqLength p := by
    simp [sqLength]
    ring
  refine Subtype.ext ?_
  rw [val_ofSpace (by rw [hs]; positivity), val_ofSpace hp, hs, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hc.le, map_smul, smul_smul]
  congr 1
  field_simp

/-- The differential of the radial projection at `c • p` is the one at `p` divided by `c`. -/
theorem mfderiv_ofSpace_smul {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v : EuclideanSpace ℝ (Fin 2)) =
      (c • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (c • p) v :) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := c • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)
  have hq : 0 < sqLength (c • p) := by
    simp [sqLength] at hp ⊢
    nlinarith [mul_pos (mul_pos hc hc) hp]
  have he : ofSpace =ᶠ[𝓝 p] ofSpace ∘ L :=
    (isOpen_sqLength_pos.eventually_mem hp).mono fun r hr => (ofSpace_smul hc hr).symm
  rw [he.mfderiv_eq]
  have h := mfderiv_comp_apply p
    (f := L) (g := ofSpace) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓡 2)
    ((contMDiffAt_ofSpace hq).mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact h.trans (map_smul _ c v)

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem contMDiff_spacePoint : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ spacePoint := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun x : S2 => (x.1 : _)) :=
    contMDiff_coe_sphere
  have h2 : ContDiff ℝ ∞ (fun e : EuclideanSpace ℝ (Fin 3) => (e 0, e 1, e 2)) := by fun_prop
  exact h2.contMDiff.comp h

theorem contMDiff_coord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ coord :=
  contMDiff_spacePoint.comp toSheet.symm.contMDiff

/-- The coordinates undo the differential of the projection on tangent vectors. -/
theorem mfderiv_coord_spaceMap {p v : ℝ × ℝ × ℝ} (hp : sqLength p = 1)
    (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord (spaceMap p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p v) = v := by
  have hp0 : 0 < sqLength p := hp ▸ one_pos
  let R : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun r => (Real.sqrt (sqLength r))⁻¹ • r
  have he : coord ∘ spaceMap =ᶠ[𝓝 p] R :=
    (isOpen_sqLength_pos.eventually_mem hp0).mono fun r hr => toE3_injective <| by
      simp only [Function.comp_apply, R, coord, spaceMap]
      rw [toE3_spacePoint, toSheet.symm_apply_apply, val_ofSpace hr, map_smul]
  refine (mfderiv_comp_apply p (contMDiff_coord.mdifferentiable (by simp) _)
    ((contMDiffAt_spaceMap hp0).mdifferentiableAt (by simp)) v).symm.trans ?_
  rw [he.mfderiv_eq, mfderiv_eq_fderiv]
  suffices key : fderiv ℝ R p v = v from key
  have h1 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.snd
  obtain ⟨L, hL, hLv⟩ : ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt sqLength L p ∧ L v = 0 := by
    refine ⟨_, ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2), ?_⟩
    simp
    linarith
  have hs := ((hasDerivAt_inv (Real.sqrt_pos.2 hp0).ne').comp_hasFDerivAt p
    (hL.sqrt hp0.ne')).smul (hasFDerivAt_id (𝕜 := ℝ) p)
  rw [(show HasFDerivAt R _ p from hs).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, hLv]
  simp [hp]

/-- A positive pair of the sheet has positive determinant after its point in coordinates. -/
theorem det3_coord {x : Sheet} {u v : TangentSpace (𝓡∂ 2) x}
    (h : IsPositivePair sheetOrientation x u v) :
    0 < RibbonGraphB.det3 (coord x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x u)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x v) := by
  set p := coord x with hpdef
  obtain ⟨a, hadef⟩ : ∃ a : ℝ × ℝ × ℝ,
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x u : ℝ × ℝ × ℝ) = a := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ × ℝ × ℝ,
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x v : ℝ × ℝ × ℝ) = b := ⟨_, rfl⟩
  refine lt_of_lt_of_eq ?_ (congrArg₂ (RibbonGraphB.det3 p) hadef hbdef).symm
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p :=
    (contMDiffAt_spaceMap (sqLength_coord x ▸ one_pos)).mdifferentiableAt (by simp)
  -- the differential of the coordinates is injective, the projection being a left inverse
  have hleft : ∀ w : TangentSpace (𝓡∂ 2) x, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x w) : EuclideanSpace ℝ (Fin 2)) = w := fun w => by
    refine (mfderiv_comp_apply x hd (contMDiff_coord.mdifferentiable (by simp) x) w).symm.trans ?_
    rw [show spaceMap ∘ coord = id from funext spaceMap_coord, mfderiv_id]
    rfl
  have horth : ∀ w : TangentSpace (𝓡∂ 2) x,
      let c : ℝ × ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) coord x w
      p.1 * c.1 + p.2.1 * c.2.1 + p.2.2 * c.2.2 = 0 := fun w => by
    have h1 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      hasFDerivAt_snd.fst
    have h3 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      hasFDerivAt_snd.snd
    have hL : HasFDerivAt sqLength _ p := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
    have hcomp := mfderiv_comp_apply x hL.differentiableAt.mdifferentiableAt
      (contMDiff_coord.mdifferentiable (by simp) x) w
    rw [show sqLength ∘ coord = fun _ => (1 : ℝ) from funext sqLength_coord, mfderiv_const,
      mfderiv_eq_fderiv] at hcomp
    intro c
    have hcomp' : (0 : ℝ) = fderiv ℝ sqLength p c := hcomp
    rw [hL.fderiv] at hcomp'
    simp at hcomp'
    linarith
  rcases lt_trichotomy (RibbonGraphB.det3 p a b) 0 with hlt | heq | hgt
  · have hsw : 0 < RibbonGraphB.det3 p b a := by
      simp only [RibbonGraphB.det3] at hlt ⊢
      linarith
    have h' := isPositivePair_spaceMap (sqLength_coord x ▸ one_pos) hsw
    refine absurd ?_ h.not_swap
    obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation x
    obtain ⟨τ, -, hτ⟩ := exists_sign_isPositivePair sheetOrientation (spaceMap p)
    have := h'
    rw [← hadef, ← hbdef] at this
    rw [show spaceMap p = x from spaceMap_coord x] at this
    convert this using 1 <;> first | rfl | exact (hleft _).symm
  · obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation x
    have harea := (hσ u v).1 h
    have ha := horth u
    have hb := horth v
    simp only [hadef, hbdef] at ha hb
    have hs : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := sqLength_coord x
    simp only [RibbonGraphB.det3] at heq
    -- the cross product is orthogonal to both and has no component along the point
    have c1 : a.2.1 * b.2.2 - a.2.2 * b.2.1 = 0 := by
      linear_combination p.1 * heq - (a.2.1 * b.2.2 - a.2.2 * b.2.1) * hs +
        (p.2.1 * b.2.2 - p.2.2 * b.2.1) * ha + (p.2.2 * a.2.1 - p.2.1 * a.2.2) * hb
    have c2 : a.2.2 * b.1 - a.1 * b.2.2 = 0 := by
      linear_combination p.2.1 * heq - (a.2.2 * b.1 - a.1 * b.2.2) * hs +
        (p.2.2 * b.1 - p.1 * b.2.2) * ha + (p.1 * a.2.2 - p.2.2 * a.1) * hb
    have c3 : a.1 * b.2.1 - a.2.1 * b.1 = 0 := by
      linear_combination p.2.2 * heq - (a.1 * b.2.1 - a.2.1 * b.1) * hs +
        (p.1 * b.2.1 - p.2.1 * b.1) * ha + (p.2.1 * a.1 - p.1 * a.2.1) * hb
    have key : ∀ s t : ℝ, s • a = t • b → s = 0 := fun s t hst => by
      let F := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p
      have e := ((map_smul F s a).symm.trans (congrArg F hst)).trans (map_smul F t b)
      have e' : s • tangentCoord u = t • tangentCoord v := by
        unfold tangentCoord
        rw [← hleft u, ← hleft v]
        exact hadef ▸ hbdef ▸ e
      have h0 := congrArg (fun z => area z (tangentCoord v)) e'
      simp only [area, PiLp.smul_apply, smul_eq_mul] at h0
      simp only [area] at harea
      refine (mul_eq_zero.1 ?_).resolve_right (right_ne_zero_of_mul harea.ne')
      linear_combination h0
    have b1 := key b.1 a.1 (Prod.ext (by simp [mul_comm])
      (Prod.ext (by simp; linarith) (by simp; linarith)))
    have b2 := key b.2.1 a.2.1 (Prod.ext (by simp; linarith)
      (Prod.ext (by simp [mul_comm]) (by simp; linarith)))
    have b3 := key b.2.2 a.2.2 (Prod.ext (by simp; linarith)
      (Prod.ext (by simp; linarith) (by simp [mul_comm])))
    refine absurd ?_ h.right_ne_zero
    have hb0 : b = 0 := Prod.ext b1 (Prod.ext b2 b3)
    have := hleft v
    rw [hbdef, hb0] at this
    exact this.symm.trans (map_zero _)
  · exact hgt

end DefectTQFT.RoundSheets

end
