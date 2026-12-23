/-
The round sphere as the double of the disc, with the ball as its connecting manifold.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.DefectTQFT.FRS.Witnesses.Disc
import Canon.Lemmas.DefectTQFT.FRS.PolarCap
import Canon.Lemmas.DefectTQFT.FRS.PositiveFrames
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SphereCurve

/-!
# The double of the disc

The unit sphere of space lies over the closed unit disc by the projection `(x, y, z) ↦ (x, y)`,
with the height `z`; for the equation `1 - x² - y²` of the circle it is the double of the disc.

## Main definitions

* `DefectTQFT.FRS.DiscWitness.discDouble`: the double of the disc with three insertions.
* `DefectTQFT.FRS.DiscWitness.ballToSolid`: a model of the ball, as the connecting manifold.
-/

open CategoryTheory MonoidalCategory MonObj Module Manifold BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.RoundSphere
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS.DiscWitness

/-- The equation of the circle in the disc. -/
def discHeight (x : Disc) : ℝ :=
  1 - ‖x.val‖ ^ 2

theorem contMDiff_discHeight : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ discHeight := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => 1 - ‖y‖ ^ 2 :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  exact h.contMDiff.comp ClosedBall.contMDiff_val

theorem isBoundaryDefining_discHeight : IsBoundaryDefining discHeight where
  contMDiff := contMDiff_discHeight
  nonneg x := by
    have h := x.norm_val_le
    simp only [discHeight, sub_nonneg]
    exact pow_le_one₀ (norm_nonneg _) h
  eq_zero_iff x := by
    rw [ClosedBall.boundary_eq, Set.mem_ofPred_eq, discHeight, sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  mfderiv_ne_zero x hx h := by
    have hn : ‖x.val‖ = 1 := (ClosedBall.isBoundaryPoint_iff x).1 hx
    have hF : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => 1 - ‖y‖ ^ 2)
        (-(2 • innerSL ℝ x.val)) x.val :=
      ((hasFDerivAt_id x.val).norm_sq.const_sub 1).congr_fderiv (by ext; simp)
    have hc := (hF.hasMFDerivAt.comp x
      ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) discHeight x (discVector x x.val) =
        (-(2 • innerSL ℝ x.val)) (planeVector x (discVector x x.val)) :=
      DFunLike.congr_fun hc _
    rw [h, planeVector_discVector] at h1
    simp [hn] at h1
    exact absurd (show (0 : ℝ) = -2 from h1) (by norm_num)

/-- The projection of space to the horizontal plane. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

@[simp]
theorem planeProj_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    planeProj y i = y i.castSucc := by
  fin_cases i <;> simp [planeProj]

theorem norm_planeProj_le (p : S2) : ‖planeProj p.1‖ ≤ 1 := by
  have h : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp [Fin.sum_univ_three] at h
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2)]

/-- The point of the disc below a point of the sphere. -/
def sphereProj (p : S2) : Disc :=
  ClosedBall.mk (planeProj p.1) (norm_planeProj_le p)

theorem contMDiff_sphereVal :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun p : S2 => p.1) :=
  contMDiff_coe_sphere

theorem contMDiff_sphereProj : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ sphereProj :=
  ClosedBall.contMDiff_mk (planeProj.contDiff.contMDiff.comp contMDiff_sphereVal) norm_planeProj_le

/-- The height of a point of the sphere. -/
def sphereHeight (p : S2) : ℝ :=
  (p.1 : EuclideanSpace ℝ (Fin 3)) 2

theorem contMDiff_sphereHeight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ sphereHeight :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
    contMDiff_sphereVal

theorem planeVector_mfderiv_sphereProj (p : S2) (v : TangentSpace (𝓡 2) p) :
    planeVector (sphereProj p) (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj p v) =
      planeProj (CGP.spaceVector p v) := by
  have h1 := mfderiv_comp_apply p ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_sphereProj p).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply p (planeProj.differentiableAt.mdifferentiableAt)
    ((contMDiff_sphereVal p).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, planeProj.fderiv] at h2
  exact h1.symm.trans h2

theorem rateAlong_sphereHeight (p : S2) (v : TangentSpace (𝓡 2) p) :
    rateAlong sphereHeight p v = CGP.spaceVector p v 2 := by
  have h := mfderiv_comp_apply p
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
    ((contMDiff_sphereVal p).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- The sphere over the disc. -/
def discIncl : C(S2, Disc × ℝ) where
  toFun p := (sphereProj p, sphereHeight p)
  continuous_toFun := contMDiff_sphereProj.continuous.prodMk contMDiff_sphereHeight.continuous

theorem contMDiff_discIncl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ discIncl :=
  contMDiff_sphereProj.prodMk contMDiff_sphereHeight

theorem injective_discIncl : Function.Injective discIncl := fun p q h => by
  have h1 : planeProj p.1 = planeProj q.1 := congrArg (fun z : Disc × ℝ => z.1.val) h
  have h2 : sphereHeight p = sphereHeight q := congrArg Prod.snd h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h1
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h1
  · exact h2

theorem injective_mfderiv_discIncl (p : S2) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) discIncl p) := by
  intro v w h
  have hd := contMDiff_discIncl.mdifferentiable (by simp) p
  have e1 : mfderiv (𝓡 2) (𝓡∂ 2) sphereProj p v = mfderiv (𝓡 2) (𝓡∂ 2) sphereProj p w := by
    change mfderiv (𝓡 2) (𝓡∂ 2) (Prod.fst ∘ discIncl) p v =
      mfderiv (𝓡 2) (𝓡∂ 2) (Prod.fst ∘ discIncl) p w
    rw [mfderiv_comp p mdifferentiableAt_fst hd, mfderiv_fst]
    exact congrArg Prod.fst h
  have e2 : rateAlong sphereHeight p v = rateAlong sphereHeight p w := by
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Prod.snd ∘ discIncl) p v =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Prod.snd ∘ discIncl) p w
    rw [mfderiv_comp p mdifferentiableAt_snd hd, mfderiv_snd]
    exact congrArg Prod.snd h
  have e3 := congrArg (planeVector (sphereProj p)) e1
  rw [planeVector_mfderiv_sphereProj, planeVector_mfderiv_sphereProj] at e3
  rw [rateAlong_sphereHeight, rateAlong_sphereHeight] at e2
  refine CGP.spaceVector_injective p (PiLp.ext fun i => ?_)
  fin_cases i
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) e3
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) e3
  · exact e2

theorem range_discIncl : range discIncl = {z : Disc × ℝ | z.2 ^ 2 = discHeight z.1} := by
  ext ⟨x, t⟩
  have hx : ‖x.val‖ ^ 2 = x.val 0 ^ 2 + x.val 1 ^ 2 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity :
      (0 : ℝ) ≤ x.val 0 ^ 2 + x.val 1 ^ 2)]
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    have h : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp [Fin.sum_univ_three] at h
    change sphereHeight p ^ 2 = 1 - ‖planeProj p.1‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq]
    simp [sphereHeight, Fin.sum_univ_two]
    linarith
  · intro h
    change t ^ 2 = 1 - ‖x.val‖ ^ 2 at h
    have hq : sqLength (x.val 0, x.val 1, t) = 1 := by
      simp only [sqLength]
      linarith
    refine ⟨ofSpace (x.val 0, x.val 1, t), Prod.ext (ClosedBall.ext ?_) ?_⟩
    · change planeProj (ofSpace _).1 = x.val
      rw [val_ofSpace_of_sqLength hq]
      ext i
      fin_cases i <;> simp [toE3_apply]
    · change (ofSpace _).1 2 = t
      rw [val_ofSpace_of_sqLength hq]
      simp [toE3_apply]

/-- A tangent vector of space at a point of the sphere, as a vector of the sphere. -/
def sphereVec (q v : ℝ × ℝ × ℝ) : TangentSpace (𝓡 2) (ofSpace q) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v

theorem spaceVector_sphereVec {q v : ℝ × ℝ × ℝ} (hq : sqLength q = 1)
    (hv : q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2 = 0) :
    CGP.spaceVector (ofSpace q) (sphereVec q v) = toE3 v := by
  rw [sphereVec, spaceVector_mfderiv_ofSpace (hq.symm ▸ one_pos), hv, hq]
  simp

theorem planeVector_sphereVec {q v : ℝ × ℝ × ℝ} (hq : sqLength q = 1)
    (hv : q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2 = 0) :
    planeVector (sphereProj (ofSpace q))
        (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj (ofSpace q) (sphereVec q v)) = !₂[v.1, v.2.1] := by
  rw [planeVector_mfderiv_sphereProj, spaceVector_sphereVec hq hv]
  ext i
  fin_cases i <;> simp [toE3_apply]

/-- The images in the disc of two vectors of the sphere with positive area form a positive
pair. -/
theorem isPositivePair_sphereVec {q v w : ℝ × ℝ × ℝ} (hq : sqLength q = 1)
    (hv : q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2 = 0)
    (hw : q.1 * w.1 + q.2.1 * w.2.1 + q.2.2 * w.2.2 = 0)
    (h : 0 < v.1 * w.2.1 - v.2.1 * w.1) :
    IsPositivePair (ClosedBall.orientation 2) (sphereProj (ofSpace q))
      (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj (ofSpace q) (sphereVec q v))
      (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj (ofSpace q) (sphereVec q w)) := by
  rw [isPositivePair_iff, planeVector_sphereVec hq hv, planeVector_sphereVec hq hw]
  simpa [area] using h

/-- Vectors of the disc with opposite images in the plane have opposite coordinates. -/
theorem tangentCoord_eq_neg {p p' : Disc} (hp : p = p') {v : TangentSpace (𝓡∂ 2) p}
    {w : TangentSpace (𝓡∂ 2) p'} (h : planeVector p v = -planeVector p' w) :
    tangentCoord v = -(1 : ℝ) • tangentCoord w := by
  subst hp
  have h1 : planeVector p v = planeVector p ((-1 : ℝ) • w) := by
    rw [h]
    exact ((map_smul _ _ _).trans (neg_one_smul ℝ _)).symm
  rw [(ClosedBall.bijective_mfderiv_val p).1 h1]
  rfl

theorem upper_orientation_disc (s : S2) (hs : 0 < sphereHeight s) :
    (ClosedOrientedManifold.sphere 2).orientation.PreservesAt (ClosedBall.orientation 2)
      sphereProj s := by
  obtain ⟨⟨x, y, z⟩, hq, rfl⟩ : ∃ q, sqLength q = 1 ∧ ofSpace q = s := by
    have h : ‖(s.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp [Fin.sum_univ_three] at h
    have hq : sqLength (s.1 0, s.1 1, s.1 2) = 1 := h
    exact ⟨_, hq, Subtype.ext (by
      rw [val_ofSpace_of_sqLength hq]; ext i; fin_cases i <;> simp [toE3_apply])⟩
  have hz : 0 < z := by
    simpa [sphereHeight, val_ofSpace_of_sqLength hq, toE3_apply] using hs
  have hdet : RibbonGraphB.det3 (x, y, z) (1, 0, -(x / z)) (0, 1, -(y / z)) = 1 / z := by
    have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hq
    simp only [RibbonGraphB.det3]
    field_simp
    linarith
  obtain ⟨hn, b, hb, ho⟩ := positive_basis_ofSpace (hq.symm ▸ one_pos : 0 < sqLength (x, y, z))
    (hdet ▸ one_div_pos.2 hz)
  refine (preservesAt_of_pair (f := sphereProj) b ho hb).1 ?_
  exact isPositivePair_sphereVec hq (by simp [mul_div_cancel₀ _ hz.ne']) (by simp [mul_div_cancel₀ _ hz.ne'])
    (by simp)

theorem lower_orientation_disc (s : S2) (hs : sphereHeight s < 0) :
    (ClosedOrientedManifold.sphere 2).orientation.PreservesAt (-ClosedBall.orientation 2)
      sphereProj s := by
  obtain ⟨⟨x, y, z⟩, hq, rfl⟩ : ∃ q, sqLength q = 1 ∧ ofSpace q = s := by
    have h : ‖(s.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp [Fin.sum_univ_three] at h
    have hq : sqLength (s.1 0, s.1 1, s.1 2) = 1 := h
    exact ⟨_, hq, Subtype.ext (by
      rw [val_ofSpace_of_sqLength hq]; ext i; fin_cases i <;> simp [toE3_apply])⟩
  have hz : z < 0 := by
    simpa [sphereHeight, val_ofSpace_of_sqLength hq, toE3_apply] using hs
  have hdet : RibbonGraphB.det3 (x, y, z) (0, 1, -(y / z)) (1, 0, -(x / z)) = -(1 / z) := by
    have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hq
    rw [show RibbonGraphB.det3 (x, y, z) (0, 1, -(y / z)) (1, 0, -(x / z)) =
      -((x ^ 2 + y ^ 2 + z ^ 2) / z) by simp only [RibbonGraphB.det3]; field_simp; ring, hsum]
  obtain ⟨hn, b, hb, ho⟩ := positive_basis_ofSpace (hq.symm ▸ one_pos : 0 < sqLength (x, y, z))
    (hdet ▸ neg_pos.2 (one_div_neg.2 hz))
  refine (preservesAt_of_pair (f := sphereProj) b ho hb).2 ?_
  exact isPositivePair_sphereVec hq (by simp [mul_div_cancel₀ _ hz.ne]) (by simp [mul_div_cancel₀ _ hz.ne])
    (by simp)

theorem sphereVec_ne_zero {q v : ℝ × ℝ × ℝ} (hq : sqLength q = 1)
    (hv : q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2 = 0) (h0 : v ≠ 0) : sphereVec q v ≠ 0 :=
  fun h => h0 (toE3_injective (by rw [← spaceVector_sphereVec hq hv, h, map_zero, map_zero]))

variable {C : Type u}

/-- The place of a mark of the double of the disc: the two poles of the axis, `inl`, and the two
ends of the first axis, `inr`. -/
def markPlace : Bool ⊕ Bool → ℝ × ℝ × ℝ
  | .inl b => (0, 0, if b then 1 else -1)
  | .inr b => (if b then 1 else -1, 0, 0)

/-- The framing of a mark of the double of the disc. -/
def markFrame : Bool ⊕ Bool → ℝ × ℝ × ℝ
  | .inl b => (0, if b then -1 else 1, 0)
  | .inr b => (0, 0, if b then 1 else -1)

theorem sqLength_markPlace (a : Bool ⊕ Bool) : sqLength (markPlace a) = 1 := by
  rcases a with b | b <;> cases b <;> simp [markPlace, sqLength]

theorem dot_markFrame (a : Bool ⊕ Bool) :
    (markPlace a).1 * (markFrame a).1 + (markPlace a).2.1 * (markFrame a).2.1 +
      (markPlace a).2.2 * (markFrame a).2.2 = 0 := by
  rcases a with b | b <;> cases b <;> simp [markPlace, markFrame]

/-- The marks of the double of the disc, coloured by `c`. -/
def discMark (c : Bool ⊕ Bool → C) (a : Bool ⊕ Bool) :
    MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := ofSpace (markPlace a)
  positive := false
  vec := sphereVec (markPlace a) (markFrame a)
  vec_ne_zero := sphereVec_ne_zero (sqLength_markPlace a) (dot_markFrame a) (by
    rcases a with b | b <;> cases b <;> simp [markFrame])
  colour := c a

theorem discMark_pt_injective (c : Bool ⊕ Bool → C) :
    Function.Injective fun a => (discMark c a).pt := fun a a' h => by
  have h1 := ofSpace_injOn (sqLength_markPlace a) (sqLength_markPlace a') h
  rcases a with b | b <;> rcases a' with b' | b' <;> cases b <;> cases b' <;>
    simp [markPlace] at h1 ⊢ <;> norm_num at h1

/-- The round sphere with the four marks. -/
def discSurface (c : Bool ⊕ Bool → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := range (discMark c)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
    rw [discMark_pt_injective c h]

theorem discIncl_markPlace (a : Bool ⊕ Bool) :
    discIncl (ofSpace (markPlace a)) = (match a with
      | .inl _ => ClosedBall.mk 0 (by simp)
      | .inr b => diameterEnd b, (markPlace a).2.2) := by
  refine Prod.ext (ClosedBall.ext ?_) ?_
  · change planeProj (ofSpace _).1 = _
    rw [val_ofSpace_of_sqLength (sqLength_markPlace a)]
    rcases a with b | b <;> ext i <;> fin_cases i <;>
      simp [toE3_apply, markPlace, val_diameterEnd]
  · change (ofSpace _).1 2 = _
    rw [val_ofSpace_of_sqLength (sqLength_markPlace a)]
    simp [toE3_apply]

theorem sphereHeight_discMark (c : Bool ⊕ Bool → C) (a : Bool ⊕ Bool) :
    sphereHeight (discMark c a).pt = (markPlace a).2.2 :=
  congrArg Prod.snd (discIncl_markPlace a)

theorem planeVector_discMark (c : Bool ⊕ Bool → C) (a : Bool ⊕ Bool) :
    planeVector (sphereProj (discMark c a).pt)
        (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj (discMark c a).pt (discMark c a).vec) =
      !₂[(markFrame a).1, (markFrame a).2.1] :=
  planeVector_sphereVec (sqLength_markPlace a) (dot_markFrame a)

theorem rateAlong_discMark (c : Bool ⊕ Bool → C) (a : Bool ⊕ Bool) :
    rateAlong sphereHeight (discMark c a).pt (discMark c a).vec = (markFrame a).2.2 := by
  rw [rateAlong_sphereHeight]
  change CGP.spaceVector _ (sphereVec _ _) 2 = _
  rw [spaceVector_sphereVec (sqLength_markPlace a) (dot_markFrame a)]
  simp [toE3_apply]

/-- A vector of the disc has one image, wherever its point is written. -/
theorem planeVector_congr {p p' : Disc} (h : p = p') (v : EuclideanSpace ℝ (Fin 2)) :
    planeVector p v = planeVector p' v := by
  subst h
  rfl

theorem sphereProj_discMark (c : Bool ⊕ Bool → C) (b : Bool) :
    sphereProj (discMark c (.inl b)).pt = ClosedBall.mk 0 (by simp) ∧
      sphereProj (discMark c (.inr b)).pt = diameterEnd b :=
  ⟨congrArg Prod.fst (discIncl_markPlace (.inl b)),
    congrArg Prod.fst (discIncl_markPlace (.inr b))⟩

/-- The marks over the centre. -/
theorem marks_bulk_disc (c : Bool ⊕ Bool → C) (U V : C) (above : Bool)
    (hU : c (.inl true) = U) (hV : c (.inl false) = V) :
    ∃ m ∈ range (discMark c),
      discIncl m.pt = (ClosedBall.mk 0 (by simp),
        (if above then 1 else -1) * Real.sqrt (discHeight (ClosedBall.mk 0 (by simp)))) ∧
      m.positive = false ∧ m.colour = (if above then U else V) ∧
      if above then IsPositivePair (ClosedBall.orientation 2) (ClosedBall.mk 0 (by simp))
          (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj m.pt m.vec)
          (discVector _ (EuclideanSpace.single 0 1))
        else IsPositivePair (ClosedBall.orientation 2) (ClosedBall.mk 0 (by simp))
          (discVector _ (EuclideanSpace.single 0 1))
          (mfderiv (𝓡 2) (𝓡∂ 2) sphereProj m.pt m.vec) := by
  have hv := (planeVector_congr (sphereProj_discMark c above).1 _).symm.trans
    (planeVector_discMark c (.inl above))
  refine ⟨discMark c (.inl above), mem_range_self _, ?_, rfl, ?_, ?_⟩
  · refine (discIncl_markPlace (.inl above)).trans (Prod.ext rfl ?_)
    cases above <;> simp [markPlace, discHeight]
  · cases above
    · exact hV
    · exact hU
  · cases above
    · simp only [Bool.false_eq_true, if_false]
      refine (isPositivePair_iff _ _ _).2 ?_
      erw [planeVector_discVector, hv]
      simp [area, markFrame]
    · simp only [if_true]
      refine (isPositivePair_iff _ _ _).2 ?_
      erw [planeVector_discVector, hv]
      simp [area, markFrame]

/-- The mark at an end of the diameter. -/
theorem marks_bdry_disc (c : Bool ⊕ Bool → C) (W W' : C) (b : Bool)
    (hW : c (.inr true) = W) (hW' : c (.inr false) = W') :
    ∃ m ∈ range (discMark c), discIncl m.pt = (diameterEnd b, 0) ∧
      m.positive = false ∧ m.colour = (if b then W else W') ∧
      mfderiv (𝓡 2) (𝓡∂ 2) sphereProj m.pt m.vec = 0 ∧
      (IsBoundaryPositive (ClosedBall.orientation 2) (diameterEnd b)
          (discVector _ (-EuclideanSpace.single 1 1)) →
        0 < rateAlong sphereHeight m.pt m.vec) ∧
      (¬ IsBoundaryPositive (ClosedBall.orientation 2) (diameterEnd b)
          (discVector _ (-EuclideanSpace.single 1 1)) →
        rateAlong sphereHeight m.pt m.vec < 0) := by
  refine ⟨discMark c (.inr b), mem_range_self _, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · refine (discIncl_markPlace (.inr b)).trans (Prod.ext rfl ?_)
    cases b <;> simp [markPlace]
  · cases b
    · exact hW'
    · exact hW
  · apply (ClosedBall.bijective_mfderiv_val (sphereProj (discMark c (.inr b)).pt)).1
    refine (planeVector_discMark c (.inr b)).trans (Eq.trans ?_ (map_zero _).symm)
    ext i
    fin_cases i <;> cases b <;> simp [markFrame]
  · rw [rateAlong_discMark, isBoundaryPositive_iff (norm_diameterEnd b), planeVector_discVector]
    cases b <;> simp [markFrame, area, val_diameterEnd]
  · rw [rateAlong_discMark, isBoundaryPositive_iff (norm_diameterEnd b), planeVector_discVector]
    cases b <;>
      simp [markFrame, area, val_diameterEnd, EuclideanSpace.inner_single_left]

variable {k : Type w} [Semiring k] [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The colours of the marks: `U` above and `V` below the centre, `W` at the right and `W'` at
the left. -/
def discColour (U V W W' : C) : Bool ⊕ Bool → C
  | .inl b => if b then U else V
  | .inr b => if b then W else W'

/-- The round sphere is the double of the disc with three insertions. -/
def discDouble (U V : C) (φ : bulkFields k A U V) (M N : Mod C A) (W W' : C)
    (ψ : boundaryFields k M N W) (ψ' : boundaryFields k N M W') :
    Double (disc U V φ M N W W' ψ ψ') where
  height := discHeight
  isBoundaryDefining := isBoundaryDefining_discHeight
  surface := discSurface (discColour U V W W')
  incl := discIncl
  contMDiff_incl := contMDiff_discIncl
  injective_incl := injective_discIncl
  injective_mfderiv_incl := injective_mfderiv_discIncl
  range_incl := range_discIncl
  upper_orientation := upper_orientation_disc
  lower_orientation := lower_orientation_disc
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk _ above := marks_bulk_disc _ U V above rfl rfl
  marks_bulk_opposite b m hm m' hm' h1 h1' h2 h2' := by
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨a', rfl⟩ := hm'
    obtain rfl : a = .inl true := by
      have h3 : 0 < (markPlace a).2.2 := sphereHeight_discMark (discColour U V W W') a ▸ h2
      rcases a with c | c <;> cases c <;> first
        | rfl
        | (simp [markPlace] at h3; try exact absurd h3 (not_lt.2 zero_le_one))
    obtain rfl : a' = .inl false := by
      have h3 : (markPlace a').2.2 < 0 := sphereHeight_discMark (discColour U V W W') a' ▸ h2'
      rcases a' with c | c <;> cases c <;> first
        | rfl
        | (simp [markPlace] at h3; try exact absurd h3 (not_lt.2 zero_le_one))
    refine ⟨1, one_pos, tangentCoord_eq_neg (h1'.trans h1.symm) ?_⟩
    refine (planeVector_discMark _ (.inl false)).trans (Eq.trans ?_
      (congrArg Neg.neg (planeVector_discMark _ (.inl true))).symm)
    ext i
    fin_cases i <;> simp [markFrame]
  marks_bdry b := marks_bdry_disc _ W W' b rfl rfl
  marks_over := by
    rintro _ ⟨a, rfl⟩
    rcases a with c | c
    · exact Or.inl ⟨(), (congrArg Prod.fst (discIncl_markPlace (.inl c))).symm⟩
    · exact Or.inr ⟨c, (congrArg Prod.fst (discIncl_markPlace (.inr c))).symm⟩

/-- The inclusion of the solid cylinder over the disc in space. -/
def toSpace (p : Disc × ℝ) : ℝ × ℝ × ℝ :=
  (p.1.val 0, p.1.val 1, p.2)

theorem contMDiff_toSpace :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ toSpace := by
  have h : ∀ i : Fin 2, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : Disc × ℝ => p.1.val i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff.comp
      (ClosedBall.contMDiff_val.comp contMDiff_fst)
  exact (h 0).prodMk_space ((h 1).prodMk_space contMDiff_snd)

/-- The product orientation of the disc and the line is that of space. -/
theorem preserves_toSpace :
    ((ClosedBall.orientation 2).prod realLine).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) toSpace := by
  rintro ⟨x, t⟩
  obtain ⟨b, hb, ho⟩ := (exists_basis_iff x (discVector x (EuclideanSpace.single 0 1))
    (discVector x (EuclideanSpace.single 1 1))).2 (by simp [planeVector_discVector, area])
  let c : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [finrank_prod, h2, finrank_self]
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ((b'.prod c).reindex (Orientation.finSumFinrankEquiv ℝ _ _)).reindex (finCongr h3)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos h3 RibbonGraphB.finrank_space
    (show Basis (Fin 3) ℝ (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, t)) from B)
    (Basis.ofEquivFun RibbonGraphB.spaceCoord) ?_ rfl ?_
  · have ho' : b'.orientation = (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from (ClosedBall.orientation 2).toFun x) := ho
    change _root_.Orientation.prod (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from (ClosedBall.orientation 2).toFun x)
      c.orientation = _
    rw [← ho']
    refine (Orientation.prod_basis_orientation b' c).trans (congrArg Basis.orientation ?_)
    have key : ∀ (Q : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) ℝ
        (EuclideanSpace ℝ (Fin 2) × ℝ)), (Q.reindex (finCongr h3)).reindex (finCongr h3.symm) = Q :=
      fun Q => Basis.eq_of_apply_eq fun i => by simp
    exact (key _).symm
  have hd : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) toSpace (x, t)
      ((((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        (((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
          (ContinuousLinearMap.snd ℝ _ ℝ))).comp
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val x).prodMap
          (ContinuousLinearMap.id ℝ ℝ))) := by
    have h1 := HasMFDerivAt.prodMap (p := (x, t))
      ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp)).hasMFDerivAt
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    rw [mfderiv_id] at h1
    exact (((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        (((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
          (ContinuousLinearMap.snd ℝ _ ℝ))).hasMFDerivAt.comp (x, t) h1
  have hB : ∀ i, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) toSpace (x, t) (B i) =
      Basis.ofEquivFun RibbonGraphB.spaceCoord i := by
    intro i
    rw [hd.mfderiv]
    obtain ⟨j, rfl⟩ := (finCongr h3).surjective i
    obtain ⟨k, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).surjective j
    rcases k with k | k
    · have e : B ((finCongr h3) ((Orientation.finSumFinrankEquiv ℝ _ ℝ) (Sum.inl k))) = (b' k, 0) := by
        simp [B]
      obtain ⟨m, rfl⟩ : ∃ m, Fin.cast h2.symm m = k := ⟨Fin.cast h2 k, by simp⟩
      erw [e]
      change ((planeVector x (b (Fin.cast h2.symm m))) 0,
        (planeVector x (b (Fin.cast h2.symm m))) 1, (0 : ℝ)) = _
      rw [hb]
      fin_cases m <;>
        simp [Basis.ofEquivFun, RibbonGraphB.spaceCoord, Orientation.finSumFinrankEquiv, Pi.single_apply, Fin.ext_iff]
    · have e : B ((finCongr h3) ((Orientation.finSumFinrankEquiv ℝ _ ℝ) (Sum.inr k))) = (0, c k) := by
        simp [B]
      erw [e]
      obtain ⟨m, rfl⟩ : ∃ m, Fin.cast (finrank_self ℝ).symm m = k :=
        ⟨Fin.cast (finrank_self ℝ) k, by simp⟩
      fin_cases m
      simp [c, Basis.ofEquivFun, RibbonGraphB.spaceCoord, Orientation.finSumFinrankEquiv, h2,
        Pi.single_apply, Fin.ext_iff]
      change (planeVector x 0 0, planeVector x 0 1, (1 : ℝ)) = _
      simp [planeVector]
  exact lt_of_lt_of_eq one_pos
    ((Basis.det_self _).symm.trans (congrArg _ (funext hB)).symm)

variable {U V : C} {φ : bulkFields k A U V} {M N : Mod C A} {W W' : C}
  {ψ : boundaryFields k M N W} {ψ' : boundaryFields k N M W'}

theorem norm_ball_fst_le (B : CGP.UnitBall.Model) (w : B.W.carrier) :
    ‖(!₂[(B.ι w).1, (B.ι w).2.1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
  have h : (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := by
    have := mem_range_self (f := B.ι) w
    rwa [B.isSpaceModel.2.2.1] at this
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (B.ι w).2.2]

/-- A model of the ball, seen inside the solid cylinder over the disc. -/
def ballToSolid (B : CGP.UnitBall.Model) (w : B.W.carrier) : Disc × ℝ :=
  (ClosedBall.mk !₂[(B.ι w).1, (B.ι w).2.1] (norm_ball_fst_le B w), (B.ι w).2.2)

theorem toSpace_ballToSolid (B : CGP.UnitBall.Model) (w : B.W.carrier) :
    toSpace (ballToSolid B w) = B.ι w := by
  simp [toSpace, ballToSolid]

theorem contMDiff_ballToSolid (B : CGP.UnitBall.Model) :
    ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (ballToSolid B) := by
  have h := B.isSpaceModel.1
  refine (ClosedBall.contMDiff_mk ?_ (norm_ball_fst_le B)).prodMk ?_
  · exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])).contDiff
        |>.contMDiff.comp h |>.congr fun w => by ext i; fin_cases i <;> simp
  · exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff.comp h :)

theorem isConnectingManifold_ball (B : CGP.UnitBall.Model) :
    (discDouble U V φ M N W W' ψ ψ').IsConnectingManifold B.W (ballToSolid B) where
  contMDiff := contMDiff_ballToSolid B
  injective v w h := B.isSpaceModel.2.1 (by
    rw [← toSpace_ballToSolid, ← toSpace_ballToSolid, h])
  preserves w := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_toSpace (ballToSolid B w)) ?_
      ?_ ((contMDiff_ballToSolid B w).mdifferentiableAt (by simp))
    · have e : ∀ f, f = B.ι → B.W.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) f w :=
        fun f hf => hf ▸ B.isSpaceModel.2.2.2 w
      exact e _ (funext (toSpace_ballToSolid B))
    · exact (contMDiff_toSpace _).mdifferentiableAt (by simp)
  range_eq := by
    ext p
    have hp : ‖p.1.val‖ ^ 2 = p.1.val 0 ^ 2 + p.1.val 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    change p ∈ range _ ↔ p.2 ^ 2 ≤ 1 - ‖p.1.val‖ ^ 2
    constructor
    · rintro ⟨w, rfl⟩
      have h : B.ι w ∈ range B.ι := mem_range_self w
      rw [← toSpace_ballToSolid B w, B.isSpaceModel.2.2.1] at h
      simp only [toSpace, mem_ofPred_eq] at h
      linarith
    · intro h
      obtain ⟨w, hw⟩ : toSpace p ∈ range B.ι := by
        rw [B.isSpaceModel.2.2.1]
        simp only [toSpace, mem_ofPred_eq]
        linarith
      refine ⟨w, ?_⟩
      rw [← toSpace_ballToSolid B w] at hw
      obtain ⟨h1, h2, h3⟩ := by simpa [toSpace, Prod.ext_iff] using hw
      exact Prod.ext (ClosedBall.ext (PiLp.ext fun i => by fin_cases i <;> assumption)) h3
  outEnd s := by
    have hout : ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        B.ι (B.W.outEnd x) = (x.1 0, x.1 1, x.1 2) := by
      intro x
      have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
        simp [Manifold.halfLineMk]
      have h := B.ι_outCollar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x
      change B.ι (B.W.outCollar (Manifold.halfLineMk 0, x)) = _
      rw [h, h0]
      simp
    refine Prod.ext (ClosedBall.ext ?_) ?_
    · refine (congrArg (fun q : ℝ × ℝ × ℝ => (!₂[q.1, q.2.1] : EuclideanSpace ℝ (Fin 2)))
        (hout s)).trans (PiLp.ext fun i => ?_)
      change _ = planeProj s.1 i
      fin_cases i <;> simp
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hout s)

end DefectTQFT.FRS.DiscWitness
