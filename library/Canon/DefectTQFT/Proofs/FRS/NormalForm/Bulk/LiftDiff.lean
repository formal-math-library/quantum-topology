/-
The differential of the coordinates over a frame.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Lift
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ModelColumn
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# Differentials over a frame

Velocities and framings of ribbons over a frame are read in the coordinates through the
differential of the lift; along the straight lines of the cube the differential of the cube has
simple values.

## Main definitions

* `DefectTQFT.FRS.BulkFrame.liftDiff`: the differential of the lift.
* `DefectTQFT.FRS.frameAngle a`: the turn of the cube for marks of slope `a`.

## Main results

* `DefectTQFT.FRS.BulkFrame.curveVelocity_eq_liftDiff`: velocities.
* `DefectTQFT.FRS.BulkFrame.exists_pullback`: smooth fields are read smoothly.
* `DefectTQFT.FRS.viewerVec_frameAngle`: the direction to the viewer on the verticals.
-/

open CategoryTheory Set Filter Function
open DGGPR.Spanning (squash unsquash)
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The turn of the cube which takes the viewer's side to the direction of slope `a`. -/
def frameAngle (a : ℝ) : ℝ :=
  Real.arctan a - Real.pi / 2

theorem hasDerivAt_line (p v : ℝ × ℝ × ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

theorem fderiv_cubeMap_apply (κ : ℝ) (p v : ℝ × ℝ × ℝ) {g : ℝ → ℝ × ℝ × ℝ} {g' : ℝ × ℝ × ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), cubeMap κ (p + t • v) = g t) (hd : HasDerivAt g g' 0) :
    fderiv ℝ (cubeMap κ) p v = g' := by
  have h0 : HasFDerivAt (cubeMap κ) (fderiv ℝ (cubeMap κ) p) (p + (0 : ℝ) • v) := by
    simpa using ((contDiff_cubeMap κ).differentiable (by simp) p).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => cubeMap κ (p + t • v)) (fderiv ℝ (cubeMap κ) p v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => p + t • v) 0 h0 (hasDerivAt_line p v 0)
  exact h.unique (hd.congr_of_eventuallyEq hg)

/-- The direction to the viewer on a vertical line. -/
theorem viewerVec_vertical (κ : ℝ) {above : Bool} {η : ℝ} (hη : 1 / 8 < columnSide above * η) :
    viewerVec κ η = (1, planeSpin κ (0, columnSide above)) := by
  have habs : |η| = columnSide above * η := by
    cases above <;> simp [columnSide] at hη ⊢ <;> linarith
  refine fderiv_cubeMap_apply κ _ _ (g := fun t => (η + t, planeSpin κ (0, columnSide above * t)))
    ?_ ?_
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 8 < columnSide above * (η + t) :=
      (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.eventually
        (lt_mem_nhds (by simpa using hη))
    filter_upwards [hev] with t ht
    rw [cubeCoord_vertical κ (by linarith)]
    have hd : cubeDepth (-|η|) = |η| := by rw [cubeDepth_of_le (by linarith), neg_neg]
    have hz : 5 / 2 * ((1 / 4 - |η|) * (2 / 5)) - 1 / 4 = -|η| := by ring
    cases above <;> simp only [columnSide, Bool.false_eq_true, if_false, if_true] at ht habs hη ⊢
    · have hlt : ¬ 0 < η := by linarith
      obtain ⟨w1, w2⟩ := cubeWeights_of_low (η := η + t) (by linarith)
      have hside : cubeSide (5 * (7 / 10) - 1 / 2) = -1 := by
        rw [cubeSide, smoothTransition.one_of_one_le (by norm_num),
          smoothTransition.one_of_one_le (by norm_num)]
        norm_num
      have hlift : cubeLift ((1 / 2, 7 / 10, (1 / 4 - |η|) * (2 / 5)) + t • (1, 0, 0)) = η + t := by
        simp only [cubeLift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mul_one, mul_zero, add_zero]
        rw [hz, hside, hd]
        linarith
      rw [if_neg hlt]
      simp only [cubeMap, hlift, cubeShiftX, cubeShiftY, cubeAngle, w1, w2]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
        add_zero]
      rw [hz, habs]
      norm_num
    · have hlt : 0 < η := by linarith
      obtain ⟨w1, w2⟩ := cubeWeights_of_high (η := η + t) (by linarith)
      have hside : cubeSide (5 * (3 / 10) - 1 / 2) = 1 := by
        rw [cubeSide, smoothTransition.zero_of_nonpos (by norm_num),
          smoothTransition.zero_of_nonpos (by norm_num)]
        norm_num
      have hlift : cubeLift ((1 / 2, 3 / 10, (1 / 4 - |η|) * (2 / 5)) + t • (1, 0, 0)) = η + t := by
        simp only [cubeLift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mul_one, mul_zero, add_zero]
        rw [hz, hside, hd]
        linarith
      rw [if_pos hlt]
      simp only [cubeMap, hlift, cubeShiftX, cubeShiftY, cubeAngle, w1, w2]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
        add_zero]
      rw [hz, habs]
      norm_num
  · refine ((hasDerivAt_id (0 : ℝ)).const_add η).prodMk ?_
    simp only [planeSpin, mul_zero, zero_sub, zero_add]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul (columnSide above)).const_mul
      (Real.sin κ)).neg.prodMk (((hasDerivAt_id (0 : ℝ)).const_mul (columnSide above)).const_mul
      (Real.cos κ))).congr_deriv (by simp)

/-- The direction to the viewer on the verticals of a frame with marks of slope `a`. -/
theorem viewerVec_frameAngle (a : ℝ) {above : Bool} {η : ℝ}
    (hη : 1 / 8 < columnSide above * η) :
    viewerVec (frameAngle a) η =
      (1, columnSide above / Real.sqrt (1 + a ^ 2), columnSide above * a / Real.sqrt (1 + a ^ 2)) :=
        by
  rw [viewerVec_vertical _ hη, frameAngle]
  simp only [planeSpin, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_arctan,
    Real.cos_arctan]
  ext <;> simp <;> ring

/-- Along the vertical lines the cube runs along the first axis. -/
theorem fderiv_cubeMap_vertical (κ : ℝ) {above : Bool} {η : ℝ}
    (hη : 1 / 8 < columnSide above * η) :
    fderiv ℝ (cubeMap κ) (cubeCoord κ (η, 0, 0)) (0, 0, 1) =
      (-(5 / 2 * columnSide above), 0, 0) := by
  refine fderiv_cubeMap_apply κ _ _
    (g := fun t => (η - 5 / 2 * columnSide above * t, 0, 0)) ?_ ?_
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        1 / 8 < columnSide above * (η - 5 / 2 * columnSide above * t) :=
      ((continuous_const.mul (continuous_const.sub
        (continuous_const.mul continuous_id))).continuousAt).eventually
        (lt_mem_nhds (by simpa using hη))
    filter_upwards [hev] with t ht
    have e : cubeCoord κ (η - 5 / 2 * columnSide above * t, 0, 0) =
        cubeCoord κ (η, 0, 0) + t • (0, 0, 1) := by
      have h1 : 1 / 8 ≤ |η| := by cases above <;> simp [columnSide] at hη ⊢ <;> grind
      rw [cubeCoord_vertical κ h1, cubeCoord_vertical κ (by
        cases above <;> simp [columnSide] at ht ⊢ <;> grind)]
      cases above <;> simp only [columnSide, Bool.false_eq_true, if_false, if_true] at hη ht ⊢
      · rw [if_neg (by linarith), if_neg (by linarith), abs_of_neg (by linarith),
          abs_of_neg (by linarith)]
        ext <;> simp
        ring
      · rw [if_pos (by linarith), if_pos (by linarith), abs_of_pos (by linarith),
          abs_of_pos (by linarith)]
        ext <;> simp
        ring
    rw [← e, cubeMap_cubeCoord]
  · refine ((((hasDerivAt_id (0 : ℝ)).const_mul (5 / 2 * columnSide above)).const_sub η).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).congr_deriv ?_
    simp

/-- On the middle line the cube is straight. -/
theorem cubeMap_middle (κ z : ℝ) :
    cubeMap κ (1 / 2, 1 / 2, z) = (0, 2, 5 / 2 * z - 1 / 4) := by
  have e : ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) = cubeCoord κ (0, 2, 5 / 2 * z - 1 / 4) := by
    rw [cubeCoord_slice, cubeSide_two]
    ext <;> simp
    · norm_num
    · ring
  rw [e, cubeMap_cubeCoord]

theorem fderiv_cubeMap_middle (κ z : ℝ) :
    fderiv ℝ (cubeMap κ) (1 / 2, 1 / 2, z) (0, 0, 1) = (0, 0, 5 / 2) ∧
      fderiv ℝ (cubeMap κ) (1 / 2, 1 / 2, z) (1, 0, 0) = (1, 0, 0) := by
  refine ⟨fderiv_cubeMap_apply κ _ _ (g := fun t => (0, 2, 5 / 2 * (z + t) - 1 / 4))
    (Eventually.of_forall fun t => ?_) ?_, fderiv_cubeMap_apply κ _ _
    (g := fun t => (t, 2, 5 / 2 * z - 1 / 4)) ?_ ?_⟩
  · rw [← cubeMap_middle κ]
    simp
  · exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).const_add z).const_mul (5 / 2 : ℝ)).sub_const
        (1 / 4 : ℝ)))).congr_deriv (by simp)
  · filter_upwards [Icc_mem_nhds (show (-(1 / 16) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 16 by norm_num)] with t ht
    obtain ⟨w1, w2⟩ := cubeWeights_of_near (η := t) (abs_le.2 ht)
    have hlift : cubeLift ((1 / 2, 1 / 2, z) + t • (1, 0, 0)) = t := by
      simp only [cubeLift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero]
      rw [show (5 * (1 / 2) - 1 / 2 : ℝ) = 2 by norm_num, cubeSide_two]
      ring
    simp only [cubeMap, hlift, cubeShiftX, cubeShiftY, cubeAngle, w1, w2]
    simp [planeSpin]
    norm_num
  · exact ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) (5 / 2 * z - 1 / 4 : ℝ)))).congr_deriv (by simp)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {D : Double X}

namespace BulkFrame

variable (F : BulkFrame X b)

/-- The differential of the lift. -/
def liftDiff (h : X.carrier → ℝ) (Λ : ℝ) (u : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((F.diff u.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (fderiv ℝ (F.liftHeight h Λ) u)

omit [RightRigidCategory C] in
theorem liftDiff_fst (h : X.carrier → ℝ) (Λ : ℝ) (u v : ℝ × ℝ × ℝ) :
    (F.liftDiff h Λ u v).1 = F.diff u.2 v.2 :=
  rfl

omit [RightRigidCategory C] in
theorem hasMFDerivAt_liftMap (D : Double X) (Λ : ℝ) {u : ℝ × ℝ × ℝ} (hu : u.2 ∈ F.dom) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.liftMap D.height Λ) u
      (F.liftDiff D.height Λ u) :=
  ((F.chart.mdifferentiableAt hu).hasMFDerivAt.comp u hasFDerivAt_snd.hasMFDerivAt).prodMk
    ((F.contDiffAt_liftHeight D Λ hu).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt

omit [RightRigidCategory C] in
/-- The differential of the cube over the columns. -/
theorem mfderiv_cubeChart (D : Double X) (Λ κ : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : (cubeMap κ p).2 ∈ F.dom) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.cubeChart D.height Λ κ) p v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      F.liftDiff D.height Λ (cubeMap κ p) (fderiv ℝ (cubeMap κ) p v) := by
  rw [cubeChart, ((F.hasMFDerivAt_liftMap D Λ hp).comp p
    ((contDiff_cubeMap κ).differentiable (by simp) p).hasFDerivAt.hasMFDerivAt).mfderiv]
  rfl

omit [RightRigidCategory C] in
/-- **Velocities** in the coordinates. -/
theorem curveVelocity_eq_liftDiff (D : Double X) (Λ : ℝ) {f : ℝ → X.carrier × ℝ}
    {w : ℝ → ℝ × ℝ × ℝ} {w' : ℝ × ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : f =ᶠ[𝓝[Icc 0 1] s] fun t => F.liftMap D.height Λ (w t)) (hd : (w s).2 ∈ F.dom)
    (hw : HasDerivWithinAt w w' (Icc 0 1) s) :
    curveVelocity f s = F.liftDiff D.height Λ (w s) w' := by
  have h1 := ((F.hasMFDerivAt_liftMap D Λ hd).comp_hasMFDerivWithinAt s
    hw.hasFDerivWithinAt.hasMFDerivWithinAt).congr_of_eventuallyEq he
      (he.eq_of_nhdsWithin hs)
  unfold curveVelocity
  erw [h1.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt)]
  show F.liftDiff D.height Λ (w s) (ContinuousLinearMap.toSpanSingleton ℝ w' (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

omit [RightRigidCategory C] in
/-- The height grows along the first axis. -/
theorem liftDiff_vertical_pos (D : Double X) {Λ : ℝ} (hΛ : 0 < Λ) {u : ℝ × ℝ × ℝ}
    (hu : u.2 ∈ F.dom) : 0 < (F.liftDiff D.height Λ u (1, 0, 0)).2 := by
  have hline : HasDerivAt (fun x => F.liftHeight D.height Λ (x, u.2))
      (fderiv ℝ (F.liftHeight D.height Λ) u (1, 0, 0)) u.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x, u.2) : ℝ × ℝ × ℝ)) u.1
      ((F.contDiffAt_liftHeight D Λ hu).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2))
  have hsq : HasDerivAt (fun x => Real.sqrt (D.height (F u.2)) * squash (Λ * x))
      (Real.sqrt (D.height (F u.2)) * (deriv squash (Λ * u.1) * (Λ * 1))) u.1 :=
    ((DGGPR.Spanning.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp u.1
      ((hasDerivAt_id u.1).const_mul Λ)).const_mul _
  show 0 < fderiv ℝ (F.liftHeight D.height Λ) u (1, 0, 0)
  rw [hline.unique hsq]
  exact mul_pos (Real.sqrt_pos.2 (F.height_pos D hu))
    (mul_pos (DGGPR.Spanning.deriv_squash_pos _) (by linarith))

omit [RightRigidCategory C] in
/-- In the slice the differential of the lift keeps the axes apart. -/
theorem liftDiff_slice (D : Double X) (Λ : ℝ) {q : ℝ × ℝ} (hq : q ∈ F.dom) (v : ℝ × ℝ) :
    (F.liftDiff D.height Λ (0, q) (0, v)).2 = 0 := by
  have hd := ((F.contDiffAt_liftHeight D Λ (u := ((0 : ℝ), q)) hq).differentiableAt
    (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => F.liftHeight D.height Λ ((0 : ℝ), q + t • v))
      (fderiv ℝ (F.liftHeight D.height Λ) (0, q) (0, v)) 0 := by
    have hd' : HasFDerivAt (F.liftHeight D.height Λ) (fderiv ℝ (F.liftHeight D.height Λ) (0, q))
        (((0 : ℝ), q + (0 : ℝ) • v) : ℝ × ℝ × ℝ) := by simpa using hd
    have hq' : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (((0 : ℝ), q + t • v) : ℝ × ℝ × ℝ)) 0
      hd' ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hq')
  refine hline.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  simp [liftHeight, squash]

omit [RightRigidCategory C] in
/-- **Smooth fields along a curve over the frame are read smoothly in the coordinates.** -/
theorem exists_pullback (D : Double X) {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → X.carrier × ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {S : Set ℝ}
    (hν : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨f s, ν s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) S)
    (hS : ∀ s ∈ S, (f s).1 ∈ F '' F.dom ∧ (f s).2 ^ 2 < D.height (f s).1) :
    ∃ n : ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ n S ∧
      ∀ s ∈ S, F.liftDiff D.height Λ (F.liftCoord D.height Λ (f s)) (n s) = ν s := by
  set O : Set (X.carrier × ℝ) := {p | p.1 ∈ F '' F.dom ∧ p.2 ^ 2 < D.height p.1} with hO
  have hOo : IsOpen O := ((F.chart.isOpen_image F.isOpen_dom Subset.rfl).preimage
    continuous_fst).inter (isOpen_lt (continuous_snd.pow 2)
      (D.isBoundaryDefining.contMDiff.continuous.comp continuous_fst))
  have hc : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (F.liftCoord D.height Λ) O :=
    fun p hp => (F.contMDiffAt_liftCoord D Λ hp.1 hp.2).contMDiffWithinAt
  set n : ℝ → ℝ × ℝ × ℝ := fun s =>
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (F.liftCoord D.height Λ) (f s) (ν s)
  refine ⟨n, ?_, fun s hs => ?_⟩
  · have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hOo.uniqueMDiffOn
    have hcomp := ht.comp hν fun s hs => hS s hs
    have heq : EqOn (tangentMapWithin ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (F.liftCoord D.height Λ) O ∘ fun s =>
          (⟨f s, ν s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)))
        (fun s => (⟨F.liftCoord D.height Λ (f s), n s⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) S := fun s hs => by
      simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hOo (hS s hs)]
      rfl
    exact (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1
      (hcomp.congr fun s hs => (heq hs).symm)).2.contDiffOn
  · set p := f s with hp
    obtain ⟨h1, h2⟩ := hS s hs
    have hu : (F.liftCoord D.height Λ p).2 ∈ F.dom := F.chart.inv_mem h1
    have hev : F.liftMap D.height Λ ∘ F.liftCoord D.height Λ =ᶠ[𝓝 p] id :=
      eventually_of_mem (hOo.mem_nhds (hS s hs)) fun q hq =>
        F.liftMap_liftCoord D hΛ.ne' hq.1 hq.2
    have hd := mfderiv_comp p (F.hasMFDerivAt_liftMap D Λ hu).mdifferentiableAt
      ((F.contMDiffAt_liftCoord D Λ h1 h2).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_id, (F.hasMFDerivAt_liftMap D Λ hu).mfderiv] at hd
    exact (DFunLike.congr_fun hd (ν s)).symm

end BulkFrame

end DefectTQFT.FRS

end
