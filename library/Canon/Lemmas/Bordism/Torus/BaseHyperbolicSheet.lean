/-
The sheets of the hyperboloid as planes.
-/
import Canon.Lemmas.Bordism.Torus.BaseBowl
import Canon.Lemmas.Bordism.Torus.BaseHyperbolic
import Canon.Lemmas.Bordism.Torus.HandleCuts
import Canon.Lemmas.Bordism.Torus.ProductPullback
import Canon.Lemmas.Bordism.Torus.BaseDisc

/-!
# The sheets of the hyperboloid

Outside the cylinder `x² + z² = 7/5` each of the two sheets `±y > 0` of `B` times the hyperboloid
is a graph over `B` times the plane of `(x, z)`.  The height `√(r - 1)`, `r = x² + z²`, continues
to a positive increasing function of `r`, and then the structure of the sheet continues to the
whole plane.  There `z` is regular, so the bowl is invertible above the disc.  Only this
continuation of the structures is used afterwards.

## Main definitions

* `HigherBord.Torus.IsPlaneSheet K ε T`, `HigherBord.Torus.HasPlaneSheets K`: such continuations.
* `HigherBord.Torus.sheetHeight`: the continued height.
* `HigherBord.Torus.sheetMap`, `HigherBord.Torus.sheetProj`: the graph and the projection.
* `HigherBord.Torus.sheetStr`: the structure on the plane.

## Main results

* `HigherBord.Torus.hasPlaneSheets_hyperStr`: the structures made from `B × ℝ²` have them.
* `HigherBord.Torus.isBowlSetting_sheet`: a bowl setting on the plane.
* `HigherBord.Torus.invVert_sheet_upper`: the upper part of the bowl on the plane.
* `HigherBord.Torus.piZero_mk_cell_sheet_eq`: the sheet and the plane outside the disc.
-/

noncomputable section

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  FurtherTheorems.TorusCircles
open scoped ContDiff Topology

namespace HigherBord.Torus

/-- The height `√(r - 1)` for `r ≥ 7/5`, continued to a positive increasing function. -/
def sheetHeight (r : ℝ) : ℝ :=
  √(1 / 4 + Real.smoothTransition (10 * (r - 13 / 10)) * (r - 5 / 4))

/-- The continued height is the root of a positive number. -/
theorem le_sheetHeight_radicand (r : ℝ) :
    1 / 4 ≤ 1 / 4 + Real.smoothTransition (10 * (r - 13 / 10)) * (r - 5 / 4) := by
  rcases le_or_gt r (13 / 10) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith [Real.smoothTransition.nonneg (10 * (r - 13 / 10))]

theorem sheetHeight_pos (r : ℝ) : 0 < sheetHeight r :=
  Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_sheetHeight_radicand r))

theorem contDiff_sheetHeight : ContDiff ℝ ∞ sheetHeight :=
  (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (contDiff_id.sub contDiff_const))).sqrt
    fun r => (lt_of_lt_of_le (by norm_num) (le_sheetHeight_radicand r)).ne'

theorem monotone_sheetHeight : Monotone sheetHeight := fun r r' h => by
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
  rcases le_or_gt r (13 / 10) with hr | hr
  · rw [Real.smoothTransition.zero_of_nonpos (show 10 * (r - 13 / 10) ≤ 0 by linarith), zero_mul]
    linarith [le_sheetHeight_radicand r']
  · exact mul_le_mul (Real.smoothTransition.monotone (by linarith)) (by linarith) (by linarith)
      (Real.smoothTransition.nonneg _)

theorem sheetHeight_of_ge {r : ℝ} (hr : 7 / 5 ≤ r) : sheetHeight r = √(r - 1) := by
  rw [sheetHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring_nf

theorem sq_sheetHeight {r : ℝ} (hr : 7 / 5 ≤ r) : sheetHeight r ^ 2 = r - 1 := by
  rw [sheetHeight_of_ge hr, Real.sq_sqrt (by linarith)]

/-- The derivative is not zero where the height is `√(r - 1)`. -/
theorem deriv_sheetHeight_ne_zero {r : ℝ} (hr : 7 / 5 < r) : deriv sheetHeight r ≠ 0 := by
  have he : sheetHeight =ᶠ[𝓝 r] fun x => √(x - 1) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    exact sheetHeight_of_ge hx.le
  rw [he.deriv_eq, (((hasDerivAt_id' r).sub_const 1).sqrt (by linarith)).deriv]
  have : 0 < √(r - 1) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- The sum of the squares on the plane. -/
theorem sumSq_two (p : Fin (1 + 1) → ℝ) : sumSq p = p 0 ^ 2 + p 1 ^ 2 := Fin.sum_univ_two _

/-- The derivative of the sum of the squares on the plane. -/
theorem fderiv_sumSq_two_apply (p x : Fin (1 + 1) → ℝ) :
    fderiv ℝ sumSq p x = 2 * (p 0 * x 0 + p 1 * x 1) := by
  rw [(hasFDerivAt_sumSq p).fderiv]
  simp [Fin.sum_univ_two]
  ring

variable {κ : Type} {a : κ → ℕ}

/-- The graph of the height of sign `ε` over the plane of `(x, z)`. -/
def sheetMap (ε : ℝ) (w : PlaneSpace a) : SolidSpace a :=
  (w.1, ![w.2 0, ε * sheetHeight (sumSq w.2), w.2 1])

/-- The projection to the plane of `(x, z)`. -/
def sheetProj (v : SolidSpace a) : PlaneSpace a := (v.1, ![v.2 0, v.2 2])

theorem sheetProj_sheetMap (ε : ℝ) (w : PlaneSpace a) : sheetProj (sheetMap ε w) = w :=
  Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable [Fintype κ]

theorem contDiff_sheetMap (ε : ℝ) : ContDiff ℝ ∞ (sheetMap (a := a) ε) := by
  have hw : ∀ j, ContDiff ℝ ∞ fun w : PlaneSpace a => w.2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  refine contDiff_fst.prodMk (contDiff_pi.2 fun j => ?_)
  fin_cases j
  · exact hw 0
  · exact contDiff_const.mul (contDiff_sheetHeight.comp (contDiff_sumSq.comp contDiff_snd))
  · exact hw 1

theorem contDiff_sheetProj : ContDiff ℝ ∞ (sheetProj (a := a)) :=
  contDiff_fst.prodMk (contDiff_pi.2 fun j => by
    fin_cases j
    exacts [(contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd,
      (contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd])

/-- The derivative of the graph. -/
theorem fderiv_sheetMap_apply (ε : ℝ) (w x : PlaneSpace a) :
    fderiv ℝ (sheetMap ε) w x = (x.1, ![x.2 0,
      ε * (deriv sheetHeight (sumSq w.2) * (2 * (w.2 0 * x.2 0 + w.2 1 * x.2 1))), x.2 1]) := by
  have hP : HasFDerivAt (fun w : PlaneSpace a => sumSq w.2)
      ((fderiv ℝ sumSq w.2).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
    (contDiff_sumSq.differentiable (by simp) w.2).hasFDerivAt.comp w hasFDerivAt_snd
  have hY := (((contDiff_sheetHeight.differentiable (by simp)) (sumSq w.2)).hasDerivAt
    |>.comp_hasFDerivAt w hP).const_mul ε
  let L : PlaneSpace a →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _),
      ε • deriv sheetHeight (sumSq w.2) •
        (fderiv ℝ sumSq w.2).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)]
  have h : HasFDerivAt (sheetMap (a := a) ε) ((ContinuousLinearMap.fst ℝ _ _).prod L) w := by
    refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi'.2 fun j => ?_)
    fin_cases j
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (1 + 1)) w.2).comp w hasFDerivAt_snd
    · exact hY
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin (1 + 1)) w.2).comp w hasFDerivAt_snd
  rw [h.fderiv]
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j <;> simp [L, fderiv_sumSq_two_apply]

omit [Fintype κ] in
/-- Outside the cylinder the graph lies on the hyperboloid. -/
theorem sheetMap_mem_hyperboloid {ε : ℝ} (hε : ε ^ 2 = 1) {w : PlaneSpace a}
    (hw : w.1 ∈ sphereProd a) (hr : 7 / 5 ≤ sumSq w.2) : sheetMap ε w ∈ hyperboloid a := by
  refine ⟨hw, ?_⟩
  show w.2 0 ^ 2 + w.2 1 ^ 2 - (ε * sheetHeight (sumSq w.2)) ^ 2 = 1
  rw [mul_pow, hε, one_mul, sq_sheetHeight hr, sumSq_two]
  ring

omit [Fintype κ] in
/-- Outside the cylinder a point of a sheet is on the graph. -/
theorem sheetMap_sheetProj {ε : ℝ} (hε : ε ^ 2 = 1) {v : SolidSpace a} (hv : v ∈ hyperboloid a)
    (hy : 0 < ε * v.2 1) (hr : 7 / 5 ≤ v.2 0 ^ 2 + v.2 2 ^ 2) :
    sheetMap ε (sheetProj v) = v := by
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j
  · rfl
  · have hq : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv.2
    have hsq : (ε * v.2 1) ^ 2 = v.2 0 ^ 2 + v.2 2 ^ 2 - 1 := by
      rw [mul_pow, hε]
      linarith
    show ε * sheetHeight (sumSq ![v.2 0, v.2 2]) = v.2 1
    rw [sumSq_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sheetHeight_of_ge hr, ← hsq, Real.sqrt_sq hy.le, ← mul_assoc, ← sq, hε, one_mul]
  · rfl

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- Outside the cylinder the sheet of sign `ε` of the structure `K` on the product with the
hyperboloid is the structure `T` on the product with the plane of `(x, z)`. -/
def IsPlaneSheet (K : StructuredSubset F E n (SolidSpace a)) (ε : ℝ)
    (T : StructuredSubset F E n (PlaneSpace a)) : Prop :=
  ∀ (w x : PlaneSpace a), 7 / 5 < sumSq w.2 → ∀ (hw : w ∈ T.carrier)
    (hx : x ∈ tangentSpace T.carrier w) (hv : sheetMap ε w ∈ K.carrier)
    (hu : fderiv ℝ (sheetMap ε) w x ∈ tangentSpace K.carrier (sheetMap ε w)),
    T.total ⟨w, hw⟩ ⟨x, hx⟩ = K.total ⟨_, hv⟩ ⟨_, hu⟩

/-- Outside the cylinder each sheet of a structure on the product with the hyperboloid continues
to a structure on the product with the whole plane of `(x, z)`. -/
def HasPlaneSheets (K : StructuredSubset F E n (SolidSpace a)) : Prop :=
  ∀ ε : ℝ, ε ^ 2 = 1 → ∃ T : StructuredSubset F E n (PlaneSpace a),
    T.carrier = sphereProd a ×ˢ univ ∧ IsPlaneSheet K ε T

variable {T : StructuredSubset F E n (PlaneSpace a)} {ε : ℝ}

/-- The plane directions are tangent. -/
theorem plane_mem_tangentSpace (hT : T.carrier = sphereProd a ×ˢ univ) {w : PlaneSpace a}
    (hw : w ∈ T.carrier) (p : Fin (1 + 1) → ℝ) :
    ((0, p) : PlaneSpace a) ∈ tangentSpace T.carrier w := by
  rw [hT] at hw ⊢
  exact (mem_tangentSpace_sphereProd hw.1).2 fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _

/-- **A bowl setting on the plane**, for `S = x` and for `S = y`. -/
theorem isBowlSetting_sheet (hT : T.carrier = sphereProd a ×ˢ univ) (hε : ε ^ 2 = 1) {i : Fin 3}
    (hi : i = 0 ∨ i = 1) :
    T.IsBowlSetting (fun w => (sheetMap ε w).2 i) (fun w => w.2 1)
      (fun w => sumSq w.2) := by
  have hS : ContDiff ℝ ∞ fun w : PlaneSpace a => (sheetMap ε w).2 i :=
    (contDiff_apply ℝ ℝ i).comp (contDiff_sheetMap ε).snd
  have hp : ∀ j, ContDiff ℝ ∞ fun w : PlaneSpace a => w.2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun w : PlaneSpace a => sumSq w.2 := contDiff_sumSq.comp contDiff_snd
  have hd : ∀ (w : PlaneSpace a) (p : Fin (1 + 1) → ℝ) (j : Fin (1 + 1)),
      fderiv ℝ (fun w : PlaneSpace a => w.2 j) w (0, p) = p j := fun w p j => by
    have h : HasFDerivAt (fun w : PlaneSpace a => w.2 j) ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (1 + 1) => ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
      (hasFDerivAt_apply (𝕜 := ℝ) j w.2).comp w hasFDerivAt_snd
    rw [h.fderiv]
    rfl
  have hdS : ∀ (w x : PlaneSpace a), fderiv ℝ (fun w : PlaneSpace a => (sheetMap ε w).2 i) w x =
      (fderiv ℝ (sheetMap ε) w x).2 i := fun w x => by
    have h : HasFDerivAt (fun w : PlaneSpace a => (sheetMap ε w).2 i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (sheetMap ε) w))) w :=
      hasFDerivAt_pi'.1 ((contDiff_sheetMap ε).differentiable (by simp) w).hasFDerivAt.snd i
    rw [h.fderiv]
    rfl
  have hlarge : ∀ w : PlaneSpace a, 29 ≤ |ε * sheetHeight (sumSq w.2)| →
      842 ≤ sumSq w.2 := fun w h => by
    have he : |ε| = 1 := by
      nlinarith [sq_abs ε, abs_nonneg ε]
    rw [abs_mul, he, one_mul, abs_of_pos (sheetHeight_pos _)] at h
    have hr : 7 / 5 ≤ sumSq w.2 := by
      by_contra hlt
      have := monotone_sheetHeight (not_le.1 hlt).le
      nlinarith [sq_sheetHeight (le_refl (7 / 5 : ℝ))]
    nlinarith [sq_sheetHeight hr]
  refine ⟨hS, hp 1, hu, fun w _ => (sumSq_two w.2).symm ▸ le_add_of_nonneg_left (sq_nonneg _), ?_,
    fun w _ hw => ?_, fun w hw _ => ⟨(0, Pi.single 1 1), plane_mem_tangentSpace hT hw _, ?_⟩,
    fun w hw hr _ => ⟨(0, w.2), plane_mem_tangentSpace hT hw _, ?_⟩, fun w hw hw' hz q => ?_⟩
  · rw [hT]
    refine ((isCompact_sphereProd a).prod ((isCompact_univ_pi fun _ : Fin (1 + 1) =>
      isCompact_Icc (a := -(2000 : ℝ)) (b := 2000)))).of_isClosed_subset ?_ ?_
    · exact (((isCompact_sphereProd a).isClosed.prod isClosed_univ).inter
        ((isClosed_le hS.continuous.abs continuous_const).inter
          (isClosed_le ((hp 1).continuous.pow 2) continuous_const)))
    · rintro w ⟨hw, hs, hz⟩
      refine ⟨hw.1, ?_⟩
      have hr : w.2 0 ^ 2 + w.2 1 ^ 2 ≤ 2000 := by
        rcases hi with rfl | rfl
        · have hs' : |w.2 0| ≤ 31 := hs
          nlinarith [sq_abs (w.2 0), abs_nonneg (w.2 0)]
        · have he : |ε| = 1 := by nlinarith [sq_abs ε, abs_nonneg ε]
          have hs' : |ε * sheetHeight (sumSq w.2)| ≤ 31 := hs
          rw [abs_mul, he, one_mul, abs_of_pos (sheetHeight_pos _)] at hs'
          rcases le_or_gt (7 / 5) (sumSq w.2) with hr | hr
          · have := sq_sheetHeight hr
            simp only [sumSq_two] at this hs' hr ⊢
            nlinarith [sheetHeight_pos (w.2 0 ^ 2 + w.2 1 ^ 2)]
          · linarith [sumSq_two w.2]
      simp only [mem_univ_pi, mem_Icc]
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> constructor <;>
        nlinarith [sq_nonneg (w.2 0), sq_nonneg (w.2 1)]
  · rcases hi with rfl | rfl
    · have hw' : 29 ≤ |w.2 0| := hw
      rw [sumSq_two]
      nlinarith [sq_abs (w.2 0), abs_nonneg (w.2 0), sq_nonneg (w.2 1)]
    · linarith [hlarge w hw]
  · simp [hd]
  · have h : HasFDerivAt (fun w : PlaneSpace a => sumSq w.2)
        ((fderiv ℝ sumSq w.2).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
      (contDiff_sumSq.differentiable (by simp) w.2).hasFDerivAt.comp w hasFDerivAt_snd
    rw [h.fderiv]
    show fderiv ℝ sumSq w.2 w.2 ≠ 0
    rw [fderiv_sumSq_two_apply]
    have : sumSq w.2 = w.2 0 * w.2 0 + w.2 1 * w.2 1 := by simp only [sumSq_two]; ring
    linarith
  · obtain ⟨q₀, q₁⟩ := q
    rcases hi with rfl | rfl
    · exact ⟨(0, ![q₀, q₁]), plane_mem_tangentSpace hT hw _,
        by rw [hdS, fderiv_sheetMap_apply]; rfl, by rw [hd]; rfl⟩
    · have hr := hlarge w hw'
      have hD := deriv_sheetHeight_ne_zero (show 7 / 5 < sumSq w.2 by linarith)
      have h0 : w.2 0 ≠ 0 := fun h0 => by
        simp only [sumSq_two, h0] at hr
        nlinarith [sq_abs (w.2 1), abs_nonneg (w.2 1)]
      refine ⟨(0, ![(ε * q₀ / (2 * deriv sheetHeight (sumSq w.2)) - w.2 1 * q₁) / w.2 0, q₁]),
        plane_mem_tangentSpace hT hw _, ?_, by rw [hd]; rfl⟩
      rw [hdS, fderiv_sheetMap_apply]
      simp only [Matrix.cons_val]
      field_simp
      linear_combination q₀ * hε

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **The upper part of the bowl on the plane is invertible**, if the circle is. -/
theorem invVert_sheet_upper (hC : IsSymmetricMonoidalComplete C) {hn : n = ∑ i, a i + 2}
    {hT : T.carrier = sphereProd a ×ˢ univ} (hP : CircleInvertible Z hn T hT) (hε : ε ^ 2 = 1)
    {i : Fin 3} (hi : i = 0 ∨ i = 1)
    (h' : T.Fits
      (pairMap (fun w => (sheetMap ε w).2 i) fun w => bowl (sumSq w.2) (w.2 1))
      (Cuts.around StructuredSubset.outerValues (Cuts.two (-8) 20 (by norm_num))
        (show (0 : ℝ) < 1 / 2 by norm_num))) :
    InvVert C Z (T.cell _
      (contDiff_pairMap ((contDiff_apply ℝ ℝ i).comp (contDiff_sheetMap ε).snd)
        (contDiff_bowl (contDiff_sumSq.comp contDiff_snd)
          ((contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp contDiff_snd))) _ h') := by
  have B := isBowlSetting_sheet hT hε hi
  refine B.invVert_upper hC (fun w hw => ⟨(0, Pi.single 1 1), plane_mem_tangentSpace hT hw _, ?_⟩)
    (B.invVert_lower hC fun hlow => ?_) h'
  · have h : HasFDerivAt (fun w : PlaneSpace a => w.2 1) ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (1 + 1) => ℝ) 1).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin (1 + 1)) w.2).comp w hasFDerivAt_snd
    rw [h.fderiv]
    simp
  set M := T
  set I := Cuts.around StructuredSubset.outerValues (Cuts.two (-20 : ℝ) (-8) (by norm_num))
    (show (0 : ℝ) < 1 / 2 by norm_num) with hI
  have hU : IsOpen {w : PlaneSpace a | sumSq w.2 < 3} :=
    isOpen_lt B.smooth_u.continuous continuous_const
  -- the first function, cut off outside the disc
  let s' : PlaneSpace a → ℝ := fun w =>
    Real.smoothTransition (4 - sumSq w.2) * (sheetMap ε w).2 i
  have hs' : ContDiff ℝ ∞ s' :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub B.smooth_u)).mul B.smooth_S
  have hsmall : ∀ w ∈ M.carrier, |s' w| ≤ 3 := fun w _ => by
    rcases le_or_gt (sumSq w.2) 4 with hr | hr
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) ?_
      rcases hi with rfl | rfl
      · show |w.2 0| ≤ 3
        simp only [sumSq_two] at hr
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (w.2 1)]
      · show |ε * sheetHeight (sumSq w.2)| ≤ 3
        rw [abs_mul, show |ε| = 1 by nlinarith [sq_abs ε, abs_nonneg ε], one_mul,
          abs_of_pos (sheetHeight_pos _)]
        nlinarith [monotone_sheetHeight hr, sheetHeight_pos (sumSq w.2),
          sq_sheetHeight (show (7 / 5 : ℝ) ≤ 4 by norm_num)]
    · simp [s', Real.smoothTransition.zero_of_nonpos (show 4 - sumSq w.2 ≤ 0 by linarith)]
  let f' : PlaneSpace a → Fin (1 + 1) → ℝ := pairMap s' fun w => sumSq w.2 - 10
  have hf' : ContDiff ℝ ∞ f' := contDiff_pairMap hs' (B.smooth_u.sub contDiff_const)
  have heq : EqOn (pairMap (fun w => (sheetMap ε w).2 i) fun w => bowl (sumSq w.2) (w.2 1)) f'
      (M.restrict _ hU).carrier := fun w hw => by
    have hr : sumSq w.2 < 3 := hw.2
    simp [f', s', pairMap, bowl_of_le (show sumSq w.2 ≤ 4 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 - sumSq w.2 by linarith)]
  have hfd : M.Fits f' I := by
    refine StructuredSubset.IsTame.fits ⟨?_, fun w hw ⟨j, hj⟩ => ?_, fun w hw ⟨j, hj⟩ => ?_⟩
      hs' (B.smooth_u.sub contDiff_const) (by norm_num)
    · refine M.isCompact_setOf_mem_Icc hs'.continuous
        (B.smooth_u.sub contDiff_const).continuous B.isCompact (fun w hw => hw.1)
        fun w hw h₀ h₁ => ⟨hw, ?_, ?_⟩
      · have hr : sumSq w.2 ≤ 5 / 2 := by
          linarith [show sumSq w.2 - 10 ≤ -8 + 1 / 2 from h₁.2]
        rcases hi with rfl | rfl
        · show |w.2 0| ≤ 31
          simp only [sumSq_two] at hr
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (w.2 1)]
        · show |ε * sheetHeight (sumSq w.2)| ≤ 31
          rw [abs_mul, show |ε| = 1 by nlinarith [sq_abs ε, abs_nonneg ε], one_mul,
            abs_of_pos (sheetHeight_pos _)]
          nlinarith [monotone_sheetHeight hr, sheetHeight_pos (sumSq w.2),
            sq_sheetHeight (show (7 / 5 : ℝ) ≤ 5 / 2 by norm_num)]
      · have := B.sq_le w hw
        linarith [show sumSq w.2 - 10 ≤ -8 + 1 / 2 from h₁.2]
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hj
      obtain ⟨h₃, h₄⟩ := abs_le.1 (hsmall w hw.1)
      fin_cases j <;> simp at h₁ h₂ <;> linarith
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hj
      fin_cases j
      · simp at h₁ h₂
        linarith [sumSq_nonneg w.2]
      · simp at h₁ h₂
        obtain ⟨x, hx, hne⟩ := B.regular_u w hw.1 (by linarith) (by linarith)
        exact ⟨x, hx, by rw [fderiv_sub_const]; exact hne⟩
  have hin : ∀ w ∈ M.carrier, I.InBox (f' w) → w ∈ {w | sumSq w.2 ≤ 5 / 2} := fun w _ hb => by
    obtain ⟨-, -, h₂⟩ := Cuts.inBox_around_iff.1 hb
    show sumSq w.2 ≤ 5 / 2
    linarith [show sumSq w.2 - 10 < -8 + 1 / 2 from h₂]
  have hfr : (M.restrict _ hU).Fits f' I := hfd.restrict hU
    (isClosed_le B.smooth_u.continuous continuous_const)
    (fun w (hw : sumSq w.2 ≤ 5 / 2) => show sumSq w.2 < 3 by linarith) hin
  rw [(M.restrict _ hU).cell_eq_of_eqOn _ hf' heq hlow hfr,
    M.cell_restrict hf' hU hfd hfr fun w hw hb => show sumSq w.2 < 3 by
      linarith [show sumSq w.2 ≤ 5 / 2 from hin w hw hb]]
  -- moving the levels round the value zero
  obtain ⟨hJ, e⟩ := M.piZero_mk_cell_eq_of_affine hf' (I := I)
    (J := Cuts.around StructuredSubset.outerValues (Cuts.two (-10 : ℝ) 2 (by norm_num))
      (show (0 : ℝ) < 1 / 2 by norm_num)) (fun _ => 1) ![0, 10] (fun _ => one_pos)
    (Fin.forall_fin_two.2 ⟨fun j => ((one_mul _).symm.trans (add_zero _).symm),
      Fin.forall_fin_two.2 ⟨show (-10 : ℝ) - 1 / 2 = 1 * (-20 - 1 / 2) + 10 by norm_num,
        show (2 : ℝ) - 1 / 2 = 1 * (-8 - 1 / 2) + 10 by norm_num⟩⟩)
    (Fin.forall_fin_two.2 ⟨fun j => ((one_mul _).symm.trans (add_zero _).symm),
      Fin.forall_fin_two.2 ⟨show (-10 : ℝ) + 1 / 2 = 1 * (-20 + 1 / 2) + 10 by norm_num,
        show (2 : ℝ) + 1 / 2 = 1 * (-8 + 1 / 2) + 10 by norm_num⟩⟩)
    (g := pairMap s' fun w => sumSq w.2) (contDiff_pairMap hs' B.smooth_u)
    (fun w => Fin.forall_fin_two.2 ⟨by simp [f', pairMap], by simp [f', pairMap]⟩) hfd
  refine (invVert_congr hC e).2 (invVert_cell_discBirth hC hP hs' (fun w hw => ?_) ?_ ?_ hJ)
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (hsmall w (hT.symm ▸ hw))
    exact ⟨show (-30 : ℝ) + 1 / 2 < s' w by linarith, show s' w < (30 : ℝ) - 1 / 2 by linarith⟩
  · show (-10 : ℝ) + 1 / 2 < 0
    norm_num
  · show (0 : ℝ) < 2 - 1 / 2
    norm_num

/-- **Outside the cylinder a sheet is the plane.** -/
theorem piZero_mk_cell_sheet_eq {K : StructuredSubset F E n (SolidSpace a)}
    (hK : K.carrier = hyperboloid a) (hT : T.carrier = sphereProd a ×ˢ univ) (hε : ε ^ 2 = 1)
    (hKT : IsPlaneSheet K ε T)
    {f : SolidSpace a → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {f' : PlaneSpace a → Fin (1 + 1) → ℝ} (hf' : ContDiff ℝ ∞ f')
    (hff' : ∀ w : PlaneSpace a, f (sheetMap ε w) = f' w) {p q : ℕ} {I : Cuts p q}
    {O : Set (PlaneSpace a)} (hO : IsOpen O) (hO' : O = {w | 7 / 5 < sumSq w.2})
    {U : Set (SolidSpace a)} (hU : IsOpen U)
    (hU' : U = {v | 0 < ε * v.2 1 ∧ 7 / 5 < sumSq (sheetProj v).2})
    (h' : (T.restrict O hO).Fits f' I) (h : (K.restrict U hU).Fits f I) :
    SSet.π₀.mk ((T.restrict O hO).cell f' hf' I h') =
      SSet.π₀.mk ((K.restrict U hU).cell f hf I h) := by
  subst hO' hU'
  have hmaps : MapsTo (sheetMap ε) (T.restrict _ hO).carrier (K.restrict _ hU).carrier :=
    fun w hw => by
    have hr : 7 / 5 < sumSq w.2 := hw.2
    refine ⟨hK ▸ sheetMap_mem_hyperboloid hε (hT ▸ hw.1 : w ∈ sphereProd a ×ˢ univ).1 hr.le, ?_,
      by rwa [sheetProj_sheetMap]⟩
    show 0 < ε * (ε * sheetHeight (sumSq w.2))
    rw [← mul_assoc, ← sq, hε, one_mul]
    exact sheetHeight_pos _
  refine StructuredSubset.piZero_mk_cell_eq_of_transport
    (T.restrict _ hO) (K.restrict _ hU)
    (contDiff_sheetMap ε) contDiff_sheetProj hmaps
    (fun v hv => ⟨hT ▸ ⟨(hK ▸ hv.1 : v ∈ hyperboloid a).1, mem_univ _⟩, hv.2.2⟩)
    (fun w _ => sheetProj_sheetMap ε w)
    (fun v hv => sheetMap_sheetProj hε (hK ▸ hv.1 : v ∈ hyperboloid a) hv.2.1
      (sumSq_two (sheetProj v).2 ▸ hv.2.2.le)) (fun v u u' hu => ?_) hf' hf (fun w _ => hff' w) h'
  have hw := hmaps v.2
  have hx : (u : PlaneSpace a) ∈ tangentSpace T.carrier (v : PlaneSpace a) :=
    (tangentSpace_inter_of_isOpen hO v.2.2 : tangentSpace _ (v : PlaneSpace a) = _) ▸ u.2
  have hx' : (u' : SolidSpace a) ∈ tangentSpace K.carrier (sheetMap ε (v : PlaneSpace a)) :=
    (tangentSpace_inter_of_isOpen hU hw.2 :
      tangentSpace _ (sheetMap ε (v : PlaneSpace a)) = _) ▸ u'.2
  rw [StructuredSubset.total_restrict_mk K hU hw hw.1 u' hx' rfl,
    StructuredSubset.total_restrict_mk T hO v.2 v.2.1 u hx rfl,
    hKT _ _ v.2.2 v.2.1 hx hw.1 (hu ▸ hx')]
  exact K.total_congr rfl hu

section Circle

variable [DecidableEq κ] {i₀ : κ}

/-- The linear maps of the plane are injective on the tangent spaces. -/
theorem hyperLift_sheetMap_eq_zero (ha : a i₀ = 1) {ε : ℝ} (hε : ε ^ 2 = 1) {w : PlaneSpace a}
    (hw : w.1 ∈ sphereProd a) {x : PlaneSpace a}
    (h : hyperLift i₀ 0 0 (sheetMap ε w) (fderiv ℝ (sheetMap ε) w x) = 0) : x = 0 := by
  rw [fderiv_sheetMap_apply, hyperLift_apply, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have hc := congrArg (circleComp i₀ w.1) h1
  rw [map_add, map_smul] at hc
  simp only [sheetMap, circleComp_circleField ha hw, map_zero, smul_eq_mul, mul_one, sub_zero,
    zero_mul, add_zero, one_mul, Matrix.cons_val] at hc h1 h2
  have hx := congrFun h2 0
  have hy := congrFun h2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hx hy
  set c := circleComp i₀ w.1 x.1 with hc'
  set Y := sheetHeight (sumSq w.2)
  set D := deriv sheetHeight (sumSq w.2)
  have hD : 0 ≤ D := monotone_sheetHeight.deriv_nonneg
  have hpos : 0 < Y + 2 * D * sumSq w.2 :=
    add_pos_of_pos_of_nonneg (sheetHeight_pos _) (by have := sumSq_nonneg w.2; positivity)
  have hc0 : c = 0 := by
    refine (mul_eq_zero.1 (?_ : (Y + 2 * D * sumSq w.2) * c = 0)).resolve_left hpos.ne'
    have hy' : ε ^ 2 * (D * (2 * (w.2 0 * x.2 0 + w.2 1 * x.2 1)) - c * Y) = 0 := by
      linear_combination ε * hy
    rw [hε, one_mul] at hy'
    simp only [sumSq_two]
    linear_combination -hy' + 2 * D * w.2 0 * hx + 2 * D * w.2 1 * hc
  rw [hc0] at hc hx h1
  have h0 : x.2 0 = 0 := by linear_combination hx
  have h1' : x.2 1 = 0 := by linear_combination hc
  refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨h0, h1'⟩))
  simpa [h1'] using h1

/-- **The structure on the plane.** -/
def sheetStr (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2) (N : StructuredSubset F E n (PlaneSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    StructuredSubset F E n (PlaneSpace a) :=
  N.comap (M := sphereProd a ×ˢ univ)
    (by
      have h := isSubmanifold_sphereProd (W := Fin (1 + 1) → ℝ) a
      rwa [Module.finrank_fin_fun, ← hn] at h)
    (g := fun w => hyperProj a (sheetMap ε w))
    (L := fun w => (hyperLift i₀ 0 0 (sheetMap ε w)).comp (fderiv ℝ (sheetMap ε) w))
    (fun w hw => hN ▸ ⟨by rw [hyperProj_apply]; exact hw.1, mem_univ _⟩)
    (fun w hw x hx => by
      rw [hN, ContinuousLinearMap.comp_apply, fderiv_sheetMap_apply, hyperLift_apply,
        hyperProj_apply]
      refine (mem_tangentSpace_sphereProd
        (z := ((w.1, ![(sheetMap ε w).2 0, (sheetMap ε w).2 1]) : PlaneSpace a)) hw.1).2 fun i => ?_
      simp only [sheetMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, mul_left_comm (w.1 i _), ← Finset.mul_sum,
        sum_mul_circleField ha, mul_zero, add_zero]
      exact (mem_tangentSpace_sphereProd hw.1).1 hx i)
    (fun w hw x _ h => hyperLift_sheetMap_eq_zero ha hε hw.1 h)
    ((hyperProj a).continuous.comp (contDiff_sheetMap ε).continuous).continuousOn
    (((continuous_hyperLift_apply 0 0).comp (contDiff_sheetMap ε).continuous).clm_comp
      ((contDiff_sheetMap ε).continuous_fderiv (by simp))).continuousOn

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The sheets of a structure made from `B × ℝ²` continue to the plane. -/
theorem hasPlaneSheets_hyperStr (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2)
    (N : StructuredSubset F E n (PlaneSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ) :
    HasPlaneSheets (hyperStr ha hn N hN) := fun _ hε =>
  ⟨sheetStr ha hn N hN hε, rfl, fun _ _ _ _ _ _ _ => N.total_congr rfl rfl⟩

end Circle

end HigherBord.Torus
