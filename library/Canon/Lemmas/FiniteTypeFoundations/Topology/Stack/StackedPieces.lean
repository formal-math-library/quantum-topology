/-
The tubes of one of two stacked cubes seen in the stack.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.BoxTubes
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.PeriodicGlue
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation

/-!
# One of two stacked cubes

The tubes of a tangle in a box of width `2` are put into one half of the cube; read in the box of
twice the height they follow the tangle, moved up by its height for the upper half.

## Main results

* `FiniteTypeFoundations.halfMap`: the two halves of the cube, given by the sign `1` or `-1`.
* `FiniteTypeFoundations.stackPoint`: from the cube to the box of twice the height.
* `FiniteTypeFoundations.stackPiece_spec`: a tube in a half follows the moved tangle.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The map of the cube onto its upper half for `e = 1`, onto its lower half for `e = -1`. -/
def halfMap (e : ℝ) (q : Space) : Space :=
  !₂[q 0, q 1, (q 2 + e) / 2]

theorem upperHalf_eq_halfMap : upperHalf = halfMap 1 := rfl

theorem lowerHalf_eq_halfMap : lowerHalf = halfMap (-1) := by
  ext q i
  fin_cases i <;> simp [lowerHalf, halfMap, sub_eq_add_neg]

/-- The linear part of `halfMap`. -/
def halveHeight : Space →L[ℝ] Space :=
  (coordScale ![1, 1, 1 / 2] fun i => by fin_cases i <;> norm_num : Space →L[ℝ] Space)

theorem halfMap_eq (e : ℝ) (q : Space) : halfMap e q = halveHeight q + !₂[0, 0, e / 2] := by
  ext i
  fin_cases i <;> simp [halfMap, halveHeight]
  ring

theorem contDiff_halfMap (e : ℝ) : ContDiff ℝ ∞ (halfMap e) := by
  rw [show halfMap e = fun q => halveHeight q + !₂[0, 0, e / 2] from funext (halfMap_eq e)]
  exact halveHeight.contDiff.add contDiff_const

theorem hasFDerivAt_halfMap (e : ℝ) (q : Space) : HasFDerivAt (halfMap e) halveHeight q := by
  rw [show halfMap e = fun q => halveHeight q + !₂[0, 0, e / 2] from funext (halfMap_eq e)]
  exact halveHeight.hasFDerivAt.add_const _

/-- A point of the cube in the box of width `2` and twice the height `H`. -/
def stackPoint (H : ℝ) (q : Space) : ℝ × ℝ × ℝ :=
  (q 0 + 1, q 1, H * (q 2 + 1))

/-- A vector of the box of twice the height `H` seen in the cube. -/
def stackVec (H : ℝ) (v : ℝ × ℝ × ℝ) : Space :=
  !₂[v.1, v.2.1, v.2.2 / H]

theorem stackPoint_injective {H : ℝ} (hH : H ≠ 0) : Function.Injective (stackPoint H) := by
  intro p q h
  simp only [stackPoint, Prod.mk.injEq, add_left_inj, mul_eq_mul_left_iff, hH, or_false] at h
  ext i
  fin_cases i <;> simp [h]

theorem contDiff_stackPoint (H : ℝ) : ContDiff ℝ ∞ (stackPoint H) := by
  unfold stackPoint
  fun_prop

theorem stackPoint_mem_openBox {H : ℝ} (hH : 0 < H) {q : Space} (hq : q ∈ openCube) :
    stackPoint H q ∈ TangleB.openBox 2 (2 * H) := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [abs_lt] at h0 h1 h2
  refine ⟨?_, ?_, h1.1, h1.2, ?_, ?_⟩ <;> simp only [stackPoint] <;> nlinarith

/-- The centre of an end disc lies in the cube, strictly inside its sides. -/
theorem abs_endPoint_lt {g f : ℕ} (a : ArcIndex g f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |(endPoint a b w : Space) 0| < 1 ∧ |(endPoint a b w : Space) 1| < 1 ∧
      (endPoint a b w : Space) 2 = faceHeight (ArcIndex.isTop a) := by
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  rw [← flatEnd_eq a b (hw.trans (by norm_num))]
  have hx := abs_le.1 (le_sub_iff_add_le.2 (ArcIndex.abs_midX_add_le a))
  have hf := ArcIndex.footWidth_pos a
  refine ⟨?_, ?_, by simp [flatEnd]⟩
  · have e := ArcIndex.endX_eq_midX_add (a := a) b
    have hh : ArcIndex.height a = 1 ∨ ArcIndex.height a = -1 := by
      cases a <;> simp [ArcIndex.height]
    simp only [flatEnd, Matrix.cons_val_zero, e, abs_lt]
    rcases hh with hh | hh <;> rw [hh] <;> cases b <;> cases ArcIndex.rightEnd a _ <;>
      simp <;> constructor <;> nlinarith
  · simp only [flatEnd, Matrix.cons_val_one, Matrix.cons_val_zero, abs_lt]
    constructor <;> linarith

/-- An interior point stays in the open cube in either half; so does the inside of the seam. -/
theorem halfMap_mem_openCube {e : ℝ} (he : |e| = 1) {q : Space} (h0 : |q 0| < 1) (h1 : |q 1| < 1)
    (h2 : |q 2| < 1 ∨ q 2 = -e) : halfMap e q ∈ openCube := by
  refine ⟨by simpa [halfMap] using h0, by simpa [halfMap] using h1, ?_⟩
  have h : |q 2 + e| < 2 := by
    rcases h2 with h2 | h2
    · exact (abs_add_le _ _).trans_lt (by linarith)
    · rw [h2, neg_add_cancel, abs_zero]
      norm_num
  simp only [halfMap, Matrix.cons_val, abs_div, abs_two]
  linarith

/-- The upper half lies over the seam, the lower half strictly below it. -/
theorem upperHalf_ne_lowerHalf {x y : Space} (hx : -1 ≤ x 2) (hy : y 2 < 1) :
    upperHalf x ≠ lowerHalf y := fun h => by
  have h2 := congrArg (fun v : Space => v 2) h
  simp [upperHalf, lowerHalf] at h2
  linarith

/-- Two differentiable curves equal on an interval or on the line have the same velocities
there. -/
theorem deriv_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : ℝ → E}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h : EqOn u v s) {t : ℝ} (ht : t ∈ s) : deriv u t = deriv v t :=
  (hs t ht).eq_deriv _ (hu t).hasDerivAt.hasDerivWithinAt
    ((hv t).hasDerivAt.hasDerivWithinAt.congr h (h ht))

/-- The curve of a tube in a half, in the box of twice the height. -/
def stackCurve (H : ℝ) (P : ℝ × ℂ → Space) (t : ℝ) : ℝ × ℝ × ℝ :=
  stackPoint H (P (t, 0))

theorem contDiff_stackCurve (H : ℝ) {P : ℝ × ℂ → Space} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (stackCurve H P) :=
  (contDiff_stackPoint H).comp (hP.comp (contDiff_id.prodMk contDiff_const))

/-- A curve of a box seen in the cube has the velocity of the curve seen in the cube. -/
theorem hasDerivAt_boxToCube {a b c : ℕ} (T : TangleB (a + b) c) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (t : ℝ) :
    HasDerivAt (fun u => boxToCube T (γ u)) (boxToCubeLinear T (deriv γ t)) t := by
  have h := (hγ t).hasDerivAt
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have h1 : HasDerivAt (fun u => (γ u).1) (deriv γ t).1 t :=
    (hasFDerivAt_fst.comp_hasDerivAt t h :)
  have h2 : HasDerivAt (fun u => (γ u).2.1) (deriv γ t).2.1 t :=
    ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt t h :)
  have h3 : HasDerivAt (fun u => (γ u).2.2) (deriv γ t).2.2 t :=
    ((hasFDerivAt_snd.comp _ hasFDerivAt_snd).comp_hasDerivAt t h :)
  fin_cases i
  · simpa [boxToCube, boxToCubeLinear] using ((h1.const_mul 2).div_const T.width).sub_const 1
  · simpa [boxToCube, boxToCubeLinear] using h2
  · simpa [boxToCube, boxToCubeLinear] using ((h3.const_mul 2).div_const T.height).sub_const 1

/-- **A tube in a half of the cube.**  In the box of twice the height its core is the curve
moved up by `H (e + 1) / 2`, and its framing is that of the curve. -/
theorem stackPiece_spec {a b c : ℕ} {T : TangleB (a + b) c} (hw : T.width = 2) (e : ℝ)
    {γ v : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {K : ℝ × ℂ → Space}
    (hK : IsTubeAlong (fun t => boxToCube T (γ t)) (fun t => boxToCubeLinear T (v t)) s K)
    {t : ℝ} (ht : t ∈ s) :
    stackCurve T.height (halfMap e ∘ K) t = γ t + (0, 0, T.height * (e + 1) / 2) ∧
      deriv (stackCurve T.height (halfMap e ∘ K)) t = deriv γ t ∧
      ∃ c d : ℝ, 0 < c ∧ fderiv ℝ (halfMap e ∘ K) (t, 0) (0, 1) =
        c • stackVec T.height (v t) + d • stackVec T.height (deriv γ t) := by
  have hH := T.height_pos.ne'
  obtain ⟨hsm, hcore⟩ := hK
  have hpt : EqOn (stackCurve T.height (halfMap e ∘ K))
      (fun u => γ u + (0, 0, T.height * (e + 1) / 2)) s := fun u hu => by
    have hk : K (u, 0) = boxToCube T (γ u) := (hcore u hu).1
    simp only [stackCurve, stackPoint, Function.comp_apply, hk, halfMap, boxToCube, hw]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    field_simp
    ring
  have hder : deriv (stackCurve T.height (halfMap e ∘ K)) t = deriv γ t := by
    rw [deriv_eq_of_eqOn hs ((contDiff_stackCurve _ ((contDiff_halfMap e).comp hsm)).differentiable
      (by norm_num)) ((hγ.differentiable (by norm_num)).add_const _) hpt ht, deriv_add_const]
  refine ⟨hpt ht, hder, ?_⟩
  obtain ⟨c', d, hc, hf⟩ := (hcore t ht).2
  have hbox := hasDerivAt_boxToCube T (hγ.differentiable (by norm_num)) t
  have hvec : ∀ x, halveHeight (boxToCubeLinear T x) = stackVec T.height x := fun x => by
    ext i
    fin_cases i <;> simp [halveHeight, boxToCubeLinear, stackVec, hw]
    ring
  refine ⟨c', d, hc, ?_⟩
  rw [((hasFDerivAt_halfMap e _).comp _ (hsm.differentiable (by norm_num) _).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, hf, hbox.deriv, map_add, map_smul, map_smul, hvec, hvec]

end FiniteTypeFoundations

end
