/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.BoxFace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.FlatSign

/-!
# A side of the box of an arc seen from a copy

Near the long axis of a slot the half tube of an arc lies on one of the two sides of its box that
are parallel to the arc.  There the box coordinates of a copy of the rectangle are smooth; moved
into the box they give coordinates of space whose sign is the turn on the copy times the side of
the copy.

## Main definitions

* `FieldTheoryResults.CutExterior.sideBox`: the box coordinates on a side.
* `FieldTheoryResults.CutExterior.simplexRetract`: space pressed onto the standard tetrahedron.

## Main results

* `FieldTheoryResults.CutExterior.exists_preservesAt_moved_sideBox`: the sign of the moved side.
* `FieldTheoryResults.CutExterior.isLocalCycleAt_cornerSimplex`: the standard tetrahedron in space.
-/

open Set Filter Complex AlgebraicTopology Module
open RibbonGraphB (spaceCoord spaceOrientation finrank_space det3 det_spaceBasis spaceBasis_apply
  preservesAt_space_of_det3_pos)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The offsets in the half strip next to a hole that lie nearer the axis on the side `σ` than
its normal. -/
def besideAxis (σ : ℝ) : Set ℂ :=
  {o | 1 / 20 < ‖o‖ ∧ ‖o‖ < 1 / 20 + stripWidth / 2 ∧ |o.im| < |o.re| ∧ 0 < σ * o.re}

/-- The box coordinates of an offset on the side `σ`. -/
def sideBox (σ : ℝ) (b : Bool) (o : ℂ) : ℝ × ℝ × ℝ :=
  (1 / 2 + σ / 2, 1 / 2 + sheetSign b * ((‖o‖ - 1 / 20) / stripWidth), -o.im / (σ * o.re))

theorem isOpen_besideAxis (σ : ℝ) : IsOpen (besideAxis σ) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt (continuous_abs.comp continuous_im) (continuous_abs.comp continuous_re)).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_re))))

theorem abs_re_of_mem_besideAxis {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {o : ℂ}
    (ho : o ∈ besideAxis σ) : |o.re| = σ * o.re := by
  rw [← abs_of_pos ho.2.2.2, abs_mul]
  rcases hσ with rfl | rfl <;> simp

theorem tubeBox_eq_sideBox {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (b : Bool) {o : ℂ}
    (ho : o ∈ besideAxis σ) : tubeBox b o = sideBox σ b o := by
  have hne : o.re ≠ 0 := fun e => by simpa [e] using ho.2.2.2
  have hre := abs_re_of_mem_besideAxis hσ ho
  rw [tubeBox, squared, max_eq_left ho.2.2.1.le, hre, sideBox]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · rw [Complex.smul_re, smul_eq_mul]
    rcases hσ with rfl | rfl <;> field_simp <;> ring
  · rw [Complex.smul_im, smul_eq_mul]
    rcases hσ with rfl | rfl <;> field_simp

theorem sideBox_mem_Ioo {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (b : Bool) {o : ℂ}
    (ho : o ∈ besideAxis σ) :
    (sideBox σ b o).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (sideBox σ b o).2.2 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ho
  have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
  refine ⟨?_, ?_⟩
  · have a : 0 < (‖o‖ - 1 / 20) / stripWidth := div_pos (by linarith) hw
    have a' : (‖o‖ - 1 / 20) / stripWidth < 1 / 2 := by
      rw [div_lt_iff₀ hw]
      linarith
    cases b <;> simp only [sideBox, sheetSign, cond_true, cond_false, mem_Ioo] <;>
      constructor <;> linarith
  · have h : |-o.im / (σ * o.re)| < 1 := by
      rw [abs_div, abs_neg, div_lt_one (abs_pos.2 h₃.ne'), abs_mul]
      rcases hσ with rfl | rfl <;> simpa using h₂
    exact abs_lt.1 h

theorem continuousOn_sideBox (σ : ℝ) (b : Bool) : ContinuousOn (sideBox σ b) (besideAxis σ) :=
  continuousOn_const.prodMk
    ((Continuous.continuousOn (by fun_prop)).prodMk
      ((continuous_im.neg.continuousOn).div (continuous_const.mul continuous_re).continuousOn
        fun _ ho => ho.2.2.2.ne'))

/-- The barycentric coordinates of a point of space pressed onto the standard tetrahedron. -/
def simplexRetract : C(ℝ × ℝ × ℝ, stdSimplex ℝ (Fin 4)) where
  toFun v :=
    let p := (max 0 v.1, max 0 v.2.1, max 0 v.2.2)
    let t := max 1 (p.1 + p.2.1 + p.2.2)
    ⟨![1 - (p.1 + p.2.1 + p.2.2) / t, p.1 / t, p.2.1 / t, p.2.2 / t], fun i => by
      have ht : 0 < t := lt_max_of_lt_left one_pos
      fin_cases i <;>
        simp [div_le_one ht, t, p, div_nonneg], by
      rw [Fin.sum_univ_four]
      simp
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hp : ∀ v : ℝ × ℝ × ℝ, max 1 (max 0 v.1 + max 0 v.2.1 + max 0 v.2.2) ≠ 0 := fun v =>
      (lt_max_of_lt_left one_pos).ne'
    fin_cases i <;> simp <;> fun_prop (disch := exact hp)

/-- The corners of the standard tetrahedron in space. -/
def spaceCorner : Fin 4 → ℝ × ℝ × ℝ :=
  ![0, (1, 0, 0), (0, 1, 0), (0, 0, 1)]

theorem affine_spaceCorner (y : stdSimplex ℝ (Fin 4)) :
    SingularSimplex.affine spaceCorner y = ((y 1 : ℝ), (y 2 : ℝ), (y 3 : ℝ)) := by
  rw [SingularSimplex.affine_apply, Fin.sum_univ_four]
  simp [spaceCorner]

theorem simplexRetract_affine (y : stdSimplex ℝ (Fin 4)) :
    simplexRetract (SingularSimplex.affine spaceCorner y) = y := by
  have h : (y 0 : ℝ) + y 1 + y 2 + y 3 = 1 := by
    have := y.2.2
    rwa [Fin.sum_univ_four] at this
  have h₀ : ∀ i, (0 : ℝ) ≤ y i := y.2.1
  have := h₀ 0
  rw [affine_spaceCorner]
  refine Subtype.ext (funext fun i => ?_)
  simp only [simplexRetract, ContinuousMap.coe_mk, max_eq_right (h₀ _),
    max_eq_left (show (y 1 : ℝ) + y 2 + y 3 ≤ 1 by linarith), div_one]
  fin_cases i
  · show 1 - ((y 1 : ℝ) + y 2 + y 3) = y 0
    linarith
  all_goals rfl

/-- Only an inner point is pressed onto an inner point. -/
theorem eq_of_simplexRetract_pos {v : ℝ × ℝ × ℝ} (h : ∀ i, 0 < simplexRetract v i) :
    v = ((simplexRetract v 1 : ℝ), (simplexRetract v 2 : ℝ), (simplexRetract v 3 : ℝ)) := by
  set p := (max 0 v.1, max 0 v.2.1, max 0 v.2.2)
  have e₁ : (simplexRetract v 1 : ℝ) = p.1 / max 1 (p.1 + p.2.1 + p.2.2) := rfl
  have e₂ : (simplexRetract v 2 : ℝ) = p.2.1 / max 1 (p.1 + p.2.1 + p.2.2) := rfl
  have e₃ : (simplexRetract v 3 : ℝ) = p.2.2 / max 1 (p.1 + p.2.1 + p.2.2) := rfl
  have e₀ : (simplexRetract v 0 : ℝ) =
      1 - (p.1 + p.2.1 + p.2.2) / max 1 (p.1 + p.2.1 + p.2.2) := rfl
  have hm : ∀ a : ℝ, 0 < max 0 a / max 1 (p.1 + p.2.1 + p.2.2) → max 0 a = a := fun a ha => by
    refine max_eq_right (le_of_not_gt fun ha' => ?_)
    rw [max_eq_left ha'.le, zero_div] at ha
    exact lt_irrefl _ ha
  have ht : max 1 (p.1 + p.2.1 + p.2.2) = 1 := max_eq_left (le_of_not_gt fun ht => by
    have := h 0
    rw [e₀, max_eq_right ht.le, div_self (by linarith), sub_self] at this
    exact lt_irrefl _ this)
  rw [e₁, e₂, e₃, ht, div_one, div_one, div_one]
  exact Prod.ext (hm _ (e₁ ▸ h 1)).symm (Prod.ext (hm _ (e₂ ▸ h 2)).symm (hm _ (e₃ ▸ h 3)).symm)

/-- **The standard tetrahedron is a local cycle of space** at its inner points. -/
theorem isLocalCycleAt_cornerSimplex {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) :
    Manifold.IsLocalCycleAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine spaceCorner)) 1)
      (SingularSimplex.affine spaceCorner y) := by
  have hg : ContinuousOn (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ := continuousOn_id
  have e : affineSimplexOn hg spaceCorner (fun t => mem_univ _) =
      SingularSimplex.ofMap (SingularSimplex.affine spaceCorner) := rfl
  rw [← e]
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq finrank_space hg univ_mem rfl
    BoundarylessManifold.isInteriorPoint (fun q _ h => h) (ContinuousLinearEquiv.refl ℝ _) ?_
    spaceCorner (fun t => mem_univ _) y hy rfl
    ((Basis.ofEquivFun spaceCoord).reindex (finCongr finrank_space.symm)) (fun i k hk => ?_) 1
    (Or.inl ⟨rfl, rfl⟩)
  · refine (hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    exact congrArg (fun φ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) => φ v)
      (chartAt_self_eq (H := ℝ × ℝ × ℝ) (x := SingularSimplex.affine spaceCorner y))
  · show (((Basis.ofEquivFun spaceCoord).reindex (finCongr finrank_space.symm)) i : ℝ × ℝ × ℝ) =
      spaceCorner k - spaceCorner 0
    rw [Basis.reindex_apply]
    obtain ⟨i, hi⟩ := i
    have hi' : i < 3 := finrank_space ▸ hi
    rw [show k = (⟨i + 1, by omega⟩ : Fin (3 + 1)) from Fin.ext hk]
    interval_cases i <;> simp [spaceCorner, spaceBasis_apply, finCongr]

variable {σ : ℝ} {b : Bool} {F : ℂ → ℂ} {u₀ : ℂ}

/-- **A side moved into the box is space**, turning as the copy does on the side of the copy. -/
theorem exists_preservesAt_moved_sideBox (hσ : σ = 1 ∨ σ = -1) (hF : DifferentiableAt ℝ F u₀)
    (ho : F u₀ ∈ besideAxis σ) (hdet : (fderiv ℝ F u₀).det ≠ 0) (r : ℝ)
    (a₁ a₂ : ℝ) (hu₀ : u₀ = ⟨a₁, a₂⟩) (s : ℝ) :
    let W : ℝ × ℝ × ℝ → ℂ := fun v => ⟨v.1 + v.2.2 * a₁, v.2.1 + v.2.2 * a₂⟩
    let Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
      sideBox σ b (F (W v)) + (-(σ / 2) * v.2.2 * max 0 (1 - ‖W v - u₀‖ ^ 2 / r ^ 2), 0, 0)
    DifferentiableAt ℝ Ψ ((1 - s) * a₁, (1 - s) * a₂, s) ∧
      (if 0 < sheetSign b * (fderiv ℝ F u₀).det then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else CutOrientation.reversedSpace).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Ψ
        ((1 - s) * a₁, (1 - s) * a₂, s) := by
  intro W Ψ
  set p : ℝ × ℝ × ℝ := ((1 - s) * a₁, (1 - s) * a₂, s)
  have hWp : W p = u₀ := by
    rw [hu₀]
    apply Complex.ext <;> simp [W, p] <;> ring
  set D := fderiv ℝ F u₀ with hD
  let Z : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))
  let Wl : (ℝ × ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + a₁ • Z).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)) + a₂ • Z))
  have hW : HasFDerivAt W Wl p := by
    refine Wl.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    apply Complex.ext <;> simp [W, Wl, Z, mul_comm]
  have hF' : HasFDerivAt F D (W p) := by
    rw [hWp]
    exact hF.hasFDerivAt
  have hDW : HasFDerivAt (fun v => F (W v)) (D.comp Wl) p := hF'.comp p hW
  set o := F u₀
  have hre : HasFDerivAt (fun v => (F (W v)).re) (reCLM.comp (D.comp Wl)) p :=
    reCLM.hasFDerivAt.comp p hDW
  have him : HasFDerivAt (fun v => (F (W v)).im) (imCLM.comp (D.comp Wl)) p :=
    imCLM.hasFDerivAt.comp p hDW
  have hσre : 0 < σ * o.re := ho.2.2.2
  have hn : (0 : ℝ) < ‖o‖ := by linarith [ho.1]
  have hsq : 0 < o.re ^ 2 + o.im ^ 2 := by
    have := ho.1
    rw [Complex.norm_eq_sqrt_sq_add_sq] at hn
    exact Real.sqrt_pos.1 hn
  have hy : HasFDerivAt
      (fun v => 1 / 2 + sheetSign b * ((‖F (W v)‖ - 1 / 20) / stripWidth))
      (sheetSign b • (stripWidth⁻¹ • (‖o‖⁻¹ •
        (o.re • reCLM.comp (D.comp Wl) + o.im • imCLM.comp (D.comp Wl))))) p := by
    have h := ((hre.pow 2).add (him.pow 2)).sqrt (by simpa [hWp] using hsq.ne')
    have h' := ((((h.sub_const (1 / 20)).mul_const stripWidth⁻¹).const_mul (sheetSign b)).const_add
      (1 / 2))
    refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
    · simp [Complex.norm_eq_sqrt_sq_add_sq, div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun w => ?_
      simp [hWp, Complex.norm_eq_sqrt_sq_add_sq, o]
      ring
  have hz : HasFDerivAt (fun v => -(F (W v)).im / (σ * (F (W v)).re))
      ((σ * o.re ^ 2)⁻¹ •
        (o.im • reCLM.comp (D.comp Wl) - o.re • imCLM.comp (D.comp Wl))) p := by
    have hne : σ * (F (W p)).re ≠ 0 := hWp.symm ▸ hσre.ne'
    have h := him.neg.mul (HasFDerivAt.comp p (hasFDerivAt_inv hne) (hre.const_mul σ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · have h0 : o.re ≠ 0 := fun e => by simp [e] at hσre
      refine ContinuousLinearMap.ext fun w => ?_
      simp [hWp, o]
      rcases hσ with rfl | rfl <;> field_simp <;> ring
  have hx : HasFDerivAt
      (fun v => 1 / 2 + σ / 2 + -(σ / 2) * v.2.2 * max 0 (1 - ‖W v - u₀‖ ^ 2 / r ^ 2))
      (-(σ / 2) • Z) p := by
    have h₁ : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2) Z p := Z.hasFDerivAt
    have hWre : HasFDerivAt (fun v => (W v).re - u₀.re) (reCLM.comp Wl) p :=
      (reCLM.hasFDerivAt.comp p hW).sub_const _
    have hWim : HasFDerivAt (fun v => (W v).im - u₀.im) (imCLM.comp Wl) p :=
      (imCLM.hasFDerivAt.comp p hW).sub_const _
    have h₂ : HasFDerivAt
        (fun v => 1 - (((W v).re - u₀.re) ^ 2 + ((W v).im - u₀.im) ^ 2) / r ^ 2)
        (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p := by
      refine ((((hWre.pow 2).add (hWim.pow 2)).mul_const (r ^ 2)⁻¹).const_sub 1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => ?_
      simp [hWp]
    have heq : ∀ v, ‖W v - u₀‖ ^ 2 = ((W v).re - u₀.re) ^ 2 + ((W v).im - u₀.im) ^ 2 := fun v => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have h₃ : HasFDerivAt (fun v => max 0 (1 - ‖W v - u₀‖ ^ 2 / r ^ 2))
        (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p := by
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [h₂.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) <
        1 - (((W p).re - u₀.re) ^ 2 + ((W p).im - u₀.im) ^ 2) / r ^ 2 by simp [hWp]))] with v hv
      rw [heq, max_eq_right hv.le]
    refine (((h₁.const_mul (-(σ / 2))).mul h₃).const_add (1 / 2 + σ / 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp [hWp]
  set Q := (-(σ / 2) • Z).prod ((sheetSign b • (stripWidth⁻¹ • (‖o‖⁻¹ •
      (o.re • reCLM.comp (D.comp Wl) + o.im • imCLM.comp (D.comp Wl))))).prod
    ((σ * o.re ^ 2)⁻¹ • (o.im • reCLM.comp (D.comp Wl) - o.re • imCLM.comp (D.comp Wl))))
  have hΨ : HasFDerivAt Ψ Q p := by
    refine (hx.prodMk (hy.prodMk hz)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp [Ψ, sideBox, W]
  refine ⟨hΨ.differentiableAt, ?_⟩
  have k₁ : Wl (1, 0, 0) = 1 := by apply Complex.ext <;> simp [Wl, Z]
  have k₂ : Wl (0, 1, 0) = I := by apply Complex.ext <;> simp [Wl, Z]
  have key : det3 (Q (1, 0, 0)) (Q (0, 1, 0)) (Q (0, 0, 1)) =
      ‖o‖ / (2 * stripWidth * o.re ^ 2) * (sheetSign b * D.det) := by
    have hn2 : ‖o‖ ^ 2 = o.re ^ 2 + o.im ^ 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt hsq.le]
    have h0 : o.re ≠ 0 := fun e => by simp [e] at hσre
    rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq]
    simp only [Q, det3, ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul,
      add_apply, sub_apply, ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, k₁, k₂]
    rw [show Z (1, 0, 0) = 0 from rfl, show Z (0, 1, 0) = 0 from rfl,
      show Z (0, 0, 1) = 1 from rfl]
    have hw : (stripWidth : ℝ) ≠ 0 := by norm_num [stripWidth]
    rcases hσ with rfl | rfl <;> field_simp <;> linear_combination
      sheetSign b * ((D 1).im * (D I).re - (D 1).re * (D I).im) * hn2
  have hpos : 0 < ‖o‖ / (2 * stripWidth * o.re ^ 2) := by
    have h0 : o.re ≠ 0 := fun e => by simp [e] at hσre
    have : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
    positivity
  split_ifs with h
  · exact preservesAt_space_of_det3_pos (by rw [hΨ.fderiv, key]; exact mul_pos hpos h)
  · refine Manifold.Orientation.preservesAt_neg_left_iff.2
      (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
        (mfderiv_eq_fderiv.trans hΨ.fderiv) ?_)
    rw [CutOrientation.det_eq_det3, key]
    have hb : sheetSign b ≠ 0 := by cases b <;> simp [sheetSign]
    exact mul_neg_of_pos_of_neg hpos ((not_lt.1 h).lt_of_ne (mul_ne_zero hb hdet))

end FieldTheoryResults.CutExterior

end
