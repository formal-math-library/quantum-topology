/-
The standard coupon squeezed into a slab in which its legs are straight.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexMap
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# The standard coupon with straight legs

## Main results

* `DefectTQFT.exists_standardSlab`: all of space is squeezed into a neighbourhood of the standard
  square, which is fixed, and the legs of the standard coupon go to straight lines across its bases.
-/

open RibbonGraphB Set Function RibbonDiagramB SkeinStructure.GraphBasis
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT

/-- The sideways progress of the legs of the standard coupon at the height `z`. -/
def slabStep (z : ℝ) : ℝ :=
  legStep false (3 * z) * legStep true (3 * z - 2)

theorem slabStep_mem (z : ℝ) : slabStep z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (legStep_nonneg _ _) (legStep_nonneg _ _),
    mul_le_one₀ (legStep_le_one _ _) (legStep_nonneg _ _) (legStep_le_one _ _)⟩

theorem contDiff_slabStep : ContDiff ℝ ∞ slabStep :=
  ((contDiff_legStep false).comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_legStep true).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Along a leg of the standard coupon, continued beyond the face. -/
theorem slabStep_leg (top : Bool) {y s : ℝ} (hs : if top then 0 ≤ s else s ≤ 1) :
    slabStep (leg top y s).2.2 = legStep top s := by
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;>
    simp only [leg_apply, slabStep, Bool.false_eq_true, if_false, if_true]
  · rw [legStep_of_attached true (s := 3 * (0 + s / 3) - 2) (by simp; linarith), mul_one]
    congr 1
    ring
  · rw [legStep_of_attached false (s := 3 * (2 / 3 + s / 3)) (by simp; linarith), one_mul]
    congr 1
    ring

/-- **A slab with straight legs.** -/
theorem exists_standardSlab {r : ℝ} (hr : 0 < r) :
    ∃ (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (C : ℝ → ℝ), ContDiff ℝ ∞ F ∧ Injective F ∧
      (∀ p, 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0)) (fderiv ℝ F p (0, 0, 1))) ∧
      (∀ p, F p ∈ Metric.thickening r (square '' unitSquare)) ∧
      (∀ q ∈ unitSquare, F (square q) = square q) ∧ (∀ p, (F p).2.2 = C p.2.2) ∧
      IsSquash (1 / 3 - r) (1 / 3) (2 / 3) (2 / 3 + r) C ∧
      ∀ top, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ s, (if top then 0 ≤ s else s ≤ 1) →
        F (leg top y s) = (1 / 2, 1 / 4 + y / 2, C (leg top y s).2.2) ∧
          ∃ μ > (0 : ℝ), fderiv ℝ F (leg top y s) (1, 0, 0) = (μ, 0, 0) := by
  obtain ⟨A, hA, hA', hAm, hAid⟩ := Skein.Bigon.exists_compressLineIcc (l := 1 / 2 - r)
    (lo := 1 / 2 - r / 2) (hi := 1 / 2 + r / 2) (r := 1 / 2 + r) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨Q, hQ, hQ', hQm, hQid⟩ := Skein.Bigon.exists_compressLineIcc (l := 1 / 4 - r)
    (lo := 1 / 4) (hi := 3 / 4) (r := 3 / 4 + r) (by linarith) (by norm_num) (by linarith)
  obtain ⟨C, hC, hC', hCm, hCid⟩ := Skein.Bigon.exists_compressLineIcc (l := 1 / 3 - r)
    (lo := 1 / 3) (hi := 2 / 3) (r := 2 / 3 + r) (by linarith) (by norm_num) (by linarith)
  have hA2 : A (1 / 2) = 1 / 2 := hAid _ ⟨by linarith, by linarith⟩
  have hden : ∀ z, 0 < 2 - slabStep z := fun z => by linarith [(slabStep_mem z).2]
  let w (p : ℝ × ℝ × ℝ) : ℝ := 1 / 4 + (p.2.1 - slabStep p.2.2 / 4) / (2 - slabStep p.2.2)
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => slabStep p.2.2 :=
    contDiff_slabStep.comp contDiff_snd.snd
  have hw : ContDiff ℝ ∞ w := contDiff_const.add ((contDiff_snd.fst.sub (hθ.div_const _)).div
    (contDiff_const.sub hθ) fun p => (hden _).ne')
  let F (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (A p.1, Q (w p), C p.2.2)
  have hF : ContDiff ℝ ∞ F :=
    (hA.comp contDiff_fst).prodMk ((hQ.comp hw).prodMk (hC.comp contDiff_snd.snd))
  have hd1 : ∀ p, fderiv ℝ F p (1, 0, 0) = (deriv A p.1, 0, 0) := fun p => by
    refine fderiv_apply_eq_of_line (hF.differentiable (by simp) p) ?_
    have h : HasDerivAt (fun t : ℝ => A (p.1 + t)) (deriv A p.1) 0 := by
      have := (hA.differentiable (by simp) (p.1 + 0)).hasDerivAt.comp_const_add p.1 0
      simpa using this
    simpa [F, w] using h.prodMk ((hasDerivAt_const (0 : ℝ) (Q (w p))).prodMk
      (hasDerivAt_const (0 : ℝ) (C p.2.2)))
  have hd2 : ∀ p, fderiv ℝ F p (0, 1, 0) = (0, deriv Q (w p) / (2 - slabStep p.2.2), 0) :=
    fun p => by
      refine fderiv_apply_eq_of_line (hF.differentiable (by simp) p) ?_
      have h1 : HasDerivAt (fun t : ℝ => 1 / 4 + (p.2.1 + t - slabStep p.2.2 / 4) /
          (2 - slabStep p.2.2)) (1 / (2 - slabStep p.2.2)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add p.2.1).sub_const _).div_const _).const_add _
      have h2 : HasDerivAt Q (deriv Q (w p)) (1 / 4 + (p.2.1 + 0 - slabStep p.2.2 / 4) /
          (2 - slabStep p.2.2)) := by
        rw [add_zero]
        exact (hQ.differentiable (by simp) _).hasDerivAt
      have h := (h2.comp (0 : ℝ) h1).congr_deriv (mul_one_div _ _)
      simpa [F, w] using (hasDerivAt_const (0 : ℝ) (A p.1)).prodMk (h.prodMk
        (hasDerivAt_const (0 : ℝ) (C p.2.2)))
  have hd3 : ∀ p, (fderiv ℝ F p (0, 0, 1)).2.2 = deriv C p.2.2 := fun p => by
    have h := (hF.differentiable (by simp) p).hasFDerivAt.snd.snd
    have h' := ((hC.differentiable (by simp) p.2.2).hasDerivAt.hasFDerivAt.comp p
      (hasFDerivAt_snd.comp p hasFDerivAt_snd))
    simpa using DFunLike.congr_fun (h.unique h') (0, 0, 1)
  refine ⟨F, C, hF, fun p p' h => ?_, fun p => ?_, fun p => ?_, fun q hq => ?_, fun _ => rfl,
    ⟨hC, hC', hCm, hCid⟩, fun top y hy s hs => ⟨?_, deriv A _, hA' _, hd1 _⟩⟩
  · simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := (strictMono_of_deriv_pos hA').injective h1
    have e3 := (strictMono_of_deriv_pos hC').injective h3
    have e2 := (strictMono_of_deriv_pos hQ').injective h2
    simp only [w, e3, add_right_inj, div_left_inj' (hden p'.2.2).ne', sub_left_inj] at e2
    exact Prod.ext e1 (Prod.ext e2 e3)
  · rw [hd1, hd2]
    have h : det3 (deriv A p.1, 0, 0) (0, deriv Q (w p) / (2 - slabStep p.2.2), 0)
        (fderiv ℝ F p (0, 0, 1)) =
          deriv A p.1 * (deriv Q (w p) / (2 - slabStep p.2.2)) * deriv C p.2.2 := by
      rw [← hd3]
      simp only [det3]
      ring
    rw [h]
    exact mul_pos (mul_pos (hA' _) (div_pos (hQ' _) (hden _))) (hC' _)
  · have hclamp : ∀ {lo hi x : ℝ}, lo ≤ hi → x ∈ Ioo (lo - r) (hi + r) →
        ∃ x' ∈ Icc lo hi, |x - x'| < r := fun {lo hi x} hlo hx => by
      refine ⟨max lo (min x hi), ⟨le_max_left _ _, max_le hlo (min_le_right _ _)⟩, abs_lt.2 ?_⟩
      rcases le_total x hi with h | h
      · rw [min_eq_left h]
        rcases le_total lo x with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hx.1]
      · rw [min_eq_right h, max_eq_right hlo]; constructor <;> linarith [hx.2]
    obtain ⟨y, hy, hy'⟩ := hclamp (by norm_num) (hQm (w p))
    obtain ⟨z, hz, hz'⟩ := hclamp (by norm_num) (hCm p.2.2)
    refine Metric.mem_thickening_iff.2 ⟨_, ⟨(2 * (y - 1 / 4), 3 * (z - 1 / 3)),
      ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩, ?_⟩
    rw [show square (2 * (y - 1 / 4), 3 * (z - 1 / 3)) = (1 / 2, y, z) by
      simp only [square]; ring_nf, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith [(hAm p.1).1], by linarith [(hAm p.1).2]⟩)
      (max_lt hy' hz')
  · have h1 : slabStep (square q).2.2 = 1 := by
      rw [slabStep, legStep_of_attached false, legStep_of_attached true, one_mul] <;>
        simp only [Bool.false_eq_true, if_false, if_true, square] <;> linarith [hq.2.1, hq.2.2]
    have h2 : w (square q) = (square q).2.1 := by
      simp only [w, h1]
      ring
    simp only [F, h2]
    rw [hQid _ ⟨by simp only [square]; linarith [hq.1.1], by simp only [square]; linarith [hq.1.2]⟩,
      hCid _ ⟨by simp only [square]; linarith [hq.2.1], by simp only [square]; linarith [hq.2.2]⟩,
      show (square q).1 = 1 / 2 from rfl, hA2]
    rfl
  · have h1 : w (leg top y s) = 1 / 4 + y / 2 := by
      have h := hden (leg top y s).2.2
      simp only [w, slabStep_leg top hs] at h ⊢
      simp only [leg_apply]
      field_simp
      ring
    simp only [F, h1]
    rw [hQid _ ⟨by linarith [hy.1], by linarith [hy.2]⟩, show (leg top y s).1 = 1 / 2 from rfl, hA2]

end DefectTQFT

end
