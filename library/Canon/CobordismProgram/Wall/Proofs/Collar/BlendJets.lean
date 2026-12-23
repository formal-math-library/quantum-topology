import Canon.CobordismProgram.Wall.Proofs.Collar.Blend
import Canon.Lemmas.CobordismLow.Generic.Hermite
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Jets of blended perturbations

The blend of a collar is one of the blends with a weight in the first position.  Where the weight
is one such a blend moves collar points as it moves their points on the wall; where it is less
than one the blends still have arbitrary jets at finitely many points.

## Main definitions

* `CobordismProgram.Collar.shearBlend χ`: the blend with weight `χ`.

## Main results

* `CobordismProgram.Collar.collarBlend_eq_shearBlend`.
* `CobordismProgram.Collar.hasFDerivAt_shearBlend`.
* `CobordismProgram.Collar.exists_jets_shearBlend`: jets of blends.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Collar

/-- The coordinates of a chart of a labelled bordism: `M + 1` positions and `n + 1` times. -/
abbrev ChartSpace (M n : ℕ) : Type := (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)

variable {M n : ℕ}

/-- The direction of the first position. -/
def firstDir : ChartSpace M n := (Pi.single 0 1, 0)

/-- The direction of the last time. -/
def lastDir : ChartSpace M n := (0, Pi.single (Fin.last n) 1)

/-- The first position. -/
def firstPos : ChartSpace M n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Clearing the first position, as a continuous linear map. -/
def killFirst : ChartSpace M n →L[ℝ] ChartSpace M n :=
  flatten.toContinuousLinearMap

/-- The derivative of the collar point. -/
def collarPointDeriv (x : ChartSpace M n) : ChartSpace M n →L[ℝ] ChartSpace M n :=
  killFirst - ((2 * x.1 0) • firstPos).smulRight lastDir

/-- The blend of a perturbation with weight `χ`. -/
def shearBlend (χ : ℝ → ℝ) :
    (ChartSpace M n → ChartSpace M n) →ₗ[ℝ] ChartSpace M n → ChartSpace M n where
  toFun g x := (1 - χ (x.1 0)) • g x + χ (x.1 0) • killFirst (g (collarPoint x))
  map_add' g g' := funext fun x ↦ by
    simp only [Pi.add_apply, smul_add, map_add]
    abel
  map_smul' c g := funext fun x ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_comm c]

/-- The value of a blend. -/
theorem shearBlend_apply (χ : ℝ → ℝ) (g : ChartSpace M n → ChartSpace M n) (x : ChartSpace M n) :
    shearBlend χ g x = (1 - χ (x.1 0)) • g x + χ (x.1 0) • killFirst (g (collarPoint x)) :=
  rfl

/-- The first position of a point. -/
theorem firstPos_apply (x : ChartSpace M n) : firstPos x = x.1 0 :=
  rfl

/-- Clearing the first position keeps the other coordinates. -/
theorem killFirst_eq (x : ChartSpace M n) : killFirst x = (update x.1 0 0, x.2) :=
  rfl

/-- Clearing the first position, linearly in its direction. -/
theorem killFirst_eq_sub :
    killFirst (M := M) (n := n) = ContinuousLinearMap.id ℝ _ - firstPos.smulRight firstDir := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [killFirst_eq]
  refine Prod.ext (funext fun k ↦ ?_) ?_
  · rcases eq_or_ne k 0 with rfl | h <;> simp [firstPos, firstDir, *]
  · simp [firstPos, firstDir]

/-- The blend of a collar is the blend with the weight of the collar. -/
theorem collarBlend_eq_shearBlend (a : ℝ) :
    collarBlend (M := M) (n := n) a = shearBlend (collarCutoff a) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ add_comm _ _

/-- The collar point, linearly in the two directions. -/
theorem collarPoint_eq (x : ChartSpace M n) :
    collarPoint x = killFirst x - x.1 0 ^ 2 • lastDir := by
  rw [killFirst_eq]
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · simp [collarPoint, lastDir]
  · rcases eq_or_ne j (Fin.last n) with rfl | h <;> simp [collarPoint, lastDir, *]

/-- The collar point lies on the wall. -/
theorem collarPoint_fst_zero (x : ChartSpace M n) : (collarPoint x).1 0 = 0 :=
  by simp [collarPoint]

/-- The derivative of the collar point. -/
theorem hasFDerivAt_collarPoint (x : ChartSpace M n) :
    HasFDerivAt collarPoint (collarPointDeriv x) x := by
  rw [funext collarPoint_eq]
  have h : HasFDerivAt (fun y : ChartSpace M n ↦ y.1 0 ^ 2) ((2 * x.1 0) • firstPos) x := by
    have h₁ : HasFDerivAt (fun y : ChartSpace M n ↦ firstPos y) firstPos x := firstPos.hasFDerivAt
    refine (h₁.pow 2).congr_fderiv ?_
    ext v <;> simp [firstPos]
  exact (killFirst.hasFDerivAt).sub (h.smul_const lastDir)

/-- The weight is at most one. -/
theorem collarCutoff_le_one (a y : ℝ) : collarCutoff a y ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The weight is less than one further out. -/
theorem collarCutoff_lt_one {a y : ℝ} (ha : 0 < a) (h : a < |y|) : collarCutoff a y < 1 := by
  refine Real.smoothTransition.lt_one_of_lt_one ?_
  have hy : 1 < y ^ 2 / a ^ 2 := (one_lt_div (by positivity)).2 (by
    nlinarith [sq_abs y, abs_nonneg y])
  linarith

/-- The weight is smooth. -/
theorem contDiff_collarCutoff (a : ℝ) : ContDiff ℝ ∞ (collarCutoff a) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _))

/-- The weight is stationary up to `a` from the wall. -/
theorem deriv_collarCutoff_of_abs_le {a y : ℝ} (h : |y| ≤ a) :
    deriv (collarCutoff a) y = 0 := by
  refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [collarCutoff_of_abs_le h]
  exact collarCutoff_le_one a z

/-- Blending keeps smooth dependence on parameters. -/
theorem contDiff_shearBlend {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {ev : P → ChartSpace M n → ChartSpace M n}
    (hev : ContDiff ℝ ∞ fun z : P × ChartSpace M n ↦ ev z.1 z.2) :
    ContDiff ℝ ∞ fun z : P × ChartSpace M n ↦ shearBlend χ (ev z.1) z.2 := by
  simp only [shearBlend_apply]
  have hw : ContDiff ℝ ∞ fun z : P × ChartSpace M n ↦ χ (z.2.1 0) :=
    hχ.comp (firstPos.contDiff.comp contDiff_snd)
  exact ((contDiff_const.sub hw).smul hev).add (hw.smul (killFirst.contDiff.comp
    (hev.comp (f := fun z : P × ChartSpace M n ↦ (z.1, collarPoint z.2))
      (contDiff_fst.prodMk (contDiff_collarPoint.comp contDiff_snd)))))

/-- The derivative of a blend. -/
theorem hasFDerivAt_shearBlend {χ : ℝ → ℝ} {g : ChartSpace M n → ChartSpace M n}
    {x : ChartSpace M n} {χ' : ℝ} {G G' : ChartSpace M n →L[ℝ] ChartSpace M n}
    (hχ : HasDerivAt χ χ' (x.1 0)) (hg : HasFDerivAt g G x)
    (hg' : HasFDerivAt g G' (collarPoint x)) :
    HasFDerivAt (shearBlend χ g)
      ((1 - χ (x.1 0)) • G + χ (x.1 0) • (killFirst.comp (G'.comp (collarPointDeriv x))) +
        firstPos.smulRight (χ' • (killFirst (g (collarPoint x)) - g x))) x := by
  have hw : HasFDerivAt (fun y : ChartSpace M n ↦ χ (y.1 0)) (χ' • firstPos) x :=
    hχ.comp_hasFDerivAt x firstPos.hasFDerivAt
  have hk : HasFDerivAt (fun y ↦ killFirst (g (collarPoint y)))
      (killFirst.comp (G'.comp (collarPointDeriv x))) x :=
    killFirst.hasFDerivAt.comp x (hg'.comp x (hasFDerivAt_collarPoint x))
  refine (((hw.const_sub 1).smul hg).add (hw.smul hk)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_sub, firstPos_apply]
  module

/-- Perturbations with arbitrary jets at `L` points have them at at most `L` points. -/
theorem exists_jets_of_card_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Infinite E]
    {K L : ℕ} {ev : (Fin K → ℝ) →ₗ[ℝ] E → E}
    (hjets : ∀ x : Fin L → E, Injective x → ∀ (v : Fin L → E) (T : Fin L → E →L[ℝ] E),
      ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a))
    {P : Finset E} (hP : P.card ≤ L) (v : E → E) (T : E → E →L[ℝ] E) :
    ∃ p, ∀ z ∈ P, ev p z = v z ∧ HasFDerivAt (ev p) (T z) z := by
  obtain ⟨t, hPt, ht⟩ := Infinite.exists_superset_card_eq P L hP
  let e := t.equivFinOfCardEq ht
  obtain ⟨p, hp⟩ := hjets (fun a ↦ (e.symm a).1) (Subtype.val_injective.comp e.symm.injective)
    (fun a ↦ v (e.symm a).1) fun a ↦ T (e.symm a).1
  refine ⟨p, fun z hz ↦ ?_⟩
  have h := hp (e ⟨z, hPt hz⟩)
  simpa only [Equiv.symm_apply_apply] using h

/-- **Jets of blends.** With a weight which is never one and vanishes to first order on the wall,
blends have arbitrary jets at `L` points as soon as the perturbations have them at `2 * L`. -/
theorem exists_jets_shearBlend {K L : ℕ}
    {ev : (Fin K → ℝ) →ₗ[ℝ] ChartSpace M n → ChartSpace M n}
    (hjets : ∀ x : Fin (2 * L) → ChartSpace M n, Injective x →
      ∀ (v : Fin (2 * L) → ChartSpace M n)
        (T : Fin (2 * L) → ChartSpace M n →L[ℝ] ChartSpace M n),
      ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a))
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hne : ∀ y, χ y ≠ 1) (h₀ : χ 0 = 0)
    (h₀' : deriv χ 0 = 0) {x : Fin L → ChartSpace M n} (hx : Injective x)
    (v : Fin L → ChartSpace M n) (T : Fin L → ChartSpace M n →L[ℝ] ChartSpace M n) :
    ∃ p, ∀ a, shearBlend χ (ev p) (x a) = v a ∧
      HasFDerivAt (shearBlend χ (ev p)) (T a) (x a) := by
  classical
  -- jets at the collar points, then at the points
  let v₀ : ChartSpace M n → ChartSpace M n := fun z ↦
    if h : ∃ b, x b = z then v h.choose else 0
  let T₀ : ChartSpace M n → ChartSpace M n →L[ℝ] ChartSpace M n := fun z ↦
    if h : ∃ b, x b = z then T h.choose else 0
  let v₁ : Fin L → ChartSpace M n := fun b ↦ (1 - χ ((x b).1 0))⁻¹ •
    (v b - χ ((x b).1 0) • killFirst (v₀ (collarPoint (x b))))
  let T₁ : Fin L → ChartSpace M n →L[ℝ] ChartSpace M n := fun b ↦ (1 - χ ((x b).1 0))⁻¹ •
    (T b - χ ((x b).1 0) • killFirst.comp
      ((T₀ (collarPoint (x b))).comp (collarPointDeriv (x b))) -
        firstPos.smulRight (deriv χ ((x b).1 0) •
          (killFirst (v₀ (collarPoint (x b))) - v₁ b)))
  let v₂ : ChartSpace M n → ChartSpace M n := fun z ↦
    if h : ∃ b, x b = z then v₁ h.choose else 0
  let T₂ : ChartSpace M n → ChartSpace M n →L[ℝ] ChartSpace M n := fun z ↦
    if h : ∃ b, x b = z then T₁ h.choose else 0
  have hv₂ : ∀ b, v₂ (x b) = v₁ b ∧ T₂ (x b) = T₁ b := fun b ↦ by
    have h : ∃ c, x c = x b := ⟨b, rfl⟩
    simp [v₂, T₂, dif_pos h, hx h.choose_spec]
  have hwall : ∀ a, v₂ (collarPoint (x a)) = v₀ (collarPoint (x a)) ∧
      T₂ (collarPoint (x a)) = T₀ (collarPoint (x a)) := fun a ↦ by
    by_cases h : ∃ b, x b = collarPoint (x a)
    · have hb : (x h.choose).1 0 = 0 := by rw [h.choose_spec]; exact collarPoint_fst_zero _
      refine ⟨?_, ?_⟩
      · simp [v₂, v₀, v₁, dif_pos h, hb, h₀]
      · simp [T₂, T₀, T₁, dif_pos h, hb, h₀, h₀']
    · simp [v₂, v₀, T₂, T₀, dif_neg h]
  have : Infinite (ChartSpace M n) := Module.Free.infinite ℝ _
  obtain ⟨p, hp⟩ := exists_jets_of_card_le hjets
    (P := Finset.univ.image x ∪ Finset.univ.image fun a ↦ collarPoint (x a))
    ((Finset.card_union_le _ _).trans (by
      have h₁ := (Finset.card_image_le (s := Finset.univ) (f := x))
      have h₂ := (Finset.card_image_le (s := Finset.univ) (f := fun a ↦ collarPoint (x a)))
      simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
      omega)) v₂ T₂
  refine ⟨p, fun a ↦ ?_⟩
  obtain ⟨h₁, h₁'⟩ := hp (x a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))
  obtain ⟨h₂, h₂'⟩ := hp (collarPoint (x a))
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, by simp, rfl⟩))
  rw [(hv₂ a).1] at h₁
  rw [(hv₂ a).2] at h₁'
  rw [(hwall a).1] at h₂
  rw [(hwall a).2] at h₂'
  have hu : 1 - χ ((x a).1 0) ≠ 0 := sub_ne_zero.2 (hne _).symm
  refine ⟨?_, (hasFDerivAt_shearBlend (hχ _).hasDerivAt h₁' h₂').congr_fderiv ?_⟩
  · rw [shearBlend_apply, h₁, h₂]
    simp only [v₁, smul_inv_smul₀ hu, sub_add_cancel]
  · rw [h₁, h₂]
    simp only [T₁, smul_inv_smul₀ hu]
    abel

end CobordismProgram.Collar
