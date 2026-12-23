/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Weights
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Projection
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The tetrahedron over a quadrilateral

A tetrahedron of the model with its vertices reordered goes affinely onto a quadrilateral.  When
its diagonals cut each other in given ratios the kernel is spanned by a direction `(a, b, 1)` with
`|a|, |b| < 1 / 2`, and points with the same projection have the same image.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.slot`: the model with reordered vertices.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.slope`: the direction of the fibres.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.place`: the affine map onto a quadrilateral.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.det3_slot`: a reordering has the sign of the permutation.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.place_add_smul_slope`: the fibres.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.place_eq_of_proj_eq`: the projection gives the image.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.proj_eq_of_place_eq`: and conversely.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex)

/-! ### The reordering -/

/-- The affine map of the model that puts at the vertex `a` the weight of the vertex `σ a`. -/
def slot (σ : Equiv.Perm (Fin 4)) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ∑ a, bary w (σ a) • vertex a

theorem bary_slot (σ : Equiv.Perm (Fin 4)) (w : ℝ × ℝ × ℝ) :
    bary (slot σ w) = fun a => bary w (σ a) :=
  MoveBall.bary_sum_smul_vertex ((Equiv.sum_comp σ (bary w)).trans (DualModel.sum_bary w))

theorem slot_injective (σ : Equiv.Perm (Fin 4)) : Function.Injective (slot σ) := fun w w' h => by
  refine DualModel.bary_injective (funext fun a => ?_)
  simpa [bary_slot] using congrFun (congrArg bary h) (σ.symm a)

theorem contDiff_slot (σ : Equiv.Perm (Fin 4)) : ContDiff ℝ ∞ (slot σ) := by
  unfold slot
  exact ContDiff.sum fun a _ => (DualModel.contDiff_bary_apply (σ a)).smul contDiff_const

theorem slot_mem_solid (σ : Equiv.Perm (Fin 4)) {w : ℝ × ℝ × ℝ} (h : w ∈ MoveBall.solid) :
    slot σ w ∈ MoveBall.solid := fun a => by
  rw [bary_slot]
  exact h _

theorem slot_add_smul (σ : Equiv.Perm (Fin 4)) (w v : ℝ × ℝ × ℝ) (t : ℝ) :
    slot σ (w + t • v) = slot σ w + t • ∑ a, MoveBall.baryRate (σ a) v • vertex a := by
  simp only [slot, MoveBall.bary_add_smul, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    mul_smul]

/-- The derivative of a reordering. -/
theorem fderiv_slot (σ : Equiv.Perm (Fin 4)) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slot σ) w v = ∑ a, MoveBall.baryRate (σ a) v • vertex a := by
  have h : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  refine ((((contDiff_slot σ).differentiable (by simp) w).hasFDerivAt).comp_hasDerivAt_of_eq 0 h
    (by simp)).unique ?_
  show HasDerivAt (fun t : ℝ => slot σ (w + t • v)) _ 0
  simp only [slot_add_smul]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (slot σ w)

theorem slot_slot (σ τ : Equiv.Perm (Fin 4)) (w : ℝ × ℝ × ℝ) :
    slot τ (slot σ w) = slot (σ * τ) w :=
  DualModel.bary_injective (funext fun a => by simp [bary_slot])

/-- **A reordering has the sign of the permutation.** -/
theorem det3_slot (σ : Equiv.Perm (Fin 4)) : ∀ w : ℝ × ℝ × ℝ,
    det3 (fderiv ℝ (slot σ) w (1, 0, 0)) (fderiv ℝ (slot σ) w (0, 1, 0))
      (fderiv ℝ (slot σ) w (0, 0, 1)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [fderiv_slot, MoveBall.baryRate, bary, vertex, det3, Fin.sum_univ_four]; norm_num
  | swap_mul σ a b hab ih =>
    intro w
    have hs : slot (Equiv.swap a b * σ) = slot σ ∘ slot (Equiv.swap a b) :=
      funext fun v => (slot_slot (Equiv.swap a b) σ v).symm
    rw [hs, fderiv_comp w ((contDiff_slot σ).differentiable (by simp) _)
      ((contDiff_slot (Equiv.swap a b)).differentiable (by simp) w)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      show det3 (fderiv ℝ (slot (Equiv.swap a b)) w (1, 0, 0))
        (fderiv ℝ (slot (Equiv.swap a b)) w (0, 1, 0))
        (fderiv ℝ (slot (Equiv.swap a b)) w (0, 0, 1)) = -1 by
        simp only [fderiv_slot, Fin.sum_univ_four]
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab
          | (simp [Equiv.swap_apply_def, MoveBall.baryRate, bary, vertex, det3]; norm_num)]
    simp

/-! ### The quadrilateral -/

/-- The direction of the fibres over a quadrilateral with given ratios. -/
def slope (r : Ratios) : ℝ × ℝ :=
  (1 / 2 - r.coeff 1, 1 / 2 - r.coeff 0)

theorem abs_slope_lt (r : Ratios) : |(slope r).1| < 1 / 2 ∧ |(slope r).2| < 1 / 2 := by
  have := r.sum₀
  have := r.sum₁
  constructor <;> rw [slope, abs_lt] <;> constructor <;>
    linarith [r.pos 0, r.pos 1, r.pos 2, r.pos 3]

/-- The affine map of the model onto a quadrilateral with corners `P`. -/
def place (P : Fin 4 → ℂ) (w : ℝ × ℝ × ℝ) : ℂ :=
  ∑ a, bary w a • P a

theorem contDiff_place (P : Fin 4 → ℂ) : ContDiff ℝ ∞ (place P) := by
  unfold place
  exact ContDiff.sum fun a _ => (DualModel.contDiff_bary_apply a).smul contDiff_const

/-- The diagonals of the quadrilateral `P` cut each other in the ratios `r`. -/
def IsCut (r : Ratios) (P : Fin 4 → ℂ) : Prop :=
  r.coeff 0 • P 0 + r.coeff 2 • P 2 = r.coeff 1 • P 1 + r.coeff 3 • P 3

theorem place_add_smul (P : Fin 4 → ℂ) (w v : ℝ × ℝ × ℝ) (t : ℝ) :
    place P (w + t • v) = place P w + t • ∑ a, MoveBall.baryRate a v • P a := by
  simp only [place, MoveBall.bary_add_smul, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    mul_smul]

/-- **The fibres** run along the slope. -/
theorem place_add_smul_slope {r : Ratios} {P : Fin 4 → ℂ} (h : IsCut r P) (w : ℝ × ℝ × ℝ)
    (t : ℝ) : place P (w + t • ((slope r).1, (slope r).2, (1 : ℝ))) = place P w := by
  have e : ∑ a, MoveBall.baryRate a ((slope r).1, (slope r).2, (1 : ℝ)) • P a =
      (1 / 2 : ℝ) • ((r.coeff 0 • P 0 + r.coeff 2 • P 2) -
        (r.coeff 1 • P 1 + r.coeff 3 • P 3)) := by
    have h₂ : r.coeff 2 = 1 - r.coeff 0 := by linarith [r.sum₀]
    have h₃ : r.coeff 3 = 1 - r.coeff 1 := by linarith [r.sum₁]
    simp only [Fin.sum_univ_four, MoveBall.baryRate, bary, slope, h₂, h₃]
    simp
    ring
  rw [place_add_smul, e, h, sub_self, smul_zero, smul_zero, add_zero]

/-- Weights of a point, in the units of the cutting point, give its image. -/
theorem sum_smul_eq {r : Ratios} {P : Fin 4 → ℂ} (h : IsCut r P) (u : Fin 4 → ℝ)
    (hu : ∑ a, r.coeff a * u a = 1) : ∑ a, (r.coeff a * u a) • P a =
      (1 - r.coeff 1 * (u 1 - u 3) - r.coeff 2 * (u 2 - u 0)) •
          (r.coeff 0 • P 0 + r.coeff 2 • P 2) +
        (r.coeff 1 * (u 1 - u 3)) • P 1 + (r.coeff 2 * (u 2 - u 0)) • P 2 := by
  have e : 1 - r.coeff 1 * (u 1 - u 3) - r.coeff 2 * (u 2 - u 0) = u 0 + u 3 := by
    simp only [Fin.sum_univ_four] at hu
    linear_combination (-1 : ℝ) * hu + u 0 * r.sum₀ + u 3 * r.sum₁
  rw [e, add_smul]
  nth_rw 2 [h]
  simp only [Fin.sum_univ_four]
  module

/-- **Points with one projection have one image.** -/
theorem place_eq_of_proj_eq {r : Ratios} {ρ : Equiv.Perm (Fin 4)} {P : Fin 4 → ℂ}
    (h : IsCut r P) {y y' : stdSimplex ℝ (Fin 4)} (he : proj ρ r y = proj ρ r y') :
    ∑ a, y (ρ a) • P a = ∑ a, y' (ρ a) • P a := by
  have h1 := congrArg (fun x : Square => x.1.1) he
  have h2 := congrArg (fun x : Square => x.1.2) he
  simp only [proj] at h1 h2
  have h1 := sided_injective (r.pos 1) (r.pos 3) h1
  have h2 := sided_injective (r.pos 2) (r.pos 0) h2
  have hsum : ∀ z : stdSimplex ℝ (Fin 4), ∑ a, r.coeff a * scaled ρ r z a = 1 := fun z => by
    simp only [coeff_mul_scaled]
    exact (Equiv.sum_comp ρ (fun a => z a)).trans (stdSimplex.sum_eq_one z)
  have key := fun z => (congrArg (fun f : Fin 4 → ℝ => ∑ a, f a • P a)
    (funext fun a => (coeff_mul_scaled ρ r z a).symm)).trans
      (sum_smul_eq h (scaled ρ r z) (hsum z))
  rw [key y, key y', h1, h2]

/-- **Points with one image have one projection**, when the diagonals are independent. -/
theorem proj_eq_of_place_eq {r : Ratios} {ρ : Equiv.Perm (Fin 4)} {P : Fin 4 → ℂ}
    (h : IsCut r P) (hP : LinearIndependent ℝ ![P 1 - P 3, P 2 - P 0])
    {y y' : stdSimplex ℝ (Fin 4)} (he : ∑ a, y (ρ a) • P a = ∑ a, y' (ρ a) • P a) :
    proj ρ r y = proj ρ r y' := by
  have hsum : ∀ z : stdSimplex ℝ (Fin 4), ∑ a, r.coeff a * scaled ρ r z a = 1 := fun z => by
    simp only [coeff_mul_scaled]
    exact (Equiv.sum_comp ρ (fun a => z a)).trans (stdSimplex.sum_eq_one z)
  have key := fun z => (congrArg (fun f : Fin 4 → ℝ => ∑ a, f a • P a)
    (funext fun a => (coeff_mul_scaled ρ r z a).symm)).trans
      (sum_smul_eq h (scaled ρ r z) (hsum z))
  rw [key y, key y', ← sub_eq_zero] at he
  set d := scaled ρ r y 1 - scaled ρ r y 3 - (scaled ρ r y' 1 - scaled ρ r y' 3)
  set d' := scaled ρ r y 2 - scaled ρ r y 0 - (scaled ρ r y' 2 - scaled ρ r y' 0)
  have h₂ : r.coeff 2 = 1 - r.coeff 0 := by linarith [r.sum₀]
  have h₃ : r.coeff 3 = 1 - r.coeff 1 := by linarith [r.sum₁]
  have hO : r.coeff 0 • P 0 + r.coeff 2 • P 2 = r.coeff 1 • P 1 + r.coeff 3 • P 3 := h
  have e : (r.coeff 1 * r.coeff 3 * d) • (P 1 - P 3) +
      (r.coeff 2 * r.coeff 0 * d') • (P 2 - P 0) = 0 := by
    rw [h₂] at he hO
    rw [h₃] at hO
    rw [h₂, h₃]
    linear_combination (norm := module) he + (r.coeff 1 * d) • hO
  obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.1 hP _ _ e
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [proj]
  · exact congrArg _ (sub_eq_zero.1
      ((mul_eq_zero.1 e₁).resolve_left (mul_pos (r.pos 1) (r.pos 3)).ne'))
  · exact congrArg _ (sub_eq_zero.1
      ((mul_eq_zero.1 e₂).resolve_left (mul_pos (r.pos 2) (r.pos 0)).ne'))

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
