import Canon.PL.Groupoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Piecewise linear pushes

Pushing along a line by a piecewise linear nonnegative amount, tapered to nothing at two
levels by lines of fixed slopes, is a piecewise linear homeomorphism: it is written with maxima
and minima of affine functions, and so is its inverse, with no division by the amount pushed.  It
translates exactly on a window between the levels, so it carries parallel lines to parallel lines.
Compositions of such pushes in several directions straighten bent strips.

## Main definitions and results

* `DefectTQFT.push g l r μ ν` and `DefectTQFT.pull g l r μ ν`: the push by `g` and its inverse.
* `DefectTQFT.pushHomeomorph`: the push in a family, a homeomorphism of `T × ℝ`.
* `DefectTQFT.push_eq_add`, `DefectTQFT.push_eq_self`: the window and the fixed part.
-/

open Filter Topology

namespace DefectTQFT

section Selection

variable {X V W U : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] [AddCommGroup U] [Module ℝ U] {ι : X → V} {x : X}

/-- A pair of selections is a selection. -/
theorem isAffineSelectionAt_prodMk {f : X → W} {g : X → U}
    (hf : PL.IsAffineSelectionAt ι f x) (hg : PL.IsAffineSelectionAt ι g x) :
    PL.IsAffineSelectionAt ι (fun y => (f y, g y)) x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  obtain ⟨v, hv, B, hB⟩ := hg
  refine ⟨u ∩ v, inter_mem hu hv, Finset.image₂ (fun a b => a.prod b) A B, fun y hy => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA y hy.1
  obtain ⟨b, hb, hgb⟩ := hB y hy.2
  exact ⟨a.prod b, Finset.mem_image₂_of_mem ha hb, by simp [hfa, hgb]⟩

/-- An affine map after a selection is a selection. -/
theorem isAffineSelectionAt_affine_comp {f : X → W} (hf : PL.IsAffineSelectionAt ι f x)
    (T : W →ᵃ[ℝ] U) : PL.IsAffineSelectionAt ι (fun y => T (f y)) x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  refine ⟨u, hu, A.image T.comp, fun y hy => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA y hy
  exact ⟨T.comp a, Finset.mem_image_of_mem _ ha, by simp [hfa]⟩

/-- The coordinate followed by an affine map is a selection. -/
theorem isAffineSelectionAt_coord (T : V →ᵃ[ℝ] W) :
    PL.IsAffineSelectionAt ι (fun y => T (ι y)) x :=
  PL.isAffineSelectionAt_of_eventually_eq_affine T (Eventually.of_forall fun _ => rfl)

end Selection

variable {g l r μ ν : ℝ}

/-- The push of the line by `g`, tapered by the line of slope `μ` through `l` and that of slope
`ν` through `r`. -/
noncomputable def push (g l r μ ν v : ℝ) : ℝ :=
  max v (min (v + g) (min (l + μ * (v - l)) (r - ν * (r - v))))

/-- The inverse of the push. -/
noncomputable def pull (g l r μ ν w : ℝ) : ℝ :=
  min w (max (w - g) (max (l + μ⁻¹ * (w - l)) (r - ν⁻¹ * (r - w))))

/-- The pull is the upper adjoint of the push. -/
theorem push_le_iff (hμ : 0 < μ) (hν : 0 < ν) (v w : ℝ) :
    push g l r μ ν v ≤ w ↔ v ≤ pull g l r μ ν w := by
  have e₁ : l + μ * (v - l) ≤ w ↔ v ≤ l + μ⁻¹ * (w - l) := by
    rw [← sub_le_iff_le_add' (a := v), le_inv_mul_iff₀ hμ]
    constructor <;> intro h <;> linarith
  have e₂ : r - ν * (r - v) ≤ w ↔ v ≤ r - ν⁻¹ * (r - w) := by
    rw [le_sub_comm (a := v), inv_mul_le_iff₀ hν]
    constructor <;> intro h <;> linarith
  simp only [push, pull, max_le_iff, min_le_iff, le_min_iff, le_max_iff, le_sub_iff_add_le, e₁,
    e₂]

/-- The pull is the lower adjoint of the push. -/
theorem le_push_iff (hμ : 0 < μ) (hν : 0 < ν) (v w : ℝ) :
    w ≤ push g l r μ ν v ↔ pull g l r μ ν w ≤ v := by
  have e₁ : w ≤ l + μ * (v - l) ↔ l + μ⁻¹ * (w - l) ≤ v := by
    rw [← le_sub_iff_add_le' (c := v), inv_mul_le_iff₀ hμ]
    constructor <;> intro h <;> linarith
  have e₂ : w ≤ r - ν * (r - v) ↔ r - ν⁻¹ * (r - w) ≤ v := by
    rw [sub_le_comm (c := v), le_inv_mul_iff₀ hν]
    constructor <;> intro h <;> linarith
  simp only [push, pull, max_le_iff, min_le_iff, le_min_iff, le_max_iff, sub_le_iff_le_add, e₁,
    e₂]

/-- The pull undoes the push. -/
theorem pull_push (hμ : 0 < μ) (hν : 0 < ν) (v : ℝ) :
    pull g l r μ ν (push g l r μ ν v) = v :=
  le_antisymm ((le_push_iff hμ hν v _).1 le_rfl) ((push_le_iff hμ hν v _).1 le_rfl)

/-- The push undoes the pull. -/
theorem push_pull (hμ : 0 < μ) (hν : 0 < ν) (w : ℝ) :
    push g l r μ ν (pull g l r μ ν w) = w :=
  le_antisymm ((push_le_iff hμ hν _ w).2 le_rfl) ((le_push_iff hμ hν _ w).2 le_rfl)

/-- Beyond the two levels the push moves nothing. -/
theorem push_eq_self (hμ : 1 ≤ μ) (hν : ν ≤ 1) {v : ℝ} (hv : v ≤ l ∨ r ≤ v) :
    push g l r μ ν v = v := by
  refine max_eq_left (min_le_iff.2 (Or.inr ?_))
  rcases hv with hv | hv
  · exact min_le_iff.2 (Or.inl (by nlinarith))
  · exact min_le_iff.2 (Or.inr (by nlinarith))

/-- No amount, no movement. -/
theorem push_zero (v : ℝ) : push 0 l r μ ν v = v :=
  max_eq_left (min_le_iff.2 (Or.inl (by simp)))

/-- On the window the push translates by `g`. -/
theorem push_eq_add (hg : 0 ≤ g) {v : ℝ} (h₁ : v + g ≤ l + μ * (v - l))
    (h₂ : v + g ≤ r - ν * (r - v)) : push g l r μ ν v = v + g := by
  rw [push, min_eq_left (le_min h₁ h₂), max_eq_right (le_add_of_nonneg_right hg)]

/-- The push by a continuously varying amount, as a homeomorphism of `T × ℝ`. -/
noncomputable def pushHomeomorph {T : Type*} [TopologicalSpace T] (g : T → ℝ) (hg : Continuous g)
    (l r : ℝ) (hμ : 0 < μ) (hν : 0 < ν) : T × ℝ ≃ₜ T × ℝ where
  toFun p := (p.1, push (g p.1) l r μ ν p.2)
  invFun p := (p.1, pull (g p.1) l r μ ν p.2)
  left_inv p := Prod.ext rfl (pull_push hμ hν p.2)
  right_inv p := Prod.ext rfl (push_pull hμ hν p.2)
  continuous_toFun := by unfold push; fun_prop
  continuous_invFun := by unfold pull; fun_prop

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] {ι : X → V} {x : X}
  {a b : X → ℝ}

end DefectTQFT
