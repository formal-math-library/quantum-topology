/-
Moves of space that act on every small sphere about a centre by a norm-preserving family.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PlanarDiffeomorphism
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shell moves of space

A family of norm-preserving maps of space, each of them inverted by one of a second family, acts
in a shell about a centre: the vector from the centre is moved by the member whose parameter is a
function of its length, equal to zero near the centre and far away. This gives a positive
diffeomorphism of space that keeps every sphere about the centre and extends to the shell the map
that a member induces on one of these spheres.

## Main definitions

* `Canon.shellMove`: the move.

## Main results

* `Canon.exists_diffeomorph_shellMove`: it is a positive diffeomorphism.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vectors from `c` moved by the member of the family `G` whose parameter is the function
`f` of their squared length. -/
def shellMove (c : E3) (G : ℝ → E3 → E3) (f : ℝ → ℝ) (p : E3) : E3 :=
  c + G (f (‖p - c‖ ^ 2)) (p - c)

variable {c : E3} {G G' : ℝ → E3 → E3} {f : ℝ → ℝ}

theorem norm_shellMove_sub (hG : ∀ t p, ‖G t p‖ = ‖p‖) (p : E3) :
    ‖shellMove c G f p - c‖ = ‖p - c‖ := by
  rw [shellMove, add_sub_cancel_left, hG]

theorem shellMove_of_eq_zero (h0 : ∀ p, G 0 p = p) {p : E3} (h : f (‖p - c‖ ^ 2) = 0) :
    shellMove c G f p = p := by
  rw [shellMove, h, h0, add_sub_cancel]

/-- On a sphere about the centre the move is one member of the family. -/
theorem shellMove_add (u : E3) : shellMove c G f (c + u) = c + G (f (‖u‖ ^ 2)) u := by
  rw [shellMove, add_sub_cancel_left]

theorem shellMove_shellMove (hG : ∀ t p, ‖G t p‖ = ‖p‖) (h : ∀ t p, G' t (G t p) = p)
    (p : E3) : shellMove c G' f (shellMove c G f p) = p := by
  rw [shellMove, norm_shellMove_sub hG, shellMove, add_sub_cancel_left, h, add_sub_cancel]

theorem contDiff_shellMove (h0 : ∀ p, G 0 p = p)
    (hG : ∀ t p, p ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℝ × E3 ↦ G q.1 q.2) (t, p))
    (hf : ContDiff ℝ ∞ f) (hnear : ∀ᶠ u in 𝓝 0, f u = 0) :
    ContDiff ℝ ∞ (shellMove c G f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have harg : ContDiff ℝ ∞ fun q : E3 ↦ f (‖q - c‖ ^ 2) :=
    hf.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  by_cases hp : p = c
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have ht : Tendsto (fun q : E3 ↦ ‖q - c‖ ^ 2) (𝓝 p) (𝓝 0) := by
      have h : Continuous fun q : E3 ↦ ‖q - c‖ ^ 2 := by fun_prop
      simpa [hp] using h.tendsto p
    filter_upwards [ht.eventually hnear] with q hq
    exact shellMove_of_eq_zero h0 hq
  · have h := (hG (f (‖p - c‖ ^ 2)) (p - c) (sub_ne_zero.2 hp)).comp p
      (harg.contDiffAt.prodMk (contDiffAt_id.sub contDiffAt_const))
    exact contDiffAt_const.add h

/-- A shell move is a positive diffeomorphism of space. -/
theorem exists_diffeomorph_shellMove (h0 : ∀ p, G 0 p = p) (h0' : ∀ p, G' 0 p = p)
    (hn : ∀ t p, ‖G t p‖ = ‖p‖) (hn' : ∀ t p, ‖G' t p‖ = ‖p‖)
    (hl : ∀ t p, G' t (G t p) = p) (hr : ∀ t p, G t (G' t p) = p)
    (hG : ∀ t p, p ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℝ × E3 ↦ G q.1 q.2) (t, p))
    (hG' : ∀ t p, p ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℝ × E3 ↦ G' q.1 q.2) (t, p))
    (hf : ContDiff ℝ ∞ f) (hnear : ∀ᶠ u in 𝓝 0, f u = 0) {R : ℝ} (hfar : ∀ u, R ≤ u → f u = 0) :
    ∃ Φ : E3 ≃ₘ[ℝ] E3, ⇑Φ = shellMove c G f ∧ ⇑Φ.symm = shellMove c G' f ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Φ := by
  let Φ : E3 ≃ₘ[ℝ] E3 :=
    { toFun := shellMove c G f
      invFun := shellMove c G' f
      left_inv := shellMove_shellMove hn hl
      right_inv := shellMove_shellMove hn' hr
      contMDiff_toFun := (contDiff_shellMove h0 hG hf hnear).contMDiff
      contMDiff_invFun := (contDiff_shellMove h0' hG' hf hnear).contMDiff }
  refine ⟨Φ, rfl, rfl, isOrientationPreserving_of_eventually_eq_id (mem_cocompact.2 ?_)⟩
  refine ⟨Metric.closedBall c (|R| + 1), isCompact_closedBall c _, fun p hp ↦
    shellMove_of_eq_zero h0 (hfar _ ?_)⟩
  have h : |R| + 1 < ‖p - c‖ := by simpa [dist_eq_norm] using hp
  nlinarith [le_abs_self R, abs_nonneg R,
    mul_le_mul h.le h.le (by positivity) (norm_nonneg (p - c))]

end Canon

end
