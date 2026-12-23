/-
Points at which a map is a smooth immersion.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Centre
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth immersions near a point

A map is immersive at a point if it is smooth near it and has injective derivative there; in
equal finite dimensions it is then a local diffeomorphism.

## Main definitions

* `PuncturedTorus.IsImmersiveAt g p`.
* `PuncturedTorus.IsProductImmersion g r`: a periodic immersion of the strip which is a product
  with the line away from the balls of radius `r` around the punctures.
-/

open Filter Set
open scoped Topology ContDiff

noncomputable section

namespace PuncturedTorus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The map is smooth near the point and has injective derivative at it. -/
def IsImmersiveAt (g : E → F) (p : E) : Prop :=
  (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q) ∧ Function.Injective (fderiv ℝ g p)

variable {g g' : E → F} {f : F → G} {p : E}

theorem IsImmersiveAt.contDiffAt (h : IsImmersiveAt g p) : ContDiffAt ℝ ∞ g p :=
  h.1.self_of_nhds

theorem IsImmersiveAt.differentiableAt (h : IsImmersiveAt g p) : DifferentiableAt ℝ g p :=
  h.contDiffAt.differentiableAt (by simp)

theorem IsImmersiveAt.congr (h : IsImmersiveAt g p) (he : g' =ᶠ[𝓝 p] g) : IsImmersiveAt g' p :=
  ⟨(h.1.and he.eventuallyEq_nhds).mono fun _ hq => hq.1.congr_of_eventuallyEq hq.2,
    by rw [he.fderiv_eq]; exact h.2⟩

theorem IsImmersiveAt.comp (hf : IsImmersiveAt f (g p)) (hg : IsImmersiveAt g p) :
    IsImmersiveAt (f ∘ g) p := by
  refine ⟨(hg.1.and (hg.contDiffAt.continuousAt.eventually hf.1)).mono
    fun q hq => hq.2.comp q hq.1, ?_⟩
  rw [fderiv_comp p hf.differentiableAt hg.differentiableAt]
  exact hf.2.comp hg.2

/-- A smooth map with a differentiable left inverse near the point is immersive there. -/
theorem isImmersiveAt_of_leftInverse {l : F → E} (hg : ContDiff ℝ ∞ g)
    (hl : DifferentiableAt ℝ l (g p)) (h : (fun q => l (g q)) =ᶠ[𝓝 p] id) :
    IsImmersiveAt g p := by
  refine ⟨Eventually.of_forall fun q => hg.contDiffAt, fun u v huv => ?_⟩
  have h1 : (fderiv ℝ l (g p)).comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp p hl ((hg.differentiable (by simp)) p)]
    exact (Filter.EventuallyEq.fderiv_eq h).trans fderiv_id
  have h2 := congrArg (fderiv ℝ l (g p)) huv
  have hu := DFunLike.congr_fun h1 u
  have hv := DFunLike.congr_fun h1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
  rwa [hu, hv] at h2

theorem isImmersiveAt_of_linear (L : E →L[ℝ] F) (hL : Function.Injective L) :
    IsImmersiveAt L p :=
  ⟨Eventually.of_forall fun _ => L.contDiff.contDiffAt, by rw [L.fderiv]; exact hL⟩

theorem isImmersiveAt_add_const (c : E) : IsImmersiveAt (fun q : E => q + c) p :=
  isImmersiveAt_of_leftInverse (l := fun q => q - c) (contDiff_id.add contDiff_const)
    (differentiableAt_id.sub_const c) (Eventually.of_forall fun q => by simp)

/-- In finite dimensions immersive points form an open set. -/
theorem IsImmersiveAt.eventually [FiniteDimensional ℝ E] (h : IsImmersiveAt g p) :
    ∀ᶠ q in 𝓝 p, IsImmersiveAt g q := by
  have hc : ContinuousAt (fderiv ℝ g) p := h.contDiffAt.continuousAt_fderiv (by simp)
  filter_upwards [h.1.eventually_nhds,
    hc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds h.2)] with q hq hq'
  exact ⟨hq, hq'⟩

variable {n : ℕ}

/-- A periodic immersion of the strip around `ℝⁿ × 0` which is the product of a map with the
interval away from the balls of radius `r` around the punctures. -/
structure IsProductImmersion
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) : Prop where
  /-- The punctures lie in balls inside their cells. -/
  radius_lt : r < 1 / 2
  /-- The map is periodic. -/
  periodic : ∀ x k t, g (x + intVec k, t) = g (x, t)
  /-- It is an immersion of the strip. -/
  immersive : ∀ x, ∀ t : ℝ, |t| < 1 → IsImmersiveAt g (x, t)
  /-- It is a product away from the balls. -/
  product : ∀ x, ∀ t : ℝ, r < puncDist x → |t| < 1 → g (x, t) = ((g (x, 0)).1, t)

end PuncturedTorus

end
