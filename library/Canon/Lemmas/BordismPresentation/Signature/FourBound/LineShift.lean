/-
Maps of a product with the line which move every line within itself.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Shifts along lines

Let `L : ℝ × N → ℝ` be smooth with positive derivative along every line.  The map
`(v, p) ↦ (L (v, p), p)` is a local diffeomorphism of `ℝ × N`; if it is the identity far down, it
preserves orientation.

## Main results

* `BordismPresentation.Signature.isLocalDiffeomorphAt_lineShift`.
* `BordismPresentation.Signature.preservesAt_lineShift`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace BordismPresentation.Signature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {L : ℝ × N → ℝ}

/-- A shift along lines with positive derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lineShift (hL : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ L)
    (hd : ∀ p v, 0 < deriv (fun s => L (s, p)) v) (q : ℝ × N) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (fun q => (L q, q.2)) q := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun x => (hL.prodMk contMDiff_snd) x) ?_
  have hLd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) L q := (hL q).mdifferentiableAt (by simp)
  set D : ℝ × F →L[ℝ] ℝ × F :=
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (fun q => (L q, q.2)) q with hD
  set DL : ℝ × F →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) L q with hDL
  have hDeq : ∀ w, D w = (DL w, w.2) := fun w =>
    DFunLike.congr_fun (hLd.hasMFDerivAt.prodMk (hasMFDerivAt_snd q)).mfderiv w
  have hline : HasDerivAt (fun s => L (s, q.2)) (DL (1, 0)) q.1 := by
    have hj : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun s : ℝ => (s, q.2)) q.1
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F)) :=
      (hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const q.2 q.1)
    have h : HasFDerivAt (fun s : ℝ => L (s, q.2))
        (DL.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F))) q.1 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hLd.hasMFDerivAt.comp q.1 hj)
    exact h.hasDerivAt
  have hinj : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hDeq] at hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw
    have hw' : w = w.1 • ((1, 0) : ℝ × F) := Prod.ext (by simp) (by simp [h2])
    rw [hw', map_smul, smul_eq_mul, ← hline.deriv] at h1
    rw [hw', (mul_eq_zero.1 h1).resolve_right (hd _ _).ne', zero_smul]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (D : ℝ × F →ₗ[ℝ] ℝ × F)) hinj⟩

/-- A shift along lines which is the identity far down preserves orientation. -/
theorem preservesAt_lineShift (o : Manifold.Orientation J N)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ L) (hd : ∀ p v, 0 < deriv (fun s => L (s, p)) v)
    {a : ℝ} (ha : ∀ v p, v ≤ a → L (v, p) = v) (q : ℝ × N) :
    (lineOrientation.prod o).PreservesAt (lineOrientation.prod o) (fun q => (L q, q.2)) q := by
  set S := {v : ℝ | (lineOrientation.prod o).PreservesAt (lineOrientation.prod o)
    (fun q => (L q, q.2)) (v, q.2)}
  have hc : Continuous fun v : ℝ => (v, q.2) := continuous_id.prodMk continuous_const
  have hS : IsClopen S :=
    ⟨(isClosed_of_closure_subset fun x hx =>
        Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
          (isLocalDiffeomorphAt_lineShift hL hd x) hx).preimage hc,
      (isOpen_iff_eventually.2 fun x hx => Orientation.PreservesAt.eventually hx
        (((hL.prodMk contMDiff_snd) x).of_le (by simp))).preimage hc⟩
  have hne : a - 1 ∈ S := ((lineOrientation.prod o).preservesAt_id _).congr_of_eventuallyEq (by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show (a - 1, q.2).1 < a by simp)] with x hx
    exact Prod.ext (ha x.1 x.2 hx.le).symm rfl)
  exact (hS.eq_univ ⟨_, hne⟩).ge (mem_univ q.1)

end BordismPresentation.Signature
