/-
The half turn of the crossing pictures which exchanges over and under.
-/
import Canon.Bridge.Proofs.Skein.Marked.VerticalNormal
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Skein.OrientedBall

/-!
# The crossing turned over

The half turn of space about the diagonal of the plane keeps the standard ball, the crossing and
both smoothings, exchanges the two strands and reverses the height.  So a ball of a skein triple
may be turned over, and a vector which was on the lower side at a point is then on the upper
side.

## Main definitions and results

* `Skein.MarkedBridge.crossingTurn`: `(x, y, z) ↦ (y, x, -z)`.
* `Skein.MarkedBridge.isOrientedBall_comp_crossingTurn`: turned balls are oriented balls.
* `Skein.MarkedBridge.image_comp_crossingTurn_inter`: the three pictures of a turned ball.
* `Skein.MarkedBridge.isUpAt_comp_crossingTurn_iff`: the two sides are exchanged.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The half turn about the diagonal of the plane, as a linear map. -/
def crossingTurnLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 !![0, 1, 0; 1, 0, 0; 0, 0, -1]

theorem det_crossingTurnLin : LinearMap.det crossingTurnLin = 1 := by
  rw [crossingTurnLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_three]

/-- The half turn `(x, y, z) ↦ (y, x, -z)`, which exchanges the two strands of the standard
crossing. -/
def crossingTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero crossingTurnLin
    (by rw [det_crossingTurnLin]; exact one_ne_zero)).toContinuousLinearEquiv

theorem crossingTurn_apply (p : EuclideanSpace ℝ (Fin 3)) :
    crossingTurn p = !₂[p 1, p 0, -p 2] := by
  show crossingTurnLin p = _
  ext k
  fin_cases k <;> simp [crossingTurnLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

@[simp]
theorem crossingTurn_crossingTurn (p : EuclideanSpace ℝ (Fin 3)) :
    crossingTurn (crossingTurn p) = p := by
  ext k
  fin_cases k <;> simp [crossingTurn_apply]

/-- The two strands are exchanged. -/
@[simp]
theorem crossingTurn_crossStrip (k : Fin 2) (p : ℝ × ℝ) :
    crossingTurn (crossStrip k p) = crossStrip k.rev p := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [crossingTurn_apply, crossStrip, overStrip, underStrip, Fin.rev]

theorem crossingTurn_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossingTurn p ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [crossingTurn_apply] using hp 1
  · simpa [crossingTurn_apply] using hp 0
  · simpa [crossingTurn_apply] using hp 2

/-- The half turn keeps a set of which it keeps the points. -/
theorem image_crossingTurn_eq {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p ∈ P, crossingTurn p ∈ P) : crossingTurn '' P = P :=
  (image_subset_iff.2 h).antisymm fun p hp => ⟨_, h p hp, crossingTurn_crossingTurn p⟩

theorem crossingTurn_mem_crossingTangle {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingTangle) :
    crossingTurn p ∈ crossingTangle := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨by simpa [crossingTurn_apply] using h1, by simp [crossingTurn_apply, h2]⟩
  · exact .inl ⟨by simpa [crossingTurn_apply] using h1, by simp [crossingTurn_apply, h2]⟩

theorem crossingTurn_mem_zeroSmoothing {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ zeroSmoothing) :
    crossingTurn p ∈ zeroSmoothing := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨by simp [crossingTurn_apply, h1], ?_⟩
  simpa [crossingTurn_apply, abs_sub_comm (p 1) (p 0), add_comm (p 0) (p 1)] using h2

theorem crossingTurn_mem_inftySmoothing {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ inftySmoothing) :
    crossingTurn p ∈ inftySmoothing := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨by simp [crossingTurn_apply, h1], ?_⟩
  simpa [crossingTurn_apply, ← smoothAbs_neg (p 0 - p 1), add_comm (p 0) (p 1)] using h2

/-- The standard ball and the pictures invariant under the half turn are unchanged. -/
theorem image_comp_crossingTurn_inter {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (h : ∀ p ∈ P, crossingTurn p ∈ P) :
    (φ ∘ crossingTurn) '' (P ∩ standardBall) = φ '' (P ∩ standardBall) := by
  rw [image_comp, image_inter crossingTurn.injective, image_crossingTurn_eq h,
    image_crossingTurn_eq fun _ hp => crossingTurn_mem_standardBall hp]

theorem image_comp_crossingTurn_standardBall {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) :
    (φ ∘ crossingTurn) '' standardBall = φ '' standardBall := by
  rw [image_comp, image_crossingTurn_eq fun _ hp => crossingTurn_mem_standardBall hp]

/-- An oriented ball turned over is an oriented ball. -/
theorem isOrientedBall_comp_crossingTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    IsOrientedBall o (φ ∘ crossingTurn) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hdet : 0 < LinearMap.det
      (crossingTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [show (crossingTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = crossingTurnLin
      from rfl, det_crossingTurnLin]
    exact one_pos
  refine ⟨h1.comp crossingTurn.contDiff.contMDiff, fun x => ?_, fun p hp q hq h =>
    crossingTurn.injective
      (h3 (crossingTurn_mem_standardBall hp) (crossingTurn_mem_standardBall hq) h)⟩
  exact (h2 (crossingTurn x)).comp
    (Manifold.Orientation.euclidean_preserves_of_det_pos crossingTurn hdet x)
    (h1.mdifferentiableAt (by simp))
    ((crossingTurn.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- In the turned ball the upper side is the lower one. -/
theorem isUpAt_comp_crossingTurn_iff (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (q : EuclideanSpace ℝ (Fin 3)) (u : Vec3) :
    IsUpAt (φ ∘ crossingTurn) q u ↔ IsUpAt φ (crossingTurn q) (-u) := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 :=
    mfderiv (𝓡 3) thickeningModel φ (crossingTurn q) with hL
  set L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 :=
    mfderiv (𝓡 3) thickeningModel (φ ∘ crossingTurn) q with hL'
  have h : ∀ v, L' v = L (crossingTurn v) := fun v =>
    congrFun (congrArg DFunLike.coe (((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      crossingTurn.hasFDerivAt.hasMFDerivAt).mfderiv) v
  show (∃ v, L' v = u ∧ 0 < v 2) ↔ ∃ v, L v = -u ∧ 0 < v 2
  constructor
  · rintro ⟨v, hv, h2⟩
    refine ⟨crossingTurn (-v), ?_, by simpa [crossingTurn_apply] using h2⟩
    rw [← h, map_neg, hv]
  · rintro ⟨v, hv, h2⟩
    refine ⟨crossingTurn (-v), ?_, by simpa [crossingTurn_apply] using h2⟩
    rw [h, crossingTurn_crossingTurn, map_neg, hv, neg_neg]

end Skein.MarkedBridge
