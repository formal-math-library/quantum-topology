/-
Strips whose frames make full turns more, with their signs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.Regauge

/-!
# Turned strips

The complex frame of a strip can be turned, a full turn or several ones across the strip.  The
normal form turns too, and the ratio of a system of orientations to signs of the normal forms stays.

## Main results

* `FloerAnalysis.Orientation.isNormalStrip_turnStrip`: the turned strip.
* `FloerAnalysis.Orientation.HasNormalRatio.turn`: its ratio.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton
open SeidelSmith.StripIndex (IsStripGauge IsEndBasis)
open Links5 (gaugePotential_id)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The strip `r` in the frame turned `k` times in the first coordinate. -/
def turnStrip (k : ℤ) (r : StripRep d X) : StripRep d X :=
  (r.map, fun p => r.frame p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1,
    fun p => TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 * r.coframe p,
    turnPotential k r.potential)

/-- A rotation followed by full turns. -/
theorem endRotation_mul_shift (θ : Fin d → ℝ) (k : ℤ) (s : ℝ) :
    TR.endRotation θ s * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s =
      TR.endRotation (shiftEnd k θ) s := by
  rw [endRotation_mul_endRotation]
  congr 1
  funext i
  simp only [Pi.add_apply, shiftEnd]
  split <;> simp

/-- The turn back is the inverse turn. -/
theorem inverse_turn (k : ℤ) (s : ℝ) :
    Ring.inverse (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s) =
      TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s := by
  have h := inverse_mul_turn (d := d) isUnit_one k s
  rwa [one_mul, Ring.inverse_one, mul_one] at h

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- **The turned strip** has the turned normal form. -/
theorem isNormalStrip_turnStrip {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
    {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ} (hr : r.IsOver φ)
    (hG : IsStripGauge r x y Bm Bp θm θp fun _ => .id ℝ _) {k : ℤ}
    (hx : IsEndBasis Tα Tβ x Bm (shiftEnd k θm)) (hy : IsEndBasis Tα Tβ y Bp (shiftEnd k θp))
    (hS : IsPotential θm θp r.potential) :
    IsNormalStrip φ (shiftEnd k θm) (shiftEnd k θp) (turnStrip k r) := by
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => TR.endRotation (shiftEnd k 0) p.1
  have hend : ∀ {z : X} {σ : ℤˣ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ},
      EndLimit (fun p => r.frameInChart z p * .id ℝ _) (fun s => B * TR.endRotation θ s) σ →
      EndLimit (fun p => r.frameInChart z p * G p)
        (fun s => B * TR.endRotation (shiftEnd k θ) s) σ :=
    fun h => (h.mul (.of_fst (TR.contDiff_endRotation (shiftEnd k 0)).contDiffOn _)).congr_limit
      fun s _ => by rw [← endRotation_mul_shift]; exact (mul_assoc _ _ _).symm
  refine isNormalStrip_of_gauge hr (G := G) ⟨((TR.contDiff_endRotation _).comp
    contDiff_fst).contDiffOn, fun p _ => isUnit_endRotation _ _, fun p hp => ?_,
    fun p hp he v => by rw [endRotation_shiftEnd_edge k he], hend hG.left, hend hG.right⟩ hx hy
    (fun p _ => ⟨rfl, rfl, by rw [inverse_turn]; rfl⟩) (hS.turn k)
  exact (hG.commute p hp).mul_left (commute_endRotation _ _)

variable {o : CoherentOrientation 𝒥 Tα Tβ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
  {a b : Fin d → ℝ} {ε : ℤˣ} {k : ℤ}

/-- **The ratio at the turned strip** is the same. -/
theorem HasNormalRatio.turn (hJ : J ∈ 𝒥)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    (hs : IsSignSystem fun _ _ => sgn) (hr : IsNormalStrip φ a b r)
    (hq : IsNormalStrip φ (shiftEnd k a) (shiftEnd k b) (turnStrip k r))
    (h : HasNormalRatio o sgn φ J r ε) : HasNormalRatio o sgn φ J (turnStrip k r) ε := by
  obtain ⟨f, hf⟩ := hr.exists_isModelFraming
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => TR.endRotation (shiftEnd k 0) p.1
  have he : changeBorder G (fun p => Ring.inverse (G p)) f =
      f.transport (turnSection k) (turnSection (-k)) := by
    have h1 : fieldMul (fun p => Ring.inverse (G p)) = turnSection (d := d) k :=
      LinearMap.ext fun ξ => funext fun p => by
        rw [fieldMul_apply, inverse_turn]
        rfl
    have h2 : fieldMul G = turnSection (d := d) (-k) := LinearMap.ext fun ξ => funext fun p => by
      show _ = TR.endRotation (shiftEnd (- -k) 0) p.1 (ξ p)
      rw [neg_neg]
      rfl
    rw [changeBorder, h1, h2]
  refine hq.hasNormalRatio_of_framing hJ hi (hs.isModelSign _ _ hq.isGeneric_left
    hq.isGeneric_right) (hf.turn hr.isGeneric_left hr.isGeneric_right hr.isPotential k) ?_
  have hG : ContDiffOn ℝ ∞ G strip :=
    ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  have hpot : ∀ p ∈ strip, turnPotential k r.potential p = gaugePotential r G p := fun p hp => by
    have h1 := gaugePotential_mul_turn r (G := fun _ => 1) contDiffOn_const k hp isUnit_one
    simp only [one_mul] at h1
    exact h1.trans (by rw [show gaugePotential r (fun _ => 1) = _ from gaugePotential_id r]) |>.symm
  rw [← he, sign_changeBorder hJ hi hr.isOver hq.isOver hG (fun p _ => isUnit_endRotation _ _)
    (fun p hp => ⟨rfl, rfl, hpot p hp⟩) (hr.isFraming hi hf), h f hf, he]
  exact congrArg _ (hs.turn a b hr.isGeneric_left hr.isGeneric_right _ f k hr.isPotential hf).symm

end FloerAnalysis.Orientation
