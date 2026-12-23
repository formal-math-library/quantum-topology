/-
A ring around the pattern on the last strand of a closed braid.
-/
import Canon.Lemmas.BareCurves.Tube.RingStrand
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Homfly.Satellite.TubeIsotopy

/-!
# A ring around a pattern

A pattern with a ring around it, on the last strand of a closed braid, gives the same satellite as
the pattern alone and the core of the annulus on a new strand, which turns once around the last one.

## Main results

* `BareCurves.mk_push_ringed`: the satellites agree.
-/

noncomputable section

namespace BareCurves

open Homfly hiding thickening
open AnnulusLoop Braid Function Homfly.Annulus Manifold Set SkeinCount
open Braid.ClosedBraid Braid.MeridianStrand
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ}

/-- The framed points of the ring are those of the core of the annulus, in the tube around the
ring. -/
theorem pushPoints_coreCircle {R a b : ℝ} {hR : 0 < R} {ha : 0 < a} {T : R3 → R3}
    (hT : IsTubularFamily (ringLink hR ha b) fun _ => T) :
    pushPoints T '' coreCircle.1.points =
      framedPointsOn (ringCurve R) (fun _ => !₂[0, a, b]) univ := by
  have hd : Differentiable ℝ (fun t => cyl ((3 / 2 : ℝ), (0 : ℝ)) t) := fun t => by
    simpa using (hasDerivAt_core 1 t).differentiableAt
  rw [points_coreCircle, ← hT.1.framedPointsOn_comp 0 hd mem_thickening_core univ,
    show (fun t => T (cyl (3 / 2, 0) t)) = (ringLink hR ha b).toFun 0 from
      funext fun t => (hT.2 0 t).1, framedPointsOn_eq_of_field _ _ _ fun t => (hT.2 0 t).2,
    ringLink_toFun, show (ringLink hR ha b).framing 0 = fun _ => !₂[0, a, b] from rfl]
  rw [← funext (ringCurve_add R)]
  exact framedPointsOn_comp_add (ringCurve R) (fun _ => !₂[0, a, b]) _

/-- **A ring around a pattern** on the last strand of a closed braid is a new strand that turns once
around this one. -/
theorem mk_push_ringed {u : List (Fin (n + 1 - 1) × Bool)}
    (hlast : strandPerm u (Fin.last n) = Fin.last n) {f : Fin m → Fin (n + 1)}
    {L₀ : Knot.Link 𝓘(ℝ, R3) R3 m} (h₀ : IsClosedBraidFrom u f L₀) {c₀ : Fin m}
    (hc₀ : f c₀ = Fin.last n) {L₁ : Knot.Link 𝓘(ℝ, R3) R3 (m + 1)}
    (h₁ : IsClosedBraidFrom (twisted u (Fin.last n) true) (ringSlots f) L₁)
    {K : Knot.FramedLink R3 m} {K₁ : Knot.FramedLink R3 (m + 1)} {E : Fin m → R3 → R3}
    {E₁ : Fin (m + 1) → R3 → R3} (hE : IsTubularFamily K E) (hE₁ : IsTubularFamily K₁ E₁)
    (hK : K.IsotopicB (upright L₀ (IsClosedBraid.isBraided ⟨f, h₀⟩)))
    (hK₁ : K₁.IsotopicB (upright L₁ (IsClosedBraid.isBraided ⟨_, h₁⟩))) {l R : ℝ} (hl : 0 < l)
    (hR : 0 < R) (h : 2 * l ^ 2 < R ^ 2) {D₀ L : ClosedLink region} (hL : IsRinged l R D₀ L)
    (D : Fin m → ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) (hE.1.push (update D c₀ L)) =
      Quot.mk _ (hE₁.1.push (Fin.lastCases coreCircle (update D c₀ D₀))) := by
  obtain ⟨a, b, ha, hL⟩ := hL
  obtain ⟨K', E', hE', hK', H⟩ := exists_ring_strand hlast h₀ hc₀
  obtain ⟨T, hT, hT'⟩ := exists_isTubularFamily_ringLink hR ha b h
  obtain ⟨K'', hK'', H'⟩ := H hl hR ha hT hT'
  rw [hE.mk_push_eq_of_isotopicB hE' (hK.trans hK'.symm),
    ← hK''.mk_push_eq_of_isotopicB hE₁ ((H' h₁).trans hK₁.symm)]
  refine hE'.1.mk_push_comp_inner (isEmbeddingFamily_ringParts hl hT hT') hK''.1 fun i => ?_
  have hT₀ := pushPoints_coreCircle hT
  ext q
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hq
    by_cases hi : i = c₀
    · subst hi
      rw [update_self, hL] at hq
      rcases hq with hq | hq
      · exact ⟨i.castSucc, by simp [ringIndex], by simpa [ringParts] using hq⟩
      · exact ⟨Fin.last m, by simp [ringIndex], by simpa [ringParts, hT₀] using hq⟩
    · exact ⟨i.castSucc, by simp [ringIndex], by simpa [ringParts, hi] using hq⟩
  · rintro ⟨j, hj, hq⟩
    induction j using Fin.lastCases with
    | last =>
      simp only [ringIndex, Fin.lastCases_last] at hj
      subst hj
      rw [update_self, hL]
      exact Or.inr (by simpa [ringParts, hT₀] using hq)
    | cast c =>
      simp only [ringIndex, Fin.lastCases_castSucc, id] at hj
      subst hj
      by_cases hc : c = c₀
      · subst hc
        rw [update_self, hL]
        exact Or.inl (by simpa [ringParts] using hq)
      · simpa [ringParts, hc] using hq

end BareCurves
