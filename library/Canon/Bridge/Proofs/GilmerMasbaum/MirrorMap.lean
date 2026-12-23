/-
The mirror image of a standard handlebody above it.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.AxisMaps
import Canon.Bridge.Proofs.GilmerMasbaum.FlatTurnover
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# The mirror image of a standard handlebody

A diffeomorphism of space turns the standard handlebody over and puts it above itself: flat
petals framed downwards go to the mirror images of the petals, and the shells of the boxes over
the holes, which hold the meridians, meet neither the handlebody nor its image.

## Main definitions

* `Canon.BHMVPlanar.meridianShell`: a thickened meridian of the box.

## Main results

* `Canon.BHMVPlanar.exists_mirrorMap`.
-/

noncomputable section

open Set Function Real Bundle
open Canon.Skein (vertical)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- A thickened meridian of the box at its middle level. -/
def meridianShell : Set Space :=
  {p | 5 / 16 < p 0 ^ 2 + p 2 ^ 2 ∧ p 0 ^ 2 + p 2 ^ 2 < 1 ∧ |p 1| < 1 / 2}

lemma isOpen_meridianShell : IsOpen meridianShell := by
  have h : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  exact ((isOpen_lt continuous_const (((h 0).pow 2).add ((h 2).pow 2))).inter
    ((isOpen_lt (((h 0).pow 2).add ((h 2).pow 2)) continuous_const).inter
      (isOpen_lt (h 1).abs continuous_const)) :)

/-- Above a standard handlebody lies a mirror image of it under a diffeomorphism of space. -/
theorem exists_mirrorMap (g : ℕ) :
    ∃ F F' : Space → Space, ContMDiff (𝓡 3) (𝓡 3) ∞ F ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ F' ∧
      LeftInverse F' F ∧ RightInverse F' F ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) F ∧
      (∀ p ∈ standardHandlebodyUnion [g], F p ∉ standardHandlebodyUnion [g]) ∧
      (∀ (j : Fin g) (G : ℝ × ℝ → ℝ × ℝ),
        (∀ p : ℝ × ℝ, 1 / 2 ≤ |p.1| → |p.1| ≤ 1 → |p.2| ≤ 1 / 2 →
          ((G p).1 - petalCentre j) ^ 2 + (G p).2 ^ 2 < 1 ∨ netHeight g < (G p).2 ∧
            ((G p).1 - petalCentre j) ^ 2 + ((G p).2 - netHeight g) ^ 2 < 1) →
        ∀ p ∈ meridianShell, slabMap G p ∉ standardHandlebodyUnion [g] ∧
          slabMap G p ∉ F '' (standardHandlebodyUnion [g] : Set Space)) ∧
      ∀ S : Set (ℝ × ℝ), (∀ q ∈ S, |q.2| ≤ 3 / 2) →
        tangentMap (𝓡 3) (𝓡 3) F '' (framed (𝓡 3) (slabMap id) '' loweredLift S) =
          framed (𝓡 3) (slabMap id) '' planarLift (mirror (netHeight g) '' S) := by
  obtain ⟨φ, ψ, hφ, hψ, hl, hr, hφ', hfix, hsq, -, -⟩ :=
    exists_lineSqueeze (a := -(3 / 2)) (b := 3 / 2) (e := 1 / 10) (3 * g + 2) (by norm_num)
      (by norm_num)
  set Y := netHeight g with hY
  have hu : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  have hv : ContDiff ℝ ∞ fun t => Y - φ t := contDiff_const.sub hφ
  have hv' : ContDiff ℝ ∞ fun s => ψ (Y - s) := hψ.comp (contDiff_const.sub contDiff_id)
  have hw : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  have hdv : ∀ t, deriv (fun t => Y - φ t) t = -deriv φ t := fun t => deriv_const_sub Y
  have hdw : ∀ t : ℝ, deriv (fun t : ℝ => 1 - t) t = -1 := fun t => by simp
  set F := axisMap id (fun t => Y - φ t) (fun t => 1 - t) with hF
  set F' := axisMap id (fun s => ψ (Y - s)) (fun t => 1 - t) with hF'
  have hFF' : LeftInverse F' F := axisMap_leftInverse (fun _ => rfl)
    (fun t => by simp only [sub_sub_cancel]; exact hl t) fun t => sub_sub_cancel 1 t
  have hF'F : RightInverse F' F := axisMap_leftInverse (fun _ => rfl)
    (fun s => by simp only [hr (Y - s), sub_sub_cancel]) fun t => sub_sub_cancel 1 t
  have hy : ∀ q ∈ standardHandlebodyUnion [g], 3 * (g : ℝ) + 2 < F q 1 := fun q hq => by
    obtain ⟨h1, -⟩ := mem_union_singleton.1 hq
    have hR := (mem_planarRegion.1 h1).1
    have := (hsq (q 1) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 0)]) (by positivity))).2
    simp only [F, axisMap_one, hY, netHeight]
    linarith
  refine ⟨F, F', (contDiff_axisMap hu hv hw).contMDiff, (contDiff_axisMap hu hv' hw).contMDiff,
    hFF', hF'F, isOrientationPreserving_axisMap hu hv hw fun r s t => ?_,
    fun p hp h => ?_, fun j G hG p hp => ⟨fun h => ?_, ?_⟩, fun S hS => ?_⟩
  · rw [hdv, hdw, deriv_id]
    linarith [hφ' s]
  · obtain ⟨h1, -⟩ := mem_union_singleton.1 h
    have hR := (mem_planarRegion.1 h1).1
    nlinarith [hy p hp, sq_nonneg (F p 0), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  · obtain ⟨hp1, hp2, hp3⟩ := hp
    obtain ⟨h1, h2⟩ := mem_union_singleton.1 h
    obtain ⟨hR, hh⟩ := mem_planarRegion.1 h1
    simp [slabMap] at hR hh h2
    have h0 : 1 / 2 ≤ |p 0| ∧ |p 0| ≤ 1 := by
      constructor <;> nlinarith [sq_abs (p 0), abs_nonneg (p 0), h2.1, h2.2]
    rcases hG (p 0, p 1) h0.1 h0.2 hp3.le with e | ⟨e, -⟩
    · simp only [petalCentre] at e
      linarith [hh j]
    · simp only [hY, netHeight] at e
      nlinarith [sq_nonneg (G (p 0, p 1)).1, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  · rintro ⟨q, hq, e⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    obtain ⟨h1, h2⟩ := mem_union_singleton.1 hq
    have hh := (mem_planarRegion.1 h1).2 j
    have e0 : q 0 = (G (p 0, p 1)).1 := by
      simpa [F, slabMap] using congrArg (fun v : Space => v 0) e
    have e1 : Y - φ (q 1) = (G (p 0, p 1)).2 := by
      simpa [F, slabMap] using congrArg (fun v : Space => v 1) e
    have e2 : 1 - q 2 = 1 / 2 + 2 * p 2 := by
      simpa [F, slabMap] using congrArg (fun v : Space => v 2) e
    have h0 : 1 / 2 ≤ |p 0| ∧ |p 0| ≤ 1 := by
      constructor <;> nlinarith [sq_abs (p 0), abs_nonneg (p 0), h2.1, h2.2]
    rcases hG (p 0, p 1) h0.1 h0.2 hp3.le with h | ⟨h, h'⟩
    · have := hy q hq
      rw [show F q 1 = Y - φ (q 1) from rfl, e1] at this
      nlinarith [sq_nonneg ((G (p 0, p 1)).1 - petalCentre j),
        (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · rw [← e0, ← e1, sub_sub_cancel_left, neg_sq] at h'
      have hlt : |φ (q 1)| ≤ 3 / 2 :=
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 0 - petalCentre j)]) (by norm_num)
      have : φ (q 1) = q 1 := hl.injective (hfix _ (abs_le.1 hlt))
      rw [this] at h'
      simp only [petalCentre] at h'
      linarith
  · have key : ∀ q : Space × Space, (q.1 0, q.1 1) ∈ S → q.1 2 = 0 → q.2 = -vertical →
        tangentMap (𝓡 3) (𝓡 3) F (framed (𝓡 3) (slabMap id) q) =
          framed (𝓡 3) (slabMap id) (!₂[q.1 0, Y - q.1 1, 0], vertical) := fun q hq h2 hv2 => by
      have hF1 : F (slabMap id q.1) = slabMap id !₂[q.1 0, Y - q.1 1, 0] := by
        ext i
        fin_cases i <;> simp [F, slabMap, h2, hfix _ (abs_le.1 (hS _ hq))]
        norm_num
      refine TotalSpace.ext hF1 (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) F (slabMap id q.1)
          (mfderiv (𝓡 3) (𝓡 3) (slabMap id) q.1 q.2) =
        mfderiv (𝓡 3) (𝓡 3) (slabMap id) !₂[q.1 0, Y - q.1 1, 0] vertical
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv, hv2]
      show fderiv ℝ F (slabMap id q.1) (fderiv ℝ (slabMap id) q.1 (-vertical)) =
        fderiv ℝ (slabMap id) _ vertical
      rw [map_neg, fderiv_slabMap_id_vertical, fderiv_slabMap_id_vertical, map_neg,
        fderiv_axisMap hu hv hw]
      ext i
      fin_cases i <;> simp
    ext z
    constructor
    · rintro ⟨_, ⟨q, ⟨hq, h2, hv2⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨_, hq, by simp [mirror]⟩, by simp, rfl⟩, (key q hq h2 hv2).symm⟩
    · rintro ⟨⟨x, w⟩, ⟨⟨s, hs, e⟩, h2, rfl⟩, rfl⟩
      refine ⟨_, ⟨(!₂[s.1, s.2, 0], -vertical), ⟨by simpa using hs, by simp, rfl⟩, rfl⟩, ?_⟩
      rw [key _ (by simpa using hs) (by simp) rfl]
      refine congrArg (framed (𝓡 3) (slabMap id)) (Prod.ext ?_ rfl)
      ext i
      fin_cases i
      exacts [by simpa [mirror] using congrArg Prod.fst e,
        by simpa [mirror] using congrArg Prod.snd e, by simpa using h2.symm]

end Canon.BHMVPlanar

end
