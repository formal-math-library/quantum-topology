/-
The maps of births and deaths in a cable.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Births
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Straight

/-!
# Maps of births and deaths

Velocities in the half plane of positive first coordinates, with the upper half of the vertical
line, have segments which avoid zero.  The arcs of layers move in it beyond their middles and in
its mirror image before, so any two layers of one birth are homotopic and have equal maps.

## Main definitions and results

* `FoamCat.KirbyColour.IsUpward`: the half plane.
* `FoamCat.KirbyColour.birthMap`, `FoamCat.KirbyColour.deathMap`: the maps.
* `FoamCat.KirbyColour.IsLayer.map_eq_birthMap`, `IsLayer.map_flip_eq_deathMap`: any layer has
  them.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

/-- A velocity of growing level, or of resting level and growing place. -/
def IsUpward (v : ℝ × ℝ) : Prop := 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2

theorem IsUpward.of_nonneg {v : ℝ × ℝ} (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) (h : v ≠ 0) :
    IsUpward v := by
  rcases h1.lt_or_eq with h1 | h1
  · exact .inl h1
  · exact .inr ⟨h1.symm, h2.lt_of_ne fun e => h (Prod.ext h1.symm e.symm)⟩

theorem IsUpward.smul {v : ℝ × ℝ} (h : IsUpward v) {r : ℝ} (hr : 0 < r) : IsUpward (r • v) := by
  rcases h with h | ⟨h, h'⟩
  · exact .inl (by simpa using mul_pos hr h)
  · exact .inr ⟨by simp [h], by simpa using mul_pos hr h'⟩

/-- Segments between upward velocities avoid zero. -/
theorem IsUpward.segment_ne_zero {v w : ℝ × ℝ} (hv : IsUpward v) (hw : IsUpward w) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • v + s • w ≠ 0 := by
  intro h
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h
  rcases hv with hv | ⟨hv, hv'⟩ <;> rcases hw with hw | ⟨hw, hw'⟩
  · nlinarith [hs.1, hs.2, h.1, mul_nonneg (sub_nonneg.2 hs.2) hv.le, mul_nonneg hs.1 hw.le]
  · rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [mul_pos (sub_pos.2 h1) hv, h.1, mul_eq_zero_of_right s hw]
    · subst h1; linarith [h.2]
  · rcases hs.1.lt_or_eq with h1 | h1
    · nlinarith [mul_pos h1 hw, h.1, mul_eq_zero_of_right (1 - s) hv]
    · subst h1; linarith [h.2]
  · nlinarith [hs.1, hs.2, h.2, mul_nonneg (sub_nonneg.2 hs.2) hv'.le, mul_nonneg hs.1 hw'.le]

/-- So do the segments between velocities whose mirror images in the vertical line are upward. -/
theorem segment_ne_zero_of_mirror {v w : ℝ × ℝ} (hv : IsUpward (-v.1, v.2))
    (hw : IsUpward (-w.1, w.2)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • v + s • w ≠ 0 := by
  intro h
  refine hv.segment_ne_zero hw hs ?_
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h ⊢
  exact ⟨by linarith [h.1], h.2⟩

variable {n : ℕ} {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ}
  {p p' : Parallel m → ℝ → ℝ} {l y l' y' : ℝ → ℝ}

namespace IsLayer

variable (h : IsLayer m i j p l y) (h' : IsLayer m i j p' l' y')

include h

/-- The arc of a layer climbs beyond its middle. -/
theorem isUpward_right {w : ℝ} (hw : 0 ≤ w) : IsUpward (deriv l w, deriv y w) :=
  .of_nonneg (h.deriv_level_nonneg w hw) (h.deriv_place_nonneg w) fun e =>
    (h.immersed w).elim (absurd (Prod.ext_iff.1 e).1) (absurd (Prod.ext_iff.1 e).2)

/-- The arc of a layer comes down before its middle. -/
theorem isUpward_left {w : ℝ} (hw : w ≤ 0) : IsUpward (-deriv l w, deriv y w) :=
  .of_nonneg (neg_nonneg.2 (h.deriv_level_nonpos w hw)) (h.deriv_place_nonneg w) fun e =>
    (h.immersed w).elim (absurd (neg_eq_zero.1 (Prod.ext_iff.1 e).1))
      (absurd (Prod.ext_iff.1 e).2)

/-- The picture of a layer, to multiplicities equal to those after the birth. -/
theorem isPlanar_to (hm : addPair m i = m') :
    IsPlanar 1 m m' (layerComp i) (layerCurve j p l y) :=
  hm ▸ h.isPlanar

include h'

/-- **Layers of one birth are homotopic.** -/
theorem homotopic : PlanarHomotopic 1 m (addPair m i) (layerComp i) (layerCurve j p l y)
    (layerCurve j p' l' y') := by
  refine .linear h.isPlanar.toIsPlanarPath h'.isPlanar.toIsPlanarPath (η := 1 / 32) (by norm_num)
    (fun α u hu hu' => ?_) fun α u _ s hs e => ?_
  · have hu2 : u < 1 / 32 ∨ 31 / 32 < u := by
      by_contra! hne
      exact hu' ⟨hne.1, by linarith [hne.2]⟩
    rcases α with _ | a
    · have hw : 15 / 16 ≤ |arcParam j u| := by
        rcases parallelSign_eq_one_or (j + 1) with s | s <;> rcases hu2 with hu2 | hu2 <;>
          simp only [arcParam, orient, s, le_abs] <;>
          first | (left; linarith) | (right; linarith)
      simp only [layerCurve, h.level_eq _ hw, h'.level_eq _ hw]
      rcases le_abs.1 hw with hw | hw
      · rw [h.place_right _ hw, h'.place_right _ hw]
      · rw [h.place_left _ (by linarith), h'.place_left _ (by linarith)]
    · have hv : orient a.2 u ≤ 1 / 16 ∨ 15 / 16 ≤ orient a.2 u := by
        rcases parallelSign_eq_one_or a.2 with s | s <;> rcases hu2 with hu2 | hu2 <;>
          simp only [orient, s] <;> first | (left; linarith) | (right; linarith)
      simp only [layerCurve]
      rcases hv with hv | hv
      · rw [h.path_early a _ hv, h'.path_early a _ hv]
      · rw [h.path_late a _ hv, h'.path_late a _ hv]
  · rcases α with _ | a
    · rw [h.deriv_none, h'.deriv_none, smul_comm, smul_comm s, ← smul_add, smul_eq_zero] at e
      rcases e with e | e
      · rcases parallelSign_eq_one_or (j + 1) with s | s <;> norm_num [s] at e
      · rcases le_total 0 (arcParam j u) with hw | hw
        · exact (h.isUpward_right hw).segment_ne_zero (h'.isUpward_right hw) hs e
        · exact segment_ne_zero_of_mirror (v := (deriv l _, deriv y _))
            (w := (deriv l' _, deriv y' _)) (h.isUpward_left hw) (h'.isUpward_left hw) hs e
    · rw [h.deriv_some, h'.deriv_some] at e
      have e1 := (Prod.ext_iff.1 e).1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e1
      rcases parallelSign_eq_one_or a.2 with s | s <;> rw [s] at e1 <;> linarith

end IsLayer

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type} [CommRing R] {N : ℕ}
  (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- Some layer of each birth exists. -/
theorem exists_isLayer (hj : j ≤ m i) : ∃ p l y, IsLayer m i j p l y :=
  ⟨_, _, _, isTimeChange_shell.isLayer hj⟩

/-- **The map of a birth** of a pair at the places `j`, `j + 1` of the `i`-th component. -/
def birthMap (hj : j ≤ m i) (hm : addPair m i = m') :
    (⨁ q, A.space (framedCable T m) q) →ₗ[R] ⨁ q, A.space (framedCable T m') q :=
  ((exists_isLayer hj).choose_spec.choose_spec.choose_spec.isPlanar_to hm).map A T one_pos

/-- **The map of a death** of the pair at the places `j`, `j + 1` of the `i`-th component. -/
def deathMap (hj : j ≤ m i) (hm : addPair m i = m') :
    (⨁ q, A.space (framedCable T m') q) →ₗ[R] ⨁ q, A.space (framedCable T m) q :=
  ((exists_isLayer hj).choose_spec.choose_spec.choose_spec.isPlanar_to hm).flip.map A T one_pos

/-- **Every layer has the map of the birth.** -/
theorem IsLayer.map_eq_birthMap (h : IsLayer m i j p l y) (hm : addPair m i = m') :
    (h.isPlanar_to hm).map A T one_pos = birthMap A T h.le hm := by
  subst hm
  exact ((exists_isLayer h.le).choose_spec.choose_spec.choose_spec.homotopic h).map_eq A T
    (exists_isLayer h.le).choose_spec.choose_spec.choose_spec.isPlanar h.isPlanar one_pos

/-- **Every layer upside down has the map of the death.** -/
theorem IsLayer.map_flip_eq_deathMap (h : IsLayer m i j p l y) (hm : addPair m i = m') :
    (h.isPlanar_to hm).flip.map A T one_pos = deathMap A T h.le hm := by
  subst hm
  exact ((exists_isLayer h.le).choose_spec.choose_spec.choose_spec.homotopic h).flip.map_eq A T
    (exists_isLayer h.le).choose_spec.choose_spec.choose_spec.isPlanar_flip h.isPlanar_flip one_pos

end FoamCat.KirbyColour

end
