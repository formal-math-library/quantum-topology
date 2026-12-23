/-
Changing the braid of a knot in short-circuit position.
-/
import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.BoxReplace

/-!
# Changing the braid of a knot in short-circuit position

A knot in short-circuit position for a pure braid word stays in short-circuit position when the
geometric braid of another pure braid word on the same number of strands is put in the place of
its braid: the closing arcs are not touched.

## Main results

* `Braid.BoxFamily.wordCurve_eq_point`: where the knot is on a strand of the braid, the curve of
  a word is on the same strand of the braid of the word, at the same height.
* `Braid.IsShortCircuitClosure.InPosition.of_wordCurve`: a knot that follows the curve of another
  pure braid word on the same strands is in short-circuit position for it.
* `Braid.IsShortCircuitClosure.InPosition.exists_word`: a knot in short-circuit position for any
  other pure braid word on the same strands, with the same closing arcs.
* `Braid.IsShortCircuitClosure.InPosition.exists_isotopic_of_mk_eq`: for another word of the same
  braid the knot is isotopic to the given one.
-/

open scoped Manifold
open Set

namespace Braid

namespace BoxFamily

open Traversal BoxTraversal

variable {n : ℕ} {w u : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Where the knot is at a point of the strand `j` of the braid of `w`, the curve of the word `u`
is at the point of the strand `j` of the braid of `u` at the same height. -/
theorem wordCurve_eq_point {t : ℝ} {j : Fin n} {s : ℝ} (h : K 0 t = point w j s) :
    wordCurve K w u t = point u j s := by
  have hs : 1 - K 0 t 2 = s := by
    rw [h, point_apply_two]
    ring
  have h' : K 0 t = point w j (1 - K 0 t 2) := by
    rw [hs]
    exact h
  have e := curve_of_eq_point (K := K) (w := w)
    (fun (_ : ℝ) k s => strand u k (u.length * s)) 0 h'
  rw [hs] at e
  have h2 : K 0 t 2 = 1 - s := by rw [← hs]; ring
  rw [h2] at e
  exact e

end BoxFamily

namespace IsShortCircuitClosure

open Traversal BoxTraversal BoxFamily Vassiliev

/-- **The word curve of a knot in short-circuit position.** Let the knot `K` be in short-circuit
position for a word `w` that does not permute the strands, let `u` be another such word on the
same strands, and let the knot `K'` follow the curve with the geometric braid of `u` in the place
of the braid of `w`. Then `K'` is in short-circuit position for `u`, and it is at the same point
as `K` at every parameter at which one of the two knots is outside the box: it has the closing
arcs of `K`. -/
theorem InPosition.of_wordCurve {k : ℕ} {w u : List (Fin (2 * k + 1 - 1) × Bool)}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : InPosition w K) (hw : strandPerm w = 1) (hu : strandPerm u = 1)
    (hK' : ∀ t, K' 0 t = wordCurve K w u t) :
    InPosition u K' ∧ ∀ t : ℝ,
      K' 0 t ∉ braidBox (2 * k + 1) ∨ K 0 t ∉ braidBox (2 * k + 1) → K' 0 t = K 0 t := by
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := hK
  have hperm : strandPerm u = strandPerm w := hu.trans hw.symm
  -- outside the box the two knots agree
  have hout : ∀ t, K 0 t ∉ braidBox (2 * k + 1) → K' 0 t = K 0 t := fun t ht => by
    rw [hK', wordCurve_of_notMem hperm ht]
  -- inside the box the new knot is on the braid of `u`
  have hin : ∀ t, K 0 t ∈ braidBox (2 * k + 1) → ∃ j : Fin (2 * k + 1), ∃ s : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ K 0 t = point w j s ∧ K' 0 t = point u j s := fun t ht => by
    obtain ⟨j, hj, h0, h1⟩ := exists_eq_point hbox ht
    exact ⟨j, _, h0, h1, hj, by rw [hK', wordCurve_eq_point hj]⟩
  have hin' : ∀ t, K 0 t ∈ braidBox (2 * k + 1) → K' 0 t ∈ braidBox (2 * k + 1) :=
    fun t ht => by
      obtain ⟨j, s, h0, h1, -, h2⟩ := hin t ht
      rw [h2]
      exact point_mem_braidBox u j h0 h1
  have hiff : ∀ t, K' 0 t ∉ braidBox (2 * k + 1) → K 0 t ∉ braidBox (2 * k + 1) :=
    fun t ht h => ht (hin' t h)
  -- the ends of the strands
  have htop : ∀ (t : ℝ) (m : ℕ), m < 2 * k + 1 → K 0 t = !₂[(m : ℝ), 0, 1] →
      K' 0 t = !₂[(m : ℝ), 0, 1] := by
    intro t m hm ht
    have e : K 0 t = point w ⟨m, hm⟩ 0 := by rw [point_zero, ht]
    rw [hK', wordCurve_eq_point e, point_zero]
  have hbot : ∀ (t : ℝ) (m : ℕ), m < 2 * k + 1 → K 0 t = !₂[(m : ℝ), 0, 0] →
      K' 0 t = !₂[(m : ℝ), 0, 0] := by
    intro t m hm ht
    have e : K 0 t = point w ⟨m, hm⟩ 1 := by rw [point_one, hw, ht]; rfl
    rw [hK', wordCurve_eq_point e, point_one, hu]
    rfl
  have hrun : ∀ {p q : EuclideanSpace ℝ (Fin 3)},
      (∀ t, K 0 t = p → K' 0 t = p) → (∀ t, K 0 t = q → K' 0 t = q) →
      RunsOutside K (braidBox (2 * k + 1)) p q →
      RunsOutside K' (braidBox (2 * k + 1)) p q := by
    rintro p q hp hq ⟨s, t, hst, hs, ht, hbetween⟩
    exact ⟨s, t, hst, hp s hs, hq t ht, fun x hx => by
      rw [hout x (hbetween x hx)]
      exact hbetween x hx⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨hp, hpb⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      obtain rfl : i = 0 := Subsingleton.elim i 0
      by_cases ht : K 0 t ∈ braidBox (2 * k + 1)
      · obtain ⟨j, s, h0, h1, -, h2⟩ := hin t ht
        rw [h2]
        exact point_mem_geometricBraid u j h0 h1
      · rw [hout t ht] at hpb
        exact absurd hpb ht
    · intro hp
      obtain ⟨j, hj, h0, h1⟩ := eq_point_of_mem_geometricBraid hp
      have hq : point w j (1 - p 2) ∈ K.carrier ∩ braidBox (2 * k + 1) := by
        rw [hbox]
        exact point_mem_geometricBraid w j h0 h1
      obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hq.1
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have e : K' 0 t = p := by
        rw [hK', wordCurve_eq_point ht, ← hj]
      rw [← e]
      refine ⟨Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩, ?_⟩
      rw [e, hj]
      exact point_mem_braidBox u j h0 h1
  · intro p hp hpb
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have ht := hiff t hpb
    rw [hout t ht]
    exact hplane _ (Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩) ht
  · intro j hj
    refine hrun (fun t ht => ?_) (fun t ht => ?_) (hT j hj)
    · have h := htop t (2 * j + 1) (by omega) (by rw [ht]; push_cast; rfl)
      rw [h]
      push_cast
      rfl
    · have h := htop t (2 * j + 2) (by omega) (by rw [ht]; push_cast; rfl)
      rw [h]
      push_cast
      rfl
  · intro j hj
    refine hrun (fun t ht => ?_) (fun t ht => ?_) (hB j hj)
    · have h := hbot t (2 * j) (by omega) (by rw [ht]; push_cast; rfl)
      rw [h]
      push_cast
      rfl
    · have h := hbot t (2 * j + 1) (by omega) (by rw [ht]; push_cast; rfl)
      rw [h]
      push_cast
      rfl
  · refine hrun (fun t ht => ?_) (fun t ht => ?_) hback
    · have h := hbot t (2 * k) (by omega) (by rw [ht]; push_cast; rfl)
      rw [h]
      push_cast
      rfl
    · have h := htop t 0 (by omega) (by rw [ht]; push_cast; rfl)
      rw [h]
      push_cast
      rfl
  · rintro t (ht | ht)
    · exact hout t (hiff t ht)
    · exact hout t ht

/-- **The braid of a knot in short-circuit position can be changed.** Let the knot `K` be in
short-circuit position for a word `w` that does not permute the strands, and let `u` be another
such word on the same strands. Then there is a knot in short-circuit position for `u` that is at
the same point as `K` at every parameter at which one of the two knots is outside the box: it has
the closing arcs of `K`. -/
theorem InPosition.exists_word {k : ℕ} {w u : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : InPosition w K) (hw : strandPerm w = 1) (hu : strandPerm u = 1) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      InPosition u K' ∧ ∀ t : ℝ,
        K' 0 t ∉ braidBox (2 * k + 1) ∨ K 0 t ∉ braidBox (2 * k + 1) → K' 0 t = K 0 t :=
  have hemb := isEmbCurve_wordCurve hK.1 (hu.trans hw.symm)
  ⟨hemb.link, hK.of_wordCurve hw hu fun t => IsEmbCurve.link_apply hemb 0 t⟩

/-- **The knot in short-circuit position does not depend on the word of the braid.** A knot in
short-circuit position for a word is isotopic to a knot in short-circuit position for any other
word of the same braid. -/
theorem InPosition.exists_isotopic_of_mk_eq {k : ℕ} {w w' : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : InPosition w K)
    (h : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) =
      BraidGroup.mk (2 * k + 1) (FreeGroup.mk w')) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ InPosition w' K' := by
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := hK
  obtain ⟨K', hiso, hbox', hplane', hout, hfix⟩ :=
    _root_.Braid.exists_isotopic_of_mk_eq hbox hplane h
  have hruns : ∀ a b : EuclideanSpace ℝ (Fin 3), (a 2 = 0 ∨ a 2 = 1) → (b 2 = 0 ∨ b 2 = 1) →
      RunsOutside K (braidBox (2 * k + 1)) a b → RunsOutside K' (braidBox (2 * k + 1)) a b := by
    rintro a b ha hb ⟨s, t, hst, hs, ht, hu⟩
    refine ⟨s, t, hst, ?_, ?_, fun u hu' => ?_⟩
    · rw [hfix s (by rw [hs]; exact ha), hs]
    · rw [hfix t (by rw [ht]; exact hb), ht]
    · rw [hout u (hu u hu')]
      exact hu u hu'
  exact ⟨K', hiso, hbox', hplane',
    fun j hj => hruns _ _ (Or.inr (by simp)) (Or.inr (by simp)) (hT j hj),
    fun j hj => hruns _ _ (Or.inl (by simp)) (Or.inl (by simp)) (hB j hj),
    hruns _ _ (Or.inl (by simp)) (Or.inr (by simp)) hback⟩

end IsShortCircuitClosure

end Braid
