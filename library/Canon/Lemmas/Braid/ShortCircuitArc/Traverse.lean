/-
The traversal of a knot in short-circuit position with straightened strand ends.
-/
import Canon.Lemmas.Braid.ShortCircuitArc.Straighten
import Canon.Lemmas.Braid.ShortCircuitGamma

/-!
# A knot along the straightened strands

A knot in short-circuit position for a word `w` of a pure braid is isotopic to a knot that runs
along the straightened strands of `w` (`Braid.ShortCircuitArc.spoint`) in turn, down the strands
of even number and up the strands of odd number, and in the plane of the picture outside the box
between them.

## Main definitions

* `Braid.ShortCircuitArc.IsStraight w K a b`: the knot `K` runs along the straightened strands of
  `w` in turn, between the parameters `a j` and `b j` on the strand `j`.

## Main results

* `Braid.ShortCircuitArc.exists_isotopic_isStraight`: a knot in short-circuit position for a word
  of a pure braid is isotopic to such a knot.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Braid

namespace ShortCircuitArc

open Traversal

/-- The knot `K` runs along the straightened strands `0, …, 2k` of the word `w` in turn, down
the strands of even number and up the strands of odd number, between the parameters `a j` and
`b j` on the strand `j`; between two consecutive strands, and after the last one until it comes
back to the first strand after one period, it runs outside the box in the plane of vanishing
second coordinate. The word does not permute the strands. -/
structure IsStraight {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (a b : ℕ → ℝ) : Prop where
  perm : strandPerm w = 1
  lt : ∀ j ≤ 2 * k, a j < b j
  gap : ∀ j < 2 * k, b j < a (j + 1)
  last : b (2 * k) < a 0 + 2 * Real.pi
  on : ∀ (j : ℕ) (hj : j < 2 * k + 1), ∀ t ∈ Icc (a j) (b j),
    K 0 t = spoint w ⟨j, hj⟩ (1 - K 0 t 2)
  start : ∀ j ≤ 2 * k, K 0 (a j) 2 = if Even j then 1 else 0
  stop : ∀ j ≤ 2 * k, K 0 (b j) 2 = if Even j then 0 else 1
  deriv_neg : ∀ j ≤ 2 * k, Even j → ∀ t ∈ Icc (a j) (b j), deriv (fun u => K 0 u 2) t < 0
  deriv_pos : ∀ j ≤ 2 * k, ¬Even j → ∀ t ∈ Icc (a j) (b j), 0 < deriv (fun u => K 0 u 2) t
  out : ∀ j < 2 * k, ∀ t ∈ Ioo (b j) (a (j + 1)),
    K 0 t 1 = 0 ∧ K 0 t ∉ braidBox (2 * k + 1)
  out_last : ∀ t ∈ Ioo (b (2 * k)) (a 0 + 2 * Real.pi),
    K 0 t 1 = 0 ∧ K 0 t ∉ braidBox (2 * k + 1)

/-- **A knot in short-circuit position, with straight strand ends.** A knot in short-circuit
position for a word `w` of a pure braid is isotopic to a knot that runs along the straightened
strands of `w` in turn and outside the box in the plane of the picture. -/
theorem exists_isotopic_isStraight {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsShortCircuitClosure.InPosition w K) :
    ∃ (K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (a b : ℕ → ℝ), K.IsotopicB K₁ ∧ IsStraight w K₁ a b := by
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := hK
  have hpure : strandPerm w = 1 := IsShortCircuitClosure.strandPerm_eq_one hw
  obtain ⟨a, b, htr⟩ := exists_isTraversal hpure hbox hT hB hback
  have hmem : ∀ t, K 0 t ∈ K.carrier := fun t => Set.mem_iUnion.2 ⟨0, t, rfl⟩
  obtain ⟨K₁, hiso, hout, hheight, hstr⟩ := exists_isotopic_straight hbox
  have hfun : (fun u => K₁ 0 u 2) = fun u => K 0 u 2 := funext hheight
  have hc := htr.chain
  have hout₁ : ∀ t, K 0 t ∉ braidBox (2 * k + 1) →
      K₁ 0 t 1 = 0 ∧ K₁ 0 t ∉ braidBox (2 * k + 1) := by
    intro t ht
    rw [hout t ht]
    exact ⟨hplane _ (hmem t) ht, ht⟩
  refine ⟨K₁, a, b, hiso, ⟨hpure, fun j hj => hc.lt j (by omega), fun j hj => hc.gap j (by omega),
    htr.last, fun j hj t ht => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj he t ht => ?_,
    fun j hj he t ht => ?_, fun j hj t ht => hout₁ t (hc.out j (by omega) t ht),
    fun t ht => hout₁ t (htr.out_last t ht)⟩⟩
  · rw [hheight t]
    exact hstr t _ (hc.on j hj (by omega) t ht)
  · rw [hheight]
    exact hc.start j (by omega)
  · rw [hheight]
    exact hc.stop j (by omega)
  · rw [hfun]
    have hj' : j < 2 * k + 1 := by omega
    have hon := hc.on j hj' (by omega)
    have h1 := hc.start j (by omega)
    have h2 := hc.stop j (by omega)
    rw [if_pos he] at h1 h2
    have hlt := hc.lt j (by omega)
    have hle : derivWithin (fun u => K 0 u 2) (Icc (a j) (b j)) t ≤ 0 :=
      (strictAntiOn_height hlt (hc.lt_period j (by omega)) hon h1 h2).antitoneOn.derivWithin_nonpos
    rw [((Knot.OneBridge.contDiff_coord K 2).differentiable (by simp) t).derivWithin
      (uniqueDiffOn_Icc hlt t ht)] at hle
    exact lt_of_le_of_ne hle (deriv_height_ne_zero hlt hon ht)
  · rw [hfun]
    have hj' : j < 2 * k + 1 := by omega
    have hon := hc.on j hj' (by omega)
    have h1 := hc.start j (by omega)
    have h2 := hc.stop j (by omega)
    rw [if_neg he] at h1 h2
    have hlt := hc.lt j (by omega)
    have hle : 0 ≤ derivWithin (fun u => K 0 u 2) (Icc (a j) (b j)) t :=
      (strictMonoOn_height hlt (hc.lt_period j (by omega)) hon h1 h2).monotoneOn.derivWithin_nonneg
    rw [((Knot.OneBridge.contDiff_coord K 2).differentiable (by simp) t).derivWithin
      (uniqueDiffOn_Icc hlt t ht)] at hle
    exact lt_of_le_of_ne hle (Ne.symm (deriv_height_ne_zero hlt hon ht))

end ShortCircuitArc

end Braid
