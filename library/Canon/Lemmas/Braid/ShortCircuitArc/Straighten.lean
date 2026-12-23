import Canon.Lemmas.Braid.BoxWord
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Straightening the ends of the strands in the box

Let a knot meet the box of the braids exactly in the geometric braid of a word. The letters of
the word can be pushed into the middle half of the box by a change of the depth: the knot is
isotopic, by an isotopy that does not move it outside the box, to a knot that runs through the
box along the *straightened* strands `spoint w k`, which are vertical segments over their slots
down to a quarter of the depth and from three quarters of the depth on.

## Main definitions

* `Braid.ShortCircuitArc.flatDepth`: the change of depth, constant near the top and near the
  bottom.
* `Braid.ShortCircuitArc.spoint w k s`: the point of the straightened strand `k` at the fraction
  `s` of the depth.

## Main statements

* `Braid.ShortCircuitArc.spoint_of_le`, `Braid.ShortCircuitArc.spoint_of_ge`: the ends of the
  straightened strands are vertical segments.
* `Braid.ShortCircuitArc.exists_isotopic_straight`: a knot with a geometric braid in the box is
  isotopic to the knot with the straightened braid in the box.
-/

open scoped Manifold ContDiff
open Set MonotoneInterpolation

noncomputable section

namespace Braid

namespace ShortCircuitArc

open Traversal BoxFamily

variable {n : ℕ}

/-- The change of depth that pushes the letters of a word into the middle half of the box: it is
`0` down to a quarter of the depth and `1` from three quarters of the depth on. -/
def flatDepth (s : ℝ) : ℝ := switch (1 / 4) (3 / 4) s

/-- The point of the straightened strand `k` of the word `w` at the fraction `s` of the depth:
the strand of the geometric braid run through with the change of depth `flatDepth`, at the
height `1 - s`. -/
def spoint (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(strand w k (w.length * flatDepth s)).re, (strand w k (w.length * flatDepth s)).im, 1 - s]

/-- Down to a quarter of the depth a straightened strand is the vertical segment over its
starting place. -/
theorem spoint_of_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ} (hs : s ≤ 1 / 4) :
    spoint w k s = !₂[(k.val : ℝ), 0, 1 - s] := by
  rw [spoint, flatDepth, switch_of_le (by norm_num) hs, mul_zero, strand_zero]
  simp

/-- From three quarters of the depth on a straightened strand is the vertical segment over the
place where the strand ends. -/
theorem spoint_of_ge (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ} (hs : 3 / 4 ≤ s) :
    spoint w k s = !₂[((strandPerm w k).val : ℝ), 0, 1 - s] := by
  rw [spoint, flatDepth, switch_of_ge (by norm_num) hs, mul_one, strand_length]
  simp

/-- The family of braids that pushes the letters of a word into the middle half of the box. -/
def flatFamily (w : List (Fin (n - 1) × Bool)) (u : ℝ) (k : Fin n) (s : ℝ) : ℂ :=
  strand w k (w.length *
    ((1 - Real.smoothTransition u) * s + Real.smoothTransition u * flatDepth s))

/-- The family starts at the geometric braid. -/
theorem flatFamily_zero (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    flatFamily w 0 k s = strand w k (w.length * s) := by
  simp [flatFamily, Real.smoothTransition.zero]

/-- The family ends at the straightened braid. -/
theorem flatFamily_one (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    flatFamily w 1 k s = strand w k (w.length * flatDepth s) := by
  simp [flatFamily, Real.smoothTransition.one]

/-- The family can be put in the place of the geometric braid in the box. -/
theorem isBraidFamily_flatFamily (w : List (Fin (n - 1) × Bool)) :
    IsBraidFamily w univ (flatFamily w) where
  smooth k := (contDiff_strand w k).comp (contDiff_const.mul
    (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((contDiff_switch _ _).comp contDiff_snd))))
  top u k s hs := by
    have h0 := Real.smoothTransition.le_one u
    have hL : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    rw [flatFamily, flatDepth, switch_of_le (by norm_num) (by linarith), mul_zero, add_zero,
      strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos hL
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hs)),
      strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos hL hs)]
  bot u k s hs := by
    have h0 := Real.smoothTransition.le_one u
    have h1 := Real.smoothTransition.nonneg u
    have hL : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    rw [flatFamily, flatDepth, switch_of_ge (by norm_num) (by linarith), mul_one,
      strand_of_length_le w k (le_mul_of_one_le_right hL (by nlinarith)),
      strand_of_length_le w k (le_mul_of_one_le_right hL hs)]
  re_mem _ _ k _ := strand_re_mem w k _
  abs_im_le _ _ k _ := (strand_abs_im_le w k _).trans (by norm_num)

/-- **Straightening the ends of the strands.** A knot that meets the box of the braids exactly
in the geometric braid of a word is isotopic to a knot that is at the same point wherever the
first knot is outside the box, has the same height at every parameter, and is on the straightened
strand `k` wherever the first knot is on the strand `k`. -/
theorem exists_isotopic_straight {w : List (Fin (n - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hbox : K.carrier ∩ braidBox n = geometricBraid w) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ (∀ t, K 0 t ∉ braidBox n → K' 0 t = K 0 t) ∧
        (∀ t, K' 0 t 2 = K 0 t 2) ∧
        ∀ (t : ℝ) (k : Fin n), K 0 t = point w k (1 - K 0 t 2) →
          K' 0 t = spoint w k (1 - K 0 t 2) := by
  have hΓ := isBraidFamily_flatFamily w
  have hemb : ∀ u : ℝ, Vassiliev.IsEmbCurve (curve K w (flatFamily w) u) := fun u =>
    isEmbCurve_curve hbox hΓ (mem_univ u) fun _ => strand_injective w _
  have h0 : curve K w (flatFamily w) 0 = K 0 := by
    rw [← wordCurve_self K w]
    exact curve_congr fun k s => flatFamily_zero w k s
  refine ⟨(hemb 1).link, ?_, fun t ht => curve_of_notMem hΓ 1 ht,
    fun t => curve_apply_two K w (flatFamily w) 1 t, fun t k hk => ?_⟩
  · refine Knot.Link.isotopic_of_curveFamily _ _ (fun u _ => curve K w (flatFamily w) u)
      (fun _ => contDiff_curve hbox hΓ) (fun u _ _ => (hemb u).periodic)
      (fun u _ _ => (hemb u).2.1)
      (fun u _ _ _ s t hst => ⟨Subsingleton.elim _ _, ((hemb u).2.2 s t).1 hst⟩)
      (fun i t => ?_) fun _ _ => rfl
    rw [h0, Subsingleton.elim i 0]
  · show curve K w (flatFamily w) 1 t = spoint w k (1 - K 0 t 2)
    rw [curve_of_eq_point (flatFamily w) 1 hk, flatFamily_one, spoint, sub_sub_cancel]

end ShortCircuitArc

end Braid
