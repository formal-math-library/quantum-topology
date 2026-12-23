/-
Surgery along the closure of the mirror word gives the manifold with the opposite orientation.
-/
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Knot.SphereReflection

/-!
# Surgery along the closure of the mirror word

The mirror word of a braid word replaces every letter by its inverse.  Its closed braid is the
mirror image of the closed braid of the word, under the reflection `(x, y, z) ↦ (x, y, -z)` of
`ℝ³`, which is the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere; the strands
have the same permutation, so the closures have the same components, and every entry of the
linking matrix changes its sign.  The reflection reverses the orientation of the sphere.

So, if the oriented manifold `(M, o)` is obtained from the 3-sphere by surgery along the closure
of a word with its blackboard framing, then `M` with the opposite orientation is obtained by
surgery along the closure of the mirror word.

## Main results

* `Braid.IsClosedBraidFrom.mirror`: the mirror image of the closed braid of a word is the closed
  braid of the mirror word.
* `ReshetikhinTuraev.linkingMatrix_map_not`: the linking matrix of the mirror word is the
  opposite of the linking matrix of the word.
* `Braid.IsClosureSurgery.mirror`: surgery along the closure of the mirror word.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace ReshetikhinTuraev

open Equiv

variable {n : ℕ}

/-- Replacing every letter of a word by its inverse changes the sign of the signed number of
crossings between two strands. -/
theorem crossingAux_map_not (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) (a b : Fin n) :
    crossingAux (w.map fun l => (l.1, !l.2)) p a b = -crossingAux w p a b := by
  induction w generalizing p with
  | nil => simp [crossingAux]
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    simp only [List.map_cons, crossingAux, ih, neg_add]
    congr 1
    cases e <;> split_ifs <;> simp_all

/-- Replacing every letter of a word by its inverse does not change the components of the
closure. -/
theorem Component.mk_map_not_eq_iff (w : List (Fin (n - 1) × Bool)) (a b : Fin n) :
    Component.mk (w.map fun l => (l.1, !l.2)) a = Component.mk (w.map fun l => (l.1, !l.2)) b ↔
      Component.mk w a = Component.mk w b := by
  rw [Component.mk_eq_mk_iff, Component.mk_eq_mk_iff, Braid.ClosedBraid.strandPerm_map_not]

/-- The linking matrix of the closure of the mirror word, in which every letter is replaced by
its inverse, is the opposite of the linking matrix of the closure of the word. -/
theorem linkingMatrix_map_not (w : List (Fin (n - 1) × Bool)) (a b : Fin n) :
    linkingMatrix (w.map fun l => (l.1, !l.2)) (Component.mk _ a) (Component.mk _ b) =
      -linkingMatrix w (Component.mk w a) (Component.mk w b) := by
  have hsum : (∑ x, ∑ y, if Component.mk (w.map fun l => (l.1, !l.2)) x = Component.mk _ a ∧
        Component.mk (w.map fun l => (l.1, !l.2)) y = Component.mk _ b then
        crossing (w.map fun l => (l.1, !l.2)) x y else 0) =
      -∑ x, ∑ y, if Component.mk w x = Component.mk w a ∧ Component.mk w y = Component.mk w b
        then crossing w x y else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : Component.mk w x = Component.mk w a ∧ Component.mk w y = Component.mk w b
    · rw [if_pos hc, if_pos ⟨(Component.mk_map_not_eq_iff w x a).2 hc.1,
        (Component.mk_map_not_eq_iff w y b).2 hc.2⟩]
      exact crossingAux_map_not w 1 x y
    · rw [if_neg hc, if_neg fun h => hc ⟨(Component.mk_map_not_eq_iff w x a).1 h.1,
        (Component.mk_map_not_eq_iff w y b).1 h.2⟩, neg_zero]
  unfold linkingMatrix
  rw [hsum]
  exact Int.neg_ediv_of_dvd (even_iff_two_dvd.1 (even_sum_crossing w _ _))

end ReshetikhinTuraev

namespace Braid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}

open ClosedBraid in
/-- The mirror image of the closed braid of a word, with the same base slots, is the closed braid
of the word in which every letter is replaced by its inverse. -/
theorem IsClosedBraidFrom.mirror {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) :
    IsClosedBraidFrom (w.map fun a => (a.1, !a.2)) f L.mirror := by
  obtain ⟨hf, hL⟩ := h
  refine ⟨?_, fun c t => ?_⟩
  · simpa only [strandPerm_map_not] using hf
  · rw [strandPerm_map_not, strandPos_map_not]
    show !₂[L c t 0, L c t 1, -(L c t 2)] = _
    rw [hL c t]
    ext j
    fin_cases j <;> simp [cyl]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Surgery along the closure of the mirror word.**  If the oriented manifold `(M, o)` is
obtained from the 3-sphere by surgery along the closure of the braid word `w` with its
blackboard framing, then `M` with the opposite orientation is obtained by surgery along the
closure of the mirror word, in which every letter is replaced by its inverse: the closure of the
mirror word is the mirror image of the closure of `w`, with the opposite framings. -/
theorem IsClosureSurgery.mirror (h : IsClosureSurgery w M o) :
    IsClosureSurgery (w.map fun a => (a.1, !a.2)) M (-o) := by
  obtain ⟨m, L, e, ⟨f, L₀, hcb, hiso, he, hfr⟩, hs⟩ := h
  refine ⟨m, ⟨L.toLink.mapDiffeo reflectDiffeomorph, fun i => -L.framing i⟩,
    fun c => ReshetikhinTuraev.Component.mk _ (f c),
    ⟨f, L₀.mirror, hcb.mirror, ?_, fun _ => rfl, fun c => ?_⟩,
    hs.mapDiffeo_of_reverses _ reflectDiffeomorph_reverses⟩
  · rw [mirror_toSphere_eq_mapDiffeo]
    exact hiso.mapDiffeo _
  · show -L.framing c = _
    rw [ReshetikhinTuraev.linkingMatrix_map_not, hfr c, he c]

end Braid
