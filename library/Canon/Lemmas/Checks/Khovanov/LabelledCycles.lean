/-
Which labelled smoothings are cycles of the Khovanov complex.
-/
import Canon.Khovanov.QuantumGrading
import Canon.Khovanov.ShiftedCycles
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.Odd.EvenEdge

/-!
# Labelled smoothings that are cycles

A labelled smoothing of a link diagram is a cycle of the Khovanov complex exactly when at every
crossing with the 0-smoothing the change to the 1-smoothing merges two different circles that are
both labelled `x`.

## Main results

* `Checks.LabelledCycles.exists_edgeIncidence_ne_zero_iff`: the edges of the cube that do not kill
  a labelled smoothing.
* `Checks.LabelledCycles.differential_single_eq_zero_iff`: the labelled smoothings that are cycles.
* `Checks.LabelledCycles.single_mem_shiftedCycles_iff`: the labelled smoothings that have a class in
  the homology of one bidegree.
-/

namespace Checks.LabelledCycles

open Diagram KhovanovB KhovanovOdd Function

variable {D : PD}

/-- The edge of the cube at a crossing with the 0-smoothing does not kill a labelled smoothing,
unless it merges two circles labelled `x`. -/
theorem exists_edgeIncidence_ne_zero_iff (x : EnhancedState D) {c : D.Crossing}
    (hc : x.state c = false) :
    (∃ y, edgeIncidence mulCoeff comulCoeff D c x y ≠ 0) ↔
      ¬ (D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
        x.label (D.dartCircle x.state (c, 0)) = true ∧
        x.label (D.dartCircle x.state (c, 2)) = true) := by
  classical
  obtain ⟨s, l⟩ := x
  dsimp only at hc ⊢
  by_cases hne : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · refine iff_of_true ?_ fun h => h.1 hne
    obtain ⟨hne', g, hg, -, hpq, hgp⟩ := exists_circleMap_split D.isPlanar hc hne
    refine ⟨⟨update s c true, fun z => if z = D.dartCircle (update s c true) (c, 0) then true else
      if z = D.dartCircle (update s c true) (c, 2) then l (D.dartCircle s (c, 0)) else l (g z)⟩, ?_⟩
    have h0 : g (D.dartCircle (update s c true) (c, 0)) = D.dartCircle s (c, 0) :=
      hg (D.edgeOf (c, 0))
    rw [edgeIncidence_of_split _ _ hc hne hne' hg hgp, if_pos fun z h0 h2 => by
      rw [if_neg h0, if_neg h2], if_pos rfl, if_neg hne'.symm, if_pos rfl, h0]
    cases l (D.dartCircle s (c, 0)) <;> decide
  · obtain ⟨heq, f, hf, hsurj, hpq, hfp⟩ := exists_circleMap_merge D.isPlanar hc hne
    constructor
    · rintro ⟨⟨t, l'⟩, h⟩ ⟨-, h0, h2⟩
      obtain rfl : t = update s c true := (edgeIncidence_ne_zero h).2
      rw [edgeIncidence_of_merge _ _ hc hne heq hf, h0, h2] at h
      have hmul : ∀ b, mulCoeff true true b = 0 := by decide
      exact h (by rw [hmul, ite_self])
    · intro h
      choose r hr using hsurj
      refine ⟨⟨update s c true, fun z => if z = f (D.dartCircle s (c, 0)) then
        l (D.dartCircle s (c, 0)) || l (D.dartCircle s (c, 2)) else l (r z)⟩, ?_⟩
      rw [edgeIncidence_of_merge _ _ hc hne heq hf, if_pos fun z h0 h2 => ?_, if_pos rfl]
      · revert h
        have hmul : ∀ a b, ¬ (a = true ∧ b = true) → mulCoeff a b (a || b) ≠ 0 := by decide
        exact fun h => hmul _ _ fun h' => h ⟨hne, h'⟩
      · rw [if_neg fun e => ?_]
        · rcases hfp _ _ (hr (f z)) with e | ⟨-, e | e⟩
          exacts [congrArg l e, absurd e h0, absurd e h2]
        · rcases hfp _ _ e with e | ⟨e | e, -⟩
          exacts [h0 e, h0 e, h2 e]

/-- The non-zero entries of the edges of the cube are one. -/
theorem edgeIncidence_eq_one {c : D.Crossing} {x y : EnhancedState D}
    (h : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0) :
    edgeIncidence mulCoeff comulCoeff D c x y = 1 := by
  have hmul : ∀ a b e, mulCoeff a b e ≠ 0 → mulCoeff a b e = 1 := by decide
  have hcomul : ∀ a b e, comulCoeff a b e ≠ 0 → comulCoeff a b e = 1 := by decide
  unfold edgeIncidence at h ⊢
  split_ifs at h ⊢
  exacts [hmul _ _ _ h, hcomul _ _ _ h, absurd rfl h, absurd rfl h]

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- **A labelled smoothing is a cycle of the Khovanov complex exactly when every change of a
0-smoothing to the 1-smoothing merges two different circles that are both labelled `x`.** -/
theorem differential_single_eq_zero_iff (x : EnhancedState D) :
    differential R D (Pi.single x 1) = 0 ↔ ∀ c, x.state c = false →
      D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
        x.label (D.dartCircle x.state (c, 0)) = true ∧
        x.label (D.dartCircle x.state (c, 2)) = true := by
  have hentry : ∀ y, differential R D (Pi.single x 1) y = (incidence D x y : R) := fun y => by
    rw [differential_apply, Finset.sum_eq_single x, Pi.single_eq_same, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · exact fun h => absurd (Finset.mem_univ x) h
  constructor
  · intro h c hc
    by_contra hn
    obtain ⟨y, hy⟩ := (exists_edgeIncidence_ne_zero_iff x hc).2 hn
    have h0 := congrFun h y
    have hyc : y.state c = true := by rw [(edgeIncidence_ne_zero hy).2, update_self]
    rw [hentry, incidence_eq_edgeSign_mul c x y hc hyc, edgeIncidence_eq_one hy, mul_one] at h0
    rcases edgeSign_eq_one_or x.state c with h1 | h1 <;> simp [h1] at h0
  · refine fun h => funext fun y => ?_
    have h0 : ∀ c, edgeIncidence mulCoeff comulCoeff D c x y = 0 := fun c => by
      by_contra hy
      have hc := (edgeIncidence_ne_zero hy).1
      exact (exists_edgeIncidence_ne_zero_iff x hc).1 ⟨y, hy⟩ (h c hc)
    simp only [hentry, incidence, cubeIncidence, h0, mul_zero, Finset.sum_const_zero, Int.cast_zero,
      Pi.zero_apply]

/-- A labelled smoothing has a class in the Khovanov homology of an oriented diagram in the bidegree
`(i, j)` exactly when this is its bidegree and it is a cycle. -/
theorem single_mem_shiftedCycles_iff (o : D.Orientation) (x : EnhancedState D) (i j : ℤ) :
    Pi.single x 1 ∈ shiftedCycles R D o i j ↔
      (x.homologicalDegree o = i ∧ x.quantumDegree o = j) ∧ ∀ c, x.state c = false →
        D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          x.label (D.dartCircle x.state (c, 0)) = true ∧
          x.label (D.dartCircle x.state (c, 2)) = true := by
  rw [shiftedCycles, Submodule.mem_inf, LinearMap.mem_ker, differential_single_eq_zero_iff,
    and_comm]
  refine and_congr_left' ?_
  have hdeg : (x.homologicalDegree o = i ∧ x.quantumDegree o = j) ↔
      x.height = i + (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card ∧
      x.qDegree = j - (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card := by
    simp only [EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height]
    omega
  rw [hdeg]
  refine ⟨fun h => h x (by rw [Pi.single_eq_same]; exact one_ne_zero), fun h y hy => ?_⟩
  obtain rfl : y = x := by_contra fun hyx => hy (Pi.single_eq_of_ne hyx _)
  exact h

end Checks.LabelledCycles
