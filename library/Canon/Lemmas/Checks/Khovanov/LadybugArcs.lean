/-
Ladybug configurations by the order of the ends of the surgery arcs along the circle.
-/
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Khovanov.Ladybug
import Canon.Lemmas.Khovanov.LadybugFace

/-!
# Ladybug configurations and alternating ends

Lipshitz and Sarkar call two surgery arcs a ladybug configuration when their ends lie on a single
circle and alternate around it.  The library tests the alternation by a surgery along one of the
arcs.  This file follows the circle itself and shows that the two conditions are the same.

## Main definitions

* `Checks.Ladybug.nextExit`: the step from one crossing to the next along a circle of a state.
* `Checks.Ladybug.EndsAlternate`: a circle passes the ends of two surgery arcs alternately.

## Main results

* `Checks.Ladybug.isLadybug_iff`: the definition of Lipshitz and Sarkar.
-/

open Diagram Function KhovanovB

namespace Checks.Ladybug

variable {D : PD}

/-- One step along a circle of the smoothing of `s`: from the dart `d`, at which the circle leaves
a crossing, along the arc to the next crossing and through the smoothing there, to the dart at
which the circle leaves that crossing.  On the way it passes one end of the surgery arc at that
crossing. -/
def nextExit (D : PD) (s : D.State) (d : D.Dart) : D.Dart :=
  D.smooth s (D.edge d)

/-- The ends of the surgery arcs at the crossings `a` and `b` alternate around a circle of the
smoothing of `s`: in one turn along the circle that starts at an end of the arc at `a` one passes
an end of the arc at `b`, then the other end of the arc at `a`, then the other end of the arc at
`b`. -/
def EndsAlternate (D : PD) (s : D.State) (a b : D.Crossing) : Prop :=
  ∃ d : D.Dart, d.1 = a ∧ ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧
    k < minimalPeriod (nextExit D s) d ∧ ((nextExit D s)^[i] d).1 = b ∧
      ((nextExit D s)^[j] d).1 = a ∧ ((nextExit D s)^[k] d).1 = b

/-- Two darts of one colour at a crossing are equal or opposite. -/
theorem eq_or_eq_add_two {χ : D.Dart → Bool} (h : ∀ c i, χ (c, i + 1) = !χ (c, i))
    {c : D.Crossing} {i j : ZMod 4} (hij : χ (c, i) = χ (c, j)) : j = i ∨ j = i + 2 := by
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 2 + 1 := by decide
  have h2 : χ (c, i + 2) = χ (c, i) := by
    rw [show i + 2 = i + 1 + 1 by ring, h, h, Bool.not_not]
  rcases key i j with e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · rw [e, h] at hij
    simp at hij
  · rw [e, h, h2] at hij
    simp at hij

/-- Along a circle the colour of the darts at which it leaves the crossings does not change. -/
theorem colour_iterate {χ : D.Dart → Bool} (h₁ : ∀ d, χ (D.edge d) = !χ d) {s : D.State}
    (h₂ : ∀ d, χ (D.smooth s d) = !χ d) (n : ℕ) (d : D.Dart) :
    χ ((nextExit D s)^[n] d) = χ d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', nextExit, h₂, h₁, Bool.not_not, ih]

/-- A dart of one circle and one colour with `d` is reached from `d` in less than one turn. -/
theorem exists_iterate_eq {χ : D.Dart → Bool} (h₁ : ∀ d, χ (D.edge d) = !χ d) {s : D.State}
    (h₂ : ∀ d, χ (D.smooth s d) = !χ d) {d d' : D.Dart} (hc : D.dartCircle s d = D.dartCircle s d')
    (hχ : χ d = χ d') : ∃ n < minimalPeriod (nextExit D s) d, (nextExit D s)^[n] d = d' := by
  have hπ : ⇑(D.smoothPerm s * D.edgePerm) = nextExit D s := rfl
  have hsame : (D.smoothPerm s * D.edgePerm).SameCycle d d' := by
    rcases (D.dartCircle_eq_iff s d d').1 hc with h | h
    · exact h
    · have h' := InvolutionPair.colour_eq_of_sameCycle (χ := χ) h₁ h₂ h
      rw [hχ, show χ (D.edgePerm d') = !χ d' from h₁ d'] at h'
      simp at h'
  obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow, hπ] at hn
  have hp : 0 < minimalPeriod (nextExit D s) d := by
    rw [← hπ]
    exact minimalPeriod_pos_of_mem_periodicPts
      ((D.smoothPerm s * D.edgePerm).injective.mem_periodicPts d)
  exact ⟨n % _, Nat.mod_lt _ hp, by rw [iterate_mod_minimalPeriod_eq, hn]⟩

/-- The surgery along the arc at `a` does not cut a circle between two visits of `a`: a dart that
the circle reaches from `d` without passing `a` stays on the circle of `d`. -/
theorem dartCircle_update_iterate {s : D.State} {a : D.Crossing} {d : D.Dart} {m n : ℕ}
    (hmn : m ≤ n) (h : ∀ l, m < l → l ≤ n → ((nextExit D s)^[l] d).1 ≠ a) :
    D.dartCircle (update s a true) ((nextExit D s)^[n] d) =
      D.dartCircle (update s a true) ((nextExit D s)^[m] d) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih fun l hl hl' => h l hl (hl'.trans n.le_succ), iterate_succ_apply', nextExit]
    set x := D.edge ((nextExit D s)^[n] d) with hx
    have hxa : x.1 ≠ a := by
      have h' := h (n + 1) (by omega) le_rfl
      rw [iterate_succ_apply', nextExit] at h'
      exact fun e => h' (by rw [← e]; exact D.smooth_fst s x)
    have hs : D.smooth s x = D.smooth (update s a true) x := by
      unfold PD.smooth
      rw [update_of_ne hxa]
    rw [hs, D.dartCircle_smooth, hx, D.dartCircle_edge]

/-- **Ladybug configurations by the page.**  Two crossings with the `0`-smoothing form a ladybug
configuration exactly when the ends of their surgery arcs lie on a single circle and alternate
around it. -/
theorem isLadybug_iff {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false)
    (hb : s b = false) :
    IsLadybug D s a b ↔
      (∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j)) ∧ EndsAlternate D s a b := by
  obtain ⟨χ, hχ⟩ : ∃ χ, D.IsCheckerboardColouring χ := D.isPlanar.exists_checkerboard
  have h₁ := hχ.2
  have h₂ := hχ.apply_smooth
  have h₃ := hχ.apply_add_one
  have hopp c i : χ (c, i + 2) = χ (c, i) := hχ.apply_opp (c, i)
  have hinj : ∀ {d : D.Dart} {m n : ℕ}, m < minimalPeriod (nextExit D s) d →
      n < minimalPeriod (nextExit D s) d → (nextExit D s)^[m] d = (nextExit D s)^[n] d → m = n :=
    fun hm hn h => iterate_injOn_Iio_minimalPeriod hm hn h
  -- a turn that starts at `a` meets `a` once more
  have hvisit : ∀ {i : ZMod 4} {j l : ℕ}, (nextExit D s)^[j] (a, i) = (a, i + 2) →
      j < minimalPeriod (nextExit D s) (a, i) → 0 < l → l < minimalPeriod (nextExit D s) (a, i) →
      l ≠ j → ((nextExit D s)^[l] (a, i)).1 ≠ a := by
    intro i j l hj hjp hl hlp hlj hla
    have hc := colour_iterate h₁ (h₂ s) l (a, i)
    rcases hx : (nextExit D s)^[l] (a, i) with ⟨c, i'⟩
    rw [hx] at hla hc
    obtain rfl : c = a := hla
    rcases eq_or_eq_add_two h₃ hc.symm with e | e
    · exact hl.ne' (hinj hlp (hl.trans hlp) (by rw [hx, e, iterate_zero_apply]))
    · exact hlj (hinj hlp hjp (by rw [hx, hj, e]))
  constructor
  · rintro ⟨-, -, -, hZ, hne⟩
    refine ⟨hZ, (a, 0), rfl, ?_⟩
    obtain ⟨e, he⟩ : ∃ e : ZMod 4, χ (a, 0) = χ (b, e) := by
      by_cases h : χ (a, 0) = χ (b, 0)
      · exact ⟨0, h⟩
      · exact ⟨0 + 1, by rw [h₃]; revert h; cases χ (a, 0) <;> cases χ (b, 0) <;> simp⟩
    obtain ⟨j, hjp, hj⟩ := exists_iterate_eq h₁ (h₂ s) ((hZ 0 0).trans (hZ (0 + 2) 0).symm)
      (hopp a 0).symm
    obtain ⟨m, hmp, hm⟩ := exists_iterate_eq h₁ (h₂ s) (hZ 0 e) he
    obtain ⟨n, hnp, hn⟩ := exists_iterate_eq h₁ (h₂ s) (hZ 0 (e + 2)) (he.trans (hopp b e).symm)
    have hne' := LadybugFace.dartCircle_ne_opp hne e
    -- an end of the arc at `b` before the second visit of `a`, and one after it
    have hlt : ∀ {l : ℕ} {f : ZMod 4}, (nextExit D s)^[l] (a, 0) = (b, f) → l < j →
        D.dartCircle (update s a true) (b, f) = D.dartCircle (update s a true) (a, 0) :=
      fun hl hlj => hl ▸ dartCircle_update_iterate (Nat.zero_le _) fun r hr hrl =>
        hvisit hj hjp hr ((hrl.trans_lt hlj).trans hjp) (hrl.trans_lt hlj).ne
    have hgt : ∀ {l : ℕ} {f : ZMod 4}, (nextExit D s)^[l] (a, 0) = (b, f) →
        l < minimalPeriod (nextExit D s) (a, 0) → j < l →
        D.dartCircle (update s a true) (b, f) = D.dartCircle (update s a true) (a, 0 + 2) :=
      fun hl hlp hjl => hl ▸ hj ▸ dartCircle_update_iterate hjl.le fun r hr hrl =>
        hvisit hj hjp (j.zero_le.trans_lt hr) (hrl.trans_lt hlp) hr.ne'
    have hpos : ∀ {l : ℕ} {f : ZMod 4}, (nextExit D s)^[l] (a, 0) = (b, f) → 0 < l ∧ l ≠ j := by
      refine fun {l f} hl => ⟨Nat.pos_of_ne_zero ?_, ?_⟩
      · rintro rfl
        exact hab (congrArg Prod.fst hl)
      · rintro rfl
        exact hab (congrArg Prod.fst (hj.symm.trans hl))
    rcases (hpos hm).2.lt_or_gt with hmj | hmj <;> rcases (hpos hn).2.lt_or_gt with hnj | hnj
    · exact absurd ((hlt hm hmj).trans (hlt hn hnj).symm) hne'
    · exact ⟨m, j, n, (hpos hm).1, hmj, hnj, hnp, by rw [hm], by rw [hj], by rw [hn]⟩
    · exact ⟨n, j, m, (hpos hn).1, hnj, hmj, hmp, by rw [hn], by rw [hj], by rw [hm]⟩
    · exact absurd ((hgt hm hmp hmj).trans (hgt hn hnp hnj).symm) hne'
  · rintro ⟨hZ, ⟨c, e⟩, hc, i, j, k, hi, hij, hjk, hk, hib, hja, hkb⟩
    obtain rfl : c = a := hc
    refine ⟨hab, ha, hb, hZ, fun heq => ?_⟩
    -- the second visit of the first crossing is at the opposite dart
    have hj : (nextExit D s)^[j] (c, e) = (c, e + 2) := by
      have hcol := colour_iterate h₁ (h₂ s) j (c, e)
      rcases hx : (nextExit D s)^[j] (c, e) with ⟨c', e'⟩
      rw [hx] at hja hcol
      obtain rfl : c' = c := hja
      rcases eq_or_eq_add_two h₃ hcol.symm with h | h
      · exact absurd (hinj (hjk.trans hk) ((hi.trans (hij.trans hjk)).trans hk)
          (by rw [hx, h, iterate_zero_apply])) (hi.trans hij).ne'
      · rw [h]
    have hjp := hjk.trans hk
    have h1 := dartCircle_update_iterate (s := s) (a := c) (d := (c, e)) i.zero_le fun r hr hri =>
      hvisit hj hjp hr ((hri.trans_lt hij).trans hjp) (hri.trans_lt hij).ne
    have h2 := dartCircle_update_iterate (s := s) (a := c) (d := (c, e)) hjk.le fun r hr hrk =>
      hvisit hj hjp (j.zero_le.trans_lt hr) (hrk.trans_lt hk) hr.ne'
    have hall : ∀ f : ZMod 4, D.dartCircle (update s c true) (b, f) =
        D.dartCircle (update s c true) (b, 0) := fun f =>
      (LadybugFace.dartCircle_eq_or _ b f).elim id fun h => h.trans heq.symm
    have hon : ∀ x : D.Dart, x.1 = b → D.dartCircle (update s c true) x =
        D.dartCircle (update s c true) (b, 0) := by
      rintro ⟨_, f⟩ rfl
      exact hall f
    refine LadybugFace.dartCircle_ne_opp (LadybugFace.split_fst D.isPlanar ha hZ) e ?_
    rw [← hj, ← h2, hon _ hkb, ← hon _ hib, h1, iterate_zero_apply]

end Checks.Ladybug
