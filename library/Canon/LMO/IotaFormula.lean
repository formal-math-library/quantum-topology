import Canon.LMO.Tree
import Canon.Jacobi.Contract
import Canon.ChordDiagram.Space
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The formula of Le, Murakami and Ohtsuki for the map from chord diagrams to trivalent graphs

The map `ι_n` removes the circles of a chord diagram: each circle with `m` feet of chords on it is
replaced by the element `T_m^n`, whose `m` legs are joined to the chords at these feet. This file
holds the formula on the chord diagrams themselves, before the four-term relations; the map that
it induces on their classes is `LMO.iota`, in `Canon.LMO.Iota`.

A chord both of whose feet are joined by an edge of some `T_2` closes up to a circle without
vertices, which is not a trivalent graph: it is recorded as a factor `δ`, a parameter of the
formula.

## Main definitions

* `LMO.partner f p`: the other place with the same letter as the place `p`.
* `LMO.iota.forestCircles R n ms`: the elements `T_m^n` for circles with `ms` feet.
* `LMO.iota.code R δ n w`: the value of the formula computed from a Gauss code `w`.
* `LMO.iota.value R δ n D`: the mean of these values over the codes of a chord diagram `D`.
* `LMO.iota.free R δ n k`: the formula as a linear map on the combinations of chord diagrams.
-/

noncomputable section

namespace LMO

open Jacobi

/-- The other place that carries the same letter as the place `p`, when there is exactly one such
place; otherwise `p` itself. For the letters of a Gauss code this exchanges the two feet of every
chord. -/
def partner {N : ℕ} (f : Fin N → ℕ) (p : Fin N) : Fin N :=
  match (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) with
  | [q] => q
  | _ => p

theorem partner_eq_of_filter {N : ℕ} (f : Fin N → ℕ) (p q : Fin N)
    (h : (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) = [q]) : partner f p = q := by
  unfold partner
  rw [h]

theorem partner_partner {N : ℕ} (f : Fin N → ℕ) (p : Fin N) : partner f (partner f p) = p := by
  rcases hF : (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) with _ | ⟨q, _ | ⟨q', t⟩⟩
  · have hp : partner f p = p := by unfold partner; rw [hF]
    rw [hp, hp]
  · have hp : partner f p = q := partner_eq_of_filter f p q hF
    rw [hp]
    have hq : q ∈ (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) := by rw [hF]; simp
    rw [List.mem_filter, decide_eq_true_eq] at hq
    have hqp : q ≠ p := hq.2.1
    have hfq : f q = f p := hq.2.2
    apply partner_eq_of_filter
    have hnd : ((List.finRange N).filter (fun r => r ≠ q ∧ f r = f q)).Nodup :=
      (List.nodup_finRange N).filter _
    have hall : ∀ r ∈ (List.finRange N).filter (fun r => r ≠ q ∧ f r = f q), r = p := by
      intro r hr
      rw [List.mem_filter, decide_eq_true_eq] at hr
      have hrq : r ≠ q := hr.2.1
      have hfr : f r = f q := hr.2.2
      by_contra hrp
      have : r ∈ (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange r, by simp [hrp, hfr, hfq]⟩
      rw [hF] at this
      exact hrq (by simpa using this)
    have hmem : p ∈ (List.finRange N).filter (fun r => r ≠ q ∧ f r = f q) := by
      rw [List.mem_filter]
      exact ⟨List.mem_finRange p, by simp [hfq, Ne.symm hqp]⟩
    rcases hG : (List.finRange N).filter (fun r => r ≠ q ∧ f r = f q) with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rw [hG] at hmem; simp at hmem
    · rw [hG] at hall
      rw [hall a (by simp)]
    · rw [hG] at hall hnd
      have ha := hall a (by simp)
      have hb := hall b (by simp)
      rw [ha, hb] at hnd
      simp at hnd
  · have hp : partner f p = p := by unfold partner; rw [hF]
    rw [hp, hp]

/-- The letters of a list of words, read one word after the other: the places of the first word
come first. -/
def letters : (ws : List (List ℕ)) → Fin ((ws.map List.length).sum) → ℕ
  | [], p => p.elim0
  | w :: ws, p => Sum.elim (fun i : Fin w.length => w.get i) (letters ws) (finSumFinEquiv.symm p)

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The elements `T_m^n` for a list `ms` of numbers of points, side by side: the disjoint union of
the elements `T_m^n` on the successive stretches of `m` points, for `m` in `ms`, of the points
`0, …, ms.sum - 1`. -/
def iota.forestCircles (n : ℕ) : (ms : List ℕ) → Space R (Fin ms.sum)
  | [] => (Diagram.nil (Fin 0) (Fin 0)).cls R
  | m :: ms =>
    Space.relabelLegs R finSumFinEquiv
      (Space.union R (forest R n (Fin m)) (iota.forestCircles n ms))

/-- The value of the map `ι_n` computed from a family `w` of `k` words: each word of length `m`
is replaced by the element `T_m^n` on its places, and the two places of every letter are glued
together; every circle without vertices that arises counts `δ`. The value is zero unless every
letter occurs exactly twice. -/
def iota.code (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) : Space R Empty :=
  if h : ∀ p, partner (letters (List.ofFn w)) p ≠ p then
    haveI : IsEmpty {p // partner (letters (List.ofFn w)) p = p} := ⟨fun p => h p.1 p.2⟩
    Space.relabelLegs R (Equiv.equivEmpty _)
      (Space.contract R δ (partner (letters (List.ofFn w))) (partner_partner _)
        (iota.forestCircles R n ((List.ofFn w).map List.length)))
  else 0

/-- The value of the formula for `ι_n` on a chord diagram on `k` circles: the mean of the values
computed from the standard codes of the diagram, that is over the starting points on the
circles. -/
def iota.value (δ : R) (n : ℕ) {k : ℕ} (D : ChordDiagram.OnCircles k) : Space R Empty :=
  algebraMap ℚ R (1 / D.1.card) • ∑ w ∈ D.1, iota.code R δ n w

/-- The formula for `ι_n` on the combinations of chord diagrams on `k` circles: the linear map
that sends every chord diagram to its value. -/
def iota.free (δ : R) (n k : ℕ) : (ChordDiagram.OnCircles k →₀ R) →ₗ[R] Space R Empty :=
  Finsupp.lift (Space R Empty) R (ChordDiagram.OnCircles k) (iota.value R δ n)

end LMO

end
