/-
A box does not cross a wire: the scalar box above a straight wire and the one below it are not
planar isotopic.
-/
import Canon.Lemmas.Autonomous.BoxWeight
import Canon.Lemmas.Autonomous.ScalarWire
import Canon.Lemmas.Autonomous.Sweep.Soundness

/-!
# A box does not cross a wire

Over a signature in which the inputs of every morphism variable balance its outputs, the box of
a scalar above a straight wire and the same box below the wire are not planar isotopic
(`Autonomous.Diagram.not_planarIsotopic_scalarWire`), although the two diagrams have the same
domain, the same codomain and the same box.

The sweep of the diagram with the box above the wire is the box with the strand behind it, and
the sweep of the other one is the box with the strand before it.  Planar isotopic diagrams have
sweeps in the same class of words, and the signed number of strands before the boxes of a word
is the same for all words of a class (`Autonomous.WordCat.homBoxWeight`): it is `0` for the
first diagram and `1` for the second.
-/

namespace Autonomous

universe u

open WordCat

/-- The sign of a strand: `1` when its winding number is even and `-1` when it is odd. -/
def strandSign (S : Signature.{u}) (w : S.wordSig.Label) : ℤ := if Even w.2 then 1 else -1

/-- The signs of the strands are balanced weights for the word category of a signature in which
the wires of the domain of every morphism variable have the same sum of signs as the wires of its
codomain. -/
theorem isBalanced_strandSign (S : Signature.{u})
    (hS : ∀ f : S.Mor, weight (strandSign S) (S.dom f).wires =
      weight (strandSign S) (S.cod f).wires) :
    IsBalanced (strandSign S) := by
  refine ⟨fun x => ?_, hS⟩
  show (if Even x.2 then (1 : ℤ) else -1) + (if Even (x.2 + 1) then (1 : ℤ) else -1) = 0
  by_cases h : Even x.2
  · rw [if_pos h, if_neg (by simpa [Int.even_add_one] using h)]
    norm_num
  · rw [if_neg h, if_pos (Int.even_add_one.2 h)]
    norm_num

namespace Diagram

variable {S : Signature.{u}}

/-- Planar isotopic diagrams have sweeps with the same sum, over the boxes, of the weights of the
strands before the box. -/
theorem PlanarIsotopic.boxWeight_sweep_eq {wt : S.wordSig.Label → ℤ} (hw : IsBalanced wt)
    {D D' : Diagram S} (h : D.PlanarIsotopic D') :
    boxWeight wt D.sweep = boxWeight wt D'.sweep := by
  obtain ⟨p, p', e⟩ := h.eqv_sweep
  exact congrArg (homBoxWeight hw) e

/-- The sweep of one diagram drawn above another has the sum, over the boxes, of the weights of
the strands before the box of this word: the sweep of the upper diagram followed by the sweep of
the lower one with the outputs of the upper diagram before it. -/
theorem IsTensor.boxWeight_sweep_eq {wt : S.wordSig.Label → ℤ} (hw : IsBalanced wt)
    {F D E : Diagram S} (h : F.IsTensor D E) :
    boxWeight wt F.sweep = boxWeight wt (D.sweep.map (Slab.addRight E.dom)) +
      boxWeight wt (E.sweep.map (Slab.addLeft D.cod)) := by
  obtain ⟨p, p', e⟩ := h.eqv_sweep
  exact ((boxWeight_append wt _ _).symm.trans (congrArg (homBoxWeight hw) e)).symm

/-- The sweep of the box of a scalar alone is the slab of the box, with no strand before it. -/
theorem exists_sweep_scalarBox (S : Signature.{u}) (s : S.Mor) (hdom : S.dom s = ObjTerm.unit)
    (hcod : S.cod s = ObjTerm.unit) (h : ℝ) :
    ∃ r, (scalarBox S s hdom hcod h).sweep = [⟨[], Gen.box s, r⟩] := by
  obtain ⟨l, r, hs⟩ := sweep_eq_box (scalarBox S s hdom hcod h) s rfl fun p hp => by
    obtain ⟨-, e, he, -⟩ := hp
    exact absurd he List.not_mem_nil
  have hp := (scalarBox S s hdom hcod h).isPath_sweep
  rw [hs] at hp
  have h1 : ([] : List S.wordSig.Label) = l ++ _ := hp.1
  obtain rfl : l = [] := (List.nil_eq_append_iff.1 h1).1
  exact ⟨r, hs⟩

/-- The sweep of a straight wire is the empty word. -/
theorem sweep_straightWire (S : Signature.{u}) (a : S.Obj) (h : ℝ) :
    (straightWire S a h).sweep = [] := by
  refine sweep_eq_nil _ rfl fun p hp => ?_
  obtain ⟨-, e, he, e', he', -, -, hne⟩ := hp
  have h1 : e = ((0, h), (1, h), a, 0) := List.mem_singleton.1 he
  have h2 : e' = ((0, h), (1, h), a, 0) := List.mem_singleton.1 he'
  exact hne (by rw [h1, h2])

/-- The box of a scalar above a straight wire is the box alone drawn above the wire alone. -/
theorem scalarWire_isTensor_above (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) :
    (scalarWire S a s hdom hcod 2 two_ne_zero).IsTensor (scalarBox S s hdom hcod 2)
      (straightWire S a 0) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun b => ?_, fun e => ?_⟩
  · show (0 : ℝ) + 1 ≤ 2 - 1
    norm_num
  · show b ∈ [(((1 / 2 : ℝ), (2 : ℝ)), s)] ↔ b ∈ [(((1 / 2 : ℝ), (2 : ℝ)), s)] ∨ b ∈ []
    simp
  · show e ∈ [(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), a, (0 : ℤ))] ↔
      e ∈ [] ∨ e ∈ [(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), a, (0 : ℤ))]
    simp

/-- The box of a scalar below a straight wire is the wire alone drawn above the box alone. -/
theorem scalarWire_isTensor_below (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) :
    (scalarWire S a s hdom hcod (-2) (neg_ne_zero.2 two_ne_zero)).IsTensor (straightWire S a 0)
      (scalarBox S s hdom hcod (-2)) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun b => ?_, fun e => ?_⟩
  · show (-2 : ℝ) + 1 ≤ 0 - 1
    norm_num
  · show b ∈ [(((1 / 2 : ℝ), (-2 : ℝ)), s)] ↔ b ∈ [] ∨ b ∈ [(((1 / 2 : ℝ), (-2 : ℝ)), s)]
    simp
  · show e ∈ [(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), a, (0 : ℤ))] ↔
      e ∈ [(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), a, (0 : ℤ))] ∨ e ∈ []
    simp

/-- **A box does not cross a wire.**  Over a signature in which the wires of the domain of every
morphism variable have the same sum of signs as the wires of its codomain, the box of a scalar
above a straight wire and the same box below the wire are not planar isotopic. -/
theorem not_planarIsotopic_scalarWire (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit)
    (hS : ∀ f : S.Mor, weight (strandSign S) (S.dom f).wires =
      weight (strandSign S) (S.cod f).wires) :
    ¬ (scalarWire S a s hdom hcod 2 two_ne_zero).PlanarIsotopic
      (scalarWire S a s hdom hcod (-2) (neg_ne_zero.2 two_ne_zero)) := by
  intro hi
  have hw := isBalanced_strandSign S hS
  have h1 := (scalarWire_isTensor_above S a s hdom hcod).boxWeight_sweep_eq hw
  have h2 := (scalarWire_isTensor_below S a s hdom hcod).boxWeight_sweep_eq hw
  obtain ⟨r, hr⟩ := exists_sweep_scalarBox S s hdom hcod 2
  obtain ⟨r', hr'⟩ := exists_sweep_scalarBox S s hdom hcod (-2)
  rw [hr, sweep_straightWire] at h1
  rw [hr', sweep_straightWire] at h2
  have e1 : boxWeight (strandSign S) (scalarWire S a s hdom hcod 2 two_ne_zero).sweep = 0 :=
    h1
  have e2 : boxWeight (strandSign S)
      (scalarWire S a s hdom hcod (-2) (neg_ne_zero.2 two_ne_zero)).sweep =
        0 + ((if Even (0 : ℤ) then (1 : ℤ) else -1) + 0 + 0) := h2
  rw [hi.boxWeight_sweep_eq hw, e2] at e1
  norm_num at e1

end Diagram

end Autonomous
