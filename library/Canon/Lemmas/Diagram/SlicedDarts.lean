/-
Flows on the code of a sliced link diagram are coboundaries.
-/
import Canon.Lemmas.Diagram.SlicedFlux
import Canon.Lemmas.Diagram.SlicedPotential
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Flows on the code of a sliced link diagram

The code read off a sliced link diagram `w` has the darts `(c, i)`, the end number `i` of the
crossing number `c`, and the arcs `Diagram.Sliced.edgeFun w`.  An integer flow on the code is a
function `z` on the darts that changes sign along every arc and whose four values at each
crossing add up to zero.  The picture of `w` lies in the plane, and the flow, carried along the
strands of the picture, has a potential on the regions of the picture.  Read at the darts, this
potential is constant around every face of the code, and its jump across an arc is the value of
`z`:

* `Diagram.Sliced.dartEnd`: the end of a crossing of the word that a dart stands for;
* `Diagram.Sliced.dartEnd_edgeFun`: the arc map of the code follows the strands of the picture;
* `Diagram.Sliced.exists_potential_edgeFun`: every integer flow on the code of a sliced link
  diagram is the coboundary of an integer function on its faces.

By Euler's formula the last statement says that the code is planar.
-/

namespace Diagram

namespace Sliced

variable {w : List (List Elementary)}

/-- The end of a crossing of the word `w` that the dart `d = (c, i)` stands for: the entry
number `4 * c + i` of the list `dartEnds w`. -/
def dartEnd (w : List (List Elementary)) (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    ℕ × Bool × ℕ :=
  (dartEnds w).getD (4 * d.1.val + d.2.val) (0, false, 0)

/-- The number of a dart in the list `dartEnds w` is a place of the list. -/
theorem dartIndex_lt (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    4 * d.1.val + d.2.val < (dartEnds w).length := by
  have h1 := d.1.isLt
  have h2 : d.2.val < 4 := ZMod.val_lt d.2
  omega

/-- The end that a dart stands for is an entry of the list `dartEnds w`. -/
theorem dartEnd_eq_getElem (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    dartEnd w d = (dartEnds w)[4 * d.1.val + d.2.val]'(dartIndex_lt d) := by
  simp [dartEnd, List.getD_eq_getElem?_getD, dartIndex_lt d]

/-- The end that a dart stands for is an end of a crossing. -/
theorem dartEnd_mem (d : Fin ((dartEnds w).length / 4) × ZMod 4) : dartEnd w d ∈ dartEnds w := by
  rw [dartEnd_eq_getElem]
  exact List.getElem_mem _

/-- Different darts stand for different ends. -/
theorem dartEnd_injective : Function.Injective (dartEnd w) := by
  intro d d' h
  rw [dartEnd_eq_getElem, dartEnd_eq_getElem] at h
  have h1 := (dartEnds_nodup w).getElem_inj_iff.mp h
  have h2 := ZMod.val_lt d.2
  have h3 := ZMod.val_lt d'.2
  exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega))

/-- The entry of `dartEnds w` at a place `m` is the end that the dart number `m` stands for. -/
theorem exists_dartEnd_eq_getElem {m : ℕ} (hm : m < (dartEnds w).length) :
    ∃ d : Fin ((dartEnds w).length / 4) × ZMod 4,
      4 * d.1.val + d.2.val = m ∧ dartEnd w d = (dartEnds w)[m] := by
  have h4 : 4 * ((dartEnds w).length / 4) = (dartEnds w).length := by
    rw [length_dartEnds]
    omega
  have hval : 4 * (m / 4) + ((m : ℕ) : ZMod 4).val = m := by
    rw [ZMod.val_natCast]
    omega
  refine ⟨(⟨m / 4, by omega⟩, ((m : ℕ) : ZMod 4)), hval, ?_⟩
  rw [dartEnd_eq_getElem]
  simp only [hval]

/-- Every end of a crossing is the end that some dart stands for. -/
theorem exists_dartEnd_eq {D : ℕ × Bool × ℕ} (hD : D ∈ dartEnds w) : ∃ d, dartEnd w d = D := by
  obtain ⟨d, -, hd⟩ := exists_dartEnd_eq_getElem (List.idxOf_lt_length_of_mem hD)
  exact ⟨d, hd.trans (List.getElem_idxOf _)⟩

/-- **The arcs of the code follow the strands.**  In a sliced link diagram the arc that leaves
a crossing at a dart arrives at the dart that stands for the end at which the strand, followed
from the neighbouring piece on, first enters a crossing. -/
theorem dartEnd_edgeFun (hw : IsSliced w 0 0) (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    dartEnd w (edgeFun w d) = walk w (allEnds w) (cross (dartEnd w d)) := by
  obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
  have hF := firstCross_walk hw hD hDc
  have hW : walk w (allEnds w) (cross (dartEnd w d)) ∈ dartEnds w :=
    mem_dartEnds_iff.mpr ⟨hF.isEnd hw (hD.cross hw), hF.isCrossEnd_eq⟩
  obtain ⟨d', hd', hd''⟩ := exists_dartEnd_eq_getElem (List.idxOf_lt_length_of_mem hW)
  have h4 : 4 * ((dartEnds w).length / 4) = (dartEnds w).length := by
    rw [length_dartEnds]
    omega
  have h1 := d'.1.isLt
  have h2 : d'.2.val < 4 := ZMod.val_lt d'.2
  have key : edgeFun w d = d' := by
    refine Prod.ext (Fin.ext ?_) ?_
    · show (dartEnds w).idxOf (walk w (allEnds w) (cross (dartEnd w d))) / 4 %
        ((dartEnds w).length / 4) = d'.1.val
      rw [← hd', Nat.mod_eq_of_lt (by omega)]
      omega
    · show (((dartEnds w).idxOf (walk w (allEnds w) (cross (dartEnd w d))) : ℕ) : ZMod 4) = d'.2
      apply ZMod.val_injective 4
      rw [← hd', ZMod.val_natCast]
      omega
  rw [key, hd'']
  exact List.getElem_idxOf _

/-- The four ends of a crossing of the word are the ends that the four darts of a crossing of
the code stand for: the darts `0`, `1`, `2`, `3` for the ends at the bottom left, bottom right,
top right and top left. -/
theorem exists_crossing_dartEnd {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) :
    ∃ c : Fin ((dartEnds w).length / 4),
      dartEnd w (c, 0) = (j, false, simpleEnds s₁ false) ∧
      dartEnd w (c, 1) = (j, false, simpleEnds s₁ false + 1) ∧
      dartEnd w (c, 2) = (j, true, simpleEnds s₁ true + 1) ∧
      dartEnd w (c, 3) = (j, true, simpleEnds s₁ true) := by
  obtain ⟨L₁, L₂, hd, hlen, -⟩ := exists_dartEnds_eq w j s₁ s₂ e hrow he
  have hP : pieceEnds j e (simpleEnds s₁ true) (simpleEnds s₁ false) =
      [(j, false, simpleEnds s₁ false), (j, false, simpleEnds s₁ false + 1),
        (j, true, simpleEnds s₁ true + 1), (j, true, simpleEnds s₁ true)] := by
    cases e <;> simp_all [pieceEnds, Elementary.ends, Elementary.isCross, List.range_succ]
  rw [hP] at hd
  have hlen' : (dartEnds w).length = 4 * crossingsBefore w j s₁ + 4 + L₂.length := by
    rw [hd]
    simp [hlen]
    omega
  have v0 : (0 : ZMod 4).val = 0 := rfl
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have hget : ∀ i, (dartEnds w).getD (4 * crossingsBefore w j s₁ + i) (0, false, 0) =
      ([(j, false, simpleEnds s₁ false), (j, false, simpleEnds s₁ false + 1),
        (j, true, simpleEnds s₁ true + 1), (j, true, simpleEnds s₁ true)] ++ L₂).getD i
          (0, false, 0) := by
    intro i
    rw [hd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  refine ⟨⟨crossingsBefore w j s₁, by omega⟩, ?_, ?_, ?_, ?_⟩
  · simpa [dartEnd, v0] using hget 0
  · simpa [dartEnd, v1] using hget 1
  · simpa [dartEnd, v2] using hget 2
  · simpa [dartEnd, v3] using hget 3

/-- The four darts of a crossing of the code stand for the four ends of a crossing of the
word. -/
theorem exists_piece_dartEnd (c : Fin ((dartEnds w).length / 4)) :
    ∃ (j : ℕ) (s₁ : List Elementary) (e : Elementary) (s₂ : List Elementary),
      w[j]? = some (s₁ ++ e :: s₂) ∧ e.isCross = true ∧
      dartEnd w (c, 0) = (j, false, simpleEnds s₁ false) ∧
      dartEnd w (c, 1) = (j, false, simpleEnds s₁ false + 1) ∧
      dartEnd w (c, 2) = (j, true, simpleEnds s₁ true + 1) ∧
      dartEnd w (c, 3) = (j, true, simpleEnds s₁ true) := by
  obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem (w := w) (c, 0))
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hD.exists_piece
  obtain ⟨j, side, a, hjsa⟩ : ∃ j side a, dartEnd w (c, 0) = (j, side, a) := ⟨_, _, _, rfl⟩
  rw [hjsa] at hrow hloc ha hDc
  dsimp only at hrow hloc ha
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [isCrossEnd_of_piece hrow side hloc] at hDc
  obtain ⟨c', h0, h1, h2, h3⟩ := exists_crossing_dartEnd hrow hDc
  have hloc2 : loc = 0 ∨ loc = 1 := by
    have : e.ends side = 2 := by
      cases e <;> cases side <;> simp_all [Elementary.ends, Elementary.isCross]
    omega
  have hi : ∃ i, dartEnd w (c, 0) = dartEnd w (c', i) := by
    rw [hjsa]
    cases side <;> rcases hloc2 with rfl | rfl
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨3, h3.symm⟩
    · exact ⟨2, h2.symm⟩
  obtain ⟨i, hi⟩ := hi
  obtain rfl : c = c' := (Prod.mk.inj (dartEnd_injective hi)).1
  exact ⟨j, s₁, e, s₂, hrow, hDc, h0, h1, h2, h3⟩

/-- Around a crossing of the code, the region on the left of the strand that leaves through a
dart is the region on the right of the strand that leaves through the next dart. -/
theorem IsFlux.potRight_dartEnd_add_one {φ : ℕ × Bool × ℕ → ℤ} (hφ : IsFlux w φ)
    (c : Fin ((dartEnds w).length / 4)) (i : ZMod 4) :
    potRight φ (dartEnd w (c, i + 1)) = potLeft φ (dartEnd w (c, i)) := by
  obtain ⟨j, s₁, e, s₂, hrow, he, h0, h1, h2, h3⟩ := exists_piece_dartEnd c
  obtain ⟨k1, k2, k3, k4⟩ := hφ.pot_corner hrow he
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 from rfl, h0, h1, k1]
  · rw [show (1 : ZMod 4) + 1 = 2 from rfl, h1, h2, k2]
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, h2, h3, k3]
  · rw [show (3 : ZMod 4) + 1 = 0 from rfl, h3, h0, k4]

/-- **Flows on the code of a sliced link diagram are coboundaries.**  Let `z` be an integer
flow on the code read off a sliced link diagram `w`: a function on the darts that changes sign
along every arc and whose four values at each crossing add up to zero.  Then there is an
integer function `g` on the darts that is constant around every face of the code (it takes the
same value at a dart and at the dart that follows the other end of its arc counterclockwise)
and whose jump across every arc is the value of `z`. -/
theorem exists_potential_edgeFun (hw : IsSliced w 0 0)
    (z : Fin ((dartEnds w).length / 4) × ZMod 4 → ℤ) (hz : ∀ d, z (edgeFun w d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin ((dartEnds w).length / 4) × ZMod 4 → ℤ,
      (∀ d, g ((edgeFun w d).1, (edgeFun w d).2 + 1) = g d) ∧
        ∀ d, z d = g d - g (edgeFun w d) := by
  classical
  -- the flow at the ends of the crossings
  let ζ : ℕ × Bool × ℕ → ℤ := fun D => ∑ d, if dartEnd w d = D then z d else 0
  have hζ : ∀ d, ζ (dartEnd w d) = z d := by
    intro d
    show (∑ d', if dartEnd w d' = dartEnd w d then z d' else 0) = z d
    rw [Finset.sum_eq_single d (fun d' _ hne => if_neg fun h => hne (dartEnd_injective h))
      (fun h => absurd (Finset.mem_univ d) h), if_pos rfl]
  have hζ' : ∀ D, IsEnd w D → isCrossEnd w D = true →
      ζ (walk w (allEnds w) (cross D)) = -ζ D := by
    intro D hD hDc
    obtain ⟨d, rfl⟩ := exists_dartEnd_eq (mem_dartEnds_iff.mpr ⟨hD, hDc⟩)
    rw [← dartEnd_edgeFun hw, hζ, hζ, hz]
  -- the flow along the strands
  have hφ : IsFlux w (flux w ζ) := by
    refine ⟨fun h hh => hh.flux_cross hw ζ hζ', fun h hh hc => hh.flux_exit hw ζ hζ' hc, ?_⟩
    intro j s₁ e s₂ hrow he
    obtain ⟨c, h0, h1, h2, h3⟩ := exists_crossing_dartEnd hrow he
    have e2 : e.ends false = 2 ∧ e.ends true = 2 := by
      cases e <;> simp_all [Elementary.ends, Elementary.isCross]
    have c0 := isCrossEnd_of_piece hrow false (loc := 0) (by omega)
    have c1 := isCrossEnd_of_piece hrow false (loc := 1) (by omega)
    have c2 := isCrossEnd_of_piece hrow true (loc := 1) (by omega)
    have c3 := isCrossEnd_of_piece hrow true (loc := 0) (by omega)
    rw [he, Nat.add_zero] at c0 c3
    rw [he] at c1 c2
    rw [flux_of_isCrossEnd c0, flux_of_isCrossEnd c1, flux_of_isCrossEnd c2,
      flux_of_isCrossEnd c3, ← h0, ← h1, ← h2, ← h3, hζ, hζ, hζ, hζ]
    have hsum := hc c
    rw [show (∑ i : ZMod 4, z (c, i)) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) from
      Fin.sum_univ_four fun i : Fin 4 => z (c, i)] at hsum
    linarith
  -- the potential at the darts
  refine ⟨fun d => potRight (flux w ζ) (dartEnd w d), fun d => ?_, fun d => ?_⟩
  all_goals
    obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    obtain ⟨h1, h2⟩ := hφ.pot_firstCross hw (hD.cross hw) (firstCross_walk hw hD hDc)
    obtain ⟨h3, h4⟩ := hφ.pot_cross hw hD
    rw [← dartEnd_edgeFun hw] at h1 h2
  · show potRight (flux w ζ) (dartEnd w ((edgeFun w d).1, (edgeFun w d).2 + 1)) = _
    rw [hφ.potRight_dartEnd_add_one, h2, h4]
  · show z d = potRight (flux w ζ) (dartEnd w d) - potRight (flux w ζ) (dartEnd w (edgeFun w d))
    rw [h1, h3, potRight_sub_potLeft, flux_of_isCrossEnd hDc, neg_neg, hζ]

end Sliced

end Diagram
