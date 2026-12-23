/-
Tests for the Hennings evaluation of sliced link diagrams.
-/
import Canon.Hennings.Sliced
import Canon.Hennings.Bead.Sanity
import Canon.Hopf.Integral.Sanity
import Canon.Hopf.Ribbon.Sanity
import Canon.Hopf.ThreeModular.Sanity
import Canon.Lemmas.Hennings.BasePointMove
import Canon.Lemmas.Hennings.BasePoints
import Canon.Lemmas.Hennings.Entrances
import Canon.Lemmas.Hennings.Reversal
import Canon.Lemmas.Hennings.SlicedSum
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.SweedlerLaurent
import Canon.Lemmas.Hopf.SweedlerRibbon
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Hennings algorithm on sliced diagrams

* Base points (`Hennings.closureBracket.IsBasePoints`): examples on the circle, the curl and the
  Hopf link; an upper end, an end outside its row, a repeated end, two ends on one component (in the
  same and in opposite directions), a component without an end, and a word with loose ends are
  refused, each by one clause only; the order of the list does not matter; the closure of a bottom
  tangle has the base points `2 j + 1` of its last row
  (`Hennings.closureBracket.isBasePoints_closure_bottomTangle`).
* The sum of the products of the beads (`Hennings.closureBracket.sum`), which takes any elements and
  any linear form: its values on the circle and on the curls, the passages and the Whitney degrees
  read off small words, the bracket of Kauffman and Radford of the diagram with all crossings
  switched (`Hennings.closureBracket.sum_eq_bracket_switched`), and closed computations in the field
  with seven elements and in Sweedler's Hopf algebra over the integers, which fix the sign of the
  crossings, the strands that carry the two legs, the order of the beads, the numbering of the
  crossings and the power of `G`.
* The scalar (`Hennings.closureBracket.sliced`) in a unimodular ribbon Hopf algebra of finite
  dimension over a field with a left integral `σ`: the empty diagram gives `1`; the circle gives
  `σ(1)` counterclockwise and
  `σ(G⁻²)` clockwise; the curl with a `crossPos` gives `σ(v⁻¹)` and the curl with a `crossNeg`
  gives `σ(v)`, as the twist of the modules and its inverse do; the curl with its loop inside,
  of writhe `1`, gives `σ(v⁻¹)`; two overlapping circles with crossings of opposite signs give
  `σ(1) σ(1)`, the second Reidemeister move; the Hopf link gives `σ(v⁻¹) σ(v)` when the Hopf
  algebra is factorizable, and `¼` in the double of the group of order two
  (`Hennings.closureBracket.sliced_hopf_link_toric`).
* The source's setting: a 3-modular Hopf algebra with a left integral has these data, so that
  the default does not occur there (`Hennings.closureBracket.sliced_eq_sum_of_isThreeModular`,
  `Hennings.closureBracket_eq_sum_of_isThreeModular`).
* The link cut open (`Hennings.closureBracket`): for a bottom tangle the scalar is the sum read
  from the cut points; the empty link gives `1`, the cap `σ(1)`, two clasped caps
  `σ(v⁻¹) σ(v)`, two overlapping caps `σ(1) σ(1)`; a word that draws no bottom tangle gives `0`.
  The curl cut open gives `σ(v⁻¹)` with a `crossPos` and `σ(v)` with a `crossNeg`, wherever it is
  cut (`Hennings.closureBracket_curl`).  The cut points are a harmless choice: the closed
  diagram read from any lower ends, one on each component and in either direction, has the
  same scalar (`Hennings.closureBracket_move_cut`).
* The source's kind: Nichols' Hopf algebra `E(2)` over any field in which `2` is invertible,
  with the R-matrix `R_s`, `s ≠ 0`, is 3-modular, and there the curls cut open have the scalars
  `σ(v⁻¹) = s` and `σ(v) = -s` (`Hennings.closureBracket_curl_nicholsTwo_of_field`).
* The default: the scalar is `0` when the Hopf algebra is not of finite dimension or not
  unimodular, the linear form is not a left integral, the legs are not those of a universal
  R-matrix, `G` is not a pivotal element, or the entrances are not base points; a scalar other
  than `0` gives all the conditions back (`Hennings.closureBracket.sliced_ne_zero`).
* Base points and directions: the scalar is the same from all lower ends of the circle, of the
  curl and of the Hopf link, for all data over a field.  For every sliced link diagram a
  base point may be moved to any lower end on the walk around its component
  (`Hennings.closureBracket.sliced_move_base_point`), and it may be replaced by a lower end that
  this walk passes downwards, which reverses the direction of the component
  (`Hennings.closureBracket.sliced_reverse_direction`); the entrances are base points again and the
  scalar is the same.
* Nichols' Hopf algebra `E(2)` over the field with three elements, a unimodular ribbon Hopf
  algebra that is not triangular, with `σ(v) = 2` and `σ(v⁻¹) = 1`: the curls have the scalars
  `1` and `2` from every base point and in both directions, the Hopf link has the scalar `2`
  for all choices of base points tried, and the defaults apply to an upper end, to one entrance
  on the Hopf link, to two entrances on one component, to the counit in place of the integral,
  to `1` in place of `G`, and to legs that are not those of an R-matrix.  Sweedler's Hopf
  algebra, a ribbon Hopf algebra that is not unimodular, gets the default already on the empty
  diagram.
* Infinite dimension: the Laurent polynomials over Sweedler's Hopf algebra are a ribbon Hopf
  algebra of infinite dimension in which zero is the only integral, so that they are unimodular
  although Sweedler's Hopf algebra is not, and the coordinate along `x` of the constant
  coefficient is a left integral on them; there the empty link gets the default `0`, and not the
  sum of the products of the beads, which is `1`
  (`Hennings.closureBracket_nil_sweedler_laurent`).
-/

namespace Hennings

open Diagram HopfAlgebra TensorProduct

/-! ### Base points -/

section BasePoints

/-- The empty diagram has no component and no base point. -/
theorem closureBracket.isBasePoints_nil : closureBracket.IsBasePoints [] [] := by
  decide

/-- Base points of small diagrams: either lower end of the maximum of the circle; a lower end of
a maximum or of the crossing of the curl; on the sliced Hopf link and on two circles side by
side, one lower end on each component, in any order. -/
theorem closureBracket.isBasePoints_examples :
    closureBracket.IsBasePoints [[.max], [.min]] [(0, false, 0)] ∧
      closureBracket.IsBasePoints [[.max], [.min]] [(0, false, 1)] ∧
      closureBracket.IsBasePoints [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 3)] ∧
      closureBracket.IsBasePoints [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
        [(1, false, 1)] ∧
      closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] ∧
      closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 3), (0, false, 0)] ∧
      closureBracket.IsBasePoints [[.max, .max], [.min, .min]] [(0, false, 0), (0, false, 3)] := by
  decide

/-- An upper end is not a base point: the upper left end of the row of the crossing of the curl
is refused, although it lies in its row and the walk from it runs through the whole curl. -/
theorem closureBracket.not_isBasePoints_upper_end :
    ¬ closureBracket.IsBasePoints [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
      [(1, true, 0)] := by
  decide

/-- An end outside its row is not a base point: the row of the maximum of the circle has the
lower ends `0` and `1` only. -/
theorem closureBracket.not_isBasePoints_outside_row :
    ¬ closureBracket.IsBasePoints [[.max], [.min]] [(0, false, 2)] ∧
      ¬ closureBracket.IsBasePoints [[.max], [.min]] [(2, false, 0)] := by
  decide

/-- A repeated end is refused: of two circles side by side, the left one taken twice. -/
theorem closureBracket.not_isBasePoints_repeated :
    ¬ closureBracket.IsBasePoints [[.max, .max], [.min, .min]] [(0, false, 0), (0, false, 0)] := by
  decide

/-- Two ends on one component are refused, whether the component leaves them in the same
direction (the first component of the sliced Hopf link at the rows `0` and `1`) or in opposite
directions (the two ends of the left one of two circles; the first component of the Hopf link
again). -/
theorem closureBracket.not_isBasePoints_same_component :
    ¬ closureBracket.IsBasePoints
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0), (1, false, 0)] ∧
      ¬ closureBracket.IsBasePoints [[.max, .max], [.min, .min]] [(0, false, 0), (0, false, 1)] ∧
      ¬ closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0), (1, false, 2)] := by
  decide

/-- Every component needs a base point: one end on two circles, or on the Hopf link, is
refused. -/
theorem closureBracket.not_isBasePoints_missing_component :
    ¬ closureBracket.IsBasePoints [[.max, .max], [.min, .min]] [(0, false, 0)] ∧
      ¬ closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0)] ∧
      ¬ closureBracket.IsBasePoints [[.max], [.min]] [] := by
  decide

/-- A word with loose ends is not a link diagram: the lower end of the single vertical strand
is not a base point, although the walk from it enters the one piece of the word. -/
theorem closureBracket.not_isBasePoints_open_word :
    ¬ closureBracket.IsBasePoints [[.id]] [(0, false, 0)] := by
  decide

/-- Base points may be listed in any order. -/
theorem closureBracket.IsBasePoints.perm {w : List (List Elementary)} {gs gs' : List (ℕ × Bool × ℕ)}
    (h : gs.Perm gs') (hgs : closureBracket.IsBasePoints w gs) :
    closureBracket.IsBasePoints w gs' := by
  obtain ⟨hs, hnd, hlow, hpair, hcount⟩ := hgs
  refine ⟨hs, h.nodup_iff.1 hnd, fun g hg => hlow g (h.mem_iff.2 hg),
    fun g hg g' hg' hne => hpair g (h.mem_iff.2 hg) g' (h.mem_iff.2 hg') hne, ?_⟩
  rw [← hcount, (h.map fun g => (Sliced.orbit w g).length).sum_eq]

/-- The closure of a sliced diagram `T` of a bottom tangle with `m` components, a link diagram
cut open at one point of each component, has the lower ends `2 j + 1` of the last row of `T` as
base points: there the components leave the closing minima upwards. -/
theorem closureBracket.isBasePoints_closure_bottomTangle {T : List (List Elementary)} {m : ℕ}
    (hT : Sliced.IsBottomTangle T m) :
    closureBracket.IsBasePoints (Sliced.closure T m)
      ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)) :=
  closureBracket.isBasePoints_closure hT

end BasePoints

/-! ### The sum of the products of the beads -/

section Sum

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ) {ι : Type*} [Fintype ι]
  (lam : H →ₗ[k] k) (s t : ι → H)

/-- The empty diagram, with no walk, has the sum `1`. -/
theorem closureBracket.sum_nil : closureBracket.sum lam G s t [] [] = 1 := by
  show (∑ f : Fin 0 → ι, (1 : k)) = 1
  simp

/-- The circle `max` over `min`, entered at the lower right end of the `max`, is followed
counterclockwise: its Whitney degree is `1` and its sum is `λ(1)`. -/
theorem closureBracket.sum_circle_counterclockwise :
    closureBracket.sum lam G s t [[.max], [.min]] [(0, false, 1)] = lam 1 := by
  show (∑ f : Fin 0 → ι, lam (1 * ↑(G ^ ((1 : ℤ) - 1))) * 1) = _
  simp

/-- The circle `max` over `min`, entered at the lower left end of the `max`, is followed
clockwise: its Whitney degree is `-1` and its sum is `λ(G⁻²)`. -/
theorem closureBracket.sum_circle_clockwise :
    closureBracket.sum lam G s t [[.max], [.min]] [(0, false, 0)] = lam ↑(G⁻¹ ^ 2) := by
  show (∑ f : Fin 0 → ι, lam (1 * ↑(G ^ ((-1 : ℤ) - 1))) * 1) = _
  simp

/-- The sliced curl with a `crossPos`, followed from the lower end of its right strand: the
Whitney degree is `0`, and the component passes over the crossing after one half-turn and then
under it after one half-turn backwards.  The beads are `S² (s j) = G (s j) G⁻¹` and `t j`, in
this order, and the power of `G` is `G⁻¹`. -/
theorem closureBracket.sum_curl_pos :
    closureBracket.sum lam G s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 3)] =
      ∑ j, lam (↑G * s j * ↑G⁻¹ * t j * ↑G⁻¹) := by
  show (∑ f : Fin 1 → ι, lam ((antipodePow k G (1 + 1) (s (f 0)) *
      (antipodePow k G (-1 + 1) (t (f 0)) * 1)) * ↑(G ^ ((0 : ℤ) - 1))) * 1) = _
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
  simp [antipodePow]

/-- The sliced curl with a `crossNeg`, followed from the lower end of its right strand: the
component passes under the crossing after one half-turn and then over it after one half-turn
backwards.  The beads are `S² (t j) = G (t j) G⁻¹` and `S (s j)`, in this order. -/
theorem closureBracket.sum_curl_neg :
    closureBracket.sum lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 3)] =
      ∑ j, lam (↑G * t j * ↑G⁻¹ * antipode k (s j) * ↑G⁻¹) := by
  show (∑ f : Fin 1 → ι, lam ((antipodePow k G (1 + 1) (t (f 0)) *
      (antipodePow k G (-1 + 1) (antipode k (s (f 0))) * 1)) * ↑(G ^ ((0 : ℤ) - 1))) * 1) = _
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
  simp [antipodePow]

/-- The conventions of Kauffman and Radford.  For a pivotal element `G`, the sum on a sliced
word is the bracket of Kauffman and Radford (`Hennings.bracket`) for the form `λ ∘ S` and the
rotational Gauss code of the word with over and under exchanged and the signs of the crossings
changed: their scalar of the diagram with all crossings switched. -/
theorem closureBracket.sum_eq_bracket_switched (hG : Hopf.IsPivotalElem k (G : H))
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sum lam G s t w gs =
      bracket (lam ∘ₗ antipode k) G s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
        (fun i : Fin gs.length => Sliced.whitneyDegree w (gs.get i))
        (fun i : Fin gs.length => (Sliced.passages w (gs.get i)).filterMap fun p =>
          if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, !p.2.1, p.2.2)
          else none) :=
  closureBracket.sum_eq_bracket s t w lam hG gs

/-- For a pivotal element `G`, the sum of the sliced curl with a `crossPos`, followed from the
lower end of its right strand, is the bracket of Kauffman and Radford, for `λ ∘ S`, of their
code of the curl with a negative crossing. -/
theorem closureBracket.sum_curl_pos_eq (hG : Hopf.IsPivotalElem k (G : H)) :
    closureBracket.sum lam G s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 3)] =
      bracket (lam ∘ₗ antipode k) G s t (fun _ : Fin 1 => false) (fun _ : Fin 1 => 0)
        (fun _ => [(0, false, 1), (0, true, -1)]) := by
  rw [closureBracket.sum_eq_bracket s t _ lam hG]
  show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
    (fun i : Fin 1 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- For a pivotal element `G`, the sum of the sliced curl with a `crossNeg`, followed from the
lower end of its right strand, is the bracket of Kauffman and Radford, for `λ ∘ S`, of their
code of the curl with a positive crossing. -/
theorem closureBracket.sum_curl_neg_eq (hG : Hopf.IsPivotalElem k (G : H)) :
    closureBracket.sum lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 3)] =
      bracket (lam ∘ₗ antipode k) G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
        (fun _ => [(0, true, 1), (0, false, -1)]) := by
  rw [closureBracket.sum_eq_bracket s t _ lam hG]
  show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
    (fun i : Fin 1 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The sum does not depend on the order in which the entrances are listed. -/
theorem closureBracket.sum_perm (w : List (List Elementary)) {gs gs' : List (ℕ × Bool × ℕ)}
    (h : gs.Perm gs') : closureBracket.sum lam G s t w gs = closureBracket.sum lam G s t w gs' := by
  unfold closureBracket.sum
  exact Finset.sum_congr rfl fun f _ => (h.map _).prod_eq

/-- Harmless choice (the base point), for every word.  If `G` is a pivotal element and the form
`μ = λ ∘ S` has `μ (x y) = μ (S² y x)`, the sum does not change when one of the base points,
`g`, is moved to another lower end `g'` on the walk around its component: the passages read
before `g'` are then read last, with the half-turns of a full walk added, and the Whitney degree
is the same. -/
theorem closureBracket.sum_move_base_point (hG : Hopf.IsPivotalElem k (G : H))
    (hT : ∀ x y : H,
      (lam ∘ₗ antipode k) (x * y) = (lam ∘ₗ antipode k) (antipode k (antipode k y) * x))
    {w : List (List Elementary)} {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : g' ∈ Sliced.orbit w g) :
    closureBracket.sum lam G s t w (l₁ ++ g' :: l₂) =
      closureBracket.sum lam G s t w (l₁ ++ g :: l₂) := by
  obtain ⟨P, Q, a, h1, h2, h3⟩ :=
    h.exists_code_of_mem_orbit hg' hmem ((Sliced.dartEnds w).length / 4)
  rw [closureBracket.sum_eq_bracket s t w lam hG, closureBracket.sum_eq_bracket s t w lam hG]
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  have key : ∀ l : List (ℕ × Bool × ℕ), ∀ F : ℕ × Bool × ℕ → k,
      ∏ i : Fin l.length, F (l.get i) = (l.map F).prod := fun l F =>
    Fin.prod_univ_fun_getElem l F
  rw [key (l₁ ++ g' :: l₂) fun g => (lam ∘ₗ antipode k)
      (↑(G ^ (1 - Sliced.whitneyDegree w g)) *
        word k G s t _ f ((Sliced.passages w g).filterMap _)),
    key (l₁ ++ g :: l₂) fun g => (lam ∘ₗ antipode k)
      (↑(G ^ (1 - Sliced.whitneyDegree w g)) *
        word k G s t _ f ((Sliced.passages w g).filterMap _))]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  congr 2
  rw [h1, h2, h3, word_append, word_append, word_map_add_two_mul, word_map_add_two_mul]
  exact (apply_rotate G (lam ∘ₗ antipode k) hG hT _ a _ _).symm

omit [Fintype ι] in
/-- A list of passages read backwards, with `2 * d + 1` half-turns added to every passage: for
a pivotal unit `G` its word is the antipode of the word of the list, conjugated by `G ^ d`. -/
theorem word_reverse_map_add_odd {m : ℕ} (pos : Fin m → Bool)
    (hG : Hopf.IsPivotalElem k (G : H)) (f : Fin m → ι) (d : ℤ)
    (l : List (Fin m × Bool × ℤ)) :
    word k G s t pos f ((l.map fun q => (q.1, q.2.1, q.2.2 + (2 * d + 1))).reverse) =
      ↑(G ^ d) * antipode k (word k G s t pos f l) * ↑(G ^ (-d)) := by
  have e : ((G ^ (-d) : Hˣ) : H) * ↑(G ^ d) = 1 := by
    rw [← Units.val_mul, ← zpow_add]
    simp
  induction l with
  | nil => simp [word_nil, ← Units.val_mul]
  | cons p l ih =>
    have hb : bead k G s t pos f (p.1, p.2.1, p.2.2 + (2 * d + 1)) =
        ↑(G ^ d) * antipode k (bead k G s t pos f p) * ↑(G ^ (-d)) := by
      simp only [bead]
      rw [show p.2.2 + (2 * d + 1) = (p.2.2 + 1) + 2 * d by ring, antipodePow_add_two_mul,
        antipodePow_succ G hG]
    rw [List.map_cons, List.reverse_cons, word_append, ih, word_singleton, word_cons,
      antipode_mul_antidistrib, hb]
    calc ↑(G ^ d) * antipode k (bead k G s t pos f p) * ↑(G ^ (-d)) *
          (↑(G ^ d) * antipode k (word k G s t pos f l) * ↑(G ^ (-d)))
        = ↑(G ^ d) * antipode k (bead k G s t pos f p) * (↑(G ^ (-d)) * ↑(G ^ d)) *
            antipode k (word k G s t pos f l) * ↑(G ^ (-d)) := by simp only [mul_assoc]
      _ = ↑(G ^ d) * (antipode k (bead k G s t pos f p) *
            antipode k (word k G s t pos f l)) * ↑(G ^ (-d)) := by
          rw [e]
          simp only [mul_one, mul_assoc]

omit [Fintype ι] in
/-- A component read backwards.  If `G` is a pivotal element and a form `μ` has
`μ (x y) = μ (S² y x)` and `μ (S x) = μ (G² x)`, the value of `μ` at the word of Kauffman and
Radford of a component of a sliced link diagram, with the power of `G` for its Whitney degree,
is the same from a base point `g` and from a lower end `g'` that the walk from `g` passes
downwards, for the passages kept by any filter `F` that commutes with raising the
half-turns. -/
theorem apply_word_reverse_direction (hG : Hopf.IsPivotalElem k (G : H))
    (hT : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))
    (hD : ∀ x : H, lam (antipode k x) = lam ((G : H) ^ 2 * x))
    {w : List (List Elementary)} {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : Sliced.cross g' ∈ Sliced.orbit w g) {m : ℕ} (pos : Fin m → Bool) (f : Fin m → ι)
    (F : ℕ × Bool × ℤ → Option (Fin m × Bool × ℤ))
    (hF : ∀ (p : ℕ × Bool × ℤ) (c : ℤ),
      F (p.1, p.2.1, p.2.2 + c) = (F p).map fun q => (q.1, q.2.1, q.2.2 + c)) :
    lam (↑(G ^ (1 - Sliced.whitneyDegree w g')) *
        word k G s t pos f ((Sliced.passages w g').filterMap F)) =
      lam (↑(G ^ (1 - Sliced.whitneyDegree w g)) *
        word k G s t pos f ((Sliced.passages w g).filterMap F)) := by
  obtain ⟨P, Q, d, h1, h2, h3⟩ := h.exists_code_of_cross_mem_orbit hg' hmem F hF
  have hQ : (fun q : Fin m × Bool × ℤ =>
        (q.1, q.2.1, q.2.2 + (2 * d + 1 - 2 * Sliced.whitneyDegree w g))) =
      fun q => (q.1, q.2.1, q.2.2 + (2 * (d - Sliced.whitneyDegree w g) + 1)) := by
    funext q
    rw [show 2 * d + 1 - 2 * Sliced.whitneyDegree w g =
      2 * (d - Sliced.whitneyDegree w g) + 1 by ring]
  rw [h1, h2, h3, hQ, word_append, word_append, word_reverse_map_add_odd G s t _ hG,
    word_reverse_map_add_odd G s t _ hG]
  exact apply_reverse G lam hG hT hD _ d _ _

/-- Harmless choice (the direction), for every word.  If `G` is a pivotal element and the form
`μ = λ ∘ S` has `μ (x y) = μ (S² y x)` and `μ (S x) = μ (G² x)`, the sum does not change when
one of the base points, `g`, is replaced by a lower end `g'` that the walk around its component
passes downwards: from `g'` the component is followed in the reversed direction, its passages
are read backwards with an odd number of half-turns added, and the Whitney degree is the
opposite. -/
theorem closureBracket.sum_reverse_direction (hG : Hopf.IsPivotalElem k (G : H))
    (hT : ∀ x y : H,
      (lam ∘ₗ antipode k) (x * y) = (lam ∘ₗ antipode k) (antipode k (antipode k y) * x))
    (hD : ∀ x : H, (lam ∘ₗ antipode k) (antipode k x) = (lam ∘ₗ antipode k) ((G : H) ^ 2 * x))
    {w : List (List Elementary)} {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : Sliced.cross g' ∈ Sliced.orbit w g) :
    closureBracket.sum lam G s t w (l₁ ++ g' :: l₂) =
      closureBracket.sum lam G s t w (l₁ ++ g :: l₂) := by
  rw [closureBracket.sum_eq_bracket s t w lam hG, closureBracket.sum_eq_bracket s t w lam hG]
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  have key : ∀ l : List (ℕ × Bool × ℕ), ∀ F : ℕ × Bool × ℕ → k,
      ∏ i : Fin l.length, F (l.get i) = (l.map F).prod := fun l F =>
    Fin.prod_univ_fun_getElem l F
  rw [key (l₁ ++ g' :: l₂) fun g => (lam ∘ₗ antipode k)
      (↑(G ^ (1 - Sliced.whitneyDegree w g)) *
        word k G s t _ f ((Sliced.passages w g).filterMap _)),
    key (l₁ ++ g :: l₂) fun g => (lam ∘ₗ antipode k)
      (↑(G ^ (1 - Sliced.whitneyDegree w g)) *
        word k G s t _ f ((Sliced.passages w g).filterMap _))]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  congr 2
  refine apply_word_reverse_direction G (lam ∘ₗ antipode k) s t hG hT hD h hg' hmem _ f _
    fun p c => ?_
  dsimp only
  split_ifs <;> simp

end Sum

/-- The data that `Hennings.closureBracket.sum` reads off a word.  The curl, followed from its right
strand, passes over its crossing after one half-turn and under it after one half-turn backwards,
with Whitney degree `0`; followed from its left strand it passes under first.  The curl with its
loop inside passes over after two half-turns and under after three, with Whitney degree `2`, and
`-2` in the other direction.  The two components of the sliced Hopf link, followed
counterclockwise from their rightmost points, have Whitney degree `1`; the first passes under the
crossing `0` before any half-turn and over the crossing `1` after two, the second over the
crossing `0` and under the crossing `1` after one.  A circle has no passage. -/
theorem passages_whitneyDegree_examples :
    Sliced.passages [[.max, .max], [.id, .crossPos, .id], [.min, .min]] (0, false, 3) =
        [(0, true, 1), (0, false, -1)] ∧
      Sliced.passages [[.max, .max], [.id, .crossPos, .id], [.min, .min]] (0, false, 0) =
        [(0, false, -1), (0, true, 1)] ∧
      Sliced.whitneyDegree [[.max, .max], [.id, .crossPos, .id], [.min, .min]] (0, false, 3) = 0 ∧
      Sliced.passages [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]]
        (0, false, 1) = [(0, true, 2), (0, false, 3)] ∧
      Sliced.whitneyDegree [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]]
        (0, false, 1) = 2 ∧
      Sliced.whitneyDegree [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]]
        (0, false, 0) = -2 ∧
      Sliced.passages [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        (1, false, 2) = [(0, false, 0), (1, true, 2)] ∧
      Sliced.passages [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        (1, false, 3) = [(0, true, 1), (1, false, 1)] ∧
      Sliced.whitneyDegree
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        (1, false, 2) = 1 ∧
      Sliced.whitneyDegree
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        (1, false, 3) = 1 ∧
      Sliced.passages [[.max], [.min]] (0, false, 0) = [] ∧
      Sliced.whitneyDegree [[.max], [.min]] (0, false, 1) = 1 ∧
      Sliced.whitneyDegree [[.max], [.min]] (0, false, 0) = -1 := by
  decide

/-! ### Closed computations of the sum in the field with seven elements

Here `G = 3`, with `G⁻¹ = 5`, `λ = id` and the legs are `s = (1, 2)`, `t = (3, 4)`, so that
`∑ s j * t j = 4` and the sums see the powers of `G`, the shape of the sum and the list of
entrances.  These are no data of a Hopf algebra: the scalar `Hennings.closureBracket.sliced` is `0`
on them. -/

section ZMod

/-- Two circles side by side, the left one followed clockwise and the right one
counterclockwise: `λ(G⁻²) λ(1) = 25 = 4`. -/
theorem closureBracket.sum_two_circles_zmod :
    closureBracket.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.min, .min]] [(0, false, 0), (0, false, 3)] = 4 := by
  decide

/-- Two circles side by side, both followed clockwise: `λ(G⁻²) λ(G⁻²) = 16 = 2`. -/
theorem closureBracket.sum_two_circles_clockwise_zmod :
    closureBracket.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.min, .min]] [(0, false, 0), (0, false, 2)] = 2 := by
  decide

/-- The curl: `(∑ s j * t j) * G⁻¹ = 11 * 5 = 6`. -/
theorem closureBracket.sum_curl_zmod :
    closureBracket.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = 6 := by
  decide

/-- The sliced Hopf link with both components followed from the left ends of the two `max`:
both Whitney degrees are `-1` and the sum over the two crossings is
`(∑ s j * t j)² * G⁻⁴ = 16 * 16 = 4`. -/
theorem closureBracket.sum_hopf_zmod :
    closureBracket.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] = 4 := by
  decide

/-- The sliced Hopf link with both components followed the other way: both Whitney degrees are
`1` and the sum is `(∑ s j * t j)² = 16 = 2`. -/
theorem closureBracket.sum_hopf_reversed_zmod :
    closureBracket.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 1), (0, false, 3)] = 2 := by
  decide

/-- Only the walks that are listed are read: the sliced Hopf link with a single entrance gives
`∑ s i * t j * G⁻²` over both indices, which is `3 * 7 * 4 = 0`. -/
theorem closureBracket.sum_hopf_one_entrance_zmod :
    closureBracket.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0)] = 0 := by
  decide

end ZMod

/-! ### Closed computations of the sum in Sweedler's Hopf algebra

With `G = g`, the single pair of legs `s = x`, `t = g` and `λ` a coefficient.  Here `S g = g`,
`S x = g x`, `S² x = -x` and `x g = -g x`: the antipode has order four and `x`, `g` do not
commute, so the sums see the sign of the crossing, the strands of the two legs, the order of the
beads and the entrance.  These legs are not those of an R-matrix. -/

section Sweedler

open Hopf

/-- The curl with a `crossPos`, followed from its right strand: it passes over and then under,
and the product of the beads is `S² x * g * g = -x`. -/
theorem closureBracket.sum_curl_pos_sweedler :
    (closureBracket.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] : ℤ) = -1 := by
  decide

/-- The curl with a `crossNeg`, followed from its right strand: it passes under and then over,
and the product of the beads is `S² g * S x * g = g * g x * g = -g x`, so that the two kinds of
crossings are told apart. -/
theorem closureBracket.sum_curl_neg_sweedler :
    (closureBracket.sum Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] : ℤ) = -1 := by
  decide

/-- The curl with a `crossNeg` has no `x`-coefficient where the curl with a `crossPos` has
`-1`. -/
theorem closureBracket.sum_curl_neg_sweedler_coeffX :
    (closureBracket.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] : ℤ) = 0 := by
  decide

/-- The curl with a `crossPos`, followed from its left strand (the other direction and another
entrance): it passes under after one half-turn backwards and then over after one half-turn, and
the product of the beads is `g * S² x * g = x`. -/
theorem closureBracket.sum_curl_pos_left_sweedler :
    (closureBracket.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 0)] : ℤ) = 1 := by
  decide

/-- Two circles that overlap, with a `crossPos` above a `crossNeg`, both followed clockwise,
for the legs `s = g + x`, `t = 1 + x`: the sum is `-2`.  The crossings are numbered in reading
order, so that the first one is the positive one. -/
theorem closureBracket.sum_pos_neg_sweedler :
    (closureBracket.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.g + Sweedler.x) (fun _ => 1 + Sweedler.x)
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] : ℤ) = -2 := by
  decide

/-- The same two circles with the `crossNeg` above the `crossPos`: the sum is `0`, so that the
sign of each crossing is read at that crossing, and not at the other one. -/
theorem closureBracket.sum_neg_pos_sweedler :
    (closureBracket.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.g + Sweedler.x) (fun _ => 1 + Sweedler.x)
      [[.max, .max], [.id, .crossNeg, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] : ℤ) = 0 := by
  decide

end Sweedler

/-! ### The scalar in a unimodular ribbon Hopf algebra -/

section General

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H] (G : Hˣ)
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- In a unimodular ribbon Hopf algebra of finite dimension over a field, with `G` the balancing
element, a left integral `σ` and base points, the scalar is the sum of the products of the
beads: the default does not occur. -/
theorem closureBracket.sliced_eq_sum (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam)
    {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs) :
    closureBracket.sliced lam G s t w gs = closureBracket.sum lam G s t w gs := by
  subst hR
  rw [closureBracket.sliced, if_pos ⟨inferInstance, ⟨v, hv, hG⟩, hU, hlam, hgs⟩]

/-- The empty diagram, with no component, has the scalar `1`. -/
theorem closureBracket.sliced_nil (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t [] [] = 1 := by
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide), closureBracket.sum_nil]

/-- The circle followed counterclockwise has the scalar `σ(1)`. -/
theorem closureBracket.sliced_circle_counterclockwise (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t [[.max], [.min]] [(0, false, 1)] = lam 1 := by
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_circle_counterclockwise]

/-- The circle followed clockwise has the scalar `σ(G⁻²)`. -/
theorem closureBracket.sliced_circle_clockwise (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t [[.max], [.min]] [(0, false, 0)] = lam ↑(G⁻¹ ^ 2) := by
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_circle_clockwise]

/-- The sliced curl with a `crossPos` has the scalar `σ(v⁻¹)`: the twist of the modules of a
ribbon Hopf algebra is the action of `v⁻¹`. -/
theorem closureBracket.sliced_curl_pos (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 3)] =
      lam (Ring.inverse v) := by
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_curl_pos_eq G lam s t (hG ▸ hv.isPivotalElem_balancingElement),
    bracket_curl_neg G _ s t hv hG hR, LinearMap.comp_apply,
    Hopf.antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]

/-- The sliced curl with a `crossNeg` has the scalar `σ(v)`. -/
theorem closureBracket.sliced_curl_neg (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 3)] =
      lam v := by
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_curl_neg_eq G lam s t (hG ▸ hv.isPivotalElem_balancingElement),
    bracket_curl_pos G _ s t hv hG hR, LinearMap.comp_apply, hv.antipode_eq]

/-- The curl whose small loop lies inside the large one: a large maximum, a small maximum under
it, a `crossNeg` of the two branches of the small loop, and two minima; the component is
followed from the right branch of the large maximum.  Its Whitney degree is `2`, it passes under
the crossing after two half-turns and over it after three, and the two branches run through the
crossing in opposite vertical directions: the scalar is `σ(v⁻¹)`, as for the curl with a
`crossPos`, so that the power `G ^ (W - 1)` and the half-turns fit. -/
theorem closureBracket.sliced_inner_curl (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t [[.max], [.id, .max, .id], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 1)] = lam (Ring.inverse v) := by
  have h := bracket_inner_curl G (lam ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, Hopf.antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq] at h
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_eq_bracket s t _ lam (hG ▸ hv.isPivotalElem_balancingElement), ← h]
  show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
    (fun i : Fin 1 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The second Reidemeister move.  Two overlapping circles, with a `crossNeg` above a `crossPos`,
both followed counterclockwise from their rightmost points: the scalar is `σ(1) σ(1)`, that of
two disjoint circles (through `Hennings.bracket_overlapping_circles`, whose code the word reads
with over and under exchanged). -/
theorem closureBracket.sliced_overlapping_circles (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossPos, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] = lam 1 * lam 1 := by
  have h := bracket_overlapping_circles G (lam ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, antipode_one] at h
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_eq_bracket s t _ lam (hG ▸ hv.isPivotalElem_balancingElement), ← h]
  show bracket _ G s t (m := 2) (n := 2) (fun c : Fin 2 => _) (fun i : Fin 2 => _)
    (fun i : Fin 2 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

end General

/-! ### The default -/

section Default

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (G : Hˣ) {ι : Type*} [Fintype ι]
  (lam : H →ₗ[k] k) (s t : ι → H)

/-- The scalar is `0` when the entrances are not base points of the word. -/
theorem closureBracket.sliced_of_not_isBasePoints {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)} (h : ¬ closureBracket.IsBasePoints w gs) :
    closureBracket.sliced lam G s t w gs = 0 := by
  rw [closureBracket.sliced, if_neg fun h' => h h'.2.2.2.2]

/-- The scalar is `0` when the Hopf algebra is not of finite dimension. -/
theorem closureBracket.sliced_of_not_finite (h : ¬ Module.Finite k H)
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sliced lam G s t w gs = 0 := by
  rw [closureBracket.sliced, if_neg fun h' => h h'.1]

/-- The scalar is `0` when the Hopf algebra is not unimodular. -/
theorem closureBracket.sliced_of_not_isUnimodular (h : ¬ Hopf.IsUnimodular k H)
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sliced lam G s t w gs = 0 := by
  rw [closureBracket.sliced, if_neg fun h' => h h'.2.2.1]

/-- The scalar is `0` when the linear form is not a left integral. -/
theorem closureBracket.sliced_of_not_isLeftIntegralOn (h : ¬ Hopf.IsLeftIntegralOn k lam)
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sliced lam G s t w gs = 0 := by
  rw [closureBracket.sliced, if_neg fun h' => h h'.2.2.2.1]

/-- The scalar is `0` when the legs are not those of a universal R-matrix. -/
theorem closureBracket.sliced_of_not_isUniversalRMatrix
    (h : ¬ Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j))
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sliced lam G s t w gs = 0 := by
  rw [closureBracket.sliced, if_neg]
  rintro ⟨-, ⟨v, hv, -⟩, -⟩
  exact h hv.toIsUniversalRMatrix

/-- The scalar is `0` when `G` is not a pivotal element: the balancing element of a ribbon
element is group-like and its conjugation is the square of the antipode. -/
theorem closureBracket.sliced_of_not_isPivotalElem (h : ¬ Hopf.IsPivotalElem k (G : H))
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sliced lam G s t w gs = 0 := by
  rw [closureBracket.sliced, if_neg]
  rintro ⟨-, ⟨v, hv, hG⟩, -⟩
  exact h (hG ▸ hv.isPivotalElem_balancingElement)

/-- A scalar other than `0` gives the conditions back: the Hopf algebra is of finite dimension
and unimodular, the legs are those of a universal R-matrix with a ribbon element whose balancing
element is `G`, the linear form is a left integral, the entrances are base points, and the
scalar is the sum of the products of the beads. -/
theorem closureBracket.sliced_ne_zero {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (h : closureBracket.sliced lam G s t w gs ≠ 0) :
    Module.Finite k H ∧
      (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
      Hopf.IsUnimodular k H ∧ Hopf.IsLeftIntegralOn k lam ∧ closureBracket.IsBasePoints w gs ∧
      closureBracket.sliced lam G s t w gs = closureBracket.sum lam G s t w gs := by
  unfold closureBracket.sliced at h ⊢
  split_ifs at h ⊢ with hc
  · exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, rfl⟩
  · exact absurd rfl h

/-- The scalar does not depend on the order in which the base points of the components are
listed. -/
theorem closureBracket.sliced_perm (w : List (List Elementary)) {gs gs' : List (ℕ × Bool × ℕ)}
    (h : gs.Perm gs') :
    closureBracket.sliced lam G s t w gs = closureBracket.sliced lam G s t w gs' :=
  closureBracket.sliced_congr G lam s t ⟨fun hb => hb.perm h, fun hb => hb.perm h.symm⟩
    fun _ _ _ _ => closureBracket.sum_perm G _ s t w h

end Default

/-! ### The source's setting -/

section ThreeModular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {ι : Type*} [Fintype ι]

/-- The source's setting gives the scalar back.  A finite-dimensional 3-modular Hopf algebra
with universal R-matrix `R = ∑ s j ⊗ t j` and balancing element `κ` is a unimodular ribbon Hopf
algebra, with the ribbon element `u κ⁻¹`: for a left integral `σ`, for `G = κ` and for base
points, the scalar is the sum of the products of the beads, and the default does not occur. -/
theorem closureBracket.sliced_eq_sum_of_isThreeModular {R : A ⊗[k] A} {κ : A}
    (hA : Hopf.IsThreeModular k R κ) (G : Aˣ) (hG : (G : A) = κ) {σ : A →ₗ[k] k}
    (hσ : Hopf.IsLeftIntegralOn k σ) (s t : ι → A) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs) :
    closureBracket.sliced σ G s t w gs = closureBracket.sum σ G s t w gs :=
  closureBracket.sliced_eq_sum G σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
    (hG.trans (Hopf.isRibbonElement_of_isThreeModular hA).2.symm) hR
    (Hopf.isUnimodular_of_isThreeModular hA) hσ hgs

/-- In the source's setting the curl with a `crossPos` has the scalar `σ(v⁻¹)` and the curl with
a `crossNeg` the scalar `σ(v)`, for the ribbon element `v = u κ⁻¹` of the 3-modular Hopf
algebra, written `u S(κ)`. -/
theorem closureBracket.sliced_curl_of_isThreeModular {R : A ⊗[k] A} {κ : A}
    (hA : Hopf.IsThreeModular k R κ) (G : Aˣ) (hG : (G : A) = κ) {σ : A →ₗ[k] k}
    (hσ : Hopf.IsLeftIntegralOn k σ) (s t : ι → A) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    closureBracket.sliced σ G s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 3)] =
        σ (Ring.inverse (Hopf.drinfeldElement k R * antipode k κ)) ∧
      closureBracket.sliced σ G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
        [(0, false, 3)] =
        σ (Hopf.drinfeldElement k R * antipode k κ) :=
  ⟨closureBracket.sliced_curl_pos G σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
      (hG.trans (Hopf.isRibbonElement_of_isThreeModular hA).2.symm) hR
      (Hopf.isUnimodular_of_isThreeModular hA) hσ,
    closureBracket.sliced_curl_neg G σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
      (hG.trans (Hopf.isRibbonElement_of_isThreeModular hA).2.symm) hR
      (Hopf.isUnimodular_of_isThreeModular hA) hσ⟩

end ThreeModular

/-! ### The Hopf link -/

section HopfLink

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H] (G : Hˣ)
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- The sliced Hopf link, two overlapping circles with two `crossNeg`, both followed
counterclockwise from their rightmost points: in a factorizable unimodular ribbon Hopf algebra
of finite dimension over a field, with a left integral `σ`, the scalar is `σ(v⁻¹) σ(v)`
(through `Hennings.bracket_hopf_link`, whose code the word reads with over and under
exchanged); the normalised scalar of this surgery diagram of the 3-sphere is `1`. -/
theorem closureBracket.sliced_hopf_link (hv : Hopf.IsRibbonElement k R v)
    (hF : Hopf.IsFactorizable k R)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket.sliced lam G s t
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] = lam (Ring.inverse v) * lam v := by
  have h := bracket_hopf_link G (lam ∘ₗ antipode k) s t hv hF
    (Hopf.isRightIntegralOn_comp_antipode_iff.2 hlam) hG hR
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hopf.antipode_ringInverse hv.isUnit_ribbon,
    hv.antipode_eq] at h
  rw [closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
    closureBracket.sum_eq_bracket s t _ lam (hG ▸ hv.isPivotalElem_balancingElement), ← h]
  show bracket _ G s t (m := 2) (n := 2) (fun c : Fin 2 => _) (fun i : Fin 2 => _)
    (fun i : Fin 2 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- Value.  The sliced Hopf link in the double of the group of order two: the group algebra of
`ℤ/2 × ℤ/2` with generators `a`, `b`, the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` written
with four pairs of legs, the ribbon element `v = ½ (1 + b + a - b a)`, the balancing element `1`
and the integral `σ` that reads the coefficient of the unit.  This Hopf algebra is unimodular,
ribbon and factorizable, and `σ(v⁻¹) = σ(v) = ½`: the scalar is `¼`, and the normalised scalar
of this surgery diagram of the 3-sphere is `1`. -/
theorem closureBracket.sliced_hopf_link_toric (𝕜 : Type*) [Field 𝕜] [Invertible (2 : 𝕜)] :
    closureBracket.sliced (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1
      ![(⅟2 : 𝕜) • (1 : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)), (⅟2 : 𝕜) • 1,
        (⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜, -((⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜)]
      ![1, Hopf.KleinFour.genB 𝕜, 1, Hopf.KleinFour.genB 𝕜]
      [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
      [(1, false, 2), (1, false, 3)] = ⅟2 * ⅟2 := by
  have hR : Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜) =
      ∑ j, (![(⅟2 : 𝕜) • (1 : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)), (⅟2 : 𝕜) • 1,
        (⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜, -((⅟2 : 𝕜) • Hopf.KleinFour.genA 𝕜)] : Fin 4 → _) j
        ⊗ₜ[𝕜] (![1, Hopf.KleinFour.genB 𝕜, 1, Hopf.KleinFour.genB 𝕜] : Fin 4 → _) j := by
    simp [Hopf.Bicharacter.rMatrix, Hopf.Bicharacter.tensor, Fin.sum_univ_four, smul_add,
      TensorProduct.smul_tmul', TensorProduct.neg_tmul, sub_eq_add_neg]
  have hS : Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) ∘ₗ antipode 𝕜 = Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) := by
    ext g
    simp [Hopf.coeffOne_single]
  have hG : (((1 : (MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))ˣ) : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))) =
      Hopf.balancingElement 𝕜
        (Hopf.Bicharacter.rMatrix 𝕜 (Hopf.KleinFour.genA 𝕜) (Hopf.KleinFour.genB 𝕜))
        ((⅟2 : 𝕜) • (1 + Hopf.KleinFour.genB 𝕜 + Hopf.KleinFour.genA 𝕜 -
          Hopf.KleinFour.genB 𝕜 * Hopf.KleinFour.genA 𝕜)) := by
    rw [Hopf.balancingElement_toric, Units.val_one]
  rw [closureBracket.sliced_eq_sum 1 _ _ _ Hopf.isRibbonElement_toric hG hR
    Hopf.isUnimodular_groupAlgebra Hopf.isLeftIntegralOn_coeffOne (by decide),
    closureBracket.sum_eq_bracket _ _ _ _
      (hG ▸ Hopf.isRibbonElement_toric.isPivotalElem_balancingElement),
    hS, ← bracket_hopf_link_toric 𝕜]
  show bracket _ _ _ _ (m := 2) (n := 2) (fun c : Fin 2 => _) (fun i : Fin 2 => _)
    (fun i : Fin 2 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

end HopfLink

/-! ### Base points and directions

The scalar does not see from which lower end, and in which direction, a component is followed:
for a left integral `σ` on a unimodular ribbon Hopf algebra of finite dimension over a field
with balancing element `G`, the right integral `λ = σ ∘ S` has `λ (x y) = λ (S² y x)`, which
moves the base point, and `λ (S x) = λ (G² x)`, which reverses the direction; outside these
algebras all the scalars compared are `0`. -/

section Entrances

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (G : Hˣ)
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H)

/-- Harmless choice (the direction).  The circle followed clockwise and the circle followed
counterclockwise have the same scalar, for all data on a Hopf algebra over a field:
`σ(G⁻²) = σ(1)` for a left integral `σ` on a unimodular ribbon Hopf algebra of finite dimension
with balancing element `G`. -/
theorem closureBracket.sliced_circle_directions :
    closureBracket.sliced lam G s t [[.max], [.min]] [(0, false, 0)] =
      closureBracket.sliced lam G s t [[.max], [.min]] [(0, false, 1)] := by
  refine closureBracket.sliced_congr G lam s t (by decide) fun _ hG _ hD => ?_
  have h := hD 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, antipode_one, antipode_one, mul_one,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, antipode_zpow hG] at h
  rw [closureBracket.sum_circle_clockwise, closureBracket.sum_circle_counterclockwise, h, inv_pow,
    ← zpow_natCast,
    zpow_neg]

/-- Harmless choice (base point and direction).  Each of the eight lower ends of the sliced curl
with a `crossNeg` is a base point, and the scalar is the same from all of them, for all data on
a Hopf algebra over a field: four of them follow the curl in the direction of the walk from the
lower right end of the first row, the other four in the reversed direction. -/
theorem closureBracket.sliced_curl_base_points :
    ∀ g ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (0, false, 0), (1, false, 0), (0, false, 1),
      (0, false, 2), (1, false, 1), (1, false, 2)],
      closureBracket.IsBasePoints [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [g] ∧
        closureBracket.sliced lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [g] =
          closureBracket.sliced lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
            [(0, false, 3)] := by
  intro g hg
  have hb : closureBracket.IsBasePoints
    [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [g] := by
    revert g
    decide
  exact ⟨hb, closureBracket.sliced_congr G lam s t (iff_of_true hb (by decide)) fun _ hG hT hD =>
    closureBracket.sum_curl_entrances G lam s t hG hT hD g hg⟩

/-- Harmless choice (base points and directions).  On the sliced Hopf link with two `crossNeg`
every pair of lower ends, one of the six on each component, is a pair of base points, and for
all thirty-six pairs the scalar is that of the link cut open, `Hennings.closureBracket`, for
all data on a Hopf algebra over a field: each component is followed clockwise from three of its
lower ends and counterclockwise from the other three. -/
theorem closureBracket.sliced_hopf_base_points :
    ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (1, false, 0), (2, false, 0), (0, false, 1), (1, false, 2),
        (2, false, 1)],
      ∀ g' ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (2, false, 3), (0, false, 2),
        (1, false, 1), (2, false, 2)],
      closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
          [g, g'] ∧
        closureBracket.sliced lam G s t
            [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] [g, g'] =
          closureBracket lam G s t
            [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id]] 2 := by
  have key : ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (1, false, 0), (2, false, 0), (0, false, 1),
        (1, false, 2), (2, false, 1)],
      ∀ g' ∈ [((0 : ℕ), false, (3 : ℕ)), (1, false, 3), (2, false, 3), (0, false, 2),
        (1, false, 1), (2, false, 2)],
      closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
          [g, g'] ∧
        closureBracket.sliced lam G s t
            [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] [g, g'] =
          closureBracket.sliced lam G s t
            [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
            [(1, false, 2), (1, false, 3)] := by
    intro g hg g' hg'
    have hb : closureBracket.IsBasePoints
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]] [g, g'] := by
      revert g g'
      decide
    exact ⟨hb, closureBracket.sliced_congr G lam s t (iff_of_true hb (by decide))
      fun _ hG hT hD => closureBracket.sum_hopf_entrances G lam s t hG hT hD g hg g' hg'⟩
  intro g hg g' hg'
  exact ⟨(key g hg g' hg').1, (key g hg g' hg').2.trans
    (key (2, false, 1) (by decide) (2, false, 3) (by decide)).2.symm⟩

/-- Harmless choice (the base point), for every word.  When one of the base points of a sliced
link diagram, `g`, is moved to another lower end `g'` on the walk around its component, the
entrances are base points again and the scalar is the same, for all data on a Hopf algebra
over a field. -/
theorem closureBracket.sliced_move_base_point {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂))
    (hg' : g'.2.1 = false) (hmem : g' ∈ Sliced.orbit w g) :
    closureBracket.IsBasePoints w (l₁ ++ g' :: l₂) ∧
      closureBracket.sliced lam G s t w (l₁ ++ g' :: l₂) =
        closureBracket.sliced lam G s t w (l₁ ++ g :: l₂) :=
  ⟨h.move hg' hmem, closureBracket.sliced_congr G lam s t (iff_of_true (h.move hg' hmem) h)
    fun _ hG hT _ => closureBracket.sum_move_base_point G lam s t hG hT h hg' hmem⟩

/-- Harmless choice (the direction), for every word.  When one of the base points of a sliced
link diagram, `g`, is replaced by a lower end `g'` that the walk around its component passes
downwards, so that this component is followed in the reversed direction, the entrances are
base points again and the scalar is the same, for all data on a Hopf algebra over a field. -/
theorem closureBracket.sliced_reverse_direction {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂))
    (hg' : g'.2.1 = false) (hmem : Sliced.cross g' ∈ Sliced.orbit w g) :
    closureBracket.IsBasePoints w (l₁ ++ g' :: l₂) ∧
      closureBracket.sliced lam G s t w (l₁ ++ g' :: l₂) =
        closureBracket.sliced lam G s t w (l₁ ++ g :: l₂) :=
  ⟨h.reverse hg' hmem, closureBracket.sliced_congr G lam s t (iff_of_true (h.reverse hg' hmem) h)
    fun _ hG hT hD => closureBracket.sum_reverse_direction G lam s t hG hT hD h hg' hmem⟩

end Entrances

/-! ### The link cut open: the closure of a bottom tangle

`Hennings.closureBracket` takes the link diagram cut open at one point of each component, a
sliced word `T` that draws a bottom tangle with `m` components, and evaluates the closed diagram
from the cut points. -/

section Closure

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H] (G : Hˣ)
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- In a unimodular ribbon Hopf algebra of finite dimension over a field, with `G` the balancing
element and a left integral `σ`, the scalar of the link cut open along a bottom tangle `T` with
`m` components is the sum of the products of the beads of the closed diagram, each component
being read from the end `2 j + 1` of `T`: these ends are base points, and the default does not
occur. -/
theorem closureBracket_eq_sum (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam)
    {T : List (List Elementary)} {m : ℕ} (hT : Sliced.IsBottomTangle T m) :
    closureBracket lam G s t T m =
      closureBracket.sum lam G s t (T ++ [List.replicate m Elementary.min])
        ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)) :=
  closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (closureBracket.isBasePoints_closure hT)

/-- The empty link, cut nowhere, has the scalar `1`. -/
theorem closureBracket_nil (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket lam G s t [] 0 = 1 := by
  rw [closureBracket_eq_sum G lam s t hv hG hR hU hlam (by decide)]
  show (∑ f : Fin 0 → ι, (1 : k)) = 1
  simp

/-- The circle, cut open to a cap: the closed diagram is `max` over `min`, followed
counterclockwise, and the scalar is `σ(1)`. -/
theorem closureBracket_cap (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket lam G s t [[.max]] 1 = lam 1 :=
  closureBracket.sliced_circle_counterclockwise G lam s t hv hG hR hU hlam

/-- The Hopf link cut open to two caps that clasp, with two `crossNeg`: in a factorizable
unimodular ribbon Hopf algebra with a left integral `σ` the scalar is `σ(v⁻¹) σ(v)`. -/
theorem closureBracket_clasp (hv : Hopf.IsRibbonElement k R v) (hF : Hopf.IsFactorizable k R)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket lam G s t [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id]] 2 =
      lam (Ring.inverse v) * lam v :=
  ((closureBracket.sliced_hopf_base_points G lam s t (1, false, 2) (by decide) (1, false, 3)
    (by decide)).2).symm.trans (closureBracket.sliced_hopf_link G lam s t hv hF hG hR hU hlam)

/-- The second Reidemeister move on the link cut open: two caps that overlap with a `crossNeg`
above a `crossPos` have the scalar `σ(1) σ(1)` of two caps side by side. -/
theorem closureBracket_overlapping_caps (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket lam G s t [[.max, .max], [.id, .crossNeg, .id], [.id, .crossPos, .id]] 2 =
        lam 1 * lam 1 ∧
      closureBracket lam G s t [[.max, .max]] 2 = lam 1 * lam 1 := by
  constructor
  · have h1 := (closureBracket.sliced_move_base_point G lam s t
      (w := [[.max, .max], [.id, .crossNeg, .id], [.id, .crossPos, .id], [.min, .min]])
      (l₁ := []) (l₂ := [(2, false, 3)]) (g := (2, false, 1)) (g' := (1, false, 2))
      (by decide) rfl (by decide)).2
    have h2 := (closureBracket.sliced_move_base_point G lam s t
      (w := [[.max, .max], [.id, .crossNeg, .id], [.id, .crossPos, .id], [.min, .min]])
      (l₁ := [(1, false, 2)]) (l₂ := []) (g := (2, false, 3)) (g' := (1, false, 3))
      (by decide) rfl (by decide)).2
    exact (h1.symm.trans h2.symm).trans
      (closureBracket.sliced_overlapping_circles G lam s t hv hG hR hU hlam)
  · rw [closureBracket_eq_sum G lam s t hv hG hR hU hlam (by decide)]
    show (∑ f : Fin 0 → ι, lam (1 * ↑(G ^ ((1 : ℤ) - 1))) * (lam (1 * ↑(G ^ ((1 : ℤ) - 1))) * 1)) =
      _
    simp

omit [Module.Finite k H] in
/-- Harmless choice (the cut points), for every link cut open.  Let the sliced word `T` draw a
bottom tangle with `m` components, and choose on each component of the closed diagram a lower
end of a row: `gs[i]` on the `i`-th component, an end that the walk from the `i`-th cut point,
the end `2 i + 1` of `T`, passes upwards or downwards.  Then these ends are base points of the
closed diagram, and its scalar read from them is `Hennings.closureBracket`, the scalar read from
the cut points, for all data on a Hopf algebra over a field. -/
theorem closureBracket_move_cut {T : List (List Elementary)} {m : ℕ}
    (hT : Sliced.IsBottomTangle T m) {gs : List (ℕ × Bool × ℕ)} (hlen : gs.length = m)
    (hgs : ∀ (i : ℕ) (hi : i < gs.length), gs[i].2.1 = false ∧
      (gs[i] ∈ Sliced.orbit (Sliced.closure T m) (T.length - 1, false, 2 * i + 1) ∨
        Sliced.cross gs[i] ∈
          Sliced.orbit (Sliced.closure T m) (T.length - 1, false, 2 * i + 1))) :
    closureBracket.IsBasePoints (Sliced.closure T m) gs ∧
      closureBracket.sliced lam G s t (Sliced.closure T m) gs = closureBracket lam G s t T m := by
  have key : ∀ j ≤ m, closureBracket.IsBasePoints (Sliced.closure T m)
        (gs.take j ++ ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)).drop j) ∧
      closureBracket.sliced lam G s t (Sliced.closure T m)
        (gs.take j ++ ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)).drop j) =
          closureBracket lam G s t T m := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨closureBracket.isBasePoints_closure hT, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨hb, he⟩ := ih (by omega)
      have hjg : j < gs.length := by omega
      have hjc : j < ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)).length := by
        rw [List.length_map, List.length_range]
        omega
      rw [List.drop_eq_getElem_cons hjc, List.getElem_map, List.getElem_range] at hb he
      rw [List.take_succ_eq_append_getElem hjg, List.append_assoc, List.singleton_append]
      obtain ⟨hf, hmem | hmem⟩ := hgs j hjg
      · obtain ⟨hb', he'⟩ := closureBracket.sliced_move_base_point G lam s t hb hf hmem
        exact ⟨hb', he'.trans he⟩
      · obtain ⟨hb', he'⟩ := closureBracket.sliced_reverse_direction G lam s t hb hf hmem
        exact ⟨hb', he'.trans he⟩
  have h := key m le_rfl
  have h3 : gs.take m = gs := by rw [← hlen, List.take_length]
  have h4 : ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)).drop m = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_map, List.length_range])
  rwa [h3, h4, List.append_nil] at h

/-- The curl cut open, in general.  The curl is a bottom tangle with one component, whether its
loop is closed by a minimum to the left or to the right of the crossing; in a unimodular ribbon
Hopf algebra of finite dimension over a field, with `G` the balancing element and a left
integral `σ`, its scalar is `σ(v⁻¹)` with a `crossPos` and `σ(v)` with a `crossNeg`, for both
cuts: the twist of the modules is the action of `v⁻¹`.  Cut at the left, the component passes
over a `crossPos` and then under it; cut at the right, it is read in the other direction. -/
theorem closureBracket_curl (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hlam : Hopf.IsLeftIntegralOn k lam) :
    closureBracket lam G s t [[.max, .max], [.id, .crossPos, .id], [.min, .id, .id]] 1 =
        lam (Ring.inverse v) ∧
      closureBracket lam G s t [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 =
        lam (Ring.inverse v) ∧
      closureBracket lam G s t [[.max, .max], [.id, .crossNeg, .id], [.min, .id, .id]] 1 =
        lam v ∧
      closureBracket lam G s t [[.max, .max], [.id, .crossNeg, .id], [.id, .id, .min]] 1 =
        lam v := by
  have hP := hG ▸ hv.isPivotalElem_balancingElement
  have hn := bracket_curl_neg G (lam ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, Hopf.antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq] at hn
  have hp := bracket_curl_pos G (lam ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, hv.antipode_eq] at hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closureBracket_eq_sum G lam s t hv hG hR hU hlam (by decide),
      closureBracket.sum_eq_bracket s t _ lam hP, ← hn]
    show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
      (fun i : Fin 1 => _) = _
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  · rw [← (closureBracket_move_cut G lam s t
      (T := [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]) (m := 1)
      (gs := [(0, false, 3)]) (by decide) rfl (by decide)).2,
      closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
      closureBracket.sum_eq_bracket s t _ lam hP, ← hn]
    show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
      (fun i : Fin 1 => _) = _
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  · rw [closureBracket_eq_sum G lam s t hv hG hR hU hlam (by decide),
      closureBracket.sum_eq_bracket s t _ lam hP, ← hp]
    show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
      (fun i : Fin 1 => _) = _
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  · rw [← (closureBracket_move_cut G lam s t
      (T := [[.max, .max], [.id, .crossNeg, .id], [.id, .id, .min]]) (m := 1)
      (gs := [(0, false, 3)]) (by decide) rfl (by decide)).2,
      closureBracket.sliced_eq_sum G lam s t hv hG hR hU hlam (by decide),
      closureBracket.sum_eq_bracket s t _ lam hP, ← hp]
    show bracket _ G s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
      (fun i : Fin 1 => _) = _
    congr 1 <;> funext i <;> fin_cases i <;> rfl

omit [Module.Finite k H] in
/-- Default: a word that does not draw a bottom tangle.  The curl cut at two points of its one
component, a word whose two arcs join the ends `0`, `2` and `1`, `3`, gets the scalar `0` with
`m = 2`: the ends `1` and `3` lie on one component of the closed diagram.  So does the cap with
`m = 0`, whose closure has a loose end. -/
theorem closureBracket_of_not_bottomTangle :
    closureBracket lam G s t [[.max, .max], [.id, .crossPos, .id]] 2 = 0 ∧
      closureBracket lam G s t [[.max]] 0 = 0 ∧
      closureBracket lam G s t [[.max, .max]] 1 = 0 :=
  ⟨closureBracket.sliced_of_not_isBasePoints G lam s t (by decide),
    closureBracket.sliced_of_not_isBasePoints G lam s t (by decide),
    closureBracket.sliced_of_not_isBasePoints G lam s t (by decide)⟩

/-- The source's setting gives the scalar back.  In a finite-dimensional 3-modular Hopf algebra
with universal R-matrix `R = ∑ s j ⊗ t j` and balancing element `κ`, for a left integral `σ`,
for `G = κ` and for a bottom tangle `T`, the scalar is the sum of the products of the beads of
the closed diagram: the default does not occur. -/
theorem closureBracket_eq_sum_of_isThreeModular {R : H ⊗[k] H} {κ : H}
    (hA : Hopf.IsThreeModular k R κ) (hG : (G : H) = κ) (hσ : Hopf.IsLeftIntegralOn k lam)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j) {T : List (List Elementary)} {m : ℕ}
    (hT : Sliced.IsBottomTangle T m) :
    closureBracket lam G s t T m =
      closureBracket.sum lam G s t (T ++ [List.replicate m Elementary.min])
        ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)) :=
  closureBracket_eq_sum G lam s t (Hopf.isRibbonElement_of_isThreeModular hA).1
    (hG.trans (Hopf.isRibbonElement_of_isThreeModular hA).2.symm) hR
    (Hopf.isUnimodular_of_isThreeModular hA) hσ hT

end Closure

/-! ### The source's kind: Nichols' Hopf algebra `E(2)` over a field

Over a field in which `2` is invertible, `E(2)` with the R-matrix `R_s`, `s ≠ 0`, and `κ = c` is
a 3-modular Hopf algebra that is neither semisimple nor factorizable; the scalars of the two
curls differ there. -/

section SourceKind

open Hopf

/-- The source's kind.  Over a field `k` with `2 h = 1` and for `s ≠ 0`, Nichols' Hopf algebra
`E(2)` with the R-matrix `R_s`, whose eight legs are `h • rLegFst s j` and `rLegSnd j`, and with
`κ = c` is 3-modular; its ribbon element is `v = 1 - s xy`, with `v⁻¹ = 1 + s xy`, and the
coordinate `σ` along `xy` is a left integral.  The curl cut open has the scalar `σ(v) = -s`
with a `crossNeg` and `σ(v⁻¹) = s` with a `crossPos`: the two signs of the crossing are told
apart, as `2 s ≠ 0`. -/
theorem closureBracket_curl_nicholsTwo_of_field {k : Type*} [Field k] {h s : k}
    (hh : 2 * h = 1) (hs : s ≠ 0) :
    IsThreeModular k (∑ j, (h • NicholsTwo.rLegFst s j) ⊗ₜ[k] NicholsTwo.rLegSnd j)
        (NicholsTwo.c : NicholsTwo k) ∧
      closureBracket (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossNeg, .id], [.id, .id, .min]] 1 = -s ∧
      closureBracket (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 = s := by
  have hinv : Ring.inverse ((1 : NicholsTwo k) - s • NicholsTwo.xy) = 1 + s • NicholsTwo.xy :=
    Ring.inverse_unit (⟨1 - s • NicholsTwo.xy, 1 + s • NicholsTwo.xy,
      by rw [NicholsTwo.one_sub_smul_xy_mul, NicholsTwo.one_add_smul_xy_mul_one_sub],
      NicholsTwo.one_add_smul_xy_mul_one_sub s⟩ : (NicholsTwo k)ˣ)
  have hc := closureBracket_curl (NicholsTwo.cUnit : (NicholsTwo k)ˣ) NicholsTwo.coeffXYLin
    (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
    (NicholsTwo.isRibbonElement_rMatrix hh s) (NicholsTwo.balancingElement_rMatrix hh s).symm
    (NicholsTwo.rMatrix_eq_sum h s) NicholsTwo.isUnimodular
    NicholsTwo.isLeftIntegralOn_coeffXYLin
  refine ⟨NicholsTwo.rMatrix_eq_sum h s ▸ isThreeModular_nicholsTwo hh hs, ?_, ?_⟩
  · rw [hc.2.2.2]
    simp
  · rw [hc.2.1, hinv]
    simp

end SourceKind

/-! ### Nichols' Hopf algebra `E(2)` over the field with three elements

`E(2)` with the R-matrix `R_1`, whose eight legs are `2 • rLegFst 1 j` and `rLegSnd j`, is a
unimodular ribbon Hopf algebra with ribbon element `v = 1 - xy`, balancing element `c` and left
integral `σ` the coordinate along `xy`; it is not triangular, `σ(v) = -1 = 2` and
`σ(v⁻¹) = 1`. -/

section NicholsTwo

open Hopf

/-- The curl with a `crossPos` has the scalar `σ(v⁻¹) = 1` and the curl with a `crossNeg` has
the scalar `σ(v) = 2`, from the lower end of the right strand. -/
theorem closureBracket.sliced_curl_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = 1 ∧
      closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  constructor <;>
  · rw [closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

/-- Base point and direction do not matter on the curl with a `crossPos`: from the lower end of
its left strand, where it is followed in the other direction, and from the two lower ends of
its crossing, the scalar is `σ(v⁻¹) = 1` again. -/
theorem closureBracket.sliced_curl_nicholsTwo_base_points :
    ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (1, false, 1), (1, false, 2)],
      closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [g] = 1 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
  · rw [closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

/-- The curl with its loop inside and a `crossPos`, of writhe `-1`, has the scalar `σ(v) = 2` in
both directions. -/
theorem closureBracket.sliced_inner_curl_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]] [(0, false, 1)] = 2 ∧
      closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]] [(0, false, 0)] = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  constructor <;>
  · rw [closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

set_option maxRecDepth 8000 in
/-- The sliced Hopf link with two `crossPos` has the scalar `σ(v⁻¹) σ(v) = 2`, both components
being followed counterclockwise from their rightmost points. -/
theorem closureBracket.sliced_hopf_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(1, false, 2), (1, false, 3)] = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  rw [closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
    NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
  decide

set_option maxRecDepth 8000 in
/-- Base points and directions do not matter on the sliced Hopf link: with both components
clockwise from the left ends of the maxima, both counterclockwise from their right ends, or one
in each direction, the scalar is `2` again. -/
theorem closureBracket.sliced_hopf_nicholsTwo_base_points :
    ∀ gs ∈ [[((0 : ℕ), false, (0 : ℕ)), (0, false, 2)], [(0, false, 1), (0, false, 3)],
        [(0, false, 0), (0, false, 3)]],
      closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]] gs = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  intro gs hgs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl | rfl <;>
  · rw [closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

/-- The curl cut open to a bottom tangle with one component, its loop closed by a minimum to
the right or to the left of the crossing: with a `crossPos` the scalar is `σ(v⁻¹) = 1`, with a
`crossNeg` it is `σ(v) = 2`. -/
theorem closureBracket_curl_nicholsTwo :
    closureBracket (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] 1 = 1 ∧
      closureBracket (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.min, .id, .id]] 1 = 1 ∧
      closureBracket (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossNeg, .id], [.id, .id, .min]] 1 = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [closureBracket, closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

set_option maxRecDepth 8000 in
/-- The Hopf link cut open to two caps that clasp, with two `crossPos`: the scalar is
`σ(v⁻¹) σ(v) = 2`. -/
theorem closureBracket_clasp_nicholsTwo :
    closureBracket (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]] 2 = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  rw [closureBracket, closureBracket.sliced, if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular,
    NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
  decide

/-- Default: an upper end is not a base point.  Followed from the upper left end of the row of
its crossing, the curl gets the scalar `0`, although the sum of the products of the beads along
that walk is `1`. -/
theorem closureBracket.sliced_upper_end_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(1, true, 0)] = 0 :=
  closureBracket.sliced_of_not_isBasePoints _ _ _ _ (by decide)

/-- Default: every component needs its base point.  The sliced Hopf link with one entrance gets
the scalar `0`, although the sum of the products of the beads along that one walk is `1`. -/
theorem closureBracket.sliced_hopf_one_entrance_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0)] = 0 :=
  closureBracket.sliced_of_not_isBasePoints _ _ _ _ (by decide)

/-- Default: two entrances on one component of the sliced Hopf link, in the same direction or in
opposite directions, get the scalar `0`, although the sums along these walks are `2`. -/
theorem closureBracket.sliced_hopf_same_component_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0), (1, false, 0)] = 0 ∧
      closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0), (1, false, 2)] = 0 :=
  ⟨closureBracket.sliced_of_not_isBasePoints _ _ _ _ (by decide),
    closureBracket.sliced_of_not_isBasePoints _ _ _ _ (by decide)⟩

/-- Default: the counit of `E(2)` is not a left integral, and with it the circle gets the
scalar `0` and not the counit of `1`. -/
theorem closureBracket.sliced_counit_nicholsTwo :
    closureBracket.sliced (Coalgebra.counit : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max], [.min]] [(0, false, 1)] = 0 := by
  refine closureBracket.sliced_of_not_isLeftIntegralOn _ _ _ _ (fun h => ?_) _ _
  have h1 := h (NicholsTwo.c : NicholsTwo (ZMod 3))
  rw [NicholsTwo.isGroupLikeElem_c.comul_eq_tmul_self, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul] at h1
  have h2 := congrArg NicholsTwo.coeffOne h1
  revert h2
  decide

/-- Default: `1` is not the balancing element of `E(2)`, whose antipode is not an involution,
and with `1` in place of `G = c` the sliced Hopf link gets the scalar `0`, although the sum of
the products of the beads is `2`. -/
theorem closureBracket.sliced_one_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (1 : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] = 0 := by
  refine closureBracket.sliced_of_not_isPivotalElem _ _ _ _ (fun h => ?_) _ _
  refine NicholsTwo.antipode_antipode_x_ne (R := ZMod 3) (by decide) ?_
  rw [h.antipode_antipode]
  simp

/-- Default: the single pair of legs `cxy ⊗ 1` is not a universal R-matrix of `E(2)`, and with
it the curl gets the scalar `0`, although the sum of the products of the beads is `1`. -/
theorem closureBracket.sliced_not_rMatrix_nicholsTwo :
    closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun _ : Fin 1 => NicholsTwo.cxy) (fun _ => 1)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = 0 := by
  refine closureBracket.sliced_of_not_isUniversalRMatrix _ _ _ _ (fun h => ?_) _ _
  have h1 := h.lid_counit_rTensor
  rw [Fin.sum_univ_one, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  have h2 := congrArg NicholsTwo.coeffOne h1
  revert h2
  simp

/-- Default: Sweedler's Hopf algebra with its R-matrix `R_1`, ribbon element `1`, balancing
element `g` and left integral the coordinate along `x` is not unimodular, and already the empty
diagram gets the scalar `0` and not `1`. -/
theorem closureBracket.sliced_nil_sweedler :
    closureBracket.sliced (Sweedler.coeffXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (Sweedler.gUnit : (Sweedler (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • Sweedler.rLegFst 1 j) Sweedler.rLegSnd [] [] = 0 :=
  closureBracket.sliced_of_not_isUnimodular _ _ _ _
    (sweedler_not_isUnimodular (ZMod 3) (by decide)) _ _

/-- Default: infinite dimension.  The Laurent polynomials over Sweedler's Hopf algebra are not a
finite module over the field with three elements.  They have no nonzero integral in them, so
that they are unimodular; with the R-matrix `R_1`, the ribbon element `1` and the balancing
element `g` of Sweedler's Hopf algebra they are a ribbon Hopf algebra; the coordinate along `x`
of the constant coefficient is a left integral on them; and the empty diagram has no base
point.  The sum of the products of the beads of the empty link is `1` there, and its scalar is
the default `0`: finite dimension is the only condition that fails. -/
theorem closureBracket_nil_sweedler_laurent :
    ¬ Module.Finite (ZMod 3) (LaurentPolynomial (Sweedler (ZMod 3))) ∧
      (∃ v : LaurentPolynomial (Sweedler (ZMod 3)),
        Hopf.IsRibbonElement (ZMod 3)
            (∑ j, LaurentPolynomial.C ((2 : ZMod 3) • Sweedler.rLegFst 1 j) ⊗ₜ[ZMod 3]
              LaurentPolynomial.C (Sweedler.rLegSnd j)) v ∧
          ((Sweedler.gLaurentUnit : (LaurentPolynomial (Sweedler (ZMod 3)))ˣ) :
              LaurentPolynomial (Sweedler (ZMod 3))) =
            Hopf.balancingElement (ZMod 3)
              (∑ j, LaurentPolynomial.C ((2 : ZMod 3) • Sweedler.rLegFst 1 j) ⊗ₜ[ZMod 3]
                LaurentPolynomial.C (Sweedler.rLegSnd j)) v) ∧
      Hopf.IsUnimodular (ZMod 3) (LaurentPolynomial (Sweedler (ZMod 3))) ∧
      Hopf.IsLeftIntegralOn (ZMod 3)
        ((Sweedler.coeffXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3) ∘ₗ Hopf.laurentCoeffZero) ∧
      closureBracket.sum
        ((Sweedler.coeffXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3) ∘ₗ Hopf.laurentCoeffZero)
        (Sweedler.gLaurentUnit : (LaurentPolynomial (Sweedler (ZMod 3)))ˣ)
        (fun j => LaurentPolynomial.C ((2 : ZMod 3) • Sweedler.rLegFst 1 j))
        (fun j => LaurentPolynomial.C (Sweedler.rLegSnd j)) [] [] = 1 ∧
      closureBracket
        ((Sweedler.coeffXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3) ∘ₗ Hopf.laurentCoeffZero)
        (Sweedler.gLaurentUnit : (LaurentPolynomial (Sweedler (ZMod 3)))ˣ)
        (fun j => LaurentPolynomial.C ((2 : ZMod 3) • Sweedler.rLegFst 1 j))
        (fun j => LaurentPolynomial.C (Sweedler.rLegSnd j)) [] 0 = 0 :=
  ⟨Hopf.not_finite_laurentPolynomial,
    Sweedler.exists_isRibbonElement_sum_laurent (k := ZMod 3) (h := 2) (by decide) 1,
    Hopf.isUnimodular_laurentPolynomial,
    Sweedler.isLeftIntegralOn_coeffXLin_comp_laurentCoeffZero,
    closureBracket.sum_nil _ _ _ _,
    closureBracket.sliced_of_not_finite _ _ _ _ Hopf.not_finite_laurentPolynomial _ _⟩

end NicholsTwo

end Hennings
