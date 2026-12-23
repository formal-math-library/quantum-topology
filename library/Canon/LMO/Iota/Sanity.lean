import Canon.LMO.Iota
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.Vogel
import Canon.Lemmas.LMO.CodePartner
import Canon.Lemmas.LMO.ForestFive
import Canon.Lemmas.LMO.ForestRelations
import Canon.Lemmas.LMO.IotaBaseChange
import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.LMO.TreeClosure
import Canon.Lemmas.LMO.TreeRelations

/-!
# Tests for the map `ι_n` of Le, Murakami and Ohtsuki

* The formula on Gauss codes, in which a circle without vertices counts as a parameter `δ`: for
  `n = 1` the circle with one chord `Θ` goes to `δ` times the empty graph, that is to the circle
  without vertices; with polynomial coefficients and `δ` the variable the circle is kept, as in
  the source. For `n = 2` the diagram `Θ` goes to zero, since `T_2^2 = 0`; the circle without
  chords goes to zero for `n ≥ 1`.
  On a Gauss code every place has a partner, so that the formula is the closure of the elements
  `T_m^n` along the chords and never its default value.
* The four-term relations: the formula on chord diagrams vanishes on them, for any numbers of
  circles and of chords (Propositions 2.6, 2.7 and 2.8 of the source); this is what the
  definition of the map rests on.
* The map `ι_n` on the space of chord diagrams, in which a circle without vertices is `-2n`
  (the relation `O_n` of the source): it is given on the class of a diagram by the mean of the
  formula over the codes of the diagram, and by the formula on any one Gauss code of the
  diagram: the starting points on the circles do not matter, since the formula takes the same
  value when the words of a code are rotated (Proposition 2.6). So without circles the empty
  diagram goes to the empty graph; on one circle the diagram without chords goes to zero, the
  diagram `Θ` goes to `-2` times the empty graph for `n = 1` and to zero for `n = 2`, and for
  `n = 1` a diagram with two chords goes to a combination of graphs with two trivalent vertices:
  two crossing chords go to `-1/3` times the theta graph and two chords side by side to `1/6`
  times the theta graph.
* The map that keeps the circles, followed by the relation `O_n` of the source: with polynomial
  coefficients and the variable `X` as the value of a circle without vertices, every circle that
  arises is kept: for `n = 1` the diagram `Θ` goes to the circle `X`, a free symbol. Putting
  `-2n` for `X` in the value on any chord diagram, for any `n` and any number of circles, gives
  the value of the map `ι_n`.
* The map for `n = 2` on one circle: a diagram with fewer than two chords goes to zero, and
  both diagrams with two chords go to `8` times the empty graph: the circle is replaced by the
  three ways of joining its four feet in pairs by two edges, which close up to two circles, to
  one and to one, and `(-4)² + 2 · (-4) = 8`. With the value `-2` of the relation `O_1` in place
  of `-4` they would go to zero: the value of a circle depends on `n`. In general `ι_n` kills the
  diagrams with fewer than `n` chords for each circle.
* Two circles, for `n = 1`: one chord joining them goes to zero, and two chords joining them go
  to `-2` times the empty graph, the two edges that replace the circles closing up with the two
  chords to one circle without vertices. Three chords joining them: each circle is replaced by
  `T_3`, one half of a tripod, and the two tripods are joined to `1/4` times the theta graph when
  the chords are met in opposite orders along the two circles (the picture in the plane without
  crossings) and to `-1/4` times the theta graph when they are met in the same order; the two
  values differ in characteristic zero, so the order of the feet along a circle matters.
* The elements that replace one circle, `LMO.iota.forestCircles R n [m]`: this is `T_m^n`, zero
  for `m < 2n`; for `n = 1` it is `T_m`, with the values of Figure 13 of the source, `T_2` an
  edge, `T_3` one half of the tripod and `T_4` a combination of the two trees `T_τ` with four
  legs. It is invariant under rotating its legs, and `T_m` changes by the sign `(-1)^m` when the
  order of its legs is reversed (Proposition 2.6); exchanging two neighbouring legs changes
  `T_m` by `T_{m-1}` with one more trivalent vertex (Proposition 2.7), and `T_m^n` by `T_{m-1}^n`
  with one more trivalent vertex (Proposition 2.8). `T_4^2` is the sum of the three ways of
  joining four legs in pairs, and `T_5^2` is one half of the sum of the ten graphs made of an
  edge on two of the five legs and a tripod on the other three (Figure 14 of the source).
-/

noncomputable section

namespace LMO

namespace IotaSanity

open Jacobi ChordDiagram

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Example. In the word `0 1 0 1` of two crossing chords the second place and the fourth carry
the same chord. -/
theorem partner_cross : partner ![0, 1, 0, 1] 1 = 3 := by decide

/-- Example. A letter that occurs once has no partner. -/
theorem partner_single : partner ![0, 1, 0] 1 = 1 := by decide

/-- Value. The formula gives the empty graph on the code without circles. -/
theorem code_empty (δ : R) (n : ℕ) (w : Fin 0 → List ℕ) : iota.code R δ n w = 1 :=
  iota.code_empty R δ n w

/-- Property. For one circle with `m` feet the element glued to the feet is `T_m^n`. -/
theorem forestCircles_single (n m : ℕ) : iota.forestCircles R n [m] = forest R n (Fin m) :=
  iota.forestCircles_single R n m

/-- Value. For `n = 1` the formula sends the circle with one chord, the diagram `Θ`, to `δ`
times the empty graph: the circle is replaced by `T_2`, an edge, which closes the chord up to a
circle without vertices, and this circle counts `δ`. -/
theorem code_theta (δ : R) : iota.code R δ 1 ![[0, 0]] = δ • 1 :=
  iota.code_theta R δ

/-- Value. With polynomial coefficients and the variable `X` as the value of a circle without
vertices, the circle is kept as a symbol, as in the source: the formula for `n = 1` sends the
diagram `Θ` to the circle `X`. -/
theorem code_theta_X :
    iota.code (Polynomial ℚ) Polynomial.X 1 ![[0, 0]] = (Polynomial.X : Polynomial ℚ) • 1 :=
  iota.code_theta (Polynomial ℚ) Polynomial.X

/-- Value. With the relation `O_1` of the source, a circle without vertices being `-2`, the
formula for `n = 1` sends the diagram `Θ` to `-2` times the empty graph. -/
theorem code_theta_neg_two : iota.code R (-2) 1 ![[0, 0]] = (-2 : R) • 1 :=
  iota.code_theta R (-2)

/-- Value. For `n = 2` the formula sends the circle with one chord to zero: two feet cannot be
divided into two groups of at least two, so `T_2^2 = 0`. -/
theorem code_theta_two (δ : R) : iota.code R δ 2 ![[0, 0]] = 0 := by
  rw [iota.code_eq R δ 2 _ [[0, 0]] rfl, dif_pos (by decide)]
  have h0 : iota.forestCircles R 2 (List.map List.length [[0, 0]]) = 0 := by
    change iota.forestCircles R 2 [2] = _
    rw [iota.forestCircles_single, forest_eq_zero R 2 (Fin 2) (by simp)]
    rfl
  rw [h0, map_zero, map_zero]

/-- Value. For `n ≥ 1` the formula sends the circle without chords to zero: `T_0^n = 0`. -/
theorem code_circle (δ : R) (n : ℕ) :
    iota.code R δ (n + 1) (fun _ : Fin 1 => ([] : List ℕ)) = 0 :=
  iota.code_circle R δ n

/-- Value. A word in which a chord is named once is not a Gauss code, and the formula gives
zero. -/
theorem code_not_code (δ : R) (n : ℕ) : iota.code R δ n ![[0, 1, 0]] = 0 := by
  rw [iota.code_eq R δ n _ [[0, 1, 0]] rfl, dif_neg (by decide)]

/-- Property. On a Gauss code the formula does not take its default value: every place has a
partner, the other foot of its chord, so that no leg is left, and the value is the closure along
the chords of the elements `T_m^n` that replace the circles. -/
theorem code_of_isCode (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) (h : IsCode w) :
    iota.code R δ n w =
      Space.relabelLegs R (noLegs _ (partner_ne_of_isCode w h))
        (Space.contract R δ (partner (letters (List.ofFn w))) (partner_partner _)
          (iota.forestCircles R n ((List.ofFn w).map List.length))) := by
  rw [iota.code_eq R δ n w _ rfl, dif_pos (partner_ne_of_isCode w h)]
  rfl

/-- Non-example. With the relation `O_1` the circle with one chord does not go to the empty
graph: the map does not just remove the circle. -/
theorem code_theta_ne_one [Nontrivial R] : iota.code R (-2) 1 ![[0, 0]] ≠ 1 := by
  rw [code_theta]
  intro h
  have h2 := congrArg (aug R) h
  rw [map_smul, aug_one, smul_eq_mul, mul_one] at h2
  have h3 : (algebraMap ℚ R) (-2) = (algebraMap ℚ R) 1 := by
    rw [map_neg, map_ofNat, map_one]
    exact h2
  have := (algebraMap ℚ R).injective h3
  norm_num at this

/-- Property (Propositions 2.6, 2.7 and 2.8 of the source). The formula on the combinations of
chord diagrams vanishes on the four-term relations, whatever the numbers of circles and of chords
and whatever the value of a circle without vertices: the elements `T_m^n` are invariant under
rotating their legs, and exchanging two neighbouring legs changes them by `T_{m-1}^n` with one
more trivalent vertex. -/
theorem respects (δ : R) (n k : ℕ) :
    ChordDiagram.fourTerm R k ≤ LinearMap.ker (iota.free R δ n k) :=
  iota.respects R δ n k

/-- Property. The map `ι_n` sends the class of a chord diagram `D` to the mean of the values of
the formula on the codes of `D`, a circle without vertices counting `-2n`. -/
theorem iota_of (n k : ℕ) (D : OnCircles k) :
    iota R n k (ChordDiagram.Space.of R D) =
      algebraMap ℚ R (1 / D.1.card) • ∑ w ∈ D.1, iota.code R (-2 * (n : R)) n w :=
  LMO.iota_of R (-2 * (n : R)) n k D

/-- Property. The map `ι_n` sends the class of the chord diagram with Gauss code `w` to the
value of the formula on `w`, whichever code of the diagram is read: the value does not depend on
the starting points on the circles, nor on the names of the chords. -/
theorem iota_of_mk (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) (h : IsCode w) :
    iota R n k (ChordDiagram.Space.of R (OnCircles.mk w h)) = iota.code R (-2 * (n : R)) n w :=
  LMO.iota_of_mk R (-2 * (n : R)) n w h

/-- Property. For every chord diagram `D` and every one of its standard codes `w`, the map `ι_n`
sends the class of `D` to the value of the formula on `w`: the mean by which the map is defined
is a mean of equal terms, so that the choice of the starting points on the circles is harmless. -/
theorem iota_of_mem (n k : ℕ) (D : OnCircles k) {w : Fin k → List ℕ} (hw : w ∈ D.1) :
    iota R n k (ChordDiagram.Space.of R D) = iota.code R (-2 * (n : R)) n w := by
  obtain ⟨S, w₀, h₀, rfl⟩ := D
  have h1 : iota.code R (-2 * (n : R)) n w = iota.code R (-2 * (n : R)) n w₀ := by
    rw [iota.code_eq_codeList, iota.code_eq_codeList]
    exact codeList_of_mem_codes R _ n (forest_rotate R (relabelLegs_finRotate_tree R) n) w₀ hw
  rw [h1]
  exact iota_of_mk R n w₀ h₀

/-- Property (Proposition 2.6 of the source, for the map). The formula takes the same value when
the starting point on every circle is moved, whatever the numbers of circles and of chords: the
words of the code are rotated, and the elements `T_m^n` are invariant under rotating their
legs. So the mean over the starting points, by which the map is defined, is the value at any
one of them. -/
theorem code_rotate (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    iota.code R δ n (fun c => (w c).rotate (r c)) = iota.code R δ n w :=
  iota.code_rotate R δ n w r

/-- Value. Without circles the map `ι_n` sends the empty chord diagram to the empty graph, the
unit of the algebra of trivalent graphs. -/
theorem iota_empty (n : ℕ) (h : IsCode (fun _ : Fin 0 => ([] : List ℕ))) :
    iota R n 0 (ChordDiagram.Space.of R (OnCircles.mk _ h)) = 1 := by
  rw [iota_of R n 0 _]
  have hc : (OnCircles.mk (fun _ : Fin 0 => ([] : List ℕ)) h).1 = {fun _ => []} := by
    change codes (fun _ : Fin 0 => ([] : List ℕ)) = _
    decide
  rw [hc, Finset.card_singleton, Finset.sum_singleton, code_empty]
  simp

/-- Value. For `n ≥ 1` the map `ι_n` sends the diagram without chords on one circle to zero. -/
theorem iota_circle (n : ℕ) :
    iota R (n + 1) 1
      (ChordDiagram.Space.of R (OnCircles.mk (fun _ : Fin 1 => []) isCode_empty)) = 0 :=
  iota_eq_zero_of_mem_degree_zero R _ n (Submodule.subset_span ⟨_, by decide, rfl⟩)

/-- Value. The map `ι_1` sends the diagram `Θ`, one circle with one chord, to `-2` times the
empty graph: `Θ` is replaced by the trivial dashed circle, which the relation `O_1` of the
source makes equal to `-2`. -/
theorem iota_theta :
    iota R 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0]] (by decide))) = (-2 : R) • 1 := by
  refine (iota_one_theta R (-2 * ((1 : ℕ) : R))).trans ?_
  rw [Nat.cast_one, mul_one]

/-- Non-example. The map `ι_1` does not send the diagram `Θ` to the empty graph: it does not
just remove the circle. -/
theorem iota_theta_ne_one [Nontrivial R] :
    iota R 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ≠ 1 := by
  rw [iota_theta]
  intro h
  have h2 := congrArg (aug R) h
  rw [map_smul, aug_one, smul_eq_mul, mul_one] at h2
  have h3 : (algebraMap ℚ R) (-2) = (algebraMap ℚ R) 1 := by
    rw [map_neg, map_ofNat, map_one]
    exact h2
  have := (algebraMap ℚ R).injective h3
  norm_num at this

/-- Value. With polynomial coefficients and the variable `X` as the value of a circle without
vertices, the induced map for `n = 1` sends the diagram `Θ` to the circle `X`: the circle that
arises is kept as a symbol, like the trivial dashed circles of the space that the source
writes `A(∅)` with a small circle above the letter. -/
theorem withLoop_theta_X :
    iota.withLoop (Polynomial R) Polynomial.X 1 1
        (ChordDiagram.Space.of (Polynomial R) (OnCircles.mk ![[0, 0]] (by decide))) =
      (Polynomial.X : Polynomial R) • 1 :=
  iota_one_theta (Polynomial R) Polynomial.X

/-- Property. With polynomial coefficients the circle `X` is a free symbol: for `n = 1` the
induced map sends the multiple `p • Θ` of the diagram `Θ` by a polynomial `p` to `p X` times the
empty graph, and different polynomials give different values. -/
theorem withLoop_theta_X_injective :
    Function.Injective fun p : Polynomial R =>
      iota.withLoop (Polynomial R) Polynomial.X 1 1
        (p • ChordDiagram.Space.of (Polynomial R) (OnCircles.mk ![[0, 0]] (by decide))) := by
  intro p q h
  have h2 := congrArg (aug (Polynomial R)) h
  simp only [map_smul, withLoop_theta_X, aug_one, smul_eq_mul, mul_one] at h2
  exact Polynomial.isRegular_X.right h2

/-- Property (the map that keeps the circles, followed by the relation `O_n`). With polynomial
coefficients and the variable `X` as the value of a circle without vertices, the induced map
keeps every circle that arises as a factor `X`. Putting `-2n` for `X` in its value on a chord
diagram, which is what the relation `O_n` of the source does with a trivial dashed circle, gives
the value of the map `ι_n`, for every `n`, every number of circles and every chord diagram. -/
theorem eval_withLoop_X (n k : ℕ) (D : OnCircles k) :
    Space.baseChange (Polynomial.evalRingHom (-2 * (n : R))) Empty
        (iota.withLoop (Polynomial R) Polynomial.X n k
          (ChordDiagram.Space.of (Polynomial R) D)) =
      iota R n k (ChordDiagram.Space.of R D) :=
  LMO.eval_withLoop_X R n k D

/-- Value. The map `ι_2` sends the diagram `Θ` to zero: a circle with fewer than `2n` feet is
replaced by zero. -/
theorem iota_theta_two :
    iota R 2 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0]] (by decide))) = 0 := by
  rw [iota_of R 2 1 _]
  have hc : (OnCircles.mk ![[0, 0]] (by decide) : OnCircles 1).1 = {![[0, 0]]} := by
    change codes ![[0, 0]] = _
    decide
  rw [hc, Finset.sum_singleton, code_theta_two, smul_zero]

/-- Property. The map `ι_1` sends a chord diagram with two chords on one circle to a combination
of graphs with two trivalent vertices: the circle with four feet is replaced by `T_4`, a
combination of trees with two trivalent vertices. -/
theorem iota_one_mem (D : OnCircles 1) (hD : D.order = 2) :
    iota R 1 1 (ChordDiagram.Space.of R D) ∈ Jacobi.Space.trivalentPart R Empty 2 :=
  iota_one_mem_trivalentPart R _ (Submodule.subset_span ⟨D, hD, rfl⟩)

/-- Value. The map `ι_1` sends the diagram of two crossing chords on one circle to `-1/3` times
the theta graph: of the two trees of `T_4`, the one of the identity, with coefficient `1/3`,
closes up to minus the theta graph, and the other one to a graph with a loop. -/
theorem iota_cross :
    iota R 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
      algebraMap ℚ R (-1 / 3) • Diagram.theta.cls R :=
  iota_one_cross R _

/-- Value. The map `ι_1` sends the diagram of two chords side by side on one circle to `1/6`
times the theta graph, whichever of its two codes is read. -/
theorem iota_side :
    iota R 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) =
      algebraMap ℚ R (1 / 6) • Diagram.theta.cls R :=
  iota_one_side R _

/-- Value. For `n = 1` the formula takes the same value on the two codes `0 0 2 2` and
`0 1 1 0` of the diagram of two chords side by side, which differ by the starting point. -/
theorem code_side_eq_code_nest (δ : R) :
    iota.code R δ 1 ![[0, 0, 2, 2]] = iota.code R δ 1 ![[0, 1, 1, 0]] := by
  rw [iota.code_side, iota.code_nest]

/-- Value. When a circle without vertices counts `δ`, the induced map for `n = 2` sends the
diagram of two chords side by side on one circle to `δ² + 2δ` times the empty graph. The circle,
with four feet, is replaced by `T_4^2`, the sum of the three ways of joining the feet in pairs
by two edges: the two edges that join the feet of each chord close up with the chords to two
circles without vertices, and each of the two other pairs of edges to one circle. -/
theorem withLoop_two_side (δ : R) :
    iota.withLoop R δ 2 1
        (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) =
      (δ ^ 2 + 2 * δ) • 1 :=
  LMO.iota_two_side R δ

/-- Value. The map `ι_2` sends the diagram of two chords side by side on one circle to `8`
times the empty graph: a circle without vertices is `-4`, the relation `O_2` of the source, and
`(-4)² + 2 · (-4) = 8`. -/
theorem iota_two_side :
    iota R 2 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) =
      (8 : R) • 1 := by
  refine (LMO.iota_two_side R (-2 * ((2 : ℕ) : R))).trans ?_
  congr 1
  push_cast
  ring

/-- Value. The map `ι_2` sends the diagram of two crossing chords on one circle to `8` times
the empty graph as well: again one of the three pairs of edges closes up to two circles and the
two others to one. -/
theorem iota_two_cross :
    iota R 2 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
      (8 : R) • 1 := by
  refine (LMO.iota_two_cross R (-2 * ((2 : ℕ) : R))).trans ?_
  congr 1
  push_cast
  ring

/-- Non-example. The value of a circle without vertices depends on `n`: with the value `-2` of
the relation `O_1`, the induced map for `n = 2` sends the diagram of two chords side by side to
zero, and every combination of chord diagrams with two chords on one circle as well, while
`ι_2` sends that diagram to `8` times the empty graph. -/
theorem withLoop_two_neg_two_eq_zero {x : ChordDiagram.Space R 1}
    (hx : x ∈ ChordDiagram.Space.degree R 1 2) : iota.withLoop R (-2) 2 1 x = 0 := by
  obtain ⟨c, hc⟩ := iota_two_of_mem_degree_two R (-2) hx
  rw [hc]
  norm_num

/-- Non-example. The map `ι_2` does not kill the diagram of two chords side by side on one
circle. -/
theorem iota_two_side_ne_zero [Nontrivial R] :
    iota R 2 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) ≠ 0 := by
  rw [iota_two_side]
  intro h
  have h2 := congrArg (aug R) h
  rw [map_smul, aug_one, smul_eq_mul, mul_one, map_zero] at h2
  have h3 : (algebraMap ℚ R) 8 = (algebraMap ℚ R) 0 := by
    rw [map_ofNat, map_zero]
    exact h2
  have := (algebraMap ℚ R).injective h3
  norm_num at this

/-- Property. The map `ι_n` kills every chord diagram on `k` circles with fewer than `nk`
chords: one of the circles has fewer than `2n` feet, and `T_m^n = 0` for `m < 2n`. -/
theorem iota_eq_zero_of_order_lt (n k : ℕ) (D : OnCircles k) (hD : D.order < n * k) :
    iota R n k (ChordDiagram.Space.of R D) = 0 :=
  iota_eq_zero_of_mem_degree_lt R _ n k hD (Submodule.subset_span ⟨D, rfl, rfl⟩)

/-- Property. The map `ι_n` sends the chord diagrams with `d` chords on `k` circles to
combinations of trivalent graphs with `2d - 2nk` trivalent vertices. -/
theorem iota_mem (n k : ℕ) (D : OnCircles k) :
    iota R n k (ChordDiagram.Space.of R D) ∈
      Jacobi.Space.trivalentPart R Empty (2 * D.order - 2 * n * k) :=
  iota_mem_trivalentPart R _ n k (Submodule.subset_span ⟨D, rfl, rfl⟩)

/-- Value. For `n = 1` the map sends the diagram of one chord joining two circles to zero: a
circle with one foot is replaced by `T_1^1 = 0`. -/
theorem iota_two_circles_one_chord :
    iota R 1 2 (ChordDiagram.Space.of R (OnCircles.mk ![[0], [0]] (by decide))) = 0 := by
  rw [iota_of_mk, iota.code_eq R _ 1 _ [[0], [0]] rfl]
  split_ifs with h
  · have h0 : iota.forestCircles R 1 (List.map List.length [[0], [0]]) = 0 :=
      iota.forestCircles_eq_zero R 1 _ (by decide)
    rw [h0, map_zero, map_zero]
  · rfl

/-- Value. For `n = 1` two circles with two feet each are replaced by two edges side by side:
`T_2` on the first two points and `T_2` on the last two. -/
theorem forestCircles_two_two :
    iota.forestCircles R 1 [2, 2] =
      ((strut.sum strut).relabelLegs finSumFinEquiv).cls R := by
  have h1 : iota.forestCircles R 1 [2] = forest R 1 (Fin 2) := iota.forestCircles_single R 1 2
  have h2 : iota.forestCircles R 1 [2, 2] =
      Space.relabelLegs R (finSumFinEquiv (m := 2) (n := 2))
        (Space.union R (forest R 1 (Fin 2)) (forest R 1 (Fin 2))) :=
    congrArg (fun y => Space.relabelLegs R finSumFinEquiv
      (Space.union R (forest R 1 (Fin 2)) y)) h1
  rw [h2, forest_one_two, ← Diagram.cls_fin, Space.union_cls_cls, Space.relabelLegs_cls]

/-- Value. For `n = 1` the formula sends the code of two chords joining two circles to `δ`
times the empty graph: each circle is replaced by an edge `T_2`, and the two edges and the two
chords close up to one circle without vertices. -/
theorem code_two_circles_two_chords (δ : R) :
    iota.code R δ 1 ![[0, 1], [0, 1]] = δ • 1 := by
  rw [iota.code_eq R δ 1 _ [[0, 1], [0, 1]] rfl, dif_pos (by decide)]
  have key : ∀ (m : Fin 4 → Fin 4) (hm : ∀ l, m (m l) = l) (e : {l // m l = l} ≃ Empty)
      (x : Space R (Fin 4)), m = ![2, 3, 0, 1] →
      x = ((strut.sum strut).relabelLegs finSumFinEquiv).cls R →
      Space.relabelLegs R e (Space.contract R δ m hm x) = δ • 1 := by
    intro m hm e x hm' hx
    subst hm' hx
    rw [Space.contract_cls,
      show ((strut.sum strut).relabelLegs finSumFinEquiv).glueLoops ![2, 3, 0, 1] = 1 by decide,
      pow_one, map_smul, Space.relabelLegs_cls, Space.one_def]
    congr 1
    rw [← Diagram.cls_relabel _ (Equiv.sumEmpty (Fin 0) (Fin 0))]
    congr 1
    exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]
  exact key _ _ _ _ (funext (show ∀ x : Fin 4,
    (partner (letters [[0, 1], [0, 1]]) x : Fin 4) = (![2, 3, 0, 1] : Fin 4 → Fin 4) x by decide))
    (forestCircles_two_two R)

/-- Value. The map `ι_1` sends the diagram of two chords joining two circles to `-2` times the
empty graph: the one circle without vertices that arises is `-2`. -/
theorem iota_two_circles_two_chords :
    iota R 1 2 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1], [0, 1]] (by decide))) =
      (-2 : R) • 1 := by
  rw [iota_of_mk, code_two_circles_two_chords, Nat.cast_one, mul_one]

/-- Value. For `n = 1` a circle with three feet is replaced by `T_3`, one half of the tripod. -/
theorem forest_one_three :
    forest R 1 (Fin 3) = algebraMap ℚ R (1 / 2) • Diagram.tripod.cls R := by
  rw [forest_one, treeOn_fin R 1, tree_one]

/-- Value. For `n = 1` two circles with three feet each are replaced by two tripods side by
side with the factor `1/4`: `T_3` on the first three points and `T_3` on the last three. -/
theorem forestCircles_three_three :
    iota.forestCircles R 1 [3, 3] =
      algebraMap ℚ R (1 / 4) •
        ((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).cls R := by
  have h1 : iota.forestCircles R 1 [3] = forest R 1 (Fin 3) := iota.forestCircles_single R 1 3
  have h2 : iota.forestCircles R 1 [3, 3] =
      Space.relabelLegs R (finSumFinEquiv (m := 3) (n := 3))
        (Space.union R (forest R 1 (Fin 3)) (forest R 1 (Fin 3))) :=
    congrArg (fun y => Space.relabelLegs R finSumFinEquiv
      (Space.union R (forest R 1 (Fin 3)) y)) h1
  have h3 : Space.relabelLegs R (finSumFinEquiv (m := 3) (n := 3))
        (Space.union R (forest R 1 (Fin 3)) (forest R 1 (Fin 3))) =
      algebraMap ℚ R (1 / 4) •
        ((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).cls R := by
    simp only [forest_one_three, map_smul, LinearMap.smul_apply, smul_smul]
    rw [Space.union_cls_cls, Space.relabelLegs_cls, ← map_mul]
    norm_num
  exact h2.trans h3

/-- Value. For `n = 1` the formula sends the code of three chords joining two circles, met in
the same order along both circles, to `-1/4` times the theta graph: each circle is replaced by
`T_3`, one half of a tripod whose three edges follow the circle, and the two tripods joined
along the chords have the same cyclic order of the three edges at both vertices, which is the
theta graph with one vertex turned over. -/
theorem code_three_parallel (δ : R) :
    iota.code R δ 1 ![[0, 1, 2], [0, 1, 2]] =
      algebraMap ℚ R (-1 / 4) • Diagram.theta.cls R := by
  rw [iota.code_eq R δ 1 _ [[0, 1, 2], [0, 1, 2]] rfl, dif_pos (by decide)]
  have key : ∀ (m : Fin 6 → Fin 6) (hm : ∀ l, m (m l) = l) (e : {l // m l = l} ≃ Empty)
      (x : Space R (Fin 6)), m = ![3, 4, 5, 0, 1, 2] →
      x = algebraMap ℚ R (1 / 4) •
        ((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).cls R →
      Space.relabelLegs R e (Space.contract R δ m hm x) =
        algebraMap ℚ R (-1 / 4) • Diagram.theta.cls R := by
    intro m hm e x hm' hx
    subst hm' hx
    have he : e = noLegs ![3, 4, 5, 0, 1, 2] (by decide) := Subsingleton.elim _ _
    subst he
    rw [map_smul, map_smul, Space.contract_cls,
      show ((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).glueLoops
        ![3, 4, 5, 0, 1, 2] = 0 by decide,
      pow_zero, one_smul, Space.relabelLegs_cls,
      ← Diagram.cls_relabel _ (finSumFinEquiv (m := 1) (n := 1)),
      show ((((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).glue
          ![3, 4, 5, 0, 1, 2] (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
            (noLegs ![3, 4, 5, 0, 1, 2] (by decide))).relabel finSumFinEquiv =
        Diagram.theta.conj (Diagram.slotPerm Empty 1 (Equiv.swap 1 2)) from
        Diagram.ext (by decide),
      Diagram.cls_conj_slotPerm, Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one,
      neg_one_zsmul, smul_neg, neg_div, map_neg, neg_smul]
  exact key _ _ _ _ (funext (show ∀ x : Fin 6,
    (partner (letters [[0, 1, 2], [0, 1, 2]]) x : Fin 6) =
      (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) x by decide))
    (forestCircles_three_three R)

/-- Value. For `n = 1` the formula sends the code of three chords joining two circles, met in
opposite orders along the two circles, to `1/4` times the theta graph: this is the picture in
the plane of two circles side by side joined by three chords that do not cross, and the two
tripods that replace the circles are joined to the theta graph drawn in the plane. -/
theorem code_three_twisted (δ : R) :
    iota.code R δ 1 ![[0, 1, 2], [0, 2, 1]] =
      algebraMap ℚ R (1 / 4) • Diagram.theta.cls R := by
  rw [iota.code_eq R δ 1 _ [[0, 1, 2], [0, 2, 1]] rfl, dif_pos (by decide)]
  have key : ∀ (m : Fin 6 → Fin 6) (hm : ∀ l, m (m l) = l) (e : {l // m l = l} ≃ Empty)
      (x : Space R (Fin 6)), m = ![3, 5, 4, 0, 2, 1] →
      x = algebraMap ℚ R (1 / 4) •
        ((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).cls R →
      Space.relabelLegs R e (Space.contract R δ m hm x) =
        algebraMap ℚ R (1 / 4) • Diagram.theta.cls R := by
    intro m hm e x hm' hx
    subst hm' hx
    have he : e = noLegs ![3, 5, 4, 0, 2, 1] (by decide) := Subsingleton.elim _ _
    subst he
    rw [map_smul, map_smul, Space.contract_cls,
      show ((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).glueLoops
        ![3, 5, 4, 0, 2, 1] = 0 by decide,
      pow_zero, one_smul, Space.relabelLegs_cls,
      ← Diagram.cls_relabel _ (finSumFinEquiv (m := 1) (n := 1)),
      show ((((Diagram.tripod.sum Diagram.tripod).relabelLegs finSumFinEquiv).glue
          ![3, 5, 4, 0, 2, 1] (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
            (noLegs ![3, 5, 4, 0, 2, 1] (by decide))).relabel finSumFinEquiv =
        Diagram.theta from Diagram.ext (by decide)]
  exact key _ _ _ _ (funext (show ∀ x : Fin 6,
    (partner (letters [[0, 1, 2], [0, 2, 1]]) x : Fin 6) =
      (![3, 5, 4, 0, 2, 1] : Fin 6 → Fin 6) x by decide))
    (forestCircles_three_three R)

/-- Value. The map `ι_1` sends the diagram of three chords joining two circles, met in the same
order along both circles, to `-1/4` times the theta graph. -/
theorem iota_two_circles_three_chords :
    iota R 1 2 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide))) =
      algebraMap ℚ R (-1 / 4) • Diagram.theta.cls R := by
  rw [iota_of_mk, code_three_parallel]

/-- Value. The map `ι_1` sends the diagram of three chords joining two circles, met in opposite
orders along the two circles, to `1/4` times the theta graph. -/
theorem iota_two_circles_three_chords_twisted :
    iota R 1 2 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide))) =
      algebraMap ℚ R (1 / 4) • Diagram.theta.cls R := by
  rw [iota_of_mk, code_three_twisted]

/-- Property. The order of the feet along a circle matters to the map, through the cyclic order
of the edges of `T_3`: in characteristic zero the two diagrams of three chords joining two
circles, which differ by turning one circle over, have different images under `ι_1`. -/
theorem iota_two_circles_three_chords_ne [CharZero R] :
    iota R 1 2 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 2], [0, 1, 2]] (by decide))) ≠
      iota R 1 2 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 2], [0, 2, 1]] (by decide))) := by
  rw [iota_two_circles_three_chords, iota_two_circles_three_chords_twisted]
  intro h
  have h2 : algebraMap ℚ R 2 • (algebraMap ℚ R (1 / 4) • Diagram.theta.cls R -
      algebraMap ℚ R (-1 / 4) • Diagram.theta.cls R) = 0 := by
    rw [h, sub_self, smul_zero]
  have h3 : algebraMap ℚ R 2 * (algebraMap ℚ R (1 / 4) - algebraMap ℚ R (-1 / 4)) = 1 := by
    rw [← map_sub, ← map_mul]
    norm_num
  rw [← sub_smul, smul_smul, h3, one_smul] at h2
  exact cls_theta_ne_zero R h2

/-! ### The elements `T_m` and `T_m^n` that replace one circle -/

/-- Property. For `n = 1` a circle with `m = k + 2` feet is replaced by the element `T_m`, the
combination of the trees `T_τ` of the source. -/
theorem forestCircles_one (k : ℕ) : iota.forestCircles R 1 [k + 2] = tree R k := by
  rw [iota.forestCircles_single, forest_one]
  exact treeOn_fin R k

/-- Property. A circle with fewer than `2n` feet is replaced by zero: `T_m^n = 0` for
`m < 2n`. -/
theorem forestCircles_eq_zero (n m : ℕ) (h : m < 2 * n) : iota.forestCircles R n [m] = 0 := by
  rw [iota.forestCircles_single]
  exact forest_eq_zero R n (Fin m) (by simpa using h)

/-- Value (Figure 13 of the source). `T_2` is the edge joining its two legs. -/
theorem forestCircles_one_two : iota.forestCircles R 1 [2] = strut.cls R := by
  rw [forestCircles_one R 0, tree_zero, eq_strut (tree.comb 1)]

/-- Value (Figure 13 of the source). `T_3` is one half of the tripod. -/
theorem forestCircles_one_three :
    iota.forestCircles R 1 [3] = algebraMap ℚ R (1 / 2) • Diagram.tripod.cls R := by
  rw [forestCircles_one R 1, tree_one]

/-- Value (Figure 13 of the source). `T_4` is one third of the tree `T_τ` of the identity, in
which the legs `1` and `2` hang from the spine between the legs `0` and `3` in this order, minus
one sixth of the tree of the transposition, in which they hang in the other order. -/
theorem forestCircles_one_four :
    iota.forestCircles R 1 [4] =
      algebraMap ℚ R (1 / 3) • (tree.comb (1 : Equiv.Perm (Fin 2))).cls R -
        algebraMap ℚ R (1 / 6) • (tree.comb (Equiv.swap (0 : Fin 2) 1)).cls R := by
  rw [forestCircles_one R 2, tree_two]

/-- Property (Proposition 2.6 of the source). The element `T_m^n` that replaces a circle with
`m` feet is invariant under rotating its legs: the leg `i` is renamed `i + 1`, and the last leg
becomes the leg `0`. So it does not matter where the numbering of the feet of a circle
starts. -/
theorem forestCircles_rotate (n m : ℕ) :
    Space.relabelLegs R (finRotate m) (iota.forestCircles R n [m]) =
      iota.forestCircles R n [m] := by
  rw [iota.forestCircles_single]
  exact LMO.forest_rotate R (relabelLegs_finRotate_tree R) n m

/-- Property (Lemma 2.3 and Proposition 2.6 of the source). Reversing the order of the legs of
`T_m`, for `m = k + 2`, multiplies it by `(-1)^k`: the dihedral group acts on `T_m` up to
sign. -/
theorem forestCircles_one_rev (k : ℕ) :
    Space.relabelLegs R Fin.revPerm (iota.forestCircles R 1 [k + 2]) =
      (-1 : R) ^ k • iota.forestCircles R 1 [k + 2] := by
  rw [forestCircles_one]
  exact relabelLegs_rev_tree R k

/-- Property (Proposition 2.7 of the source). The element `T_{k+3}` is the sum of the same
element with its neighbouring legs `j` and `j + 1` exchanged and of `T_{k+2}` with one more
trivalent vertex: a fork grafted at the leg `j` of `T_{k+2}`, whose two prongs are the legs `j`
and `j + 1` of the result. -/
theorem forestCircles_one_sub_swap (k : ℕ) (j : Fin (k + 2)) :
    iota.forestCircles R 1 [k + 3] =
      Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (iota.forestCircles R 1 [k + 3]) +
        Space.relabelLegs R (graftEquiv j.castSucc)
          (Space.graft R j (iota.forestCircles R 1 [k + 2])) := by
  rw [forestCircles_one R (k + 1), forestCircles_one R k, ← LMO.tree_sub_swap R k j]
  exact (add_sub_cancel _ _).symm

/-- Value (Proposition 2.7 of the source for `T_3`). The element `T_3` is the sum of `T_3` with
its legs `0` and `1` exchanged and of the tripod, that is of `T_2` with one more trivalent
vertex: exchanging two legs of `T_3` changes its sign, and `T_3` is one half of the tripod. -/
theorem forestCircles_one_three_sub_swap :
    iota.forestCircles R 1 [3] =
      Space.relabelLegs R (Equiv.swap (0 : Fin 3) 1) (iota.forestCircles R 1 [3]) +
        Diagram.tripod.cls R := by
  have h : algebraMap ℚ R (1 / 2) • Diagram.tripod.cls R =
      Space.relabelLegs R (Equiv.swap (0 : Fin 3) 1)
          (algebraMap ℚ R (1 / 2) • Diagram.tripod.cls R) +
        Diagram.tripod.cls R := by
    rw [map_smul, ← Diagram.cls_relabelLegs, Diagram.tripod_relabelLegs,
      Diagram.cls_conj_slotPerm, Equiv.Perm.sign_inv, Equiv.Perm.sign_swap (by decide)]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg]
    rw [neg_add_eq_sub, eq_sub_iff_add_eq, ← add_smul, ← map_add]
    norm_num
  rw [forestCircles_one_three]
  exact h

/-- Property (Proposition 2.8 of the source). The element `T_{m+1}^n` is the sum of the same
element with its neighbouring legs `j` and `j + 1` exchanged and of `T_m^n` with one more
trivalent vertex: a fork grafted at the leg `j` of `T_m^n`. This is why the formula for `ι_n`
vanishes on the four-term relations. -/
theorem forestCircles_sub_swap (n m : ℕ) (j : Fin m) :
    iota.forestCircles R n [m + 1] =
      Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (iota.forestCircles R n [m + 1]) +
        Space.relabelLegs R (graftEquiv j.castSucc)
          (Space.graft R j (iota.forestCircles R n [m])) := by
  rw [iota.forestCircles_single, iota.forestCircles_single,
    ← LMO.forest_sub_swap R (relabelLegs_finRotate_tree R) (LMO.tree_sub_swap R) n m j]
  exact (add_sub_cancel _ _).symm

/-- Value. `T_4^2` is the sum of the three ways of joining four legs in pairs by two edges:
the legs `0, 1` and `2, 3`, the legs `0, 2` and `1, 3`, the legs `0, 3` and `1, 2`. -/
theorem forestCircles_two_four :
    iota.forestCircles R 2 [4] =
      (chords ![1, 0, 3, 2] (by decide) (by decide)).cls R +
        (chords ![2, 3, 0, 1] (by decide) (by decide)).cls R +
        (chords ![3, 2, 1, 0] (by decide) (by decide)).cls R := by
  rw [iota.forestCircles_single]
  exact forest_two_four R

/-- Value (Figure 14 of the source). `T_5^2` is one half of the sum of ten graphs, one for each
choice of two of the five legs: the edge joining the two legs, which is `T_2` on them, and the
tripod on the three other legs in increasing order, which is twice `T_3` on them. The ten
graphs are given by the ten bijections `σ` of the five legs with `σ 0 < σ 1` and
`σ 2 < σ 3 < σ 4`: the ends of the edge are the legs `σ 0` and `σ 1`, and the legs `0`, `1`, `2`
of the tripod are the legs `σ 2`, `σ 3`, `σ 4`. -/
theorem forestCircles_two_five :
    iota.forestCircles R 2 [5] = algebraMap ℚ R (1 / 2) •
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
          (fun σ => σ 0 < σ 1 ∧ σ 2 < σ 3 ∧ σ 3 < σ 4),
        ((strut.sum Diagram.tripod).relabelLegs (finSumFinEquiv.trans σ)).cls R := by
  rw [iota.forestCircles_single]
  exact forest_two_five R

end IotaSanity

end LMO

end
