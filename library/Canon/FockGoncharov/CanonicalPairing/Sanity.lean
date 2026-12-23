import Canon.FockGoncharov.CanonicalPairing
import Canon.FockGoncharov.CanonicalX.Sanity

/-!
# Tests for the multiplicative canonical pairing

The two maps of the pairing are the canonical maps `I_A` and `I_X`. On every surface the empty
lamination gives `1`, a loop around a hole gives a power of the eigenvalue on the framing line
(the product of the coordinates along the face path of the hole), and the loop of the opposite
weight gives the inverse; an arc gives its `λ`-length, a coordinate of the chart, and disjoint
arcs give the product; all the values are Laurent polynomials with natural coefficients, none
is zero, and different `A`-laminations have different functions. On the once-punctured torus
the closed curves along two edges are computed on both sides, the arc whose hole has the
opposite orientation is carried to the chart rescaled at the hole, and the values do not
depend on the chart. Neither map is the monomial map of the coordinates, and the two maps
differ on equal coordinate vectors.

The last sections hold the general properties. The first map is equivariant under every
flip at an edge that is not a loop, at all points with positive rational coordinates and as an
identity of rational functions, and its values are Laurent polynomials with natural
coefficients in every chart of the atlas. A loop around a hole multiplies the function of
every lamination by its own, and the involution of a hole replaces the power of the eigenvalue
by the inverse power; the loop of weight one around the puncture of the torus gives the
product of the three coordinates. On the arcs with non-negative coordinates the second map is
multiplicative, intertwines the involution of all the holes, and does not depend on the chart
under a flip that keeps the arcs; on the sphere with three punctures it intertwines the
involution of one hole. On every surface it intertwines the involution of one hole for the
arcs with both ends at that hole, as for the bridge of the dumbbell graph. On the torus a
closed curve of weight two gives the trace of the square of the monodromy, the two diagonals
of a quadrilateral satisfy the exchange relation, and the functions of an arc that the flip
creates and of a closed curve do not depend on the chart; on the sphere with three punctures
the function of an arc that the flip removes does not depend on the chart. A closed curve and
a disjoint arc on the torus give the product of their functions, and so do two closed curves
that are not isotopic. On every surface both maps are equivariant under the isomorphisms of
ribbon graphs, the first also under a flip followed by such an isomorphism, and the second map
intertwines the involutions of every set of holes, computed for the four orientations of an
arc between two different holes; a Dehn twist of the torus is checked for the second map.
-/

namespace FockGoncharov

namespace CanonicalPairingSanity

open TrivalentRibbonGraph RibbonGraphSanity CanonicalASanity CanonicalXSanity

section General

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The first map of the pairing is the canonical map `I_A`. -/
theorem canonicalPairing_fst : (canonicalPairing Γ).1 = canonicalA Γ :=
  rfl

/-- The second map of the pairing is the canonical map `I_X`. -/
theorem canonicalPairing_snd : (canonicalPairing Γ).2 = canonicalX Γ :=
  rfl

/-- Both maps send the empty lamination to the constant function `1`. -/
theorem canonicalPairing_zero :
    (canonicalPairing Γ).1 (.ofCoord 0) = 1 ∧ (canonicalPairing Γ).2 (.ofCoord 0) = 1 :=
  ⟨canonicalA_zero, canonicalX_zero⟩

/-- A loop of weight `2 * t` around a hole: the first map gives the `t`-th power of the product
of the coordinates of the oriented edges that have the hole on their left, the square of the
eigenvalue of the monodromy around the hole on the framing line. -/
theorem canonicalPairing_fst_holeLoop (h : Γ.Hole) (t : ℤ) :
    (canonicalPairing Γ).1 (holeLoop Γ h t) =
      (∏ d ∈ Finset.univ.filter fun d : E × Bool => Γ.hole d = h, coord d.1) ^ t :=
  canonicalA_holeLoop h t

/-- The loop of the opposite weight around a hole has the inverse function: the involution of
the hole exchanges the two eigenvalues. -/
theorem canonicalPairing_fst_holeLoop_neg (h : Γ.Hole) (t : ℤ) :
    (canonicalPairing Γ).1 (holeLoop Γ h (-t)) =
      ((canonicalPairing Γ).1 (holeLoop Γ h t))⁻¹ :=
  canonicalA_holeLoop_neg h t

/-- An arc of weight one along the edge `e`: the second map gives its `λ`-length, the
coordinate `A_e` of the chart. -/
theorem canonicalPairing_snd_single (e : E) :
    (canonicalPairing Γ).2 (.ofCoord (Pi.single e 1)) = coord e :=
  canonicalX_single e

/-- Disjoint arcs between holes that are oriented as the boundary of the surface: the second
map gives the product of the powers of their `λ`-lengths. -/
theorem canonicalPairing_snd_of_nonneg (l : XTropicalPoint Γ) (h : ∀ e, 0 ≤ l.coord e) :
    (canonicalPairing Γ).2 l = ∏ e, coord e ^ l.coord e :=
  canonicalX_of_nonneg l h

/-- The values of the first map are Laurent polynomials with natural coefficients in the
coordinates of the chart of the graph. -/
theorem canonicalPairing_fst_mem_goodPositive (l : ATropicalPoint Γ) :
    (canonicalPairing Γ).1 l ∈ goodPositive fun _ : Unit => xAtlas Γ [] :=
  canonicalA_mem_goodPositive Γ l

/-- The values of the second map are Laurent polynomials with natural coefficients in the
coordinates of the chart of the graph. -/
theorem canonicalPairing_snd_mem_goodPositive (l : XTropicalPoint Γ) :
    (canonicalPairing Γ).2 l ∈ goodPositive fun _ : Unit => aAtlas Γ [] :=
  canonicalX_mem_goodPositive l

/-- No value of either map is the zero function. -/
theorem canonicalPairing_ne_zero (a : ATropicalPoint Γ) (x : XTropicalPoint Γ) :
    (canonicalPairing Γ).1 a ≠ 0 ∧ (canonicalPairing Γ).2 x ≠ 0 :=
  ⟨canonicalA_ne_zero Γ a, canonicalX_ne_zero x⟩

/-- Different `A`-laminations have different functions. -/
theorem canonicalPairing_fst_injective : Function.Injective (canonicalPairing Γ).1 :=
  canonicalA_injective Γ

end General

section Torus

open AtlasSanity

/-- Two rational functions that differ by a subtraction-free one are different. -/
theorem ne_of_eq_add_subtractionFree {E : Type*} {f g h : FractionRing (MvPolynomial E ℤ)}
    (hh : SubtractionFree h) (hf : f = g + h) : f ≠ g := by
  rw [hf]
  intro h0
  exact hh.ne_zero (by simpa using h0)

/-- The closed curve of weight two along the edges `0` and `1` of the once-punctured torus: the
first map gives the trace of the monodromy, a Laurent polynomial with five terms. -/
theorem canonicalPairing_torus_fst_weightTwo :
    (canonicalPairing torus).1 weightTwo =
      coord 0 * coord 1 + 2 * coord 1 + coord 1 / coord 0 + 2 / coord 0 +
        1 / (coord 0 * coord 1) :=
  torus_canonicalA

/-- The arc `(1, 0, 0)` on the once-punctured torus: the second map gives the coordinate of
the edge `0`. -/
theorem canonicalPairing_torus_snd_arcOne : (canonicalPairing torus).2 arcOne = coord 0 :=
  canonicalX_arcOne

/-- The closed curve `(1, -1, 0)` on the once-punctured torus: the second map gives the trace
of the monodromy of the twisted local system. -/
theorem canonicalPairing_torus_snd_loopOne :
    (canonicalPairing torus).2 loopOne =
      (coord 0 ^ 2 + coord 1 ^ 2 + coord 2 ^ 2) / (coord 0 * coord 1) :=
  canonicalX_loopOne

/-- The two arcs `(1, 1, 0)` on the once-punctured torus: the second map gives the product of
their `λ`-lengths. -/
theorem canonicalPairing_torus_snd_twoArcs :
    (canonicalPairing torus).2 (.ofCoord ![1, 1, 0]) = coord 0 * coord 1 := by
  rw [canonicalPairing_snd_of_nonneg torus _ fun e => by
    rw [CanonicalXSanity.coord_ofCoord]
    fin_cases e <;> simp]
  simp [Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord]

/-- The arc `(-1, 0, 0)`, the arc `(1, 0, 0)` with the opposite orientation of the hole: the
second map gives the coordinate of the edge `0` in the chart rescaled at the hole, that is,
the image of the function of `(1, 0, 0)` under the involution of the hole. -/
theorem canonicalPairing_torus_snd_arcOneOpp (p : torus.Hole) :
    (canonicalPairing torus).2 arcOneOpp = coord 0 * horocycleLength torus coord p ^ 2 :=
  (canonicalX_arcOneOpp p).trans (extendedChart_torus_twist p 0)

/-- The first map does not depend on the chart, on an example: the function of `weightTwo`,
computed on the theta graph flipped at the edge `2` and read in the chart of the flipped
graph, is the same. -/
theorem canonicalPairing_torus_fst_weightTwo_flip :
    weightTwoFlip.value (xAtlas torus [2]) = (canonicalPairing torus).1 weightTwo :=
  canonicalA_weightTwo_flip

/-- The second map does not depend on the chart, on an example: the function of `arcOne`,
computed on the theta graph flipped at the edge `0` and read in the chart of the flipped
graph, is the same. -/
theorem canonicalPairing_torus_snd_arcOne_flip :
    arcOneFlip.value (aAtlas torus [0]) = (canonicalPairing torus).2 arcOne :=
  canonicalX_arcOne_flip

/-- The first map is not the monomial map of the coordinates: on the closed curve of weight
two the monomial is only the highest term. -/
theorem canonicalPairing_torus_fst_weightTwo_ne :
    (canonicalPairing torus).1 weightTwo ≠ ∏ e, coord e ^ weightTwo.coord e := by
  have h : ∏ e, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ weightTwo.coord e =
      coord 0 * coord 1 := by
    simp [Fin.prod_univ_three, weightTwo, ATropicalPoint.ofCoord]
  rw [h, canonicalPairing_torus_fst_weightTwo]
  refine ne_of_eq_add_subtractionFree
    (h := (1 + 1) * coord 1 + coord 1 / coord 0 + (1 + 1) / coord 0 + 1 / (coord 0 * coord 1))
    ?_ (by ring)
  exact (((SubtractionFree.one.add .one).mul (.coord 1)).add ((SubtractionFree.coord 1).div
    (.coord 0))).add ((SubtractionFree.one.add .one).div (.coord 0)) |>.add
      (SubtractionFree.one.div ((SubtractionFree.coord 0).mul (.coord 1)))

/-- The second map is not the monomial map of the coordinates: on the closed curve
`(1, -1, 0)` the monomial is one of three terms. -/
theorem canonicalPairing_torus_snd_loopOne_ne :
    (canonicalPairing torus).2 loopOne ≠ ∏ e, coord e ^ loopOne.coord e := by
  have h : ∏ e, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ loopOne.coord e =
      coord 0 / coord 1 := by
    simp [Fin.prod_univ_three, loopOne, XTropicalPoint.ofCoord, div_eq_mul_inv]
  rw [h, canonicalPairing_torus_snd_loopOne]
  have h0 := coord_ne_zero (0 : Fin 3)
  have h1 := coord_ne_zero (1 : Fin 3)
  refine ne_of_eq_add_subtractionFree
    (h := (coord 1 * coord 1 + coord 2 * coord 2) / (coord 0 * coord 1)) ?_ (by
      field_simp
      ring)
  exact (((SubtractionFree.coord 1).mul (.coord 1)).add ((SubtractionFree.coord 2).mul
    (.coord 2))).div ((SubtractionFree.coord 0).mul (.coord 1))

/-- The two maps differ on equal coordinate vectors: for `(1, 1, 0)` on the once-punctured
torus the first gives the trace of a monodromy and the second a product of two coordinates. -/
theorem canonicalPairing_torus_fst_ne_snd :
    (canonicalPairing torus).1 (.ofCoord ![1, 1, 0]) ≠
      (canonicalPairing torus).2 (.ofCoord ![1, 1, 0]) := by
  rw [canonicalPairing_torus_snd_twoArcs]
  change (canonicalPairing torus).1 weightTwo ≠ _
  rw [canonicalPairing_torus_fst_weightTwo]
  refine ne_of_eq_add_subtractionFree
    (h := (1 + 1) * coord 1 + coord 1 / coord 0 + (1 + 1) / coord 0 + 1 / (coord 0 * coord 1))
    ?_ (by ring)
  exact (((SubtractionFree.one.add .one).mul (.coord 1)).add ((SubtractionFree.coord 1).div
    (.coord 0))).add ((SubtractionFree.one.add .one).div (.coord 0)) |>.add
      (SubtractionFree.one.div ((SubtractionFree.coord 0).mul (.coord 1)))

end Torus

section Equivariance

open AtlasSanity FlipSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

omit [Fintype E] in
/-- The coordinates of a point with positive rational coordinates are positive after a flip. -/
theorem xFlip_pos (k : E) {v : E → ℚ} (hv : ∀ e, 0 < v e) (e : E) : 0 < xFlip Γ k v e := by
  by_cases hl : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k hl]
    exact hv e
  · by_cases he : e = k
    · rw [he, xFlip_self Γ k hl]
      exact inv_pos.2 (hv k)
    · have h1 : 0 < 1 + v k := add_pos one_pos (hv k)
      have h2 : 0 < (1 + (v k)⁻¹)⁻¹ := inv_pos.2 (add_pos one_pos (inv_pos.2 (hv k)))
      simp only [xFlip, if_neg hl, if_neg he]
      refine mul_pos (mul_pos (hv e) (mul_pos ?_ ?_)) (mul_pos ?_ ?_) <;> split_ifs <;>
        first | exact h1 | exact h2 | exact one_pos

/-- **The first map is equivariant under a flip.** A mapping class changes the ribbon graph
by flips, up to the names of the edges. Let `k` be an edge that is not a loop. The lamination
`l`, read in the chart of the flipped graph, has there the coordinates `l.chart (∅, [k])`; the
function that the first map of the pairing of the flipped graph gives to it takes, at the
image `xFlip Γ k v` of every point `v` with positive rational coordinates, the value of the
function of `l` at `v`. -/
theorem canonicalPairing_fst_flip (l : ATropicalPoint Γ) (k : E) (hk : ¬ Γ.IsLoop k)
    {v : E → ℚ} (hv : ∀ e, 0 < v e) :
    ∃ c, HasPositiveValue v ((canonicalPairing Γ).1 l) c ∧
      HasPositiveValue (xFlip Γ k v)
        ((canonicalPairing (Γ.flip k)).1 (.ofCoord (l.chart (∅, [k])))) c := by
  refine ⟨l.value v, hasPositiveValue_canonicalA Γ l hv, ?_⟩
  have h := hasPositiveValue_canonicalA (Γ.flip k) (flipped l k) (xFlip_pos Γ k hv)
  rw [value_flipped l k hk v (fun e => (hv e).ne') (add_pos one_pos (hv k)).ne'] at h
  rw [← flipped_coord, CanonicalASanity.ofCoord_coord]
  exact h

/-- The same as an identity of rational functions: the function of the lamination in the chart
of the flipped graph, with the coordinates of the flipped chart put in, is the function of the
lamination in the chart of `Γ`. -/
theorem canonicalPairing_fst_flip_xAtlas (l : ATropicalPoint Γ) (k : E) (hk : ¬ Γ.IsLoop k) :
    (ATropicalPoint.ofCoord (l.chart (∅, [k])) : ATropicalPoint (Γ.flip k)).value
      (xAtlas Γ [k]) = (canonicalPairing Γ).1 l := by
  rw [← flipped_coord, CanonicalASanity.ofCoord_coord]
  have h := value_flipped l k hk (coord : E → FractionRing (MvPolynomial E ℤ)) coord_ne_zero
    ((SubtractionFree.one.add (.coord k)).ne_zero)
  exact h

/-- The values of the first map are Laurent polynomials with natural coefficients in the
coordinates of every chart of the atlas, not only in those of the chart of the graph. -/
theorem canonicalPairing_fst_mem_goodPositive_xAtlas (l : ATropicalPoint Γ) :
    (canonicalPairing Γ).1 l ∈ goodPositive (xAtlas Γ) :=
  canonicalA_mem_goodPositive_xAtlas Γ l

end Equivariance

section HoleLoops

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The lamination `l` together with the loop of weight `2 * t` around the hole `h`: the
coordinates are the sums of those of `l` and of the loop. -/
def addHoleLoop (h : Γ.Hole) (t : ℤ) : ATropicalPoint Γ :=
  .ofCoord (l.coord + (holeLoop Γ h t).coord)

/-- The weight through a corner of the hole `h` grows by the weight of the added loop, and the
weight through every other corner stays. -/
theorem addHoleLoop_corner (h : Γ.Hole) (t : ℤ) (d : E × Bool) :
    (addHoleLoop l h t).corner d = l.corner d + if Γ.hole d = h then 2 * t else 0 := by
  rw [← holeLoop_corner h t d]
  unfold ATropicalPoint.corner addHoleLoop
  simp only [CanonicalASanity.coord_ofCoord, Pi.add_apply]
  ring

/-- The weight of the loop around the hole `h` grows by the weight of the added loop, and the
weights of the loops around the other holes stay. -/
theorem addHoleLoop_loopWeight (h : Γ.Hole) (t : ℤ) (d : E × Bool) :
    (addHoleLoop l h t).loopWeight d = l.loopWeight d + if Γ.hole d = h then 2 * t else 0 := by
  have hne : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).Nonempty := ⟨d, by simp⟩
  have hc : ∀ d' ∈ Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d,
      (addHoleLoop l h t).corner d' = l.corner d' + if Γ.hole d = h then 2 * t else 0 := by
    intro d' hd'
    rw [addHoleLoop_corner, (Finset.mem_filter.1 hd').2]
  apply le_antisymm
  · obtain ⟨d', hd', h'⟩ := Finset.exists_mem_eq_inf' hne l.corner
    have h1 : (addHoleLoop l h t).loopWeight d ≤ (addHoleLoop l h t).corner d' :=
      Finset.inf'_le _ hd'
    have h2 : l.loopWeight d = l.corner d' := h'
    rw [hc d' hd'] at h1
    rw [h2]
    exact h1
  · unfold ATropicalPoint.loopWeight
    apply Finset.le_inf'
    intro d' hd'
    rw [hc d' hd']
    exact add_le_add_left (Finset.inf'_le l.corner hd') _

/-- The added loop does not change the numbers of strands that turn at the corners. -/
theorem addHoleLoop_bundle (h : Γ.Hole) (t : ℤ) : (addHoleLoop l h t).bundle = l.bundle := by
  funext d
  unfold ATropicalPoint.bundle
  rw [addHoleLoop_corner, addHoleLoop_loopWeight, add_sub_add_right_eq_sub]

/-- **Multiplicativity for a loop around a hole, for every lamination.** A loop around a hole
is disjoint from every curve. The function of a lamination `l` together with the loop of
weight `2 * t` around the hole `h` is the function of `l` times the function of the loop, and
this holds for every `l`. -/
theorem canonicalPairing_fst_addHoleLoop (h : Γ.Hole) (t : ℤ) :
    (canonicalPairing Γ).1 (addHoleLoop l h t) =
      (canonicalPairing Γ).1 l * (canonicalPairing Γ).1 (holeLoop Γ h t) := by
  have hw : (addHoleLoop l h t).width = l.width := by
    funext d
    unfold ATropicalPoint.width
    rw [addHoleLoop_bundle]
  have hs : (addHoleLoop l h t).strands = l.strands := by
    unfold ATropicalPoint.strands
    rw [hw]
  have hn : (addHoleLoop l h t).next = l.next := by
    funext s
    unfold ATropicalPoint.next
    rw [addHoleLoop_bundle, hw]
  have hr : (addHoleLoop l h t).route = l.route := by
    funext s
    unfold ATropicalPoint.route
    rw [hn, hs]
  have hm : (addHoleLoop l h t).mult = l.mult := by
    funext s
    unfold ATropicalPoint.mult
    rw [hr, hs]
  have hp : ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ (addHoleLoop l h t).coord e =
      (∏ e, coord e ^ l.coord e) * ∏ e, coord e ^ (holeLoop Γ h t).coord e := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => zpow_add₀ (coord_ne_zero e) _ _
  rw [canonicalPairing_fst, canonicalA_of_strands_eq_empty _ (holeLoop_strands h t)]
  unfold canonicalA ATropicalPoint.value
  rw [hr, hm, hs, hp]
  ring

/-- **The first map intertwines the involution of a hole.** The involution of the hole `h`
carries the lamination `l` to the lamination with the coordinates `l.chart ({h}, [])`, in which
the loop around `h` has the opposite weight (`loopWeight_chart`), and on the functions it
exchanges the two eigenvalues of the monodromy around `h`, which are inverse to each other,
and keeps the traces of the monodromies. Accordingly the function of the image of `l` is the
function of `l` times the function of the loop around `h` with the weight `- 2 * w`, where `w`
is the weight of the loop around `h` in `l`: the power of the eigenvalue is replaced by the
inverse power. -/
theorem canonicalPairing_fst_chart_twist (d : E × Bool) :
    (canonicalPairing Γ).1 (.ofCoord (l.chart ({Γ.hole d}, []))) =
      (canonicalPairing Γ).1 l *
        (canonicalPairing Γ).1 (holeLoop Γ (Γ.hole d) (-l.loopWeight d)) := by
  have hc : l.chart ({Γ.hole d}, []) =
      l.coord + (holeLoop Γ (Γ.hole d) (-l.loopWeight d)).coord := by
    rw [ATropicalPoint.chart_eq]
    funext e
    show tropTwist Γ {Γ.hole d} l.coord e =
      l.coord e + (holeLoop Γ (Γ.hole d) (-l.loopWeight d)).coord e
    unfold tropTwist
    rw [tropHorocycle_eq_neg_loopWeight, tropHorocycle_eq_neg_loopWeight]
    simp only [Finset.mem_singleton]
    show _ = l.coord e + -l.loopWeight d * _
    have e1 : ∀ d' : E × Bool, (if Γ.hole d' = Γ.hole d then -l.loopWeight d' else 0) =
        -l.loopWeight d * if Γ.hole d' = Γ.hole d then 1 else 0 := by
      intro d'
      split_ifs with h1
      · rw [loopWeight_eq_of_hole_eq l h1, mul_one]
      · rw [mul_zero]
    rw [e1, e1]
    ring
  rw [hc]
  exact canonicalPairing_fst_addHoleLoop l (Γ.hole d) (-l.loopWeight d)

end HoleLoops

section TorusLoop

/-- The loop of weight one around the puncture of the once-punctured torus, with the
coordinates `(1, 1, 1)`: the first map gives the eigenvalue of the monodromy around the
puncture on the framing line, the product of the three coordinates. -/
theorem canonicalPairing_torus_fst_loop :
    (canonicalPairing torus).1 (.ofCoord ![1, 1, 1]) = coord 0 * coord 1 * coord 2 := by
  have h := canonicalA_const torus 1
  have e : (fun _ => 1 : Fin 3 → ℤ) = ![1, 1, 1] := by decide
  rw [e, zpow_one, Fin.prod_univ_three] at h
  exact h

end TorusLoop

section Arcs

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- **Multiplicativity on arcs, for every surface.** The arcs with non-negative coordinates are
edges of the triangulation dual to the graph, so they are pairwise disjoint: the second map
sends the union of two such laminations to the product of their functions. -/
theorem canonicalPairing_snd_add (l₁ l₂ : XTropicalPoint Γ) (h₁ : ∀ e, 0 ≤ l₁.coord e)
    (h₂ : ∀ e, 0 ≤ l₂.coord e) :
    (canonicalPairing Γ).2 (.ofCoord (l₁.coord + l₂.coord)) =
      (canonicalPairing Γ).2 l₁ * (canonicalPairing Γ).2 l₂ := by
  rw [canonicalPairing_snd_of_nonneg Γ l₁ h₁, canonicalPairing_snd_of_nonneg Γ l₂ h₂,
    canonicalPairing_snd_of_nonneg Γ _ fun e => add_nonneg (h₁ e) (h₂ e),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => zpow_add₀ (coord_ne_zero e) _ _

/-- **The second map intertwines the involution of all the holes**, on every surface and for
every lamination of arcs between holes that are oriented as the boundary of the surface. The
lamination with the opposite coordinates consists of the same arcs with the opposite
orientation of every hole, and its function is the function of `l` with the coordinates of the
chart rescaled at all the holes put in: the image of the function of `l` under the
involutions of all the holes. -/
theorem canonicalPairing_snd_neg (l : XTropicalPoint Γ) (h : ∀ e, 0 ≤ l.coord e) :
    (canonicalPairing Γ).2 (.ofCoord (-l.coord)) =
      l.value fun e => decorationInvolution Γ Finset.univ (coord e) := by
  rw [value_of_nonneg l h, canonicalPairing_snd,
    canonicalX_of_nonpos _ fun e => neg_nonpos.2 (h e)]
  exact Finset.prod_congr rfl fun e _ => by
    rw [CanonicalXSanity.coord_ofCoord, Pi.neg_apply, neg_neg, AtlasSanity.extendedChart,
      AtlasSanity.aAtlas_nil]

/-- The orientation of every hole is reversed in the lamination with the opposite coordinates:
the sum of the coordinates around each hole changes its sign. -/
theorem holeSum_neg (l : XTropicalPoint Γ) (p : Γ.Hole) :
    (XTropicalPoint.ofCoord (-l.coord) : XTropicalPoint Γ).holeSum p = -l.holeSum p := by
  unfold XTropicalPoint.holeSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [CanonicalXSanity.coord_ofCoord]
  split_ifs
  · rfl
  · exact neg_zero.symm

/-- **The second map does not depend on the chart, for the arcs that a flip keeps.** Let `l`
be a lamination of arcs with non-negative coordinates and `k` an edge with the coordinate `0`,
so that the flip at `k` removes no arc of `l` from the triangulation. Read in the chart of the
flipped graph, `l` has the coordinates `l.chart [k]`, and its function there, with the
coordinates of the flipped chart put in, is the function of `l` in the chart of `Γ`. -/
theorem canonicalPairing_snd_flip (l : XTropicalPoint Γ) (h : ∀ e, 0 ≤ l.coord e) (k : E)
    (hk : l.coord k = 0) :
    (XTropicalPoint.ofCoord (l.chart [k]) : XTropicalPoint (Γ.flip k)).value
      (aAtlas Γ [k]) = (canonicalPairing Γ).2 l := by
  have hc : l.chart [k] = l.coord := by
    rw [l.chart_eq]
    show tropXFlip Γ k l.coord = l.coord
    by_cases hl : Γ.IsLoop k
    · exact tropXFlip_of_isLoop Γ k hl _
    · funext e
      simp only [tropXFlip, if_neg hl, hk, neg_zero, max_self, ite_self, add_zero, sub_zero]
      split_ifs with he
      · rw [he, hk]
      · rfl
  rw [hc, value_of_nonneg _ (by simpa [CanonicalXSanity.coord_ofCoord] using h),
    canonicalPairing_snd_of_nonneg Γ l h]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [CanonicalXSanity.coord_ofCoord]
  by_cases he : e = k
  · rw [he, hk, zpow_zero, zpow_zero]
  · have h1 : aAtlas Γ ([] ++ [k]) e = coord e := by
      rw [aAtlas_concat, aFlip_of_ne _ _ _ _ he, aAtlas_nil]
    rw [← h1]
    rfl

end Arcs

section OneHole

/-- **The second map intertwines the involution of one hole**, on the sphere with three
punctures. The lamination `(1, -1, 0)` is one arc between the two holes at the sides of the
edge `2`, with the opposite orientation of the hole between the edges `1` and `2` and with
the orientation of the surface at the other hole (`arcTwist_holeSum`). Its function is the
function of the arc `(0, 0, 1)` along the edge `2`, both ends of which are oriented as the
surface, with the coordinates of the chart rescaled at that one hole put in. -/
theorem canonicalPairing_pants_snd_arcTwist :
    (canonicalPairing pants).2 arcTwist =
      (XTropicalPoint.ofCoord (Pi.single 2 1) : XTropicalPoint pants).value
        (AtlasSanity.extendedChart pants ({pants.hole (1, false)}, [])) := by
  rw [canonicalPairing_snd, canonicalX_arcTwist, value_of_nonneg _ (by decide),
    ← PositiveSpaceSanity.extendedChart_pants_twist]
  simp [Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord]

end OneHole

section SecondMap

open AtlasSanity

/-- **A closed curve of weight two gives the trace of the square of the monodromy, not the
square of the trace.** On the once-punctured torus the function of the closed curve
`(1, -1, 0)` taken twice is the square of the function of the curve, minus two: the monodromy
has determinant one. -/
theorem canonicalPairing_torus_snd_loopTwo :
    (canonicalPairing torus).2 loopTwo = (canonicalPairing torus).2 loopOne ^ 2 - 2 :=
  loopTwo_value coord (coord_ne_zero 0) (coord_ne_zero 1)

/-- The arc `(-1, 0, 2)` on the once-punctured torus, which crosses the arc `(1, 0, 0)`: the
second map gives a function that is not a monomial of the chart. -/
theorem canonicalPairing_torus_snd_flipArc :
    (canonicalPairing torus).2 flipArc = (coord 1 ^ 2 + coord 2 ^ 2) / coord 0 :=
  flipArc_value coord (coord_ne_zero 0) (coord_ne_zero 2)

/-- **The exchange relation.** The arcs `(1, 0, 0)` and `(-1, 0, 2)` on the once-punctured
torus are the two diagonals of a quadrilateral of the triangulation, whose two pairs of
opposite sides are two copies of the arc along the edge `1` and two copies of the arc along
the edge `2`: the product of the functions of the diagonals is the sum of the products of the
functions of the opposite sides. -/
theorem canonicalPairing_torus_snd_exchange :
    (canonicalPairing torus).2 arcOne * (canonicalPairing torus).2 flipArc =
      (canonicalPairing torus).2 (single 1) ^ 2 + (canonicalPairing torus).2 (single 2) ^ 2 :=
  arcOne_mul_flipArc coord (coord_ne_zero 0) (coord_ne_zero 2)

/-- **The second map does not depend on the chart, for an arc that the flip creates.** On
the once-punctured torus the arc `(-1, 0, 2)` crosses the arc along the edge `0`; in the chart
flipped at the edge `0` it has the coordinates `(1, 0, 0)`, and its function there, a
coordinate of the flipped chart, is its function in the chart of the theta graph. -/
theorem canonicalPairing_torus_snd_flipArc_flip :
    flipArc.chart [0] = ![1, 0, 0] ∧
      (XTropicalPoint.ofCoord (flipArc.chart [0]) : XTropicalPoint (torus.flip 0)).value
        (aAtlas torus [0]) = (canonicalPairing torus).2 flipArc := by
  refine ⟨flipArc_chart, ?_⟩
  rw [flipArc_chart, value_of_nonneg _ (by decide), canonicalPairing_torus_snd_flipArc,
    ← aAtlas_torus_flip.1]
  simp [Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord]

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- **The second map intertwines the involution of one hole**, on every surface and for every
lamination of arcs that have both ends at that hole. Let `l` have non-negative coordinates,
all of them on edges with the hole `p` on both sides. The lamination with the opposite
coordinates consists of the same arcs with the opposite orientation of `p`, and its function
is the function of `l` with the coordinates of the chart rescaled at the hole `p` alone put
in. -/
theorem canonicalPairing_snd_neg_of_hole (l : XTropicalPoint Γ) (h : ∀ e, 0 ≤ l.coord e)
    (p : Γ.Hole)
    (hp : ∀ e, l.coord e ≠ 0 → Γ.hole (e, false) = p ∧ Γ.hole (e, true) = p) :
    (canonicalPairing Γ).2 (.ofCoord (-l.coord)) = l.value (extendedChart Γ ({p}, [])) := by
  rw [value_of_nonneg l h, canonicalPairing_snd,
    canonicalX_of_nonpos _ fun e => neg_nonpos.2 (h e)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [CanonicalXSanity.coord_ofCoord, Pi.neg_apply, neg_neg]
  by_cases he : l.coord e = 0
  · rw [he, zpow_zero, zpow_zero]
  · obtain ⟨h1, h2⟩ := hp e he
    congr 1
    rw [extendedChart_eq, extendedChart_eq]
    show twist Γ Finset.univ coord e = twist Γ {p} coord e
    simp only [twist, Finset.mem_univ, Finset.mem_singleton, h1, h2, if_true]

/-- The involution of one of the three holes of the dumbbell graph: the arc along the bridge
has both ends at the outer hole, whose horocycle length is `4 / A₁`. With the opposite
orientation of the outer hole the second map gives its `λ`-length `A₁` times the square of
that horocycle length. -/
theorem canonicalPairing_dumbbell_snd_bridge :
    (canonicalPairing dumbbell).2 (.ofCoord ![0, -1, 0]) = 16 / coord 1 := by
  have h := canonicalPairing_snd_neg_of_hole dumbbell (.ofCoord ![0, 1, 0]) (by decide)
    (dumbbell.hole (1, false)) (by
      intro e he
      rw [dumbbell_hole_eq_iff, dumbbell_hole_eq_iff]
      revert e
      decide)
  have e : (-(XTropicalPoint.ofCoord ![0, 1, 0] : XTropicalPoint dumbbell).coord) =
      ![0, -1, 0] := by decide
  rw [e] at h
  rw [h, value_of_nonneg _ (by decide)]
  have ht : extendedChart dumbbell ({dumbbell.hole (1, false)}, []) 1 = 16 / coord 1 := by
    have hα := horocycleLength_dumbbell_outer
      (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) (coord_ne_zero 0)
      (coord_ne_zero 2)
    have h1 := coord_ne_zero (1 : Fin 3)
    have hh : dumbbell.hole (1, true) = dumbbell.hole (1, false) :=
      (dumbbell_hole_eq_iff _ _).2 (by decide)
    rw [extendedChart_eq]
    show twist dumbbell {dumbbell.hole (1, false)} coord 1 = _
    simp only [twist, Finset.mem_singleton, hh, if_true, hα]
    field_simp
    norm_num
  simp [Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord, ht]

end SecondMap

section Relabelling

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ Γ' : TrivalentRibbonGraph E}
  (f : Equiv.Perm (E × Bool)) (hf : ∀ d, f (otherEnd d) = otherEnd (f d))
  (hrot : ∀ d, f (Γ.rot d) = Γ'.rot (f d))
include hf hrot

omit [Fintype E] [DecidableEq E] in
/-- An isomorphism of ribbon graphs carries right turns to right turns. -/
theorem map_right (d : E × Bool) : f (Γ.right d) = Γ'.right (f d) := by
  rw [right_apply, right_apply, hrot, hf]

omit [Fintype E] [DecidableEq E] in
/-- An isomorphism of ribbon graphs carries left turns to left turns. -/
theorem map_left (d : E × Bool) : f (Γ.left d) = Γ'.left (f d) := by
  refine Γ'.rot.injective ?_
  rw [← hrot, rot_left, rot_left, hf]

omit [Fintype E] [DecidableEq E] in
/-- An isomorphism of ribbon graphs carries the holes to the holes. -/
theorem hole_map_eq_iff (d d' : E × Bool) :
    Γ'.hole (f d) = Γ'.hole (f d') ↔ Γ.hole d = Γ.hole d' := by
  have hc : Γ'.left = f * Γ.left * f⁻¹ := by
    refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, map_left f hf hrot]
    simp
  refine Quotient.eq.trans (Iff.trans ?_ Quotient.eq.symm)
  show Equiv.Perm.SameCycle Γ'.left _ _ ↔ Equiv.Perm.SameCycle Γ.left _ _
  rw [hc, Equiv.Perm.sameCycle_conj]
  simp

/-- An isomorphism of ribbon graphs carries the horocycle lengths to the horocycle lengths. -/
theorem horocycleLength_map {K : Type*} [Field K] {a a' : E → K}
    (ha : ∀ d, a' (f d).1 = a d.1) (d : E × Bool) :
    horocycleLength Γ' a' (Γ'.hole (f d)) = horocycleLength Γ a (Γ.hole d) := by
  unfold horocycleLength
  refine (Fintype.sum_equiv f _ _ fun d' => ?_).symm
  simp only [hole_map_eq_iff f hf hrot, ← map_left f hf hrot, ← map_right f hf hrot, ha]

variable (l : XTropicalPoint Γ) (l' : XTropicalPoint Γ') (hl : ∀ d, l'.coord (f d).1 = l.coord d.1)
include hl

/-- An isomorphism of ribbon graphs keeps the orientations of the holes of a lamination. -/
theorem reversed_map (d : E × Bool) :
    Γ'.hole (f d) ∈ l'.reversedHoles ↔ Γ.hole d ∈ l.reversedHoles := by
  have h : l'.holeSum (Γ'.hole (f d)) = l.holeSum (Γ.hole d) := by
    unfold XTropicalPoint.holeSum
    refine (Fintype.sum_equiv f _ _ fun d' => ?_).symm
    simp only [hole_map_eq_iff f hf hrot, hl]
  simp only [XTropicalPoint.reversedHoles, Finset.mem_filter, Finset.mem_univ, true_and, h]

omit [Fintype E] in
/-- An isomorphism of ribbon graphs carries the leaves to the leaves. -/
theorem next_map (s : (E × Bool) × ℤ) : l'.next (f s.1, s.2) = (f (l.next s).1, (l.next s).2) := by
  unfold XTropicalPoint.next
  split_ifs <;> simp [← map_left f hf hrot, ← map_right f hf hrot, hl]

/-- **The canonical map `I_X` is equivariant under the isomorphisms of ribbon graphs**, on
every surface and for every lamination: the lamination carried over by the isomorphism `f` has,
at the point carried over by `f`, the value of the first lamination at the first point. A
mapping class is such an isomorphism after flips. -/
theorem value_map {K : Type*} [Field K] (a a' : E → K) (ha : ∀ d, a' (f d).1 = a d.1) :
    l'.value a' = l.value a := by
  classical
  let F : (E × Bool) × ℤ ↪ (E × Bool) × ℤ := (f.prodCongr (Equiv.refl ℤ)).toEmbedding
  have hF : ∀ s, F s = (f s.1, s.2) := fun _ => rfl
  have hnext : Function.Semiconj F l.next l'.next := fun s => by
    rw [hF, hF, next_map f hf hrot l l' hl]
  have hit : ∀ n s, l'.next^[n] (F s) = F (l.next^[n] s) := fun n s =>
    ((hnext.iterate_right n).eq s).symm
  have hsw : ∀ s, l'.IsSwitch (F s) ↔ l.IsSwitch s := fun s => by
    simp only [XTropicalPoint.IsSwitch, hF, hl]
  have hrev : ∀ s, l'.rev (F s) = F (l.rev s) := fun s => by
    simp only [XTropicalPoint.rev, hF, hl, hf]
  have hswitches : l'.switches = l.switches.map F := by
    ext t
    obtain ⟨s, rfl⟩ := (f.prodCongr (Equiv.refl ℤ)).surjective t
    exact (mem_switches l' (F s)).trans <| (hsw s).trans <| (mem_switches l s).symm.trans
      (Finset.mem_map' F).symm
  have hper : ∀ s, Function.minimalPeriod l'.next (F s) = Function.minimalPeriod l.next s :=
    fun s => Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hit, F.injective.eq_iff]
  have hclosed : l'.closed = l.closed.map F := by
    unfold XTropicalPoint.closed
    rw [hswitches, Finset.filter_map]
    refine congrArg (Finset.map F) (Finset.filter_congr fun s _ => ?_)
    simp only [Function.comp_apply, ← Function.minimalPeriod_pos_iff_mem_periodicPts, hper]
  have hinitial : l'.initial = l.initial.map F := by
    unfold XTropicalPoint.initial
    rw [hswitches, Finset.filter_map]
    refine congrArg (Finset.map F) (Finset.filter_congr fun s _ => ?_)
    simp only [Function.comp_apply, hrev, hit, hsw]
  have hroute : ∀ s, l'.route (F s) = (l.route s).map f := fun s => by
    simp only [XTropicalPoint.route, hper, List.map_map]
    exact List.map_congr_left fun n _ => congrArg Prod.fst (hit n s)
  have hmult : ∀ s, l'.mult (F s) = l.mult s := fun s => by
    unfold XTropicalPoint.mult
    rw [hclosed, Finset.filter_map, Finset.card_map]
    refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
    simp only [Function.comp_apply, hroute, (List.map_injective_iff.2 f.injective).eq_iff]
  have hlast : ∀ s, l'.lastTime (F s) = l.lastTime s := fun s => by
    simp only [XTropicalPoint.lastTime, hit, hsw]
  obtain ⟨b, hb⟩ : ∃ b, b = twist Γ l.reversedHoles a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b, b = twist Γ' l'.reversedHoles a' := ⟨_, rfl⟩
  have hbb : ∀ d, b' (f d).1 = b d.1 := fun d => by
    simp only [hb, hb', twist_fst, ← hf, reversed_map f hf hrot l l' hl,
      horocycleLength_map f hf hrot ha, ha]
  have hstep : ∀ s, l'.stepMatrix b' (F s) = l.stepMatrix b s := fun s => by
    have h1 : XTropicalPoint.cornerTerm Γ' b' (F s) = XTropicalPoint.cornerTerm Γ b s := by
      simp only [XTropicalPoint.cornerTerm, hF, ← map_left f hf hrot, ← map_right f hf hrot, hbb]
    simp only [XTropicalPoint.stepMatrix, h1, hsw]
    congr 1
    split_ifs
    · simp only [XTropicalPoint.aCross, hF, hbb]
    · rfl
  have htrans : ∀ s n, l'.transport b' (F s) n = l.transport b s n := fun s n => by
    simp only [XTropicalPoint.transport, hit, hstep]
  have hlastS : ∀ s, l'.lastSwitch (F s) = F (l.lastSwitch s) := fun s => by
    simp only [XTropicalPoint.lastSwitch, hlast, hit]
  have hclass : ∀ r : List (E × Bool),
      routeClass (r.map f) = Sym2.map (Cycle.map f) (routeClass r) := fun r => by
    have e : ((r.map f).reverse.map otherEnd) = (r.reverse.map otherEnd).map f := by
      rw [← List.map_reverse, List.map_map, List.map_map]
      exact List.map_congr_left fun d _ => (hf d).symm
    simp only [routeClass, Sym2.map_mk, Cycle.reverse_coe, Cycle.map_coe, e]
  have hG : Function.Injective (Sym2.map (Cycle.map f)) := by
    refine Sym2.map.injective (Function.LeftInverse.injective (g := Cycle.map f.symm) fun c => ?_)
    induction c using Quotient.inductionOn'
    rename_i r
    show Cycle.map f.symm (Cycle.map f (r : Cycle (E × Bool))) = (r : Cycle (E × Bool))
    simp [Cycle.map_coe, List.map_map]
  unfold XTropicalPoint.value
  rw [← hb, ← hb']
  unfold XTropicalPoint.curveValue
  congr 1
  · have h1 : (fun s => (routeClass (l'.route (F s)),
        Matrix.trace (l'.transport b' (F s) (Function.minimalPeriod l'.next (F s)) ^
          l'.mult (F s)))) =
        Prod.map (Sym2.map (Cycle.map f)) id ∘ fun s => (routeClass (l.route s),
          Matrix.trace (l.transport b s (Function.minimalPeriod l.next s) ^ l.mult s)) := by
      funext s
      simp only [Function.comp_apply, Prod.map_apply, id, hroute, hclass, hmult, hper, htrans]
    rw [hclosed, Finset.map_eq_image, Finset.image_image]
    simp only [Function.comp_def]
    rw [h1, ← Finset.image_image, Finset.prod_image fun x _ y _ h =>
      (hG.prodMap Function.injective_id) h]
    rfl
  · have h1 : (fun s => (s(F s, l'.rev (l'.lastSwitch (F s))),
        (l'.transport b' (F s) (l'.lastTime (F s)) *
          XTropicalPoint.aCross b' (l'.lastSwitch (F s)).1.1) 0 1)) =
        Prod.map (Sym2.map F) id ∘ fun s => (s(s, l.rev (l.lastSwitch s)),
          (l.transport b s (l.lastTime s) * XTropicalPoint.aCross b (l.lastSwitch s).1.1) 0 1) := by
      funext s
      simp only [Function.comp_apply, Prod.map_apply, id, Sym2.map_mk, hlastS, hrev, hlast,
        htrans, XTropicalPoint.aCross]
      simp only [hF, hbb]
    rw [hinitial, Finset.map_eq_image, Finset.image_image]
    simp only [Function.comp_def]
    rw [h1, ← Finset.image_image, Finset.prod_image fun x _ y _ h =>
      ((Sym2.map.injective F.injective).prodMap Function.injective_id) h]
    rfl

/-- **The second map of the pairing is equivariant under the isomorphisms of ribbon graphs**:
its function of the lamination carried over is the pull-back of the function of the lamination
by the relabelling of the coordinates. -/
theorem canonicalPairing_snd_map :
    (canonicalPairing Γ').2 l' = l.value fun e => coord (f (e, false)).1 := by
  refine value_map f hf hrot l l' hl _ coord fun d => ?_
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · show coord (f (otherEnd (e, false))).1 = _
    rw [hf]
    rfl

end Relabelling

section RelabellingA

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ Γ' : TrivalentRibbonGraph E}
  (f : Equiv.Perm (E × Bool)) (hf : ∀ d, f (otherEnd d) = otherEnd (f d))
  (hrot : ∀ d, f (Γ.rot d) = Γ'.rot (f d)) (l : ATropicalPoint Γ) (l' : ATropicalPoint Γ')
  (hl : ∀ d, l'.coord (f d).1 = l.coord d.1)
include hf hrot hl

/-- **The canonical map `I_A` is equivariant under the isomorphisms of ribbon graphs**, on
every surface and for every lamination. -/
theorem aValue_map {K : Type*} [Field K] (x x' : E → K) (hx : ∀ d, x' (f d).1 = x d.1) :
    l'.value x' = l.value x := by
  classical
  have hcorner : ∀ d, l'.corner (f d) = l.corner d := fun d => by
    simp only [ATropicalPoint.corner, ← map_left f hf hrot, ← map_right f hf hrot, hl]
  have hloop : ∀ d, l'.loopWeight (f d) = l.loopWeight d := fun d => by
    have hs : (Finset.univ.filter fun d' => Γ'.hole d' = Γ'.hole (f d)) =
        (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).map f.toEmbedding := by
      ext t
      obtain ⟨u, rfl⟩ := f.surjective t
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hole_map_eq_iff f hf hrot]
    unfold ATropicalPoint.loopWeight
    simp only [hs, Finset.inf'_map, Function.comp_def, Equiv.coe_toEmbedding, hcorner]
  have hbundle : ∀ d, l'.bundle (f d) = l.bundle d := fun d => by
    simp only [ATropicalPoint.bundle, hcorner, hloop]
  have hwidth : ∀ d, l'.width (f d) = l.width d := fun d => by
    simp only [ATropicalPoint.width, ← map_right f hf hrot, ← hf, hbundle]
  let F : (E × Bool) × ℕ ↪ (E × Bool) × ℕ := (f.prodCongr (Equiv.refl ℕ)).toEmbedding
  have hF : ∀ s, F s = (f s.1, s.2) := fun _ => rfl
  have hstrands : l'.strands = l.strands.map F := by
    ext t
    obtain ⟨⟨d, j⟩, rfl⟩ := (f.prodCongr (Equiv.refl ℕ)).surjective t
    refine Iff.trans ?_ (Finset.mem_map' F).symm
    simp [ATropicalPoint.strands, hwidth]
  have hnext : ∀ s, l'.next (F s) = F (l.next s) := fun s => by
    simp only [ATropicalPoint.next, hF, hbundle, ← map_left f hf hrot, ← map_right f hf hrot,
      hwidth]
    split_ifs <;> rfl
  have hclosedRoute : ∀ n s₀ s, closedRoute l'.next Prod.fst (F s₀) n (F s) =
      (closedRoute l.next Prod.fst s₀ n s).map (List.map f) := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro s₀ s
      simp only [closedRoute, hnext, F.injective.eq_iff]
      split_ifs
      · rfl
      · rw [ih]
        cases closedRoute l.next Prod.fst s₀ n (l.next s) <;> rfl
  have hroute : ∀ s, l'.route (F s) = (l.route s).map f := fun s => by
    simp only [ATropicalPoint.route, hstrands, Finset.card_map, hclosedRoute]
    cases closedRoute l.next Prod.fst s l.strands.card s <;> rfl
  have hmult : ∀ s, l'.mult (F s) = l.mult s := fun s => by
    unfold ATropicalPoint.mult
    rw [hstrands, Finset.filter_map, Finset.card_map]
    refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
    simp only [Function.comp_apply, hroute, (List.map_injective_iff.2 f.injective).eq_iff]
  have hmat : ∀ r : List (E × Bool), loopMatrix Γ' (xLeftStep x') (xRightStep x') (r.map f) =
      loopMatrix Γ (xLeftStep x) (xRightStep x) r := by
    have hp : ∀ r : List (E × Bool), pathMatrix Γ' (xLeftStep x') (xRightStep x') (r.map f) =
        pathMatrix Γ (xLeftStep x) (xRightStep x) r := by
      intro r
      induction r with
      | nil => rfl
      | cons d r ih =>
        cases r with
        | nil => rfl
        | cons d' r =>
          simp only [List.map_cons, pathMatrix] at ih ⊢
          rw [ih]
          simp only [← map_left f hf hrot, f.injective.eq_iff, xLeftStep, xRightStep, hx]
    intro r
    unfold loopMatrix
    rw [← List.map_take, ← List.map_append, hp]
  have hclass : ∀ r : List (E × Bool),
      routeClass (r.map f) = Sym2.map (Cycle.map f) (routeClass r) := fun r => by
    have e : ((r.map f).reverse.map otherEnd) = (r.reverse.map otherEnd).map f := by
      rw [← List.map_reverse, List.map_map, List.map_map]
      exact List.map_congr_left fun d _ => (hf d).symm
    simp only [routeClass, Sym2.map_mk, Cycle.reverse_coe, Cycle.map_coe, e]
  have hG : Function.Injective (Sym2.map (Cycle.map f)) := by
    refine Sym2.map.injective (Function.LeftInverse.injective (g := Cycle.map f.symm) fun c => ?_)
    induction c using Quotient.inductionOn'
    rename_i r
    show Cycle.map f.symm (Cycle.map f (r : Cycle (E × Bool))) = (r : Cycle (E × Bool))
    simp [Cycle.map_coe, List.map_map]
  have hε : Function.Injective fun e => (f (e, false)).1 := by
    intro e₁ e₂ h
    rcases hh : f (e₁, false) with ⟨u, b⟩
    rcases hh2 : f (e₂, false) with ⟨u', b'⟩
    have hu : u = u' := by simpa [hh, hh2] using h
    subst hu
    by_cases hb : b = b'
    · subst hb
      exact congrArg Prod.fst (f.injective (hh.trans hh2.symm))
    · have : f (e₁, false) = f (otherEnd (e₂, false)) := by
        rw [hf, hh, hh2]
        cases b <;> cases b' <;> first | exact absurd rfl hb | rfl
      exact congrArg Prod.fst (f.injective this)
  unfold ATropicalPoint.value
  congr 1
  · exact (Fintype.prod_bijective _ (Finite.injective_iff_bijective.1 hε) _ _ fun e => by
      rw [hl (e, false), hx (e, false)]).symm
  · have h1 : (fun s => (routeClass (l'.route (F s)), Matrix.trace
          (loopMatrix Γ' (xLeftStep x') (xRightStep x') (l'.route (F s)) ^ l'.mult (F s)))) =
        Prod.map (Sym2.map (Cycle.map f)) id ∘ fun s => (routeClass (l.route s), Matrix.trace
          (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)) := by
      funext s
      simp only [Function.comp_apply, Prod.map_apply, id, hroute, hclass, hmult, hmat]
    rw [hstrands, Finset.map_eq_image, Finset.image_image]
    simp only [Function.comp_def]
    rw [h1, ← Finset.image_image, Finset.prod_image fun x _ y _ h =>
      (hG.prodMap Function.injective_id) h]
    rfl

/-- **The first map of the pairing is equivariant under the isomorphisms of ribbon graphs.** -/
theorem canonicalPairing_fst_map :
    (canonicalPairing Γ').1 l' = l.value fun e => coord (f (e, false)).1 := by
  refine aValue_map f hf hrot l l' hl _ coord fun d => ?_
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · show coord (f (otherEnd (e, false))).1 = _
    rw [hf]
    rfl

end RelabellingA

section Orientations

open AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- **The second map intertwines the involutions of every set of holes**, on every surface and
for every lamination: when `l'` consists of the curves of `l` with the orientations reversed at
exactly the holes of `τ`, its function is the pull-back of the function of `l` by the involution
of the holes of `τ`. -/
theorem canonicalPairing_snd_symmDiff (l l' : XTropicalPoint Γ) (τ : Finset Γ.Hole)
    (hcurves : ∀ a : E → FractionRing (MvPolynomial E ℤ), l'.curveValue a = l.curveValue a)
    (hor : l'.reversedHoles = symmDiff l.reversedHoles τ) :
    (canonicalPairing Γ).2 l' = l.value (extendedChart Γ (τ, [])) := by
  rw [extendedChart_eq]
  show l'.value coord = l.value (twist Γ τ coord)
  unfold XTropicalPoint.value
  rw [hcurves, hor, twist_twist Γ _ _ _ (horocycleLength_coord_ne_zero Γ)]

/-- The pull-back of the function of any lamination by the involution of any set `τ` of holes
is the function of its curves times the horocycle length of each hole that is then reversed, to
the power of the number of ends of curves at the hole. -/
theorem canonicalPairing_snd_twist (l : XTropicalPoint Γ) (τ : Finset Γ.Hole) :
    l.value (extendedChart Γ (τ, [])) =
      l.curveValue coord * ∏ p, horocycleLength Γ coord p ^
        (if p ∈ symmDiff l.reversedHoles τ then (l.holeSum p).natAbs else 0) := by
  rw [extendedChart_eq]
  show l.value (twist Γ τ coord) = _
  unfold XTropicalPoint.value
  rw [twist_twist Γ _ _ _ (horocycleLength_coord_ne_zero Γ),
    curveValue_scaled l coord (fun p => if p ∈ symmDiff l.reversedHoles τ then
      horocycleLength Γ coord p else 1) (fun p => by
        split_ifs
        · exact horocycleLength_coord_ne_zero Γ p
        · exact one_ne_zero) _ (fun d => twist_fst Γ _ _ d) coord_ne_zero]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp

end Orientations




section Examples

open AtlasSanity

/-- The automorphism of the theta graph of the sphere with three punctures that exchanges the
edges `0` and `1` and the two vertices. -/
def pantsSwap : Equiv.Perm (Fin 3 × Bool) :=
  Equiv.prodCongr (Equiv.swap 0 1) Equiv.boolNot

/-- The four orientations of the arc along the edge `2` of the sphere with three punctures,
which joins two different holes: its coordinates in the four cases, and their reversed holes. -/
theorem pants_orientations_reversedHoles :
    let q := pants.hole (1, false)
    let r := pants.hole (0, true)
    (XTropicalPoint.ofCoord (Pi.single 2 1) : XTropicalPoint pants).reversedHoles = ∅ ∧
    arcTwist.reversedHoles = {q} ∧
    (XTropicalPoint.ofCoord ![-1, 1, 0] : XTropicalPoint pants).reversedHoles = {r} ∧
    (XTropicalPoint.ofCoord ![0, 0, -1] : XTropicalPoint pants).reversedHoles = {q, r} := by
  decide

/-- **The second map intertwines the whole group of the involutions at two different holes.**
The functions of the arc along the edge `2` of the sphere with three punctures, with its three
other orientations, are the pull-backs of its function by the involutions of one, the other or
both of the holes at its ends. -/
theorem canonicalPairing_pants_snd_orientations :
    let q := pants.hole (1, false)
    let r := pants.hole (0, true)
    let arc : XTropicalPoint pants := .ofCoord (Pi.single 2 1)
    q ≠ r ∧
    (canonicalPairing pants).2 arcTwist = arc.value (extendedChart pants ({q}, [])) ∧
    (canonicalPairing pants).2 (.ofCoord ![-1, 1, 0]) = arc.value (extendedChart pants ({r}, [])) ∧
    (canonicalPairing pants).2 (.ofCoord ![0, 0, -1]) =
        arc.value (extendedChart pants ({q, r}, [])) := by
  intro q r arc
  have hr : horocycleLength pants coord r = coord 1 / (coord 0 * coord 2) +
      coord 1 / (coord 2 * coord 0) := by
    have h := horocycleLength_map (Γ := pants) (Γ' := pants) pantsSwap (by decide) (by decide)
      (K := FractionRing (MvPolynomial (Fin 3) ℤ)) (a := fun e => coord (Equiv.swap 0 1 e))
      (a' := coord) (fun d => rfl) (1, false)
    rw [pants_horocycleLength, show pantsSwap (1, false) = (0, true) by decide,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] at h
    exact h
  refine ⟨by decide, canonicalPairing_pants_snd_arcTwist, ?_, ?_⟩
  · have h := canonicalPairing_snd_map (Γ := pants) (Γ' := pants) pantsSwap (by decide) (by decide)
      arcTwist (.ofCoord ![-1, 1, 0]) (by decide)
    rw [h, value_of_nonneg arc (by decide)]
    have hv := arcTwist_value
      (fun e => (coord (pantsSwap (e, false)).1 : FractionRing (MvPolynomial (Fin 3) ℤ)))
      (coord_ne_zero _) (coord_ne_zero _) (coord_ne_zero _)
    refine hv.trans ?_
    have e : pants.hole (2, false) = r ∧ pants.hole (2, true) ≠ r := by decide
    have h0 := coord_ne_zero (0 : Fin 3)
    have h2 := coord_ne_zero (2 : Fin 3)
    simp [arc, Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord, extendedChart_eq, aChart, twist,
      e.1, e.2,
      hr, pantsSwap]
    field_simp
    ring
  · rw [canonicalPairing_snd, canonicalX_of_nonpos _ (by decide), value_of_nonneg arc (by decide)]
    have e : (pants.hole (2, false) = q ∨ pants.hole (2, false) = r) ∧
        (pants.hole (2, true) = q ∨ pants.hole (2, true) = r) := by decide
    simp [arc, Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord, extendedChart_eq, aChart, twist,
      e.1, e.2]

/-- **The first map is equivariant under the mapping classes that are a flip followed by an
isomorphism back to the graph**, for every lamination:
the function of the image lamination, at the image point, is the function of the lamination. -/
theorem canonicalPairing_fst_mappingClass {E : Type*} [Fintype E] [DecidableEq E]
    {Γ : TrivalentRibbonGraph E} (k : E) (hk : ¬ Γ.IsLoop k) (f : Equiv.Perm (E × Bool))
    (hf : ∀ d, f (otherEnd d) = otherEnd (f d)) (hrot : ∀ d, f ((Γ.flip k).rot d) = Γ.rot (f d))
    (l l' : ATropicalPoint Γ) (hl : ∀ d, l'.coord (f d).1 = l.chart (∅, [k]) d.1)
    (x : E → FractionRing (MvPolynomial E ℤ)) (hx : ∀ d, x (f d).1 = xAtlas Γ [k] d.1) :
    l'.value x = (canonicalPairing Γ).1 l :=
  (aValue_map f hf hrot (.ofCoord (l.chart (∅, [k]))) l' (fun d => hl d) _ x hx).trans
    (canonicalPairing_fst_flip_xAtlas Γ l k hk)

/-- The isomorphism to the theta graph of the once-punctured torus from its flip at the edge
`0`. -/
def torusTwist : Equiv.Perm (Fin 3 × Bool) where
  toFun d := (Equiv.swap 0 1 d.1, xor d.2 (d.1 == 1))
  invFun d := (Equiv.swap 0 1 d.1, xor d.2 (d.1 == 0))
  left_inv := by decide
  right_inv := by decide

/-- **The second map is equivariant under a mapping class of the once-punctured torus**, the
Dehn twist given by the flip at the edge `0` and the isomorphism `torusTwist`. It fixes the
closed curve `(1, -1, 0)`, and so the function of the curve, and carries the arc `(-1, 0, 2)` to
the arc `(0, 1, 0)`. -/
theorem canonicalPairing_torus_snd_mappingClass :
    (∀ d, torusTwist (otherEnd d) = otherEnd (torusTwist d)) ∧
    (∀ d, torusTwist ((torus.flip 0).rot d) = torus.rot (torusTwist d)) ∧
    (∀ d, loopOne.coord (torusTwist d).1 = loopOne.chart [0] d.1) ∧
    (∀ d, (single 1).coord (torusTwist d).1 = flipArc.chart [0] d.1) ∧
    loopOne.value ![coord 1, aAtlas torus [0] 0, coord 2] =
      (canonicalPairing torus).2 loopOne ∧
    (single 1).value ![coord 1, aAtlas torus [0] 0, coord 2] =
      (canonicalPairing torus).2 flipArc := by
  have e := aAtlas_torus_flip.1
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [canonicalPairing_torus_snd_loopOne, loopOne_value _ (coord_ne_zero 1)
      (aAtlas_ne_zero torus _ 0), e]
    have h0 := coord_ne_zero (0 : Fin 3)
    have h1 := coord_ne_zero (1 : Fin 3)
    have h := aAtlas_ne_zero torus [0] 0
    rw [e] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hS := (div_ne_zero_iff.1 h).1
    field_simp
    ring
  · rw [canonicalPairing_torus_snd_flipArc, single_value, Matrix.cons_val_one,
      Matrix.cons_val_zero, e]

end Examples

section ClosedCurveFlip

open AtlasSanity

/-- The closed curve `(1, -1, 0)` of the once-punctured torus in the chart of the theta graph
flipped at the edge `0`, where its coordinates are `(-1, 1, 0)`. -/
def loopOneFlip : XTropicalPoint (torus.flip 0) := .ofCoord ![-1, 1, 0]

/-- The function of the closed curve `(-1, 1, 0)` on the flipped graph: the trace of its
monodromy in the coordinates `b` of the flipped chart. The flipped graph is isomorphic to the
theta graph, and the isomorphism carries the curve to `(1, -1, 0)`. -/
theorem loopOneFlip_value {K : Type*} [Field K] (b : Fin 3 → K) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) :
    loopOneFlip.value b = (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) / (b 0 * b 1) := by
  have hb : ∀ d, ![b 1, b 0, b 2] (torusTwist d).1 = b d.1 := by
    rintro ⟨e, u⟩
    fin_cases e <;> rfl
  rw [← value_map torusTwist (by decide) (by decide) loopOneFlip loopOne (by decide) b _ hb,
    loopOne_value ![b 1, b 0, b 2] h1 h0]
  simp [add_comm (b 1 ^ 2), mul_comm (b 1)]

/-- **The second map does not depend on the chart, for a closed curve.** On the
once-punctured torus the closed curve `(1, -1, 0)` has the coordinates `(-1, 1, 0)` in the
chart flipped at the edge `0`, and its function computed on the flipped graph, with the
coordinates of the flipped chart put in, is its function in the chart of the theta graph. -/
theorem canonicalPairing_torus_snd_loopOne_flip :
    loopOne.chart [0] = ![-1, 1, 0] ∧
      (XTropicalPoint.ofCoord (loopOne.chart [0]) : XTropicalPoint (torus.flip 0)).value
        (aAtlas torus [0]) = (canonicalPairing torus).2 loopOne := by
  refine ⟨loopOne_chart.1, ?_⟩
  rw [loopOne_chart.1]
  obtain ⟨e0, e1, e2⟩ := aAtlas_torus_flip
  have h0 := coord_ne_zero (0 : Fin 3)
  have h1 := coord_ne_zero (1 : Fin 3)
  have h : (coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ 2 + coord 2 ^ 2 ≠ 0 := by
    rw [pow_two, pow_two]
    exact (SubtractionFree.add (.mul (.coord 1) (.coord 1))
      (.mul (.coord 2) (.coord 2))).ne_zero
  show loopOneFlip.value (aAtlas torus [0]) = _
  rw [loopOneFlip_value _ (aAtlas_ne_zero torus _ 0) (aAtlas_ne_zero torus _ 1),
    canonicalPairing_torus_snd_loopOne, e0, e1, e2]
  field_simp
  ring

end ClosedCurveFlip

section PantsFlip

open AtlasSanity

/-- The arc `(1, 0, 0)` of the sphere with three punctures in the chart of the theta graph
flipped at the edge `0`, where its coordinates are `(-1, 1, 1)`. -/
def pantsFlip : XTropicalPoint (pants.flip 0) := .ofCoord ![-1, 1, 1]

set_option maxRecDepth 100000 in
/-- On the flipped graph the arc has three diagonal pieces, on the edges `1`, `0` and `2`,
which follow one another after one corner each, and it is not closed. -/
theorem pantsFlip_switches : pantsFlip.closed = ∅ ∧
    pantsFlip.initial = {((1, true), 0), ((2, false), 0)} ∧
    pantsFlip.next ((1, true), 0) = ((0, true), -1) ∧
    pantsFlip.next ((2, false), 0) = ((0, false), -1) := by
  rw [closed_eq, initial_eq]
  decide

set_option maxRecDepth 100000 in
/-- The arc ends, in either direction, two pieces after its first diagonal piece. -/
theorem pantsFlip_lastSwitch :
    (pantsFlip.lastTime ((1, true), 0) = 2 ∧
        pantsFlip.lastSwitch ((1, true), 0) = ((2, true), 0)) ∧
      pantsFlip.lastTime ((2, false), 0) = 2 ∧
        pantsFlip.lastSwitch ((2, false), 0) = ((1, false), 0) :=
  ⟨lastTime_eq_of_search pantsFlip (by decide), lastTime_eq_of_search pantsFlip (by decide)⟩

/-- The transport along the arc on the flipped graph, read in either direction: with the
coordinates `b` of the flipped chart its upper right entry is `2 * b 1 * b 2 / b 0`. -/
theorem pantsFlip_transport {K : Type*} [Field K] (b : Fin 3 → K) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) :
    (pantsFlip.transport b ((1, true), 0) 2 * XTropicalPoint.aCross b 2) 0 1 =
        2 * b 1 * b 2 / b 0 ∧
      (pantsFlip.transport b ((2, false), 0) 2 * XTropicalPoint.aCross b 1) 0 1 =
        2 * b 1 * b 2 / b 0 := by
  obtain ⟨-, -, n1, n2⟩ := pantsFlip_switches
  have e1 : (pants.flip 0).left (1, true) = (1, true) := by decide
  have e2 : (pants.flip 0).right (1, true) = (0, true) := by decide
  have e3 : (pants.flip 0).left (0, true) = (2, true) := by decide
  have e4 : (pants.flip 0).right (0, true) = (2, false) := by decide
  have e5 : (pants.flip 0).left (2, false) = (2, false) := by decide
  have e6 : (pants.flip 0).right (2, false) = (0, false) := by decide
  have e7 : (pants.flip 0).left (0, false) = (1, false) := by decide
  have e8 : (pants.flip 0).right (0, false) = (1, true) := by decide
  have s1 : pantsFlip.IsSwitch ((1, true), 0) := by decide
  have s2 : pantsFlip.IsSwitch ((0, true), -1) := by decide
  have s3 : pantsFlip.IsSwitch ((2, false), 0) := by decide
  have s4 : pantsFlip.IsSwitch ((0, false), -1) := by decide
  constructor <;>
  · simp [XTropicalPoint.transport, List.range_succ, XTropicalPoint.stepMatrix, n1, n2, s1, s2,
      s3, s4, XTropicalPoint.cornerTerm, e1, e2, e3, e4, e5, e6, e7, e8, XTropicalPoint.aCross,
      XTropicalPoint.aCorner, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring

/-- The function of the lamination `(-1, 1, 1)` on the flipped theta graph of the sphere with
three punctures, at the point with the coordinates `b` in the flipped chart. -/
theorem pantsFlip_value {K : Type*} [Field K] (b : Fin 3 → K) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h2 : b 2 ≠ 0) : pantsFlip.value b = 2 * b 1 * b 2 / b 0 := by
  obtain ⟨hc, hi, -⟩ := pantsFlip_switches
  obtain ⟨⟨t1, z1⟩, t2, z2⟩ := pantsFlip_lastSwitch
  obtain ⟨hm1, hm2⟩ := pantsFlip_transport b h0 h1 h2
  have hne : pantsFlip.initial.Nonempty := by
    rw [hi]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  have key : ∀ s ∈ pantsFlip.initial,
      (s(s, pantsFlip.rev (pantsFlip.lastSwitch s)),
        (pantsFlip.transport b s (pantsFlip.lastTime s) *
          XTropicalPoint.aCross b (pantsFlip.lastSwitch s).1.1) 0 1) =
      (s((((1 : Fin 3), true), (0 : ℤ)), ((2, false), 0)), 2 * b 1 * b 2 / b 0) := by
    intro s hs
    rw [hi] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [t1, z1]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm1⟩
    · rw [t2, z2]
      exact Prod.mk.injEq .. ▸ ⟨by decide, hm2⟩
  have h2' := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne key
  rw [value_eq_curveValue pantsFlip b (by decide)]
  unfold XTropicalPoint.curveValue
  rw [h2', hc]
  simp

/-- **The second map does not depend on the chart, for an arc that the flip removes, on the
sphere with three punctures.** The arc `(1, 0, 0)` along the edge `0` has the coordinates
`(-1, 1, 1)` in the chart flipped at the edge `0`; its function computed on the flipped graph,
with the coordinates of the flipped chart put in, is the coordinate `A₀`: the Ptolemy
relation `A₀ A₀' = 2 A₁ A₂` of the quadrilateral around the edge `0`. -/
theorem canonicalPairing_pants_snd_flip :
    (XTropicalPoint.ofCoord ![1, 0, 0] : XTropicalPoint pants).chart [0] = ![-1, 1, 1] ∧
      (XTropicalPoint.ofCoord ((XTropicalPoint.ofCoord ![1, 0, 0] : XTropicalPoint pants).chart
        [0]) : XTropicalPoint (pants.flip 0)).value (aAtlas pants [0]) =
        (canonicalPairing pants).2 (.ofCoord ![1, 0, 0]) := by
  have hch : (XTropicalPoint.ofCoord ![1, 0, 0] : XTropicalPoint pants).chart [0] =
      ![-1, 1, 1] := by decide
  refine ⟨hch, ?_⟩
  rw [hch]
  have hl : ¬ pants.IsLoop 0 := by decide
  have hp : pants.rot (0, false) = (1, false) := by decide
  have hr : pants.rot (0, true) = (2, true) := by decide
  have hq : pants.rot (1, false) = (2, false) := by decide
  have hs : pants.rot (2, true) = (1, true) := by decide
  have h0 := coord_ne_zero (0 : Fin 3)
  have h1 := coord_ne_zero (1 : Fin 3)
  have h2 := coord_ne_zero (2 : Fin 3)
  have e : aAtlas pants [0] = aFlip pants 0 coord := rfl
  have e0 : aAtlas pants [0] 0 = (coord 1 * coord 2 + coord 2 * coord 1) / coord 0 := by
    rw [e]
    simp only [aFlip, if_neg hl, Function.update_self, hp, hr, hq, hs]
  have e1 : aAtlas pants [0] 1 = coord 1 := by
    rw [e]
    exact aFlip_of_ne _ _ _ _ (by decide)
  have e2 : aAtlas pants [0] 2 = coord 2 := by
    rw [e]
    exact aFlip_of_ne _ _ _ _ (by decide)
  show pantsFlip.value (aAtlas pants [0]) = _
  rw [pantsFlip_value _ (aAtlas_ne_zero pants _ 0) (aAtlas_ne_zero pants _ 1)
    (aAtlas_ne_zero pants _ 2), e0, e1, e2,
    canonicalPairing_snd_of_nonneg pants _ (by decide)]
  simp only [Fin.prod_univ_three, CanonicalXSanity.coord_ofCoord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_one,
    zpow_zero, mul_one]
  have h2' : (2 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 := by
    have h := (hasTropicalValue_one (E := Fin 3) (n := 0)).add hasTropicalValue_one
    rw [one_add_one_eq_two] at h
    exact h.ne_zero
  have hsum : (coord 1 * coord 2 + coord 2 * coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) =
      2 * (coord 1 * coord 2) := by ring
  rw [hsum]
  field_simp

end PantsFlip

section LoopAndArc

/-- The lamination on the once-punctured torus with the coordinates `(1, -1, 1)`, the sums of
the coordinates of the closed curve `(1, -1, 0)` and of the arc `(0, 0, 1)`. -/
def loopArc : XTropicalPoint torus := .ofCoord ![1, -1, 1]

set_option maxRecDepth 100000 in
/-- The lamination `(1, -1, 1)` is the union of a closed curve with four diagonal pieces and
of an arc with one diagonal piece, on the edge `2`. -/
theorem loopArc_switches : loopArc.switches.card = 6 ∧
    loopArc.initial = {((2, false), 0), ((2, true), 0)} ∧
    ((0, false), 0) ∈ loopArc.closed := by
  rw [closed_eq, initial_eq]
  decide

set_option maxRecDepth 100000 in
/-- The arc of `(1, -1, 1)` has a single diagonal piece. -/
theorem loopArc_lastSwitch :
    (loopArc.lastTime ((2, false), 0) = 0 ∧ loopArc.lastSwitch ((2, false), 0) = ((2, false), 0)) ∧
      loopArc.lastTime ((2, true), 0) = 0 ∧ loopArc.lastSwitch ((2, true), 0) = ((2, true), 0) :=
  ⟨lastTime_eq_of_search loopArc (by decide), lastTime_eq_of_search loopArc (by decide)⟩

set_option maxRecDepth 100000 in
/-- The function of the lamination `(1, -1, 1)` at the point with the coordinates `a`: the
trace of the monodromy along the closed curve times the `λ`-length of the arc. -/
theorem loopArc_value {K : Type*} [Field K] (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) :
    loopArc.value a = (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) / (a 0 * a 1) * a 2 := by
  obtain ⟨-, hi, hmem⟩ := loopArc_switches
  obtain ⟨⟨t1, z1⟩, t2, z2⟩ := loopArc_lastSwitch
  have hdata : ∀ s ∈ loopArc.closed,
      routeClass (loopArc.route s) = routeClass [((0 : Fin 3), false), (1, true)] ∧
      loopArc.mult s = 1 ∧ (loopArc.route s = [(0, false), (1, true)] ∨
        loopArc.route s = [(1, true), (0, false)] ∨ loopArc.route s = [(0, true), (1, false)] ∨
        loopArc.route s = [(1, false), (0, true)]) := by
    intro s hs
    obtain ⟨hs', hr, hm⟩ := closed_data loopArc hs
    rw [hr, hm]
    clear hr hm hs
    revert s
    decide
  have hL := fun s hs => (hdata s hs).2.2
  have keyc : ∀ s ∈ loopArc.closed,
      (routeClass (loopArc.route s),
        Matrix.trace (loopArc.transport a s (Function.minimalPeriod loopArc.next s) ^
          loopArc.mult s)) =
      (routeClass [((0 : Fin 3), false), (1, true)],
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) / (a 0 * a 1)) := by
    intro s hs
    have ha : ∀ d ∈ loopArc.route s, a d.1 ≠ 0 := by
      rcases hL s hs with h | h | h | h <;> simp [h, h0, h1]
    rw [trace_transport_eq loopArc a ha hs, (hdata s hs).1, (hdata s hs).2.1]
    congr 1
    have e1 : torus.left (0, false) = (2, true) := by decide
    have e2 : torus.right (0, false) = (1, true) := by decide
    have e3 : torus.left (1, true) = (0, false) := by decide
    have e4 : torus.right (1, true) = (2, false) := by decide
    have e5 : torus.left (0, true) = (2, false) := by decide
    have e6 : torus.right (0, true) = (1, false) := by decide
    have e7 : torus.left (1, false) = (0, true) := by decide
    have e8 : torus.right (1, false) = (2, true) := by decide
    rcases hL s hs with h | h | h | h <;> rw [h, loopMatrix_pair]
    · rw [if_neg (by decide), if_pos (by decide)]
      simp [aLeftStep, aRightStep, e1, e2, e3, e4, Matrix.trace_fin_two]
      field_simp
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp [aLeftStep, aRightStep, e1, e2, e3, e4, Matrix.trace_fin_two]
      field_simp
      ring
    · rw [if_neg (by decide), if_pos (by decide)]
      simp [aLeftStep, aRightStep, e5, e6, e7, e8, Matrix.trace_fin_two]
      field_simp
      ring
    · rw [if_pos (by decide), if_neg (by decide)]
      simp [aLeftStep, aRightStep, e5, e6, e7, e8, Matrix.trace_fin_two]
      field_simp
      ring
  have hne : loopArc.initial.Nonempty := by
    rw [hi]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  have keyi : ∀ s ∈ loopArc.initial,
      (s(s, loopArc.rev (loopArc.lastSwitch s)),
        (loopArc.transport a s (loopArc.lastTime s) *
          XTropicalPoint.aCross a (loopArc.lastSwitch s).1.1) 0 1) =
      (s((((2 : Fin 3), false), (0 : ℤ)), ((2, true), 0)), a 2) := by
    intro s hs
    rw [hi] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [t1, z1]
      exact Prod.mk.injEq .. ▸ ⟨by decide, by simp [transport_zero, XTropicalPoint.aCross]⟩
    · rw [t2, z2]
      exact Prod.mk.injEq .. ▸ ⟨by decide, by simp [transport_zero, XTropicalPoint.aCross]⟩
  have h2c := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _
    ⟨_, hmem⟩ keyc
  have h2i := fun inst => @prod_image_of_forall_eq _ _ K inst _ _ _ (fun p => p.2) _ hne keyi
  rw [value_eq_curveValue loopArc a (by decide)]
  unfold XTropicalPoint.curveValue
  rw [h2c, h2i]

/-- **Multiplicativity for a closed curve and a disjoint arc.** On the once-punctured torus
the closed curve `(1, -1, 0)` runs along the edges `0` and `1` and does not meet the arc
`(0, 0, 1)` along the edge `2`: the second map sends their union, whose coordinates are the
sums of theirs, to the product of their functions. -/
theorem canonicalPairing_torus_snd_loopArc :
    loopArc.coord = loopOne.coord + (single 2).coord ∧
      (canonicalPairing torus).2 loopArc =
        (canonicalPairing torus).2 loopOne * (canonicalPairing torus).2 (single 2) := by
  refine ⟨by decide, ?_⟩
  rw [canonicalPairing_torus_snd_loopOne]
  show loopArc.value coord = _ * (single 2).value coord
  rw [loopArc_value coord (coord_ne_zero 0) (coord_ne_zero 1), single_value]

end LoopAndArc

section Classes

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- **Multiplicativity for two closed curves that are not isotopic, on every surface.** When
the curves of a lamination that do not surround a hole are the parallel copies of two closed
curves with different closed paths on the graph, the first map gives the product of the two
traces of the powers of the monodromies, one for each curve, times the monomial of the loops
around the holes. -/
theorem canonicalPairing_fst_of_two_classes (l : ATropicalPoint Γ) {s₁ s₂ : (E × Bool) × ℕ}
    (hs₁ : s₁ ∈ l.strands) (hs₂ : s₂ ∈ l.strands)
    (hne : routeClass (l.route s₁) ≠ routeClass (l.route s₂))
    (h : ∀ s ∈ l.strands, routeClass (l.route s) = routeClass (l.route s₁) ∨
      routeClass (l.route s) = routeClass (l.route s₂)) :
    (canonicalPairing Γ).1 l = (∏ e, coord e ^ l.coord e) *
      (Matrix.trace
          (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (l.route s₁) ^ l.mult s₁) *
        Matrix.trace
          (loopMatrix Γ (xLeftStep coord) (xRightStep coord) (l.route s₂) ^ l.mult s₂)) :=
  value_of_forall_routeClass_eq_or l coord coord_ne_zero hs₁ hs₂ hne h

/-- Two closed curves of weight two on the twice-punctured torus that are disjoint and not
isotopic: the first map sends their union, whose coordinates are the sums of theirs, to the
product of their functions. -/
theorem canonicalPairing_torusTwo_fst_twoLoops :
    twoLoops.coord = lowerLoop.coord + upperLoop.coord ∧
      (canonicalPairing torusTwo).1 twoLoops =
        (canonicalPairing torusTwo).1 lowerLoop * (canonicalPairing torusTwo).1 upperLoop :=
  ⟨by decide, canonicalA_twoLoops⟩

end Classes

end CanonicalPairingSanity

end FockGoncharov
