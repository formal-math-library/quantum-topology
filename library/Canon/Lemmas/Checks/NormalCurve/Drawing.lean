/-
A normal multicurve drawn on the boundary, and its class.
-/
import Canon.Lemmas.Checks.CuspTriangulation.Homology
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Induced

/-!
# Normal multicurves drawn on the boundary

A normal multicurve is given by the directions of its arcs at the corners of the truncation
triangles.  It is drawn with evenly spaced crossings on each side and straight arcs, which are
disjoint.  The class of a normal multicurve in the peripheral homology is the class of the drawn
curve in the first singular homology of the boundary.

## Main definitions

* `Checks.NormalCurve.arcEnds`: the ends of an arc.
* `Checks.NormalCurve.drawnChain`: the drawn multicurve as a singular chain.

## Main results

* `Checks.NormalCurve.disjoint_arcs`: the arcs are disjoint.
* `Checks.NormalCurve.exists_addEquiv_homologyClass`: the class of a normal multicurve.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra SpineCalculus AlgebraicTopology

universe u

namespace Checks.NormalCurve

/-- Two nested chords at a corner of a triangle do not meet. -/
theorem nested {s s' r r' u v : ℝ} (h : s < r) (h' : s' < r') (hs : 0 < s) (hs' : 0 < s')
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) (e : (1 - u) * s = (1 - v) * r)
    (e' : u * s' = v * r') : False := by
  have h1 : v ≤ u := not_lt.1 fun hlt => by nlinarith
  have h2 : u ≤ v := not_lt.1 fun hlt => by nlinarith
  obtain rfl := le_antisymm h1 h2
  have h3 : v * (r' - s') = 0 := by linarith
  obtain rfl | h3 := mul_eq_zero.1 h3 <;> linarith

/-- Two chords at different corners of a triangle do not meet. -/
theorem apart {s s' r r' u v : ℝ} (h : s + r < 1) (hs : 0 < s) (hr : 0 < r) (hs' : s' < 1)
    (hr' : r' < 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (e : u * s' = v * r')
    (e' : (1 - u) * s + (1 - v) * r + v * r' = 1) : False := by
  have h1 : v * r' ≤ u := by nlinarith
  have h2 : v * r' ≤ v := by nlinarith
  have h3 : v * r' < 1 := by nlinarith
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 h1), mul_nonneg hr.le (sub_nonneg.2 h2)]

/-- The point of the side opposite to `b` of the truncation triangle at `a` that lies at the part
`s` of the way from the corner `c` to the other corner; the centre for wrong names. -/
def sideDot (a b c : Fin 4) (s : unitInterval) : trianglePoints a :=
  ⟨fun d => if d = a then 2 / 3 else if b = a ∨ c = a ∨ b = c then 1 / 9 else if d = b then 0 else
    if d = c then (1 - s) / 3 else s / 3, by
    have h0 := s.2.1
    have h1 := s.2.2
    refine ⟨⟨fun d => ?_, ?_⟩, by simp⟩
    · dsimp only
      split_ifs <;> positivity
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_four] <;> ring⟩

/-- The place of the `k`-th of `n` crossings of a side. -/
def spot (n k : ℕ) : unitInterval :=
  ⟨min ((k + 1) / (n + 1)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

/-- The place as a number. -/
theorem coe_spot {n k : ℕ} (h : k < n) : (spot n k : ℝ) = (k + 1) / (n + 1) :=
  min_eq_left <| (div_le_one (by positivity)).2 (by gcongr)

/-- The places lie inside the side. -/
theorem spot_lt_one {n k : ℕ} (h : k < n) : (spot n k : ℝ) < 1 := by
  rw [coe_spot h, div_lt_one (by positivity)]
  gcongr

/-- The places are not the corner. -/
theorem spot_pos {n k : ℕ} (h : k < n) : 0 < (spot n k : ℝ) := by
  rw [coe_spot h]
  positivity

/-- The place counted from the other end. -/
theorem symm_spot {n k : ℕ} (h : k < n) : unitInterval.symm (spot n k) = spot n (n - 1 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show k + m + 1 - 1 - k = m by omega]
  refine Subtype.ext ?_
  rw [unitInterval.coe_symm_eq, coe_spot h, coe_spot (by omega)]
  push_cast
  field_simp
  ring

/-- Gluing maps carry the points of a side to those of the glued side. -/
theorem sideDot_map (g : Perm (Fin 4)) (a b c : Fin 4) (s : unitInterval) :
    (sideDot (g a) (g b) (g c) s).1 = (sideDot a b c s).1 ∘ g.symm := funext fun d => by
  obtain ⟨d, rfl⟩ := g.surjective d
  simp [sideDot]

/-- A side read from its other end. -/
theorem sideDot_symm (π : Perm (Fin 4)) (s : unitInterval) :
    sideDot (π 0) (π 1) (π 3) (unitInterval.symm s) = sideDot (π 0) (π 1) (π 2) s := by
  refine Subtype.ext (funext fun d => ?_)
  obtain ⟨d, rfl⟩ := π.surjective d
  fin_cases d <;> simp [sideDot]

/-- The coordinate of the points of a side at the vertex opposite to it. -/
theorem sideDot_apply {a b c : Fin 4} (hab : b ≠ a) (hac : c ≠ a) (hbc : b ≠ c) (s : unitInterval) :
    (sideDot a b c s).1 b = 0 := by
  simp [sideDot, hab, hac, hbc]

variable {V : Type*} [AddCommGroup V]

/-- The sum of `F 0`, `F 1`, … with the signs of a list of directions. -/
def signedSum (l : List Bool) (F : ℕ → V) : V :=
  ∑ i ∈ range l.length, (if l.getD i true then (1 : ℤ) else -1) • F i

/-- The signed sum over a list in two parts. -/
theorem signedSum_append (l l' : List Bool) (F : ℕ → V) :
    signedSum (l ++ l') F = signedSum l F + signedSum l' fun i => F (l.length + i) := by
  rw [signedSum, List.length_append, sum_range_add]
  refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
  · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- The signed sum over the list read from the other end and the other side. -/
theorem signedSum_opposed (l : List Bool) (F : ℕ → V) :
    signedSum (opposed l) F = -signedSum l fun i => F (l.length - 1 - i) := by
  have hl : (opposed l).length = l.length := by simp [opposed]
  rw [signedSum, signedSum, hl, ← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have h : (opposed l).getD (l.length - 1 - i) true = !l.getD i true := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
    simp only [opposed, List.getElem_map, List.getElem_reverse]
    congr 2
    omega
  rw [h]
  cases l.getD i true <;> simp

/-- A constant is counted with signs. -/
theorem signedSum_const (l : List Bool) (v : V) :
    (signedSum l fun _ => v) = signedCount l • v := by
  induction l with
  | nil => simp [signedSum, signedCount]
  | cons x l ih =>
    have := signedSum_append [x] l fun _ => v
    rw [List.singleton_append, ih] at this
    rw [this, show x :: l = [x] ++ l from rfl, signedCount_append, add_smul]
    simp [signedSum, signedCount]

/-- Signed sums only use the places of the list. -/
theorem signedSum_congr {l : List Bool} {F G : ℕ → V} (h : ∀ i < l.length, F i = G i) :
    signedSum l F = signedSum l G :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

/-- Signed sums add up. -/
theorem signedSum_add (l : List Bool) (F G : ℕ → V) :
    (signedSum l fun i => F i + G i) = signedSum l F + signedSum l G := by
  simp only [signedSum, smul_add, sum_add_distrib]

/-- Signed sums of differences. -/
theorem signedSum_sub (l : List Bool) (F G : ℕ → V) :
    (signedSum l fun i => F i - G i) = signedSum l F - signedSum l G := by
  simp only [signedSum, smul_sub, sum_sub_distrib]

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} (γ : T.NormalMulticurve)

/-- The number of crossings of the multicurve with the side opposite to `b` of the truncation
triangle at `a`: its arcs at the two corners there. -/
def crossingNumber (t : T.Tet) (a b : Fin 4) : ℕ :=
  ∑ c with c ≠ b, (γ.arcs t a c).length

/-- The ends of the `i`-th arc at the corner `π 2` of the triangle at `π 0`: its crossings with the
sides opposite to `π 3` and to `π 1`, where the crossings of each side are spaced evenly. -/
def arcEnds (t : T.Tet) (π : Perm (Fin 4)) (i : ℕ) : Fin 2 → trianglePoints (π 0) :=
  ![sideDot (π 0) (π 3) (π 2) (spot (crossingNumber γ t (π 0) (π 3)) i),
    sideDot (π 0) (π 1) (π 2) (spot (crossingNumber γ t (π 0) (π 1)) i)]

/-- **The drawn multicurve** as a singular chain: its arcs are straight segments, and for an even
ordering `π` those around the corner `π 2` with direction `true` run to the side opposite to `π 1`,
the others from it. -/
def drawnChain : singularChain M 1 :=
  ∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1, ∑ i ∈ range (γ.arcs t (π 0) (π 2)).length,
    Finsupp.single (triangleSimplex T t (π 0) (arcEnds γ t π i))
      (if (γ.arcs t (π 0) (π 2)).getD i true then 1 else -1)

/-- The crossings of a side. -/
theorem length_sideCrossings (t : T.Tet) (π : Perm (Fin 4)) :
    (sideCrossings γ.arcs t π).length = crossingNumber γ t (π 0) (π 1) := by
  have h : (univ.filter fun c => c ≠ π 1) = {π 0, π 2, π 3} := by
    ext c
    obtain ⟨c, rfl⟩ := π.surjective c
    simp only [mem_filter, mem_univ, true_and, ne_eq, π.injective.eq_iff, mem_insert, mem_singleton]
    revert c
    decide
  rw [crossingNumber, h, sum_insert (by simp [π.injective.eq_iff]),
    sum_insert (by simp [π.injective.eq_iff]), sum_singleton, γ.arcs_self, sideCrossings]
  simp

/-- The points of an arc. -/
theorem exists_of_mem_segment (t : T.Tet) (π : Perm (Fin 4)) (i : ℕ) {x : Fin 4 → ℝ}
    (hx : x ∈ segment ℝ (arcEnds γ t π i 0).1 (arcEnds γ t π i 1).1) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      x (π 1) = (1 - u) * (spot (crossingNumber γ t (π 0) (π 3)) i / 3) ∧
        x (π 3) = u * (spot (crossingNumber γ t (π 0) (π 1)) i / 3) ∧
          x (π 1) + x (π 2) + x (π 3) = 1 / 3 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  obtain rfl : a = 1 - b := by linarith
  refine ⟨b, hb, by linarith, ?_, ?_, ?_⟩ <;> simp [arcEnds, sideDot]
  ring

/-- The crossings of a side are the arcs at its two ends. -/
theorem crossingNumber_eq (t : T.Tet) (π : Perm (Fin 4)) : crossingNumber γ t (π 0) (π 1) =
    (γ.arcs t (π 0) (π 2)).length + (γ.arcs t (π 0) (π 3)).length := by
  rw [← length_sideCrossings, sideCrossings]
  simp

/-- An arc crosses the sides at its corner. -/
theorem lt_crossingNumber {t : T.Tet} {a b c : Fin 4} (h : c ≠ b) {i : ℕ}
    (hi : i < (γ.arcs t a c).length) : i < crossingNumber γ t a b :=
  hi.trans_le (single_le_sum (f := fun c => (γ.arcs t a c).length) (fun _ _ => Nat.zero_le _)
    (mem_filter.2 ⟨mem_univ c, h⟩))

/-- Arcs at two corners of a triangle are disjoint. -/
theorem disjoint_arcs_of_eq (t : T.Tet) {π σ : Perm (Fin 4)} (h0 : σ 0 = π 0) (h1 : σ 1 = π 3)
    (h2 : σ 2 = π 1) {i j : ℕ} (hi : i < (γ.arcs t (π 0) (π 2)).length)
    (hj : j < (γ.arcs t (σ 0) (σ 2)).length) :
    Disjoint (segment ℝ (arcEnds γ t π i 0).1 (arcEnds γ t π i 1).1)
      (segment ℝ (arcEnds γ t σ j 0).1 (arcEnds γ t σ j 1).1) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, hu1, e1, e3, e⟩ := exists_of_mem_segment γ t π i hx
  obtain ⟨v, hv, hv1, e1', e3', -⟩ := exists_of_mem_segment γ t σ j hx'
  have h3 : σ 3 = π 2 := by
    clear * - h0 h1 h2
    revert π σ
    decide +kernel
  have hn := crossingNumber_eq γ t σ
  have hs := spot_pos (lt_crossingNumber γ (π.injective.ne (show (2 : Fin 4) ≠ 3 by decide)) hi)
  have hs' := spot_lt_one (lt_crossingNumber γ (π.injective.ne (show (2 : Fin 4) ≠ 1 by decide)) hi)
  have hr := spot_lt_one (lt_crossingNumber γ (σ.injective.ne (show (2 : Fin 4) ≠ 3 by decide)) hj)
  have hr' := spot_pos (lt_crossingNumber γ (σ.injective.ne (show (2 : Fin 4) ≠ 1 by decide)) hj)
  have hsr : (spot (crossingNumber γ t (π 0) (π 3)) i : ℝ) +
      spot (crossingNumber γ t (σ 0) (σ 1)) j < 1 := by
    have hj' : i + 1 + (j + 1) ≤ crossingNumber γ t (σ 0) (σ 1) := by
      rw [hn, h3]
      rw [← h0] at hi
      omega
    rw [← h0, ← h1, coe_spot (by omega), coe_spot (by omega), ← add_div, div_lt_one (by positivity)]
    norm_cast
    omega
  rw [h1] at e1'
  rw [h3] at e3'
  exact apart hsr hs hr' hs' hr hu hu1 (v := 1 - v) (by linarith) (by linarith) (by linarith)

/-- Even orderings that begin with one vertex differ by a rotation. -/
theorem eq_or_rotate : ∀ π σ : Perm (Fin 4), Perm.sign π = 1 → Perm.sign σ = 1 → σ 0 = π 0 →
    π 1 = σ 1 ∨ (σ 1 = π 3 ∧ σ 2 = π 1) ∨ π 1 = σ 3 ∧ π 2 = σ 1 := by
  decide +kernel

/-- **The drawn arcs of a triangle are disjoint.** -/
theorem disjoint_arcs (t : T.Tet) {π σ : Perm (Fin 4)} (hπ : Perm.sign π = 1)
    (hσ : Perm.sign σ = 1) (h0 : σ 0 = π 0) {i j : ℕ} (hi : i < (γ.arcs t (π 0) (π 2)).length)
    (hj : j < (γ.arcs t (σ 0) (σ 2)).length) (h : (π, i) ≠ (σ, j)) :
    Disjoint (segment ℝ (arcEnds γ t π i 0).1 (arcEnds γ t π i 1).1)
      (segment ℝ (arcEnds γ t σ j 0).1 (arcEnds γ t σ j 1).1) := by
  obtain h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ := eq_or_rotate π σ hπ hσ h0
  · obtain rfl := eq_of_sign_eq_one π σ hπ hσ h0.symm h1
    have key {i j : ℕ} (hij : i < j) (hj : j < (γ.arcs t (π 0) (π 2)).length) :
        Disjoint (segment ℝ (arcEnds γ t π i 0).1 (arcEnds γ t π i 1).1)
          (segment ℝ (arcEnds γ t π j 0).1 (arcEnds γ t π j 1).1) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨u, hu, hu1, e1, e3, -⟩ := exists_of_mem_segment γ t π i hx
      obtain ⟨v, hv, hv1, e1', e3', -⟩ := exists_of_mem_segment γ t π j hx'
      have hspot {b : Fin 4} (hb : π 2 ≠ b) : (spot (crossingNumber γ t (π 0) b) i : ℝ) <
          spot (crossingNumber γ t (π 0) b) j := by
        have := lt_crossingNumber γ hb hj
        rw [coe_spot this, coe_spot (hij.trans this)]
        gcongr
      have hpos {b : Fin 4} (hb : π 2 ≠ b) :=
        spot_pos (hij.trans (lt_crossingNumber γ hb hj))
      have h3 : π 2 ≠ π 3 := π.injective.ne (by decide)
      have h1 : π 2 ≠ π 1 := π.injective.ne (by decide)
      exact nested (hspot h3) (hspot h1) (hpos h3) (hpos h1) hu hu1 hv hv1 (by linarith)
        (by linarith)
    obtain hij | rfl | hij := lt_trichotomy i j
    · exact key hij hj
    · exact absurd rfl h
    · exact (key hij hi).symm
  · exact disjoint_arcs_of_eq γ t h0 h1 h2 hi hj
  · exact (disjoint_arcs_of_eq γ t h0.symm h1 h2 hj hi).symm

/-- The class of the segment from the centre of a triangle to a crossing. -/
def ray (t : T.Tet) (π : Perm (Fin 4)) (k : ℕ) :
    singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
  segmentClass T t (π 0) (centreDot (π 0))
    (sideDot (π 0) (π 1) (π 2) (spot (crossingNumber γ t (π 0) (π 1)) k))

/-- The class of the drawn multicurve is the sum of the segments to all crossings. -/
theorem chainClass_drawnChain (hI : ∀ t a, T.ideal t a) :
    chainClass T.truncationSurface (drawnChain γ) = ∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1,
      signedSum (sideCrossings γ.arcs t π) (ray γ t π) := by
  simp only [drawnChain, map_sum]
  refine sum_congr rfl fun t _ => ?_
  let A : Perm (Fin 4) → singularChain M 1 ⧸ boundariesIn T.truncationSurface := fun π =>
    signedSum (γ.arcs t (π 0) (π 2)) (ray γ t π)
  let B : Perm (Fin 4) → singularChain M 1 ⧸ boundariesIn T.truncationSurface := fun π =>
    signedSum (γ.arcs t (π 0) (π 3)) fun i => segmentClass T t (π 0) (centreDot (π 0))
      (sideDot (π 0) (π 1) (π 3) (spot (crossingNumber γ t (π 0) (π 1)) i))
  have h1 : ∀ π : Perm (Fin 4), ∑ i ∈ range (γ.arcs t (π 0) (π 2)).length,
      chainClass T.truncationSurface (Finsupp.single (triangleSimplex T t (π 0) (arcEnds γ t π i))
        (if (γ.arcs t (π 0) (π 2)).getD i true then 1 else -1)) =
      A π - B (π * (swap 1 2 * swap 1 3)) := by
    intro π
    refine Eq.trans ?_ (signedSum_sub _ _ _)
    refine sum_congr rfl fun i _ => ?_
    have h := segmentClass_add hI t (π 0) (centreDot (π 0))
      (sideDot (π 0) (π 3) (π 2) (spot (crossingNumber γ t (π 0) (π 3)) i))
      (sideDot (π 0) (π 1) (π 2) (spot (crossingNumber γ t (π 0) (π 1)) i))
    refine Eq.trans ?_ (congrArg _ (eq_sub_of_add_eq' h))
    rw [segmentClass, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  have h2 : ∀ π : Perm (Fin 4), signedSum (sideCrossings γ.arcs t π) (ray γ t π) = A π - B π := by
    intro π
    have hn := length_sideCrossings γ t π
    change signedSum (γ.arcs t (π 0) (π 2) ++ opposed (γ.arcs t (π 0) (π 3))) _ = _
    rw [signedSum_append, signedSum_opposed, ← sub_eq_add_neg]
    refine congrArg _ (signedSum_congr fun i hi => ?_)
    rw [sideCrossings, List.length_append, List.length_map, List.length_reverse] at hn
    rw [ray, ← sideDot_symm, symm_spot (by omega)]
    congr 3
    omega
  rw [sum_congr rfl fun π _ => h1 π, sum_congr rfl fun π _ => h2 π, sum_sub_distrib,
    sum_sub_distrib]
  refine congrArg _ (sum_equiv (Equiv.mulRight (swap 1 2 * swap 1 3)) (fun π => ?_) fun π _ => rfl)
  simp [Perm.sign_mul]

/-- The class of the segment from the midpoint of a side to a crossing. -/
def rest (t : T.Tet) (π : Perm (Fin 4)) (k : ℕ) :
    singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
  segmentClass T t (π 0) (midDot (π 0) (π 1))
    (sideDot (π 0) (π 1) (π 2) (spot (crossingNumber γ t (π 0) (π 1)) k))

/-- The segments from the midpoint of a side to its crossings are those of the glued side. -/
theorem signedSum_rest_add (t : T.Tet) {π : Perm (Fin 4)} (hπ : Perm.sign π = 1) :
    signedSum (sideCrossings γ.arcs t π) (rest γ t π) +
      signedSum (sideCrossings γ.arcs (T.neighbourSide t (π 1)).1
          (T.gluingPerm t (π 1) * π * swap 2 3))
        (rest γ (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) * π * swap 2 3)) = 0 := by
  have hc := γ.sideCrossings_neighbourSide t π hπ
  have hl := congrArg List.length hc
  rw [length_sideCrossings, opposed, List.length_map, List.length_reverse,
    length_sideCrossings] at hl
  rw [hc, signedSum_opposed, add_neg_eq_zero]
  refine signedSum_congr fun i hi => ?_
  rw [length_sideCrossings] at hi ⊢
  rw [rest, rest, hl, ← symm_spot hi]
  set s := spot (crossingNumber γ t (π 0) (π 1)) i
  have key : ∀ (σ : Perm (Fin 4)), σ 0 = T.gluingPerm t (π 1) (π 0) →
      σ 1 = T.gluingPerm t (π 1) (π 1) → σ 3 = T.gluingPerm t (π 1) (π 2) →
        segmentClass T t (π 0) (midDot (π 0) (π 1)) (sideDot (π 0) (π 1) (π 2) s) =
          segmentClass T (T.neighbourSide t (π 1)).1 (σ 0) (midDot (σ 0) (σ 1))
            (sideDot (σ 0) (σ 1) (σ 2) (unitInterval.symm s)) := by
    intro σ h0 h1 h3
    rw [← sideDot_symm σ, unitInterval.symm_symm, h0, h1, h3]
    exact segmentClass_gluing t (π 1) (π 0) _ _ _ _
      (midDot_apply_apex (π.injective.ne (by decide)))
      (sideDot_apply (π.injective.ne (by decide)) (π.injective.ne (by decide))
        (π.injective.ne (by decide)) _) (midDot_map _ _ _) (sideDot_map _ _ _ _ _)
  exact key _ (congrArg (fun x => T.gluingPerm t (π 1) (π x)) (by decide))
    (congrArg (fun x => T.gluingPerm t (π 1) (π x)) (by decide))
    (congrArg (fun x => T.gluingPerm t (π 1) (π x)) (by decide))

/-- **The class of the drawn multicurve** modulo boundaries on the surface is that of its flux. -/
theorem chainClass_drawnChain_eq (h : T.IsOrientedIdeal) :
    chainClass T.truncationSurface (drawnChain γ) =
      chainClass T.truncationSurface
        (T.peripheralChain (ContinuousMap.id M) (T.sideFlux γ.cornerTurning)) := by
  classical
  rw [chainClass_drawnChain γ h.1, chainClass_peripheralChain h.1]
  have h1 (t : T.Tet) (π : Perm (Fin 4)) : signedSum (sideCrossings γ.arcs t π) (ray γ t π) =
      signedCount (sideCrossings γ.arcs t π) • spoke T t (π 0) (π 1) +
        signedSum (sideCrossings γ.arcs t π) (rest γ t π) := by
    rw [← signedSum_const, ← signedSum_add]
    exact signedSum_congr fun i _ => (segmentClass_add h.1 t (π 0) _ _ _).symm
  have h0 : ∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1,
      signedSum (sideCrossings γ.arcs t π) (rest γ t π) = 0 := by
    rw [← sum_product']
    refine sum_involution (fun x _ => ((T.neighbourSide x.1 (x.2 1)).1,
      T.gluingPerm x.1 (x.2 1) * x.2 * swap 2 3)) ?_ ?_ ?_ ?_
    · rintro ⟨t, π⟩ hx
      exact signedSum_rest_add γ t (mem_filter.1 (mem_product.1 hx).2).2
    · rintro ⟨t, π⟩ - - e
      refine T.neighbourSide_ne t (π 1) (Prod.ext (Prod.ext_iff.1 e).1 ?_)
      rw [← gluingPerm_apply_self]
      exact congrArg (fun x => x.2 1) e
    · rintro ⟨t, π⟩ hx
      simp only [mem_product, mem_univ, true_and, mem_filter] at hx ⊢
      simp [Perm.sign_mul, h.sign_gluingPerm, hx]
    · rintro ⟨t, π⟩ -
      have e : (T.gluingPerm t (π 1) * π * swap 2 3 : Perm (Fin 4)) 1 =
        (T.neighbourSide t (π 1)).2 := T.gluingPerm_apply_self t (π 1)
      simp only [e, neighbourSide_neighbourSide, gluingPerm_neighbourSide]
      refine Prod.ext rfl (Equiv.ext fun x => ?_)
      simp [Perm.mul_apply]
  simp only [h1, sum_add_distrib]
  rw [h0, add_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_fiberwise _ (fun π : Perm (Fin 4) => π 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_fiberwise _ (fun π : Perm (Fin 4) => π 1)]
  refine sum_congr rfl fun b _ => ?_
  rw [sideFlux, sum_smul, filter_filter, filter_filter]
  refine sum_congr (filter_congr fun π _ => by tauto) fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  obtain ⟨-, rfl, rfl⟩ := hπ
  rw [sideCrossings, signedCount_append, signedCount_reverse_not, ← sub_eq_add_neg]
  rfl

/-- The drawn multicurve lies in the boundary. -/
theorem drawnChain_mem (hI : ∀ t a, T.ideal t a) :
    drawnChain γ ∈ singularChainsIn M T.truncationSurface 1 :=
  Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun π _ => Submodule.sum_mem _ fun _ _ =>
    single_mem_singularChainsIn_of_forall_mem _ (toMap_triangleSimplex_mem hI t (π 0) _) _

/-- **The class of a normal multicurve** is the class of the drawn curve: an isomorphism of the
peripheral homology with the first singular homology of the boundary carries one to the other. -/
theorem exists_addEquiv_homologyClass (hT : T.IsTorusCusped) :
    ∃ e : T.PeripheralHomology ≃+ (singularChainComplexB ℤ T.truncationSurface).homology 1,
      ∀ γ : T.NormalMulticurve, ∃ c : singularChain T.truncationSurface 1,
        singularChainPush 1 ((ContinuousMap.id M).restrict T.truncationSurface) c = drawnChain γ ∧
          singularChainBoundary T.truncationSurface 1 c = 0 ∧
            e γ.homologyClass = cycleClass ℤ (singularChainComplexB ℤ T.truncationSurface) 1
              ((singularChainLinearEquivFinsupp ℤ T.truncationSurface 1).symm c) := by
  obtain ⟨e, he⟩ := CuspTriangulation.exists_addEquiv_homology hT
  refine ⟨e, fun γ => ?_⟩
  set S := T.truncationSurface
  let ι : C(S, M) := (ContinuousMap.id M).restrict S
  have hι (n : ℕ) : Function.Injective (singularChainPush n ι) :=
    singularChainPush_injective n Subtype.val_injective
  let φ : T.peripheralCycles := ⟨T.sideFlux γ.cornerTurning, γ.sideFlux_mem_peripheralCycles⟩
  have hφ := CuspTriangulation.singularChainBoundary_peripheralChain hT.1.1 φ
  have hγ := chainClass_drawnChain_eq γ hT.1
  obtain ⟨b, hb⟩ := CuspTriangulation.peripheralChain_mem hT.1.1 φ.1
  obtain ⟨c, hc⟩ := drawnChain_mem γ hT.1.1
  change singularChainPush 1 ι b = _ at hb
  change singularChainPush 1 ι c = _ at hc
  have hb0 : singularChainBoundary S 1 b = 0 := hι 0 <| by
    rw [map_zero, ← singularChainBoundary_singularChainPush 1, hb, hφ]
  have hc0 : singularChainBoundary S 1 c = 0 := hι 0 <| by
    rw [map_zero, ← singularChainBoundary_singularChainPush 1, hc, ← classBoundary_chainClass S,
      hγ, classBoundary_chainClass, hφ]
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := chainClass_eq_iff.1 hγ.symm
  refine ⟨c, hc, hc0, (he φ b hb).trans ((cycleClass_symm_eq_iff b c hb0 hc0).2 ⟨z, hι 1 ?_⟩)⟩
  rw [map_sub, hb, hc, hz]
  exact (singularChainBoundary_singularChainPush 2 ι z).symm

end Checks.NormalCurve

end
