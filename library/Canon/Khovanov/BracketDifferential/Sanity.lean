/-
Tests for the Khovanov differential from each height of the cube to the next.
-/
import Canon.Khovanov.BracketDifferential
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.Homology
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Lee.HomologicalGrading

/-!
# Tests for `KhovanovB.bracketDifferential`

* The matrix: the image of a generator; a nonzero coefficient joins two enhanced states along an
  edge of the cube, which changes one crossing from the 0-smoothing to the 1-smoothing, and it is
  the coefficient of the map of that edge times the sign of the edge.
* The maps `d^r` are the pieces of the differential of the whole complex,
  `KhovanovB.differential ℚ D`: this sends a chain of height `r` to the chain of height `r + 1`
  that `d^r` gives, and `d^r` is the signed sum of the edge maps `KhovanovB.edgeMap ℚ D c`.
* For a planar diagram `d^{r+1} ∘ d^r = 0`, and `d^r` keeps the degree of the generators.
* `d^r = 0` unless `0 ≤ r < n`, where `n` is the number of crossings.
* Values.  The diagram `kinkPos` of the unknot has one crossing, whose 0-smoothing has two
  circles and whose 1-smoothing has one: `d⁰` is the multiplication `m`.  The diagram `kinkNeg`
  has one crossing, whose 0-smoothing has one circle and whose 1-smoothing has two: `d⁰` is the
  comultiplication `Δ`.  On the diagram `hopf` of the Hopf link the two edges into the vertex
  `11` split a circle; the edge from `01` has the sign `+1` and the edge from `10` the sign
  `-1`, so that the two ways from `00` to `11` cancel, and they would not cancel without the
  signs.
-/

namespace KhovanovB

namespace BracketDifferentialSanity

open Diagram LinkPoly.HomflyExample

/-- The enhanced state over the state `s` in which the circles through the darts of `xs` carry
the label `v₋`, and all other circles the label `v₊`. -/
def gen (D : PD) (s : D.State) (xs : List D.Dart) : EnhancedState D :=
  ⟨s, fun C => xs.any fun d => C == D.dartCircle s d⟩

/-! ### The matrix -/

/-- Property. The coefficient of the generator `y` in `d^r` of the generator `x` is the
coefficient of `y` in the Khovanov differential of `x`. -/
theorem bracketDifferential_single (D : PD) (r : ℤ) (x : {x : EnhancedState D // x.height = r})
    (y : {y : EnhancedState D // y.height = r + 1}) :
    bracketDifferential D r (Pi.single x 1) y = (differentialCoeff D y.1 x.1 : ℚ) := by
  simp [bracketDifferential]

/-- Property. A nonzero coefficient of `d^r` lies on an edge of the cube: the state of `y` is the
state of `x` with one crossing changed from the 0-smoothing to the 1-smoothing. -/
theorem exists_update_of_bracketDifferential_ne_zero (D : PD) (r : ℤ)
    (x : {x : EnhancedState D // x.height = r}) (y : {y : EnhancedState D // y.height = r + 1})
    (h : bracketDifferential D r (Pi.single x 1) y ≠ 0) :
    ∃ c : D.Crossing, x.1.state c = false ∧ y.1.state = Function.update x.1.state c true := by
  rw [bracketDifferential_single] at h
  have h1 : cubeIncidence mulCoeff comulCoeff D x.1 y.1 ≠ 0 := fun h0 =>
    h (by rw [show differentialCoeff D y.1 x.1 = cubeIncidence mulCoeff comulCoeff D x.1 y.1 from
      rfl, h0, Int.cast_zero])
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨c, edgeIncidence_ne_zero (right_ne_zero_of_mul hc)⟩

/-- Property. Along the edge that changes the crossing `c`, the coefficient of `d^r` is the
coefficient of the map of the edge, which is `m` or `Δ` on the circles through `c`, times the
sign of the edge: `-1` to the number of crossings before `c` that carry the 1-smoothing. -/
theorem bracketDifferential_single_edge (D : PD) (r : ℤ)
    (x : {x : EnhancedState D // x.height = r}) (y : {y : EnhancedState D // y.height = r + 1})
    (c : D.Crossing) (hx : x.1.state c = false) (hy : y.1.state c = true) :
    bracketDifferential D r (Pi.single x 1) y =
      (-1 : ℚ) ^ (Finset.univ.filter fun k => k < c ∧ x.1.state k = true).card *
        (edgeIncidence mulCoeff comulCoeff D c x.1 y.1 : ℚ) := by
  rw [bracketDifferential_single,
    show differentialCoeff D y.1 x.1 = incidence D x.1 y.1 from rfl,
    incidence_eq_edgeSign_mul c x.1 y.1 hx hy, Int.cast_mul]
  unfold edgeSign
  push_cast
  rfl

/-! ### The pieces of the differential of the whole complex -/

/-- Property. `d^r` is the differential of the whole complex on the chains of height `r`,
followed by the restriction to the generators of height `r + 1`. -/
theorem bracketDifferential_eq_differential (D : PD) (r : ℤ) (f : EnhancedState D → ℚ)
    (y : {y : EnhancedState D // y.height = r + 1}) :
    bracketDifferential D r (fun x => f x.1) y =
      differential ℚ D (fun x => if x.height = r then f x else 0) y.1 := by
  rw [differential_apply]
  have h1 : bracketDifferential D r (fun x => f x.1) y =
      ∑ x : {x : EnhancedState D // x.height = r}, f x.1 * (incidence D x.1 y.1 : ℚ) := rfl
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun x : EnhancedState D => x.height = r)
    (by simp) fun x => f x * (incidence D x y.1 : ℚ), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Property. The differential of the whole complex sends a chain of height `r` to a chain of
height `r + 1`, which is its image under `d^r`. -/
theorem differential_eq_bracketDifferential (D : PD) (r : ℤ) (f : EnhancedState D → ℚ)
    (hf : ∀ x, f x ≠ 0 → x.height = r) (y : EnhancedState D) :
    differential ℚ D f y =
      if h : y.height = r + 1 then bracketDifferential D r (fun x => f x.1) ⟨y, h⟩ else 0 := by
  by_cases h : y.height = r + 1
  · have hfe : (fun x => if x.height = r then f x else 0) = f := by
      funext x
      by_cases hx : x.height = r
      · rw [if_pos hx]
      · rw [if_neg hx]
        by_contra h0
        exact hx (hf x (Ne.symm h0))
    rw [dif_pos h, bracketDifferential_eq_differential, hfe]
  · rw [dif_neg h, differential_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra h0
    have hfx : f x ≠ 0 := left_ne_zero_of_mul h0
    have hinc : incidence D x y ≠ 0 := fun h1 => h0 (by rw [h1, Int.cast_zero, mul_zero])
    exact h (by rw [EnhancedState.height_of_cubeIncidence_ne_zero hinc, hf x hfx])

/-- Property. `d^r` is the sum over the crossings `c` of the maps of the edges that change `c`
and leave a vertex of height `r`, each applied with the sign of its edge. -/
theorem bracketDifferential_eq_sum_edgeMap (D : PD) (r : ℤ) (f : EnhancedState D → ℚ)
    (y : {y : EnhancedState D // y.height = r + 1}) :
    bracketDifferential D r (fun x => f x.1) y =
      ∑ c : D.Crossing, edgeMap ℚ D c (fun x => if x.height = r then
        (-1 : ℚ) ^ (Finset.univ.filter fun k => k < c ∧ x.state k = true).card * f x else 0)
          y.1 := by
  rw [bracketDifferential_eq_differential, differential_eq_sum_edgeMap, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfe : (fun x : EnhancedState D =>
      (edgeSign x.state c : ℚ) * if x.height = r then f x else 0) =
      fun x => if x.height = r then
        (-1 : ℚ) ^ (Finset.univ.filter fun k => k < c ∧ x.state k = true).card * f x else 0 := by
    funext x
    unfold edgeSign
    split_ifs <;> simp
  rw [hfe]

/-! ### A complex, with maps of degree zero -/

/-- Property. For a planar diagram two consecutive maps compose to zero. -/
theorem bracketDifferential_comp_bracketDifferential (D : PD) (hD : D.IsPlanar) (r : ℤ) :
    bracketDifferential D (r + 1) ∘ₗ bracketDifferential D r = 0 := by
  refine LinearMap.ext fun f => funext fun z => ?_
  have h1 : (bracketDifferential D (r + 1) ∘ₗ bracketDifferential D r) f z =
      ∑ y : {y : EnhancedState D // y.height = r + 1},
        (∑ x : {x : EnhancedState D // x.height = r}, f x * (incidence D x.1 y.1 : ℚ)) *
          (incidence D y.1 z.1 : ℚ) := rfl
  rw [h1, LinearMap.zero_apply, Pi.zero_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h2 : ∑ y : {y : EnhancedState D // y.height = r + 1},
      (incidence D x.1 y.1 : ℚ) * (incidence D y.1 z.1 : ℚ) = 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun y : EnhancedState D => y.height = r + 1)
      (by simp) fun y => (incidence D x.1 y : ℚ) * (incidence D y z.1 : ℚ), Finset.sum_filter]
    have h3 := congrArg (Int.cast : ℤ → ℚ) (incidence_comp_self hD x.1 z.1)
    rw [Int.cast_sum, Int.cast_zero] at h3
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h3
    split_ifs with hy
    · rw [Int.cast_mul]
    · by_cases h0 : incidence D x.1 y = 0
      · rw [h0, zero_mul, Int.cast_zero]
      · exact absurd (by rw [EnhancedState.height_of_cubeIncidence_ne_zero h0, x.2]) hy
  simp only [mul_assoc, ← Finset.mul_sum, h2, mul_zero]

/-- Property. For a planar diagram `d^r` is of degree zero: a generator goes to a combination of
generators of the same degree. -/
theorem qDegree_eq_of_bracketDifferential_ne_zero (D : PD) (hD : D.IsPlanar) (r : ℤ)
    (x : {x : EnhancedState D // x.height = r}) (y : {y : EnhancedState D // y.height = r + 1})
    (h : bracketDifferential D r (Pi.single x 1) y ≠ 0) : y.1.qDegree = x.1.qDegree := by
  rw [bracketDifferential_single] at h
  have h1 : incidence D x.1 y.1 ≠ 0 := fun h0 =>
    h (by rw [show differentialCoeff D y.1 x.1 = incidence D x.1 y.1 from rfl, h0, Int.cast_zero])
  exact (incidence_ne_zero hD h1).2

/-! ### Outside the cube -/

/-- Property. There is no generator of negative height: `d^r = 0` for `r < 0`. -/
theorem bracketDifferential_of_neg (D : PD) (r : ℤ) (hr : r < 0) :
    bracketDifferential D r = 0 := by
  refine LinearMap.ext fun f => ?_
  have hf : f = 0 := by
    funext x
    have h1 : (0 : ℤ) ≤ x.1.height := Int.natCast_nonneg _
    exact absurd x.2 (by omega)
  rw [hf, map_zero, map_zero]

/-- Property. There is no generator of height above the number `n` of crossings: `d^r = 0` for
`n ≤ r`. -/
theorem bracketDifferential_of_numCrossings_le (D : PD) (r : ℤ) (hr : (D.numCrossings : ℤ) ≤ r) :
    bracketDifferential D r = 0 := by
  refine LinearMap.ext fun f => funext fun y => ?_
  have h1 : y.1.height ≤ (D.numCrossings : ℤ) := by
    have h2 := Finset.card_filter_le (Finset.univ : Finset D.Crossing)
      fun c => y.1.state c = true
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact Int.ofNat_le.mpr h2
  exact absurd y.2 (by omega)

/-! ### Values -/

/-- Property. The image of a generator under `d^r`, from the list of the generators that occur in
its Khovanov differential with their coefficients. -/
theorem bracketDifferential_single_eq_sum (D : PD) (r : ℤ)
    (x : {x : EnhancedState D // x.height = r})
    (l : List ({y : EnhancedState D // y.height = r + 1} × ℤ))
    (h : ∀ y : EnhancedState D,
      differentialCoeff D y x.1 = (l.map fun p => if p.1.1 = y then p.2 else 0).sum) :
    bracketDifferential D r (Pi.single x 1) =
      (l.map fun p => (p.2 : ℚ) • Pi.single p.1 (1 : ℚ)).sum := by
  funext y
  rw [bracketDifferential_single, h y.1]
  clear h
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : p.1 = y
    · simp [hp, ih]
    · have hp' : ¬ p.1.1 = y.1 := fun h' => hp (Subtype.ext h')
      simp [hp, hp', ih]

/-- Value. On the diagram `kinkPos` the map `d⁰` merges two circles: `d⁰(v₊ ⊗ v₊) = v₊`. -/
theorem bracketDifferential_kinkPos_plus_plus :
    bracketDifferential kinkPos 0 (Pi.single ⟨gen kinkPos ![false] [], by decide⟩ 1) =
      Pi.single ⟨gen kinkPos ![true] [], by decide⟩ 1 := by
  rw [bracketDifferential_single_eq_sum kinkPos 0 _ [(⟨gen kinkPos ![true] [], by decide⟩, 1)]
    (by decide +kernel)]
  simp

/-- Value. On `kinkPos`, `d⁰(v₋ ⊗ v₊) = v₋` and `d⁰(v₊ ⊗ v₋) = v₋`. -/
theorem bracketDifferential_kinkPos_minus_plus :
    bracketDifferential kinkPos 0
        (Pi.single ⟨gen kinkPos ![false] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩ 1) =
      Pi.single ⟨gen kinkPos ![true] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩ 1 ∧
    bracketDifferential kinkPos 0
        (Pi.single ⟨gen kinkPos ![false] [((0 : Fin 1), (2 : ZMod 4))], by decide⟩ 1) =
      Pi.single ⟨gen kinkPos ![true] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩ 1 := by
  constructor
  · rw [bracketDifferential_single_eq_sum kinkPos 0 _
      [(⟨gen kinkPos ![true] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩, 1)] (by decide +kernel)]
    simp
  · rw [bracketDifferential_single_eq_sum kinkPos 0 _
      [(⟨gen kinkPos ![true] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩, 1)] (by decide +kernel)]
    simp

/-- Value. On `kinkPos`, `d⁰(v₋ ⊗ v₋) = 0`. -/
theorem bracketDifferential_kinkPos_minus_minus :
    bracketDifferential kinkPos 0 (Pi.single ⟨gen kinkPos ![false]
      [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))], by decide⟩ 1) = 0 := by
  rw [bracketDifferential_single_eq_sum kinkPos 0 _ [] (by decide +kernel)]
  simp

/-- Value. On the diagram `kinkNeg` the map `d⁰` splits a circle:
`d⁰(v₊) = v₋ ⊗ v₊ + v₊ ⊗ v₋`. -/
theorem bracketDifferential_kinkNeg_plus :
    bracketDifferential kinkNeg 0 (Pi.single ⟨gen kinkNeg ![false] [], by decide⟩ 1) =
      Pi.single ⟨gen kinkNeg ![true] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩ 1 +
        Pi.single ⟨gen kinkNeg ![true] [((0 : Fin 1), (2 : ZMod 4))], by decide⟩ 1 := by
  rw [bracketDifferential_single_eq_sum kinkNeg 0 _
    [(⟨gen kinkNeg ![true] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩, 1),
      (⟨gen kinkNeg ![true] [((0 : Fin 1), (2 : ZMod 4))], by decide⟩, 1)] (by decide +kernel)]
  simp

/-- Value. On `kinkNeg`, `d⁰(v₋) = v₋ ⊗ v₋`. -/
theorem bracketDifferential_kinkNeg_minus :
    bracketDifferential kinkNeg 0
        (Pi.single ⟨gen kinkNeg ![false] [((0 : Fin 1), (0 : ZMod 4))], by decide⟩ 1) =
      Pi.single ⟨gen kinkNeg ![true]
        [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))], by decide⟩ 1 := by
  rw [bracketDifferential_single_eq_sum kinkNeg 0 _
    [(⟨gen kinkNeg ![true] [((0 : Fin 1), (0 : ZMod 4)), ((0 : Fin 1), (2 : ZMod 4))],
      by decide⟩, 1)] (by decide +kernel)]
  simp

/-- Value. On the diagram `hopf` the vertex `00` has two circles, and the edges to `10` and `01`
merge them, both with the sign `+1`: `d⁰(v₊ ⊗ v₊) = v₊ + v₊`. -/
theorem bracketDifferential_hopf_zero :
    bracketDifferential hopf 0 (Pi.single ⟨gen hopf ![false, false] [], by decide⟩ 1) =
      Pi.single ⟨gen hopf ![true, false] [], by decide⟩ 1 +
        Pi.single ⟨gen hopf ![false, true] [], by decide⟩ 1 := by
  rw [bracketDifferential_single_eq_sum hopf 0 _
    [(⟨gen hopf ![true, false] [], by decide⟩, 1),
      (⟨gen hopf ![false, true] [], by decide⟩, 1)] (by decide +kernel)]
  simp

/-- Value. On `hopf` the edge from `10` to `11` changes the second crossing, after the first
crossing with the 1-smoothing: it splits the circle with the sign `-1`,
`d¹(v₊ at 10) = -(v₋ ⊗ v₊ + v₊ ⊗ v₋)`. -/
theorem bracketDifferential_hopf_one_zero :
    bracketDifferential hopf 1 (Pi.single ⟨gen hopf ![true, false] [], by decide⟩ 1) =
      -(Pi.single ⟨gen hopf ![true, true] [((0 : Fin 2), (0 : ZMod 4))], by decide⟩ 1 +
        Pi.single ⟨gen hopf ![true, true] [((0 : Fin 2), (2 : ZMod 4))], by decide⟩ 1) := by
  rw [bracketDifferential_single_eq_sum hopf 1 _
    [(⟨gen hopf ![true, true] [((0 : Fin 2), (0 : ZMod 4))], by decide⟩, -1),
      (⟨gen hopf ![true, true] [((0 : Fin 2), (2 : ZMod 4))], by decide⟩, -1)]
    (by decide +kernel)]
  simp
  exact add_comm _ _

/-- Value. On `hopf` the edge from `01` to `11` changes the first crossing: it splits the circle
with the sign `+1`, `d¹(v₊ at 01) = v₋ ⊗ v₊ + v₊ ⊗ v₋`. -/
theorem bracketDifferential_hopf_zero_one :
    bracketDifferential hopf 1 (Pi.single ⟨gen hopf ![false, true] [], by decide⟩ 1) =
      Pi.single ⟨gen hopf ![true, true] [((0 : Fin 2), (0 : ZMod 4))], by decide⟩ 1 +
        Pi.single ⟨gen hopf ![true, true] [((0 : Fin 2), (2 : ZMod 4))], by decide⟩ 1 := by
  rw [bracketDifferential_single_eq_sum hopf 1 _
    [(⟨gen hopf ![true, true] [((0 : Fin 2), (0 : ZMod 4))], by decide⟩, 1),
      (⟨gen hopf ![true, true] [((0 : Fin 2), (2 : ZMod 4))], by decide⟩, 1)]
    (by decide +kernel)]
  simp

/-- Value. On `hopf` the two ways from the vertex `00` to the vertex `11` cancel:
`d¹(d⁰(v₊ ⊗ v₊)) = 0`. -/
theorem bracketDifferential_hopf_comp :
    bracketDifferential hopf (0 + 1) (bracketDifferential hopf 0
      (Pi.single ⟨gen hopf ![false, false] [], by decide⟩ 1)) = 0 := by
  rw [bracketDifferential_hopf_zero, map_add]
  exact (congrArg₂ (· + ·) bracketDifferential_hopf_one_zero
    bracketDifferential_hopf_zero_one).trans (neg_add_cancel _)

/-- Non-example. The signs are needed: without them the two ways from `00` to `11` add up, and
the sum of the edge maps of `hopf` does not square to zero. -/
theorem exists_sum_natAbs_differentialCoeff_hopf_ne_zero :
    ∃ x z : EnhancedState hopf, ∑ y : EnhancedState hopf,
      |differentialCoeff hopf y x| * |differentialCoeff hopf z y| ≠ 0 := by
  refine ⟨gen hopf ![false, false] [],
    gen hopf ![true, true] [((0 : Fin 2), (0 : ZMod 4))], ?_⟩
  decide +kernel

end BracketDifferentialSanity

end KhovanovB
