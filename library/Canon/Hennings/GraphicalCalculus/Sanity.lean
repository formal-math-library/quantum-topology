/-
Tests for the graphical calculus of Hennings, Kauffman and Radford on sliced link diagrams.
-/
import Canon.Hennings.GraphicalCalculus
import Canon.Hennings.Sliced.Sanity
import Canon.Lemmas.Hennings.GraphicalCalculus

/-!
# Tests for the graphical calculus of Hennings, Kauffman and Radford

The sum `Hennings.graphicalValue.sum` is computed on the circle, the curls and the Hopf link for
any elements, and in closed form in the field with seven elements and in Sweedler's Hopf algebra,
where the antipode has order four: these fix the strand of each leg, the crossing that gets the
antipode, the sense of the half-turns, the power of `κ` and the order of the beads.

The scalar `Hennings.graphicalValue` is then evaluated in every unimodular ribbon Hopf algebra
of finite dimension over a field: the round circle gives `σ(1)` from both sides, the curls give
`σ(v⁻¹)` and `σ(v)`, overlapping circles give `σ(1) σ(1)` and the Hopf link `σ(v⁻¹) σ(v)`; it
does not depend on the base points; it is the bracket of Kauffman and Radford of the mirror
image; and it agrees with `Hennings.closureBracket.sliced`, the other form of the scalar, on
these diagrams.  The source's 3-modular Hopf algebras are of this kind, and Nichols' Hopf algebra
`E(2)` gives closed values.
-/

namespace Hennings

open Diagram HopfAlgebra TensorProduct

/-- The data that `Hennings.graphicalValue.sum` reads off a word, along the walks that leave the
base points downwards.  The curl with its base point on its right strand passes under its
crossing after one half-turn clockwise and over it after one half-turn counterclockwise, with
rotation number `0`.  The two components of the sliced Hopf link, from their rightmost points,
both have the rotation number `-1`, and each passes once under and once over: the first under
the lower crossing, number `1`, and over the upper one after two half-turns clockwise, the
second over the lower one and under the upper one after one.  The circle has no passage; it has
the rotation number `1` from the left and `-1` from the right. -/
theorem graphicalValue.passages_whitneyDegree_examples :
    Sliced.passages [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
        (Sliced.cross (0, false, 3)) = [(0, false, -1), (0, true, 1)] ∧
      Sliced.whitneyDegree [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
        (Sliced.cross (0, false, 3)) = 0 ∧
      Sliced.passages [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        (Sliced.cross (1, false, 2)) = [(1, false, 0), (0, true, -2)] ∧
      Sliced.passages [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        (Sliced.cross (1, false, 3)) = [(1, true, -1), (0, false, -1)] ∧
      Sliced.whitneyDegree
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        (Sliced.cross (1, false, 2)) = -1 ∧
      Sliced.whitneyDegree
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        (Sliced.cross (1, false, 3)) = -1 ∧
      Sliced.passages [[.max], [.min]] (Sliced.cross (0, false, 0)) = [] ∧
      Sliced.whitneyDegree [[.max], [.min]] (Sliced.cross (0, false, 0)) = 1 ∧
      Sliced.whitneyDegree [[.max], [.min]] (Sliced.cross (0, false, 1)) = -1 := by
  decide

/-! ### The sum, for any elements and any linear form -/

section Sum

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (κ : Hˣ) {ι : Type*} [Fintype ι]
  (σ : H →ₗ[k] k) (s t : ι → H)

/-- The empty diagram, with no walk, has the sum `1`. -/
theorem graphicalValue.sum_nil : graphicalValue.sum σ κ s t [] [] = 1 := by
  show (∑ f : Fin 0 → ι, (1 : k)) = 1
  simp

/-- The circle `max` over `min` with its base point on the left: followed downwards it is run
through counterclockwise, its rotation number is `1`, no power of `κ` is needed, and the sum is
`σ(1)`. -/
theorem graphicalValue.sum_circle_left :
    graphicalValue.sum σ κ s t [[.max], [.min]] [(0, false, 0)] = σ 1 := by
  show (∑ f : Fin 0 → ι, σ (↑(κ ^ ((1 : ℤ) - 1)) * 1) * 1) = _
  simp

/-- The circle `max` over `min` with its base point on the right: followed downwards it is run
through clockwise, its rotation number is `-1`, and the sum is `σ(κ⁻²)`. -/
theorem graphicalValue.sum_circle_right :
    graphicalValue.sum σ κ s t [[.max], [.min]] [(0, false, 1)] = σ ↑(κ⁻¹ ^ 2) := by
  show (∑ f : Fin 0 → ι, σ (↑(κ ^ ((-1 : ℤ) - 1)) * 1) * 1) = _
  simp

/-- The sliced curl with a `crossPos`, with its base point on its right strand: the rotation
number is `0`; the component passes under the crossing after one half-turn clockwise, where it
carries `s j`, and over it after one half-turn counterclockwise, where it carries `t j`.  Pushed
back to the base point the beads are `S (s j)` and `S⁻¹ (t j) = κ⁻¹ S (t j) κ`, the later one
stands to the left, and the power of `κ` is `κ⁻¹`. -/
theorem graphicalValue.sum_curl_pos :
    graphicalValue.sum σ κ s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 3)] =
      ∑ j, σ (↑κ⁻¹ * (↑κ⁻¹ * antipode k (t j) * ↑κ * antipode k (s j))) := by
  show (∑ f : Fin 1 → ι, σ (↑(κ ^ ((0 : ℤ) - 1)) * (antipodePow k κ (-1) (t (f 0)) *
      (antipodePow k κ (- -1) (s (f 0)) * 1))) * 1) = _
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
  simp [antipodePow]

/-- The sliced curl with a `crossNeg`, with its base point on its right strand: the component
passes over the crossing first and under it afterwards, and the strand that passes under joins
the lower left end of the crossing to the upper right one, so that it carries `S (s j)`.  Pushed
back to the base point the beads are `S (t j)` and `S⁻¹ (S (s j)) = κ⁻¹ S² (s j) κ`. -/
theorem graphicalValue.sum_curl_neg :
    graphicalValue.sum σ κ s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 3)] =
      ∑ j, σ (↑κ⁻¹ * (↑κ⁻¹ * antipode k (antipode k (s j)) * ↑κ * antipode k (t j))) := by
  show (∑ f : Fin 1 → ι, σ (↑(κ ^ ((0 : ℤ) - 1)) * (antipodePow k κ (-1) (antipode k (s (f 0))) *
      (antipodePow k κ (- -1) (t (f 0)) * 1))) * 1) = _
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
  simp [antipodePow]

/-- The Hopf link of the source: two overlapping circles with two `crossNeg`, with the base
points at their rightmost points.  Each component carries one first leg and one second leg of
the R-matrix, of different crossings: the first component passes under the lower crossing and
over the upper one, the second over the lower crossing and under the upper one, and both have
the rotation number `-1`. -/
theorem graphicalValue.sum_hopf_link :
    graphicalValue.sum σ κ s t
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] =
      ∑ i, ∑ j, σ (↑(κ⁻¹ ^ 2) * (↑κ * t i * ↑κ⁻¹ * antipode k (s j))) *
        σ (↑(κ⁻¹ ^ 2) * (antipode k (antipode k (s i)) * antipode k (t j))) := by
  show (∑ f : Fin 2 → ι, σ (↑(κ ^ ((-1 : ℤ) - 1)) * (antipodePow k κ (- -2) (t (f 0)) *
      (antipodePow k κ (-0) (antipode k (s (f 1))) * 1))) *
      (σ (↑(κ ^ ((-1 : ℤ) - 1)) * (antipodePow k κ (- -1) (antipode k (s (f 0))) *
      (antipodePow k κ (- -1) (t (f 1)) * 1))) * 1)) = _
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [antipodePow]

/-- The conventions of Kauffman and Radford.  The sum on a sliced word is their bracket
(`Hennings.bracket`) for the form `x ↦ σ (κ⁻² x)` and for the rotational Gauss code read along
the walks that leave the entrances downwards, with the half-turns and the rotation numbers
counted clockwise and with the crossings `crossNeg` as the positive ones: their scalar of the
mirror image of the diagram in a vertical line. -/
theorem graphicalValue.sum_eq_bracket_mirror (w : List (List Elementary))
    (gs : List (ℕ × Bool × ℕ)) :
    graphicalValue.sum σ κ s t w gs =
      bracket (σ ∘ₗ LinearMap.mulLeft k ((κ ^ (-2 : ℤ) : Hˣ) : H)) κ s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
        (fun i : Fin gs.length => -Sliced.whitneyDegree w (Sliced.cross (gs.get i)))
        (fun i : Fin gs.length =>
          (Sliced.passages w (Sliced.cross (gs.get i))).filterMap fun p =>
            if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, p.2.1, -p.2.2)
            else none) :=
  graphicalValue.sum_eq_bracket κ s t w σ gs

/-- The sum does not depend on the order in which the entrances are listed. -/
theorem graphicalValue.sum_perm (w : List (List Elementary)) {gs gs' : List (ℕ × Bool × ℕ)}
    (h : gs.Perm gs') : graphicalValue.sum σ κ s t w gs = graphicalValue.sum σ κ s t w gs' := by
  unfold graphicalValue.sum
  exact Finset.sum_congr rfl fun f _ => (h.map _).prod_eq

/-- The walk upwards.  For base points, the word of each component is `κ⁻¹ x₁ ⋯ xₙ κ ^ (-W)`,
where `x₁, …, xₙ` are the letters of the passages of the walk from the base point upwards, in
the order of that walk, and `W` is its rotation number: following a component downwards from its
base point and multiplying later beads to the left is following it upwards and multiplying
earlier beads to the left. -/
theorem graphicalValue.sum_eq_sum_upward {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs) :
    graphicalValue.sum σ κ s t w gs =
      ∑ f : Fin ((Sliced.dartEnds w).length / 4) → ι,
        (gs.map fun g => σ (↑κ⁻¹ *
          ((Sliced.passages w g).map (graphicalValue.letter k κ s t w f)).prod *
            ↑(κ ^ (-Sliced.whitneyDegree w g)))).prod := by
  obtain ⟨hw, -, hlow, -, -⟩ := hgs
  unfold graphicalValue.sum
  refine Finset.sum_congr rfl fun f _ => ?_
  refine congrArg List.prod (List.map_congr_left fun g hg => ?_)
  have hgE : Sliced.IsEnd w g := by
    have := (hlow g hg).2
    unfold Sliced.IsEnd
    rwa [(hlow g hg).1]
  rw [graphicalValue.word_eq κ s t hw hgE]

end Sum

/-! ### Closed computations of the sum in the field with seven elements

Here `κ = 3`, with `κ⁻¹ = 5`, `σ = id` and the legs are `s = (1, 2)`, `t = (3, 4)`, so that
`∑ s j * t j = 4` and the sums see the powers of `κ`, the shape of the sum and the list of
entrances.  These are no data of a Hopf algebra with a ribbon element: the scalar
`Hennings.graphicalValue` is `0` on them. -/

section ZMod

/-- Two circles side by side, the left one with its base point on the left and the right one
with its base point on the right: `σ(1) σ(κ⁻²) = 25 = 4`. -/
theorem graphicalValue.sum_two_circles_zmod :
    graphicalValue.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.min, .min]] [(0, false, 0), (0, false, 3)] = 4 := by
  decide

/-- Two circles side by side, both with their base points on the right:
`σ(κ⁻²) σ(κ⁻²) = 16 = 2`. -/
theorem graphicalValue.sum_two_circles_right_zmod :
    graphicalValue.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.min, .min]] [(0, false, 1), (0, false, 3)] = 2 := by
  decide

/-- The curl: `κ⁻¹ (∑ t j * s j) = 5 * 11 = 6`. -/
theorem graphicalValue.sum_curl_zmod :
    graphicalValue.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = 6 := by
  decide

/-- The sliced Hopf link with the base points at the left ends of the two `max`: both rotation
numbers are `1`, no power of `κ` is inserted, and the sum over the two crossings is
`(∑ s j * t j)² = 16 = 2`. -/
theorem graphicalValue.sum_hopf_zmod :
    graphicalValue.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] = 2 := by
  decide

/-- The sliced Hopf link with the base points at the right ends of the two `max`: both rotation
numbers are `-1` and the sum is `(∑ s j * t j)² κ⁻⁴ = 16 * 16 = 4`. -/
theorem graphicalValue.sum_hopf_right_zmod :
    graphicalValue.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 1), (0, false, 3)] = 4 := by
  decide

/-- Only the walks that are listed are read: the sliced Hopf link with a single entrance gives
`∑ s i * t j` over both indices, which is `3 * 7 = 0`. -/
theorem graphicalValue.sum_hopf_one_entrance_zmod :
    graphicalValue.sum (LinearMap.id : ZMod 7 →ₗ[ZMod 7] ZMod 7)
      (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (![1, 2] : Fin 2 → ZMod 7) ![3, 4]
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0)] = 0 := by
  decide

end ZMod

/-! ### Closed computations of the sum in Sweedler's Hopf algebra

With `κ = g`, the single pair of legs `s = x`, `t = g` and `σ` a coefficient.  Here `S g = g`,
`S x = g x`, `S² x = -x` and `x g = -g x`: the antipode has order four and `x`, `g` do not
commute, so the sums see the sign of the crossing, the strands of the two legs, the sense of the
half-turns, the order of the beads and the entrance.  These legs are not those of an
R-matrix. -/

section Sweedler

open Hopf

/-- The curl with a `crossPos`, with its base point on its right strand: it passes under and
then over, and the word is `g * S⁻¹ g * S x = g * g * g x = g x`. -/
theorem graphicalValue.sum_curl_pos_sweedler :
    (graphicalValue.sum Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] : ℤ) = 1 := by
  decide

/-- The curl with a `crossNeg`, with its base point on its right strand: it passes over and
then under, where it carries `S x`, and the word is `g * S⁻¹ (S x) * S g = g * x * g = -x`, so
that the two kinds of crossings are told apart. -/
theorem graphicalValue.sum_curl_neg_sweedler :
    (graphicalValue.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] : ℤ) = -1 := by
  decide

/-- The curl with a `crossPos` has no `x`-coefficient where the curl with a `crossNeg` has
`-1`. -/
theorem graphicalValue.sum_curl_pos_sweedler_coeffX :
    (graphicalValue.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] : ℤ) = 0 := by
  decide

/-- The curl with a `crossPos`, with its base point on its left strand (the other direction and
another entrance): it passes over after one half-turn counterclockwise and then under after one
half-turn clockwise, and the word is `g * S x * S⁻¹ g = g * g x * g = -g x`. -/
theorem graphicalValue.sum_curl_pos_left_sweedler :
    (graphicalValue.sum Sweedler.coeffGXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.x) (fun _ => Sweedler.g)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 0)] : ℤ) = -1 := by
  decide

/-- Two circles that overlap, with a `crossPos` above a `crossNeg`, with the base points at the
left ends of the two `max`, for the legs `s = g + x`, `t = 1 + x`: the sum is `2`.  The
crossings are numbered in reading order, so that the first one is the positive one. -/
theorem graphicalValue.sum_pos_neg_sweedler :
    (graphicalValue.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.g + Sweedler.x) (fun _ => 1 + Sweedler.x)
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossNeg, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] : ℤ) = 2 := by
  decide

/-- The same two circles with the `crossNeg` above the `crossPos`: the sum is `0`, so that the
sign of each crossing is read at that crossing, and not at the other one. -/
theorem graphicalValue.sum_neg_pos_sweedler :
    (graphicalValue.sum Sweedler.coeffXLin (Sweedler.gUnit : (Sweedler ℤ)ˣ)
      (fun _ : Fin 1 => Sweedler.g + Sweedler.x) (fun _ => 1 + Sweedler.x)
      [[.max, .max], [.id, .crossNeg, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] : ℤ) = 0 := by
  decide

end Sweedler

/-! ### The scalar in a unimodular ribbon Hopf algebra -/

section General

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (κ : Hˣ) {ι : Type*} [Fintype ι]
  (σ : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- In a unimodular ribbon Hopf algebra, with `κ` the balancing element, a left integral `σ` and
base points, the scalar is the sum of the products over the components: the default does not
occur. -/
theorem graphicalValue_eq_sum (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ)
    {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs) :
    graphicalValue σ κ s t w gs = graphicalValue.sum σ κ s t w gs := by
  subst hR
  rw [graphicalValue, if_pos ⟨⟨v, hv, hG⟩, hU, hσ, hgs⟩]

/-- The empty diagram, with no component, has the scalar `1`. -/
theorem graphicalValue_nil (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t [] [] = 1 := by
  rw [graphicalValue_eq_sum κ σ s t hv hG hR hU hσ (by decide), graphicalValue.sum_nil]

/-! ### The default -/

/-- The scalar is `0` when the entrances are not base points of the word. -/
theorem graphicalValue_of_not_isBasePoints {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)} (h : ¬ closureBracket.IsBasePoints w gs) :
    graphicalValue σ κ s t w gs = 0 := by
  rw [graphicalValue, if_neg fun h' => h h'.2.2.2]

/-- The scalar is `0` when the Hopf algebra is not unimodular. -/
theorem graphicalValue_of_not_isUnimodular (h : ¬ Hopf.IsUnimodular k H)
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    graphicalValue σ κ s t w gs = 0 := by
  rw [graphicalValue, if_neg fun h' => h h'.2.1]

/-- The scalar is `0` when the linear form is not a left integral. -/
theorem graphicalValue_of_not_isLeftIntegralOn (h : ¬ Hopf.IsLeftIntegralOn k σ)
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    graphicalValue σ κ s t w gs = 0 := by
  rw [graphicalValue, if_neg fun h' => h h'.2.2.1]

/-- The scalar is `0` when the legs are not those of a universal R-matrix. -/
theorem graphicalValue_of_not_isUniversalRMatrix
    (h : ¬ Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j))
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    graphicalValue σ κ s t w gs = 0 := by
  rw [graphicalValue, if_neg]
  rintro ⟨⟨v, hv, -⟩, -⟩
  exact h hv.toIsUniversalRMatrix

/-- The scalar is `0` when `κ` is not a pivotal element: the balancing element of a ribbon
element is group-like and its conjugation is the square of the antipode. -/
theorem graphicalValue_of_not_isPivotalElem (h : ¬ Hopf.IsPivotalElem k (κ : H))
    (w : List (List Elementary)) (gs : List (ℕ × Bool × ℕ)) :
    graphicalValue σ κ s t w gs = 0 := by
  rw [graphicalValue, if_neg]
  rintro ⟨⟨v, hv, hG⟩, -⟩
  exact h (hG ▸ hv.isPivotalElem_balancingElement)

/-- The scalar does not depend on the order in which the base points of the components are
listed. -/
theorem graphicalValue_perm (w : List (List Elementary)) {gs gs' : List (ℕ × Bool × ℕ)}
    (h : gs.Perm gs') : graphicalValue σ κ s t w gs = graphicalValue σ κ s t w gs' := by
  by_cases hb : closureBracket.IsBasePoints w gs
  · by_cases hc : (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
        (κ : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
        Hopf.IsUnimodular k H ∧ Hopf.IsLeftIntegralOn k σ
    · rw [graphicalValue, graphicalValue, if_pos ⟨hc.1, hc.2.1, hc.2.2, hb⟩,
        if_pos ⟨hc.1, hc.2.1, hc.2.2, hb.perm h⟩, graphicalValue.sum_perm κ _ s t w h]
    · rw [graphicalValue, graphicalValue, if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩,
        if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩]
  · rw [graphicalValue_of_not_isBasePoints κ σ s t hb,
      graphicalValue_of_not_isBasePoints κ σ s t fun h' => hb (h'.perm h.symm)]

end General

/-! ### Values in finite dimension over a field

In a unimodular ribbon Hopf algebra of finite dimension over a field, a left integral `σ` has
`σ (S x) = σ (κ⁻² x)` for the balancing element `κ`, and `σ ∘ S` is a right integral: the scalar
is a bracket of Kauffman and Radford for a right integral, and the values of that bracket give
the values of the scalar. -/

section Values

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H] (κ : Hˣ)
  {ι : Type*} [Fintype ι] (σ : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- The conventions of Kauffman and Radford.  In a unimodular ribbon Hopf algebra of finite
dimension over a field the scalar is the bracket of Kauffman and Radford (`Hennings.bracket`)
for the right integral `σ ∘ S` and for the rotational Gauss code read along the walks that leave
the base points downwards, with the half-turns and the rotation numbers counted clockwise and
with the crossings `crossNeg` as the positive ones: their scalar of the mirror image of the
diagram in a vertical line. -/
theorem graphicalValue_eq_bracket (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ)
    {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs) :
    graphicalValue σ κ s t w gs =
      bracket (σ ∘ₗ antipode k) κ s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
        (fun i : Fin gs.length => -Sliced.whitneyDegree w (Sliced.cross (gs.get i)))
        (fun i : Fin gs.length =>
          (Sliced.passages w (Sliced.cross (gs.get i))).filterMap fun p =>
            if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, p.2.1, -p.2.2)
            else none) := by
  have he : σ ∘ₗ LinearMap.mulLeft k ((κ ^ (-2 : ℤ) : Hˣ) : H) = σ ∘ₗ antipode k := by
    ext x
    exact ((graphicalValue.laws_of_isRibbonElement hv hG hU hσ).2.2 x).symm
  rw [graphicalValue_eq_sum κ σ s t hv hG hR hU hσ hgs, graphicalValue.sum_eq_bracket, he]

/-- The round circle has the scalar `σ(1)` from its base point on the left, where no power of
`κ` is inserted, and from its base point on the right, where the word is `κ⁻²`: there
`σ (κ⁻²) = σ (S 1) = σ (1)`. -/
theorem graphicalValue_circle (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t [[.max], [.min]] [(0, false, 0)] = σ 1 ∧
      graphicalValue σ κ s t [[.max], [.min]] [(0, false, 1)] = σ 1 := by
  refine ⟨?_, ?_⟩
  · rw [graphicalValue_eq_sum κ σ s t hv hG hR hU hσ (by decide), graphicalValue.sum_circle_left]
  · have h := (graphicalValue.laws_of_isRibbonElement hv hG hU hσ).2.2 1
    rw [antipode_one, mul_one] at h
    rw [graphicalValue_eq_sum κ σ s t hv hG hR hU hσ (by decide),
      graphicalValue.sum_circle_right, h, inv_pow, ← zpow_natCast, ← zpow_neg]
    rfl

/-- The sliced curl with a `crossPos` has the scalar `σ(v⁻¹)`: the curl is the twist of the
modules of a ribbon Hopf algebra, which acts by `v⁻¹`. -/
theorem graphicalValue_curl_pos (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] =
      σ (Ring.inverse v) := by
  have h := bracket_curl_neg κ (σ ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, Hopf.antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq] at h
  rw [graphicalValue_eq_bracket κ σ s t hv hG hR hU hσ (by decide), ← h]
  show bracket _ κ s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
    (fun i : Fin 1 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The sliced curl with a `crossNeg` has the scalar `σ(v)`. -/
theorem graphicalValue_curl_neg (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] =
      σ v := by
  have h := bracket_curl_pos κ (σ ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, hv.antipode_eq] at h
  rw [graphicalValue_eq_bracket κ σ s t hv hG hR hU hσ (by decide), ← h]
  show bracket _ κ s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
    (fun i : Fin 1 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The curl whose small loop lies inside the large one: two maxima, a `crossNeg` of the two
branches of the small loop, a small minimum and a large one, with the base point on the right
branch of the large loop.  The rotation number is `-2`, so that the word starts with `κ⁻³`, the
component passes over the crossing after two half-turns clockwise and under it after three, and
the two branches run through the crossing in opposite vertical directions: the scalar is
`σ(v⁻¹)`, as for the curl with a `crossPos`, so that the power of `κ` fits the half-turns. -/
theorem graphicalValue_inner_curl (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t [[.max, .max], [.id, .crossNeg, .id], [.id, .min, .id], [.min]]
        [(0, false, 3)] = σ (Ring.inverse v) := by
  have h := bracket_inner_curl κ (σ ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, Hopf.antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq] at h
  rw [graphicalValue_eq_bracket κ σ s t hv hG hR hU hσ (by decide), ← h]
  show bracket _ κ s t (m := 1) (n := 1) (fun c : Fin 1 => _) (fun i : Fin 1 => _)
    (fun i : Fin 1 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The second Reidemeister move.  Two overlapping circles, with a `crossPos` above a
`crossNeg`, with the base points at their rightmost points: the scalar is `σ(1) σ(1)`, that of
two disjoint circles. -/
theorem graphicalValue_overlapping_circles (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossNeg, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] = σ 1 * σ 1 := by
  have h := bracket_overlapping_circles κ (σ ∘ₗ antipode k) s t hv hG hR
  rw [LinearMap.comp_apply, antipode_one,
    ← bracket_comp_equiv s t (σ ∘ₗ antipode k) κ (Equiv.swap (0 : Fin 2) 1)] at h
  rw [graphicalValue_eq_bracket κ σ s t hv hG hR hU hσ (by decide), ← h]
  show bracket _ κ s t (m := 2) (n := 2) (fun c : Fin 2 => _) (fun i : Fin 2 => _)
    (fun i : Fin 2 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The Hopf link of the source, two overlapping circles with two `crossNeg` and the base
points at their rightmost points: in a factorizable unimodular ribbon Hopf algebra of finite
dimension over a field the scalar is `σ(v⁻¹) σ(v)`; the normalised scalar of this surgery
diagram of the 3-sphere is `1`. -/
theorem graphicalValue_hopf_link (hv : Hopf.IsRibbonElement k R v)
    (hF : Hopf.IsFactorizable k R)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] = σ (Ring.inverse v) * σ v := by
  have h := bracket_hopf_link κ (σ ∘ₗ antipode k) s t hv hF
    (Hopf.isRightIntegralOn_comp_antipode_iff.2 hσ) hG hR
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hopf.antipode_ringInverse hv.isUnit_ribbon,
    hv.antipode_eq,
    ← bracket_comp_equiv s t (σ ∘ₗ antipode k) κ (Equiv.swap (0 : Fin 2) 1)] at h
  rw [graphicalValue_eq_bracket κ σ s t hv hG hR hU hσ (by decide), ← h]
  show bracket _ κ s t (m := 2) (n := 2) (fun c : Fin 2 => _) (fun i : Fin 2 => _)
    (fun i : Fin 2 => _) = _
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-! ### The base points

The source fixes a base point on each component.  In finite dimension over a field the scalar
does not depend on this choice: a base point may be moved to any other lower end of a row on its
component, which the walk from it passes upwards or downwards; outside the unimodular ribbon
Hopf algebras all the scalars compared are `0`. -/

/-- Harmless choice (the base point), for every diagram.  The scalar does not change when one of
the base points, `g`, is moved to another lower end `g'` of a row that the walk from `g` upwards
passes upwards. -/
theorem graphicalValue_move_base_point {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : g' ∈ Sliced.orbit w g) :
    graphicalValue σ κ s t w (l₁ ++ g' :: l₂) = graphicalValue σ κ s t w (l₁ ++ g :: l₂) := by
  by_cases hc : (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
      (κ : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
      Hopf.IsUnimodular k H ∧ Hopf.IsLeftIntegralOn k σ
  · obtain ⟨⟨v, hv, hG⟩, hU, hσ⟩ := hc
    obtain ⟨hκ, hT, -⟩ := graphicalValue.laws_of_isRibbonElement hv hG hU hσ
    rw [graphicalValue_eq_sum κ σ s t hv hG rfl hU hσ (h.move hg' hmem),
      graphicalValue_eq_sum κ σ s t hv hG rfl hU hσ h]
    exact graphicalValue.sum_move_base_point κ s t σ hκ hT h hg' hmem
  · rw [graphicalValue, graphicalValue, if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩,
      if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩]

/-- Harmless choice (the base point), for every diagram.  The scalar does not change when one of
the base points, `g`, is replaced by a lower end `g'` of a row that the walk from `g` upwards
passes downwards: a point on the other branches of the component. -/
theorem graphicalValue_reverse_direction {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂)) (hg' : g'.2.1 = false)
    (hmem : Sliced.cross g' ∈ Sliced.orbit w g) :
    graphicalValue σ κ s t w (l₁ ++ g' :: l₂) = graphicalValue σ κ s t w (l₁ ++ g :: l₂) := by
  by_cases hc : (∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
      (κ : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v) ∧
      Hopf.IsUnimodular k H ∧ Hopf.IsLeftIntegralOn k σ
  · obtain ⟨⟨v, hv, hG⟩, hU, hσ⟩ := hc
    obtain ⟨hκ, hT, hD⟩ := graphicalValue.laws_of_isRibbonElement hv hG hU hσ
    rw [graphicalValue_eq_sum κ σ s t hv hG rfl hU hσ (h.reverse hg' hmem),
      graphicalValue_eq_sum κ σ s t hv hG rfl hU hσ h]
    exact graphicalValue.sum_reverse_direction κ s t σ hκ hT hD h hg' hmem
  · rw [graphicalValue, graphicalValue, if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩,
      if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩]

/-! ### The other form of the scalar

`Hennings.closureBracket.sliced` evaluates the same diagrams by the rules in which the strand that
passes over carries the first leg of the R-matrix and the components are followed upwards: its
value on a diagram is the value of `Hennings.graphicalValue` on the diagram turned over about a
vertical axis.  On the diagrams below, which that turn maps to themselves, the two agree. -/

/-- The two forms of the scalar agree on the round circle, from both base points, and on the two
curls. -/
theorem graphicalValue_eq_closureBracket_sliced (hv : Hopf.IsRibbonElement k R v)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t [[.max], [.min]] [(0, false, 0)] =
        closureBracket.sliced σ κ s t [[.max], [.min]] [(0, false, 0)] ∧
      graphicalValue σ κ s t [[.max], [.min]] [(0, false, 1)] =
        closureBracket.sliced σ κ s t [[.max], [.min]] [(0, false, 1)] ∧
      graphicalValue σ κ s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
          [(0, false, 3)] =
        closureBracket.sliced σ κ s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
          [(0, false, 3)] ∧
      graphicalValue σ κ s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
          [(0, false, 3)] =
        closureBracket.sliced σ κ s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
          [(0, false, 3)] := by
  have h1 := (graphicalValue.laws_of_isRibbonElement hv hG hU hσ).2.2 1
  rw [antipode_one, mul_one] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(graphicalValue_circle κ σ s t hv hG hR hU hσ).1,
      closureBracket.sliced_circle_clockwise κ σ s t hv hG hR hU hσ, h1, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    rfl
  · rw [(graphicalValue_circle κ σ s t hv hG hR hU hσ).2,
      closureBracket.sliced_circle_counterclockwise κ σ s t hv hG hR hU hσ]
  · rw [graphicalValue_curl_pos κ σ s t hv hG hR hU hσ,
      closureBracket.sliced_curl_pos κ σ s t hv hG hR hU hσ]
  · rw [graphicalValue_curl_neg κ σ s t hv hG hR hU hσ,
      closureBracket.sliced_curl_neg κ σ s t hv hG hR hU hσ]

/-- The two forms of the scalar agree on the Hopf link, in a factorizable unimodular ribbon Hopf
algebra. -/
theorem graphicalValue_eq_closureBracket_sliced_hopf_link (hv : Hopf.IsRibbonElement k R v)
    (hF : Hopf.IsFactorizable k R)
    (hG : (κ : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hU : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ) :
    graphicalValue σ κ s t
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] =
      closureBracket.sliced σ κ s t
        [[.max, .max], [.id, .crossNeg, .id], [.id, .crossNeg, .id], [.min, .min]]
        [(1, false, 2), (1, false, 3)] := by
  rw [graphicalValue_hopf_link κ σ s t hv hF hG hR hU hσ,
    closureBracket.sliced_hopf_link κ σ s t hv hF hG hR hU hσ]

end Values

/-! ### The source's setting -/

section ThreeModular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {ι : Type*} [Fintype ι]

/-- The source's setting gives the scalar back.  A finite-dimensional 3-modular Hopf algebra
with universal R-matrix `R = ∑ s j ⊗ t j` and distinguished element `κ` is a unimodular ribbon
Hopf algebra, with the ribbon element `u κ⁻¹` and the balancing element `κ`: for a left integral
`σ` and for base points, the scalar is the sum of the products over the components, and the
default does not occur. -/
theorem graphicalValue_eq_sum_of_isThreeModular {R : A ⊗[k] A} {κ : Aˣ}
    (hA : Hopf.IsThreeModular k R (κ : A)) {σ : A →ₗ[k] k}
    (hσ : Hopf.IsLeftIntegralOn k σ) (s t : ι → A) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (hgs : closureBracket.IsBasePoints w gs) :
    graphicalValue σ κ s t w gs = graphicalValue.sum σ κ s t w gs :=
  graphicalValue_eq_sum κ σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
    (Hopf.isRibbonElement_of_isThreeModular hA).2.symm hR
    (Hopf.isUnimodular_of_isThreeModular hA) hσ hgs

/-- In the source's setting the round circle has the scalar `σ(1)`, the curl with a `crossPos`
the scalar `σ(v⁻¹)` and the curl with a `crossNeg` the scalar `σ(v)`, for the ribbon element
`v = u κ⁻¹` of the 3-modular Hopf algebra, written `u S(κ)`. -/
theorem graphicalValue_curl_of_isThreeModular {R : A ⊗[k] A} {κ : Aˣ}
    (hA : Hopf.IsThreeModular k R (κ : A)) {σ : A →ₗ[k] k}
    (hσ : Hopf.IsLeftIntegralOn k σ) (s t : ι → A) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    graphicalValue σ κ s t [[.max], [.min]] [(0, false, 0)] = σ 1 ∧
      graphicalValue σ κ s t [[.max, .max], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 3)] =
        σ (Ring.inverse (Hopf.drinfeldElement k R * antipode k (κ : A))) ∧
      graphicalValue σ κ s t [[.max, .max], [.id, .crossNeg, .id], [.min, .min]]
        [(0, false, 3)] =
        σ (Hopf.drinfeldElement k R * antipode k (κ : A)) :=
  ⟨(graphicalValue_circle κ σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
      (Hopf.isRibbonElement_of_isThreeModular hA).2.symm hR
      (Hopf.isUnimodular_of_isThreeModular hA) hσ).1,
    graphicalValue_curl_pos κ σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
      (Hopf.isRibbonElement_of_isThreeModular hA).2.symm hR
      (Hopf.isUnimodular_of_isThreeModular hA) hσ,
    graphicalValue_curl_neg κ σ s t (Hopf.isRibbonElement_of_isThreeModular hA).1
      (Hopf.isRibbonElement_of_isThreeModular hA).2.symm hR
      (Hopf.isUnimodular_of_isThreeModular hA) hσ⟩

end ThreeModular

/-! ### Nichols' Hopf algebra `E(2)` over the field with three elements

`E(2)` with the R-matrix `R_1`, whose eight legs are `2 • rLegFst 1 j` and `rLegSnd j`, and with
`κ = c` is a 3-modular Hopf algebra that is neither semisimple nor factorizable; its ribbon
element is `v = 1 - xy`, and the left integral `σ` is the coordinate along `xy`, so that
`σ(v) = -1 = 2`, `σ(v⁻¹) = 1` and `σ(1) = 0`. -/

section NicholsTwo

open Hopf

/-- The source's kind.  Over a field `k` with `2 h = 1` and for `s ≠ 0`, Nichols' Hopf algebra
`E(2)` with the R-matrix `R_s` and `κ = c` is 3-modular, the coordinate `σ` along `xy` is a left
integral, and the two curls have the scalars `σ(v⁻¹) = s` and `σ(v) = -s` for the ribbon element
`v = 1 - s xy`: the two signs of the crossing are told apart, as `2 s ≠ 0`. -/
theorem graphicalValue_curl_nicholsTwo_of_field {k : Type*} [Field k] {h s : k}
    (hh : 2 * h = 1) (hs : s ≠ 0) :
    IsThreeModular k (∑ j, (h • NicholsTwo.rLegFst s j) ⊗ₜ[k] NicholsTwo.rLegSnd j)
        (NicholsTwo.c : NicholsTwo k) ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = s ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] = -s := by
  have hinv : Ring.inverse ((1 : NicholsTwo k) - s • NicholsTwo.xy) = 1 + s • NicholsTwo.xy :=
    Ring.inverse_unit (⟨1 - s • NicholsTwo.xy, 1 + s • NicholsTwo.xy,
      by rw [NicholsTwo.one_sub_smul_xy_mul, NicholsTwo.one_add_smul_xy_mul_one_sub],
      NicholsTwo.one_add_smul_xy_mul_one_sub s⟩ : (NicholsTwo k)ˣ)
  refine ⟨NicholsTwo.rMatrix_eq_sum h s ▸ isThreeModular_nicholsTwo hh hs, ?_, ?_⟩
  · rw [graphicalValue_curl_pos (NicholsTwo.cUnit : (NicholsTwo k)ˣ) NicholsTwo.coeffXYLin
      (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
      (NicholsTwo.isRibbonElement_rMatrix hh s) (NicholsTwo.balancingElement_rMatrix hh s).symm
      (NicholsTwo.rMatrix_eq_sum h s) NicholsTwo.isUnimodular
      NicholsTwo.isLeftIntegralOn_coeffXYLin, hinv]
    simp
  · rw [graphicalValue_curl_neg (NicholsTwo.cUnit : (NicholsTwo k)ˣ) NicholsTwo.coeffXYLin
      (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
      (NicholsTwo.isRibbonElement_rMatrix hh s) (NicholsTwo.balancingElement_rMatrix hh s).symm
      (NicholsTwo.rMatrix_eq_sum h s) NicholsTwo.isUnimodular
      NicholsTwo.isLeftIntegralOn_coeffXYLin]
    simp

/-- The curl with a `crossPos` has the scalar `σ(v⁻¹) = 1` and the curl with a `crossNeg` has
the scalar `σ(v) = 2`, from the base point on the right strand. -/
theorem graphicalValue_curl_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = 1 ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossNeg, .id], [.min, .min]] [(0, false, 3)] = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  constructor <;>
  · rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

/-- The base point does not matter on the curl with a `crossPos`: from the left strand, where
the component is followed in the other direction, and from the lower ends of the maxima and of
the crossing, the scalar is `σ(v⁻¹) = 1` again. -/
theorem graphicalValue_curl_nicholsTwo_base_points :
    ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (0, false, 1), (0, false, 2), (1, false, 1), (1, false, 2)],
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [g] = 1 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
  · rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

/-- The curl with its loop inside and a `crossPos`, of writhe `-1`, has the scalar `σ(v) = 2`
from both branches of its large maximum, where the rotation numbers are `-2` and `2`. -/
theorem graphicalValue_inner_curl_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]] [(0, false, 1)] = 2 ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]] [(0, false, 0)] = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  constructor <;>
  · rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

set_option maxRecDepth 8000 in
/-- Two curls on one component add their framings: with two `crossPos` the scalar is
`σ(v⁻²) = 2`, with two `crossNeg` it is `σ(v²) = 1`, and with one of each it is `σ(1) = 0`, the
scalar of the round circle. -/
theorem graphicalValue_two_curls_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max, .max], [.id, .crossPos, .crossPos, .id], [.min, .min, .min]]
        [(0, false, 0)] = 2 ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max, .max], [.id, .crossNeg, .crossNeg, .id], [.min, .min, .min]]
        [(0, false, 0)] = 1 ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max, .max], [.id, .crossPos, .crossNeg, .id], [.min, .min, .min]]
        [(0, false, 0)] = 0 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

set_option maxRecDepth 8000 in
/-- The sliced Hopf link with two `crossPos` has the scalar `σ(v⁻¹) σ(v) = 2`, with the base
points at the rightmost points of its components. -/
theorem graphicalValue_hopf_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(1, false, 2), (1, false, 3)] = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
    NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
  decide

set_option maxRecDepth 8000 in
/-- The base points do not matter on the sliced Hopf link: at the left ends of the maxima, at
their right ends, or one of each, the scalar is `2` again. -/
theorem graphicalValue_hopf_nicholsTwo_base_points :
    ∀ gs ∈ [[((0 : ℕ), false, (0 : ℕ)), (0, false, 2)], [(0, false, 1), (0, false, 3)],
        [(0, false, 0), (0, false, 3)]],
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]] gs = 2 := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  intro gs hgs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl | rfl <;>
  · rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩]
    decide

/-- The two forms of the scalar agree in `E(2)` on the curls with their loops inside, from
either branch of the large maximum: `Hennings.closureBracket.sliced` has the same values
(`Hennings.closureBracket.sliced_inner_curl_nicholsTwo`). -/
theorem graphicalValue_eq_closureBracket_sliced_nicholsTwo :
    ∀ g ∈ [((0 : ℕ), false, (0 : ℕ)), (0, false, 1)],
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
          (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
          (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
          [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]] [g] =
        closureBracket.sliced (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
          (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
          (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
          [[.max], [.id, .max, .id], [.id, .crossPos, .id], [.min, .min]] [g] := by
  have hE := NicholsTwo.exists_isRibbonElement_sum (k := ZMod 3) (h := 2) (by decide) 1
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
  · rw [graphicalValue, if_pos ⟨hE, NicholsTwo.isUnimodular,
      NicholsTwo.isLeftIntegralOn_coeffXYLin, by decide⟩, closureBracket.sliced,
      if_pos ⟨inferInstance, hE, NicholsTwo.isUnimodular, NicholsTwo.isLeftIntegralOn_coeffXYLin,
        by decide⟩]
    decide

/-- Default: an upper end is not a base point.  With the upper left end of the row of its
crossing as entrance, the curl gets the scalar `0`, although the sum along the walk from it
is `1`. -/
theorem graphicalValue_upper_end_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(1, true, 0)] = 0 :=
  graphicalValue_of_not_isBasePoints _ _ _ _ (by decide)

/-- Default: every component needs its base point.  The sliced Hopf link with one entrance gets
the scalar `0`, although the sum along that one walk is `1`. -/
theorem graphicalValue_hopf_one_entrance_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0)] = 0 :=
  graphicalValue_of_not_isBasePoints _ _ _ _ (by decide)

/-- Default: two entrances on one component of the sliced Hopf link get the scalar `0`, although
the sums along these walks are `2`. -/
theorem graphicalValue_hopf_same_component_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0), (1, false, 0)] = 0 ∧
      graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
        (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
        (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
        [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
        [(0, false, 0), (1, false, 2)] = 0 :=
  ⟨graphicalValue_of_not_isBasePoints _ _ _ _ (by decide),
    graphicalValue_of_not_isBasePoints _ _ _ _ (by decide)⟩

/-- Default: the counit of `E(2)` is not a left integral, and with it the circle gets the
scalar `0` and not the counit of `1`. -/
theorem graphicalValue_counit_nicholsTwo :
    graphicalValue (Coalgebra.counit : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max], [.min]] [(0, false, 0)] = 0 := by
  refine graphicalValue_of_not_isLeftIntegralOn _ _ _ _ (fun h => ?_) _ _
  have h1 := h (NicholsTwo.c : NicholsTwo (ZMod 3))
  rw [NicholsTwo.isGroupLikeElem_c.comul_eq_tmul_self, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul] at h1
  have h2 := congrArg NicholsTwo.coeffOne h1
  revert h2
  decide

/-- Default: `1` is not the balancing element of `E(2)`, whose antipode is not an involution,
and with `1` in place of `κ = c` the sliced Hopf link gets the scalar `0`, although the sum
is `2`. -/
theorem graphicalValue_one_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (1 : (NicholsTwo (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • NicholsTwo.rLegFst 1 j) NicholsTwo.rLegSnd
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.min, .min]]
      [(0, false, 0), (0, false, 2)] = 0 := by
  refine graphicalValue_of_not_isPivotalElem _ _ _ _ (fun h => ?_) _ _
  refine NicholsTwo.antipode_antipode_x_ne (R := ZMod 3) (by decide) ?_
  rw [h.antipode_antipode]
  simp

/-- Default: the single pair of legs `cxy ⊗ 1` is not a universal R-matrix of `E(2)`, and with
it the curl gets the scalar `0`, although the sum is `1`. -/
theorem graphicalValue_not_rMatrix_nicholsTwo :
    graphicalValue (NicholsTwo.coeffXYLin : NicholsTwo (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (NicholsTwo.cUnit : (NicholsTwo (ZMod 3))ˣ)
      (fun _ : Fin 1 => NicholsTwo.cxy) (fun _ => 1)
      [[.max, .max], [.id, .crossPos, .id], [.min, .min]] [(0, false, 3)] = 0 := by
  refine graphicalValue_of_not_isUniversalRMatrix _ _ _ _ (fun h => ?_) _ _
  have h1 := h.lid_counit_rTensor
  rw [Fin.sum_univ_one, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  have h2 := congrArg NicholsTwo.coeffOne h1
  revert h2
  simp

/-- Default: Sweedler's Hopf algebra with its R-matrix `R_1`, ribbon element `1`, balancing
element `g` and left integral the coordinate along `x` is not unimodular, and already the empty
diagram gets the scalar `0` and not `1`. -/
theorem graphicalValue_nil_sweedler :
    graphicalValue (Sweedler.coeffXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (Sweedler.gUnit : (Sweedler (ZMod 3))ˣ)
      (fun j => (2 : ZMod 3) • Sweedler.rLegFst 1 j) Sweedler.rLegSnd [] [] = 0 :=
  graphicalValue_of_not_isUnimodular _ _ _ _
    (sweedler_not_isUnimodular (ZMod 3) (by decide)) _ _

/-- The integral is a left integral.  The Laurent polynomials over Sweedler's Hopf algebra are
unimodular and, with the R-matrix `R_1`, the ribbon element `1` and the balancing element `g`
of Sweedler's Hopf algebra, a ribbon Hopf algebra; the coordinate along `x` of the constant
coefficient is a left integral on them that is not a right integral.  With it the empty link has
the scalar `1`, and not the default `0`. -/
theorem graphicalValue_nil_sweedler_laurent :
    graphicalValue
      ((Sweedler.coeffXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3) ∘ₗ Hopf.laurentCoeffZero)
      (Sweedler.gLaurentUnit : (LaurentPolynomial (Sweedler (ZMod 3)))ˣ)
      (fun j => LaurentPolynomial.C ((2 : ZMod 3) • Sweedler.rLegFst 1 j))
      (fun j => LaurentPolynomial.C (Sweedler.rLegSnd j)) [] [] = 1 := by
  rw [graphicalValue, if_pos ⟨Sweedler.exists_isRibbonElement_sum_laurent
    (k := ZMod 3) (h := 2) (by decide) 1, Hopf.isUnimodular_laurentPolynomial,
    Sweedler.isLeftIntegralOn_coeffXLin_comp_laurentCoeffZero, by decide⟩]
  show (∑ f : Fin 0 → Fin 8, (1 : ZMod 3)) = 1
  simp

/-- The integral is not a right integral.  On the Laurent polynomials over Sweedler's Hopf
algebra, with the same R-matrix and balancing element, the coordinate along `g * x` of the
constant coefficient is a right integral that is not a left integral: with it the empty link
gets the default `0`, and not `1`. -/
theorem graphicalValue_nil_sweedler_laurent_right :
    Hopf.IsRightIntegralOn (ZMod 3)
        ((Sweedler.coeffGXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3) ∘ₗ
          Hopf.laurentCoeffZero) ∧
      graphicalValue
        ((Sweedler.coeffGXLin : Sweedler (ZMod 3) →ₗ[ZMod 3] ZMod 3) ∘ₗ Hopf.laurentCoeffZero)
        (Sweedler.gLaurentUnit : (LaurentPolynomial (Sweedler (ZMod 3)))ˣ)
        (fun j => LaurentPolynomial.C ((2 : ZMod 3) • Sweedler.rLegFst 1 j))
        (fun j => LaurentPolynomial.C (Sweedler.rLegSnd j)) [] [] = 0 := by
  refine ⟨Sweedler.isRightIntegralOn_coeffGXLin_comp_laurentCoeffZero, ?_⟩
  rw [graphicalValue, if_neg fun h =>
    Sweedler.not_isLeftIntegralOn_coeffGXLin_comp_laurentCoeffZero h.2.2.1]

end NicholsTwo

end Hennings
