/-
The move of type III of the planar algebra BMW on the single label `R`.
-/
import Canon.Lemmas.BMWPlanar.ClosedString
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The move of type III on the single label `R`

Relation (v) of the planar algebra BMW expresses the label `Q` by the label `R`, upright and
after a quarter turn alike.  Putting this into relation (iv) gives the form of the move of
type III on the single label `R`: on three strings the two products of three boxes `R`, on the
left, on the right and on the left, and on the right, on the left and on the right, add up to a
combination of products with at most two boxes `R`
(`PlanarAlgebraB.BMW.ofWord_triangle_single_label`, and for classes of tangles
`PlanarAlgebraB.BMW.mk_place_triangle_single_label`).  This holds in every planar algebra
presented by a set of relations that contains the relations (i) to (v).
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] {a x : Kˣ}
  {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}

/-- Relation (v) on the first two of three strings. -/
theorem ofWord_skein_three_zero (hS : relations a x ⊆ S) :
    Presented.ofWord K S 3 [Slice.box 0 Label.R] + Presented.ofWord K S 3 [Slice.box 0 Label.Q] =
      (x : K) • (1 + Presented.ofWord K S 3 [Slice.cup 0, Slice.cap 0]) := by
  have hv : ∀ cw ∈ [((1 : K), [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]),
      (-(x : K), []), (-(x : K), cupCap)], Valid false 2 cw.2 2 := by
    simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap]
  have h := sum_ofWord_ctx (S := S) hv (sum_ofWord_of_mem hS (by simp [relationList]) hv)
    (k := 3) (c := 3) (i := 0) (u := []) (v := []) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul,
    add_zero, List.append_nil, cupCap, Slice.shift, Slice.box, Slice.cap, Slice.cup,
    List.nil_append, Presented.ofWord_nil] at h
  simp only [Slice.box, Slice.cap, Slice.cup]
  rw [smul_add, ← sub_eq_zero, ← h]
  abel

/-- Relation (v) after a quarter turn, on the last two of three strings. -/
theorem ofWord_skein_three_one (hS : relations a x ⊆ S) :
    Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] +
        Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] =
      (x : K) • (1 + Presented.ofWord K S 3 [Slice.cup 1, Slice.cap 1]) := by
  have hv : ∀ cw ∈ [((1 : K), [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]),
      (-(x : K), []), (-(x : K), cupCap)], Valid false 2 cw.2 2 := by
    simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap]
  have h := sum_ofWord_ctx (S := S) hv (sum_ofWord_of_mem hS (by simp [relationList]) hv)
    (k := 3) (c := 5) (i := 2) (u := [Slice.cap 3]) (v := [Slice.cup 1]) (by decide)
  have h1 : Presented.ofWord K S 3 [Slice.cap 3, Slice.cup 1] =
      Presented.ofWord K S 3 [Slice.cup 1, Slice.cap 1] :=
    Presented.ofWord_eq_of_runMoves [Move.up 0] (by decide) (by decide)
  have h2 : Presented.ofWord K S 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] = 1 := by
    rw [← Presented.ofWord_nil (K := K) (R := S) 3]
    exact Presented.ofWord_eq_of_runMoves [Move.del 0, Move.del 0] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul,
    add_zero, cupCap, Slice.shift, Slice.box, Slice.cap, Slice.cup, List.cons_append,
    List.nil_append] at h
  simp only [Slice.box, Slice.cap, Slice.cup] at h1 h2 ⊢
  rw [h1, h2] at h
  rw [smul_add, ← sub_eq_zero, ← h]
  abel

/-- Relation (iv) as an identity between products of classes on three strings. -/
theorem ofWord_triangle_three (hS : relations a x ⊆ S) :
    Presented.ofWord K S 3 [Slice.box 0 Label.Q] *
        Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          Presented.ofWord K S 3 [Slice.box 0 Label.R] =
      Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        Presented.ofWord K S 3 [Slice.box 0 Label.R] *
          Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] := by
  have hv : ∀ cw ∈ [((1 : K), Slice.box 0 Label.Q :: (placeWord Label.Q 1 ++
      [Slice.box 0 Label.R])), (-1, placeWord Label.Q 1 ++ Slice.box 0 Label.R ::
        placeWord Label.R 1)], Valid false 3 cw.2 3 := by
    simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      placeWord]
  have h := sum_ofWord_of_mem (S := S) hS (by simp [relationList]) hv
  have e1 : Presented.ofWord K S 3 [Slice.box 0 Label.Q, Slice.cap 3, Slice.box 2 Label.Q,
      Slice.cup 1, Slice.box 0 Label.R] = Presented.ofWord K S 3 [Slice.box 0 Label.Q] *
        Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          Presented.ofWord K S 3 [Slice.box 0 Label.R] := by
    rw [← Presented.ofWord_append (by decide) (by decide),
      ← Presented.ofWord_append (by decide) (by decide)]
    rfl
  have e2 : Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
      Slice.box 0 Label.R, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] =
        Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          Presented.ofWord K S 3 [Slice.box 0 Label.R] *
            Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] := by
    rw [← Presented.ofWord_append (by decide) (by decide),
      ← Presented.ofWord_append (by decide) (by decide)]
    rfl
  rw [← e1, ← e2, ← sub_eq_zero, ← h]
  simp [placeWord, sub_eq_add_neg]

/-- The move of type III on the single label `R`, for classes of lists of slices: on three
strings, with `r₀` the box `R` on the first two strings, `r₁` the box `R` on the last two after
a quarter turn, and `e₀`, `e₁` the cup above the cap on the first two and on the last two
strings, `r₀ r₁ r₀ + r₁ r₀ r₁` is a combination of products with at most two boxes. -/
theorem ofWord_triangle_single_label (hS : relations a x ⊆ S) {r₀ r₁ e₀ e₁ : Presented K S 3}
    (hr₀ : r₀ = Presented.ofWord K S 3 [Slice.box 0 Label.R])
    (hr₁ : r₁ = Presented.ofWord K S 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1])
    (he₀ : e₀ = Presented.ofWord K S 3 [Slice.cup 0, Slice.cap 0])
    (he₁ : e₁ = Presented.ofWord K S 3 [Slice.cup 1, Slice.cap 1]) :
    r₀ * r₁ * r₀ + r₁ * r₀ * r₁ =
      (x : K) • ((1 + e₁) * r₀ * r₁ + (1 + e₀) * r₁ * r₀ + r₀ * (1 + e₁) * r₀) -
        ((x : K) * x) • ((1 + e₀) * (1 + e₁) * r₀) := by
  have h0 := ofWord_skein_three_zero (S := S) hS
  have h1 := ofWord_skein_three_one (S := S) hS
  have h := ofWord_triangle_three (S := S) hS
  rw [← hr₀, ← he₀] at h0
  rw [← hr₁, ← he₁] at h1
  rw [← hr₀, ← hr₁, eq_sub_of_add_eq' h0, eq_sub_of_add_eq' h1] at h
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, add_mul, mul_add,
    one_mul, mul_one, smul_add, smul_smul] at h ⊢
  linear_combination (norm := module) h

/-- The move of type III on the single label `R`, for classes of tangles: on three strings, with
`r₀` and `r₁` the classes of `R` placed on the strings `0`, `1` and on the strings `1`, `2`, and
`e₀`, `e₁` the classes of the cup above the cap on the same strings, `r₀ r₁ r₀ + r₁ r₀ r₁` is a
combination of products with at most two boxes `R`. -/
theorem mk_place_triangle_single_label (hS : relations a x ⊆ S) {r₀ r₁ e₀ e₁ : Presented K S 3}
    (hr₀ : r₀ = Presented.mk K S 3 (MonoidAlgebra.of K _ (place Label.R 3 0)))
    (hr₁ : r₁ = Presented.mk K S 3 (MonoidAlgebra.of K _ (place Label.R 3 1)))
    (he₀ : e₀ = Presented.mk K S 3 (MonoidAlgebra.of K _ (TangleB.jonesE 3 1)))
    (he₁ : e₁ = Presented.mk K S 3 (MonoidAlgebra.of K _ (TangleB.jonesE 3 2))) :
    r₀ * r₁ * r₀ + r₁ * r₀ * r₁ =
      (x : K) • ((1 + e₁) * r₀ * r₁ + (1 + e₀) * r₁ * r₀ + r₀ * (1 + e₁) * r₀) -
        ((x : K) * x) • ((1 + e₀) * (1 + e₁) * r₀) := by
  have hv₀ : Valid false 3 (placeWord Label.R 0) 3 := by decide
  have hv₁ : Valid false 3 (placeWord Label.R 1) 3 := by decide
  refine ofWord_triangle_single_label hS (hr₀.trans ?_) (hr₁.trans ?_) (he₀.trans ?_)
    (he₁.trans ?_)
  · rw [place, dif_pos hv₀, ← Presented.ofWord_of_valid hv₀]
    rfl
  · rw [place, dif_pos hv₁, ← Presented.ofWord_of_valid hv₁]
    rfl
  · rw [TangleB.jonesE, dif_pos (by decide), ← Presented.ofWord_of_valid]
  · rw [TangleB.jonesE, dif_pos (by decide), ← Presented.ofWord_of_valid]

end BMW

end PlanarAlgebraB
