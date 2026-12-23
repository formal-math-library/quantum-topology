/-
Identities of the planar algebra BMW on two, three and four strings.
-/
import Canon.Lemmas.BMWPlanar.RelationWords

/-!
# Identities of BMW on few strings

The relations (i) to (v) of the planar algebra BMW are stated for boxes with an unshaded region
on their left.  This file derives from them the identities between the crossings on neighbouring
strings that the presentation of the Birman–Murakami–Wenzl algebras asks for, on two, three and
four strings: a crossing on the strings `1` and `2`, counted from `0`, is the box after a quarter
turn, as in `PlanarAlgebraB.BMW.place`.  Each identity is a chain of relations and isotopies of
lists of slices; the isotopies are given by lists of moves that are checked by evaluation.

The identities are first proved for classes of lists of slices (`word_…`), then restated as
identities between products in the algebras.
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] {a x : Kˣ}

/-- The class of two lists of slices, one above the other, is the product of the classes. -/
theorem word_append {k : ℕ} {w w' : List (Slice Label)} (h : Valid false k w k)
    (h' : Valid false k w' k) : word a x k (w ++ w') = word a x k w * word a x k w' :=
  Presented.ofWord_append h h'

/-- The class of the empty list of slices is the unit. -/
theorem word_nil (k : ℕ) : word a x k [] = 1 :=
  Presented.ofWord_nil k

/-! ### Lists of slices -/

/-- On two strings, `R` above the cup above the cap is `a⁻¹` times the cup above the cap. -/
theorem word_R_cupCap :
    word a x 2 [Slice.box 0 Label.R, Slice.cup 0, Slice.cap 0] =
      ((a⁻¹ : Kˣ) : K) • word a x 2 [Slice.cup 0, Slice.cap 0] := by
  have h1 : word a x 2 [Slice.box 0 Label.R, Slice.cup 0, Slice.cap 0] =
      word a x 2 [Slice.cap 0, Slice.cap 1, Slice.box 2 Label.R, Slice.cup 3, Slice.cup 2,
        Slice.cup 0, Slice.cap 0] :=
    word_R_halfTurn (u := [])
      (v := [Slice.cup 0, Slice.cap 0]) (i := 0) (c := 2) (by decide)
  have h2 : word a x 2 [Slice.cap 0, Slice.cap 1, Slice.box 2 Label.R, Slice.cup 3, Slice.cup 2,
      Slice.cup 0, Slice.cap 0] =
      word a x 2 [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1, Slice.cup 0, Slice.cap 0] :=
    word_eq_of_moves
      [Move.up 4, Move.up 3, Move.up 2, Move.del 1]
      (by decide) (by decide)
  have h3 : word a x 2 [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1, Slice.cup 0, Slice.cap 0] =
      ((a⁻¹ : Kˣ) : K) • word a x 2 [Slice.cup 0, Slice.cap 0] :=
    word_curl_R_top (u := [])
      (v := [Slice.cup 0, Slice.cap 0]) (i := 0) (c := 2) (by decide)
  rw [h1, h2, h3]

/-- On three strings, `Q` placed on the last two strings above `R` placed there is the identity. -/
theorem word_placeQ_placeR :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.cap 3, Slice.box 2 Label.R,
      Slice.cup 1] =
      word a x 3 [] := by
  have h1 : word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.cap 3,
      Slice.box 2 Label.R, Slice.cup 1] =
      word a x 3 [Slice.cap 3, Slice.cap 3, Slice.box 2 Label.Q, Slice.box 4 Label.R,
        Slice.cup 3, Slice.cup 1] :=
    word_eq_of_moves
      [Move.down 2, Move.down 1, Move.down 0, Move.down 3, Move.down 4]
      (by decide) (by decide)
  have h2 : word a x 3 [Slice.cap 3, Slice.cap 3, Slice.box 2 Label.Q, Slice.box 4 Label.R,
      Slice.cup 3, Slice.cup 1] =
      word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] :=
    word_bigon_Q_R (u := [Slice.cap 3])
      (v := [Slice.cup 1]) (i := 2) (c := 5) (by decide)
  have h3 : word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] =
      word a x 3 [] :=
    word_eq_of_moves
      [Move.del 0, Move.del 0]
      (by decide) (by decide)
  rw [h1, h2, h3]

/-- On three strings, `R` placed on the last two strings above `Q` placed there is the identity. -/
theorem word_placeR_placeQ :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1, Slice.cap 3, Slice.box 2 Label.Q,
      Slice.cup 1] =
      word a x 3 [] := by
  have h1 : word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1, Slice.cap 3,
      Slice.box 2 Label.Q, Slice.cup 1] =
      word a x 3 [Slice.cap 3, Slice.cap 3, Slice.box 2 Label.R, Slice.box 4 Label.Q,
        Slice.cup 3, Slice.cup 1] :=
    word_eq_of_moves
      [Move.down 2, Move.down 1, Move.down 0, Move.down 3, Move.down 4]
      (by decide) (by decide)
  have h2 : word a x 3 [Slice.cap 3, Slice.cap 3, Slice.box 2 Label.R, Slice.box 4 Label.Q,
      Slice.cup 3, Slice.cup 1] =
      word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] :=
    word_bigon_R_Q (u := [Slice.cap 3])
      (v := [Slice.cup 1]) (i := 2) (c := 5) (by decide)
  have h3 : word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] =
      word a x 3 [] :=
    word_eq_of_moves
      [Move.del 0, Move.del 0]
      (by decide) (by decide)
  rw [h1, h2, h3]

/-- On three strings, a cap on the right of a cup is the cup above the cap on the last two strings.
-/
theorem word_cap_cup_three :
    word a x 3 [Slice.cap 3, Slice.cup 1] =
      word a x 3 [Slice.cup 1, Slice.cap 1] := by
  have h1 : word a x 3 [Slice.cap 3, Slice.cup 1] =
      word a x 3 [Slice.cup 1, Slice.cap 1] :=
    word_eq_of_moves
      [Move.up 0]
      (by decide) (by decide)
  rw [h1]

/-- On three strings, the cup above the cap between a cap and a cup is the identity. -/
theorem word_zigzag_three :
    word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] =
      word a x 3 [] := by
  have h1 : word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] =
      word a x 3 [] :=
    word_eq_of_moves
      [Move.del 0, Move.del 0]
      (by decide) (by decide)
  rw [h1]

/-- On three strings, `Q` placed on the last two strings above the cup above the cap there untwists.
-/
theorem word_placeQ_cupCap :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 1, Slice.cap 1] := by
  have h1 : word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.cup 1, Slice.cap 1] =
      word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 3, Slice.cup 1, Slice.cap 1] :=
    word_eq_of_moves
      [Move.down 2]
      (by decide) (by decide)
  have h2 : word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 3, Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 1, Slice.cap 1] :=
    word_curl_Q_right (u := [])
      (v := [Slice.cup 1, Slice.cap 1]) (i := 2) (c := 3) (by decide)
  rw [h1, h2]

/-- On three strings, `Q` placed on the last two strings between two cups above caps on the first
two is `a` times the cup above the cap. -/
theorem word_cupCap_placeQ_cupCap :
    word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
      Slice.cup 0, Slice.cap 0] =
      (a : K) • word a x 3 [Slice.cup 0, Slice.cap 0] := by
  have h1 : word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
      Slice.cup 0, Slice.cap 0] =
      word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.cap 2, Slice.cap 3,
        Slice.box 4 Label.Q, Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cup 0, Slice.cap 0] :=
    word_Q_halfTurn (u := [Slice.cup 0, Slice.cap 0, Slice.cap 3])
      (v := [Slice.cup 1, Slice.cup 0, Slice.cap 0]) (i := 2) (c := 5) (by decide)
  have h2 : word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.cap 2, Slice.cap 3,
      Slice.box 4 Label.Q, Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cup 0, Slice.cap 0] =
      word a x 3 [Slice.cup 0, Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1, Slice.cap 0] :=
    word_eq_of_moves
      [Move.up 2, Move.up 3, Move.up 4, Move.up 5, Move.del 6, Move.up 5, Move.up 4, Move.up 3,
        Move.del 2, Move.up 4, Move.up 3, Move.del 2]
      (by decide) (by decide)
  have h3 : word a x 3 [Slice.cup 0, Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1, Slice.cap 0] =
      (a : K) • word a x 3 [Slice.cup 0, Slice.cap 0] :=
    word_curl_Q_top (u := [Slice.cup 0])
      (v := [Slice.cap 0]) (i := 0) (c := 1) (by decide)
  rw [h1, h2, h3]

/-- On three strings, `R` placed on the last two strings between two cups above caps on the first
two is `a⁻¹` times the cup above the cap. -/
theorem word_cupCap_placeR_cupCap :
    word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1,
      Slice.cup 0, Slice.cap 0] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 0, Slice.cap 0] := by
  have h1 : word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1,
      Slice.cup 0, Slice.cap 0] =
      word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.cap 2, Slice.cap 3,
        Slice.box 4 Label.R, Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cup 0, Slice.cap 0] :=
    word_R_halfTurn (u := [Slice.cup 0, Slice.cap 0, Slice.cap 3])
      (v := [Slice.cup 1, Slice.cup 0, Slice.cap 0]) (i := 2) (c := 5) (by decide)
  have h2 : word a x 3 [Slice.cup 0, Slice.cap 0, Slice.cap 3, Slice.cap 2, Slice.cap 3,
      Slice.box 4 Label.R, Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cup 0, Slice.cap 0] =
      word a x 3 [Slice.cup 0, Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1, Slice.cap 0] :=
    word_eq_of_moves
      [Move.up 2, Move.up 3, Move.up 4, Move.up 5, Move.del 6, Move.up 5, Move.up 4, Move.up 3,
        Move.del 2, Move.up 4, Move.up 3, Move.del 2]
      (by decide) (by decide)
  have h3 : word a x 3 [Slice.cup 0, Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1, Slice.cap 0] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 0, Slice.cap 0] :=
    word_curl_R_top (u := [Slice.cup 0])
      (v := [Slice.cap 0]) (i := 0) (c := 1) (by decide)
  rw [h1, h2, h3]

/-- On three strings, `R` on the first two strings between two cups above caps on the last two is
`a` times the cup above the cap. -/
theorem word_cupCap_R_cupCap :
    word a x 3 [Slice.cup 1, Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1, Slice.cap 1] =
      (a : K) • word a x 3 [Slice.cup 1, Slice.cap 1] := by
  have h1 : word a x 3 [Slice.cup 1, Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1, Slice.cap 1] =
      (a : K) • word a x 3 [Slice.cup 1, Slice.cap 1] :=
    word_curl_R_right (u := [Slice.cup 1])
      (v := [Slice.cap 1]) (i := 0) (c := 1) (by decide)
  rw [h1]

/-- On three strings, `Q` on the first two strings between two cups above caps on the last two is
`a⁻¹` times the cup above the cap. -/
theorem word_cupCap_Q_cupCap :
    word a x 3 [Slice.cup 1, Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 1, Slice.cap 1] := by
  have h1 : word a x 3 [Slice.cup 1, Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 1, Slice.cap 1] :=
    word_curl_Q_right (u := [Slice.cup 1])
      (v := [Slice.cap 1]) (i := 0) (c := 1) (by decide)
  rw [h1]

/-- On four strings, `R` on the last two strings between two cups above caps on the middle two is
`a` times the cup above the cap. -/
theorem word_cupCap_R_cupCap_four :
    word a x 4 [Slice.cup 1, Slice.cap 1, Slice.box 2 Label.R, Slice.cup 1, Slice.cap 1] =
      (a : K) • word a x 4 [Slice.cup 1, Slice.cap 1] := by
  have h1 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.box 2 Label.R, Slice.cup 1, Slice.cap 1] =
      word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.box 4 Label.R,
        Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cap 1] :=
    word_R_halfTurn (u := [Slice.cup 1, Slice.cap 1])
      (v := [Slice.cup 1, Slice.cap 1]) (i := 2) (c := 4) (by decide)
  have h2 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.box 4 Label.R,
      Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cap 1] =
      word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 3,
        Slice.cup 2, Slice.cap 1] :=
    word_eq_of_moves
      [Move.up 6, Move.up 5, Move.up 4, Move.up 3, Move.del 2, Move.up 1]
      (by decide) (by decide)
  have h3 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 3,
      Slice.cup 2, Slice.cap 1] =
      (a : K) • word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cup 2, Slice.cap 1] :=
    word_curl_R_right (u := [Slice.cup 1, Slice.cap 1])
      (v := [Slice.cup 2, Slice.cap 1]) (i := 2) (c := 4) (by decide)
  have h4 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cup 2, Slice.cap 1] =
      word a x 4 [Slice.cup 1, Slice.cap 1] :=
    word_eq_of_moves
      [Move.del 1]
      (by decide) (by decide)
  rw [h1, h2, h3, h4]

/-- On four strings, `Q` on the last two strings between two cups above caps on the middle two is
`a⁻¹` times the cup above the cap. -/
theorem word_cupCap_Q_cupCap_four :
    word a x 4 [Slice.cup 1, Slice.cap 1, Slice.box 2 Label.Q, Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 4 [Slice.cup 1, Slice.cap 1] := by
  have h1 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.box 2 Label.Q, Slice.cup 1, Slice.cap 1] =
      word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.box 4 Label.Q,
        Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cap 1] :=
    word_Q_halfTurn (u := [Slice.cup 1, Slice.cap 1])
      (v := [Slice.cup 1, Slice.cap 1]) (i := 2) (c := 4) (by decide)
  have h2 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.box 4 Label.Q,
      Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.cap 1] =
      word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 3,
        Slice.cup 2, Slice.cap 1] :=
    word_eq_of_moves
      [Move.up 6, Move.up 5, Move.up 4, Move.up 3, Move.del 2, Move.up 1]
      (by decide) (by decide)
  have h3 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 3,
      Slice.cup 2, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cup 2, Slice.cap 1] :=
    word_curl_Q_right (u := [Slice.cup 1, Slice.cap 1])
      (v := [Slice.cup 2, Slice.cap 1]) (i := 2) (c := 4) (by decide)
  have h4 : word a x 4 [Slice.cup 1, Slice.cap 1, Slice.cup 2, Slice.cap 1] =
      word a x 4 [Slice.cup 1, Slice.cap 1] :=
    word_eq_of_moves
      [Move.del 1]
      (by decide) (by decide)
  rw [h1, h2, h3, h4]

/-- On four strings, `Q` placed on the middle two strings between two cups above caps on the last
two is `a` times the cup above the cap. -/
theorem word_cupCap_placeQ_cupCap_four :
    word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
      Slice.cup 2, Slice.cap 2] =
      (a : K) • word a x 4 [Slice.cup 2, Slice.cap 2] := by
  have h1 : word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
      Slice.cup 2, Slice.cap 2] =
      word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 2, Slice.box 2 Label.Q, Slice.cup 3,
        Slice.cup 1, Slice.cap 2] :=
    word_eq_of_moves
      [Move.down 4, Move.down 3, Move.del 2, Move.insR 3 3, Move.down 2, Move.down 1]
      (by decide) (by decide)
  have h2 : word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 2, Slice.box 2 Label.Q, Slice.cup 3,
      Slice.cup 1, Slice.cap 2] =
      (a : K) • word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cup 1, Slice.cap 2] :=
    word_curl_Q_top (u := [Slice.cup 2, Slice.cap 2])
      (v := [Slice.cup 1, Slice.cap 2]) (i := 2) (c := 4) (by decide)
  have h3 : word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cup 1, Slice.cap 2] =
      word a x 4 [Slice.cup 2, Slice.cap 2] :=
    word_eq_of_moves
      [Move.del 1]
      (by decide) (by decide)
  rw [h1, h2, h3]

/-- On four strings, `R` placed on the middle two strings between two cups above caps on the last
two is `a⁻¹` times the cup above the cap. -/
theorem word_cupCap_placeR_cupCap_four :
    word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1,
      Slice.cup 2, Slice.cap 2] =
      ((a⁻¹ : Kˣ) : K) • word a x 4 [Slice.cup 2, Slice.cap 2] := by
  have h1 : word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1,
      Slice.cup 2, Slice.cap 2] =
      word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 2, Slice.box 2 Label.R, Slice.cup 3,
        Slice.cup 1, Slice.cap 2] :=
    word_eq_of_moves
      [Move.down 4, Move.down 3, Move.del 2, Move.insR 3 3, Move.down 2, Move.down 1]
      (by decide) (by decide)
  have h2 : word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cap 2, Slice.box 2 Label.R, Slice.cup 3,
      Slice.cup 1, Slice.cap 2] =
      ((a⁻¹ : Kˣ) : K) • word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cup 1, Slice.cap 2] :=
    word_curl_R_top (u := [Slice.cup 2, Slice.cap 2])
      (v := [Slice.cup 1, Slice.cap 2]) (i := 2) (c := 4) (by decide)
  have h3 : word a x 4 [Slice.cup 2, Slice.cap 2, Slice.cup 1, Slice.cap 2] =
      word a x 4 [Slice.cup 2, Slice.cap 2] :=
    word_eq_of_moves
      [Move.del 1]
      (by decide) (by decide)
  rw [h1, h2, h3]

/-- On four strings, `R` placed on the middle two strings above `Q` placed there is the identity. -/
theorem word_placeR_placeQ_four :
    word a x 4 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1, Slice.cap 3, Slice.box 2 Label.Q,
      Slice.cup 1] =
      word a x 4 [] := by
  have h1 : word a x 4 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1, Slice.cap 3,
      Slice.box 2 Label.Q, Slice.cup 1] =
      word a x 4 [Slice.cap 3, Slice.cap 3, Slice.box 2 Label.R, Slice.box 4 Label.Q,
        Slice.cup 3, Slice.cup 1] :=
    word_eq_of_moves
      [Move.down 2, Move.down 1, Move.down 0, Move.down 3, Move.down 4]
      (by decide) (by decide)
  have h2 : word a x 4 [Slice.cap 3, Slice.cap 3, Slice.box 2 Label.R, Slice.box 4 Label.Q,
      Slice.cup 3, Slice.cup 1] =
      word a x 4 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] :=
    word_bigon_R_Q (u := [Slice.cap 3])
      (v := [Slice.cup 1]) (i := 2) (c := 6) (by decide)
  have h3 : word a x 4 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1] =
      word a x 4 [] :=
    word_eq_of_moves
      [Move.del 0, Move.del 0]
      (by decide) (by decide)
  rw [h1, h2, h3]

/-- On four strings, the first side of relation (iv), turned so that its first string comes from
below, is `Q` on the last two strings above `Q` placed on the middle two above `R` on the last two.
-/
theorem word_turn_triangle_left :
    word a x 4 [Slice.cap 1, Slice.box 2 Label.Q, Slice.cap 5, Slice.box 4 Label.Q, Slice.cup 3,
      Slice.box 2 Label.R, Slice.cup 4] =
      word a x 4 [Slice.box 2 Label.Q, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
        Slice.box 2 Label.R] := by
  have h1 : word a x 4 [Slice.cap 1, Slice.box 2 Label.Q, Slice.cap 5, Slice.box 4 Label.Q,
      Slice.cup 3, Slice.box 2 Label.R, Slice.cup 4] =
      word a x 4 [Slice.box 2 Label.Q, Slice.cap 3, Slice.cap 2, Slice.cap 3,
        Slice.box 4 Label.Q, Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.box 2 Label.R] :=
    word_eq_of_moves
      [Move.down 5, Move.down 4, Move.down 3, Move.del 2, Move.down 1, Move.down 0,
        Move.insR 1 1, Move.down 2, Move.down 3, Move.down 4, Move.insR 5 4, Move.down 4,
        Move.down 3, Move.down 2, Move.down 1]
      (by decide) (by decide)
  have h2 : word a x 4 [Slice.box 2 Label.Q, Slice.cap 3, Slice.cap 2, Slice.cap 3,
      Slice.box 4 Label.Q, Slice.cup 5, Slice.cup 4, Slice.cup 1, Slice.box 2 Label.R] =
      word a x 4 [Slice.box 2 Label.Q, Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1,
        Slice.box 2 Label.R] :=
    (word_Q_halfTurn (u := [Slice.box 2 Label.Q, Slice.cap 3])
      (v := [Slice.cup 1, Slice.box 2 Label.R]) (i := 2) (c := 6) (by decide)).symm
  rw [h1, h2]

/-- On four strings, the second side of relation (iv), turned so that its first string comes from
below, is `Q` placed on the middle two strings above `R` on the last two above `R` placed on the
middle two. -/
theorem word_turn_triangle_right :
    word a x 4 [Slice.cap 1, Slice.cap 5, Slice.box 4 Label.Q, Slice.cup 3, Slice.box 2 Label.R,
      Slice.cap 5, Slice.box 4 Label.R, Slice.cup 3, Slice.cup 4] =
      word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.box 2 Label.R,
        Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] := by
  have h1 : word a x 4 [Slice.cap 1, Slice.cap 5, Slice.box 4 Label.Q, Slice.cup 3,
      Slice.box 2 Label.R, Slice.cap 5, Slice.box 4 Label.R, Slice.cup 3, Slice.cup 4] =
      word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.box 2 Label.R,
        Slice.cap 3, Slice.cap 2, Slice.cap 3, Slice.box 4 Label.R, Slice.cup 5, Slice.cup 4,
        Slice.cup 1] :=
    word_eq_of_moves
      [Move.down 0, Move.down 1, Move.down 2, Move.down 7, Move.down 6, Move.del 5, Move.down 4,
        Move.down 3, Move.insR 4 1, Move.down 5, Move.down 6, Move.down 7, Move.insR 8 4,
        Move.down 7, Move.down 6, Move.down 5, Move.down 4]
      (by decide) (by decide)
  have h2 : word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.box 2 Label.R,
      Slice.cap 3, Slice.cap 2, Slice.cap 3, Slice.box 4 Label.R, Slice.cup 5, Slice.cup 4,
      Slice.cup 1] =
      word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.box 2 Label.R,
        Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] :=
    (word_R_halfTurn (u := [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1, Slice.box 2 Label.R,
      Slice.cap 3])
      (v := [Slice.cup 1]) (i := 2) (c := 6) (by decide)).symm
  rw [h1, h2]

/-! ### Products on two strings -/

/-- On two strings `R` times `Q` is the unit. -/
theorem R_mul_Q_two :
    word a x 2 [Slice.box 0 Label.R] * word a x 2 [Slice.box 0 Label.Q] = 1 := by
  rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 2]
  exact word_R_Q (u := []) (v := []) (i := 0) (c := 2) (by decide)

/-- On two strings `Q` times `R` is the unit. -/
theorem Q_mul_R_two :
    word a x 2 [Slice.box 0 Label.Q] * word a x 2 [Slice.box 0 Label.R] = 1 := by
  rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 2]
  exact word_Q_R (u := []) (v := []) (i := 0) (c := 2) (by decide)

/-- On two strings `R + Q` is `x` times the sum of the unit and the cup above the cap. -/
theorem R_add_Q_two :
    word a x 2 [Slice.box 0 Label.R] + word a x 2 [Slice.box 0 Label.Q] =
      (x : K) • (1 + word a x 2 [Slice.cup 0, Slice.cap 0]) := by
  rw [← word_nil (a := a) (x := x) 2]
  exact word_skein (u := []) (v := []) (i := 0) (c := 2) (by decide)

/-- On two strings `R` times the cup above the cap is `a⁻¹` times the cup above the cap. -/
theorem R_mul_cupCap_two :
    word a x 2 [Slice.box 0 Label.R] * word a x 2 [Slice.cup 0, Slice.cap 0] =
      ((a⁻¹ : Kˣ) : K) • word a x 2 [Slice.cup 0, Slice.cap 0] := by
  rw [← word_append (by decide) (by decide)]
  exact word_R_cupCap

/-! ### Products on three strings -/

/-- On three strings the crossing on the last two strings times its inverse is the unit. -/
theorem placeQ_mul_placeR_three :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
      word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] = 1 := by
  rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 3]
  exact word_placeQ_placeR

/-- On three strings the inverse of the crossing on the last two strings times the crossing is
the unit. -/
theorem placeR_mul_placeQ_three :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] *
      word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] = 1 := by
  rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 3]
  exact word_placeR_placeQ

/-- On three strings the crossing on the last two strings plus its inverse is `x` times the sum
of the unit and the cup above the cap. -/
theorem placeQ_add_placeR_three :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] +
        word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] =
      (x : K) • (1 + word a x 3 [Slice.cup 1, Slice.cap 1]) := by
  have h : word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] +
      word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] =
      (x : K) • (word a x 3 [Slice.cap 3, Slice.cup 1] +
        word a x 3 [Slice.cap 3, Slice.cup 2, Slice.cap 2, Slice.cup 1]) :=
    word_skein (u := [Slice.cap 3]) (v := [Slice.cup 1]) (i := 2) (c := 5) (by decide)
  rw [add_comm, h, word_cap_cup_three, word_zigzag_three, word_nil, add_comm]

/-- On three strings the crossing on the last two strings times the cup above the cap there is
`a⁻¹` times the cup above the cap. -/
theorem placeQ_mul_cupCap_three :
    word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 3 [Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 1, Slice.cap 1] := by
  rw [← word_append (by decide) (by decide)]
  exact word_placeQ_cupCap

/-- On three strings the crossings on the first two and on the last two strings satisfy the
braid relation. -/
theorem braid_three :
    word a x 3 [Slice.box 0 Label.R] * word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 3 [Slice.box 0 Label.R] =
      word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 3 [Slice.box 0 Label.R] *
          word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] := by
  have hgh : word a x 3 [Slice.box 0 Label.R] * word a x 3 [Slice.box 0 Label.Q] = 1 := by
    rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 3]
    exact word_R_Q (u := []) (v := []) (i := 0) (c := 3) (by decide)
  have htri : word a x 3 [Slice.box 0 Label.Q] *
      word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 3 [Slice.box 0 Label.R] =
      word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 3 [Slice.box 0 Label.R] *
          word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] := by
    rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide),
      ← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
    exact word_triangle (u := []) (v := []) (i := 0) (c := 3) (by decide)
  calc word a x 3 [Slice.box 0 Label.R] *
        word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          word a x 3 [Slice.box 0 Label.R]
      = word a x 3 [Slice.box 0 Label.R] *
          (word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
            word a x 3 [Slice.box 0 Label.R] *
              word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1]) *
          word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] := by
        simp only [mul_assoc, placeR_mul_placeQ_three, mul_one]
    _ = word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          word a x 3 [Slice.box 0 Label.R] *
            word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] := by
        rw [← htri]
        simp only [← mul_assoc, hgh, one_mul]

/-- On three strings the crossing on the last two strings between two cups above caps on the
first two is `a` times the cup above the cap. -/
theorem cupCap_mul_placeQ_mul_cupCap_three :
    word a x 3 [Slice.cup 0, Slice.cap 0] *
        word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          word a x 3 [Slice.cup 0, Slice.cap 0] =
      (a : K) • word a x 3 [Slice.cup 0, Slice.cap 0] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_placeQ_cupCap

/-- On three strings the inverse of the crossing on the last two strings between two cups above
caps on the first two is `a⁻¹` times the cup above the cap. -/
theorem cupCap_mul_placeR_mul_cupCap_three :
    word a x 3 [Slice.cup 0, Slice.cap 0] *
        word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] *
          word a x 3 [Slice.cup 0, Slice.cap 0] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 0, Slice.cap 0] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_placeR_cupCap

/-- On three strings the crossing on the first two strings between two cups above caps on the
last two is `a` times the cup above the cap. -/
theorem cupCap_mul_R_mul_cupCap_three :
    word a x 3 [Slice.cup 1, Slice.cap 1] * word a x 3 [Slice.box 0 Label.R] *
        word a x 3 [Slice.cup 1, Slice.cap 1] =
      (a : K) • word a x 3 [Slice.cup 1, Slice.cap 1] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_R_cupCap

/-- On three strings the inverse of the crossing on the first two strings between two cups above
caps on the last two is `a⁻¹` times the cup above the cap. -/
theorem cupCap_mul_Q_mul_cupCap_three :
    word a x 3 [Slice.cup 1, Slice.cap 1] * word a x 3 [Slice.box 0 Label.Q] *
        word a x 3 [Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 3 [Slice.cup 1, Slice.cap 1] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_Q_cupCap

/-! ### Products on four strings -/

/-- On four strings the crossings on the middle two and on the last two strings satisfy the
braid relation. -/
theorem braid_four :
    word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] * word a x 4 [Slice.box 2 Label.R] *
        word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] =
      word a x 4 [Slice.box 2 Label.R] *
        word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          word a x 4 [Slice.box 2 Label.R] := by
  have hgh : word a x 4 [Slice.box 2 Label.R] * word a x 4 [Slice.box 2 Label.Q] = 1 := by
    rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 4]
    exact word_R_Q (u := []) (v := []) (i := 2) (c := 4) (by decide)
  have hhg : word a x 4 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] *
      word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] = 1 := by
    rw [← word_append (by decide) (by decide), ← word_nil (a := a) (x := x) 4]
    exact word_placeR_placeQ_four
  have htri : word a x 4 [Slice.box 2 Label.Q] *
      word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 4 [Slice.box 2 Label.R] =
      word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 4 [Slice.box 2 Label.R] *
          word a x 4 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] := by
    rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide),
      ← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
    have h : word a x 4 [Slice.cap 1, Slice.box 2 Label.Q, Slice.cap 5, Slice.box 4 Label.Q,
        Slice.cup 3, Slice.box 2 Label.R, Slice.cup 4] =
        word a x 4 [Slice.cap 1, Slice.cap 5, Slice.box 4 Label.Q, Slice.cup 3,
          Slice.box 2 Label.R, Slice.cap 5, Slice.box 4 Label.R, Slice.cup 3, Slice.cup 4] :=
      word_triangle (u := [Slice.cap 1]) (v := [Slice.cup 4]) (i := 2) (c := 6) (by decide)
    rw [word_turn_triangle_left, word_turn_triangle_right] at h
    exact h
  calc word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
        word a x 4 [Slice.box 2 Label.R] *
          word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1]
      = word a x 4 [Slice.box 2 Label.R] *
          (word a x 4 [Slice.box 2 Label.Q] *
            word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
              word a x 4 [Slice.box 2 Label.R]) *
          word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] := by
        simp only [← mul_assoc, hgh, one_mul]
    _ = word a x 4 [Slice.box 2 Label.R] *
          word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
            word a x 4 [Slice.box 2 Label.R] := by
        rw [htri]
        simp only [mul_assoc, hhg, mul_one]

/-- On four strings the crossing on the last two strings between two cups above caps on the
middle two is `a` times the cup above the cap. -/
theorem cupCap_mul_R_mul_cupCap_four :
    word a x 4 [Slice.cup 1, Slice.cap 1] * word a x 4 [Slice.box 2 Label.R] *
        word a x 4 [Slice.cup 1, Slice.cap 1] =
      (a : K) • word a x 4 [Slice.cup 1, Slice.cap 1] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_R_cupCap_four

/-- On four strings the inverse of the crossing on the last two strings between two cups above
caps on the middle two is `a⁻¹` times the cup above the cap. -/
theorem cupCap_mul_Q_mul_cupCap_four :
    word a x 4 [Slice.cup 1, Slice.cap 1] * word a x 4 [Slice.box 2 Label.Q] *
        word a x 4 [Slice.cup 1, Slice.cap 1] =
      ((a⁻¹ : Kˣ) : K) • word a x 4 [Slice.cup 1, Slice.cap 1] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_Q_cupCap_four

/-- On four strings the crossing on the middle two strings between two cups above caps on the
last two is `a` times the cup above the cap. -/
theorem cupCap_mul_placeQ_mul_cupCap_four :
    word a x 4 [Slice.cup 2, Slice.cap 2] *
        word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1] *
          word a x 4 [Slice.cup 2, Slice.cap 2] =
      (a : K) • word a x 4 [Slice.cup 2, Slice.cap 2] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_placeQ_cupCap_four

/-- On four strings the inverse of the crossing on the middle two strings between two cups above
caps on the last two is `a⁻¹` times the cup above the cap. -/
theorem cupCap_mul_placeR_mul_cupCap_four :
    word a x 4 [Slice.cup 2, Slice.cap 2] *
        word a x 4 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1] *
          word a x 4 [Slice.cup 2, Slice.cap 2] =
      ((a⁻¹ : Kˣ) : K) • word a x 4 [Slice.cup 2, Slice.cap 2] := by
  rw [← word_append (by decide) (by decide), ← word_append (by decide) (by decide)]
  exact word_cupCap_placeR_cupCap_four

end BMW

end PlanarAlgebraB
