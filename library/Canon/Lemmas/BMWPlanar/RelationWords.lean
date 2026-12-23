/-
The relations of the planar algebra BMW inside lists of slices.
-/
import Canon.Lemmas.BMWPlanar.Programs
import Canon.Lemmas.BMWPlanar.Relations
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Mathlib.Tactic.Abel
import Canon.Lemmas.PlanarAlgebra.Moves

/-!
# The relations of BMW inside lists of slices

The planar algebra whose algebras are those of Birman, Murakami and Wenzl is presented by the
relations (i) to (v) of `PlanarAlgebraB.BMW.relations` together with the value
`δ = (a + a⁻¹) / x - 1` of a closed string (`PlanarAlgebraB.BMW.relationsWithLoop`).  This file
states each relation for classes of lists of slices: the pattern of the relation may be replaced
wherever it occurs in a list, at a place with an unshaded region on its left.

Relation (iii) joins the two right end points or the two lower end points of a box.  By the half
turn of relation (i) the box with its two upper end points joined is the box with its two lower
end points joined (`PlanarAlgebraB.BMW.ofWord_curl_top_eq_bottom`), so relation (iii) holds in
that form as well.
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- The class of a list of slices in the `n`-th algebra of the planar algebra given by the
relations of BMW and the value of a closed string; zero if the list is not an `n`-tangle. -/
noncomputable abbrev word (n : ℕ) (w : List (Slice Label)) :
    Presented K (relationsWithLoop a x) n :=
  Presented.ofWord K (relationsWithLoop a x) n w

/-- The lists `u` and `v` with a place for a tangle with `j` end points on each edge, `i`
strings on its left, make an annular tangle with `k` end points on the outer edges; `c` is the
number of strings at the height of the place. -/
def IsContext (k : ℕ) (u : List (Slice Label)) (c i j : ℕ) (v : List (Slice Label)) : Prop :=
  Valid false k u c ∧ i + j ≤ c ∧ shade false i = false ∧ Valid false c v k

/-- Whether two lists of slices and a place make an annular tangle is decided by evaluation. -/
instance IsContext.decidable (k : ℕ) (u : List (Slice Label)) (c i j : ℕ)
    (v : List (Slice Label)) : Decidable (IsContext k u c i j v) := by
  unfold IsContext
  infer_instance

variable {a x}

section Presented

variable {y : K} {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}

/-- A relation of BMW, as an identity between classes of lists of slices in a planar algebra
whose relations contain those of BMW. -/
theorem sum_ofWord_of_mem (hS : relations a y ⊆ S) {j : ℕ} {l : List (K × List (Slice Label))}
    (hp : (j, l) ∈ relationList a y) (hl : ∀ cw ∈ l, Valid false j cw.2 j) :
    (l.map fun cw => cw.1 • Presented.ofWord K S j cw.2).sum = 0 := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := Label) j
  have h0 : Presented.mk K S j (combination j l) = 0 := by
    have h := mk_act_relation_eq_zero (S := S) (hS ⟨(j, l), hp, rfl⟩) A
    rw [show A.act = id from funext hA] at h
    rw [← h]
    exact congrArg _ (congrArg MonoidAlgebra.ofCoeff Finsupp.mapDomain_id.symm)
  rw [← h0, combination, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun cw hcw => ?_)
  rw [Function.comp_apply, dif_pos (hl cw hcw), mk_single_eq_smul_mk_of]
  exact congrArg _ (Presented.ofWord_of_valid (hl cw hcw))

/-- An identity between classes of lists of slices holds in every context, in every presented
planar algebra. -/
theorem sum_ofWord_ctx {j : ℕ} {l : List (K × List (Slice Label))}
    (hl : ∀ cw ∈ l, Valid false j cw.2 j)
    (h : (l.map fun cw => cw.1 • Presented.ofWord K S j cw.2).sum = 0)
    {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i j v) :
    (l.map fun cw =>
      cw.1 • Presented.ofWord K S k (u ++ cw.2.map (Slice.shift i) ++ v)).sum = 0 := by
  obtain ⟨F, hF⟩ := Presented.exists_context_shift (K := K) (R := S)
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have h' := congrArg F h
  rw [map_zero, map_list_sum, List.map_map] at h'
  rw [← h']
  refine congrArg List.sum (List.map_congr_left fun cw hcw => ?_)
  rw [Function.comp_apply, map_smul, hF _ (hl cw hcw)]

/-- **The half turn of relation (i) inside relation (iii).**  A box with its two upper end
points joined is the box with its two lower end points joined: on one string, the half turn of
the box that has its lower end points joined is, after three height exchanges and a zigzag on
each side, the box that has its upper end points joined. -/
theorem ofWord_curl_top_eq_bottom (hS : relations a y ⊆ S) (l : Label 2) {k c i : ℕ}
    {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    Presented.ofWord K S k (u ++ [Slice.cap i, Slice.box i l, Slice.cup (i + 1)] ++ v) =
      Presented.ofWord K S k (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup i] ++ v) := by
  have h1 : Presented.ofWord K S 1 [Slice.cap 0, Slice.box 0 l, Slice.cup 1] =
      Presented.ofWord K S 1 [Slice.cap 1, Slice.box 0 l, Slice.cup 0] := by
    have hv : ∀ cw ∈ [((1 : K), [Slice.box 0 l]), (-1, halfTurn l)], Valid false 2 cw.2 2 := by
      cases l <;> simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot,
        shade, halfTurn]
    have hp : (2, [((1 : K), [Slice.box 0 l]), (-1, halfTurn l)]) ∈ relationList a y := by
      cases l <;> simp [relationList]
    have h := sum_ofWord_ctx (S := S) hv (sum_ofWord_of_mem hS hp hv)
      (k := 1) (c := 3) (i := 0) (u := [Slice.cap 1]) (v := [Slice.cup 0]) (by decide)
    have hm : Presented.ofWord K S 1 [Slice.cap 1, Slice.cap 0, Slice.cap 1, Slice.box 2 l,
        Slice.cup 3, Slice.cup 2, Slice.cup 0] =
        Presented.ofWord K S 1 [Slice.cap 0, Slice.box 0 l, Slice.cup 1] := by
      cases l <;> exact Presented.ofWord_eq_of_runMoves [Move.up 5, Move.up 4, Move.up 3,
        Move.del 2, Move.up 0, Move.up 1, Move.up 2, Move.del 3] (by decide) (by decide)
    rw [← hm]
    symm
    simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, add_neg_eq_zero] using h
  have hv : ∀ cw ∈ [((1 : K), [Slice.cap 0, Slice.box 0 l, Slice.cup 1]),
      (-1, [Slice.cap 1, Slice.box 0 l, Slice.cup 0])], Valid false 1 cw.2 1 := by
    cases l <;> simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot,
      shade]
  have h := sum_ofWord_ctx (S := S) hv (by simp [h1]) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, add_neg_eq_zero] using h

end Presented

/-- An identity between classes of lists of slices holds in every context. -/
theorem sum_word_ctx {j : ℕ} {l : List (K × List (Slice Label))}
    (hl : ∀ cw ∈ l, Valid false j cw.2 j)
    (h : (l.map fun cw => cw.1 • word a x j cw.2).sum = 0)
    {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i j v) :
    (l.map fun cw => cw.1 • word a x k (u ++ cw.2.map (Slice.shift i) ++ v)).sum = 0 :=
  sum_ofWord_ctx hl h hc

/-- A relation of BMW, as an identity between classes of lists of slices. -/
theorem sum_word_of_mem {j : ℕ} {l : List (K × List (Slice Label))}
    (hp : (j, l) ∈ relationList a x) (hl : ∀ cw ∈ l, Valid false j cw.2 j) :
    (l.map fun cw => cw.1 • word a x j cw.2).sum = 0 :=
  sum_ofWord_of_mem (Set.subset_insert _ _) hp hl

/-- Relation (i): `R` is unchanged by a half turn. -/
theorem word_R_halfTurn {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.box i Label.R] ++ v) =
      word a x k (u ++ [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) Label.R,
        Slice.cup (i + 3),
        Slice.cup (i + 2)] ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.box 0 Label.R]), (-1, halfTurn Label.R)])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      halfTurn])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      halfTurn])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (i): `Q` is unchanged by a half turn. -/
theorem word_Q_halfTurn {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.box i Label.Q] ++ v) =
      word a x k (u ++ [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) Label.Q,
        Slice.cup (i + 3),
        Slice.cup (i + 2)] ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.box 0 Label.Q]), (-1, halfTurn Label.Q)])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      halfTurn])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      halfTurn])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (i): `R` above `Q` is the pair of straight strings. -/
theorem word_R_Q {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.box i Label.R, Slice.box i Label.Q] ++ v) = word a x k (u ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.box 0 Label.R, Slice.box 0 Label.Q]), (-1, [])])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot, shade])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot, shade])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (i): `Q` above `R` is the pair of straight strings. -/
theorem word_Q_R {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.box i Label.Q, Slice.box i Label.R] ++ v) = word a x k (u ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.box 0 Label.Q, Slice.box 0 Label.R]), (-1, [])])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot, shade])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot, shade])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (ii): `R` beside `Q`, joined above and below, is the cup above the cap. -/
theorem word_bigon_R_Q {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.cap (i + 1), Slice.box i Label.R, Slice.box (i + 2) Label.Q,
        Slice.cup (i + 1)] ++ v) = word a x k (u ++ [Slice.cup i, Slice.cap i] ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.box 2 Label.Q, Slice.cup 1]), (-1, cupCap)])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (ii): `Q` beside `R`, joined above and below, is the cup above the cap. -/
theorem word_bigon_Q_R {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.cap (i + 1), Slice.box i Label.Q, Slice.box (i + 2) Label.R,
        Slice.cup (i + 1)] ++ v) = word a x k (u ++ [Slice.cup i, Slice.cap i] ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.box 2 Label.R, Slice.cup 1]), (-1, cupCap)])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (iii): `R` with its two right end points joined is `a` times a string. -/
theorem word_curl_R_right {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    word a x k (u ++ [Slice.cap (i + 1), Slice.box i Label.R, Slice.cup (i + 1)] ++ v) =
      (a : K) • word a x k (u ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1]), (-(a : K), [])])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (iii): `Q` with its two lower end points joined is `a` times a string. -/
theorem word_curl_Q_bottom {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    word a x k (u ++ [Slice.cap (i + 1), Slice.box i Label.Q, Slice.cup i] ++ v) =
      (a : K) • word a x k (u ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 0]), (-(a : K), [])])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (iii) and the half turn of relation (i): `Q` with its two upper end points joined
is `a` times a string. -/
theorem word_curl_Q_top {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    word a x k (u ++ [Slice.cap i, Slice.box i Label.Q, Slice.cup (i + 1)] ++ v) =
      (a : K) • word a x k (u ++ v) :=
  (ofWord_curl_top_eq_bottom (Set.subset_insert _ _) Label.Q hc).trans (word_curl_Q_bottom hc)

/-- Relation (iii): `Q` with its two right end points joined is `a⁻¹` times a string. -/
theorem word_curl_Q_right {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    word a x k (u ++ [Slice.cap (i + 1), Slice.box i Label.Q, Slice.cup (i + 1)] ++ v) =
      ((a⁻¹ : Kˣ) : K) • word a x k (u ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1]), (-((a⁻¹ : Kˣ) : K), [])])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (iii): `R` with its two lower end points joined is `a⁻¹` times a string. -/
theorem word_curl_R_bottom {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    word a x k (u ++ [Slice.cap (i + 1), Slice.box i Label.R, Slice.cup i] ++ v) =
      ((a⁻¹ : Kˣ) : K) • word a x k (u ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 0]), (-((a⁻¹ : Kˣ) : K), [])])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (iii) and the half turn of relation (i): `R` with its two upper end points joined
is `a⁻¹` times a string. -/
theorem word_curl_R_top {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 1 v) :
    word a x k (u ++ [Slice.cap i, Slice.box i Label.R, Slice.cup (i + 1)] ++ v) =
      ((a⁻¹ : Kˣ) : K) • word a x k (u ++ v) :=
  (ofWord_curl_top_eq_bottom (Set.subset_insert _ _) Label.R hc).trans (word_curl_R_bottom hc)

/-- Relation (iv), the move of a string across a crossing. -/
theorem word_triangle {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 3 v) :
    word a x k (u ++ [Slice.box i Label.Q, Slice.cap (i + 3), Slice.box (i + 2) Label.Q,
        Slice.cup (i + 1), Slice.box i Label.R] ++ v) =
      word a x k (u ++ [Slice.cap (i + 3), Slice.box (i + 2) Label.Q, Slice.cup (i + 1),
        Slice.box i Label.R, Slice.cap (i + 3), Slice.box (i + 2) Label.R,
          Slice.cup (i + 1)] ++ v) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, Slice.box 0 Label.Q :: (placeWord Label.Q 1 ++ [Slice.box 0 Label.R])),
      (-1, placeWord Label.Q 1 ++ Slice.box 0 Label.R :: placeWord Label.R 1)])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      placeWord])
    (sum_word_of_mem (by simp [relationList])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      placeWord])) hc
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, halfTurn, cupCap, placeWord,
    add_neg_eq_zero] using h

/-- Relation (v): `R + Q` is `x` times the sum of the pair of straight strings and the cup above
the cap. -/
theorem word_skein {k c i : ℕ} {u v : List (Slice Label)} (hc : IsContext k u c i 2 v) :
    word a x k (u ++ [Slice.box i Label.R] ++ v) + word a x k (u ++ [Slice.box i Label.Q] ++ v) =
      (x : K) • (word a x k (u ++ v) + word a x k (u ++ [Slice.cup i, Slice.cap i] ++ v)) := by
  have h := sum_word_ctx (a := a) (x := x)
    (l := [(1, [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]), (-(x : K), []),
      (-(x : K), cupCap)])
    (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap])
    (sum_word_of_mem (by simp [relationList])
      (by simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
        cupCap])) hc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul,
    add_zero, List.append_nil, cupCap, Slice.shift, Slice.box, Slice.cap, Slice.cup] at h
  rw [smul_add, ← sub_eq_zero, ← h]
  simp only [Slice.box, Slice.cap, Slice.cup]
  abel

/-- The class of the closed string is `δ` times the class of the empty tangle. -/
theorem word_loop_zero : word a x 0 [Slice.cap 0, Slice.cup 0] =
    BMWAlgebraB.delta a x • word a x 0 [] := by
  have hmem : (⟨0, MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap K _ (BMWAlgebraB.delta a x)⟩ :
        Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ relationsWithLoop a x :=
    Set.mem_insert _ _
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := Label) 0
  have h0 : Presented.mk K (relationsWithLoop a x) 0
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap K _ (BMWAlgebraB.delta a x)) = 0 := by
    have h := mk_act_relation_eq_zero hmem A
    rw [show A.act = id from funext hA] at h
    rw [← h]
    exact congrArg _ (congrArg MonoidAlgebra.ofCoeff Finsupp.mapDomain_id.symm)
  have hv : Valid (L := Label) false 0 [Slice.cap 0, Slice.cup 0] 0 := by decide
  rw [map_sub, sub_eq_zero, AlgHom.commutes] at h0
  unfold word
  rw [Presented.ofWord_of_valid hv, Presented.ofWord_nil, Algebra.smul_def, mul_one, ← h0]
  rfl

/-- Classes of lists of slices joined by a list of isotopy moves are equal. -/
theorem word_eq_of_moves {k : ℕ} (ms : List Move) {w w' : List (Slice Label)}
    (hw : Valid false k w k) (h : runMoves false k k ms w = some w') :
    word a x k w = word a x k w' :=
  Presented.ofWord_eq_of_runMoves ms hw h

end BMW

end PlanarAlgebraB
