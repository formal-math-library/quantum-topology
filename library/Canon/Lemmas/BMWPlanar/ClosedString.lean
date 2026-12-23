/-
The relations of the planar algebra BMW give the value of a closed string beside a string.
-/
import Canon.Lemmas.BMWPlanar.RelationWords

/-!
# The value of a closed string beside a string

In every planar algebra presented by a set of relations that contains the relations (i) to (v)
of BMW, a closed string on the left of a string is `(a + a⁻¹) / x - 1` times the string
(`PlanarAlgebraB.BMW.ofWord_cap_cup`): relation (iii) puts a box above a cap, relation (v) then
gives the square of the cup above the cap, and closing the last string turns that square into
the closed string beside a string.  It follows that the inclusion of the closed networks into
the algebra on one string takes the closed string to that multiple of the unit
(`PlanarAlgebraB.BMW.incl_mk_closeRight_one`).
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] {a x : Kˣ}
  {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}

/-- Relation (iii) below the cup above the cap: a box above the cap is a multiple of the cap,
by the value of the box with its two lower end points joined and the half turn of
relation (i). -/
theorem ofWord_cupCap_box (hS : relations a x ⊆ S) {l : Label 2} {c : K}
    (hp : (1, [(1, [Slice.cap 1, Slice.box 0 l, Slice.cup 0]), (-c, [])]) ∈ relationList a x) :
    Presented.ofWord K S 2 [Slice.cup 0, Slice.cap 0, Slice.box 0 l] =
      c • Presented.ofWord K S 2 [Slice.cup 0, Slice.cap 0] := by
  have hv : ∀ cw ∈ [((1 : K), [Slice.cap 1, Slice.box 0 l, Slice.cup 0]), (-c, [])],
      Valid false 1 cw.2 1 := by
    cases l <;> simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot,
      shade]
  have hc : IsContext 2 [Slice.cup 0, Slice.cap 0] 2 0 1 ([] : List (Slice Label)) := by decide
  have h := sum_ofWord_ctx (S := S) hv (sum_ofWord_of_mem hS hp hv) hc
  have h1 : Presented.ofWord K S 2
      [Slice.cup 0, Slice.cap 0, Slice.cap 0, Slice.box 0 l, Slice.cup 1] =
      Presented.ofWord K S 2 [Slice.cup 0, Slice.cap 0, Slice.box 0 l] := by
    cases l <;> exact Presented.ofWord_eq_of_runMoves [Move.up 1, Move.up 2, Move.del 3]
      (by decide) (by decide)
  have h2 := ofWord_curl_top_eq_bottom (S := S) hS l hc
  rw [← h1]
  refine Eq.trans (by simpa using h2) ?_
  simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, add_neg_eq_zero] using h

/-- The square of the cup above the cap, by relations (iii) and (v): the closed string between
the cup and the cap has the value `(a + a⁻¹) / x - 1`. -/
theorem ofWord_cupCap_cupCap (hS : relations a x ⊆ S) :
    Presented.ofWord K S 2 [Slice.cup 0, Slice.cap 0, Slice.cup 0, Slice.cap 0] =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) •
        Presented.ofWord K S 2 [Slice.cup 0, Slice.cap 0] := by
  have hR := ofWord_cupCap_box (S := S) hS (l := Label.R) (c := ((a⁻¹ : Kˣ) : K))
    (by simp [relationList])
  have hQ := ofWord_cupCap_box (S := S) hS (l := Label.Q) (c := (a : K)) (by simp [relationList])
  have hv : ∀ cw ∈ [((1 : K), [Slice.box 0 Label.R]), (1, [Slice.box 0 Label.Q]),
      (-(x : K), []), (-(x : K), cupCap)], Valid false 2 cw.2 2 := by
    simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot, shade,
      cupCap]
  have h := sum_ofWord_ctx (S := S) hv (sum_ofWord_of_mem hS (by simp [relationList]) hv)
    (k := 2) (c := 2) (i := 0) (u := [Slice.cup 0, Slice.cap 0]) (v := []) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, neg_smul,
    add_zero, List.append_nil, cupCap, Slice.shift, Slice.box, Slice.cap, Slice.cup,
    List.cons_append, List.nil_append] at h
  simp only [Slice.box, Slice.cap, Slice.cup] at hR hQ ⊢
  rw [hR, hQ] at h
  generalize Presented.ofWord K S 2 [(0, Sum.inl false), (0, Sum.inl true)] = E at h ⊢
  generalize Presented.ofWord K S 2
    [(0, Sum.inl false), (0, Sum.inl true), (0, Sum.inl false), (0, Sum.inl true)] = E2 at h ⊢
  have h' : (x : K) • E2 = ((a : K) + ((a⁻¹ : Kˣ) : K) - (x : K)) • E := by
    rw [sub_smul, add_smul, ← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  calc E2 = ((x⁻¹ : Kˣ) : K) • ((x : K) • E2) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) • E := by
      rw [h', smul_smul]
      congr 1
      rw [mul_sub, Units.inv_mul]
      ring

/-- In every planar algebra whose relations contain the relations (i) to (v) of BMW, a closed
string on the left of a string is `(a + a⁻¹) / x - 1` times the string. -/
theorem ofWord_cap_cup (hS : relations a x ⊆ S) :
    Presented.ofWord K S 1 [Slice.cap 0, Slice.cup 0] =
      (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) • 1 := by
  obtain ⟨F, hF⟩ := Presented.exists_context_shift (K := K) (R := S) (i := 0) (j := 2) (k := 1)
    (c := 3) (U := [Slice.cap 1]) (V := [Slice.cup 1]) (by decide) (by decide) (by decide)
    (by decide)
  have h := congrArg F (ofWord_cupCap_cupCap (S := S) hS)
  rw [map_smul, hF _ (by decide), hF _ (by decide)] at h
  have h1 : Presented.ofWord K S 1 ([Slice.cap 1] ++
      List.map (Slice.shift 0) [Slice.cup 0, Slice.cap 0, Slice.cup 0, Slice.cap 0] ++
        [Slice.cup 1]) = Presented.ofWord K S 1 [Slice.cap 0, Slice.cup 0] :=
    Presented.ofWord_eq_of_runMoves [Move.del 0, Move.del 2] (by decide) (by decide)
  have h2 : Presented.ofWord K S 1 ([Slice.cap 1] ++
      List.map (Slice.shift 0) [Slice.cup 0, Slice.cap 0] ++ [Slice.cup 1]) =
      Presented.ofWord K S 1 [] :=
    Presented.ofWord_eq_of_runMoves [Move.del 0, Move.del 0] (by decide) (by decide)
  rw [h1, h2, Presented.ofWord_nil] at h
  exact h

/-- In every planar algebra whose relations contain the relations (i) to (v) of BMW, the
inclusion of the closed networks into the algebra on one string takes the closed string to
`(a + a⁻¹) / x - 1` times the unit. -/
theorem incl_mk_closeRight_one (hS : relations a x ⊆ S) :
    Presented.incl K S 0 (Presented.mk K S 0
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)))) =
      algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) * ((x⁻¹ : Kˣ) : K) - 1) := by
  have hv : Valid false 0 [(Slice.cap 0 : Slice Label), Slice.cup 0] 0 := by decide
  have e : Presented.mk K S 0
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1))) =
      Presented.ofWord K S 0 [Slice.cap 0, Slice.cup 0] := by
    rw [Presented.ofWord_of_valid hv]
    rfl
  rw [e, Presented.incl_ofWord hv, ofWord_cap_cup hS, Algebra.algebraMap_eq_smul_one]

end BMW

end PlanarAlgebraB
