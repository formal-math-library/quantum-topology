/-
The value of a closed string and of a curl in the planar algebra BMW.
-/
import Canon.Lemmas.BMWPlanar.RelationWords
import Canon.Lemmas.BMWPlanar.Programs
import Canon.Lemmas.PlanarAlgebra.PresentedAct

/-!
# Closed strings and curls in the planar algebra BMW

In the planar algebra presented by the relations of BMW and the value `δ = (a + a⁻¹) / x - 1` of a
closed string:

* closing the last string of an element that has this string straight multiplies it by `δ`
  (`PlanarAlgebraB.BMW.closeRight_incl`): for an even number of other strings this is the value of
  a closed string, for an odd number it follows from relations (iii) and (v);
* closing the last string of a box placed on the last two strings gives `a` or `a⁻¹` times the
  unit (`PlanarAlgebraB.BMW.closeRight_place_pos`, `PlanarAlgebraB.BMW.closeRight_place_neg`): at an
  even place this is relation (iii) for the two right end points, at an odd place it is relation
  (iii) for the two lower end points, turned by the half turn of relation (i) into its form for the
  two upper end points, after two height exchanges and a zigzag.
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] (a x : Kˣ)

theorem mk_of_ofWord_nil (S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))) (k : ℕ)
    (h : Valid false k ([] : List (Slice Label)) k) :
    Presented.mk K S k (MonoidAlgebra.of K _ (TangleB.ofWord [] h)) = 1 := by
  have e : TangleB.ofWord ([] : List (Slice Label)) h = 1 := rfl
  rw [e, map_one, map_one]

theorem valid_curl (l : Label 2) :
    Valid false 1 [Slice.cap 1, Slice.box 0 l, Slice.cup 1] 1 := by
  cases l <;> decide

theorem valid_nil (k : ℕ) : Valid false k ([] : List (Slice Label)) k :=
  rfl

/-- The value of a closed string, inside an annular tangle. -/
theorem mk_act_loop {k : ℕ} (A : AnnularTangle Label 0 k) :
    Presented.mk K (relationsWithLoop a x) k
        (MonoidAlgebra.of K _ (A.act (TangleB.closeRight (1 : TangleB Label false 1 1)))) =
      BMWAlgebraB.delta a x • Presented.mk K (relationsWithLoop a x) k
        (MonoidAlgebra.of K _ (A.act 1)) := by
  have h := mk_act_relation_eq_zero (S := relationsWithLoop a x) (Set.mem_insert _ _) A
  have e : MonoidAlgebra.mapDomain A.act
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
        algebraMap K _ (BMWAlgebraB.delta a x)) =
      MonoidAlgebra.of K _ (A.act (TangleB.closeRight (1 : TangleB Label false 1 1))) -
        BMWAlgebraB.delta a x • MonoidAlgebra.of K _ (A.act 1) := by
    rw [Algebra.algebraMap_eq_smul_one]
    have e' := map_sub (MonoidAlgebra.mapDomainLinearMap K K A.act)
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)))
      (BMWAlgebraB.delta a x • (1 : MonoidAlgebra K (TangleB Label false 0 0)))
    rw [map_smul] at e'
    refine e'.trans ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainLinearMap_single, MonoidAlgebra.one_def,
      MonoidAlgebra.mapDomainLinearMap_single]
    rfl
  rw [e, map_sub, map_smul, sub_eq_zero] at h
  exact h

/-- A closed string on the right of an even number of strings. -/
theorem mk_loop_of_even {k : ℕ} (hk : k % 2 = 0)
    (h : Valid false k [(Slice.cap k : Slice Label), Slice.cup k] k) :
    Presented.mk K (relationsWithLoop a x) k (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      BMWAlgebraB.delta a x • 1 := by
  have hp : shade false k = false := (shade_false_eq_false_iff k).2 hk
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_map_shift (L := Label) (j := 0) hp (Nat.le_refl k)
  have h0 : Valid false 0 [(Slice.cap 0 : Slice Label), Slice.cup 0] 0 := by decide
  have e1 : TangleB.closeRight (1 : TangleB Label false 1 1) = TangleB.ofWord _ h0 := rfl
  have e2 : (1 : TangleB Label false 0 0) = TangleB.ofWord [] (valid_nil 0) := rfl
  have e3 : TangleB.ofWord (List.map (Slice.shift k) [(Slice.cap 0 : Slice Label), Slice.cup 0])
      (valid_map_shift hp (Nat.le_refl k) h0) = TangleB.ofWord _ h := rfl
  have := mk_act_loop a x A
  rw [e1, e2, hA, hA, e3] at this
  rw [this]
  exact congrArg _ (mk_of_ofWord_nil _ k _)

/-- Relation (iii) for the two right end points of a box, on the right of an even number of
strings. -/
theorem mk_curl_of_even {k : ℕ} (hk : k % 2 = 0) {l : Label 2} {c : K}
    (hr : (⟨1, combination 1 [(1, [Slice.cap 1, Slice.box 0 l, Slice.cup 1]), (-c, [])]⟩ :
      Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ relationsWithLoop a x)
    (h : Valid false (k + 1) [Slice.cap (k + 1), Slice.box k l, Slice.cup (k + 1)] (k + 1)) :
    Presented.mk K (relationsWithLoop a x) (k + 1) (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      c • 1 := by
  have hp : shade false k = false := (shade_false_eq_false_iff k).2 hk
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_map_shift (L := Label) (j := 1) hp
    (Nat.le_refl (k + 1))
  have e3 : TangleB.ofWord (List.map (Slice.shift k) [Slice.cap 1, Slice.box 0 l, Slice.cup 1])
      (valid_map_shift hp (Nat.le_refl (k + 1)) (valid_curl l)) = TangleB.ofWord _ h := rfl
  have := mk_act_eq_smul (valid_curl l) (valid_nil 1) hr A
  rw [hA, hA, e3] at this
  rw [this]
  exact congrArg _ (mk_of_ofWord_nil _ (k + 1) _)

theorem curl_R_mem : (⟨1, combination 1 [(1, [Slice.cap 1, Slice.box 0 Label.R, Slice.cup 1]),
    (-(a : K), [])]⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈
      relationsWithLoop a x :=
  mem_relationsWithLoop_of_mem a x (p := (1, _)) (by simp [relationList])

theorem curl_Q_mem : (⟨1, combination 1 [(1, [Slice.cap 1, Slice.box 0 Label.Q, Slice.cup 1]),
    (-((a⁻¹ : Kˣ) : K), [])]⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈
      relationsWithLoop a x :=
  mem_relationsWithLoop_of_mem a x (p := (1, _)) (by simp [relationList])

/-- Relation (iii) and the half turn of relation (i): on one string, `Q` with its two upper end
points joined is `a` times the string. -/
theorem word_cap_Q :
    word a x 1 [Slice.cap 0, Slice.box 0 Label.Q, Slice.cup 1] = (a : K) • 1 := by
  have h := word_curl_Q_top (a := a) (x := x) (k := 1) (c := 1) (i := 0) (u := []) (v := [])
    (by decide)
  simpa [Presented.ofWord_nil] using h

/-- Relation (iii) and the half turn of relation (i): on one string, `R` with its two upper end
points joined is `a⁻¹` times the string. -/
theorem word_cap_R :
    word a x 1 [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1] = ((a⁻¹ : Kˣ) : K) • 1 := by
  have h := word_curl_R_top (a := a) (x := x) (k := 1) (c := 1) (i := 0) (u := []) (v := [])
    (by decide)
  simpa [Presented.ofWord_nil] using h

/-- The cup above the cap with its last string closed around the right is a string: two
zigzags. -/
theorem ofWord_closeRight_cupCap
    (h : Valid false 1 [(Slice.cap 1 : Slice Label), Slice.cup 0, Slice.cap 0, Slice.cup 1] 1) :
    TangleB.ofWord _ h = 1 := by
  have v2 : Valid false 1 [(Slice.cap 0 : Slice Label), Slice.cup 1] 1 := by decide
  refine (TangleB.ofWord_eq_of_step h v2 ⟨[], [Slice.cap 0, Slice.cup 1],
    [Slice.cap 1, Slice.cup 0], [], rfl, rfl, Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩).trans ?_
  exact TangleB.ofWord_eq_of_step v2 (valid_nil 1) ⟨[], [], [Slice.cap 0, Slice.cup 1], [], rfl,
    rfl, Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩

/-- A closed string on the right of one string: relation (v) with its last string closed. -/
theorem mk_loop_one (h : Valid false 1 [(Slice.cap 1 : Slice Label), Slice.cup 1] 1) :
    Presented.mk K (relationsWithLoop a x) 1 (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      BMWAlgebraB.delta a x • 1 := by
  obtain ⟨A, hA⟩ := TangleB.exists_act_eq_closeRight (L := Label) 1
  have hv := mk_act_relation_eq_zero (S := relationsWithLoop a x)
    (mem_relationsWithLoop_of_mem a x (p := (2, [(1, [Slice.box 0 Label.R]),
      (1, [Slice.box 0 Label.Q]), (-(x : K), []), (-(x : K), cupCap)])) (by simp [relationList])) A
  have h1 : Valid false 2 [Slice.box 0 Label.R] 2 := by decide
  have h2 : Valid false 2 [Slice.box 0 Label.Q] 2 := by decide
  have h4 : Valid false 2 cupCap 2 := by decide
  have eR : TangleB.closeRight (a := 1) (b := 1) (TangleB.ofWord [Slice.box 0 Label.R] h1) =
      TangleB.ofWord _ (valid_curl Label.R) := rfl
  have eQ : TangleB.closeRight (a := 1) (b := 1) (TangleB.ofWord [Slice.box 0 Label.Q] h2) =
      TangleB.ofWord _ (valid_curl Label.Q) := rfl
  have e1 : TangleB.closeRight (a := 1) (b := 1)
      (TangleB.ofWord ([] : List (Slice Label)) (valid_nil 2)) = TangleB.ofWord _ h := rfl
  have eE : TangleB.closeRight (a := 1) (b := 1) (TangleB.ofWord cupCap h4) = 1 :=
    ofWord_closeRight_cupCap (by decide)
  have hR : Presented.mk K (relationsWithLoop a x) 1
      (MonoidAlgebra.of K _ (TangleB.ofWord _ (valid_curl Label.R))) = (a : K) • 1 :=
    mk_curl_of_even a x (k := 0) rfl (curl_R_mem a x) _
  have hQ : Presented.mk K (relationsWithLoop a x) 1
      (MonoidAlgebra.of K _ (TangleB.ofWord _ (valid_curl Label.Q))) = ((a⁻¹ : Kˣ) : K) • 1 :=
    mk_curl_of_even a x (k := 0) rfl (curl_Q_mem a x) _
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h1,
    dif_pos h2, dif_pos (valid_nil 2), dif_pos h4, add_zero, MonoidAlgebra.mapDomain_add,
    MonoidAlgebra.mapDomain_single, hA, map_add, mk_single_eq_smul_mk_of, one_smul, neg_smul,
    eR, eQ, e1, eE, hR, hQ, map_one] at hv
  generalize Presented.mk K (relationsWithLoop a x) 1
    (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) = Z at hv ⊢
  have h' : (x : K) • Z = ((a : K) + ((a⁻¹ : Kˣ) : K) - (x : K)) •
      (1 : Presented K (relationsWithLoop a x) 1) := by
    rw [sub_smul, add_smul, ← sub_eq_zero, ← neg_eq_zero, ← hv]
    abel
  calc Z = ((x⁻¹ : Kˣ) : K) • ((x : K) • Z) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = BMWAlgebraB.delta a x • 1 := by
      rw [h', smul_smul, BMWAlgebraB.delta]
      congr 1
      rw [mul_sub, Units.inv_mul]
      ring

/-- A closed string on the right of an odd number of strings. -/
theorem mk_loop_of_odd {k : ℕ} (hk : k % 2 = 1)
    (h : Valid false k [(Slice.cap k : Slice Label), Slice.cup k] k) :
    Presented.mk K (relationsWithLoop a x) k (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      BMWAlgebraB.delta a x • 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have hp : shade false p = false := (shade_false_eq_false_iff p).2 (by omega)
  obtain ⟨F, hF⟩ := Presented.exists_map_shift K (relationsWithLoop a x) (j := 1) hp
    (Nat.le_refl (p + 1))
  have h1 : Valid false 1 [(Slice.cap 1 : Slice Label), Slice.cup 1] 1 := by decide
  have e3 : TangleB.ofWord (List.map (Slice.shift p) [(Slice.cap 1 : Slice Label), Slice.cup 1])
      (valid_map_shift hp (Nat.le_refl (p + 1)) h1) = TangleB.ofWord _ h := rfl
  have e4 : F 1 = 1 := by
    have := hF [] (valid_nil 1)
    rw [mk_of_ofWord_nil] at this
    rw [this]
    exact mk_of_ofWord_nil _ _ _
  have := congrArg F (mk_loop_one a x h1)
  rw [hF, map_smul, e3, e4] at this
  exact this

/-- A box whose two upper end points are joined, between a cap and a cup on its left, is the
box with its last string closed after a quarter turn: two height exchanges and a zigzag on each
side. -/
theorem ofWord_quarter_closeRight (l : Label 2)
    (hw : Valid false 2
      [Slice.cap 2, Slice.cap 3, Slice.box 2 l, Slice.cup 1, Slice.cup 2] 2)
    (hv : Valid false 2
      [Slice.cap 2, Slice.cap 2, Slice.box 2 l, Slice.cup 3, Slice.cup 1] 2) :
    TangleB.ofWord _ hw = TangleB.ofWord _ hv := by
  have w1 :
      Valid false 2 [Slice.cap 2, Slice.cap 3, Slice.box 2 l, Slice.cup 4, Slice.cup 1] 2 := by
    cases l <;> decide
  have w2 :
      Valid false 2 [Slice.cap 2, Slice.cap 3, Slice.cup 4, Slice.box 2 l, Slice.cup 1] 2 := by
    cases l <;> decide
  have w3 : Valid false 2 [Slice.cap 2, Slice.box 2 l, Slice.cup 1] 2 := by
    cases l <;> decide
  have v1 :
      Valid false 2 [Slice.cap 2, Slice.cap 4, Slice.box 2 l, Slice.cup 3, Slice.cup 1] 2 := by
    cases l <;> decide
  have v2 :
      Valid false 2 [Slice.cap 2, Slice.box 2 l, Slice.cap 4, Slice.cup 3, Slice.cup 1] 2 := by
    cases l <;> decide
  have s1 := TangleB.ofWord_eq_of_step hw w1 ⟨[Slice.cap 2, Slice.cap 3, Slice.box 2 l], [],
    [Slice.cup 1, Slice.cup 2], [Slice.cup 4, Slice.cup 1], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cup 1, Sum.inl false, 1, rfl, rfl⟩)⟩
  have s2 := TangleB.ofWord_eq_of_step w1 w2 ⟨[Slice.cap 2, Slice.cap 3], [Slice.cup 1],
    [Slice.box 2 l, Slice.cup 4], [Slice.cup 4, Slice.box 2 l], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.box 2 l, Sum.inl false, 0, rfl, rfl⟩)⟩
  have s3 := TangleB.ofWord_eq_of_step w2 w3 ⟨[Slice.cap 2], [Slice.box 2 l, Slice.cup 1],
    [Slice.cap 3, Slice.cup 4], [], rfl, rfl, Or.inl ⟨⟨3, Or.inl rfl⟩, rfl⟩⟩
  have t1 := TangleB.ofWord_eq_of_step v1 hv ⟨[], [Slice.box 2 l, Slice.cup 3, Slice.cup 1],
    [Slice.cap 2, Slice.cap 4], [Slice.cap 2, Slice.cap 2], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 2, Sum.inl true, 0, rfl, rfl⟩)⟩
  have t2 := TangleB.ofWord_eq_of_step v2 v1 ⟨[Slice.cap 2], [Slice.cup 3, Slice.cup 1],
    [Slice.box 2 l, Slice.cap 4], [Slice.cap 4, Slice.box 2 l], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.box 2 l, Sum.inl true, 0, rfl, rfl⟩)⟩
  have t3 := TangleB.ofWord_eq_of_step v2 w3 ⟨[Slice.cap 2, Slice.box 2 l], [Slice.cup 1],
    [Slice.cap 4, Slice.cup 3], [], rfl, rfl, Or.inl ⟨⟨3, Or.inr rfl⟩, rfl⟩⟩
  exact ((s1.trans s2).trans s3).trans ((t3.symm.trans t2).trans t1)

/-- Relation (iii) for the two upper end points of a box, for the box placed on the last two of
three strings with its last string closed. -/
theorem mk_quarter_curl_two {l : Label 2} {c : K}
    (hr : word a x 1 [Slice.cap 0, Slice.box 0 l, Slice.cup 1] = c • 1)
    (h : Valid false 2 [Slice.cap 2, Slice.cap 3, Slice.box 2 l, Slice.cup 1, Slice.cup 2] 2) :
    Presented.mk K (relationsWithLoop a x) 2 (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      c • 1 := by
  have h1 : ∀ cw ∈ [((1 : K), [Slice.cap 0, Slice.box 0 l, Slice.cup 1]), (-c, [])],
      Valid false 1 cw.2 1 := by
    cases l <;> simp [Valid, Slice.Fits, Slice.box, Slice.cap, Slice.cup, Slice.top, Slice.bot,
      shade]
  have hv :
      Valid false 2 [Slice.cap 2, Slice.cap 2, Slice.box 2 l, Slice.cup 3, Slice.cup 1] 2 := by
    cases l <;> decide
  have hs := sum_word_ctx (a := a) (x := x) h1 (by simp [hr, Presented.ofWord_nil])
    (k := 2) (c := 4) (i := 2) (u := [Slice.cap 2]) (v := [Slice.cup 1]) (by decide)
  have e3 : word a x 2 [Slice.cap 2, Slice.cup 1] = 1 :=
    (word_eq_of_moves (w' := []) [Move.del 0] (by decide) (by decide)).trans
      (Presented.ofWord_nil 2)
  have hs' : word a x 2 [Slice.cap 2, Slice.cap 2, Slice.box 2 l, Slice.cup 3, Slice.cup 1] =
      c • word a x 2 [Slice.cap 2, Slice.cup 1] := by
    simpa [Slice.shift, Slice.box, Slice.cap, Slice.cup, add_neg_eq_zero] using hs
  rw [ofWord_quarter_closeRight l h hv, ← Presented.ofWord_of_valid hv]
  exact hs'.trans (congrArg _ e3)

/-- The same on the right of an even number of further strings. -/
theorem mk_quarter_curl {p : ℕ} (hp : p % 2 = 0) {l : Label 2} {c : K}
    (hr : word a x 1 [Slice.cap 0, Slice.box 0 l, Slice.cup 1] = c • 1)
    (h : Valid false (p + 2) [Slice.cap (p + 2), Slice.cap (p + 3), Slice.box (p + 2) l,
      Slice.cup (p + 1), Slice.cup (p + 2)] (p + 2)) :
    Presented.mk K (relationsWithLoop a x) (p + 2) (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      c • 1 := by
  have hs : shade false p = false := (shade_false_eq_false_iff p).2 hp
  obtain ⟨F, hF⟩ := Presented.exists_map_shift K (relationsWithLoop a x) (j := 2) hs
    (Nat.le_refl (p + 2))
  have h1 :
      Valid false 2 [Slice.cap 2, Slice.cap 3, Slice.box 2 l, Slice.cup 1, Slice.cup 2] 2 := by
    cases l <;> decide
  have e3 : TangleB.ofWord (List.map (Slice.shift p)
      [Slice.cap 2, Slice.cap 3, Slice.box 2 l, Slice.cup 1, Slice.cup 2])
      (valid_map_shift hs (Nat.le_refl (p + 2)) h1) = TangleB.ofWord _ h := rfl
  have e4 : F 1 = 1 := by
    have := hF [] (valid_nil 2)
    rw [mk_of_ofWord_nil] at this
    rw [this]
    exact mk_of_ofWord_nil _ _ _
  have := congrArg F (mk_quarter_curl_two a x hr h1)
  rw [hF, map_smul, e3, e4] at this
  exact this

theorem TangleB.exists_closeRight_ofWord {s : Bool} {m n : ℕ} (w : List (Slice Label))
    (h : Valid s (m + 1) w (n + 1)) :
    ∃ h' : Valid s m (Slice.cap m :: (w ++ [Slice.cup n])) n,
      TangleB.closeRight (TangleB.ofWord w h) = TangleB.ofWord _ h' :=
  ⟨_, rfl⟩

/-- Closing the last string of the unit multiplies by the value of a closed string. -/
theorem closeRight_one (k : ℕ) :
    Presented.closeRight K (relationsWithLoop a x) k 1 = BMWAlgebraB.delta a x • 1 := by
  have e : (1 : Presented K (relationsWithLoop a x) (k + 1)) =
      Presented.mk K _ (k + 1) (MonoidAlgebra.of K _ (TangleB.ofWord [] (valid_nil (k + 1)))) :=
    (mk_of_ofWord_nil _ _ _).symm
  obtain ⟨h', e'⟩ := TangleB.exists_closeRight_ofWord (m := k) (n := k) [] (valid_nil (k + 1))
  rw [e, Presented.closeRight_mk_of, e']
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact mk_loop_of_even a x hk h'
  · exact mk_loop_of_odd a x hk h'

/-- Closing the last string of an element that has this string straight multiplies it by the
value of a closed string. -/
theorem closeRight_incl (k : ℕ) (X : Presented K (relationsWithLoop a x) k) :
    Presented.closeRight K (relationsWithLoop a x) k (Presented.incl K _ k X) =
      BMWAlgebraB.delta a x • X := by
  have h := Presented.closeRight_incl_mul_mul_incl K (relationsWithLoop a x) k X 1 1
  rw [map_one, mul_one, mul_one, closeRight_one, mul_one, mul_smul_comm, mul_one] at h
  exact h

/-- Closing the last string of a box placed on the last two strings, at an even place. -/
theorem closeRight_place_of_even {k : ℕ} (hk : k % 2 = 0) {l : Label 2} {c : K}
    (hr : (⟨1, combination 1 [(1, [Slice.cap 1, Slice.box 0 l, Slice.cup 1]), (-c, [])]⟩ :
      Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ relationsWithLoop a x) :
    Presented.closeRight K (relationsWithLoop a x) (k + 1)
        (Presented.mk K _ (k + 2) (MonoidAlgebra.of K _ (place l (k + 2) k))) = c • 1 := by
  have hw : placeWord l k = [Slice.box k l] := by rw [placeWord, if_pos hk]
  have hv : Valid false (k + 2) (placeWord l k) (k + 2) := by
    rw [hw]
    refine ⟨⟨Nat.le_refl _, (shade_false_eq_false_iff k).2 hk⟩, ?_⟩
    show k + 2 - 2 + 2 = k + 2
    omega
  obtain ⟨h', e'⟩ := TangleB.exists_closeRight_ofWord (m := k + 1) (n := k + 1) _ hv
  have h'' : Valid false (k + 1) [Slice.cap (k + 1), Slice.box k l, Slice.cup (k + 1)] (k + 1) := by
    have := h'
    rw [hw] at this
    exact this
  rw [place, dif_pos hv, Presented.closeRight_mk_of, e',
    TangleB.ofWord_congr (w' := [Slice.cap (k + 1), Slice.box k l, Slice.cup (k + 1)])
      (by rw [hw]; rfl) h' h'']
  exact mk_curl_of_even a x hk hr h''

/-- Closing the last string of a box placed on the last two strings, at an odd place. -/
theorem closeRight_place_of_odd {k : ℕ} (hk : k % 2 = 1) {l : Label 2} {c : K}
    (hr : word a x 1 [Slice.cap 0, Slice.box 0 l, Slice.cup 1] = c • 1) :
    Presented.closeRight K (relationsWithLoop a x) (k + 1)
        (Presented.mk K _ (k + 2) (MonoidAlgebra.of K _ (place l (k + 2) k))) = c • 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have hp : p % 2 = 0 := by omega
  have hw : placeWord l (p + 1) =
      [Slice.cap (p + 1 + 2), Slice.box (p + 1 + 1) l, Slice.cup (p + 1)] := by
    rw [placeWord, if_neg (by omega)]
  have hv : Valid false (p + 1 + 2) (placeWord l (p + 1)) (p + 1 + 2) := by
    rw [hw]
    refine ⟨Nat.le_refl _, ⟨?_, (shade_false_eq_false_iff (p + 1 + 1)).2 (by omega)⟩, ?_, ?_⟩
    · show p + 1 + 1 + 2 ≤ p + 1 + 2 - 0 + 2
      omega
    · show p + 1 + 2 ≤ p + 1 + 2 - 0 + 2 - 2 + 2
      omega
    · show p + 1 + 2 - 0 + 2 - 2 + 2 - 2 + 0 = p + 1 + 2
      omega
  obtain ⟨h', e'⟩ := TangleB.exists_closeRight_ofWord (m := p + 1 + 1) (n := p + 1 + 1) _ hv
  have h'' : Valid false (p + 2) [Slice.cap (p + 2), Slice.cap (p + 3), Slice.box (p + 2) l,
      Slice.cup (p + 1), Slice.cup (p + 2)] (p + 2) := by
    have := h'
    rw [hw] at this
    exact this
  rw [place, dif_pos hv, Presented.closeRight_mk_of, e',
    TangleB.ofWord_congr (w' := [Slice.cap (p + 2), Slice.cap (p + 3), Slice.box (p + 2) l,
      Slice.cup (p + 1), Slice.cup (p + 2)]) (by rw [hw]; rfl) h' h'']
  exact mk_quarter_curl a x hp hr h''

/-- Closing the last string of the box that stands for a positive crossing, placed on the last
two strings: `R` at an even place and `Q` at an odd place give `a` times the unit. -/
theorem closeRight_place_pos (k : ℕ) :
    Presented.closeRight K (relationsWithLoop a x) (k + 1)
        (Presented.mk K _ (k + 2) (MonoidAlgebra.of K _
          (place (if k % 2 = 0 then Label.R else Label.Q) (k + 2) k))) = (a : K) • 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [if_pos hk]
    exact closeRight_place_of_even a x hk (curl_R_mem a x)
  · rw [if_neg (by omega)]
    exact closeRight_place_of_odd a x hk (word_cap_Q a x)

/-- Closing the last string of the box that stands for a negative crossing, placed on the last
two strings: `Q` at an even place and `R` at an odd place give `a⁻¹` times the unit. -/
theorem closeRight_place_neg (k : ℕ) :
    Presented.closeRight K (relationsWithLoop a x) (k + 1)
        (Presented.mk K _ (k + 2) (MonoidAlgebra.of K _
          (place (if k % 2 = 0 then Label.Q else Label.R) (k + 2) k))) =
      ((a⁻¹ : Kˣ) : K) • 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [if_pos hk]
    exact closeRight_place_of_even a x hk (curl_Q_mem a x)
  · rw [if_neg (by omega)]
    exact closeRight_place_of_odd a x hk (word_cap_R a x)

end BMW

end PlanarAlgebraB
