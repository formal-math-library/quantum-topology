/-
Degenerating an annulus twice, around the marked point.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Plain

/-!
# Blocks around the marked point of an annulus

A block that contains the first slot of an annulus leaves with the marked point going to the new
edge.  Taken twice, or with a block away from the marked point, in either order, such degenerations
cancel: this file adds up the terms of all four kinds that involve the marked point.

## Main results

* `ChainFactorization.CellItem.wrap_square`
-/

universe u v w

namespace ChainFactorization.CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {G : List (CellItem L W CI OI OO) → M}

/-- The condition on a cut by which a block around the marked point leaves. -/
def WrapCond {E : Type*} (P _M R : List E) : Prop :=
  P ≠ [] ∧ 2 ≤ P.length + R.length

/-- The exponent of such a cut. -/
def wrapExponent {E : Type*} (P M R : List E) : ℤ :=
  (P.length : ℤ) * (M.length + R.length + 1) + R.length

/-- The annulus that stays and the new disc, at the new slots `a` and `b`. -/
def wrapItems (i : W) (a b : ℕ) (P M R : List (ℕ × Option L)) : List (CellItem L W CI OI OO) :=
  [annulus i ((a, lastBrane P) :: M), disc (R ++ P ++ [(b, lastBrane (P ++ M))]), edge a b]

open Classical in
/-- A block leaves an annulus, then one around the marked point leaves what stayed, the tail of
the first step being `rest`. -/
noncomputable def wrapAgain (G : List (CellItem L W CI OI OO) → M) (i : W)
    (rest : List (CellItem L W CI OI OO)) (u : List (ℕ × Option L)) : M :=
  cutSum (fun P M R => if WrapCond P M R then sign K (wrapExponent P M R) •
    G (wrapItems i 0 1 P M R ++ rest) else 0) u

open Classical in
/-- A block away from the marked point leaves what stayed of a first step. -/
noncomputable def blockAgain (G : List (CellItem L W CI OI OO) → M) (i : W)
    (rest : List (CellItem L W CI OI OO)) (u : List (ℕ × Option L)) : M :=
  cutSum (fun P B R => if CutCond (fun _ => True) P B R then sign K (cutExponent 0 P B R) •
    G (cutItems (annulus i) 0 1 P B R ++ rest) else 0) u

/-- A block whose place is taken by a new slot with the brane of its last slot. -/
theorem lastBrane_insert {u : List (ℕ × Option L)} (hu : u ≠ []) (x v : List (ℕ × Option L))
    (a : ℕ) : lastBrane (x ++ (a, lastBrane u) :: v) = lastBrane (x ++ u ++ v) := by
  rcases List.eq_nil_or_concat v with rfl | ⟨v', z, rfl⟩
  · rw [lastBrane_append_singleton, List.append_nil, lastBrane_append hu]
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc, ← List.append_assoc,
      lastBrane_append_singleton, lastBrane_append_singleton]

variable (hG : IsLocalInvariant (K := K) d G)

include hG in
/-- The two discs of a nested degeneration in the other order. -/
theorem nest_exchange (i : W) {u X Y Z : List (ℕ × Option L)} (hu : ∀ z ∈ u, 4 ≤ z.1)
    (hX : ∀ z ∈ X, 4 ≤ z.1) (hY : ∀ z ∈ Y, 4 ≤ z.1) (hZ : ∀ z ∈ Z, 4 ≤ z.1)
    (l₀ l₁ l₂ m : Option L) :
    G [annulus i ((0, l₀) :: u), disc (X ++ (2, l₁) :: (Y ++ [(1, l₂)])), edge 0 1,
        disc (Z ++ [(3, m)]), edge 2 3] =
      sign K (-d * ((disc (Z ++ [(1, m)]) : CellItem L W CI OI OO).degree d) + d * d) •
        G [annulus i ((2, l₀) :: u), disc (X ++ (0, l₁) :: (Y ++ [(3, l₂)])),
          disc (Z ++ [(1, m)]), edge 0 1, edge 2 3] := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
  rw [← hG.rename swapPairs s4]
  simp only [List.map_cons, List.map_nil, mapSlots_disc, mapSlots_edge,
    show ∀ (f : ℕ → ℕ) w, (annulus i w : CellItem L W CI OI OO).mapSlots f =
      annulus i (w.map (Prod.map f id)) from fun _ _ => rfl,
    List.map_append, Prod.map_apply, id_eq, s0, s1, s2, s3, map_eq_self s4 hu, map_eq_self s4 hX,
    map_eq_self s4 hY, map_eq_self s4 hZ]
  have e1 := hG.exchange [annulus i ((2, l₀) :: u), disc (X ++ (0, l₁) :: (Y ++ [(3, l₂)]))]
    (edge 2 3) (disc (Z ++ [(1, m)])) [edge 0 1]
  have e2 := hG.exchange [annulus i ((2, l₀) :: u), disc (X ++ (0, l₁) :: (Y ++ [(3, l₂)])),
    disc (Z ++ [(1, m)])] (edge 2 3) (edge 0 1) []
  simp only [List.cons_append, List.nil_append] at e1 e2
  rw [e1, e2, smul_smul, ← sign_add]
  congr 2
  simp only [degree, cellDim, detCount]
  ring

include hG in
/-- The same when the inner block is at the beginning of the outer one. -/
theorem nest_exchange_start (i : W) {u Y Z : List (ℕ × Option L)} (hu : ∀ z ∈ u, 4 ≤ z.1)
    (hY : ∀ z ∈ Y, 4 ≤ z.1) (hZ : ∀ z ∈ Z, 4 ≤ z.1) (hY0 : 1 ≤ Y.length) (hZ2 : 2 ≤ Z.length)
    (l₀ l₁ l₂ m : Option L) :
    G [annulus i ((0, l₀) :: u), disc ((2, l₁) :: (Y ++ [(1, l₂)])), edge 0 1,
        disc (Z ++ [(3, m)]), edge 2 3] =
      sign K ((Y.length : ℤ) + 1 + -d * ((Z.length : ℤ) + d) +
        ((Y.length : ℤ) + 1 + d) * ((Z.length : ℤ) + d) + d * d + d) •
        G [annulus i ((2, l₀) :: u), disc (Z ++ [(0, m)]), disc (Y ++ [(3, l₂), (1, l₁)]),
          edge 0 1, edge 2 3] := by
  let σ : Equiv.Perm ℕ := Equiv.swap 0 1 * swapPairs
  obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
  have t0 : σ 0 = 2 := by simp [σ, s0, Equiv.swap_apply_def]
  have t1 : σ 1 = 3 := by simp [σ, s1, Equiv.swap_apply_def]
  have t2 : σ 2 = 1 := by simp [σ, s2]
  have t3 : σ 3 = 0 := by simp [σ, s3]
  have t4 : ∀ n, 4 ≤ n → σ n = n := fun n hn => by
    simp [σ, s4 n hn, Equiv.swap_apply_of_ne_of_ne (show n ≠ 0 by omega) (show n ≠ 1 by omega)]
  rw [← hG.rename σ t4]
  simp only [List.map_cons, List.map_nil, mapSlots_disc, mapSlots_edge,
    show ∀ (f : ℕ → ℕ) w, (annulus i w : CellItem L W CI OI OO).mapSlots f =
      annulus i (w.map (Prod.map f id)) from fun _ _ => rfl,
    List.map_append, Prod.map_apply, id_eq, t0, t1, t2, t3, map_eq_self t4 hu, map_eq_self t4 hY,
    map_eq_self t4 hZ]
  have e1 := hG.rotate [annulus i ((2, l₀) :: u)] (1, l₁) (Y ++ [(3, l₂)])
    [edge 2 3, disc (Z ++ [(0, m)]), edge 1 0]
  have e2 := hG.exchange [annulus i ((2, l₀) :: u), disc (Y ++ [(3, l₂), (1, l₁)])] (edge 2 3)
    (disc (Z ++ [(0, m)])) [edge 1 0]
  have e3 := hG.exchange [annulus i ((2, l₀) :: u)] (disc (Y ++ [(3, l₂), (1, l₁)]))
    (disc (Z ++ [(0, m)])) [edge 2 3, edge 1 0]
  have e4 := hG.reverse [annulus i ((2, l₀) :: u), disc (Z ++ [(0, m)]),
    disc (Y ++ [(3, l₂), (1, l₁)]), edge 2 3] 1 0 []
  have e5 := hG.exchange [annulus i ((2, l₀) :: u), disc (Z ++ [(0, m)]),
    disc (Y ++ [(3, l₂), (1, l₁)])] (edge 2 3) (edge 0 1) []
  simp only [List.cons_append, List.nil_append, List.append_assoc] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]
  simp only [smul_smul, ← sign_add]
  congr 1
  refine sign_congr ?_
  simp only [degree, cellDim, detCount, List.length_append, List.length_cons, List.length_nil,
    Nat.cast_sub (show 3 ≤ Z.length + 1 by omega),
    Nat.cast_sub (show 3 ≤ Y.length + (0 + 1) + 1 by omega)]
  push_cast
  generalize (Y.length : ZMod 2) = p, (Z.length : ZMod 2) = q, (d : ZMod 2) = δ
  revert p q δ
  decide

/-- Two opposite multiples of one value cancel. -/
theorem sign_smul_add_eq_zero {x : M} {p q : ℤ} (h : (p : ZMod 2) = q + 1) :
    sign K p • x + sign K q • x = 0 := by
  rw [sign_congr (show (p : ZMod 2) = ((q + 1 : ℤ) : ZMod 2) by rw [h]; push_cast; rfl)]
  simp [sign, Int.negOnePow_add]

/-- The parity of the degree of an annulus. -/
theorem cast_degree_annulus (i : W) (u : List (ℕ × Option L)) :
    ((((annulus i u : CellItem L W CI OI OO).degree d : ℤ)) : ZMod 2) = u.length + 1 := by
  simp only [degree, cellDim, detCount]
  push_cast
  generalize (u.length : ZMod 2) = n
  revert n
  simp only [mul_zero, add_zero]
  decide

section Cases

variable (i : W) {a b c e f : List (ℕ × Option L)} (ha : ∀ z ∈ a, 4 ≤ z.1)
  (hb : ∀ z ∈ b, 4 ≤ z.1) (hc : ∀ z ∈ c, 4 ≤ z.1) (he : ∀ z ∈ e, 4 ≤ z.1) (hf : ∀ z ∈ f, 4 ≤ z.1)

include hG ha hb hc he hf in
/-- A block around the marked point and one away from it, side by side. -/
theorem wrap_star (ha0 : a ≠ []) (haf : 2 ≤ a.length + f.length) (hc2 : 2 ≤ c.length) :
    sign K (cutExponent 0 (a ++ b) c (e ++ f) +
          wrapExponent a (b ++ (2, lastBrane c) :: e) f) •
        G (wrapItems i 0 1 a (b ++ (2, lastBrane c) :: e) f ++
          [disc (c ++ [(3, lastBrane (a ++ b))]), edge 2 3]) +
      sign K (wrapExponent a (b ++ c ++ e) f + cutExponent 0 ((2, lastBrane a) :: b) c e) •
        G (cutItems (annulus i) 0 1 ((2, lastBrane a) :: b) c e ++
          [disc (f ++ a ++ [(3, lastBrane (a ++ (b ++ c ++ e)))]), edge 2 3]) = 0 := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
  have hc0 : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl₁ : lastBrane ((2, lastBrane a) :: b) = lastBrane (a ++ b) := by
    simpa using lastBrane_insert ha0 [] b 2
  have hl₂ : lastBrane (a ++ (b ++ (2, lastBrane c) :: e)) = lastBrane (a ++ (b ++ c ++ e)) := by
    simpa [List.append_assoc] using lastBrane_insert hc0 (a ++ b) e 2
  rw [← hG.rename swapPairs s4 (cutItems (annulus i) 0 1 _ c e ++ _)]
  simp only [cutItems, wrapItems, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    mapSlots_disc, mapSlots_edge, List.map_append, show ∀ (f : ℕ → ℕ) w,
      (annulus i w : CellItem L W CI OI OO).mapSlots f = annulus i (w.map (Prod.map f id)) from
        fun _ _ => rfl,
    Prod.map_apply, id_eq, s0, s1, s2, s3, map_eq_self s4 ha, map_eq_self s4 hb, map_eq_self s4 hc,
    map_eq_self s4 he, map_eq_self s4 hf, hl₁, hl₂, List.append_assoc]
  generalize lastBrane (a ++ (b ++ (c ++ e))) = l
  let r := annulus (CI := CI) (OI := OI) (OO := OO) i
    ((0, lastBrane a) :: (b ++ (2, lastBrane c) :: e))
  let D := disc (W := W) (CI := CI) (OI := OI) (OO := OO) (c ++ [(3, lastBrane (a ++ b))])
  let D' := disc (W := W) (CI := CI) (OI := OI) (OO := OO) (f ++ (a ++ [(1, l)]))
  have e1 := hG.exchange [r, D] (edge 2 3) D' [edge 0 1]
  have e2 := hG.exchange [r] D D' [edge 2 3, edge 0 1]
  have e3 := hG.exchange [r, D', D] (edge 2 3) (edge 0 1) []
  have e4 := hG.exchange [r, D'] D (edge 0 1) [edge 2 3]
  simp only [List.cons_append, List.nil_append, r, D, D'] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  simp only [smul_smul, ← sign_add]
  refine sign_smul_add_eq_zero ?_
  simp only [cutExponent, wrapExponent, degree, cellDim, detCount, List.length_append,
    List.length_cons, List.length_nil, Nat.cast_sub (show 3 ≤ c.length + 1 by omega),
    Nat.cast_sub (show 3 ≤ f.length + (a.length + 1) by omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (d : ZMod 2) = δ
  revert p k q m r δ
  decide

include hG ha hb hc he hf in
/-- A block inside the part after the marked point of one around it. -/
theorem wrap_inner_left (ha0 : a ≠ []) (hb2 : 2 ≤ b.length) :
    sign K (cutExponent 0 a b (c ++ e ++ f) +
          wrapExponent (a ++ (2, lastBrane b) :: c) e f) •
        G (wrapItems i 0 1 (a ++ (2, lastBrane b) :: c) e f ++
          [disc (b ++ [(3, lastBrane a)]), edge 2 3]) +
      sign K (wrapExponent (a ++ b ++ c) e f +
          ((annulus i ((2, lastBrane (a ++ b ++ c)) :: e) : CellItem L W CI OI OO).degree d +
            cutExponent d (f ++ a) b (c ++ [(3, lastBrane (a ++ b ++ c ++ e))]))) •
        G (annulus i ((2, lastBrane (a ++ b ++ c)) :: e) ::
          cutItems disc 0 1 (f ++ a) b (c ++ [(3, lastBrane (a ++ b ++ c ++ e))]) ++
            [edge 2 3]) = 0 := by
  have hb0 : b ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl₁ : lastBrane (a ++ (2, lastBrane b) :: c ++ e) = lastBrane (a ++ b ++ c ++ e) := by
    simpa [List.append_assoc] using lastBrane_insert hb0 a (c ++ e) 2
  have hfa : ∀ z ∈ f ++ a, 4 ≤ z.1 := fun z hz => (List.mem_append.1 hz).elim (hf z) (ha z)
  simp only [cutItems, wrapItems, lastBrane_insert hb0, hl₁, lastBrane_append ha0,
    List.cons_append, List.nil_append]
  rw [show f ++ (a ++ (2, lastBrane b) :: c) ++ [(1, lastBrane (a ++ b ++ c ++ e))] =
      (f ++ a) ++ (2, lastBrane b) :: (c ++ [(1, lastBrane (a ++ b ++ c ++ e))]) by simp,
    nest_exchange hG i he hfa hc hb, smul_smul, ← sign_add]
  refine sign_smul_add_eq_zero ?_
  push_cast
  rw [cast_degree_annulus]
  simp only [cutExponent, wrapExponent, degree, cellDim, detCount, List.length_append,
    List.length_cons, List.length_nil, Nat.cast_sub (show 3 ≤ b.length + 1 by omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (d : ZMod 2) = δ
  revert p k q m r δ
  decide

include hG ha hb hc he hf in
/-- A block inside, and not at the beginning of, the part before the marked point of one around
it. -/
theorem wrap_inner_right (hc0 : c ≠ []) (he2 : 2 ≤ e.length) :
    sign K (cutExponent 0 (a ++ b ++ c) e f +
          wrapExponent a b (c ++ (2, lastBrane e) :: f)) •
        G (wrapItems i 0 1 a b (c ++ (2, lastBrane e) :: f) ++
          [disc (e ++ [(3, lastBrane (a ++ b ++ c))]), edge 2 3]) +
      sign K (wrapExponent a b (c ++ e ++ f) +
          ((annulus i ((2, lastBrane a) :: b) : CellItem L W CI OI OO).degree d +
            cutExponent d c e (f ++ a ++ [(3, lastBrane (a ++ b))]))) •
        G (annulus i ((2, lastBrane a) :: b) ::
          cutItems disc 0 1 c e (f ++ a ++ [(3, lastBrane (a ++ b))]) ++ [edge 2 3]) = 0 := by
  have hfa : ∀ z ∈ f ++ a, 4 ≤ z.1 := fun z hz => (List.mem_append.1 hz).elim (hf z) (ha z)
  simp only [cutItems, wrapItems, lastBrane_append hc0, List.cons_append, List.nil_append]
  rw [show c ++ (2, lastBrane e) :: f ++ a ++ [(1, lastBrane (a ++ b))] =
      c ++ (2, lastBrane e) :: ((f ++ a) ++ [(1, lastBrane (a ++ b))]) by simp,
    nest_exchange hG i hb hc hfa he, smul_smul, ← sign_add]
  refine sign_smul_add_eq_zero ?_
  push_cast
  rw [cast_degree_annulus]
  simp only [cutExponent, wrapExponent, degree, cellDim, detCount, List.length_append,
    List.length_cons, List.length_nil, Nat.cast_sub (show 3 ≤ e.length + 1 by omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (d : ZMod 2) = δ
  revert p k q m r δ
  decide

include hG ha hb he hf in
/-- A block at the beginning of the part before the marked point of one around it. -/
theorem wrap_inner_start (ha0 : a ≠ []) (he2 : 2 ≤ e.length) :
    sign K (cutExponent 0 (a ++ b) e f + wrapExponent a b ((2, lastBrane e) :: f)) •
        G (wrapItems i 0 1 a b ((2, lastBrane e) :: f) ++
          [disc (e ++ [(3, lastBrane (a ++ b))]), edge 2 3]) +
      sign K (wrapExponent a b (e ++ f) +
          ((annulus i ((2, lastBrane a) :: b) : CellItem L W CI OI OO).degree d +
            cutExponent d e (f ++ a ++ [(3, lastBrane (a ++ b))]) [])) •
        G (annulus i ((2, lastBrane a) :: b) ::
          cutItems disc 0 1 e (f ++ a ++ [(3, lastBrane (a ++ b))]) [] ++ [edge 2 3]) = 0 := by
  have hfa : ∀ z ∈ f ++ a, 4 ≤ z.1 := fun z hz => (List.mem_append.1 hz).elim (hf z) (ha z)
  have hlen : 1 ≤ (f ++ a).length := by
    have := List.length_pos_of_ne_nil ha0
    rw [List.length_append]; omega
  simp only [cutItems, wrapItems, lastBrane_append_singleton, List.cons_append, List.nil_append]
  rw [show f ++ a ++ [(3, lastBrane (a ++ b))] ++ [(1, lastBrane e)] =
      (f ++ a) ++ [(3, lastBrane (a ++ b)), (1, lastBrane e)] by simp,
    nest_exchange_start hG i hb hfa he hlen he2, smul_smul, ← sign_add]
  refine sign_smul_add_eq_zero ?_
  push_cast
  rw [cast_degree_annulus]
  simp only [cutExponent, wrapExponent, List.length_append, List.length_cons, List.length_nil]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (d : ZMod 2) = δ
  revert p k m r δ
  decide

include hG ha hb hc he hf in
/-- Two blocks around the marked point, the inner one not beginning the outer one. -/
theorem wrap_nested (ha0 : a ≠ []) (he0 : e ≠ []) (haf : 2 ≤ a.length + f.length) :
    sign K (wrapExponent a (b ++ c ++ e) f + wrapExponent ((2, lastBrane a) :: b) c e) •
        G (wrapItems i 0 1 ((2, lastBrane a) :: b) c e ++
          [disc (f ++ a ++ [(3, lastBrane (a ++ (b ++ c ++ e)))]), edge 2 3]) +
      sign K (wrapExponent (a ++ b) c (e ++ f) +
          ((annulus i ((2, lastBrane (a ++ b)) :: c) : CellItem L W CI OI OO).degree d +
            cutExponent d e (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]))) •
        G (annulus i ((2, lastBrane (a ++ b)) :: c) ::
          cutItems disc 0 1 e (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]) ++
            [edge 2 3]) = 0 := by
  have hfa : ∀ z ∈ f ++ a, 4 ≤ z.1 := fun z hz => (List.mem_append.1 hz).elim (hf z) (ha z)
  have hl₁ : lastBrane ((2, lastBrane a) :: b) = lastBrane (a ++ b) := by
    simpa using lastBrane_insert ha0 [] b 2
  have hl₂ : lastBrane ((2, lastBrane a) :: (b ++ c)) = lastBrane (a ++ b ++ c) := by
    simpa [List.append_assoc] using lastBrane_insert ha0 [] (b ++ c) 2
  have hl₃ : lastBrane (a ++ (b ++ c ++ e)) = lastBrane e := by
    rw [show a ++ (b ++ c ++ e) = (a ++ (b ++ c)) ++ e by simp, lastBrane_append he0]
  simp only [cutItems, wrapItems, hl₁, hl₂, hl₃, lastBrane_append ha0, List.cons_append,
    List.nil_append]
  rw [show e ++ (2, lastBrane a) :: b ++ [(1, lastBrane (a ++ b ++ c))] =
      e ++ (2, lastBrane a) :: (b ++ [(1, lastBrane (a ++ b ++ c))]) by simp,
    nest_exchange hG i hc he hb hfa, smul_smul, ← sign_add]
  refine sign_smul_add_eq_zero ?_
  push_cast
  rw [cast_degree_annulus]
  simp only [cutExponent, wrapExponent, degree, cellDim, detCount, List.length_append,
    List.length_cons, List.length_nil,
    Nat.cast_sub (show 3 ≤ f.length + a.length + 1 by omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (d : ZMod 2) = δ
  revert p k q m r δ
  decide

include hG ha hb hc hf in
/-- Two blocks around the marked point, the inner one beginning the outer one. -/
theorem wrap_nested_start (ha0 : a ≠ []) (hb0 : b ≠ []) (haf : 2 ≤ a.length + f.length) :
    sign K (wrapExponent a (b ++ c) f + wrapExponent ((2, lastBrane a) :: b) c []) •
        G (wrapItems i 0 1 ((2, lastBrane a) :: b) c [] ++
          [disc (f ++ a ++ [(3, lastBrane (a ++ (b ++ c)))]), edge 2 3]) +
      sign K (wrapExponent (a ++ b) c f +
          ((annulus i ((2, lastBrane (a ++ b)) :: c) : CellItem L W CI OI OO).degree d +
            cutExponent d (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]) [])) •
        G (annulus i ((2, lastBrane (a ++ b)) :: c) ::
          cutItems disc 0 1 (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]) [] ++
            [edge 2 3]) = 0 := by
  have hfa : ∀ z ∈ f ++ a, 4 ≤ z.1 := fun z hz => (List.mem_append.1 hz).elim (hf z) (ha z)
  have hl₁ : lastBrane ((2, lastBrane a) :: b) = lastBrane (a ++ b) := by
    simpa using lastBrane_insert ha0 [] b 2
  have hl₂ : lastBrane ((2, lastBrane a) :: (b ++ c)) = lastBrane (a ++ b ++ c) := by
    simpa [List.append_assoc] using lastBrane_insert ha0 [] (b ++ c) 2
  simp only [cutItems, wrapItems, hl₁, hl₂, lastBrane_append_singleton, lastBrane_append ha0,
    List.cons_append, List.nil_append]
  rw [← List.append_assoc a b c,
    show b ++ [(3, lastBrane (a ++ b ++ c))] ++ [(1, lastBrane a)] =
      b ++ [(3, lastBrane (a ++ b ++ c)), (1, lastBrane a)] by simp,
    nest_exchange_start hG i hc hb hfa (List.length_pos_of_ne_nil hb0)
      (by rw [List.length_append]; omega), smul_smul, ← sign_add]
  refine sign_smul_add_eq_zero ?_
  push_cast
  rw [cast_degree_annulus]
  simp only [cutExponent, wrapExponent, List.length_append, List.length_cons, List.length_nil]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (f.length : ZMod 2) = r, (d : ZMod 2) = δ
  revert p k q r δ
  decide

end Cases

open Classical

include hG in
/-- All terms in which one of two blocks contains the marked point give `0` in all. -/
theorem wrap_square (i : W) {w : List (ℕ × Option L)} (hw : ∀ z ∈ w, 4 ≤ z.1) :
    cutSum (fun P B R => if CutCond (fun _ => True) P B R then sign K (cutExponent 0 P B R) •
        wrapAgain (K := K) G i [disc (B ++ [(3, lastBrane P)]), edge 2 3]
          (P ++ (2, lastBrane B) :: R) else 0) w +
      cutSum (fun P M R => if WrapCond P M R then sign K (wrapExponent P M R) •
        (blockAgain (K := K) G i [disc (R ++ P ++ [(3, lastBrane (P ++ M))]), edge 2 3]
            ((2, lastBrane P) :: M) +
          wrapAgain (K := K) G i [disc (R ++ P ++ [(3, lastBrane (P ++ M))]), edge 2 3]
            ((2, lastBrane P) :: M) +
          childAgain (K := K) d G (annulus i ((2, lastBrane P) :: M))
            (R ++ P ++ [(3, lastBrane (P ++ M))])) else 0) w = 0 := by
  let A₁ : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M :=
    fun P B R a b c => if CutCond (fun _ => True) P B R ∧ WrapCond a b c then
      sign K (cutExponent 0 P B R + wrapExponent a b c) •
        G (wrapItems i 0 1 a b c ++ [disc (B ++ [(3, lastBrane P)]), edge 2 3]) else 0
  let A₂ : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M :=
    fun P N R a b c => if WrapCond P N R ∧ CutCond (fun _ => True) a b c then
      sign K (wrapExponent P N R + cutExponent 0 a b c) •
        G (cutItems (annulus i) 0 1 a b c ++
          [disc (R ++ P ++ [(3, lastBrane (P ++ N))]), edge 2 3]) else 0
  let A₃ : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M :=
    fun P N R a b c => if WrapCond P N R ∧ WrapCond a b c then
      sign K (wrapExponent P N R + wrapExponent a b c) •
        G (wrapItems i 0 1 a b c ++ [disc (R ++ P ++ [(3, lastBrane (P ++ N))]), edge 2 3]) else 0
  let C : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M :=
    fun P N R a b c => if WrapCond P N R ∧ CutCond (2 ≤ ·) a b c then
      sign K (wrapExponent P N R +
          ((annulus i ((2, lastBrane P) :: N) : CellItem L W CI OI OO).degree d +
            cutExponent d a b c)) •
        G (annulus i ((2, lastBrane P) :: N) :: cutItems disc 0 1 a b c ++ [edge 2 3]) else 0
  have hA₁ : ∀ P B R, (if CutCond (fun _ => True) P B R then sign K (cutExponent 0 P B R) •
      wrapAgain (K := K) G i [disc (B ++ [(3, lastBrane P)]), edge 2 3]
        (P ++ (2, lastBrane B) :: R) else 0) =
      cutSum (fun a b c => A₁ P B R a b (c ++ (2, lastBrane B) :: R)) P +
      wordSum (fun a b => wordSum (fun e f => A₁ P B R a (b ++ (2, lastBrane B) :: e) f) R) P +
      cutSum (fun a b c => A₁ P B R (P ++ (2, lastBrane B) :: a) b c) R := fun P B R => by
    rw [← cutSum_cons_middle fun a b c => A₁ P B R a b c]
    by_cases h : CutCond (fun _ => True) P B R
    · simp only [A₁, h, true_and, if_true, wrapAgain, cutSum, smul_wordSum, smul_ite, smul_zero,
        smul_smul, ← sign_add]
    · simp only [A₁, h, false_and, if_false, cutSum, wordSum_zero]
  have hW : ∀ P N R, (if WrapCond P N R then sign K (wrapExponent P N R) •
      (blockAgain (K := K) G i [disc (R ++ P ++ [(3, lastBrane (P ++ N))]), edge 2 3]
          ((2, lastBrane P) :: N) +
        wrapAgain (K := K) G i [disc (R ++ P ++ [(3, lastBrane (P ++ N))]), edge 2 3]
          ((2, lastBrane P) :: N) +
        childAgain (K := K) d G (annulus i ((2, lastBrane P) :: N))
          (R ++ P ++ [(3, lastBrane (P ++ N))])) else 0) =
      cutSum (fun a b c => A₂ P N R ((2, lastBrane P) :: a) b c) N +
      cutSum (fun a b c => A₃ P N R ((2, lastBrane P) :: a) b c) N +
      (cutSum (fun a b c => C P N R a b (c ++ P ++ [(3, lastBrane (P ++ N))])) R +
        wordSum (fun e f => wordSum (fun a b =>
          if a = [] then 0 else C P N R e (f ++ a) (b ++ [(3, lastBrane (P ++ N))])) P) R +
        cutSum (fun a b c => if a = [] then 0 else
          C P N R (R ++ a) b (c ++ [(3, lastBrane (P ++ N))])) P +
        (wordSum (fun e f => C P N R e (f ++ P ++ [(3, lastBrane (P ++ N))]) []) R +
          wordSum (fun a b => if a = [] then 0 else
            C P N R (R ++ a) (b ++ [(3, lastBrane (P ++ N))]) []) P)) := fun P N R => by
    have hz : ∀ (F : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M) h u,
        (∀ b c, F [] b c = 0) → cutSum F (h :: u) = cutSum (fun a b c => F (h :: a) b c) u :=
      fun F h u hF => by
        rw [cutSum, wordSum]
        simp only [hF, wordSum_zero, zero_add]
        rfl
    have hT : cutSum (fun a b c => C P N R a b c) (R ++ P ++ [(3, lastBrane (P ++ N))]) =
        cutSum (fun a b c => C P N R a b (c ++ [(3, lastBrane (P ++ N))])) (R ++ P) +
          wordSum (fun a b => C P N R a (b ++ [(3, lastBrane (P ++ N))]) []) (R ++ P) := by
      rw [cutSum_cons_middle]
      simp only [cutSum, wordSum, C]
      rw [if_neg fun h => Nat.not_succ_le_zero 1 h.2.2.1, add_zero]
    have hsum : (if WrapCond P N R then sign K (wrapExponent P N R) •
        (blockAgain (K := K) G i [disc (R ++ P ++ [(3, lastBrane (P ++ N))]), edge 2 3]
            ((2, lastBrane P) :: N) +
          wrapAgain (K := K) G i [disc (R ++ P ++ [(3, lastBrane (P ++ N))]), edge 2 3]
            ((2, lastBrane P) :: N) +
          childAgain (K := K) d G (annulus i ((2, lastBrane P) :: N))
            (R ++ P ++ [(3, lastBrane (P ++ N))])) else 0) =
        cutSum (fun a b c => A₂ P N R a b c) ((2, lastBrane P) :: N) +
          cutSum (fun a b c => A₃ P N R a b c) ((2, lastBrane P) :: N) +
          cutSum (fun a b c => C P N R a b c) (R ++ P ++ [(3, lastBrane (P ++ N))]) := by
      by_cases h : WrapCond P N R
      · simp only [A₂, A₃, C, h, true_and, if_true, blockAgain, wrapAgain, childAgain, cutSum,
          smul_add, smul_wordSum, smul_ite, smul_zero, smul_smul, ← sign_add]
      · simp only [A₂, A₃, C, h, false_and, if_false, cutSum, wordSum_zero, add_zero]
    rw [hsum, hz (fun a b c => A₂ P N R a b c) _ _ fun b c => if_neg fun h => h.2.1 rfl,
      hz (fun a b c => A₃ P N R a b c) _ _ fun b c => if_neg fun h => h.2.1 rfl, hT]
    simp only [cutSum, wordSum_append, wordSum_add]
    congr 3
    refine wordSum_congr fun a y _ => ?_
    split_ifs <;> simp [wordSum_zero]
  simp only [hA₁, hW, cutSum_add]
  rw [(cutSum_congr fun P B R _ => cutSum_congr fun a b c h' => by
      rw [List.append_assoc a b c, h']).trans (cutSum_cutSum_left
    (fun a b c B R => A₁ (a ++ b ++ c) B R a b (c ++ (2, lastBrane B) :: R)) w)]
  rw [(cutSum_congr fun P B R _ => wordSum_congr fun a b hab => wordSum_congr fun e f hef => by
      rw [← hab, ← hef]).trans (cutSum_wordSum_wordSum (fun a b c e f =>
        A₁ (a ++ b) c (e ++ f) a (b ++ (2, lastBrane c) :: e) f) w)]
  rw [show cutSum (fun P B R => cutSum (fun a b c =>
      A₁ P B R (P ++ (2, lastBrane B) :: a) b c) R) w = fiveSum (fun a b c e f =>
        A₁ a b (c ++ e ++ f) (a ++ (2, lastBrane b) :: c) e f) w from
    cutSum_congr fun P B R _ => cutSum_congr fun a b c h' => by
      simp only [List.append_assoc a b c, h']]
  rw [(cutSum_congr fun P N R _ => cutSum_congr fun b c e h' => by
      rw [List.append_assoc b c e, h']).trans (cutSum_cutSum_middle (fun a b c e f =>
        A₂ a (b ++ c ++ e) f ((2, lastBrane a) :: b) c e) w)]
  rw [(cutSum_congr fun P N R _ => cutSum_congr fun b c e h' => by
      rw [List.append_assoc b c e, h']).trans (cutSum_cutSum_middle (fun a b c e f =>
        A₃ a (b ++ c ++ e) f ((2, lastBrane a) :: b) c e) w)]
  rw [show cutSum (fun P N R => cutSum (fun a b c =>
      C P N R a b (c ++ P ++ [(3, lastBrane (P ++ N))])) R) w = fiveSum (fun a b c e f =>
        C a b (c ++ e ++ f) c e (f ++ a ++ [(3, lastBrane (a ++ b))])) w from
    cutSum_congr fun P N R _ => cutSum_congr fun a b c h' => by
      simp only [List.append_assoc a b c, h']]
  rw [(cutSum_congr fun P N R _ => ((wordSum_comm (fun e f a b => if a = [] then 0 else
      C P N R e (f ++ a) (b ++ [(3, lastBrane (P ++ N))])) R P).trans
        (wordSum_congr fun a b hab => wordSum_congr fun e f hef => by
          rw [← hab, ← hef]))).trans (cutSum_wordSum_wordSum (fun a b c e f => if a = [] then 0
        else C (a ++ b) c (e ++ f) e (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))])) w)]
  rw [(cutSum_congr fun P N R _ => cutSum_congr fun a b c h' => by
      rw [List.append_assoc a b c, h']).trans (cutSum_cutSum_left (fun a b c e f =>
        if a = [] then 0 else C (a ++ b ++ c) e f (f ++ a) b
          (c ++ [(3, lastBrane (a ++ b ++ c ++ e))])) w)]
  rw [(cutSum_congr fun P N R _ => wordSum_congr fun e f hef => by rw [← hef]).trans
    (cutSum_wordSum_right (fun a b e f =>
      C a b (e ++ f) e (f ++ a ++ [(3, lastBrane (a ++ b))]) []) w)]
  rw [(cutSum_congr fun P N R _ => wordSum_congr fun a b hab => by rw [← hab]).trans
    (cutSum_wordSum_left (fun a b c f => if a = [] then 0 else
      C (a ++ b) c f (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]) []) w)]
  simp only [← fiveSum_add]
  refine fiveSum_eq_zero fun a b c e f habc => ?_
  have hmem : ∀ z ∈ a ++ (b ++ (c ++ (e ++ f))), 4 ≤ z.1 := habc ▸ hw
  simp only [List.mem_append] at hmem
  have ha : ∀ z ∈ a, 4 ≤ z.1 := fun z hz => hmem z (.inl hz)
  have hb : ∀ z ∈ b, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inl hz))
  have hc : ∀ z ∈ c, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inr (.inl hz)))
  have he : ∀ z ∈ e, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inr (.inr (.inl hz))))
  have hf : ∀ z ∈ f, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inr (.inr (.inr hz))))
  have hstar : A₁ (a ++ b) c (e ++ f) a (b ++ (2, lastBrane c) :: e) f +
      A₂ a (b ++ c ++ e) f ((2, lastBrane a) :: b) c e = 0 := by
    simp only [A₁, A₂]
    by_cases h : a ≠ [] ∧ 2 ≤ a.length + f.length ∧ 2 ≤ c.length
    · obtain ⟨ha0, haf, hc2⟩ := h
      rw [if_pos ⟨⟨by simp [ha0], hc2, trivial⟩, ha0, haf⟩,
        if_pos ⟨⟨ha0, haf⟩, by simp, hc2, trivial⟩]
      exact wrap_star hG i ha hb hc he hf ha0 haf hc2
    · rw [if_neg, if_neg, add_zero]
      · rintro ⟨⟨ha0, haf⟩, -, hc2, -⟩
        exact h ⟨ha0, haf, hc2⟩
      · rintro ⟨⟨-, hc2, -⟩, ha0, haf⟩
        exact h ⟨ha0, haf, hc2⟩
  have hleft : A₁ a b (c ++ e ++ f) (a ++ (2, lastBrane b) :: c) e f +
      (if a = [] then 0 else C (a ++ b ++ c) e f (f ++ a) b
        (c ++ [(3, lastBrane (a ++ b ++ c ++ e))])) = 0 := by
    simp only [A₁, C]
    by_cases h : a ≠ [] ∧ 2 ≤ b.length
    · obtain ⟨ha0, hb2⟩ := h
      have := List.length_pos_of_ne_nil ha0
      rw [if_neg ha0, if_pos ⟨⟨ha0, hb2, trivial⟩, by simp, by simp; omega⟩,
        if_pos ⟨⟨by simp [ha0], by simp; omega⟩, by simp [ha0], hb2, by simp; omega⟩]
      exact wrap_inner_left hG i ha hb hc he hf ha0 hb2
    · rw [if_neg fun h' => h ⟨h'.1.1, h'.1.2.1⟩, zero_add]
      split_ifs with ha0 h'
      · rfl
      · exact absurd ⟨ha0, h'.2.2.1⟩ h
      · rfl
  have hright : A₁ (a ++ b ++ c) e f a b (c ++ (2, lastBrane e) :: f) +
      (C a b (c ++ e ++ f) c e (f ++ a ++ [(3, lastBrane (a ++ b))]) +
        if c = [] then C a b (e ++ f) e (f ++ a ++ [(3, lastBrane (a ++ b))]) [] else 0) = 0 := by
    simp only [A₁, C]
    by_cases h : a ≠ [] ∧ 2 ≤ e.length
    · obtain ⟨ha0, he2⟩ := h
      have := List.length_pos_of_ne_nil ha0
      rw [if_pos ⟨⟨by simp [ha0], he2, trivial⟩, ha0, by simp; omega⟩]
      by_cases hc0 : c = []
      · subst hc0
        rw [if_neg (fun h => h.2.1 rfl), if_pos rfl, zero_add,
          if_pos ⟨⟨ha0, by simp; omega⟩, List.ne_nil_of_length_pos (by omega),
            by simp; omega, by simpa using he2⟩]
        simpa using wrap_inner_start hG i ha hb he hf ha0 he2
      · rw [if_neg hc0, add_zero, if_pos ⟨⟨ha0, by simp; omega⟩, hc0, he2, by simp; omega⟩]
        exact wrap_inner_right hG i ha hb hc he hf hc0 he2
    · rw [if_neg fun h' => h ⟨h'.2.1, h'.1.2.1⟩, if_neg fun h' => h ⟨h'.1.1, h'.2.2.1⟩,
        zero_add, zero_add]
      split_ifs with hc0 h'
      · exact absurd ⟨h'.1.1, by simpa using h'.2.2.2⟩ h
      · rfl
      · rfl
  have hnest : A₃ a (b ++ c ++ e) f ((2, lastBrane a) :: b) c e +
      ((if a = [] then 0 else
          C (a ++ b) c (e ++ f) e (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))])) +
        if e = [] then (if a = [] then 0 else
          C (a ++ b) c f (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]) []) else 0) = 0 := by
    simp only [A₃, C]
    by_cases h : a ≠ [] ∧ 2 ≤ a.length + f.length ∧ 1 ≤ b.length + e.length
    · obtain ⟨ha0, haf, hbe⟩ := h
      rw [if_pos ⟨⟨ha0, haf⟩, by simp, by simp; omega⟩, if_neg ha0, if_neg ha0]
      by_cases he0 : e = []
      · subst he0
        have hb0 : b ≠ [] := fun h => by simp [h] at hbe
        rw [if_neg (fun h => h.2.1 rfl), if_pos rfl, zero_add,
          if_pos ⟨⟨by simp [ha0], by simp; omega⟩, by simp [ha0],
            by simpa using Nat.one_le_iff_ne_zero.2 (by simpa using hb0), by simp; omega⟩]
        simpa using wrap_nested_start hG i ha hb hc hf ha0 hb0 haf
      · rw [if_neg he0, add_zero,
          if_pos ⟨⟨by simp [ha0], by simp; omega⟩, he0, by simp; omega, by simp; omega⟩]
        exact wrap_nested hG i ha hb hc he hf ha0 he0 haf
    · rw [if_neg, zero_add]
      · split_ifs with h1 h2 h3 h4 <;>
          first
          | (simp only [add_zero, zero_add]; done)
          | exact absurd ⟨‹_›, by simp [CutCond] at *; omega, by simp [CutCond] at *; omega⟩ h
      · rintro ⟨⟨ha0, haf⟩, -, hbe⟩
        simp only [List.length_cons] at hbe
        exact h ⟨ha0, haf, by omega⟩
  calc _ = (A₁ (a ++ b) c (e ++ f) a (b ++ (2, lastBrane c) :: e) f +
        A₂ a (b ++ c ++ e) f ((2, lastBrane a) :: b) c e) +
      (A₁ a b (c ++ e ++ f) (a ++ (2, lastBrane b) :: c) e f +
        if a = [] then 0 else C (a ++ b ++ c) e f (f ++ a) b
          (c ++ [(3, lastBrane (a ++ b ++ c ++ e))])) +
      (A₁ (a ++ b ++ c) e f a b (c ++ (2, lastBrane e) :: f) +
        (C a b (c ++ e ++ f) c e (f ++ a ++ [(3, lastBrane (a ++ b))]) +
          if c = [] then C a b (e ++ f) e (f ++ a ++ [(3, lastBrane (a ++ b))]) [] else 0)) +
      (A₃ a (b ++ c ++ e) f ((2, lastBrane a) :: b) c e +
        ((if a = [] then 0 else
            C (a ++ b) c (e ++ f) e (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))])) +
          if e = [] then (if a = [] then 0 else
            C (a ++ b) c f (f ++ a) (b ++ [(3, lastBrane (a ++ b ++ c))]) []) else 0)) := by abel
    _ = 0 := by rw [hstar, hleft, hright, hnest, add_zero, add_zero, add_zero]

end ChainFactorization.CellItem
