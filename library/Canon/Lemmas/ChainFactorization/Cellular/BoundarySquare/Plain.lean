/-
Degenerating a component twice, the blocks away from the marked point.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.SplitSum

/-!
# Degenerating a component twice

A component with word `w` loses two blocks: side by side, in two orders, or one inside the other,
the inner block first or last.  In a function of lists of items that is invariant under renaming
the new slots, exchange, rotation and reversal with their signs the two ways cancel.  This file
treats blocks that do not contain the first slot, for discs and annuli at once.

## Main results

* `ChainFactorization.CellItem.sign_add`
* `ChainFactorization.CellItem.plain_square`
-/

universe u v w

namespace ChainFactorization.CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M]

/-- The sign `(-1)^e` as a scalar. -/
abbrev sign (K : Type v) [CommRing K] (e : ℤ) : K := ((e.negOnePow : ℤ) : K)

theorem sign_add (a b : ℤ) : sign K (a + b) = sign K a * sign K b := by
  simp [sign, Int.negOnePow_add]

/-- Signs of exponents of the same parity are equal. -/
theorem sign_congr {a b : ℤ} (h : (a : ZMod 2) = b) : sign K a = sign K b := by
  rw [sign, sign, (Int.negOnePow_eq_iff b a).2 (even_iff_two_dvd.2 ?_)]
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub a b 2).1 h

/-- A function of lists of items that sees neither the names of the slots below `4`, nor, up to
the signs of the relations, the order of items, the first slot of a disc or the direction of an
edge. -/
structure IsLocalInvariant (d : ℤ) (G : List (CellItem L W CI OI OO) → M) : Prop where
  rename : ∀ (f : Equiv.Perm ℕ), (∀ n, 4 ≤ n → f n = n) → ∀ l, G (l.map (mapSlots f)) = G l
  exchange : ∀ A x y B, G (A ++ x :: y :: B) =
    sign K (x.degree d * y.degree d) • G (A ++ y :: x :: B)
  rotate : ∀ A h t B, G (A ++ disc (h :: t) :: B) =
    sign K ((h :: t).length - 3 : ℕ) • G (A ++ disc (t ++ [h]) :: B)
  reverse : ∀ A a b B, G (A ++ edge a b :: B) = sign K d • G (A ++ edge b a :: B)

/-- The condition on a cut by which a block leaves, `κ` saying how much must stay. -/
def CutCond (κ : ℕ → Prop) {E : Type*} (P B R : List E) : Prop :=
  P ≠ [] ∧ 2 ≤ B.length ∧ κ (P.length + R.length)

/-- The exponent of a cut by which a block leaves a component whose cell dimension has the
parity of `ε + 1 +` its number of slots. -/
def cutExponent (ε : ℤ) {E : Type*} (P B R : List E) : ℤ :=
  (P.length : ℤ) + B.length * (R.length + 1) + ε * B.length

/-- The component that stays and the new disc, at the new slots `a` and `b`. -/
def cutItems (mk : List (ℕ × Option L) → CellItem L W CI OI OO) (a b : ℕ)
    (P B R : List (ℕ × Option L)) : List (CellItem L W CI OI OO) :=
  [mk (P ++ (a, lastBrane B) :: R), disc (B ++ [(b, lastBrane P)]), edge a b]

open Classical in
/-- A block leaves, then another leaves the component that stayed. -/
noncomputable def plainAgain (ε : ℤ) (κ : ℕ → Prop)
    (mk : List (ℕ × Option L) → CellItem L W CI OI OO)
    (G : List (CellItem L W CI OI OO) → M) (P B R : List (ℕ × Option L)) : M :=
  cutSum (fun P' B' R' => if CutCond κ P' B' R' then sign K (cutExponent ε P' B' R') •
    G (cutItems mk 0 1 P' B' R' ++ [disc (B ++ [(3, lastBrane P)]), edge 2 3]) else 0)
    (P ++ (2, lastBrane B) :: R)

open Classical in
/-- A block leaves, then a block leaves the new disc. -/
noncomputable def childAgain (d : ℤ) (G : List (CellItem L W CI OI OO) → M)
    (x : CellItem L W CI OI OO) (C : List (ℕ × Option L)) : M :=
  sign K (x.degree d) • cutSum (fun P' B' R' => if CutCond (2 ≤ ·) P' B' R' then
    sign K (cutExponent d P' B' R') • G (x :: cutItems disc 0 1 P' B' R' ++ [edge 2 3]) else 0) C

variable {d ε : ℤ} {κ : ℕ → Prop} {mk : List (ℕ × Option L) → CellItem L W CI OI OO}
  {G : List (CellItem L W CI OI OO) → M}

theorem lastBrane_append {u v : List (ℕ × Option L)} (hv : v ≠ []) :
    lastBrane (u ++ v) = lastBrane v := by
  simp [lastBrane, List.getLast?_append_of_ne_nil u hv]

theorem lastBrane_append_singleton (u : List (ℕ × Option L)) (z : ℕ × Option L) :
    lastBrane (u ++ [z]) = z.2 := by
  simp [lastBrane]

/-- Renaming the two pairs of new slots into each other fixes the old slots. -/
theorem map_eq_self {f : ℕ → ℕ} (hf : ∀ n, 4 ≤ n → f n = n) {w : List (ℕ × Option L)}
    (hw : ∀ z ∈ w, 4 ≤ z.1) : w.map (Prod.map f id) = w := by
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun z hz => Prod.ext (hf z.1 (hw z hz)) rfl

/-- The exchange `0 ↔ 2`, `1 ↔ 3` of the two pairs of new slots. -/
def swapPairs : Equiv.Perm ℕ := Equiv.swap 0 2 * Equiv.swap 1 3

theorem swapPairs_apply : swapPairs 0 = 2 ∧ swapPairs 1 = 3 ∧ swapPairs 2 = 0 ∧ swapPairs 3 = 1 ∧
    ∀ n, 4 ≤ n → swapPairs n = n := by
  refine ⟨rfl, rfl, rfl, rfl, fun n hn => ?_⟩
  rw [swapPairs, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (show n ≠ 1 by omega) (show n ≠ 3 by omega),
    Equiv.swap_apply_of_ne_of_ne (show n ≠ 0 by omega) (show n ≠ 2 by omega)]

theorem mapSlots_disc (f : ℕ → ℕ) (u : List (ℕ × Option L)) :
    (disc u : CellItem L W CI OI OO).mapSlots f = disc (u.map (Prod.map f id)) :=
  rfl

theorem mapSlots_edge (f : ℕ → ℕ) (a b : ℕ) :
    (edge a b : CellItem L W CI OI OO).mapSlots f = edge (f a) (f b) :=
  rfl

/-- A disc with at least three slots has this parity of degree. -/
theorem sign_degree_disc (d : ℤ) {u : List (ℕ × Option L)} (hu : 3 ≤ u.length) :
    sign K ((disc u : CellItem L W CI OI OO).degree d) = sign K ((u.length : ℤ) + d + 1) :=
  sign_congr <| by
    simp only [degree, cellDim, detCount, Nat.cast_sub hu]
    push_cast
    generalize (u.length : ZMod 2) = n, (d : ZMod 2) = δ
    revert n δ
    decide

section Star

variable (hG : IsLocalInvariant (K := K) d G)
  (hmap : ∀ f u, (mk u).mapSlots f = mk (u.map (Prod.map f id)))

include hG hmap in
/-- Two blocks side by side: the two orders cancel. -/
theorem star_cancel {a b c e f : List (ℕ × Option L)} (ha : ∀ z ∈ a, 4 ≤ z.1)
    (hb : ∀ z ∈ b, 4 ≤ z.1) (hc : ∀ z ∈ c, 4 ≤ z.1) (he : ∀ z ∈ e, 4 ≤ z.1)
    (hf : ∀ z ∈ f, 4 ≤ z.1) (hb2 : 2 ≤ b.length) (he2 : 2 ≤ e.length) :
    sign K (cutExponent ε (a ++ b ++ c) e f + cutExponent ε a b (c ++ (2, lastBrane e) :: f)) •
        G (cutItems mk 0 1 a b (c ++ (2, lastBrane e) :: f) ++
          [disc (e ++ [(3, lastBrane (a ++ b ++ c))]), edge 2 3]) +
      sign K (cutExponent ε a b (c ++ e ++ f) +
          cutExponent ε (a ++ (2, lastBrane b) :: c) e f) •
        G (cutItems mk 0 1 (a ++ (2, lastBrane b) :: c) e f ++
          [disc (b ++ [(3, lastBrane a)]), edge 2 3]) = 0 := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
  have hb0 : b ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlab : lastBrane (a ++ (2, lastBrane b) :: c) = lastBrane (a ++ b ++ c) := by
    rcases List.eq_nil_or_concat c with rfl | ⟨c', z, rfl⟩
    · rw [lastBrane_append_singleton, List.append_nil, lastBrane_append hb0]
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc, ← List.append_assoc,
        lastBrane_append_singleton, lastBrane_append_singleton]
  -- rename the second term, then exchange the two new components with their edges
  rw [← hG.rename swapPairs s4 (cutItems mk 0 1 (a ++ (2, lastBrane b) :: c) e f ++ _)]
  simp only [cutItems, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hmap,
    mapSlots_disc, mapSlots_edge, List.map_append, Prod.map_apply, id_eq, s0, s1, s2, s3,
    map_eq_self s4 ha,
    map_eq_self s4 hb, map_eq_self s4 hc, map_eq_self s4 he, map_eq_self s4 hf, hlab,
    List.append_assoc]
  have e1 := hG.exchange [mk (a ++ (0, lastBrane b) :: (c ++ (2, lastBrane e) :: f)),
    disc (e ++ [(3, lastBrane (a ++ (b ++ c)))])] (edge 2 3) (disc (b ++ [(1, lastBrane a)]))
    [edge 0 1]
  have e2 := hG.exchange [mk (a ++ (0, lastBrane b) :: (c ++ (2, lastBrane e) :: f))]
    (disc (e ++ [(3, lastBrane (a ++ (b ++ c)))])) (disc (b ++ [(1, lastBrane a)]))
    [edge 2 3, edge 0 1]
  have e3 := hG.exchange [mk (a ++ (0, lastBrane b) :: (c ++ (2, lastBrane e) :: f)),
    disc (b ++ [(1, lastBrane a)]), disc (e ++ [(3, lastBrane (a ++ (b ++ c)))])]
    (edge 2 3) (edge 0 1) []
  have e4 := hG.exchange [mk (a ++ (0, lastBrane b) :: (c ++ (2, lastBrane e) :: f)),
    disc (b ++ [(1, lastBrane a)])] (disc (e ++ [(3, lastBrane (a ++ (b ++ c)))])) (edge 0 1)
    [edge 2 3]
  simp only [List.cons_append, List.nil_append] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  simp only [smul_smul, ← sign_add, ← add_smul]
  convert zero_smul K (G _) using 2
  rw [add_eq_zero_iff_eq_neg, show (∀ x : K, -x = sign K 1 * x) from fun x => by simp [sign],
    ← sign_add]
  refine sign_congr ?_
  simp only [cutExponent, degree, cellDim, detCount, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_sub (show 3 ≤ b.length + 1 by omega),
    Nat.cast_sub (show 3 ≤ e.length + 1 by omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (ε : ZMod 2) = t, (d : ZMod 2) = δ
  revert p k q m r t δ
  decide

variable (hdeg : ∀ u : List (ℕ × Option L), κ (u.length - 1) →
  sign K ((mk u).degree d) = sign K ((u.length : ℤ) + ε + 1))

include hG hmap hdeg in
/-- One block inside another, and not at the beginning of it: the two orders cancel. -/
theorem chain_cancel {a b c e f : List (ℕ × Option L)} (ha : ∀ z ∈ a, 4 ≤ z.1)
    (hb : ∀ z ∈ b, 4 ≤ z.1) (hc : ∀ z ∈ c, 4 ≤ z.1) (he : ∀ z ∈ e, 4 ≤ z.1)
    (hf : ∀ z ∈ f, 4 ≤ z.1) (hb0 : b ≠ []) (hc2 : 2 ≤ c.length) (hκ : κ (a.length + f.length)) :
    sign K (cutExponent ε (a ++ b) c (e ++ f) +
        cutExponent ε a (b ++ (2, lastBrane c) :: e) f) •
        G (cutItems mk 0 1 a (b ++ (2, lastBrane c) :: e) f ++
          [disc (c ++ [(3, lastBrane (a ++ b))]), edge 2 3]) +
      sign K (cutExponent ε a (b ++ c ++ e) f +
          ((mk (a ++ (2, lastBrane (b ++ c ++ e)) :: f)).degree d +
            cutExponent d b c (e ++ [(3, lastBrane a)]))) •
        G (mk (a ++ (2, lastBrane (b ++ c ++ e)) :: f) ::
          cutItems disc 0 1 b c (e ++ [(3, lastBrane a)]) ++ [edge 2 3]) = 0 := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
  have hc0 : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlab : lastBrane (b ++ (2, lastBrane c) :: e) = lastBrane (b ++ c ++ e) := by
    rcases List.eq_nil_or_concat e with rfl | ⟨e', z, rfl⟩
    · rw [lastBrane_append_singleton, List.append_nil, lastBrane_append hc0]
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc, ← List.append_assoc,
        lastBrane_append_singleton, lastBrane_append_singleton]
  rw [sign_add (cutExponent ε a _ f), sign_add ((mk _).degree d), hdeg _ (by simpa using hκ)]
  rw [← hG.rename swapPairs s4 (cutItems mk 0 1 a (b ++ (2, lastBrane c) :: e) f ++ _)]
  simp only [cutItems, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hmap,
    mapSlots_disc, mapSlots_edge, List.map_append, Prod.map_apply, id_eq, s0, s1, s2, s3,
    map_eq_self s4 ha,
    map_eq_self s4 hb, map_eq_self s4 hc, map_eq_self s4 he, map_eq_self s4 hf, hlab,
    lastBrane_append hb0, List.append_assoc]
  have e1 := hG.exchange [mk (a ++ (2, lastBrane (b ++ (c ++ e))) :: f),
    disc (b ++ (0, lastBrane c) :: (e ++ [(3, lastBrane a)]))] (edge 2 3)
    (disc (c ++ [(1, lastBrane b)])) [edge 0 1]
  have e2 := hG.exchange [mk (a ++ (2, lastBrane (b ++ (c ++ e))) :: f),
    disc (b ++ (0, lastBrane c) :: (e ++ [(3, lastBrane a)])),
    disc (c ++ [(1, lastBrane b)])] (edge 2 3) (edge 0 1) []
  simp only [List.cons_append, List.nil_append] at e1 e2
  rw [e1, e2]
  simp only [smul_smul, ← sign_add, ← add_smul]
  convert zero_smul K (G _) using 2
  rw [add_eq_zero_iff_eq_neg, show (∀ x : K, -x = sign K 1 * x) from fun x => by simp [sign],
    ← sign_add]
  refine sign_congr ?_
  simp only [cutExponent, degree, cellDim, detCount, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_sub (show 3 ≤ c.length + 1 by omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (ε : ZMod 2) = t, (d : ZMod 2) = δ
  revert p k q m r t δ
  decide

include hG hmap hdeg in
/-- One block at the beginning of another: the two orders cancel. -/
theorem chain_cancel_start {a c e f : List (ℕ × Option L)} (ha : ∀ z ∈ a, 4 ≤ z.1)
    (hc : ∀ z ∈ c, 4 ≤ z.1) (he : ∀ z ∈ e, 4 ≤ z.1)
    (hf : ∀ z ∈ f, 4 ≤ z.1) (hc2 : 2 ≤ c.length) (he0 : e ≠ [])
    (hκ : κ (a.length + f.length)) :
    sign K (cutExponent ε a c (e ++ f) + cutExponent ε a ((2, lastBrane c) :: e) f) •
        G (cutItems mk 0 1 a ((2, lastBrane c) :: e) f ++
          [disc (c ++ [(3, lastBrane a)]), edge 2 3]) +
      sign K (cutExponent ε a (c ++ e) f +
          ((mk (a ++ (2, lastBrane (c ++ e)) :: f)).degree d +
            cutExponent d c (e ++ [(3, lastBrane a)]) [])) •
        G (mk (a ++ (2, lastBrane (c ++ e)) :: f) ::
          cutItems disc 0 1 c (e ++ [(3, lastBrane a)]) [] ++ [edge 2 3]) = 0 := by
  have hlab : lastBrane ((2, lastBrane c) :: e) = lastBrane (c ++ e) := by
    rw [← List.singleton_append, lastBrane_append he0, lastBrane_append he0]
  let σ : Equiv.Perm ℕ := Equiv.swap 0 1 * swapPairs
  obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
  have t0 : σ 0 = 2 := by simp [σ, s0, Equiv.swap_apply_def]
  have t1 : σ 1 = 3 := by simp [σ, s1, Equiv.swap_apply_def]
  have t2 : σ 2 = 1 := by simp [σ, s2]
  have t3 : σ 3 = 0 := by simp [σ, s3]
  have t4 : ∀ n, 4 ≤ n → σ n = n := fun n hn => by
    simp [σ, s4 n hn, Equiv.swap_apply_of_ne_of_ne (show n ≠ 0 by omega) (show n ≠ 1 by omega)]
  rw [sign_add (cutExponent ε a _ f), sign_add ((mk _).degree d), hdeg _ (by simpa using hκ)]
  rw [← hG.rename σ t4 (cutItems mk 0 1 a ((2, lastBrane c) :: e) f ++ _)]
  simp only [cutItems, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hmap,
    mapSlots_disc, mapSlots_edge, List.map_append, Prod.map_apply, id_eq, t0, t1, t2, t3,
    map_eq_self t4 ha,
    map_eq_self t4 hc, map_eq_self t4 he, map_eq_self t4 hf, hlab, lastBrane_append_singleton,
    List.append_assoc]
  have e1 := hG.rotate [mk (a ++ (2, lastBrane (c ++ e)) :: f)] (1, lastBrane c)
    (e ++ [(3, lastBrane a)]) [edge 2 3, disc (c ++ [(0, lastBrane a)]), edge 1 0]
  have e2 := hG.exchange [mk (a ++ (2, lastBrane (c ++ e)) :: f),
    disc (e ++ [(3, lastBrane a), (1, lastBrane c)])] (edge 2 3)
    (disc (c ++ [(0, lastBrane a)])) [edge 1 0]
  have e3 := hG.exchange [mk (a ++ (2, lastBrane (c ++ e)) :: f)]
    (disc (e ++ [(3, lastBrane a), (1, lastBrane c)])) (disc (c ++ [(0, lastBrane a)]))
    [edge 2 3, edge 1 0]
  have e4 := hG.reverse [mk (a ++ (2, lastBrane (c ++ e)) :: f),
    disc (c ++ [(0, lastBrane a)]), disc (e ++ [(3, lastBrane a), (1, lastBrane c)]), edge 2 3]
    1 0 []
  have e5 := hG.exchange [mk (a ++ (2, lastBrane (c ++ e)) :: f),
    disc (c ++ [(0, lastBrane a)]), disc (e ++ [(3, lastBrane a), (1, lastBrane c)])]
    (edge 2 3) (edge 0 1) []
  simp only [List.cons_append, List.nil_append, List.append_assoc] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]
  simp only [smul_smul, ← sign_add, ← add_smul]
  convert zero_smul K (G _) using 2
  rw [add_eq_zero_iff_eq_neg, show (∀ x : K, -x = sign K 1 * x) from fun x => by simp [sign],
    ← sign_add]
  refine sign_congr ?_
  simp only [cutExponent, degree, cellDim, detCount, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_sub (show 3 ≤ c.length + 1 by omega),
    Nat.cast_sub (show 3 ≤ e.length + (0 + 1) + 1 by
      have := List.length_pos_of_ne_nil he0; omega)]
  push_cast
  generalize (a.length : ZMod 2) = p, (c.length : ZMod 2) = q,
    (e.length : ZMod 2) = m, (f.length : ZMod 2) = r, (ε : ZMod 2) = t, (d : ZMod 2) = δ
  revert p q m r t δ
  decide

end Star

section Square

variable (hG : IsLocalInvariant (K := K) d G)
  (hmap : ∀ f u, (mk u).mapSlots f = mk (u.map (Prod.map f id)))
  (hdeg : ∀ u : List (ℕ × Option L), κ (u.length - 1) →
    sign K ((mk u).degree d) = sign K ((u.length : ℤ) + ε + 1))
  (hmono : ∀ {i j : ℕ}, i ≤ j → κ i → κ j)

open Classical

include hG hmap hdeg hmono in
/-- Taking two blocks away from the marked point gives `0` in all. -/
theorem plain_square {w : List (ℕ × Option L)} (hw : ∀ z ∈ w, 4 ≤ z.1) :
    cutSum (fun P B R => if CutCond κ P B R then sign K (cutExponent ε P B R) •
      (plainAgain (K := K) ε κ mk G P B R + childAgain (K := K) d G
        (mk (P ++ (2, lastBrane B) :: R)) (B ++ [(3, lastBrane P)])) else 0) w = 0 := by
  let A : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M :=
    fun P B R a b c => if CutCond κ P B R ∧ CutCond κ a b c then
      sign K (cutExponent ε P B R + cutExponent ε a b c) •
        G (cutItems mk 0 1 a b c ++ [disc (B ++ [(3, lastBrane P)]), edge 2 3]) else 0
  let C : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) →
      List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M :=
    fun P B R a b c => if CutCond κ P B R ∧ CutCond (2 ≤ ·) a b c then
      sign K (cutExponent ε P B R + ((mk (P ++ (2, lastBrane B) :: R)).degree d +
        cutExponent d a b c)) •
        G (mk (P ++ (2, lastBrane B) :: R) :: cutItems disc 0 1 a b c ++ [edge 2 3]) else 0
  have hA : ∀ P B R, (if CutCond κ P B R then sign K (cutExponent ε P B R) •
      plainAgain (K := K) ε κ mk G P B R else 0) =
      cutSum (fun a b c => A P B R a b c) (P ++ (2, lastBrane B) :: R) := fun P B R => by
    by_cases h : CutCond κ P B R
    · simp only [A, h, true_and, if_true, plainAgain, cutSum, smul_wordSum, smul_ite, smul_zero,
        smul_smul, ← sign_add]
    · simp only [A, h, false_and, if_false, cutSum, wordSum_zero]
  have hC : ∀ P B R, (if CutCond κ P B R then sign K (cutExponent ε P B R) •
      childAgain (K := K) d G (mk (P ++ (2, lastBrane B) :: R)) (B ++ [(3, lastBrane P)]) else 0) =
      cutSum (fun a b c => C P B R a b c) (B ++ [(3, lastBrane P)]) := fun P B R => by
    by_cases h : CutCond κ P B R
    · simp only [C, h, true_and, if_true, childAgain, cutSum, smul_wordSum, smul_ite, smul_zero,
        smul_smul, ← sign_add]
    · simp only [C, h, false_and, if_false, cutSum, wordSum_zero]
  have hC0 : ∀ P B R, cutSum (fun a b c => C P B R (B ++ (3, lastBrane P) :: a) b c) [] = 0 :=
    fun P B R => by
      simp only [cutSum, wordSum, C]
      exact if_neg fun h => Nat.not_succ_le_zero 1 h.2.2.1
  have hsplit : ∀ P B R, (if CutCond κ P B R then sign K (cutExponent ε P B R) •
      (plainAgain (K := K) ε κ mk G P B R + childAgain (K := K) d G
        (mk (P ++ (2, lastBrane B) :: R)) (B ++ [(3, lastBrane P)])) else 0) =
      (cutSum (fun a b c => A P B R a b (c ++ (2, lastBrane B) :: R)) P +
        cutSum (fun a b c => A P B R (P ++ (2, lastBrane B) :: a) b c) R +
        wordSum (fun a b => wordSum (fun e f => A P B R a (b ++ (2, lastBrane B) :: e) f) R) P) +
      (cutSum (fun a b c => C P B R a b (c ++ [(3, lastBrane P)])) B +
        wordSum (fun a b => C P B R a (b ++ [(3, lastBrane P)]) []) B) := fun P B R => by
    rw [show ∀ x y : M, (if CutCond κ P B R then sign K (cutExponent ε P B R) • (x + y) else 0) =
        (if CutCond κ P B R then sign K (cutExponent ε P B R) • x else 0) +
          (if CutCond κ P B R then sign K (cutExponent ε P B R) • y else 0) from fun x y => by
      split_ifs <;> simp [smul_add], hA, hC, cutSum_cons_middle, cutSum_cons_middle, hC0, add_zero]
    simp only [wordSum]
    abel
  simp only [hsplit, cutSum_add]
  rw [(cutSum_congr fun P B R _ => cutSum_congr fun a b c h' => by
      rw [List.append_assoc a b c, h']).trans (cutSum_cutSum_left
    (fun a b c B R => A (a ++ b ++ c) B R a b (c ++ (2, lastBrane B) :: R)) w)]
  rw [show cutSum (fun P B R => cutSum (fun a b c =>
      A P B R (P ++ (2, lastBrane B) :: a) b c) R) w = fiveSum (fun a b c e f =>
        A a b (c ++ e ++ f) (a ++ (2, lastBrane b) :: c) e f) w from
    cutSum_congr fun P B R _ => cutSum_congr fun a b c h' => by
      simp only [List.append_assoc a b c, h']]
  rw [(cutSum_congr fun P B R _ => wordSum_congr fun a b hab => wordSum_congr fun e f hef => by
      rw [← hab, ← hef]).trans (cutSum_wordSum_wordSum (fun a b c e f =>
        A (a ++ b) c (e ++ f) a (b ++ (2, lastBrane c) :: e) f) w)]
  rw [(cutSum_congr fun P B R _ => cutSum_congr fun b c e h' => by
      rw [List.append_assoc b c e, h']).trans (cutSum_cutSum_middle (fun a b c e f =>
        C a (b ++ c ++ e) f b c (e ++ [(3, lastBrane a)])) w)]
  rw [(cutSum_congr fun P B R _ => wordSum_congr fun c e h' => by
      rw [h']).trans (cutSum_wordSum_middle (fun a c e f =>
        C a (c ++ e) f c (e ++ [(3, lastBrane a)]) []) w)]
  simp only [← fiveSum_add]
  refine fiveSum_eq_zero fun a b c e f habc => ?_
  have hmem : ∀ z ∈ a ++ (b ++ (c ++ (e ++ f))), 4 ≤ z.1 := habc ▸ hw
  simp only [List.mem_append] at hmem
  have ha : ∀ z ∈ a, 4 ≤ z.1 := fun z hz => hmem z (.inl hz)
  have hb : ∀ z ∈ b, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inl hz))
  have hc : ∀ z ∈ c, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inr (.inl hz)))
  have he : ∀ z ∈ e, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inr (.inr (.inl hz))))
  have hf : ∀ z ∈ f, 4 ≤ z.1 := fun z hz => hmem z (.inr (.inr (.inr (.inr hz))))
  have hstar : A (a ++ b ++ c) e f a b (c ++ (2, lastBrane e) :: f) +
      A a b (c ++ e ++ f) (a ++ (2, lastBrane b) :: c) e f = 0 := by
    simp only [A]
    by_cases h : a ≠ [] ∧ 2 ≤ b.length ∧ 2 ≤ e.length ∧ κ (a.length + c.length + f.length + 1)
    · obtain ⟨ha0, hb2, he2, hk⟩ := h
      rw [if_pos ⟨⟨by simp [ha0], he2, hmono (by simp; omega) hk⟩,
          ha0, hb2, by simpa [Nat.add_assoc] using hk⟩,
        if_pos ⟨⟨ha0, hb2, hmono (by simp; omega) hk⟩, by simp, he2,
          hmono (by simp) hk⟩]
      exact star_cancel hG hmap ha hb hc he hf hb2 he2
    · rw [if_neg, if_neg, add_zero]
      · rintro ⟨⟨ha0, hb2, -⟩, -, he2, hk⟩
        exact h ⟨ha0, hb2, he2, hmono (by simp; omega) hk⟩
      · rintro ⟨⟨-, he2, -⟩, ha0, hb2, hk⟩
        exact h ⟨ha0, hb2, he2, hmono (by simp; omega) hk⟩
  have hchain : A (a ++ b) c (e ++ f) a (b ++ (2, lastBrane c) :: e) f +
      (C a (b ++ c ++ e) f b c (e ++ [(3, lastBrane a)]) +
        if b = [] then C a (c ++ e) f c (e ++ [(3, lastBrane a)]) [] else 0) = 0 := by
    simp only [A, C]
    by_cases h : a ≠ [] ∧ 2 ≤ c.length ∧ 1 ≤ b.length + e.length ∧ κ (a.length + f.length)
    · obtain ⟨ha0, hc2, hbe, hk⟩ := h
      rw [if_pos ⟨⟨by simp [ha0], hc2, hmono (by simp; omega) hk⟩, ha0, by simp; omega, hk⟩]
      by_cases hb0 : b = []
      · subst hb0
        have he0 : e ≠ [] := fun h => by simp [h] at hbe
        rw [if_neg (fun h => h.2.1 rfl), if_pos rfl, zero_add,
          if_pos ⟨⟨ha0, by simp; omega, hk⟩, List.ne_nil_of_length_pos (by omega),
            by simpa using Nat.one_le_iff_ne_zero.2 (by simpa using he0), by simpa using hc2⟩]
        simpa using chain_cancel_start hG hmap hdeg ha hc he hf hc2 he0 hk
      · rw [if_neg hb0, add_zero,
          if_pos ⟨⟨ha0, by simp; omega, hk⟩, hb0, hc2, by simp; omega⟩]
        exact chain_cancel hG hmap hdeg ha hb hc he hf hb0 hc2 hk
    · rw [if_neg, if_neg, zero_add, zero_add]
      · split_ifs with hb0 h1
        · subst hb0
          obtain ⟨⟨ha0, -, hk⟩, -, he2, hc2⟩ := h1
          simp only [List.length_append, List.length_cons, List.length_nil] at he2 hc2
          exact absurd ⟨ha0, by omega, by simp; omega, hk⟩ h
        · rfl
        · rfl
      · rintro ⟨⟨ha0, -, hk⟩, hb0, hc2, -⟩
        exact h ⟨ha0, hc2, by have := List.length_pos_of_ne_nil hb0; omega, hk⟩
      · rintro ⟨⟨-, hc2, -⟩, ha0, hbe, hk⟩
        simp only [List.length_append, List.length_cons] at hbe
        exact h ⟨ha0, hc2, by omega, hk⟩
  calc _ = (A (a ++ b ++ c) e f a b (c ++ (2, lastBrane e) :: f) +
        A a b (c ++ e ++ f) (a ++ (2, lastBrane b) :: c) e f) +
      (A (a ++ b) c (e ++ f) a (b ++ (2, lastBrane c) :: e) f +
        (C a (b ++ c ++ e) f b c (e ++ [(3, lastBrane a)]) +
          if b = [] then C a (c ++ e) f c (e ++ [(3, lastBrane a)]) [] else 0)) := by abel
    _ = 0 := by rw [hstar, hchain, add_zero]

end Square

end ChainFactorization.CellItem
