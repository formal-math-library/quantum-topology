/-
The cyclic bar datum of an extended Calabi–Yau category.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.Slots
import Canon.Lemmas.ChainFactorization.ClosedSector.Normalisation
import Canon.Lemmas.ChainFactorization.ClosedSector.WordValues

/-!
# The cyclic bar datum on values at cyclic words

The operators on the values of an extended Calabi–Yau category at cyclic words satisfy the laws of
a cyclic bar datum, and the insertions of units those of its units: the relations of the category
hold beside arbitrary intervals, where the units are strict.

* `UnitalExtendedCalabiYau.wordCyclicBar`, `UnitalExtendedCalabiYau.wordUnits`.
-/

universe w u v

namespace ChainFactorization

variable {Λ : Type u}

theorem getElem?_outer {L : List Λ} {i s : ℕ} (h : i + s < L.length) (k : ℕ) :
    (outer L i s)[k]? = if k ≤ i then L[k]? else L[k + s - 1]? := by
  rw [outer, List.getElem?_append, List.length_take, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem getElem?_block (L : List Λ) (i s k : ℕ) :
    (block L i s)[k]? = if k ≤ s then L[i + k]? else none := by
  rw [block, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | omega

namespace ClosedWord

variable (W : ClosedWord Λ)

theorem getElem?_rot (k : ℕ) : W.rot.1[k]? =
    if k = 0 then W.1[W.size - 1]? else if k ≤ W.size then W.1[k - 1]? else none := by
  have hl := W.length_eq
  have h1 := W.one_le_size
  rcases k with _ | k
  · simp only [rot, List.getElem?_cons_zero, if_true]
    rw [← List.getLast?_eq_some_getLast W.dropLast_ne_nil, List.getLast?_eq_getElem?,
      List.getElem?_dropLast, List.length_dropLast, if_pos (by omega)]
    congr 1
  · simp only [rot, List.getElem?_cons_succ, List.getElem?_dropLast, Nat.succ_ne_zero, if_false,
      Nat.add_sub_cancel]
    split_ifs <;> first | rfl | omega

theorem getElem?_merge {i s : ℕ} (h : i + s ≤ W.size) (k : ℕ) :
    (W.merge i s h).1[k]? = if k ≤ i then W.1[k]? else W.1[k + s - 1]? :=
  getElem?_outer (by have := W.length_eq; omega) k

theorem getElem?_insertUnit {p : ℕ} (h : p ≤ W.size) (k : ℕ) :
    (W.insertUnit p h).1[k]? = if k ≤ p then W.1[k]? else W.1[k - 1]? := by
  have := W.length_eq
  show (W.1.take (p + 1) ++ W.1.drop p)[k]? = _
  rw [List.getElem?_append, List.length_take, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

@[simp]
theorem size_rot : W.rot.size = W.size := by
  have := W.length_eq
  simp only [size, rot, List.length_cons, List.length_dropLast]
  omega

theorem size_merge {i s : ℕ} (hs : 1 ≤ s) (h : i + s ≤ W.size) :
    (W.merge i s h).size = W.size + 1 - s := by
  have := W.length_eq
  simp only [size, merge, outer, List.length_append, List.length_take, List.length_drop]
  omega

theorem size_insertUnit {p : ℕ} (h : p ≤ W.size) : (W.insertUnit p h).size = W.size + 1 := by
  have := W.length_eq
  simp only [size, insertUnit, List.length_append, List.length_take, List.length_drop]
  omega

/-- The intervals of a rotated word. -/
theorem arcs_rot_of {X : List (Λ × Λ)} {z : Λ × Λ} (e : arcs W.1 = X ++ [z]) :
    arcs W.rot.1 = z :: X := by
  rw [W.arcs_eq_dropLast] at e
  obtain ⟨rfl, h⟩ := List.append_inj' e rfl
  rw [W.arcs_rot, (List.cons.inj h).1]

/-- The intervals of a merged word, from any splitting at the block. -/
theorem arcs_merge_of {i s : ℕ} (h : i + s ≤ W.size) {B : List Λ}
    (hb : block W.1 i s = B) (hB : B ≠ []) {A C : List (Λ × Λ)} (hA : A.length = i)
    (e : arcs W.1 = (A ++ arcs B) ++ C) :
    (A ++ [span B hB]) ++ C = arcs (W.merge i s h).1 := by
  subst hb
  have hl := W.length_eq
  obtain ⟨h₁, rfl⟩ := append_inj_of_length
    (e.symm.trans (arcs_eq_block W.1 i s (by omega))) (by
      rw [List.length_append, List.length_append, length_arcs (W.1.take (i + 1)),
        List.length_take, hA]
      omega)
  obtain rfl : A = arcs (W.1.take (i + 1)) := List.append_cancel_right h₁
  exact W.arcs_merge i s h

/-- The intervals after a unit has been put in, from any splitting at its place. -/
theorem arcs_insertUnit_of {p : ℕ} (h : p ≤ W.size) {a : Λ}
    (ha : W.1[p]'(by have := W.length_eq; omega) = a) {A C : List (Λ × Λ)} (hA : A.length = p)
    (e : arcs W.1 = (A ++ []) ++ C) :
    (A ++ [(a, a)]) ++ C = arcs (W.insertUnit p h).1 := by
  subst ha
  have hl := W.length_eq
  have e₂ : (A ++ []) ++ C = (arcs (W.1.take (p + 1)) ++ []) ++ arcs (W.1.drop p) := by
    rw [← e, List.append_nil, arcs_append_drop W.1 p (by omega)]
  obtain ⟨h₁, rfl⟩ := append_inj_of_length e₂ (by
    rw [List.append_nil, List.append_nil, length_arcs (W.1.take (p + 1)), List.length_take, hA]
    omega)
  obtain rfl : A = arcs (W.1.take (p + 1)) := List.append_cancel_right h₁
  exact W.arcs_insertUnit p h

/-- The word rotated `j` times. -/
def rots : ℕ → ClosedWord Λ
  | 0 => W
  | j + 1 => (rots j).rot

@[simp]
theorem size_rots : ∀ j, (W.rots j).size = W.size
  | 0 => rfl
  | j + 1 => by rw [rots, size_rot, size_rots j]

theorem getElem?_rots : ∀ {j : ℕ}, j ≤ W.size → ∀ {k : ℕ}, k ≤ W.size →
    (W.rots j).1[k]? = if k < j then W.1[k + W.size - j]? else W.1[k - j]?
  | 0, _, k, _ => by simp [rots]
  | j + 1, hj, k, hk => by
    rw [rots, getElem?_rot, size_rots]
    by_cases h : k = 0
    · subst h
      rw [if_pos rfl, getElem?_rots (by omega) (by omega)]
      split_ifs <;> first | omega | (congr 1; omega)
    · rw [if_neg h, if_pos hk, getElem?_rots (by omega) (by omega)]
      split_ifs <;> first | omega | (congr 1; omega)

theorem arcs_rots : ∀ {j : ℕ}, j ≤ W.size →
    arcs (W.rots j).1 = (arcs W.1).drop (W.size - j) ++ (arcs W.1).take (W.size - j)
  | 0, _ => by simp [rots, ← W.length_arcs_val]
  | j + 1, hj => by
    obtain ⟨m, hm⟩ : ∃ m, W.size - j = m + 1 := ⟨W.size - j - 1, by omega⟩
    have hlt : m < (arcs W.1).length := by rw [W.length_arcs_val]; omega
    have e := arcs_rots (j := j) (by omega)
    rw [hm, List.take_succ_eq_append_getElem hlt, ← List.append_assoc] at e
    rw [rots, (W.rots j).arcs_rot_of e, show W.size - (j + 1) = m by omega,
      List.drop_eq_getElem_cons hlt, List.cons_append]

end ClosedWord

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- Signs of the same parity may be exchanged. -/
theorem negOnePow_smul_congr {M : Type*} [AddCommGroup M] {a b : ℤ} {x y : M}
    (h : Even (a - b)) (hxy : x = y) :
    ((a.negOnePow : ℤˣ) : ℤ) • x = ((b.negOnePow : ℤˣ) : ℤ) • y := by
  rw [hxy, (Int.negOnePow_eq_iff a b).2 h]

/-- Signs of different parity cancel. -/
theorem negOnePow_smul_add {M : Type*} [AddCommGroup M] {a b : ℤ} {x y : M}
    (h : Even (a - b + 1)) (hxy : x = y) :
    ((a.negOnePow : ℤˣ) : ℤ) • x + ((b.negOnePow : ℤˣ) : ℤ) • y = 0 := by
  rw [hxy, (Int.negOnePow_eq_iff a (b + 1)).2
      (by rw [show a - (b + 1) = a - b + 1 - 2 by ring]; exact h.sub even_two),
    Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add_cancel]

/-- `place_reindex` for composites of reorderings. -/
theorem place_move {g : Disc Λ} {A C A' C' X T' Y₂ Y : List (Λ × Λ)}
    (σ : IntervalPerm (A' ++ C') (A ++ C)) {τ : IntervalPerm X ((A ++ g.source) ++ C)}
    {τ₂' : IntervalPerm X T'} {τ₁' : IntervalPerm T' ((A' ++ g.source) ++ C')}
    {ρ₂ : IntervalPerm ((A ++ g.target) ++ C) Y₂} {ρ₁ : IntervalPerm Y₂ Y}
    {ρ' : IntervalPerm ((A' ++ g.target) ++ C') Y}
    (h : ∀ i, i < X.length → (σ.append (IntervalPerm.refl g.source)).dest
        ((IntervalPerm.swapLast A' g.source C').dest (τ₁'.dest (τ₂'.dest i))) =
      (IntervalPerm.swapLast A g.source C).dest (τ.dest i))
    (h' : ∀ i, i < ((A' ++ C') ++ g.target).length → ρ₁.dest (ρ₂.dest
        ((IntervalPerm.swapLast A C g.target).dest
          ((σ.append (IntervalPerm.refl g.target)).dest i))) =
      ρ'.dest ((IntervalPerm.swapLast A' C' g.target).dest i))
    (x : Φ.obj X) :
    Φ.perm ρ₁ (Φ.perm ρ₂ (Φ.place g A C (Φ.perm τ x))) =
      Φ.perm ρ' (Φ.place g A' C' (Φ.perm τ₁' (Φ.perm τ₂' x))) := by
  simp only [← Φ.perm_trans]
  exact Φ.place_reindex σ (fun i hi => by simpa using h i hi) (fun i hi => by simpa using h' i hi)
    x

/-- `place_place` between any equal sequences. -/
theorem place_place' (g h : Disc Λ) (A B C : List (Λ × Λ)) {X T T' Y : List (Λ × Λ)}
    (p₁ : X = (A ++ g.source) ++ ((B ++ h.source) ++ C))
    (p₂ : (A ++ g.target) ++ ((B ++ h.source) ++ C) = T)
    (p₃ : T = (((A ++ g.target) ++ B) ++ h.source) ++ C)
    (p₄ : (((A ++ g.target) ++ B) ++ h.target) ++ C = Y)
    (q₁ : X = (((A ++ g.source) ++ B) ++ h.source) ++ C)
    (q₂ : (((A ++ g.source) ++ B) ++ h.target) ++ C = T')
    (q₃ : T' = (A ++ g.source) ++ ((B ++ h.target) ++ C))
    (q₄ : (A ++ g.target) ++ ((B ++ h.target) ++ C) = Y) (x : Φ.obj X) :
    Φ.perm (IntervalPerm.ofEq p₄) (Φ.place h ((A ++ g.target) ++ B) C
        (Φ.perm (IntervalPerm.ofEq p₃) (Φ.perm (IntervalPerm.ofEq p₂)
          (Φ.place g A ((B ++ h.source) ++ C) (Φ.perm (IntervalPerm.ofEq p₁) x))))) =
      (g.deg dim * h.deg dim).negOnePow •
        Φ.perm (IntervalPerm.ofEq q₄) (Φ.place g A ((B ++ h.target) ++ C)
          (Φ.perm (IntervalPerm.ofEq q₃) (Φ.perm (IntervalPerm.ofEq q₂)
            (Φ.place h ((A ++ g.source) ++ B) C (Φ.perm (IntervalPerm.ofEq q₁) x))))) := by
  subst q₁ p₂ q₂ p₄
  simp only [Φ.perm_ofEq_self]
  rw [Φ.place_place]

/-- Two discs in the middle between any equal sequences. -/
theorem place_two_congr (g h : Disc Λ) {A C A' C' X X' T U Y : List (Λ × Λ)}
    (a₁ : (A ++ g.target) ++ C = Y) (a₂ : T = (A ++ g.source) ++ C)
    (a₃ : (A' ++ h.target) ++ C' = T) (a₄ : X = (A' ++ h.source) ++ C') (b₁ : U = Y)
    (b₂ : (A ++ g.target) ++ C = U) (b₃ : (A' ++ h.target) ++ C' = (A ++ g.source) ++ C)
    (b₄ : X' = (A' ++ h.source) ++ C') (b₅ : X = X') (x : Φ.obj X) :
    Φ.perm (IntervalPerm.ofEq a₁) (Φ.place g A C (Φ.perm (IntervalPerm.ofEq a₂)
        (Φ.perm (IntervalPerm.ofEq a₃)
          (Φ.place h A' C' (Φ.perm (IntervalPerm.ofEq a₄) x))))) =
      Φ.perm (IntervalPerm.ofEq b₁) (Φ.perm (IntervalPerm.ofEq b₂) (Φ.place g A C
        (Φ.perm (IntervalPerm.ofEq b₃) (Φ.place h A' C'
          (Φ.perm (IntervalPerm.ofEq b₄) (Φ.perm (IntervalPerm.ofEq b₅) x)))))) := by
  simp only [Φ.perm_ofEq_trans]

/-- Two discs in different places, in one summand, cancel when the signs differ by theirs. -/
theorem incl_place_place (g h : Disc Λ) {A B C X T T' : List (Λ × Λ)} {W : ClosedWord Λ}
    (p₁ : X = (A ++ g.source) ++ ((B ++ h.source) ++ C))
    (p₂ : (A ++ g.target) ++ ((B ++ h.source) ++ C) = T)
    (p₃ : T = (((A ++ g.target) ++ B) ++ h.source) ++ C)
    (p₄ : (((A ++ g.target) ++ B) ++ h.target) ++ C = arcs W.1)
    (q₁ : X = (((A ++ g.source) ++ B) ++ h.source) ++ C)
    (q₂ : (((A ++ g.source) ++ B) ++ h.target) ++ C = T')
    (q₃ : T' = (A ++ g.source) ++ ((B ++ h.target) ++ C))
    (q₄ : (A ++ g.target) ++ ((B ++ h.target) ++ C) = arcs W.1) {a b : ℤ}
    (hab : Even (a - (b + g.deg dim * h.deg dim) + 1)) (x : Φ.obj X) :
    ((a.negOnePow : ℤˣ) : ℤ) •
        Φ.wordIncl W (Φ.perm (IntervalPerm.ofEq q₄) (Φ.place g A ((B ++ h.target) ++ C)
          (Φ.perm (IntervalPerm.ofEq q₃) (Φ.perm (IntervalPerm.ofEq q₂)
            (Φ.place h ((A ++ g.source) ++ B) C (Φ.perm (IntervalPerm.ofEq q₁) x)))))) +
      ((b.negOnePow : ℤˣ) : ℤ) •
        Φ.wordIncl W (Φ.perm (IntervalPerm.ofEq p₄) (Φ.place h ((A ++ g.target) ++ B) C
          (Φ.perm (IntervalPerm.ofEq p₃) (Φ.perm (IntervalPerm.ofEq p₂)
            (Φ.place g A ((B ++ h.source) ++ C) (Φ.perm (IntervalPerm.ofEq p₁) x)))))) = 0 := by
  rw [Φ.place_place' g h A B C p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄, Units.smul_def, map_zsmul, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]
  exact negOnePow_smul_add hab rfl

/-- The differential of a disc between two reorderings. -/
theorem d_perm_place (g : Disc Λ) {A C X Y : List (Λ × Λ)}
    (τ : IntervalPerm X ((A ++ g.source) ++ C)) (ρ : IntervalPerm ((A ++ g.target) ++ C) Y)
    (x : Φ.obj X) :
    Φ.d Y (Φ.perm ρ (Φ.place g A C (Φ.perm τ x))) =
      (g.deg dim).negOnePow • Φ.perm ρ (Φ.place g A C (Φ.perm τ (Φ.d X x))) +
        Φ.perm ρ (Φ.perm (IntervalPerm.swapLast A C g.target)
          (Φ.toIntervalFunctor.discBoundary Φ.act g (A ++ C)
            (Φ.perm (IntervalPerm.swapLast A g.source C) (Φ.perm τ x)))) := by
  rw [Φ.d_perm, Φ.d_place, ← Φ.d_perm, map_add, LinearMap.map_smul_of_tower]

/-- The differential passes a disc up to the term of its boundary. -/
theorem incl_d_place (g : Disc Λ) {A C X : List (Λ × Λ)} {W : ClosedWord Λ}
    (τ : IntervalPerm X ((A ++ g.source) ++ C))
    (ρ : IntervalPerm ((A ++ g.target) ++ C) (arcs W.1)) {a b : ℤ}
    (hab : Even (a + g.deg dim - b + 1)) (x : Φ.obj X) :
    ((a.negOnePow : ℤˣ) : ℤ) •
          Φ.wordIncl W (Φ.d _ (Φ.perm ρ (Φ.place g A C (Φ.perm τ x)))) +
        ((b.negOnePow : ℤˣ) : ℤ) •
          Φ.wordIncl W (Φ.perm ρ (Φ.place g A C (Φ.perm τ (Φ.d X x)))) =
      ((a.negOnePow : ℤˣ) : ℤ) •
        Φ.wordIncl W (Φ.perm ρ (Φ.perm (IntervalPerm.swapLast A C g.target)
          (Φ.toIntervalFunctor.discBoundary Φ.act g (A ++ C)
            (Φ.perm (IntervalPerm.swapLast A g.source C) (Φ.perm τ x))))) := by
  rw [Φ.d_perm_place, map_add, Units.smul_def, map_zsmul, smul_add, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add, add_right_comm, negOnePow_smul_add hab rfl, zero_add]

/-- The failure of an operation to be a chain map, in the middle, is a sum of composites of two
operations. -/
theorem discBoundary_place (L : List Λ) (hL : 3 ≤ L.length) (A C : List (Λ × Λ))
    (y : Φ.obj ((A ++ arcs L) ++ C)) :
    Φ.perm (IntervalPerm.swapLast A C [span L (List.ne_nil_of_length_pos (by omega))])
        (Φ.toIntervalFunctor.discBoundary Φ.act (.mult L hL) (A ++ C)
          (Φ.perm (IntervalPerm.swapLast A (arcs L) C) y)) =
      -∑ p ∈ Finset.range L.length ×ˢ Finset.range L.length,
        if h : p.1 + p.2 < L.length ∧ 2 ≤ p.2 ∧ p.2 + 2 ≤ L.length then
          (((p.1 : ℤ) + p.2 * ((L.length : ℤ) - 1 - p.1 - p.2)).negOnePow : ℤ) •
            Φ.perm (IntervalPerm.ofEq (congrArg (fun T => (A ++ T) ++ C)
                (span_outer L p.1 p.2 h.1
                  (List.ne_nil_of_length_pos (by have := length_outer L p.1 p.2 h.1 h.2.2; omega))
                  (List.ne_nil_of_length_pos (by omega)))))
              (Φ.place (.mult (outer L p.1 p.2) (length_outer L p.1 p.2 h.1 h.2.2)) A C
                (Φ.perm (IntervalPerm.ofEq (show
                    ((A ++ arcs (L.take (p.1 + 1))) ++
                      [span (block L p.1 p.2) (block_ne_nil L p.1 p.2 h.1)]) ++
                      (arcs (L.drop (p.1 + p.2)) ++ C) = (A ++ arcs (outer L p.1 p.2)) ++ C by
                    rw [← arcs_outer L p.1 p.2 h.1]; simp only [List.append_assoc]))
                  (Φ.place (.mult (block L p.1 p.2) (length_block L p.1 p.2 h.1 h.2.1))
                    (A ++ arcs (L.take (p.1 + 1))) (arcs (L.drop (p.1 + p.2)) ++ C)
                    (Φ.perm (IntervalPerm.ofEq (show (A ++ arcs L) ++ C =
                      ((A ++ arcs (L.take (p.1 + 1))) ++ arcs (block L p.1 p.2)) ++
                        (arcs (L.drop (p.1 + p.2)) ++ C) by
                      rw [arcs_eq_block L p.1 p.2 h.1]; simp only [List.append_assoc])) y))))
        else 0 := by
  show Φ.perm _ ((-Φ.toIntervalFunctor.relationSum Φ.act L (by omega) (A ++ C)) _) = _
  simp only [IntervalFunctor.relationSum, LinearMap.neg_apply, map_neg, LinearMap.sum_apply,
    map_sum, Finset.sum_product]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_)
  split_ifs with h
  · rw [LinearMap.smul_apply, map_zsmul, Φ.relationTerm_place L hL]
  · simp

/-- The rotations, by any permutation that moves the positions on. -/
theorem wordRot_pow_incl {W W' : ClosedWord Λ} : ∀ {j : ℕ}, j ≤ W.size → W'.1 = (W.rots j).1 →
    ∀ {σ : IntervalPerm (arcs W.1) (arcs W'.1)},
      (∀ i, i < W.size → σ.dest i = if i + j < W.size then i + j else i + j - W.size) →
      ∀ x : Φ.obj (arcs W.1), (Φ.wordRot ^ j) (Φ.wordIncl W x) =
        (((j : ℤ) * ((W.size : ℤ) - 1)).negOnePow : ℤ) • Φ.wordIncl W' (Φ.perm σ x)
  | 0, _, hW, σ, hσ, x => by
    obtain rfl : W' = W := Subtype.ext hW
    rw [IntervalPerm.ext_dest (σ := σ) (τ := IntervalPerm.refl (arcs W'.1)) fun i hi => by
      rw [hσ i (W'.length_arcs_val ▸ hi), IntervalPerm.dest_refl, if_pos (by
        rw [W'.length_arcs_val] at hi
        omega)]
      rfl, Φ.perm_refl]
    simp
  | j + 1, hj, hW, σ, hσ, x => by
    obtain rfl : W' = (W.rots j).rot := Subtype.ext hW
    let σj : IntervalPerm (arcs W.1) (arcs (W.rots j).1) :=
      (IntervalPerm.ofEq (List.take_append_drop (W.size - j) (arcs W.1)).symm).trans
        ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.arcs_rots (j := j) (by omega)).symm))
    have hσj : ∀ i, i < W.size →
        σj.dest i = if i + j < W.size then i + j else i + j - W.size := fun i hi => by
      simp only [σj, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        List.length_take, List.length_drop, W.length_arcs_val]
      split_ifs <;> omega
    let τ : IntervalPerm (arcs (W.rots j).1) (arcs (W.rots j).rot.1) :=
      (IntervalPerm.ofEq (W.rots j).arcs_eq_dropLast).trans
        ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.rots j).arcs_rot.symm))
    have hτ : ∀ i, i < W.size → τ.dest i = if i + 1 < W.size then i + 1 else 0 := fun i hi => by
      have := (W.rots j).length_eq
      simp only [τ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        length_arcs, List.length_dropLast, List.length_singleton, ClosedWord.size_rots] at this ⊢
      split_ifs <;> omega
    rw [pow_succ', Module.End.mul_apply, wordRot_pow_incl (j := j) (by omega) rfl hσj, map_zsmul,
      Φ.wordRot_incl (σ := τ) rfl (by simpa using hτ), smul_smul, ClosedWord.size_rots,
      ← Units.val_mul, ← Int.negOnePow_add, ← Φ.perm_trans]
    refine negOnePow_smul_congr ⟨0, by push_cast; ring⟩
      (congrArg _ (Φ.perm_eq_perm (fun i hi => ?_) x))
    rw [W.length_arcs_val] at hi
    have h₁ : σj.dest i < W.size := by
      rw [hσj i hi]; split_ifs <;> omega
    rw [IntervalPerm.dest_trans, hτ _ h₁, hσj i hi, hσ i hi]
    split_ifs <;> omega

/-- A property holds at all values of words of `n` intervals when it holds on their summands. -/
theorem forall_mem_wordLength {n : ℕ} {P : Φ.WordValues → Prop} (h₀ : P 0)
    (hadd : ∀ y z, P y → P z → P (y + z))
    (h : ∀ W : ClosedWord Λ, W.size = n → ∀ x, P (Φ.wordIncl W x)) :
    ∀ x ∈ Φ.wordLength n, P x :=
  fun _ hx => Φ.wordLength_induction h₀ hadd h hx

theorem wordD_mem {n : ℕ} {x : Φ.WordValues} (hx : x ∈ Φ.wordLength n) :
    Φ.wordD x ∈ Φ.wordLength n := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
    fun W hW x => ?_
  rw [wordD_incl, ← hW]
  exact zsmul_mem (Φ.wordIncl_mem W _) _

theorem wordRot_mem {n : ℕ} {x : Φ.WordValues} (hx : x ∈ Φ.wordLength n) :
    Φ.wordRot x ∈ Φ.wordLength n := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
    fun W hW x => ?_
  rw [wordRot, onWords_incl, ← hW, ← W.size_rot]
  exact zsmul_mem (Φ.wordIncl_mem W.rot _) _

theorem wordOp_mem {i s n : ℕ} {x : Φ.WordValues} (hs : 2 ≤ s) (hi : i + s ≤ n)
    (hx : x ∈ Φ.wordLength n) : Φ.wordOp i s x ∈ Φ.wordLength (n + 1 - s) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
    fun W hW x => ?_
  subst hW
  rw [wordOp, onWords_incl, dif_pos ⟨hs, hi⟩, ← W.size_merge (by omega) hi]
  exact zsmul_mem (Φ.wordIncl_mem _ _) _

theorem wordUnit_mem {p n : ℕ} {x : Φ.WordValues} (hp : p ≤ n) (hx : x ∈ Φ.wordLength n) :
    Φ.wordUnit p x ∈ Φ.wordLength (n + 1) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz)
    fun W hW x => ?_
  subst hW
  rw [wordUnit, onWords_incl, dif_pos hp, ← W.size_insertUnit hp]
  exact zsmul_mem (Φ.wordIncl_mem _ _) _

theorem wordD_wordD (x : Φ.WordValues) : Φ.wordD (Φ.wordD x) = 0 := by
  have h : Φ.wordD ∘ₗ Φ.wordD = 0 := Φ.words_ext fun W x => by
    simp [wordD_incl, Φ.toComplexFamily.d_d]
  exact LinearMap.congr_fun h x

theorem wordD_wordRot (x : Φ.WordValues) : Φ.wordD (Φ.wordRot x) = Φ.wordRot (Φ.wordD x) := by
  have h : Φ.wordD ∘ₗ Φ.wordRot = Φ.wordRot ∘ₗ Φ.wordD := Φ.words_ext fun W x => by
    simp only [LinearMap.comp_apply, wordRot, onWords_incl, wordD_incl, LinearMap.smul_apply,
      map_zsmul, ClosedWord.size_rot, Φ.d_perm]
  exact LinearMap.congr_fun h x

theorem wordRot_period {n : ℕ} {x : Φ.WordValues} (hx : x ∈ Φ.wordLength n) :
    (Φ.wordRot ^ n) x = x := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by rw [map_add, hy, hz])
    fun W hW x => ?_
  subst hW
  have hn : (W.rots W.size).1 = W.1 := List.ext_getElem? fun k => by
    have := (W.rots W.size).length_eq
    have := W.length_eq
    by_cases hk : k ≤ W.size
    · rw [W.getElem?_rots le_rfl hk]
      split_ifs with h
      · congr 1; omega
      · rw [show k = W.size by omega, Nat.sub_self, W.getElem?_size]
    · rw [List.getElem?_eq_none (by simp at *; omega), List.getElem?_eq_none (by omega)]
  rw [Φ.wordRot_pow_incl (W' := W) le_rfl hn.symm (σ := IntervalPerm.refl _)
    (fun i hi => by rw [IntervalPerm.dest_refl, if_neg (by omega)]; omega), Φ.perm_refl]
  rw [show ((W.size : ℤ) * ((W.size : ℤ) - 1)).negOnePow = 1 from
    Int.negOnePow_even _ (Int.even_mul_pred_self _)]
  simp

theorem wordRot_wordOp {i s n : ℕ} {x : Φ.WordValues} (hs : 2 ≤ s) (hi : i + s < n)
    (hx : x ∈ Φ.wordLength n) :
    Φ.wordRot (Φ.wordOp i s x) = Φ.wordOp (i + 1) s (Φ.wordRot x) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by simp only [map_add, hy, hz])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have e := arcs_eq_block W.1 i s (by omega)
  have hA : (arcs (W.1.take (i + 1))).length = i := by
    rw [length_arcs, List.length_take]; omega
  have hB := length_block W.1 i s (by omega) hs
  rcases (arcs (W.1.drop (i + s))).eq_nil_or_concat with h | ⟨C₀, z, h⟩
  · have := congrArg List.length h
    rw [length_arcs, List.length_drop, List.length_nil] at this
    omega
  rw [List.concat_eq_append] at h
  rw [h] at e
  have e₁ : arcs W.rot.1 =
      (([z] ++ arcs (W.1.take (i + 1))) ++ arcs (block W.1 i s)) ++ C₀ := by
    rw [W.arcs_rot_of (X := (arcs (W.1.take (i + 1)) ++ arcs (block W.1 i s)) ++ C₀) (z := z)
      (by rw [e, List.append_assoc _ C₀ [z]])]
    simp
  have hb : block W.rot.1 (i + 1) s = block W.1 i s := List.ext_getElem? fun k => by
    simp only [getElem?_block, ClosedWord.getElem?_rot]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have hi' : i + 1 + s ≤ W.rot.size := by rw [W.size_rot]; omega
  have hm : (W.rot.merge (i + 1) s hi').1 = (W.merge i s hi.le).rot.1 :=
    List.ext_getElem? fun k => by
    simp only [ClosedWord.getElem?_merge, ClosedWord.getElem?_rot,
      W.size_merge (by omega) hi.le]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have hA₁ : ([z] ++ arcs (W.1.take (i + 1))).length = i + 1 := by simp [hA]
  let σ : IntervalPerm (arcs W.1) (arcs W.rot.1) :=
    ((IntervalPerm.ofEq (show arcs W.1 =
        ((arcs (W.1.take (i + 1)) ++ arcs (block W.1 i s)) ++ C₀) ++ [z] by
      rw [e]; simp only [List.append_assoc])).trans (IntervalPerm.swap _ _)).trans
      (IntervalPerm.ofEq (show [z] ++ ((arcs (W.1.take (i + 1)) ++ arcs (block W.1 i s)) ++ C₀) =
        arcs W.rot.1 by rw [e₁]; simp only [List.append_assoc]))
  have len := congrArg List.length e
  have hBl : (arcs (block W.1 i s)).length = s := by
    rw [length_arcs, block, List.length_take, List.length_drop]; omega
  simp only [List.length_append, List.length_singleton, W.length_arcs_val, hA, hBl] at len
  have e' := W.arcs_merge_of hi.le rfl (List.ne_nil_of_length_pos (by omega)) hA e
  let σ' : IntervalPerm (arcs (W.merge i s hi.le).1) (arcs (W.merge i s hi.le).rot.1) :=
    (IntervalPerm.ofEq (W.merge i s hi.le).arcs_eq_dropLast).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.merge i s hi.le).arcs_rot.symm))
  rw [Φ.wordOp_incl (W' := W.merge i s hi.le) hs hi.le hB rfl rfl hA e e', map_zsmul,
    Φ.wordRot_incl (W' := (W.merge i s hi.le).rot) (σ := σ') rfl (fun j hj => by
      have := (W.merge i s hi.le).length_eq
      simp only [σ', IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        length_arcs, List.length_dropLast, List.length_singleton]
      split_ifs <;> omega),
    Φ.wordRot_incl (W' := W.rot) (σ := σ) rfl (fun j hj => by
      simp only [σ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        List.length_append, List.length_singleton]
      split_ifs <;> omega), map_zsmul,
    Φ.wordOp_incl (W' := (W.merge i s hi.le).rot) hs hi' hB hb hm hA₁ e₁
      ((W.rot.arcs_merge_of hi' hb _ hA₁ e₁).trans (congrArg arcs hm)), smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, W.size_rot,
    W.size_merge (by omega) hi.le]
  refine negOnePow_smul_congr ⟨0, ?_⟩ (congrArg _ ?_)
  · rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have lm : (arcs (W.merge i s hi.le).1.dropLast).length = i + C₀.length + 1 := by
    have := (W.merge i s hi.le).length_eq
    rw [length_arcs, List.length_dropLast, this, W.size_merge (by omega) hi.le]
    omega
  refine Φ.place_move (g := .mult (block W.1 i s) hB) ((((IntervalPerm.ofEq
    (List.append_assoc [z] _ C₀)).trans
    (IntervalPerm.swap [z] (arcs (W.1.take (i + 1)) ++ C₀))).trans
      (IntervalPerm.ofEq (List.append_assoc _ C₀ [z])))) ?_ ?_ x
  all_goals
    try dsimp only [σ, σ', Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    try rw [congrArg List.length e]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append, IntervalPerm.dest_swap,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        hA, hBl, lm, if_pos, if_neg] at hi ⊢
      omega

theorem wordRot_wordOp_last {i s n : ℕ} {x : Φ.WordValues} (hs : 2 ≤ s) (hi : i + s = n)
    (hx : x ∈ Φ.wordLength n) :
    Φ.wordRot (Φ.wordOp i s x) = Φ.wordOp 0 s ((Φ.wordRot ^ s) x) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by simp only [map_add, hy, hz])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have hA : (arcs (W.1.take (i + 1))).length = i := by
    rw [length_arcs, List.length_take]; omega
  have hB := length_block W.1 i s (by omega) hs
  have hBl : (arcs (block W.1 i s)).length = s := by
    rw [length_arcs, block, List.length_take, List.length_drop]; omega
  have hC : arcs (W.1.drop (i + s)) = [] := by
    rw [← List.length_eq_zero_iff, length_arcs, List.length_drop]; omega
  have e : arcs W.1 = (arcs (W.1.take (i + 1)) ++ arcs (block W.1 i s)) ++ [] := by
    conv_lhs => rw [arcs_eq_block W.1 i s (by omega), hC]
  have e₁ : arcs (W.rots s).1 = ([] ++ arcs (block W.1 i s)) ++ arcs (W.1.take (i + 1)) := by
    rw [W.arcs_rots (by omega), show W.size - s = (arcs (W.1.take (i + 1))).length by omega, e,
      List.append_nil, List.drop_left, List.take_left, List.nil_append]
  have hs' : 0 + s ≤ (W.rots s).size := by rw [W.size_rots]; omega
  have hb : block (W.rots s).1 0 s = block W.1 i s := List.ext_getElem? fun k => by
    simp only [getElem?_block]
    split_ifs with hk
    · rw [Nat.zero_add, W.getElem?_rots (by omega) (by omega)]
      split_ifs with h
      · congr 1; omega
      · rw [show k = s by omega, Nat.sub_self, ← W.getElem?_size, show i + s = W.size from hi]
    · rfl
  have hsz := W.size_merge (i := i) (s := s) (by omega) (by omega)
  have hm : ((W.rots s).merge 0 s hs').1 = (W.merge i s hi.le).rot.1 :=
    List.ext_getElem? fun k => by
    have := ((W.rots s).merge 0 s hs').length_eq
    have := (W.rots s).size_merge (i := 0) (s := s) (by omega) hs'
    rw [W.size_rots] at this
    by_cases hk : k ≤ i + 1
    · simp only [ClosedWord.getElem?_merge, ClosedWord.getElem?_rot, hsz]
      by_cases h0 : k = 0
      · subst h0
        rw [if_pos le_rfl, if_pos rfl, W.getElem?_rots (by omega) (by omega), if_pos (by omega),
          if_pos (by omega)]
        congr 1; omega
      · rw [if_neg (by omega), if_neg h0, if_pos (by omega), if_pos (by omega),
          W.getElem?_rots (by omega) (by omega), if_neg (by omega)]
        congr 1; omega
    · rw [List.getElem?_eq_none (by omega), ClosedWord.getElem?_rot, if_neg (by omega),
        if_neg (by omega)]
  let σ : IntervalPerm (arcs W.1) (arcs (W.rots s).1) :=
    ((IntervalPerm.ofEq (show arcs W.1 = arcs (W.1.take (i + 1)) ++ arcs (block W.1 i s) by
      rw [e, List.append_nil])).trans (IntervalPerm.swap _ _)).trans
      (IntervalPerm.ofEq (show _ = arcs (W.rots s).1 by rw [e₁, List.nil_append]))
  let σ' : IntervalPerm (arcs (W.merge i s hi.le).1) (arcs (W.merge i s hi.le).rot.1) :=
    (IntervalPerm.ofEq (W.merge i s hi.le).arcs_eq_dropLast).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.merge i s hi.le).arcs_rot.symm))
  rw [Φ.wordOp_incl (W' := W.merge i s hi.le) hs hi.le hB rfl rfl hA e
      (W.arcs_merge_of hi.le rfl _ hA e), map_zsmul,
    Φ.wordRot_incl (W' := (W.merge i s hi.le).rot) (σ := σ') rfl (fun j hj => by
      have := (W.merge i s hi.le).length_eq
      simp only [σ', IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        length_arcs, List.length_dropLast, List.length_singleton]
      split_ifs <;> omega),
    Φ.wordRot_pow_incl (W' := W.rots s) (j := s) (by omega) rfl (σ := σ) (fun j hj => by
      simp only [σ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap, hA,
          hBl]
      split_ifs <;> omega), map_zsmul,
    Φ.wordOp_incl (W' := (W.merge i s hi.le).rot) hs hs' hB hb hm List.length_nil e₁
      (((W.rots s).arcs_merge_of hs' hb _ List.length_nil e₁).trans (congrArg arcs hm)),
    smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, W.size_rots, hsz]
  refine negOnePow_smul_congr ?_ (congrArg _ ?_)
  · rw [Nat.cast_sub (by omega), ← hi]
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (s : ℤ)
    refine ⟨(i : ℤ) - s * i - k, ?_⟩
    push_cast
    calc _ = 2 * (i : ℤ) - 2 * (s * i) - s * (s - 1) := by ring
      _ = _ := by rw [hk]; ring
  have lm : (arcs (W.merge i s hi.le).1.dropLast).length = i := by
    have := (W.merge i s hi.le).length_eq
    rw [length_arcs, List.length_dropLast, this, hsz]
    omega
  refine Φ.place_move (g := .mult (block W.1 i s) hB)
    (IntervalPerm.ofEq (show [] ++ arcs (W.1.take (i + 1)) =
    arcs (W.1.take (i + 1)) ++ [] by rw [List.nil_append, List.append_nil])) ?_ ?_ x
  all_goals
    try dsimp only [σ, σ', Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    try simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append, IntervalPerm.dest_swap,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        W.length_arcs_val, hA, hBl, lm, if_pos, if_neg] at hi ⊢ <;>
          (first | omega | (split_ifs <;> omega))

theorem wordOp_wordOp {i s j t n : ℕ} {x : Φ.WordValues} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hij : i + s ≤ j) (hj : j + t ≤ n) (hx : x ∈ Φ.wordLength n) :
    Φ.wordOp i s (Φ.wordOp j t x) + Φ.wordOp (j + 1 - s) t (Φ.wordOp i s x) = 0 := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => ?_) fun W hW x => ?_
  · simp only [map_add]
    rw [add_add_add_comm, hy, hz, add_zero]
  subst hW
  have hl := W.length_eq
  have hB₁ := length_block W.1 i s (by omega) hs
  have hB₂ := length_block W.1 j t (by omega) ht
  obtain ⟨A, hAdef⟩ : ∃ A, arcs (W.1.take (i + 1)) = A := ⟨_, rfl⟩
  obtain ⟨Bm, hBdef⟩ : ∃ Bm, arcs ((W.1.drop (i + s)).take (j - (i + s) + 1)) = Bm := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, arcs (W.1.drop (j + t)) = C := ⟨_, rfl⟩
  have hA : A.length = i := by rw [← hAdef, length_arcs, List.length_take]; omega
  have hBm : Bm.length = j - (i + s) := by
    rw [← hBdef, length_arcs, List.length_take, List.length_drop]; omega
  have e : arcs W.1 =
      (((A ++ arcs (block W.1 i s)) ++ Bm) ++ arcs (block W.1 j t)) ++ C := by
    conv_lhs => rw [arcs_eq_block W.1 i s (by omega),
      arcs_eq_block (W.1.drop (i + s)) (j - (i + s)) t (by rw [List.length_drop]; omega)]
    rw [show block (W.1.drop (i + s)) (j - (i + s)) t = block W.1 j t by
        rw [block, block, List.drop_drop, show i + s + (j - (i + s)) = j by omega],
      List.drop_drop, show i + s + (j - (i + s) + t) = j + t by omega, hAdef, hBdef, hCdef]
    simp only [List.append_assoc]
  have hAj : ((A ++ arcs (block W.1 i s)) ++ Bm).length = j := by
    rw [List.length_append, List.length_append, hA, hBm, length_arcs, block, List.length_take,
      List.length_drop]
    omega
  have e₁ : arcs W.1 = (A ++ arcs (block W.1 i s)) ++ ((Bm ++ arcs (block W.1 j t)) ++ C) := by
    rw [e]; simp only [List.append_assoc]
  have m₁ := W.arcs_merge_of (i := j) (s := t) hj rfl (List.ne_nil_of_length_pos (by omega)) hAj e
  have m₂ := W.arcs_merge_of (i := i) (s := s) (by omega) rfl
    (List.ne_nil_of_length_pos (by omega)) hA e₁
  have hs₁ := W.size_merge (i := j) (s := t) (by omega) hj
  have hs₂ := W.size_merge (i := i) (s := s) (by omega) (by omega)
  have b₁ : block (W.merge j t hj).1 i s = block W.1 i s := List.ext_getElem? fun k => by
    simp only [getElem?_block, W.getElem?_merge]
    split_ifs <;> first | rfl | omega
  have b₂ : block (W.merge i s (by omega)).1 (j + 1 - s) t = block W.1 j t :=
    List.ext_getElem? fun k => by
      simp only [getElem?_block, W.getElem?_merge]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  have hm : ((W.merge i s (by omega)).merge (j + 1 - s) t (by omega)).1 =
      ((W.merge j t hj).merge i s (by omega)).1 := List.ext_getElem? fun k => by
    simp only [ClosedWord.getElem?_merge]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have e₃ : arcs (W.merge j t hj).1 = (A ++ arcs (block W.1 i s)) ++
      ((Bm ++ [span (block W.1 j t) (List.ne_nil_of_length_pos (by omega))]) ++ C) := by
    rw [← m₁]; simp only [List.append_assoc]
  have hAj' : ((A ++ [span (block W.1 i s) (List.ne_nil_of_length_pos (by omega))]) ++
      Bm).length = j + 1 - s := by
    rw [List.length_append, List.length_append, hA, hBm, List.length_singleton]
    omega
  have e₄ : arcs (W.merge i s (by omega)).1 =
      (((A ++ [span (block W.1 i s) (List.ne_nil_of_length_pos (by omega))]) ++ Bm) ++
        arcs (block W.1 j t)) ++ C := by
    rw [← m₂]; simp only [List.append_assoc]
  rw [Φ.wordOp_incl ht hj hB₂ rfl rfl hAj e m₁, map_zsmul,
    Φ.wordOp_incl (W' := (W.merge j t hj).merge i s (by omega)) hs (by omega) hB₁ b₁ rfl hA e₃
      ((W.merge j t hj).arcs_merge_of (by omega) b₁ _ hA e₃),
    Φ.wordOp_incl hs (by omega) hB₁ rfl rfl hA e₁ m₂, map_zsmul,
    Φ.wordOp_incl (W' := (W.merge j t hj).merge i s (by omega)) ht (by omega) hB₂ b₂ hm hAj' e₄
      (((W.merge i s (by omega)).arcs_merge_of (by omega) b₂ _ hAj' e₄).trans
        (congrArg arcs hm))]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hs₁, hs₂]
  refine Φ.incl_place_place (.mult (block W.1 i s) hB₁) (.mult (block W.1 j t) hB₂)
    e₁ m₂ e₄ _ e m₁ e₃ _ ?_ x
  simp only [Disc.deg, block, List.length_take, List.length_drop]
  rw [min_eq_left (by omega), min_eq_left (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  exact ⟨((i : ℤ) - i) + s - (s : ℤ) * t + t + s - 2, by ring⟩


theorem wordD_wordOp {i T n : ℕ} {x : Φ.WordValues} (hT : 2 ≤ T) (hi : i + T ≤ n)
    (hx : x ∈ Φ.wordLength n) :
    Φ.wordD (Φ.wordOp i T x) + Φ.wordOp i T (Φ.wordD x) +
      ∑ p ∈ (Finset.range (T + 1) ×ˢ Finset.range T).filter
          (fun p => 2 ≤ p.2 ∧ p.1 + p.2 ≤ T),
        Φ.wordOp i (T + 1 - p.2) (Φ.wordOp (i + p.1) p.2 x) = 0 := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => ?_) fun W hW x => ?_
  · simp only [map_add, Finset.sum_add_distrib]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hy hz).trans (add_zero 0))
    abel
  subst hW
  have hl := W.length_eq
  have hB := length_block W.1 i T (by omega) hT
  have hBl : (block W.1 i T).length = T + 1 := by
    rw [block, List.length_take, List.length_drop]; omega
  have hA : (arcs (W.1.take (i + 1))).length = i := by
    rw [length_arcs, List.length_take]; omega
  have e := arcs_eq_block W.1 i T (by omega)
  have e' := W.arcs_merge i T hi
  have hsz := W.size_merge (i := i) (s := T) (by omega) hi
  rw [Φ.wordOp_incl hT hi hB rfl rfl hA e e', map_zsmul, wordD_incl, wordD_incl, map_zsmul,
    Φ.wordOp_incl hT hi hB rfl rfl hA e e', smul_smul, smul_smul, ← Units.val_mul,
    ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, hsz]
  have hab : Even ((i : ℤ) + T * ((W.size : ℤ) - i - T) + (((W.size + 1 - T : ℕ) : ℤ) - 1) +
      (Disc.mult (block W.1 i T) hB).deg dim -
        ((W.size : ℤ) - 1 + ((i : ℤ) + T * ((W.size : ℤ) - i - T))) + 1) := by
    simp only [Disc.deg, hBl]
    rw [Nat.cast_sub (by omega)]
    push_cast
    exact ⟨0, by ring⟩
  refine (congrArg₂ (· + ·) ((Φ.incl_d_place (.mult (block W.1 i T) hB) _ _ hab x).trans
    (congrArg (fun y => _ • Φ.wordIncl _ (Φ.perm (IntervalPerm.ofEq e') y))
      (Φ.discBoundary_place (block W.1 i T) hB _ _ (Φ.perm (IntervalPerm.ofEq e) x)))) rfl).trans ?_
  simp only [map_neg, smul_neg, neg_add_eq_zero, map_sum, Finset.smul_sum]
  rw [Finset.sum_filter,
    ← Finset.sum_subset (s₁ := Finset.range (block W.1 i T).length ×ˢ Finset.range T) (by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range, hBl] at hp ⊢
      omega) (fun p hp hp' => by
      simp only [Finset.mem_product, Finset.mem_range, hBl] at hp hp'
      rw [dif_neg (by omega)]
      simp)]
  rw [show Finset.range (T + 1) ×ˢ Finset.range T =
    Finset.range (block W.1 i T).length ×ˢ Finset.range T by rw [hBl]]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨r, t⟩ := p
  simp only [Finset.mem_product, Finset.mem_range, hBl] at hp
  by_cases hrt : 2 ≤ t ∧ r + t ≤ T
  · rw [dif_pos ⟨by omega, hrt.1, by omega⟩, if_pos hrt, map_zsmul, map_zsmul, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    have b₁ : block (block W.1 i T) r t = block W.1 (i + r) t := List.ext_getElem? fun k => by
      simp only [getElem?_block]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    have hA₁ : (arcs (W.1.take (i + 1)) ++ arcs ((block W.1 i T).take (r + 1))).length = i + r := by
      rw [List.length_append, hA, length_arcs ((block W.1 i T).take (r + 1)), List.length_take, hBl]
      omega
    have e₁ : arcs W.1 =
        ((arcs (W.1.take (i + 1)) ++ arcs ((block W.1 i T).take (r + 1))) ++
          arcs (block (block W.1 i T) r t)) ++
          (arcs ((block W.1 i T).drop (r + t)) ++ arcs (W.1.drop (i + T))) := by
      conv_lhs => rw [e, arcs_eq_block (block W.1 i T) r t (by omega)]
      simp only [List.append_assoc]
    have m₁ := W.arcs_merge_of (i := i + r) (s := t) (by omega) b₁.symm
      (block_ne_nil _ r t (by omega)) hA₁ e₁
    have hs₁ := W.size_merge (i := i + r) (s := t) (by omega) (by omega)
    have b₂ : block (W.merge (i + r) t (by omega)).1 i (T + 1 - t) =
        outer (block W.1 i T) r t := List.ext_getElem? fun k => by
      rw [getElem?_outer (by omega)]
      simp only [getElem?_block, W.getElem?_merge]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    have hm : ((W.merge (i + r) t (by omega)).merge i (T + 1 - t) (by omega)).1 =
        (W.merge i T hi).1 := List.ext_getElem? fun k => by
      simp only [ClosedWord.getElem?_merge]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    have e₂ : arcs (W.merge (i + r) t (by omega)).1 =
        (arcs (W.1.take (i + 1)) ++ arcs (outer (block W.1 i T) r t)) ++
          arcs (W.1.drop (i + T)) := by
      rw [← m₁, ← arcs_outer (block W.1 i T) r t (by omega)]
      simp only [List.append_assoc]
    rw [Φ.wordOp_incl hrt.1 (by omega) (length_block _ r t (by omega) hrt.1) b₁.symm rfl hA₁ e₁ m₁,
      map_zsmul, Φ.wordOp_incl (W' := W.merge i T hi) (by omega) (by omega)
        (length_outer _ r t (by omega) (by omega)) b₂ hm hA e₂
        (((W.merge (i + r) t (by omega)).arcs_merge_of (by omega) b₂ _ hA e₂).trans
          (congrArg arcs hm)), smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    refine negOnePow_smul_congr ?_ (congrArg _ ?_)
    · rw [hs₁, hBl, show ((W.size + 1 - T : ℕ) : ℤ) = (W.size : ℤ) + 1 - T by omega,
        show ((W.size + 1 - t : ℕ) : ℤ) = (W.size : ℤ) + 1 - t by omega,
        show ((T + 1 - t : ℕ) : ℤ) = (T : ℤ) + 1 - t by omega]
      push_cast
      exact ⟨0, by ring⟩
    · exact (Φ.place_two_congr (.mult (outer (block W.1 i T) r t) _)
        (.mult (block (block W.1 i T) r t) _) _ _ _ _ _ _ _ _ _ _).symm
  · rw [if_neg hrt, dif_neg (by omega)]
    simp

theorem wordD_wordUnit {p n : ℕ} {x : Φ.WordValues} (hp : p ≤ n) (hx : x ∈ Φ.wordLength n) :
    Φ.wordD (Φ.wordUnit p x) = -Φ.wordUnit p (Φ.wordD x) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp)
    (fun y z hy hz => by simp only [map_add, hy, hz, neg_add])
    fun W hW x => ?_
  subst hW
  rw [eq_neg_iff_add_eq_zero]
  have hl := W.length_eq
  have hA : (arcs (W.1.take (p + 1))).length = p := by
    rw [length_arcs, List.length_take]; omega
  have e : arcs W.1 = (arcs (W.1.take (p + 1)) ++ []) ++ arcs (W.1.drop p) := by
    rw [List.append_nil, arcs_append_drop W.1 p (by omega)]
  have e' := W.arcs_insertUnit p hp
  rw [Φ.wordUnit_incl hp rfl rfl hA e e', map_zsmul, wordD_incl, wordD_incl, map_zsmul,
    Φ.wordUnit_incl hp rfl rfl hA e e', smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add, W.size_insertUnit hp]
  refine (Φ.incl_d_place (.unit _) _ _ ⟨?_, ?_⟩ x).trans ?_
  · exact 1
  · simp only [Disc.deg]; push_cast; ring
  · simp [IntervalFunctor.discBoundary]

theorem wordRot_wordUnit {p n : ℕ} {x : Φ.WordValues} (hp : p < n) (hx : x ∈ Φ.wordLength n) :
    Φ.wordRot (Φ.wordUnit p x) = Φ.wordUnit (p + 1) (Φ.wordRot x) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by simp only [map_add, hy, hz])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have hA : (arcs (W.1.take (p + 1))).length = p := by
    rw [length_arcs, List.length_take]; omega
  rcases (arcs (W.1.drop p)).eq_nil_or_concat with h | ⟨C₀, z, h⟩
  · have := congrArg List.length h
    rw [length_arcs, List.length_drop, List.length_nil] at this
    omega
  rw [List.concat_eq_append] at h
  have e : arcs W.1 = (arcs (W.1.take (p + 1)) ++ []) ++ (C₀ ++ [z]) := by
    rw [List.append_nil, ← h, arcs_append_drop W.1 p (by omega)]
  have e₁ : arcs W.rot.1 = (([z] ++ arcs (W.1.take (p + 1))) ++ []) ++ C₀ := by
    rw [W.arcs_rot_of (X := arcs (W.1.take (p + 1)) ++ C₀) (z := z)
      (by rw [e, List.append_nil, List.append_assoc])]
    simp
  have hp' : p + 1 ≤ W.rot.size := by rw [W.size_rot]; omega
  have ha : W.rot.1[p + 1]'(by have := W.rot.length_eq; omega) = W.1[p] := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, W.getElem?_rot,
      if_neg (by omega), if_pos (by omega)]
    rfl
  have hm : (W.rot.insertUnit (p + 1) hp').1 = (W.insertUnit p hp.le).rot.1 :=
    List.ext_getElem? fun k => by
      simp only [ClosedWord.getElem?_insertUnit, ClosedWord.getElem?_rot,
        W.size_insertUnit hp.le]
      split_ifs <;> first | rfl | omega
  have hA₁ : ([z] ++ arcs (W.1.take (p + 1))).length = p + 1 := by simp [hA]
  let σ : IntervalPerm (arcs W.1) (arcs W.rot.1) :=
    ((IntervalPerm.ofEq (show arcs W.1 = (arcs (W.1.take (p + 1)) ++ C₀) ++ [z] by
      rw [e, List.append_nil, List.append_assoc])).trans (IntervalPerm.swap _ _)).trans
      (IntervalPerm.ofEq (show [z] ++ (arcs (W.1.take (p + 1)) ++ C₀) = arcs W.rot.1 by
        rw [e₁, List.append_nil]; simp only [List.append_assoc]))
  let σ' : IntervalPerm (arcs (W.insertUnit p hp.le).1) (arcs (W.insertUnit p hp.le).rot.1) :=
    (IntervalPerm.ofEq (W.insertUnit p hp.le).arcs_eq_dropLast).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.insertUnit p hp.le).arcs_rot.symm))
  have len := congrArg List.length e
  simp only [List.length_append, List.length_singleton, List.length_nil, W.length_arcs_val] at len
  rw [Φ.wordUnit_incl (W' := W.insertUnit p hp.le) hp.le rfl rfl hA e
      (W.arcs_insertUnit_of hp.le rfl hA e), map_zsmul,
    Φ.wordRot_incl (W' := (W.insertUnit p hp.le).rot) (σ := σ') rfl (fun j hj => by
      have := (W.insertUnit p hp.le).length_eq
      simp only [σ', IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        length_arcs, List.length_dropLast, List.length_singleton]
      split_ifs <;> omega),
    Φ.wordRot_incl (W' := W.rot) (σ := σ) rfl (fun j hj => by
      simp only [σ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        List.length_append, List.length_singleton]
      split_ifs <;> omega), map_zsmul,
    Φ.wordUnit_incl (W' := (W.insertUnit p hp.le).rot) hp' ha hm hA₁ e₁
      ((W.rot.arcs_insertUnit_of hp' ha hA₁ e₁).trans (congrArg arcs hm)), smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
    W.size_insertUnit hp.le]
  refine negOnePow_smul_congr ⟨0, by push_cast; ring⟩ (congrArg _ ?_)
  have lm : (arcs (W.insertUnit p hp.le).1.dropLast).length = p + C₀.length + 1 := by
    have := (W.insertUnit p hp.le).length_eq
    rw [length_arcs, List.length_dropLast, this, W.size_insertUnit hp.le]
    omega
  refine Φ.place_move (g := .unit _) ((((IntervalPerm.ofEq
    (List.append_assoc [z] _ C₀)).trans
    (IntervalPerm.swap [z] (arcs (W.1.take (p + 1)) ++ C₀))).trans
      (IntervalPerm.ofEq (List.append_assoc _ C₀ [z])))) ?_ ?_ x
  all_goals
    try dsimp only [σ, σ', Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    try rw [congrArg List.length e]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append, IntervalPerm.dest_swap,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        hA, lm, if_pos, if_neg] at hi ⊢
      omega

theorem wordRot_wordUnit_last {n : ℕ} {x : Φ.WordValues} (hx : x ∈ Φ.wordLength n) :
    Φ.wordRot (Φ.wordUnit n x) = Φ.wordUnit 0 x := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by simp only [map_add, hy, hz])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have hA : (arcs W.1).length = W.size := W.length_arcs_val
  have e : arcs W.1 = (arcs W.1 ++ []) ++ [] := by simp
  have e₀ : arcs W.1 = (([] : List (Λ × Λ)) ++ []) ++ arcs W.1 := by simp
  have ha : W.1[0]'(by omega) = W.1[W.size]'(by omega) := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, W.getElem?_size]
  have hm : (W.insertUnit 0 (Nat.zero_le _)).1 = (W.insertUnit W.size le_rfl).rot.1 :=
    List.ext_getElem? fun k => by
      simp only [ClosedWord.getElem?_insertUnit, ClosedWord.getElem?_rot,
        W.size_insertUnit le_rfl]
      split_ifs <;> first | rfl | omega | (congr 1; omega) |
        (subst_vars; rw [Nat.add_sub_cancel, W.getElem?_size]) |
        exact List.getElem?_eq_none (by omega)
  let σ' : IntervalPerm (arcs (W.insertUnit W.size le_rfl).1)
      (arcs (W.insertUnit W.size le_rfl).rot.1) :=
    (IntervalPerm.ofEq (W.insertUnit W.size le_rfl).arcs_eq_dropLast).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.insertUnit W.size le_rfl).arcs_rot.symm))
  rw [Φ.wordUnit_incl (W' := W.insertUnit W.size le_rfl) le_rfl rfl rfl hA e
      (W.arcs_insertUnit_of le_rfl rfl hA e), map_zsmul,
    Φ.wordRot_incl (W' := (W.insertUnit W.size le_rfl).rot) (σ := σ') rfl (fun j hj => by
      have := (W.insertUnit W.size le_rfl).length_eq
      simp only [σ', IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
        length_arcs, List.length_dropLast, List.length_singleton]
      split_ifs <;> omega),
    Φ.wordUnit_incl (W' := (W.insertUnit W.size le_rfl).rot) (Nat.zero_le _) ha hm
      List.length_nil e₀
      ((W.arcs_insertUnit_of (Nat.zero_le _) ha List.length_nil e₀).trans (congrArg arcs hm)),
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add, W.size_insertUnit le_rfl]
  refine negOnePow_smul_congr ⟨(W.size : ℤ), by push_cast; ring⟩ (congrArg _ ?_)
  have lm : (arcs (W.insertUnit W.size le_rfl).1.dropLast).length = W.size := by
    have := (W.insertUnit W.size le_rfl).length_eq
    rw [length_arcs, List.length_dropLast, this, W.size_insertUnit le_rfl]
    omega
  refine (Φ.place_move (g := .unit _) (τ₂' := IntervalPerm.refl (arcs W.1))
    (τ₁' := IntervalPerm.ofEq e₀) (IntervalPerm.ofEq (show [] ++ arcs W.1 = arcs W.1 ++ [] by
      rw [List.nil_append, List.append_nil])) ?_ ?_ x).trans (by rw [Φ.perm_refl]; rfl)
  all_goals
    try dsimp only [σ', Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    try simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append, IntervalPerm.dest_swap,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        W.length_arcs_val, lm, if_pos, if_neg] at hi ⊢ <;> omega

theorem wordUnit_wordUnit {i j n : ℕ} {x : Φ.WordValues} (hij : i ≤ j) (hj : j ≤ n)
    (hx : x ∈ Φ.wordLength n) :
    Φ.wordUnit i (Φ.wordUnit j x) + Φ.wordUnit (j + 1) (Φ.wordUnit i x) = 0 := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => ?_) fun W hW x => ?_
  · simp only [map_add]
    rw [add_add_add_comm, hy, hz, add_zero]
  subst hW
  have hl := W.length_eq
  obtain ⟨A, hAdef⟩ : ∃ A, arcs (W.1.take (i + 1)) = A := ⟨_, rfl⟩
  obtain ⟨Bm, hBdef⟩ : ∃ Bm, arcs ((W.1.drop i).take (j - i + 1)) = Bm := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, arcs (W.1.drop j) = C := ⟨_, rfl⟩
  have hA : A.length = i := by rw [← hAdef, length_arcs, List.length_take]; omega
  have hBm : Bm.length = j - i := by
    rw [← hBdef, length_arcs, List.length_take, List.length_drop]; omega
  have e : arcs W.1 = (((A ++ []) ++ Bm) ++ []) ++ C := by
    conv_lhs => rw [← arcs_append_drop W.1 i (by omega),
      ← arcs_append_drop (W.1.drop i) (j - i) (by rw [List.length_drop]; omega)]
    rw [List.drop_drop, show i + (j - i) = j by omega, hAdef, hBdef, hCdef]
    simp
  have e₁ : arcs W.1 = (A ++ []) ++ ((Bm ++ []) ++ C) := by rw [e]; simp
  have hAj : ((A ++ []) ++ Bm).length = j := by simp; omega
  have m₁ := W.arcs_insertUnit_of hj rfl hAj e
  have m₂ := W.arcs_insertUnit_of (p := i) (by omega) rfl hA e₁
  have hs₁ := W.size_insertUnit hj
  have hs₂ := W.size_insertUnit (p := i) (by omega)
  have a₁ : (W.insertUnit j hj).1[i]'(by have := (W.insertUnit j hj).length_eq; omega) =
      W.1[i]'(by omega) := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, W.getElem?_insertUnit,
      if_pos hij]
  have a₂ : (W.insertUnit i (by omega)).1[j + 1]'(by
      have := (W.insertUnit i (hij.trans hj)).length_eq; omega) = W.1[j]'(by omega) := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, W.getElem?_insertUnit,
      if_neg (by omega)]
    rfl
  have hm : ((W.insertUnit i (by omega)).insertUnit (j + 1) (by omega)).1 =
      ((W.insertUnit j hj).insertUnit i (by omega)).1 := List.ext_getElem? fun k => by
    simp only [ClosedWord.getElem?_insertUnit]
    split_ifs <;> first | rfl | omega
  have e₃ : arcs (W.insertUnit j hj).1 =
      (A ++ []) ++ ((Bm ++ [(W.1[j]'(by omega), W.1[j]'(by omega))]) ++ C) := by
    rw [← m₁]; simp
  have hAj' : ((A ++ [(W.1[i]'(by omega), W.1[i]'(by omega))]) ++ Bm).length = j + 1 := by
    simp; omega
  have e₄ : arcs (W.insertUnit i (by omega)).1 =
      (((A ++ [(W.1[i]'(by omega), W.1[i]'(by omega))]) ++ Bm) ++ []) ++ C := by
    rw [← m₂]; simp
  rw [Φ.wordUnit_incl hj rfl rfl hAj e m₁, map_zsmul,
    Φ.wordUnit_incl (W' := (W.insertUnit j hj).insertUnit i (by omega)) (by omega) a₁ rfl hA e₃
      ((W.insertUnit j hj).arcs_insertUnit_of (by omega) a₁ hA e₃),
    Φ.wordUnit_incl (by omega) rfl rfl hA e₁ m₂, map_zsmul,
    Φ.wordUnit_incl (W' := (W.insertUnit j hj).insertUnit i (by omega)) (by omega) a₂ hm hAj' e₄
      (((W.insertUnit i (by omega)).arcs_insertUnit_of (by omega) a₂ hAj' e₄).trans
        (congrArg arcs hm))]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  refine Φ.incl_place_place (.unit (W.1[i]'(by omega))) (.unit (W.1[j]'(by omega)))
    e₁ m₂ e₄ _ e m₁ e₃ _ ⟨0, ?_⟩ x
  simp only [Disc.deg]
  push_cast
  ring


theorem wordOp_wordUnit_after {i s p n : ℕ} {x : Φ.WordValues} (hs : 2 ≤ s) (hip : i + s ≤ p)
    (hp : p ≤ n) (hx : x ∈ Φ.wordLength n) :
    Φ.wordOp i s (Φ.wordUnit p x) = -Φ.wordUnit (p + 1 - s) (Φ.wordOp i s x) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp)
    (fun y z hy hz => by simp only [map_add, hy, hz, neg_add])
    fun W hW x => ?_
  subst hW
  rw [eq_neg_iff_add_eq_zero]
  have hl := W.length_eq
  have hB₁ := length_block W.1 i s (by omega) hs
  obtain ⟨A, hAdef⟩ : ∃ A, arcs (W.1.take (i + 1)) = A := ⟨_, rfl⟩
  obtain ⟨Bm, hBdef⟩ : ∃ Bm, arcs ((W.1.drop (i + s)).take (p - (i + s) + 1)) = Bm := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, arcs (W.1.drop p) = C := ⟨_, rfl⟩
  have hA : A.length = i := by rw [← hAdef, length_arcs, List.length_take]; omega
  have hBm : Bm.length = p - (i + s) := by
    rw [← hBdef, length_arcs, List.length_take, List.length_drop]; omega
  have e : arcs W.1 = (((A ++ arcs (block W.1 i s)) ++ Bm) ++ []) ++ C := by
    conv_lhs => rw [arcs_eq_block W.1 i s (by omega),
      ← arcs_append_drop (W.1.drop (i + s)) (p - (i + s)) (by rw [List.length_drop]; omega)]
    rw [List.drop_drop, show i + s + (p - (i + s)) = p by omega, hAdef, hBdef, hCdef]
    simp
  have e₁ : arcs W.1 = (A ++ arcs (block W.1 i s)) ++ ((Bm ++ []) ++ C) := by rw [e]; simp
  have hAj : ((A ++ arcs (block W.1 i s)) ++ Bm).length = p := by
    rw [List.length_append, List.length_append, hA, hBm, length_arcs, block, List.length_take,
      List.length_drop]
    omega
  have m₁ := W.arcs_insertUnit_of hp rfl hAj e
  have m₂ := W.arcs_merge_of (i := i) (s := s) (by omega) rfl
    (List.ne_nil_of_length_pos (by omega)) hA e₁
  have hs₁ := W.size_insertUnit hp
  have hs₂ := W.size_merge (i := i) (s := s) (by omega) (by omega)
  have b₁ : block (W.insertUnit p hp).1 i s = block W.1 i s := List.ext_getElem? fun k => by
    simp only [getElem?_block, W.getElem?_insertUnit]
    split_ifs <;> first | rfl | omega
  have a₂ : (W.merge i s (by omega)).1[p + 1 - s]'(by
      have := (W.merge i s (show i + s ≤ W.size by omega)).length_eq; omega) =
      W.1[p]'(by omega) := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, W.getElem?_merge]
    split_ifs <;> first | omega | (congr 1; omega)
  have hm : ((W.merge i s (by omega)).insertUnit (p + 1 - s) (by omega)).1 =
      ((W.insertUnit p hp).merge i s (by omega)).1 := List.ext_getElem? fun k => by
    simp only [ClosedWord.getElem?_merge, ClosedWord.getElem?_insertUnit]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have e₃ : arcs (W.insertUnit p hp).1 = (A ++ arcs (block W.1 i s)) ++
      ((Bm ++ [(W.1[p]'(by omega), W.1[p]'(by omega))]) ++ C) := by
    rw [← m₁]; simp
  have hAj' : ((A ++ [span (block W.1 i s) (List.ne_nil_of_length_pos (by omega))]) ++
      Bm).length = p + 1 - s := by
    rw [List.length_append, List.length_append, hA, hBm, List.length_singleton]
    omega
  have e₄ : arcs (W.merge i s (by omega)).1 =
      (((A ++ [span (block W.1 i s) (List.ne_nil_of_length_pos (by omega))]) ++ Bm) ++ []) ++ C :=
        by
    rw [← m₂]; simp
  rw [Φ.wordUnit_incl hp rfl rfl hAj e m₁, map_zsmul,
    Φ.wordOp_incl (W' := (W.insertUnit p hp).merge i s (by omega)) hs (by omega) hB₁ b₁ rfl hA e₃
      ((W.insertUnit p hp).arcs_merge_of (by omega) b₁ _ hA e₃),
    Φ.wordOp_incl hs (by omega) hB₁ rfl rfl hA e₁ m₂, map_zsmul,
    Φ.wordUnit_incl (W' := (W.insertUnit p hp).merge i s (by omega)) (by omega) a₂ hm hAj' e₄
      (((W.merge i s (by omega)).arcs_insertUnit_of (by omega) a₂ hAj' e₄).trans
        (congrArg arcs hm))]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hs₁]
  refine Φ.incl_place_place (.mult (block W.1 i s) hB₁) (.unit (W.1[p]'(by omega)))
    e₁ m₂ e₄ _ e m₁ e₃ _ ⟨(s : ℤ), ?_⟩ x
  simp only [Disc.deg]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring


theorem wordOp_wordUnit_before {i s p n : ℕ} {x : Φ.WordValues} (hs : 2 ≤ s) (hpi : p ≤ i)
    (hi : i + s ≤ n) (hx : x ∈ Φ.wordLength n) :
    Φ.wordOp (i + 1) s (Φ.wordUnit p x) = -Φ.wordUnit p (Φ.wordOp i s x) := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp)
    (fun y z hy hz => by simp only [map_add, hy, hz, neg_add])
    fun W hW x => ?_
  subst hW
  rw [eq_neg_iff_add_eq_zero]
  have hl := W.length_eq
  have hB₂ := length_block W.1 i s (by omega) hs
  obtain ⟨A, hAdef⟩ : ∃ A, arcs (W.1.take (p + 1)) = A := ⟨_, rfl⟩
  obtain ⟨Bm, hBdef⟩ : ∃ Bm, arcs ((W.1.drop p).take (i - p + 1)) = Bm := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, arcs (W.1.drop (i + s)) = C := ⟨_, rfl⟩
  have hA : A.length = p := by rw [← hAdef, length_arcs, List.length_take]; omega
  have hBm : Bm.length = i - p := by
    rw [← hBdef, length_arcs, List.length_take, List.length_drop]; omega
  have e : arcs W.1 = (((A ++ []) ++ Bm) ++ arcs (block W.1 i s)) ++ C := by
    conv_lhs => rw [← arcs_append_drop W.1 p (by omega),
      arcs_eq_block (W.1.drop p) (i - p) s (by rw [List.length_drop]; omega)]
    rw [show block (W.1.drop p) (i - p) s = block W.1 i s by
        rw [block, block, List.drop_drop, show p + (i - p) = i by omega],
      List.drop_drop, show p + (i - p + s) = i + s by omega, hAdef, hBdef, hCdef]
    simp
  have e₁ : arcs W.1 = (A ++ []) ++ ((Bm ++ arcs (block W.1 i s)) ++ C) := by rw [e]; simp
  have hAj : ((A ++ []) ++ Bm).length = i := by simp; omega
  have m₁ := W.arcs_merge_of hi rfl (List.ne_nil_of_length_pos (by omega)) hAj e
  have m₂ := W.arcs_insertUnit_of (p := p) (by omega) rfl hA e₁
  have hs₁ := W.size_merge (i := i) (s := s) (by omega) hi
  have hs₂ := W.size_insertUnit (p := p) (by omega)
  have b₂ : block (W.insertUnit p (by omega)).1 (i + 1) s = block W.1 i s :=
    List.ext_getElem? fun k => by
      simp only [getElem?_block, W.getElem?_insertUnit]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  have a₁ : (W.merge i s hi).1[p]'(by have := (W.merge i s hi).length_eq; omega) =
      W.1[p]'(by omega) := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, W.getElem?_merge, if_pos hpi]
  have hm : ((W.merge i s hi).insertUnit p (by omega)).1 =
      ((W.insertUnit p (by omega)).merge (i + 1) s (by omega)).1 := List.ext_getElem? fun k => by
    simp only [ClosedWord.getElem?_merge, ClosedWord.getElem?_insertUnit]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have e₃ : arcs (W.merge i s hi).1 = (A ++ []) ++
      ((Bm ++ [span (block W.1 i s) (List.ne_nil_of_length_pos (by omega))]) ++ C) := by
    rw [← m₁]; simp
  have hAj' : ((A ++ [(W.1[p]'(by omega), W.1[p]'(by omega))]) ++ Bm).length = i + 1 := by
    simp; omega
  have e₄ : arcs (W.insertUnit p (by omega)).1 =
      (((A ++ [(W.1[p]'(by omega), W.1[p]'(by omega))]) ++ Bm) ++ arcs (block W.1 i s)) ++ C := by
    rw [← m₂]; simp
  rw [Φ.wordUnit_incl (by omega) rfl rfl hA e₁ m₂, map_zsmul,
    Φ.wordOp_incl (W' := (W.insertUnit p (by omega)).merge (i + 1) s (by omega)) hs (by omega) hB₂
      b₂ rfl hAj' e₄ ((W.insertUnit p (by omega)).arcs_merge_of (by omega) b₂ _ hAj' e₄),
    Φ.wordOp_incl hs hi hB₂ rfl rfl hAj e m₁, map_zsmul,
    Φ.wordUnit_incl (W' := (W.insertUnit p (by omega)).merge (i + 1) s (by omega)) (by omega)
      a₁ hm hA e₃ (((W.merge i s hi).arcs_insertUnit_of (by omega) a₁ hA e₃).trans
        (congrArg arcs hm))]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hs₂]
  rw [add_comm]
  refine Φ.incl_place_place (.unit (W.1[p]'(by omega))) (.mult (block W.1 i s) hB₂)
    e₁ m₂ e₄ _ e m₁ e₃ _ ⟨0, ?_⟩ x
  simp only [Disc.deg]
  push_cast
  ring


theorem wordOp_wordUnit_higher {i s p n : ℕ} {x : Φ.WordValues} (hs : 3 ≤ s) (hip : i ≤ p)
    (hps : p < i + s) (hi : i + s ≤ n + 1) (hx : x ∈ Φ.wordLength n) :
    Φ.wordOp i s (Φ.wordUnit p x) = 0 := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp)
    (fun y z hy hz => by simp only [map_add, hy, hz, add_zero])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have hp : p ≤ W.size := by omega
  have hsz := W.size_insertUnit hp
  have hlen := (W.insertUnit p hp).length_eq
  obtain ⟨L, hLdef⟩ : ∃ L, block (W.insertUnit p hp).1 i s = L := ⟨_, rfl⟩
  have hLl : L.length = s + 1 := by
    rw [← hLdef, block, List.length_take, List.length_drop]; omega
  have t₁ : L.take (p - i + 1) = (block W.1 i (s - 1)).take (p - i + 1) :=
    List.ext_getElem? fun k => by
      simp only [List.getElem?_take, ← hLdef, getElem?_block, W.getElem?_insertUnit]
      split_ifs <;> first | rfl | omega
  have t₂ : L.drop (p - i + 1) = (block W.1 i (s - 1)).drop (p - i) :=
    List.ext_getElem? fun k => by
      simp only [List.getElem?_drop, ← hLdef, getElem?_block, W.getElem?_insertUnit]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  have hq : p - i + 1 < L.length := by omega
  have hL₀ : L[p - i]'(by omega) = W.1[p]'(by omega) := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [← hLdef, getElem?_block, W.getElem?_insertUnit]
    split_ifs <;> first | omega | exact congrArg (fun k => W.1[k]?) (by omega)
  have hL₁ : L[p - i]'(by omega) = L[p - i + 1] := by
    apply Option.some_injective
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [← hLdef, getElem?_block, W.getElem?_insertUnit]
    split_ifs <;> first | omega | exact congrArg (fun k => W.1[k]?) (by omega)
  have e : arcs W.1 = ((arcs (W.1.take (i + 1)) ++ arcs (L.take (p - i + 1))) ++ []) ++
      (arcs (L.drop (p - i + 1)) ++ arcs (W.1.drop (i + (s - 1)))) := by
    conv_lhs => rw [arcs_eq_block W.1 i (s - 1) (by omega),
      ← arcs_append_drop (block W.1 i (s - 1)) (p - i)
        (by rw [block, List.length_take, List.length_drop]; omega)]
    rw [t₁, t₂]
    simp
  have hA : (arcs (W.1.take (i + 1)) ++ arcs (L.take (p - i + 1))).length = p := by
    rw [List.length_append, length_arcs (W.1.take (i + 1)), length_arcs (L.take _),
      List.length_take, List.length_take, hLl]
    omega
  have m := W.arcs_insertUnit_of hp hL₀.symm hA e
  have hA₀ : (arcs (W.1.take (i + 1))).length = i := by
    rw [length_arcs, List.length_take]; omega
  have e₂ : arcs (W.insertUnit p hp).1 =
      (arcs (W.1.take (i + 1)) ++ arcs L) ++ arcs (W.1.drop (i + (s - 1))) := by
    rw [← m, ← nil_append_arcs_unit L (p - i) hq hL₁]
    simp only [List.append_assoc]
  rw [Φ.wordUnit_incl hp hL₀.symm rfl hA e m, map_zsmul,
    Φ.wordOp_incl (W' := (W.insertUnit p hp).merge i s (by omega)) (by omega) (by omega)
      (show 3 ≤ L.length by omega) hLdef rfl hA₀ e₂
      ((W.insertUnit p hp).arcs_merge_of (by omega) hLdef _ hA₀ e₂)]
  have hz := Φ.place_unit_higher L (by omega) (by omega) (p - i) hq hL₁
    (arcs (W.1.take (i + 1))) (arcs (W.1.drop (i + (s - 1))))
    (Φ.perm (IntervalPerm.ofEq (show arcs W.1 =
      (arcs (W.1.take (i + 1)) ++ arcs (L.take (p - i + 1))) ++
        (arcs (L.drop (p - i + 1)) ++ arcs (W.1.drop (i + (s - 1)))) by rw [e, List.append_nil])) x)
  rw [Φ.perm_ofEq_trans] at hz
  erw [Φ.perm_ofEq_trans, hz, map_zero, map_zero]
  simp

theorem wordOp_wordUnit_right {i n : ℕ} {x : Φ.WordValues} (hi : i + 1 ≤ n)
    (hx : x ∈ Φ.wordLength n) : Φ.wordOp i 2 (Φ.wordUnit i x) = x := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp) (fun y z hy hz => by simp only [map_add, hy, hz])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have hp : i ≤ W.size := by omega
  have hsz := W.size_insertUnit hp
  have hlen := (W.insertUnit i hp).length_eq
  have hb₀ : arcs (block W.1 i 1) = [(W.1[i]'(by omega), W.1[i + 1]'(by omega))] := by
    rw [show block W.1 i 1 = [W.1[i]'(by omega), W.1[i + 1]'(by omega)] from
      List.ext_getElem? fun k => by
        rw [getElem?_block]
        rcases k with _ | _ | k <;>
          simp [show i < W.1.length by omega,
            show i + 1 < W.1.length by omega]]
    rfl
  have hb : block (W.insertUnit i hp).1 i 2 =
      [W.1[i]'(by omega), W.1[i]'(by omega), W.1[i + 1]'(by omega)] := by
    refine List.ext_getElem? fun k => ?_
    rw [getElem?_block]
    rcases k with _ | _ | _ | k <;> simp [W.getElem?_insertUnit,
      show i < W.1.length by omega, show i + 1 < W.1.length by omega]
  have hA : (arcs (W.1.take (i + 1))).length = i := by
    rw [length_arcs, List.length_take]; omega
  have e : arcs W.1 = (arcs (W.1.take (i + 1)) ++ []) ++
      ([(W.1[i]'(by omega), W.1[i + 1]'(by omega))] ++ arcs (W.1.drop (i + 1))) := by
    conv_lhs => rw [arcs_eq_block W.1 i 1 (by omega), hb₀]
    simp
  have m := W.arcs_insertUnit_of hp rfl hA e
  have e₂ : arcs (W.insertUnit i hp).1 = (arcs (W.1.take (i + 1)) ++
      arcs [W.1[i]'(by omega), W.1[i]'(by omega), W.1[i + 1]'(by omega)]) ++
        arcs (W.1.drop (i + 1)) := by
    rw [← m]
    simp [arcs_cons_cons, arcs_singleton]
  have hm : ((W.insertUnit i hp).merge i 2 (by omega)).1 = W.1 := List.ext_getElem? fun k => by
    simp only [ClosedWord.getElem?_merge, W.getElem?_insertUnit]
    split_ifs <;> first | rfl | omega
  rw [Φ.wordUnit_incl hp rfl rfl hA e m, map_zsmul,
    Φ.wordOp_incl (W' := W) le_rfl (by omega) (B := [_, _, _]) (Nat.le_refl 3) hb hm hA e₂
      (((W.insertUnit i hp).arcs_merge_of (by omega) hb _ hA e₂).trans (congrArg arcs hm)),
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have e₀ : arcs W.1 = (arcs (W.1.take (i + 1)) ++
      [(W.1[i]'(by omega), W.1[i + 1]'(by omega))]) ++ arcs (W.1.drop (i + 1)) := by
    rw [e]; simp
  have hu := congrArg (Φ.perm (IntervalPerm.ofEq e₀.symm))
    (Φ.place_unit_left (W.1[i]'(by omega)) (W.1[i + 1]'(by omega)) _ _
      (Φ.perm (IntervalPerm.ofEq e₀) x))
  rw [Φ.perm_ofEq_trans e₀ e₀.symm, Φ.perm_ofEq_self, Φ.perm_ofEq_trans] at hu
  erw [Φ.perm_ofEq_trans, hu]
  rw [Int.negOnePow_even _ ⟨(i : ℤ) + ((W.insertUnit i hp).size - i - 2), by push_cast; ring⟩]
  simp

theorem wordOp_wordUnit_left {i n : ℕ} {x : Φ.WordValues} (hi : i + 1 ≤ n)
    (hx : x ∈ Φ.wordLength n) : Φ.wordOp i 2 (Φ.wordUnit (i + 1) x) = -x := by
  revert hx
  generalize x = y
  revert y
  refine Φ.forall_mem_wordLength (by simp)
    (fun y z hy hz => by simp only [map_add, hy, hz, neg_add])
    fun W hW x => ?_
  subst hW
  have hl := W.length_eq
  have hsz := W.size_insertUnit hi
  have hlen := (W.insertUnit (i + 1) hi).length_eq
  have hb₀ : arcs (block W.1 i 1) = [(W.1[i]'(by omega), W.1[i + 1]'(by omega))] := by
    rw [show block W.1 i 1 = [W.1[i]'(by omega), W.1[i + 1]'(by omega)] from
      List.ext_getElem? fun k => by
        rw [getElem?_block]
        rcases k with _ | _ | k <;>
          simp [show i < W.1.length by omega,
            show i + 1 < W.1.length by omega]]
    rfl
  have hb : block (W.insertUnit (i + 1) hi).1 i 2 =
      [W.1[i]'(by omega), W.1[i + 1]'(by omega), W.1[i + 1]'(by omega)] := by
    refine List.ext_getElem? fun k => ?_
    rw [getElem?_block]
    rcases k with _ | _ | _ | k <;> simp [W.getElem?_insertUnit,
      show i < W.1.length by omega, show i + 1 < W.1.length by omega]
  have hA₀ : (arcs (W.1.take (i + 1))).length = i := by
    rw [length_arcs, List.length_take]; omega
  have hA : (arcs (W.1.take (i + 1)) ++
      [(W.1[i]'(by omega), W.1[i + 1]'(by omega))]).length = i + 1 := by
    simp [hA₀]
  have e₀ : arcs W.1 = (arcs (W.1.take (i + 1)) ++
      [(W.1[i]'(by omega), W.1[i + 1]'(by omega))]) ++ arcs (W.1.drop (i + 1)) := by
    conv_lhs => rw [arcs_eq_block W.1 i 1 (by omega), hb₀]
  have e : arcs W.1 = ((arcs (W.1.take (i + 1)) ++
      [(W.1[i]'(by omega), W.1[i + 1]'(by omega))]) ++ []) ++ arcs (W.1.drop (i + 1)) := by
    rw [e₀]; simp
  have m := W.arcs_insertUnit_of hi rfl hA e
  have e₂ : arcs (W.insertUnit (i + 1) hi).1 = (arcs (W.1.take (i + 1)) ++
      arcs [W.1[i]'(by omega), W.1[i + 1]'(by omega), W.1[i + 1]'(by omega)]) ++
        arcs (W.1.drop (i + 1)) := by
    rw [← m]
    simp [arcs_cons_cons, arcs_singleton]
  have hm : ((W.insertUnit (i + 1) hi).merge i 2 (by omega)).1 = W.1 :=
    List.ext_getElem? fun k => by
      simp only [ClosedWord.getElem?_merge, W.getElem?_insertUnit]
      split_ifs <;> first | rfl | omega
  rw [Φ.wordUnit_incl hi rfl rfl hA e m, map_zsmul,
    Φ.wordOp_incl (W' := W) le_rfl (by omega) (B := [_, _, _]) (Nat.le_refl 3) hb hm hA₀ e₂
      (((W.insertUnit (i + 1) hi).arcs_merge_of (by omega) hb _ hA₀ e₂).trans (congrArg arcs hm)),
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have hu := congrArg (Φ.perm (IntervalPerm.ofEq e₀.symm))
    (Φ.place_unit_right (W.1[i]'(by omega)) (W.1[i + 1]'(by omega)) _ _
      (Φ.perm (IntervalPerm.ofEq e₀) x))
  rw [Φ.perm_ofEq_trans e₀ e₀.symm, Φ.perm_ofEq_self, Φ.perm_ofEq_trans] at hu
  erw [Φ.perm_ofEq_trans, hu]
  rw [Int.negOnePow_odd _ ⟨(i : ℤ) + ((W.insertUnit (i + 1) hi).size - i - 2), by
    push_cast; ring⟩]
  simp

/-- The cyclic bar datum on the values at cyclic words. -/
noncomputable def wordCyclicBar : CyclicBar K Φ.WordValues where
  V := Φ.wordLength
  isInternal := Φ.isInternal_wordLength
  d := Φ.wordD
  rot := Φ.wordRot
  op := Φ.wordOp
  d_mem := Φ.wordD_mem
  rot_mem := Φ.wordRot_mem
  op_mem := Φ.wordOp_mem
  d_d := Φ.wordD_wordD
  d_rot := Φ.wordD_wordRot
  rot_period := Φ.wordRot_period
  rot_op := Φ.wordRot_wordOp
  rot_op_last := Φ.wordRot_wordOp_last
  op_op := Φ.wordOp_wordOp
  d_op := Φ.wordD_wordOp

/-- The insertions of units, which are strict on the values at cyclic words. -/
noncomputable def wordUnits : Φ.wordCyclicBar.Units where
  unit := Φ.wordUnit
  unit_mem := Φ.wordUnit_mem
  d_unit := Φ.wordD_wordUnit
  rot_unit := Φ.wordRot_wordUnit
  rot_unit_last := Φ.wordRot_wordUnit_last
  unit_unit := Φ.wordUnit_wordUnit
  op_unit_after := Φ.wordOp_wordUnit_after
  op_unit_before := Φ.wordOp_wordUnit_before
  op_unit_higher := Φ.wordOp_wordUnit_higher
  op_unit_right := Φ.wordOp_wordUnit_right
  op_unit_left := Φ.wordOp_wordUnit_left

end UnitalExtendedCalabiYau

end ChainFactorization
