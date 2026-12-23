import Canon.FoamCategories.Webster.Proofs.CapBoxLoops
import Canon.FoamCategories.Webster.Proofs.CapSpan

/-!
# The relations of a cap in the positions of the strands

A gap of the word of the strands above a cap is a place of its maximum. A dot or a crossing at a
position away from the gap moves past the height of the maximum to the position that it has in the
word with the box inserted, and the maximum moves past a black strand by the crossings at the
positions of the box.

## Main definitions

* `FloerLinks.Webster.idemWord`: the idempotent of a word.
* `FloerLinks.Webster.dotPos`, `FloerLinks.Webster.crossPos`: dots and crossings in a
  position.
* `FloerLinks.Webster.boxWord`, `FloerLinks.Webster.boxShiftPos`: the word of the box and
  the position below it of a position above it.
* `FloerLinks.Webster.boxMove`: the crossings that move the box past a strand.

## Main results

* `FloerLinks.Webster.capIdem_eq_sum`: the middle arrangements in words.
* `FloerLinks.Webster.dotAt_outerPlace_mul_capIdem`,
  `FloerLinks.Webster.crossAt_outerPlace_mul_capIdem`,
  `FloerLinks.Webster.capIdem_mul_redAt_mul_capIdem`: outside strands below a maximum.
* `FloerLinks.Webster.dotPos_capTensor_mem`, `FloerLinks.Webster.crossPos_capTensor_mem`:
  dots and crossings away from the gap pass the maximum.
* `FloerLinks.Webster.capTensor_move_mem`: the maximum moves past a black strand.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (Seq lo hi)
open Canon.Stendhal (redCount redCount_append)
open scoped TensorProduct

variable {I : Type u}

section Ops

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {n : ℕ}
  (lam : Fin n → I → ℕ) {ν : Multiset I}

/-- The idempotent of the arrangement with a given word, and zero if there is none. -/
def idemWord (W : List (Option I)) : TensorProductAlgebra Q lam ν :=
  ∑ᶠ s : {s : StendhalTriple lam ν // s.word = W}, TensorProductAlgebra.idem Q lam s.1

/-- The dots in a position. -/
def dotPos (p : ℕ) : TensorProductAlgebra Q lam ν :=
  TensorProductAlgebra.mk Q lam (StendhalAlgebra.xPos Q lam ν p)

/-- The crossings of the strands in a position and the next one. -/
def crossPos (p : ℕ) : TensorProductAlgebra Q lam ν :=
  TensorProductAlgebra.mk Q lam (StendhalAlgebra.tauPos Q lam ν p)

variable {Q lam}

/-- The idempotent of the word of an arrangement. -/
theorem idemWord_word (s : StendhalTriple lam ν) :
    idemWord Q lam s.word = TensorProductAlgebra.idem Q lam s := by
  classical
  rw [idemWord, finsum_eq_single _ ⟨s, rfl⟩]
  intro t ht
  exact absurd (Subtype.ext (word_injective t.2)) ht

/-- The dots in a position at one arrangement. -/
theorem dotPos_mul_idem (s : StendhalTriple lam ν) (p : ℕ) :
    dotPos Q lam p * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.xAt Q s p) := by
  rw [dotPos, ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.xPos_mul_idem]

/-- The crossings in a position at one arrangement. -/
theorem crossPos_mul_idem (s : StendhalTriple lam ν) (p : ℕ) :
    crossPos Q lam p * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.tauAt Q s p) := by
  rw [crossPos, ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.tauPos_mul_idem]

/-- A dot keeps the arrangement. -/
theorem idem_mul_dotPos (s : StendhalTriple lam ν) (p : ℕ) :
    TensorProductAlgebra.idem Q lam s * dotPos Q lam p =
      dotPos Q lam p * TensorProductAlgebra.idem Q lam s := by
  rw [dotPos, ← TensorProductAlgebra.mk_idem, ← map_mul, ← map_mul,
    StendhalAlgebra.xPos_mul_idem_comm]

/-- A crossing exchanges the two strands. -/
theorem idem_swapPos_mul_crossPos (s : StendhalTriple lam ν) (p : ℕ) :
    TensorProductAlgebra.idem Q lam (s.swapPos p) * crossPos Q lam p =
      crossPos Q lam p * TensorProductAlgebra.idem Q lam s := by
  rw [crossPos, ← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem, ← map_mul,
    ← map_mul, StendhalAlgebra.idem_swapPos_mul_tauPos, StendhalAlgebra.tauPos_mul_idem]

/-- A crossing leads only to the arrangement with the two strands exchanged. -/
theorem idem_mul_crossPos_mul_idem_of_ne {s t : StendhalTriple lam ν} {p : ℕ}
    (h : t ≠ s.swapPos p) :
    TensorProductAlgebra.idem Q lam t * crossPos Q lam p * TensorProductAlgebra.idem Q lam s =
      0 := by
  rw [mul_assoc, ← idem_swapPos_mul_crossPos, ← mul_assoc,
    TensorProductAlgebra.idem_mul_idem_of_ne Q lam h, zero_mul]

/-- Towards an arrangement with more black strands on the left of a red strand its crossings are
the crossing in its position. -/
theorem idem_mul_redAt_mul_idem_of_lt {s t : StendhalTriple lam ν} {m : Fin n}
    (h : (s.kappa m : ℕ) < t.kappa m) :
    TensorProductAlgebra.idem Q lam t * redAt Q lam m * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.idem Q lam t * crossPos Q lam (redPos s.kappa m) *
        TensorProductAlgebra.idem Q lam s := by
  by_cases hs : s.Step m t
  · rw [(idem_mul_redAt_mul_idem_eq hs).1, mul_assoc, crossPos_mul_idem,
      StendhalAlgebra.tauAt_up Q hs rfl, ← TensorProductAlgebra.mk_idem, ← map_mul,
      StendhalAlgebra.idem_mul_up]
  · rw [idem_mul_redAt_mul_idem_eq_zero hs fun hs' => by have := hs'.2.1; omega]
    by_cases ht : t = s.swapPos (redPos s.kappa m)
    · rw [mul_assoc, crossPos_mul_idem, ← TensorProductAlgebra.mk_idem, ← map_mul]
      refine (StendhalAlgebra.tauAt_induction Q s _
        (P := fun y => TensorProductAlgebra.mk Q lam (StendhalAlgebra.idem Q lam t * y) = 0)
        (fun a _ e => absurd e (blackPos_ne_redPos s.kappa (lo a) m)) (fun m' t' hs' e => ?_)
        (fun m' r hr e => ?_) fun _ => by rw [mul_zero, map_zero]).symm
      · obtain rfl := (redPos_strictMono s.kappa).injective e
        exact absurd (by rw [ht, hs'.swapPos_eq]; exact hs') hs
      · exact absurd (hr.blackPos_strand_target.trans e)
          (blackPos_ne_redPos s.kappa hr.strand m)
    · rw [idem_mul_crossPos_mul_idem_of_ne ht]

/-- Towards an arrangement with fewer black strands on the left of a red strand its crossings
are the crossing in the position before. -/
theorem idem_mul_redAt_mul_idem_of_gt {s t : StendhalTriple lam ν} {m : Fin n}
    (h : (t.kappa m : ℕ) < s.kappa m) :
    TensorProductAlgebra.idem Q lam t * redAt Q lam m * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.idem Q lam t * crossPos Q lam (redPos s.kappa m - 1) *
        TensorProductAlgebra.idem Q lam s := by
  by_cases hs : t.Step m s
  · rw [(idem_mul_redAt_mul_idem_eq hs).2, mul_assoc, crossPos_mul_idem,
      StendhalAlgebra.tauAt_down Q hs (by rw [hs.redPos_target]; rfl),
      ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_down]
  · rw [idem_mul_redAt_mul_idem_eq_zero (fun hs' => by have := hs'.2.1; omega) hs]
    by_cases ht : t = s.swapPos (redPos s.kappa m - 1)
    · rw [mul_assoc, crossPos_mul_idem, ← TensorProductAlgebra.mk_idem, ← map_mul]
      have hp : redPos s.kappa m - 1 + 1 = redPos s.kappa m := by
        simp only [redPos]; omega
      refine (StendhalAlgebra.tauAt_induction Q s _
        (P := fun y => TensorProductAlgebra.mk Q lam (StendhalAlgebra.idem Q lam t * y) = 0)
        (fun a ha e => absurd (by rw [ha.blackPos_hi, e, hp])
          (blackPos_ne_redPos s.kappa (hi a) m)) (fun m' t' hs' e => ?_)
        (fun m' r hr e => ?_) fun _ => by rw [mul_zero, map_zero]).symm
      · exact absurd (by rw [hs'.blackPos_strand, e, hp])
          (blackPos_ne_redPos s.kappa hs'.strand m)
      · obtain rfl : m' = m := (redPos_strictMono s.kappa).injective
          (by rw [hr.redPos_target, e, hp])
        rw [← e, hr.swapPos_eq'] at ht
        exact absurd (ht ▸ hr) hs
    · rw [idem_mul_crossPos_mul_idem_of_ne ht]

/-- Elements that agree between any two arrangements are equal. -/
theorem eq_of_idem_mul_mul_idem {a b : TensorProductAlgebra Q lam ν}
    (h : ∀ t s, TensorProductAlgebra.idem Q lam t * a * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.idem Q lam t * b * TensorProductAlgebra.idem Q lam s) : a = b := by
  rw [← one_mul a, ← mul_one (1 * a), ← one_mul b, ← mul_one (1 * b),
    ← TensorProductAlgebra.sum_idem Q lam]
  refine (congrArg (· * _) (Finset.sum_mul _ _ _)).trans (((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun t _ => ?_)).trans
    ((congrArg (· * _) (Finset.sum_mul _ _ _)).trans (Finset.sum_mul _ _ _)).symm)
  exact (Finset.mul_sum _ _ _).trans
    ((Finset.sum_congr rfl fun s _ => h t s).trans (Finset.mul_sum _ _ _).symm)

variable (Q lam) in
/-- The idempotent of the arrangements with `c` black strands on the left of a red strand. -/
def kappaIdem (m : Fin n) (c : ℕ) : TensorProductAlgebra Q lam ν :=
  ∑ s ∈ Finset.univ.filter fun s : StendhalTriple lam ν => (s.kappa m : ℕ) = c,
    TensorProductAlgebra.idem Q lam s

/-- The idempotent of a red strand fixes an arrangement with that count, and kills the others. -/
theorem kappaIdem_mul_idem {m : Fin n} {c : ℕ} (s : StendhalTriple lam ν) :
    kappaIdem Q lam m c * TensorProductAlgebra.idem Q lam s =
        (if (s.kappa m : ℕ) = c then TensorProductAlgebra.idem Q lam s else 0) ∧
      TensorProductAlgebra.idem Q lam s * kappaIdem Q lam m c =
        (if (s.kappa m : ℕ) = c then TensorProductAlgebra.idem Q lam s else 0) := by
  classical
  rw [kappaIdem, ← Finset.sum_ite_eq' (s := Finset.univ.filter
    fun t : StendhalTriple lam ν => (t.kappa m : ℕ) = c) s
    (fun t => TensorProductAlgebra.idem Q lam t) |>.trans (if_congr (by simp) rfl rfl)]
  constructor
  · refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
    split_ifs with h
    · rw [h, TensorProductAlgebra.idem_mul_idem]
    · exact TensorProductAlgebra.idem_mul_idem_of_ne Q lam h
  · refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
    split_ifs with h
    · rw [h, TensorProductAlgebra.idem_mul_idem]
    · exact TensorProductAlgebra.idem_mul_idem_of_ne Q lam (Ne.symm h)

/-- Diagrams that keep the count of a red strand commute with its idempotent. -/
theorem commute_kappaIdem {m : Fin n} {c : ℕ} {a : TensorProductAlgebra Q lam ν}
    (h : ∀ t s : StendhalTriple lam ν, (t.kappa m : ℕ) ≠ s.kappa m →
      TensorProductAlgebra.idem Q lam t * a * TensorProductAlgebra.idem Q lam s = 0) :
    Commute a (kappaIdem Q lam m c) := eq_of_idem_mul_mul_idem fun t s => by
  rw [← mul_assoc, mul_assoc (_ * a), (kappaIdem_mul_idem s).1, ← mul_assoc _ (kappaIdem Q lam m c),
    (kappaIdem_mul_idem t).2]
  by_cases e : (t.kappa m : ℕ) = s.kappa m
  · rw [e]
    split_ifs <;> simp
  · split_ifs <;> simp [h t s e]

/-- Crossings of black strands keep every red strand. -/
theorem commute_crossAt_kappaIdem (b : ℕ) (m : Fin n) (c : ℕ) :
    Commute (crossAt Q lam b : TensorProductAlgebra Q lam ν) (kappaIdem Q lam m c) := by
  classical
  refine commute_kappaIdem fun t s hne => ?_
  rw [crossAt]
  split_ifs with hb
  · rw [finsum_eq_sum_of_fintype]
    refine (congrArg (· * _) (Finset.mul_sum _ _ _)).trans ((Finset.sum_mul _ _ _).trans
      (Finset.sum_eq_zero fun ⟨u, hu⟩ _ => ?_))
    rw [← StendhalAlgebra.idem_mul_cross_mul_idem Q lam _ u hu, map_mul, map_mul,
      TensorProductAlgebra.mk_idem, TensorProductAlgebra.mk_idem]
    by_cases hs : u = s
    · subst hs
      have ht : t ≠ u.swap ⟨b, hb⟩ := fun e => hne (by rw [e])
      rw [← mul_assoc, ← mul_assoc, TensorProductAlgebra.idem_mul_idem_of_ne Q lam ht, zero_mul,
        zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc, TensorProductAlgebra.idem_mul_idem_of_ne Q lam hs, mul_zero,
        mul_zero]
  · simp

/-- The crossings with one red strand keep the others. -/
theorem commute_redAt_kappaIdem {m m' : Fin n} (hm : m ≠ m') (c : ℕ) :
    Commute (redAt Q lam m' : TensorProductAlgebra Q lam ν) (kappaIdem Q lam m c) :=
  commute_kappaIdem fun _ _ hne => idem_mul_redAt_mul_idem_eq_zero
    (fun h => hne (congrArg Fin.val (h.2.2 m hm)))
    fun h => hne (congrArg Fin.val (h.2.2 m hm)).symm

variable (Q lam) in
/-- The crossings in the positions `P`, …, `P + N + 1` of a box with `N` black strands, that of `P`
lowest: they take the strand in the position `P` to the right of the box. -/
def boxMove (P N : ℕ) : TensorProductAlgebra Q lam ν :=
  crossPos Q lam (P + N + 1) *
    (((List.range N).reverse.map fun i => crossPos Q lam (P + 1 + i)).prod * crossPos Q lam P)

/-- The crossings of black strands that stand between two red strands are the crossings in their
positions, and keep those red strands. -/
theorem crossAt_prod_mul_idem {m m' : Fin n} (hm : (m' : ℕ) = m + 1) {c N : ℕ} :
    ∀ i ≤ N, ∀ s : StendhalTriple lam ν, (s.kappa m : ℕ) = c → (s.kappa m' : ℕ) = c + 1 + N →
    ∃ t : StendhalTriple lam ν, t.kappa = s.kappa ∧
      ((List.range i).reverse.map fun r => crossAt Q lam (c + r)).prod *
          TensorProductAlgebra.idem Q lam s =
        TensorProductAlgebra.idem Q lam t *
          (((List.range i).reverse.map fun r => crossPos Q lam (c + m + 1 + r)).prod *
            TensorProductAlgebra.idem Q lam s) ∧
      ((List.range i).reverse.map fun r => crossAt Q lam (c + r)).prod *
          TensorProductAlgebra.idem Q lam s =
        ((List.range i).reverse.map fun r => crossPos Q lam (c + m + 1 + r)).prod *
          TensorProductAlgebra.idem Q lam s := by
  intro i
  induction i with
  | zero =>
    intro _ s _ _
    exact ⟨s, rfl, by simp [TensorProductAlgebra.idem_mul_idem], rfl⟩
  | succ i ih =>
    intro hi s hs hs'
    obtain ⟨t, ht, he, he'⟩ := ih (by omega) s hs hs'
    have hb : c + i < Multiset.card ν - 1 := by
      have := (s.kappa m').isLt
      omega
    have hadj : t.Adjacent ⟨c + i, hb⟩ := fun r hr => by
      rw [ht, KLRAlgebra.hi_val] at hr
      rcases le_or_gt r m with h | h
      · have := Fin.le_def.1 (s.kappa.monotone h)
        simp only at hr
        omega
      · have := Fin.le_def.1 (s.kappa.monotone (Fin.le_def.2 (hm ▸ Fin.lt_def.1 h) : m' ≤ r))
        simp only at hr
        omega
    have hpos : blackPos t.kappa (lo (⟨c + i, hb⟩ : Fin (Multiset.card ν - 1))) =
        c + m + 1 + i := by
      have h1 := (kappa_le_iff s.kappa (c + i) m).1 (by omega)
      have h2 := mt (kappa_le_iff s.kappa (c + i) m').2 (by omega)
      rw [ht]
      simp only [blackPos, KLRAlgebra.lo_val]
      omega
    refine ⟨t.swapPos (c + m + 1 + i), ?_, ?_⟩
    · rw [← hpos, hadj.swapPos_eq]
      exact ht
    have hc : crossAt Q lam (c + i) * TensorProductAlgebra.idem Q lam t =
        crossPos Q lam (c + m + 1 + i) * TensorProductAlgebra.idem Q lam t := by
      rw [crossPos_mul_idem, StendhalAlgebra.tauAt_cross Q hadj hpos, ← crossAt_mul_idem_eq hadj]
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.prod_cons, mul_assoc]
    have key : crossAt Q lam (c + i) *
        (((List.range i).reverse.map fun r => crossAt Q lam (c + r)).prod *
          TensorProductAlgebra.idem Q lam s) =
        TensorProductAlgebra.idem Q lam (t.swapPos (c + m + 1 + i)) *
          (crossPos Q lam (c + m + 1 + i) *
            (((List.range i).reverse.map fun r => crossPos Q lam (c + m + 1 + r)).prod *
              TensorProductAlgebra.idem Q lam s)) := by
      rw [he, ← mul_assoc, hc, ← idem_swapPos_mul_crossPos, mul_assoc]
    refine ⟨key, ?_⟩
    rw [he, ← mul_assoc, hc, mul_assoc, ← he, he']

end Ops

section Word

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

/-- The word of a box: the black strands that leave it between its two red ends. -/
def boxWord (L : List I) : List (Option I) := none :: L.map some ++ [none]

/-- The position below a box with `N` black strands at the gap `P` of a position above it. -/
def boxShiftPos (P N p : ℕ) : ℕ := if p < P then p else p + (N + 2)

/-- A box has a letter for each of its strands. -/
@[simp]
theorem length_boxWord (L : List I) : (boxWord L).length = L.length + 2 := by simp [boxWord]

/-- The first `c` red strands stand before a position with `c` red ones on its left. -/
theorem redPos_lt_iff {n : ℕ} {lam : Fin n → I → ℕ} (t : StendhalTriple lam ν) {P c : ℕ}
    (h : redCount (t.word.take P) = c) (m : Fin n) :
    redPos t.kappa m < P ↔ (m : ℕ) < c := by
  rw [redCount_take_word] at h
  subst h
  constructor
  · intro hm
    have : Finset.Iic m ⊆ Finset.univ.filter fun m' => redPos t.kappa m' < P := fun m' hm' =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((redPos_strictMono t.kappa).monotone (Finset.mem_Iic.1 hm')).trans_lt hm⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hm
    by_contra hc
    have : (Finset.univ.filter fun m' => redPos t.kappa m' < P) ⊆ Finset.Iio m := fun m' hm' =>
      Finset.mem_Iio.2 (lt_of_not_ge fun hle => hc
        (((redPos_strictMono t.kappa).monotone hle).trans_lt (Finset.mem_filter.1 hm').2))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- A gap of the word is a place of the maximum. -/
theorem exists_capPlace (t : StendhalTriple (lamPlus ∘ gapSkip j) ν) {P : ℕ}
    (hP : P ≤ Multiset.card ν + l) (hr : redCount (t.word.take P) = j) :
    ∃ x : CapPlace lamPlus j ν, x.triple = t ∧ x.pos + j = P := by
  have h := length_reduceOption_add_redCount (t.word.take P)
  rw [hr, List.length_take, StendhalTriple.length_word, min_eq_left hP] at h
  have hle : (t.word.take P).reduceOption.length ≤ Multiset.card ν := by
    have h' := congrArg List.length (reduceOption_word t)
    rw [← List.take_append_drop P t.word, List.reduceOption_append, List.length_append,
      List.length_ofFn] at h'
    omega
  suffices hk : (∀ m : Fin l, (m : ℕ) < j → (t.kappa m : ℕ) ≤ P - j) ∧
      ∀ m : Fin l, (j : ℕ) ≤ m → P - j ≤ (t.kappa m : ℕ) by
    obtain ⟨x, hx, hp⟩ := exists_place t (p := P - j) (by omega) hk.1 hk.2
    exact ⟨x, hx, by omega⟩
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hj := (j.isLt : (j : ℕ) < l + 1)
    have h1 := (redPos_lt_iff t hr ⟨(j : ℕ) - 1, by omega⟩).2 (show (j : ℕ) - 1 < j by omega)
    have h2 := add_sub_le_of_strictMono (redPos_strictMono t.kappa)
      (show m ≤ ⟨(j : ℕ) - 1, by omega⟩ from Fin.le_def.2 (by simp; omega))
    simp only [redPos] at h1 h2
    omega
  · have h1 := mt (redPos_lt_iff t hr ⟨j, by omega⟩).1 (lt_irrefl _)
    have h2 := t.kappa.monotone (show (⟨j, by omega⟩ : Fin l) ≤ m from Fin.le_def.2 hm)
    simp only [redPos] at h1
    have := Fin.le_def.1 h2
    omega

/-- The arrangement of a box with the black strands in a given order between the red ends. -/
def middleTriple (lam : Fin 2 → I → ℕ) (L : Seq g) : StendhalTriple lam g where
  seq := L
  kappa := ⟨fun r => if r = 0 then 0 else Fin.last _, fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The word of a middle arrangement of a box. -/
theorem word_middle {lam : Fin 2 → I → ℕ} (s : StendhalTriple lam g)
    (h0 : (s.kappa 0 : ℕ) = 0) (h1 : (s.kappa 1 : ℕ) = Multiset.card g) :
    s.word = boxWord (List.ofFn s.seq.1) := by
  refine List.ext_getElem? fun p => ?_
  by_cases hp : p < Multiset.card g + 2
  swap
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rcases exists_pos s.kappa hp with ⟨a, rfl⟩ | ⟨m, rfl⟩
  · have hc : blackPos s.kappa a = (a : ℕ) + 1 := by
      simp only [blackPos, kappaCount]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext m
      have := a.isLt
      fin_cases m <;> simp [h0, h1]
    rw [getElem?_blackPos, hc, boxWord, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp), List.getElem?_map, List.getElem?_ofFn, dif_pos a.isLt]
    rfl
  · rw [getElem?_redPos]
    fin_cases m
    · simp [redPos, h0, boxWord]
    · simp [redPos, h1, boxWord]

/-- The red strands below a box at a gap. -/
theorem redPos_insertTriple (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g)
    (m : Fin l) :
    redPos (insertTriple x s).kappa (gapSkip j m) =
      boxShiftPos (x.pos + j) (Multiset.card g) (redPos x.triple.kappa m) := by
  show insertKappa x s _ + _ = _
  have hm := m.isLt
  have hr := gapSkip_val j m
  generalize gapSkip j m = r at hr
  simp only [insertKappa, boxShiftPos]
  rcases lt_or_ge (m : ℕ) j with h | h
  · rw [if_pos h] at hr
    have := kappa_le_pos x h
    rw [dif_pos (by omega), if_pos (by simp only [redPos]; omega)]
    simp only [hr, Fin.eta, redPos]
  · rw [if_neg (not_lt.2 h)] at hr
    have := pos_le_kappa x h
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by simp only [redPos]; omega)]
    simp only [hr, Nat.add_sub_cancel, Fin.eta, redPos]
    omega

/-- The black strands on the left of a maximum stand before its gap. -/
theorem blackPos_lt_gap_iff (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
    blackPos x.triple.kappa b < x.pos + j ↔ (b : ℕ) < x.pos := by
  have hj := (j.isLt : (j : ℕ) < l + 1)
  constructor
  · intro h
    by_contra hc
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp only [blackPos] at h; omega
    · have := (kappa_le_iff x.triple.kappa b ⟨(j : ℕ) - 1, by omega⟩).1
        ((kappa_le_pos x (show (j : ℕ) - 1 < j by omega)).trans (by omega))
      simp only [blackPos] at h this
      omega
  · intro h
    by_contra hc
    simp only [blackPos] at hc
    have := (kappa_le_iff x.triple.kappa b ⟨j, by
      have := kappaCount_le x.triple.kappa (b : ℕ); omega⟩).2 (by simp; omega)
    have := pos_le_kappa x (m := ⟨j, by have := kappaCount_le x.triple.kappa (b : ℕ); omega⟩)
      le_rfl
    omega

/-- The word below a box, letter by letter. -/
theorem getElem?_word_insertTriple (x : CapPlace lamPlus j ν)
    (s : StendhalTriple (capPair lamPlus j) g) (p : ℕ) :
    (insertTriple x s).word[boxShiftPos (x.pos + j) (Multiset.card g) p]? =
      x.triple.word[p]? := by
  have hP : x.pos + j ≤ x.triple.word.length := by
    rw [StendhalTriple.length_word]
    have := pos_le_card x
    have := j.isLt
    omega
  rw [word_insertTriple, boxShiftPos]
  split_ifs with h
  · rw [List.append_assoc, List.getElem?_append_left
      (by rw [List.length_take, min_eq_left hP]; exact h), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by
      rw [List.length_append, List.length_take, min_eq_left hP, StendhalTriple.length_word]
      omega), List.getElem?_drop]
    congr 1
    rw [List.length_append, List.length_take, min_eq_left hP, StendhalTriple.length_word]
    omega

/-- The other black strands below a box at a gap. -/
theorem blackPos_insertTriple_outer (x : CapPlace lamPlus j ν)
    (s : StendhalTriple (capPair lamPlus j) g) (b : Fin (Multiset.card ν))
    {b' : Fin (Multiset.card (ν + g))} (hb : (b' : ℕ) = outerPlace x g b) :
    blackPos (insertTriple x s).kappa b' =
      boxShiftPos (x.pos + j) (Multiset.card g) (blackPos x.triple.kappa b) := by
  obtain ⟨i, hi⟩ : ∃ i, x.triple.word[blackPos x.triple.kappa b]? = some (some i) :=
    ⟨_, getElem?_blackPos _ b⟩
  refine blackPos_eq_of_redCount _ ((getElem?_word_insertTriple x s _).trans hi)
    (c := if (b : ℕ) < x.pos then kappaCount x.triple.kappa b
      else kappaCount x.triple.kappa b + 2) ?_ ?_
  · have hP : x.pos + j ≤ x.triple.word.length := by
      rw [StendhalTriple.length_word]
      have := pos_le_card x
      have := j.isLt
      omega
    rw [word_insertTriple, boxShiftPos]
    rcases lt_or_ge (b : ℕ) x.pos with h | h
    · have h' := (blackPos_lt_gap_iff x b).2 h
      rw [if_pos h', if_pos h, List.append_assoc, List.take_append_of_le_length
        (by rw [List.length_take, min_eq_left hP]; omega),
        List.take_take, min_eq_left h'.le, redCount_take_blackPos]
    · have h' := mt (blackPos_lt_gap_iff x b).1 (not_lt.2 h)
      have hs : redCount s.word = 2 := by
        simpa [List.take_of_length_le, Finset.filter_true_of_mem, redPos_lt] using
          redCount_take_word s (Multiset.card g + 2)
      obtain ⟨d, hd⟩ : ∃ d, blackPos x.triple.kappa b = x.pos + j + d :=
        ⟨blackPos x.triple.kappa b - (x.pos + j), by omega⟩
      have hc := redCount_take_blackPos x.triple b
      rw [hd, List.take_add, redCount_append] at hc
      have hl : (x.triple.word.take (x.pos + j) ++ s.word).length =
          x.pos + j + (Multiset.card g + 2) := by
        rw [List.length_append, List.length_take, min_eq_left hP, StendhalTriple.length_word]
      rw [if_neg h', if_neg (by omega), hd, List.take_append, List.take_of_length_le
        (by omega), show x.pos + j + d + (Multiset.card g + 2) -
        ((x.triple.word.take (x.pos + j) ++ s.word).length) = d by omega,
        redCount_append, redCount_append, hs]
      omega
  · rw [hb, outerPlace, boxShiftPos]
    rcases lt_or_ge (b : ℕ) x.pos with h | h
    · rw [if_pos h, if_pos h, if_pos ((blackPos_lt_gap_iff x b).2 h), blackPos]
    · rw [if_neg (not_lt.2 h), if_neg (not_lt.2 h),
        if_neg (mt (blackPos_lt_gap_iff x b).1 (not_lt.2 h)), blackPos]
      omega

/-- The arrangements of a box below one maximum are different. -/
theorem seq_eq_of_insertTriple_seq_eq {x y : CapPlace lamPlus j ν}
    {s s' : StendhalTriple (capPair lamPlus j) g} (hp : y.pos = x.pos)
    (hseq : (insertTriple x s).seq = (insertTriple y s').seq) : s.seq = s'.seq := by
  have h := congrArg (fun q : Seq (ν + g) => List.ofFn q.1) hseq
  rw [show (insertTriple x s).seq = seqOfList (insertList x s.seq) (coe_insertList x s.seq)
    from rfl, show (insertTriple y s').seq = seqOfList (insertList y s'.seq)
    (coe_insertList y s'.seq) from rfl] at h
  simp only [ofFn_seqOfList, insertList, hp] at h
  rw [List.append_assoc, List.append_assoc] at h
  have hlen : ((List.ofFn x.triple.seq.1).take x.pos).length =
      ((List.ofFn y.triple.seq.1).take x.pos).length := by simp
  have h' := (List.append_inj h hlen).2
  exact Subtype.ext (List.ofFn_injective (List.append_inj h' (by simp)).1)

/-- An exchange away from a gap keeps the red strands on its left. -/
theorem redCount_take_swapAt (L : List (Option I)) {p P : ℕ} (h : p + 1 ≠ P) :
    redCount ((Canon.KLR.swapAt L p).take P) = redCount (L.take P) := by
  by_cases hp : p + 1 < L.length
  · obtain ⟨a, ha⟩ : ∃ a, L[p]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨b, hb⟩ : ∃ b, L[p + 1]? = some b := ⟨_, List.getElem?_eq_getElem hp⟩
    obtain ⟨l₁, l₂, rfl, rfl, -⟩ := exists_split_pair ha hb
    rw [Canon.KLR.swapAt_append]
    rcases le_or_gt P l₁.length with hP | hP
    · rw [List.take_append_of_le_length hP, List.take_append_of_le_length hP]
    · obtain ⟨d, rfl⟩ : ∃ d, P = l₁.length + (d + 2) := ⟨P - l₁.length - 2, by omega⟩
      simp only [List.take_length_add_append, List.take_succ_cons, redCount_append]
      cases a <;> cases b <;> simp
  · rw [Canon.KLR.swapAt_of_length_le (not_lt.1 hp)]

/-- The positions below a box of two neighbours away from its gap are neighbours. -/
theorem boxShiftPos_succ {P N p : ℕ} (h : p + 1 ≠ P) :
    boxShiftPos P N (p + 1) = boxShiftPos P N p + 1 := by
  simp only [boxShiftPos]
  split_ifs <;> omega

end Word

section Relations

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] in
/-- The middle arrangements below a maximum in words. -/
theorem capIdem_eq_sum (x : CapPlace lamPlus j ν) :
    capIdem C Q w x = ∑ᶠ L : Seq (capContent C w lamPlus j), idemWord Q lamPlus
      (x.triple.word.take (x.pos + j) ++ boxWord (List.ofFn L.1) ++
        x.triple.word.drop (x.pos + j)) := by
  refine finsum_eq_of_bijective (fun s => s.1.seq) ⟨fun s t h => ?_, fun L => ?_⟩ fun s => ?_
  · refine Subtype.ext (StendhalTriple.ext h (OrderHom.ext _ _ (funext fun r => Fin.ext ?_)))
    fin_cases r
    · exact s.2.1.trans t.2.1.symm
    · exact s.2.2.trans t.2.2.symm
  · exact ⟨⟨middleTriple _ L, rfl, rfl⟩, rfl⟩
  · rw [← word_middle s.1 s.2.1 s.2.2, ← word_insertTriple, idemWord_word]

omit [Fintype I] [DecidableEq I] in
/-- A dot of a strand outside the cap is the dot in its position below. -/
theorem dotAt_outerPlace_mul_capIdem (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
    dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x =
      dotPos Q lamPlus (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j))
        (blackPos x.triple.kappa b)) * capIdem C Q w x := by
  classical
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
  refine Finset.sum_congr rfl fun s _ => ?_
  have hlt : outerPlace x (capContent C w lamPlus j) b <
      Multiset.card (ν + capContent C w lamPlus j) := by
    have := b.isLt
    simp only [outerPlace, Multiset.card_add]
    split_ifs <;> omega
  rw [dotPos_mul_idem, StendhalAlgebra.xAt_blackPos Q _
    (blackPos_insertTriple_outer x s.1 b (b' := ⟨_, hlt⟩) rfl)]
  exact dotAt_mul_idem_eq (s := insertTriple x s.1) ⟨_, hlt⟩

omit [Fintype I] [DecidableEq I] in
/-- A crossing of two strands on one side of the maximum is the crossing in its position below. -/
theorem crossAt_outerPlace_mul_capIdem (x : CapPlace lamPlus j ν)
    {b : Fin (Multiset.card ν - 1)} (hb : x.triple.Adjacent b) (hside : x.SameSide b) :
    crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x =
      crossPos Q lamPlus (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j))
        (blackPos x.triple.kappa (lo b))) * capIdem C Q w x := by
  classical
  have hp : blackPos x.triple.kappa (lo b) + 1 ≠ x.pos + j := fun e => by
    have hne : (b : ℕ) + 1 ≠ x.pos := hside
    have h1 := (blackPos_lt_gap_iff x (lo b)).1 (by omega)
    have h2 := mt (blackPos_lt_gap_iff x (hi b)).2 (by rw [hb.blackPos_hi]; omega)
    simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at h1 h2
    omega
  rw [capIdem, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
  refine Finset.sum_congr rfl fun s _ => ?_
  have hlt : outerPlace x (capContent C w lamPlus j) b <
      Multiset.card (ν + capContent C w lamPlus j) - 1 := by
    have := b.isLt
    simp only [outerPlace, Multiset.card_add]
    split_ifs <;> omega
  have hlo := blackPos_insertTriple_outer x s.1 (lo b) (b' := lo ⟨_, hlt⟩) rfl
  have hout : ((hi (⟨_, hlt⟩ : Fin (Multiset.card (ν + capContent C w lamPlus j) - 1)) : Fin _) :
      ℕ) = outerPlace x (capContent C w lamPlus j) ((hi b : Fin _) : ℕ) := by
    have : (b : ℕ) + 1 ≠ x.pos := hside
    rw [KLRAlgebra.hi_val, KLRAlgebra.hi_val]
    simp only [outerPlace]
    split_ifs <;> omega
  have hhi := blackPos_insertTriple_outer x s.1 (hi b) hout
  rw [hb.blackPos_hi, boxShiftPos_succ hp] at hhi
  have hadj : (insertTriple x s.1).Adjacent ⟨_, hlt⟩ :=
    (adjacent_iff _ _).2 (by rw [hhi, hlo])
  rw [crossPos_mul_idem, StendhalAlgebra.tauAt_cross Q hadj hlo, ← crossAt_mul_idem_eq hadj]

omit [Fintype I] [DecidableEq I] in
/-- Between the maxima over the two ends of a step away from the gap the crossings with the red
strand are the crossing in its position below, in both directions. -/
theorem capIdem_mul_redAt_mul_capIdem {x y : CapPlace lamPlus j ν} {m : Fin l}
    (h : x.triple.Step m y.triple) (hpos : y.pos = x.pos) :
    capIdem C Q w y * (redAt Q lamPlus (gapSkip j m) * capIdem C Q w x) =
      capIdem C Q w y * (crossPos Q lamPlus (boxShiftPos (x.pos + j)
        (Multiset.card (capContent C w lamPlus j)) (redPos x.triple.kappa m)) * capIdem C Q w x) ∧
    capIdem C Q w x * (redAt Q lamPlus (gapSkip j m) * capIdem C Q w y) =
      capIdem C Q w x * (crossPos Q lamPlus (boxShiftPos (x.pos + j)
        (Multiset.card (capContent C w lamPlus j)) (redPos x.triple.kappa m)) *
          capIdem C Q w y) := by
  classical
  have hp : redPos x.triple.kappa m + 1 ≠ x.pos + j := fun e => by
    simp only [redPos] at e
    have hk : (y.triple.kappa m : ℕ) = Nat.succ (x.triple.kappa m) := h.2.1
    rcases lt_or_ge (m : ℕ) j with hm | hm
    · have := kappa_le_pos y hm
      omega
    · have := pos_le_kappa x hm
      omega
  have key : ∀ (s' s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)}),
      redPos (insertTriple x s.1).kappa (gapSkip j m) =
        boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j))
          (redPos x.triple.kappa m) ∧
      redPos (insertTriple y s'.1).kappa (gapSkip j m) =
        boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j))
          (redPos x.triple.kappa m) + 1 := fun s' s => by
    refine ⟨redPos_insertTriple x s.1 m, ?_⟩
    rw [redPos_insertTriple, hpos, h.redPos_target, boxShiftPos_succ hp]
  simp only [capIdem, finsum_eq_sum_of_fintype, ← mul_assoc]
  constructor
  · refine (congrArg (· * _) (Finset.sum_mul _ _ _)).trans
      (((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s' _ => ?_)).trans
      ((congrArg (· * _) (Finset.sum_mul _ _ _)).trans (Finset.sum_mul _ _ _)).symm)
    refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨h1, h2⟩ := key s' s
    rw [idem_mul_redAt_mul_idem_of_lt (by simp only [redPos] at h1 h2; omega), h1]
  · refine (congrArg (· * _) (Finset.sum_mul _ _ _)).trans
      (((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)).trans
      ((congrArg (· * _) (Finset.sum_mul _ _ _)).trans (Finset.sum_mul _ _ _)).symm)
    refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
    refine Finset.sum_congr rfl fun s' _ => ?_
    obtain ⟨h1, h2⟩ := key s' s
    rw [idem_mul_redAt_mul_idem_of_gt (by simp only [redPos] at h1 h2; omega), h2,
      Nat.add_sub_cancel]

variable [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- A dot moves past the height of a maximum. -/
theorem dotPos_capTensor_mem (x : CapPlace lamPlus j ν) (p : ℕ) :
    (dotPos Q (lamPlus ∘ gapSkip j) p ⊗ₜ 1) * capTensor C Q w 1 x 1 -
      capTensor C Q w 1 x (dotPos Q lamPlus
        (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j)) p) *
          capIdem C Q w x) ∈ capRelations C Q D w lamPlus j ν := by
  classical
  have hl : (dotPos Q (lamPlus ∘ gapSkip j) p ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus
      (ν + capContent C w lamPlus j))) * capTensor C Q w 1 x 1 =
      capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.xAt Q x.triple p)) x 1 := by
    rw [tmul_one_mul_capTensor, mul_one]
    refine congrArg (· ⊗ₜ _) ?_
    rw [dotPos_mul_idem, ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.xAt_mul_idem]
  rw [hl]
  by_cases hb : ∃ b, blackPos x.triple.kappa b = p
  · obtain ⟨b, rfl⟩ := hb
    rw [StendhalAlgebra.xAt_blackPos Q _ rfl]
    convert mem_capRelations D (IsCapRelation.dot (C := C) (Q := Q) (w := w) x b) using 2
    exact congrArg _ (dotAt_outerPlace_mul_capIdem x b).symm
  · have h0 : dotPos Q lamPlus
        (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j)) p) *
          capIdem C Q w x = 0 := by
      rw [capIdem, finsum_eq_sum_of_fintype]
      refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
      rw [dotPos_mul_idem, StendhalAlgebra.xAt_eq_zero Q _ fun c hc => ?_, map_zero]
      have h := getElem?_word_insertTriple x s.1 p
      rw [← hc, getElem?_blackPos] at h
      exact hb ((exists_of_getElem?_eq_some h.symm).imp fun _ => And.left)
    rw [StendhalAlgebra.xAt_eq_zero Q _ fun a ha => hb ⟨a, ha⟩, map_zero, h0]
    simp [capTensor]

omit [Fintype I] in
/-- A crossing away from the gap moves past the height of a maximum. -/
theorem crossPos_capTensor_mem {x y : CapPlace lamPlus j ν} {p : ℕ}
    (hy : y.triple = x.triple.swapPos p) (hpos : y.pos = x.pos) (hp : p + 1 ≠ x.pos + j) :
    (crossPos Q (lamPlus ∘ gapSkip j) p ⊗ₜ 1) * capTensor C Q w 1 x 1 -
      capTensor C Q w 1 y (crossPos Q lamPlus
        (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j)) p) *
          capIdem C Q w x) ∈ capRelations C Q D w lamPlus j ν := by
  classical
  set N := Multiset.card (capContent C w lamPlus j) with hN
  have hl : (crossPos Q (lamPlus ∘ gapSkip j) p ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus
      (ν + capContent C w lamPlus j))) * capTensor C Q w 1 x 1 =
      capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.tauAt Q x.triple p)) x 1 := by
    rw [tmul_one_mul_capTensor, mul_one]
    refine congrArg (· ⊗ₜ _) ?_
    rw [crossPos_mul_idem, ← TensorProductAlgebra.mk_idem, ← map_mul,
      StendhalAlgebra.tauAt_mul_idem]
  rw [hl]
  clear hl
  refine StendhalAlgebra.tauAt_induction Q x.triple p (P := fun a =>
    capTensor C Q w (TensorProductAlgebra.mk Q _ a) x 1 -
      capTensor C Q w 1 y (crossPos Q lamPlus (boxShiftPos (x.pos + j) N p) * capIdem C Q w x) ∈
    capRelations C Q D w lamPlus j ν) (fun b hb hbp => ?_) (fun m t ht htp => ?_)
    (fun m r hr hrp => ?_) fun h0 => ?_
  · have hside : x.SameSide b := fun e => by
      have h1 := (blackPos_lt_gap_iff x (lo b)).2 (show (b : ℕ) < x.pos by omega)
      have h2 := mt (blackPos_lt_gap_iff x (hi b)).1 (show ¬(b : ℕ) + 1 < x.pos by omega)
      have h3 := hb.blackPos_hi
      omega
    have hy' : y.triple = x.triple.swap b := by rw [hy, ← hbp, hb.swapPos_eq]
    convert mem_capRelations D (IsCapRelation.cross (C := C) (Q := Q) (w := w)
      x y b hb hy' hpos hside) using 2
    rw [crossAt_outerPlace_mul_capIdem x hb hside, hbp]
  · obtain rfl : y.triple = t := by rw [hy, ← htp, ht.swapPos_eq]
    convert mem_capRelations D (IsCapRelation.up (C := C) (Q := Q) (w := w)
      x y m ht hpos) using 2
    simp only [capTensor, one_mul]
    rw [(capIdem_mul_redAt_mul_capIdem ht hpos).1, htp]
  · obtain rfl : y.triple = r := by rw [hy, ← hrp, hr.swapPos_eq']
    convert mem_capRelations D (IsCapRelation.down (C := C) (Q := Q) (w := w)
      y x m hr hpos.symm) using 2
    simp only [capTensor, one_mul]
    rw [(capIdem_mul_redAt_mul_capIdem hr hpos.symm).2, hrp, hpos]
  · have hT : ∀ s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
        (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = N},
        StendhalAlgebra.tauAt Q (insertTriple x s.1) (boxShiftPos (x.pos + j) N p) = 0 := by
      intro s
      rcases h0 with h0 | ⟨h1, h2⟩
      · refine StendhalAlgebra.tauAt_eq_zero_of_le Q _ ?_
        have := pos_le_card x
        simp only [boxShiftPos, Multiset.card_add, ← hN]
        split_ifs <;> omega
      · refine StendhalAlgebra.tauAt_eq_zero_of_red Q _
          ((getElem?_word_insertTriple x s.1 p).trans h1) ?_
        rw [← boxShiftPos_succ hp]
        exact (getElem?_word_insertTriple x s.1 (p + 1)).trans h2
    have hz : crossPos Q lamPlus (boxShiftPos (x.pos + j) N p) * capIdem C Q w x = 0 := by
      rw [capIdem, finsum_eq_sum_of_fintype]
      refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
      rw [crossPos_mul_idem, hT, map_zero]
    rw [map_zero, hz]
    simp [capTensor]

omit [Fintype I] in
/-- The maximum moves past the black strand on its right. -/
theorem capTensor_move_mem {x y : CapPlace lamPlus j ν} (hy : y.triple = x.triple)
    (hpos : y.pos = x.pos + 1) :
    capTensor C Q w 1 x (boxMove Q lamPlus (x.pos + j)
        (Multiset.card (capContent C w lamPlus j)) * capIdem C Q w y) -
      capTensor C Q w 1 y 1 ∈ capRelations C Q D w lamPlus j ν := by
  classical
  set N := Multiset.card (capContent C w lamPlus j) with hN
  have hb : x.pos < Multiset.card ν := by
    have := pos_le_card y
    omega
  convert mem_capRelations D (IsCapRelation.fromRight (C := C) (Q := Q) (w := w)
    x y ⟨x.pos, hb⟩ hy ⟨rfl, hpos⟩ 1) using 2
  · rw [map_one, one_mul]
    simp only [capTensor, one_mul]
    refine congrArg (fun z => _ ⊗ₜ TensorProductAlgebra.flip Q lamPlus z) ?_
    simp only [capIdem, finsum_eq_sum_of_fintype, ← mul_assoc]
    refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_assoc]
    refine (Finset.sum_mul _ _ _).trans (Eq.trans ?_ (Finset.sum_mul _ _ _).symm)
    refine Finset.sum_congr rfl fun t _ => ?_
    set S := insertTriple y s.1 with hS
    set T := insertTriple x t.1 with hT
    have hkS : (S.kappa j.castSucc : ℕ) = x.pos + 1 ∧ (S.kappa j.succ : ℕ) = x.pos + 1 + N := by
      constructor
      · show insertKappa y s.1 _ = _
        simp only [insertKappa, Fin.val_castSucc, lt_irrefl, dite_false]
        rw [dif_pos (Nat.le_succ _)]
        simp [s.2.1, hpos]
      · show insertKappa y s.1 _ = _
        simp only [insertKappa, Fin.val_succ]
        rw [dif_neg (by omega), dif_pos le_rfl]
        simp [s.2.2, hpos, hN]
    have hkT : (T.kappa j.castSucc : ℕ) = x.pos ∧ (T.kappa j.succ : ℕ) = x.pos + N := by
      constructor
      · show insertKappa x t.1 _ = _
        simp only [insertKappa, Fin.val_castSucc, lt_irrefl, dite_false]
        rw [dif_pos (Nat.le_succ _)]
        simp [t.2.1]
      · show insertKappa x t.1 _ = _
        simp only [insertKappa, Fin.val_succ]
        rw [dif_neg (by omega), dif_pos le_rfl]
        simp [t.2.2, hN]
    have hred : redPos S.kappa j.castSucc = x.pos + j + 1 := by
      simp only [redPos, Fin.val_castSucc, hkS.1]
      omega
    obtain ⟨b, hbpos⟩ : ∃ b, blackPos S.kappa b = x.pos + j := by
      rcases exists_pos S.kappa (p := x.pos + j)
        (by have := redPos_lt S.kappa j.castSucc; omega) with h | ⟨m, hm⟩
      · exact h
      · exfalso
        have hlt : m < j.castSucc := (redPos_strictMono S.kappa).lt_iff_lt.1 (by omega)
        have hmj : (m : ℕ) < j := Fin.lt_def.1 hlt
        have := kappa_le_pos x (m := ⟨m, by have := j.isLt; omega⟩) hmj
        have h1 : (S.kappa m : ℕ) = (x.triple.kappa ⟨m, by have := j.isLt; omega⟩ : ℕ) := by
          show insertKappa y s.1 m = _
          simp only [insertKappa, dif_pos hmj]
          rw [hy]
        simp only [redPos] at hm
        omega
    obtain ⟨r, hr, -⟩ := exists_step_to_of_pos S (m := j.castSucc) (a := b) (by omega)
    have hkr : (r.kappa j.castSucc : ℕ) = x.pos ∧ (r.kappa j.succ : ℕ) = x.pos + 1 + N := by
      refine ⟨?_, ?_⟩
      · have := hr.2.1
        omega
      · rw [← hr.2.2 j.succ (fun e => by simp [Fin.ext_iff] at e)]
        exact hkS.2
    obtain ⟨u, hu, hu1, hu2⟩ := crossAt_prod_mul_idem (Q := Q) (lam := lamPlus)
      (m := j.castSucc) (m' := j.succ) (by simp) N le_rfl r hkr.1 hkr.2
    have hP : crossPos Q lamPlus (x.pos + j) * TensorProductAlgebra.idem Q lamPlus S =
        TensorProductAlgebra.idem Q lamPlus r * crossPos Q lamPlus (x.pos + j) := by
      have he : redPos r.kappa j.castSucc = x.pos + j := by
        simp only [redPos, Fin.val_castSucc, hkr.1]
      rw [← hr.swapPos_eq', he, idem_swapPos_mul_crossPos]
    set Ej := kappaIdem Q lamPlus (ν := ν + capContent C w lamPlus j) j.castSucc x.pos with hEj
    have hE2 : Ej * (redAt Q lamPlus j.castSucc * TensorProductAlgebra.idem Q lamPlus S) =
        crossPos Q lamPlus (x.pos + j) * TensorProductAlgebra.idem Q lamPlus S := by
      have e : ∀ v : StendhalTriple lamPlus (ν + capContent C w lamPlus j),
          (v.kappa j.castSucc : ℕ) = x.pos →
          TensorProductAlgebra.idem Q lamPlus v * redAt Q lamPlus j.castSucc *
            TensorProductAlgebra.idem Q lamPlus S =
          TensorProductAlgebra.idem Q lamPlus v * crossPos Q lamPlus (x.pos + j) *
            TensorProductAlgebra.idem Q lamPlus S := fun v hv => by
        rw [idem_mul_redAt_mul_idem_of_gt (by omega), hred, Nat.add_sub_cancel]
      have e' : Ej * (crossPos Q lamPlus (x.pos + j) * TensorProductAlgebra.idem Q lamPlus S) =
          crossPos Q lamPlus (x.pos + j) * TensorProductAlgebra.idem Q lamPlus S := by
        rw [hP, ← mul_assoc, hEj, (kappaIdem_mul_idem r).1, if_pos hkr.1]
      rw [← e', hEj, kappaIdem]
      refine (Finset.sum_mul _ _ _).trans (Eq.trans ?_ (Finset.sum_mul _ _ _).symm)
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← mul_assoc, ← mul_assoc, e v (Finset.mem_filter.1 hv).2]
    have hT : TensorProductAlgebra.idem Q lamPlus T * Ej = TensorProductAlgebra.idem Q lamPlus T :=
      by rw [hEj, (kappaIdem_mul_idem T).2, if_pos hkT.1]
    have hc : Commute (((List.range N).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod)
        Ej := Commute.list_prod_left _ _ fun _ hz => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      exact commute_crossAt_kappaIdem _ _ _
    have hru : (u.kappa j.succ : ℕ) = x.pos + 1 + N := by rw [hu]; exact hkr.2
    have hlast : TensorProductAlgebra.idem Q lamPlus T * redAt Q lamPlus j.succ *
        TensorProductAlgebra.idem Q lamPlus u =
        TensorProductAlgebra.idem Q lamPlus T * crossPos Q lamPlus (x.pos + j + N + 1) *
          TensorProductAlgebra.idem Q lamPlus u := by
      rw [idem_mul_redAt_mul_idem_of_gt (by omega)]
      congr 3
      simp only [redPos, Fin.val_succ, hru]
      omega
    have hprod : ((List.range N).reverse.map fun r =>
        crossPos Q lamPlus (x.pos + (j.castSucc : Fin (l + 2)) + 1 + r)).prod =
        ((List.range N).reverse.map fun r =>
          crossPos Q lamPlus (ν := ν + capContent C w lamPlus j) (x.pos + j + 1 + r)).prod := rfl
    rw [hprod] at hu1 hu2
    symm
    calc TensorProductAlgebra.idem Q lamPlus T * (redAt Q lamPlus j.succ *
          (((List.range N).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod *
            (redAt Q lamPlus j.castSucc * TensorProductAlgebra.idem Q lamPlus S)))
        = TensorProductAlgebra.idem Q lamPlus T * (redAt Q lamPlus j.succ *
          (((List.range N).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod *
            (Ej * (redAt Q lamPlus j.castSucc * TensorProductAlgebra.idem Q lamPlus S)))) := by
          conv_lhs => rw [← hT]
          simp only [← mul_assoc]
          rw [mul_assoc _ Ej, ← (commute_redAt_kappaIdem (by simp [Fin.ext_iff]) _).eq, ← mul_assoc,
            mul_assoc _ Ej, ← hc.eq, ← mul_assoc]
      _ = TensorProductAlgebra.idem Q lamPlus T * (redAt Q lamPlus j.succ *
          (((List.range N).reverse.map fun i => crossAt Q lamPlus (x.pos + i)).prod *
            (TensorProductAlgebra.idem Q lamPlus r * crossPos Q lamPlus (x.pos + j)))) := by
          rw [hE2, hP]
      _ = (TensorProductAlgebra.idem Q lamPlus T * redAt Q lamPlus j.succ *
            TensorProductAlgebra.idem Q lamPlus u) *
          ((((List.range N).reverse.map fun r => crossPos Q lamPlus (x.pos + j + 1 + r)).prod *
            TensorProductAlgebra.idem Q lamPlus r) * crossPos Q lamPlus (x.pos + j)) := by
          rw [← mul_assoc (List.prod _), hu1]
          simp only [mul_assoc]
      _ = TensorProductAlgebra.idem Q lamPlus T * (crossPos Q lamPlus (x.pos + j + N + 1) *
          (((List.range N).reverse.map fun r => crossPos Q lamPlus (x.pos + j + 1 + r)).prod *
            (crossPos Q lamPlus (x.pos + j) * TensorProductAlgebra.idem Q lamPlus S))) := by
          rw [hlast, hP]
          simp only [mul_assoc]
          congr 2
          rw [← mul_assoc (List.prod _) (TensorProductAlgebra.idem Q lamPlus r), ← hu2, hu1]
          simp only [mul_assoc]
          rw [← mul_assoc (TensorProductAlgebra.idem Q lamPlus u) (TensorProductAlgebra.idem Q lamPlus u),
            TensorProductAlgebra.idem_mul_idem]
      _ = TensorProductAlgebra.idem Q lamPlus T * (boxMove Q lamPlus (x.pos + j) N *
          TensorProductAlgebra.idem Q lamPlus S) := by
          rw [boxMove]
          simp only [mul_assoc]
  · rw [map_one]

end Relations

end FloerLinks.Webster

end
