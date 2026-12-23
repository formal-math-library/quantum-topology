/-
Charts of decorated circles on the picture of the sphere around a line.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleMap
import Canon.Lemmas.DefectTQFT.Gray.Realise.StackMark
import Canon.Lemmas.FurtherNotions.ChartOrientation

/-!
# Charts of decorated circles

A circle whose vertices lie in regions or on surfaces, each surface between the regions of the
edges at its point as the sign of the point says, has a chart on the picture of the sphere around
a line with its word: the surfaces against the orientation of the circle, each with the sign
opposite to that of its point.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.CyclicOrder.word`: the word of a circle.
* `DefectTQFT.StratifiedComplex.CyclicOrder.IsColoured`: regions and surfaces fit together.
* `DefectTQFT.StratifiedComplex.CyclicOrder.exists_chart`: the chart.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.CyclicOrder

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 2} (C : CyclicOrder S)

/-- The surface at a vertex, with the sign opposite to that of its point. -/
def wall (i : ℕ) : Option (L 2 × ℤˣ) :=
  (S.label {C.vertex i}).bind fun x =>
    if h : x.1 = 2 then some (h ▸ x.2, -S.orient {C.vertex i}) else none

/-- The surfaces at the first `i` vertices. -/
def wallsBefore (i : ℕ) : List (L 2 × ℤˣ) :=
  (List.range i).filterMap C.wall

/-- The word of a circle: its surfaces against the orientation. -/
def word : List (L 2 × ℤˣ) :=
  (C.wallsBefore C.size).reverse

/-- Every vertex lies in the region of its two edges or on a surface between their regions, the
one before on the source side if the point is positive. -/
def IsColoured (src tgt : L 2 → L 3) : Prop :=
  ∀ i, (∃ u, S.label {C.vertex (i + 1)} = some ⟨3, u⟩ ∧
      S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, u⟩ ∧
      S.label {C.vertex (i + 1), C.vertex (i + 2)} = some ⟨3, u⟩) ∨
    ∃ y, S.label {C.vertex (i + 1)} = some ⟨2, y⟩ ∧
      S.label {C.vertex i, C.vertex (i + 1)} =
        some ⟨3, if S.orient {C.vertex (i + 1)} = 1 then src y else tgt y⟩ ∧
      S.label {C.vertex (i + 1), C.vertex (i + 2)} =
        some ⟨3, if S.orient {C.vertex (i + 1)} = 1 then tgt y else src y⟩

theorem wall_periodic : Function.Periodic C.wall C.size := fun i => by
  simp only [wall, C.periodic i]

theorem wallsBefore_succ (i : ℕ) :
    C.wallsBefore (i + 1) = C.wallsBefore i ++ (C.wall i).toList := by
  cases h : C.wall i <;> simp [wallsBefore, List.range_succ, List.filterMap_append, h]

theorem wallsBefore_prefix {i : ℕ} (hi : i ≤ C.size) :
    C.wallsBefore i <+: C.wallsBefore C.size :=
  List.IsPrefix.filterMap _ ⟨(List.range (C.size - i)).map (i + ·), by
    rw [← List.range_add, Nat.add_sub_cancel' hi]⟩

theorem length_wallsBefore_le {i : ℕ} (hi : i ≤ C.size) :
    (C.wallsBefore i).length ≤ C.word.length := by
  rw [word, List.length_reverse]
  exact (C.wallsBefore_prefix hi).length_le

/-- A surface in the word stands as far from its end as there are surfaces up to it. -/
theorem getElem?_word {i : ℕ} (hi : i < C.size) {w : L 2 × ℤˣ} (hw : C.wall i = some w) :
    C.word[C.word.length - (C.wallsBefore (i + 1)).length]? = some w := by
  obtain ⟨rest, hrest⟩ := C.wallsBefore_prefix (i := i + 1) hi
  rw [word, ← hrest, C.wallsBefore_succ, hw]
  simp

/-- Every letter of the word is at a vertex. -/
theorem exists_of_getElem?_word {k : ℕ} {w : L 2 × ℤˣ} (h : C.word[k]? = some w) :
    ∃ i < C.size, C.wall i = some w ∧ (C.wallsBefore (i + 1)).length = C.word.length - k := by
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 h
  have hex : ∃ i, C.word.length - k ≤ (C.wallsBefore (i + 1)).length := ⟨C.size - 1, by
    rw [Nat.sub_add_cancel C.size_pos, word, List.length_reverse]
    exact Nat.sub_le _ _⟩
  obtain ⟨i, hge, hmin⟩ : ∃ i, C.word.length - k ≤ (C.wallsBefore (i + 1)).length ∧
      ∀ j < i, ¬C.word.length - k ≤ (C.wallsBefore (j + 1)).length :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j => Nat.find_min hex⟩
  have hi : i < C.size := by
    by_contra hne
    refine hmin (C.size - 1) (by have := C.size_pos; omega) ?_
    rw [Nat.sub_add_cancel C.size_pos, word, List.length_reverse]
    exact Nat.sub_le _ _
  have hlt : (C.wallsBefore i).length < C.word.length - k := by
    cases i with
    | zero =>
      simp only [wallsBefore, List.range_zero, List.filterMap_nil, List.length_nil]
      omega
    | succ j => exact not_le.1 (hmin j (Nat.lt_succ_self j))
  rw [C.wallsBefore_succ, List.length_append] at hge
  cases hv : C.wall i with
  | none =>
    rw [hv, Option.toList_none, List.length_nil] at hge
    omega
  | some v =>
    rw [hv, Option.toList_some, List.length_singleton] at hge
    have hlen : (C.wallsBefore (i + 1)).length = C.word.length - k := by
      rw [C.wallsBefore_succ, hv, List.length_append, Option.toList_some, List.length_singleton]
      omega
    have h' := C.getElem?_word hi hv
    rw [hlen, show C.word.length - (C.word.length - k) = k by omega, h] at h'
    exact ⟨_, hi, hv.trans h'.symm, hlen⟩

section Regions

variable {src tgt : L 2 → L 3} {reg : ℕ → L 3} (h : C.IsColoured src tgt)
  (hreg : ∀ i, S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, reg i⟩)

include h hreg in
/-- A vertex without surface has one region on both sides; a surface changes them as its letter
says. -/
theorem regions_step (i : ℕ) :
    (C.wall (i + 1) = none ∧ reg (i + 1) = reg i ∧
        S.label {C.vertex (i + 1)} = some ⟨3, reg i⟩) ∨
      ∃ w, C.wall (i + 1) = some w ∧ S.label {C.vertex (i + 1)} = some ⟨2, w.1⟩ ∧
        S.orient {C.vertex (i + 1)} = -w.2 ∧ reg i = DefectData₃.signedEnd tgt src w ∧
        reg (i + 1) = DefectData₃.signedEnd src tgt w := by
  have key : ∀ {j : ℕ} {u : L 3}, S.label {C.vertex j, C.vertex (j + 1)} = some ⟨3, u⟩ →
      reg j = u := fun {j u} hj => by simpa [hreg j] using hj
  rcases h i with ⟨u, hv, h1, h2⟩ | ⟨y, hv, h1, h2⟩
  · exact Or.inl ⟨by simp [wall, hv], by rw [key h1, key h2], by rw [key h1, hv]⟩
  · refine Or.inr ⟨(y, -S.orient {C.vertex (i + 1)}), by simp [wall, hv], hv, (neg_neg _).symm,
      ?_, ?_⟩
    · rw [key h1]
      rcases Int.units_eq_one_or (S.orient {C.vertex (i + 1)}) with ho | ho <;>
        simp [DefectData₃.signedEnd, ho]
    · rw [key h2]
      rcases Int.units_eq_one_or (S.orient {C.vertex (i + 1)}) with ho | ho <;>
        simp [DefectData₃.signedEnd, ho]

theorem reg_periodic (hreg : ∀ i, S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, reg i⟩) :
    Function.Periodic reg C.size := fun i => by
  have h1 := hreg (i + C.size)
  rw [C.periodic i, Nat.add_right_comm, C.periodic (i + 1), hreg i] at h1
  simpa using h1.symm

include h hreg in
/-- The first vertex continues the region of the last edge. -/
theorem regions_before_first {i : ℕ} (hi : C.wallsBefore i = []) :
    reg (C.size - 1 + i) = reg (C.size - 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [C.wallsBefore_succ, List.append_eq_nil_iff] at hi
    have hN := C.size_pos
    rcases C.regions_step h hreg (C.size - 1 + i) with ⟨-, hs, -⟩ | ⟨w, hw, -⟩
    · rw [← Nat.add_assoc, hs, ih hi.1]
    · rw [show C.size - 1 + i + 1 = i + C.size by omega, C.wall_periodic i] at hw
      simp [hw] at hi

include h hreg in
/-- The region of the last edge is the one above the word. -/
theorem bulkAfter_word_length :
    bulkAfter src tgt (reg (C.size - 1)) C.word C.word.length = reg (C.size - 1) := by
  rcases hn : C.word.length with _ | n
  · rfl
  rw [bulkAfter]
  obtain ⟨w, hw⟩ : ∃ w, C.word[n]? = some w :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨i, hi, hwi, hlen⟩ := C.exists_of_getElem?_word hw
  have hnil : C.wallsBefore i = [] := by
    rw [C.wallsBefore_succ, hwi, List.length_append] at hlen
    simp only [Option.toList_some, List.length_singleton] at hlen
    exact List.length_eq_zero_iff.1 (by omega)
  have hN := C.size_pos
  rw [hw, Option.elim_some, ← C.regions_before_first h hreg hnil]
  rcases C.regions_step h hreg (C.size - 1 + i) with ⟨hs, -, -⟩ | ⟨v, hv, -, -, hb, -⟩
  · rw [show C.size - 1 + i + 1 = i + C.size by omega, C.wall_periodic i, hwi] at hs
    cases hs
  · rw [show C.size - 1 + i + 1 = i + C.size by omega, C.wall_periodic i, hwi] at hv
    obtain rfl := Option.some_inj.1 hv
    exact hb.symm

include h hreg in
/-- The region of an edge is the bulk after the surfaces of the word beyond it. -/
theorem reg_eq_bulkAfter {i : ℕ} (hi : i < C.size) :
    reg i = bulkAfter src tgt (reg (C.size - 1)) C.word
      (C.word.length - (C.wallsBefore (i + 1)).length) := by
  obtain ⟨d, hd⟩ : ∃ d, i + 1 + d = C.size := ⟨C.size - (i + 1), by omega⟩
  induction d generalizing i with
  | zero =>
    obtain rfl : i = C.size - 1 := by omega
    rw [Nat.sub_add_cancel C.size_pos, word, List.length_reverse, Nat.sub_self, bulkAfter]
  | succ d ih =>
    have hi' : i + 1 < C.size := by omega
    have hlen := C.length_wallsBefore_le (i := i + 1 + 1) (by omega)
    rw [C.wallsBefore_succ (i + 1), List.length_append] at hlen
    rcases C.regions_step h hreg i with ⟨hn, hs, -⟩ | ⟨w, hw, -, -, hb, -⟩
    · rw [← hs, ih hi' (by omega), C.wallsBefore_succ (i + 1), hn]
      simp
    · have hword := C.getElem?_word hi' hw
      rw [C.wallsBefore_succ (i + 1), hw, List.length_append, Option.toList_some,
        List.length_singleton] at hword
      rw [hw, Option.toList_some, List.length_singleton] at hlen
      rw [show C.word.length - (C.wallsBefore (i + 1)).length =
        C.word.length - ((C.wallsBefore (i + 1)).length + 1) + 1 by omega, bulkAfter, hword]
      exact hb

end Regions

/-- The parameter of a vertex on the loop around the middle square: a surface sits at its slot
and the other vertices in between, in their order. -/
def position (i : ℕ) : ℝ :=
  if i < C.size then
    ((C.wallsBefore (i + 1)).length +
        (if (C.wall i).isSome then 0 else ((i : ℝ) + 1) / ((C.size : ℝ) + 1))) /
      ((C.word.length : ℝ) + 1)
  else 4 + (C.wallsBefore 1).length / ((C.word.length : ℝ) + 1) +
    (if (C.wall 0).isSome then 0 else 1 / ((C.size : ℝ) + 1)) / ((C.word.length : ℝ) + 1)

theorem position_bounds {i : ℕ} (hi : i < C.size) :
    ((C.wallsBefore (i + 1)).length : ℝ) ≤ C.position i * ((C.word.length : ℝ) + 1) ∧
      C.position i * ((C.word.length : ℝ) + 1) < (C.wallsBefore (i + 1)).length + 1 := by
  have hn : (0 : ℝ) < (C.word.length : ℝ) + 1 := by positivity
  rw [position, if_pos hi, div_mul_cancel₀ _ hn.ne']
  split_ifs
  · simp
  · have h2 : (i : ℝ) + 1 ≤ C.size := by exact_mod_cast hi
    have h3 : ((i : ℝ) + 1) / ((C.size : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

theorem position_mem {i : ℕ} (hi : i < C.size) : C.position i ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := C.position_bounds hi
  have hc : ((C.wallsBefore (i + 1)).length : ℝ) ≤ C.word.length := by
    exact_mod_cast C.length_wallsBefore_le (i := i + 1) hi
  have hc0 : (0 : ℝ) ≤ (C.wallsBefore (i + 1)).length := Nat.cast_nonneg _
  constructor
  · nlinarith
  · rcases hw : C.wall i with _ | w
    · rw [position, if_pos hi, div_lt_one (by positivity)]
      have h2 : (i : ℝ) + 1 ≤ C.size := by exact_mod_cast hi
      have h3 : ((i : ℝ) + 1) / ((C.size : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      simp only [hw, Option.isSome_none, Bool.false_eq_true, if_false]
      linarith
    · rw [position, if_pos hi, div_lt_one (by positivity)]
      simp only [hw, Option.isSome_some, if_true]
      linarith

theorem position_size : C.position C.size = C.position 0 + 4 := by
  rw [position, if_neg (lt_irrefl _), position, if_pos C.size_pos]
  split_ifs <;> push_cast <;> ring

theorem position_succ {i : ℕ} (hi : i < C.size) : C.position i < C.position (i + 1) := by
  rcases (by omega : i + 1 < C.size ∨ i + 1 = C.size) with h | h
  · have hn : (0 : ℝ) < (C.word.length : ℝ) + 1 := by positivity
    obtain ⟨-, h1⟩ := C.position_bounds hi
    rcases hw : C.wall (i + 1) with _ | w
    · rw [position, position, if_pos hi, if_pos h, div_lt_div_iff_of_pos_right hn,
        C.wallsBefore_succ (i + 1), hw]
      simp only [Option.toList_none, List.append_nil, Option.isSome_none, Bool.false_eq_true,
        if_false]
      refine add_lt_add_right ?_ _
      push_cast
      split_ifs
      · positivity
      · exact div_lt_div_of_pos_right (by linarith) (by positivity)
    · refine lt_of_mul_lt_mul_right (h1.trans_le ?_) hn.le
      refine le_trans ?_ (C.position_bounds h).1
      rw [C.wallsBefore_succ (i + 1), hw]
      simp
  · rw [h, position_size]
    linarith [(C.position_mem hi).2, (C.position_mem C.size_pos).1]

section Marks

variable {src tgt : L 2 → L 3} {reg : ℕ → L 3} (h : C.IsColoured src tgt)
  (hreg : ∀ i, S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, reg i⟩)

include h hreg in
/-- At the position of a vertex the picture shows its surface or its region. -/
theorem circleMark_position {i : ℕ} (hi : i < C.size) :
    circleMark src tgt (reg (C.size - 1)) C.word (squareLoop (C.position i)) =
      match C.wall i with
      | some w => .surface w
      | none => .bulk (reg i) := by
  set a := reg (C.size - 1) with ha
  have hN := C.size_pos
  have hR : ∀ i < C.size, reg i = bulkAfter src tgt a C.word
      (C.word.length - (C.wallsBefore (i + 1)).length) := fun i hi =>
    C.reg_eq_bulkAfter h hreg hi
  have hn : (0 : ℝ) < (C.word.length : ℝ) + 1 := by positivity
  have hstart : bulkAfter src tgt a C.word C.word.length = a := C.bulkAfter_word_length h hreg
  obtain ⟨hp0, hp1⟩ := C.position_mem hi
  rw [squareLoop_side (b := 0) (by norm_num) (by simpa using hp0) (by simpa using hp1.le)]
  simp only [circleMark, Matrix.cons_val_one, Matrix.cons_val_zero, if_true, hstart]
  rcases hw : C.wall i with _ | w
  · obtain ⟨b0, b1⟩ := C.position_bounds hi
    rw [stackMark_evenlySpaced_of_bounds b0 (fun e' => ?_) (Or.inl b1), ← hR i hi]
    exfalso
    rw [position, if_pos hi, div_mul_cancel₀ _ hn.ne'] at e'
    simp only [hw, Option.isSome_none, Bool.false_eq_true, if_false, left_eq_add] at e'
    have : (0 : ℝ) < ((i : ℝ) + 1) / ((C.size : ℝ) + 1) := by positivity
    linarith
  · have hget := C.getElem?_word hi hw
    obtain ⟨hk, hget'⟩ := List.getElem?_eq_some_iff.1 hget
    rw [show C.position i = slot C.word.length
        (C.word.length - (C.wallsBefore (i + 1)).length) by
      rw [slot_eq_div (Nat.sub_le _ _),
        Nat.sub_sub_self (C.length_wallsBefore_le (i := i + 1) hi), position, if_pos hi]
      simp [hw],
      stackMark_evenlySpaced_slot hk, hget']

include h hreg in
/-- Between the positions of two consecutive vertices the picture shows the region of their
edge. -/
theorem circleMark_edge {i : ℕ} (hi : i < C.size) {s : ℝ}
    (hs : s ∈ Ioo (C.position i) (C.position (i + 1))) :
    circleMark src tgt (reg (C.size - 1)) C.word (squareLoop s) = .bulk (reg i) := by
  set a := reg (C.size - 1) with ha
  have hN := C.size_pos
  have hR : ∀ i < C.size, reg i = bulkAfter src tgt a C.word
      (C.word.length - (C.wallsBefore (i + 1)).length) := fun i hi =>
    C.reg_eq_bulkAfter h hreg hi
  have hn : (0 : ℝ) < (C.word.length : ℝ) + 1 := by positivity
  have hstart : bulkAfter src tgt a C.word C.word.length = a := C.bulkAfter_word_length h hreg
  obtain ⟨hp0, hp1⟩ := C.position_mem hi
  have hs0 := C.position_mem C.size_pos
  have hs5 : s < 5 := by
    rcases (by omega : i + 1 < C.size ∨ i + 1 = C.size) with h' | h'
    · linarith [(C.position_mem h').2, hs.2]
    · rw [h', C.position_size] at hs
      linarith [hs0.2, hs.2]
  obtain ⟨b, hb, hb0, hb1⟩ := exists_nat_le (hp0.trans hs.1.le) hs5
  rw [squareLoop_side hb hb0 hb1.le]
  have hlast : 1 ≤ s → i = C.size - 1 := fun h1 => by
    by_contra hne
    linarith [(C.position_mem (show i + 1 < C.size by omega)).2, hs.2]
  obtain ⟨bi0, bi1⟩ := C.position_bounds hi
  -- the side of the surfaces
  have htop : s < 1 → stackMark src tgt a (evenlySpaced C.word) s = .bulk (reg i) := by
    intro hs1
    have hlt : C.position i * ((C.word.length : ℝ) + 1) < s * ((C.word.length : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hs.1 hn
    have hnext : s * ((C.word.length : ℝ) + 1) < (C.wallsBefore (i + 1)).length + 1 ∨
        (C.wallsBefore (i + 1)).length = C.word.length := by
      rcases (by omega : i + 1 < C.size ∨ i + 1 = C.size) with h' | h'
      · left
        refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hs.2 hn) ?_
        rcases hw : C.wall (i + 1) with _ | w
        · refine (C.position_bounds h').2.le.trans_eq ?_
          rw [C.wallsBefore_succ (i + 1), hw]
          simp
        · rw [position, if_pos h', div_mul_cancel₀ _ hn.ne', C.wallsBefore_succ (i + 1), hw]
          simp
      · right
        rw [h', word, List.length_reverse]
    rw [stackMark_evenlySpaced_of_bounds (bi0.trans hlt.le) (fun e' => absurd e' (by linarith))
      hnext, ← hR i hi]
  interval_cases b <;>
    simp only [circleMark, Matrix.cons_val_one, Matrix.cons_val_zero, hstart] <;>
    norm_num at hb0 hb1 ⊢
  · exact htop hb1
  all_goals obtain rfl := hlast (by linarith)
  · rcases eq_or_lt_of_le hb0 with rfl | hlt
    · norm_num
      rw [stackMark_evenlySpaced_of_bounds (c := C.word.length) (x := 1) (by simp) (fun e' => ?_)
        (Or.inr rfl), Nat.sub_self]
      · rfl
      · exfalso; linarith
    · rw [if_neg (by linarith)]
  · exact ha
  · rw [if_neg (by linarith)]
  · rw [stackMark_evenlySpaced_of_bounds (c := 0) (x := s - 4) ?_ (fun _ => rfl) (Or.inl ?_),
      Nat.sub_zero, hstart]
    · push_cast
      exact mul_nonneg (by linarith) hn.le
    · push_cast
      rw [Nat.sub_add_cancel C.size_pos, C.position_size] at hs
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (show s - 4 < C.position 0 by
        linarith [hs.2]) hn) ?_
      rcases hw : C.wall 0 with _ | w
      · refine (C.position_bounds C.size_pos).2.le.trans_eq ?_
        simp [hw, wallsBefore]
      · rw [position, if_pos C.size_pos, div_mul_cancel₀ _ hn.ne']
        simp [hw, wallsBefore]

end Marks

/-- The orientation value of a tangent of the loop at a point inside a side is that of the
direction. -/
theorem det_squareLoop_side {m Δ : ℝ} {b : ℕ} (hb : b < 5) (hb0 : (b : ℝ) < m)
    (hb1 : m < b + 1) :
    (Matrix.of ![Δ • (squareLoop (b + 1) - squareLoop b), cubeOutward (squareLoop m),
      Pi.single 2 1]).det = Δ := by
  rw [squareLoop_side hb le_rfl (by linarith), squareLoop_side hb (by linarith) le_rfl,
    squareLoop_side hb hb0.le hb1.le, Matrix.det_fin_three]
  interval_cases b <;>
    norm_num at hb0 hb1 <;>
    simp [cubeOutward, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    split_ifs <;> norm_num [Fin.ext_iff] at * <;> linarith

/-- A straight piece of the loop has no corner in its middle. -/
theorem midpoint_ne_corner {s₀ s₁ : ℝ} (hne : s₀ ≠ s₁)
    (haff : ∀ t ∈ Icc (0 : ℝ) 1, squareLoop ((1 - t) * s₀ + t * s₁) =
      AffineMap.lineMap (squareLoop s₀) (squareLoop s₁) t) {b : ℕ} (hb : b < 4) :
    ((b : ℝ) + 1) ≠ (s₀ + s₁) / 2 := by
  intro hm
  have hd : 0 < |s₁ - s₀| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  set η := min (1 / 2 : ℝ) (|s₁ - s₀| / 2) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hd' : s₁ - s₀ ≠ 0 := sub_ne_zero.2 hne.symm
  have hr : |η / (s₁ - s₀)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hη0, div_le_iff₀ hd]
    linarith [min_le_right (1 / 2 : ℝ) (|s₁ - s₀| / 2)]
  obtain ⟨hr0, hr1⟩ := abs_le.1 hr
  have hat : ∀ r : ℝ, |r| ≤ 1 / 2 → squareLoop ((s₀ + s₁) / 2 + r * (s₁ - s₀)) =
      AffineMap.lineMap (squareLoop s₀) (squareLoop s₁) (1 / 2 + r) := fun r hr' => by
    obtain ⟨h0, h1⟩ := abs_le.1 hr'
    rw [← haff _ ⟨by linarith, by linarith⟩]
    ring_nf
  have e0 := hat 0 (by norm_num)
  have e1 := hat (η / (s₁ - s₀)) hr
  have e2 := hat (-(η / (s₁ - s₀))) (by rwa [abs_neg])
  rw [← hm] at e0 e1 e2
  rw [div_mul_cancel₀ _ hd'] at e1
  rw [neg_mul, div_mul_cancel₀ _ hd', ← sub_eq_add_neg] at e2
  rw [zero_mul, add_zero] at e0
  have hs : squareLoop ((b : ℝ) + 1 + η) + squareLoop ((b : ℝ) + 1 - η) =
      (2 : ℝ) • squareLoop ((b : ℝ) + 1) := by
    rw [e0, e1, e2]
    funext j
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [squareLoop_side (b := b + 1) (by omega) (by push_cast; linarith) (by push_cast; linarith),
    squareLoop_side (b := b) (by omega) (by linarith) (by linarith),
    squareLoop_side (b := b) (by omega) (by linarith) le_rfl] at hs
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  interval_cases b <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 <;>
    push_cast at h0 h1 <;> linarith

/-- A coloured circle has a chart on the picture of the sphere around a line with its word. -/
theorem exists_chart {src tgt : L 2 → L 3} (h : C.IsColoured src tgt) :
    ∃ a, S.label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, a⟩ ∧
      (∀ k w, C.word[k]? = some w →
        DefectData₃.signedEnd src tgt w = bulkAfter src tgt a C.word k) ∧
      Nonempty (S.PictureIso middleSquare (circleMark src tgt a C.word)
        fun q => [cubeOutward q, Pi.single 2 1]) := by
  classical
  have hex : ∀ i, ∃ u, S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, u⟩ := fun i => by
    rcases h i with ⟨u, -, h1, -⟩ | ⟨y, -, h1, -⟩ <;> exact ⟨_, h1⟩
  choose reg hreg using hex
  have hN := C.size_pos
  set a := reg (C.size - 1) with ha
  have hper := C.reg_periodic hreg
  have hR : ∀ i < C.size, reg i = bulkAfter src tgt a C.word
      (C.word.length - (C.wallsBefore (i + 1)).length) := fun i hi =>
    C.reg_eq_bulkAfter h hreg hi
  have hstep : ∀ j, (C.wall j = none ∧ S.label {C.vertex j} = some ⟨3, reg j⟩) ∨
      ∃ w, C.wall j = some w ∧ S.label {C.vertex j} = some ⟨2, w.1⟩ ∧
        S.orient {C.vertex j} = -w.2 ∧ reg j = DefectData₃.signedEnd src tgt w := fun j => by
    have he : j + C.size - 1 + 1 = j + C.size := by omega
    rcases C.regions_step h hreg (j + C.size - 1) with ⟨hn, hs, hl⟩ | ⟨w, hw, hl, ho, -, hs⟩
    · rw [he] at hn hl hs
      rw [C.wall_periodic j] at hn
      rw [C.periodic j, ← hs, hper j] at hl
      exact Or.inl ⟨hn, hl⟩
    · rw [he] at hw hl ho hs
      rw [C.wall_periodic j] at hw
      rw [C.periodic j] at hl ho
      rw [hper j] at hs
      exact Or.inr ⟨w, hw, hl, ho, hs⟩
  refine ⟨a, ?_, fun k w hk => ?_, ?_⟩
  · have := hreg (C.size - 1)
    rwa [Nat.sub_add_cancel C.size_pos] at this
  · obtain ⟨i, hi, hwi, hlen⟩ := C.exists_of_getElem?_word hk
    obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.1 hk
    rcases hstep i with ⟨hn, -⟩ | ⟨v, hv, -, -, hr⟩
    · rw [hwi] at hn; cases hn
    rw [hwi] at hv
    obtain rfl := Option.some_inj.1 hv
    rw [← hr, hR i hi, hlen, show C.word.length - (C.word.length - k) = k by omega]
  have hs0 := C.position_mem C.size_pos
  have hX : squareLoop '' Ico (C.position 0) (C.position 0 + 4) = middleSquare := by
    rw [image_squareLoop hs0.1 hs0.2]
    rfl
  obtain ⟨e, hPL, -, hmap⟩ := C.exists_squareMap C.position
    (fun i hi => C.position_succ hi) hs0.1 hs0.2 C.position_size hX
  have hn : (0 : ℝ) < (C.word.length : ℝ) + 1 := by positivity
  have hstart : bulkAfter src tgt a C.word C.word.length = a := C.bulkAfter_word_length h hreg
  have hmark_vertex : ∀ i < C.size, circleMark src tgt a C.word (squareLoop (C.position i)) =
      match C.wall i with
      | some w => .surface w
      | none => .bulk (reg i) := fun i hi => C.circleMark_position h hreg hi
  have hmark_edge : ∀ i < C.size, ∀ s ∈ Ioo (C.position i) (C.position (i + 1)),
      circleMark src tgt a C.word (squareLoop s) = .bulk (reg i) := fun i hi _ hs =>
    C.circleMark_edge h hreg hi hs
  have hpos : ∀ (x : S.Space), ∀ i < C.size,
      S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)} →
      C.param C.position i x.1 =
        C.position i + x.1 (C.vertex (i + 1)) * (C.position (i + 1) - C.position i) := by
    intro x i hi hx
    have := C.add_eq_one hx
    simp only [param]
    linear_combination C.position i * this
  refine ⟨.ofBarycentres e hPL (fun x => ?_) fun s k hs p hps hp haff hdet x hx => ?_⟩
  · obtain ⟨i, hi, hsx | hsx⟩ := (C.isSome_label _).1 x.2.2.2.1
    · have hsub : S.support x.1 ⊆ {C.vertex i, C.vertex (i + 1)} := hsx.le.trans (by simp)
      have hx1 := eq_single_of_support_subset_singleton x hsx.le
      rw [hmap x i hi hsub, hpos x i hi hsub, hx1,
        Pi.single_eq_of_ne (C.vertex_ne_succ i).symm, zero_mul, add_zero, hmark_vertex i hi,
        labelAt, hsx]
      rcases hstep i with ⟨hw, hl⟩ | ⟨w, hw, hl, -, -⟩ <;> rw [hw, hl] <;> rfl
    · rw [hmap x i hi hsx.le, labelAt, hsx, hreg i, hmark_edge i hi]
      · rfl
      · rw [hpos x i hi hsx.le]
        have h1 := C.add_eq_one hsx.le
        have hne := C.vertex_ne_succ i
        have hpa : 0 < x.1 (C.vertex i) := lt_of_le_of_ne (x.2.1 _)
          ((ne_zero_iff_mem_support x _).2 (by simp [hsx])).symm
        have hpb : 0 < x.1 (C.vertex (i + 1)) := lt_of_le_of_ne (x.2.1 _)
          ((ne_zero_iff_mem_support x _).2 (by simp [hsx])).symm
        have := C.position_succ hi
        constructor <;> nlinarith
  · obtain ⟨σ, hσ, hcard⟩ := hps
    obtain ⟨i, hi, hsi | hsi⟩ := (C.isSome_label s).1 (by simp [hσ])
    · subst hsi
      obtain rfl : k = 0 := by simpa using hs
      have hsub : ∀ a, S.support (p a).1 ⊆ {C.vertex i, C.vertex (i + 1)} := fun a =>
        (hp a).trans (by simp)
      have hpx := eq_single_of_support_subset_singleton _ (hp 0)
      obtain rfl : x = p 0 := Subtype.ext (by simpa using hx)
      have hq : (e (p 0)).1 = squareLoop (C.position i) := by
        rw [hmap _ i hi (hsub 0), hpos _ i hi (hsub 0), hpx,
          Pi.single_eq_of_ne (C.vertex_ne_succ i).symm, zero_mul, add_zero]
      obtain ⟨hp0, hp1⟩ := C.position_mem hi
      have hout : cubeOutward (squareLoop (C.position i)) = Pi.single 1 1 := by
        rw [squareLoop_side (b := 0) (by norm_num) (by simpa using hp0) (by simpa using hp1.le)]
        norm_num [cubeOutward, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      simp only [List.ofFn_zero, List.nil_append, hq, hout, hmark_vertex i hi]
      rcases hstep i with ⟨hw, hl⟩ | ⟨w, hw, -, ho, -⟩
      · rw [hl, Option.some_inj] at hσ
        subst hσ
        simp at hcard
      · rw [hw]
        have hone : ∀ j, (p j).1 (C.vertex i) = 1 := fun j => by
          rw [eq_single_of_support_subset_singleton _ (hp j), Pi.single_eq_same]
        simp only [ho, frameDet, Mark.orientValue]
        rcases Int.units_eq_one_or w.2 with h' | h' <;> simp [h', hone]
    · subst hsi
      obtain rfl : k = 1 := by
        rw [Finset.card_pair (C.vertex_ne_succ i)] at hs
        omega
      have hne := C.vertex_ne_succ i
      set t : Fin 2 → ℝ := fun a => (p a).1 (C.vertex (i + 1)) with ht
      have hone := fun a => C.add_eq_one (hp a)
      have hdetv : ((S.orient {C.vertex i, C.vertex (i + 1)} : ℤ) : ℝ) *
          frameDet _ hs (fun a => (p a).1) = t 1 - t 0 := by
        rw [C.orient_edge i, frameDet, Matrix.det_fin_two]
        simp only [Matrix.of_apply, ht]
        rw [show (1 : Fin (1 + 1)) = ⟨1 + 1 - 1, by norm_num⟩ from rfl,
          Finset.orderEmbOfFin_last hs (by norm_num),
          show (0 : Fin (1 + 1)) = ⟨0, by norm_num⟩ from rfl,
          Finset.orderEmbOfFin_zero hs (by norm_num)]
        simp only [show (⟨1 + 1 - 1, by norm_num⟩ : Fin (1 + 1)) = 1 from rfl,
          show (⟨0, by norm_num⟩ : Fin (1 + 1)) = 0 from rfl]
        have e0 := hone 0
        have e1 := hone 1
        split_ifs with hlt
        · simp [hlt.le]
          linear_combination (p 1).1 (C.vertex (i + 1)) * e0 -
            (p 0).1 (C.vertex (i + 1)) * e1
        · simp [(not_lt.1 hlt)]
          linear_combination (p 1).1 (C.vertex (i + 1)) * e0 -
            (p 0).1 (C.vertex (i + 1)) * e1
      have htne : t 0 ≠ t 1 := fun e' => by
        rw [e', sub_self] at hdetv
        rcases mul_eq_zero.1 hdetv with h' | h'
        · rcases Int.units_eq_one_or (S.orient {C.vertex i, C.vertex (i + 1)}) with ho | ho <;>
            simp [ho] at h'
        · exact hdet h'
      set D := C.position (i + 1) - C.position i with hD
      have hD0 : 0 < D := sub_pos.2 (C.position_succ hi)
      let σp : Fin 2 → ℝ := fun a => C.position i + t a * D
      have hep : ∀ a, (e (p a)).1 = squareLoop (σp a) := fun a => by
        rw [hmap _ i hi (hp a), hpos _ i hi (hp a)]
      have hcomb : ∀ (w : Fin 2 → ℝ) (z : S.Space), w 0 + w 1 = 1 →
          z.1 = ∑ a, w a • (p a).1 →
          S.support z.1 ⊆ {C.vertex i, C.vertex (i + 1)} ∧
            (e z).1 = squareLoop (w 0 * σp 0 + w 1 * σp 1) ∧
            z.1 (C.vertex (i + 1)) = w 0 * t 0 + w 1 * t 1 := by
        intro w z hw hz
        have hsub : S.support z.1 ⊆ {C.vertex i, C.vertex (i + 1)} := by
          intro u hu
          by_contra hu'
          refine (ne_zero_iff_mem_support z u).2 hu ?_
          simp [hz, eq_zero_of_support_subset (p 0) (hp 0) hu',
            eq_zero_of_support_subset (p 1) (hp 1) hu']
        have hval : z.1 (C.vertex (i + 1)) = w 0 * t 0 + w 1 * t 1 := by simp [hz, ht]
        refine ⟨hsub, ?_, hval⟩
        rw [hmap _ i hi hsub, hpos _ i hi hsub, hval]
        congr 1
        linear_combination (-(C.position i)) * hw
      have haff' : ∀ u ∈ Icc (0 : ℝ) 1, squareLoop ((1 - u) * σp 0 + u * σp 1) =
          AffineMap.lineMap (squareLoop (σp 0)) (squareLoop (σp 1)) u := by
        intro u hu
        obtain ⟨z, hz, hez⟩ := haff ![1 - u, u]
          ⟨fun a => by fin_cases a <;> simp <;> linarith [hu.1, hu.2], by simp⟩
        obtain ⟨-, hez', -⟩ := hcomb ![1 - u, u] z (by simp) hz
        rw [show (e z).1 = _ from hez] at hez'
        simpa [Fin.sum_univ_two, hep, AffineMap.lineMap_apply_module] using hez'.symm
      have hxw : x.1 = ∑ a, ![(1 / 2 : ℝ), 1 / 2] a • (p a).1 := by
        rw [hx]
        exact Finset.sum_congr rfl fun a _ => by fin_cases a <;> norm_num
      obtain ⟨hxs, hex', hxt⟩ := hcomb ![1 / 2, 1 / 2] x (by norm_num) hxw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hex' hxt
      have hmid : (1 / 2 : ℝ) * σp 0 + 1 / 2 * σp 1 = (σp 0 + σp 1) / 2 := by ring
      rw [hmid] at hex'
      have htI : ∀ a, 0 ≤ t a ∧ t a ≤ 1 := fun a =>
        ⟨(p a).2.1 _, by linarith [hone a, (p a).2.1 (C.vertex i)]⟩
      have hm : (σp 0 + σp 1) / 2 ∈ Ioo (C.position i) (C.position (i + 1)) := by
        obtain ⟨a0, b0⟩ := htI 0
        obtain ⟨a1, b1⟩ := htI 1
        simp only [σp]
        rcases htne.lt_or_gt with h' | h' <;> constructor <;> nlinarith
      have hs5 : (σp 0 + σp 1) / 2 < 5 := by
        rcases (by omega : i + 1 < C.size ∨ i + 1 = C.size) with h' | h'
        · linarith [(C.position_mem h').2, hm.2]
        · rw [h', C.position_size] at hm
          linarith [hs0.2, hm.2]
      obtain ⟨b, hb, hb0, hb1⟩ := exists_nat_le ((C.position_mem hi).1.trans hm.1.le) hs5
      have hdir := sub_eq_smul_of_affine (s₀ := σp 0) (s₁ := σp 1)
        (fun e' => htne (by simpa [σp, hD0.ne'] using e')) haff' hb hb0 hb1
      have hpos0 : 0 < (σp 0 + σp 1) / 2 := (C.position_mem hi).1.trans_lt hm.1
      have hb0' : (b : ℝ) < (σp 0 + σp 1) / 2 := by
        refine hb0.lt_of_ne fun hbm => ?_
        rcases b with _ | b
        · exact hpos0.ne (by simpa using hbm)
        · exact midpoint_ne_corner (fun e' => htne (by simpa [σp, hD0.ne'] using e')) haff'
            (b := b) (by omega) (by simpa using hbm)
      simp only [hex', hmark_edge i hi _ hm, List.ofFn_succ, List.ofFn_zero, List.cons_append,
        List.nil_append, Mark.orientValue, Fin.succ_zero_eq_one, hep]
      rw [hdir, hdetv, det_squareLoop_side (Δ := σp 1 - σp 0) hb hb0' hb1]
      have hΔ : σp 1 - σp 0 = (t 1 - t 0) * D := by simp only [σp]; ring
      rw [hΔ, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 (sub_ne_zero.2 htne.symm)) hD0

end DefectTQFT.StratifiedComplex.CyclicOrder

end
