/-
The counted polygons of a twisted code.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Generators

/-!
# The counted polygons of a twisted code

Suppose that the corner `2` at the extra point is in the region of the base point.  Along the loop
of the vertical axis the multiplicities above the loop, in the strip and below the copy jump only
at the points of the two generators.  So a counted union of faces of the twisted code is the
double of an old one, on the south side between generators that avoid the copies and on the north
side between generators that avoid the old loop, unless it covers both labels `1` and `2`, or is
a strip from a copy back to its old crossing.

## Main definitions

* `BorderedFloer.GeometricTwist.countedUnions`: the counted unions of faces.
* `BorderedFloer.GeometricTwist.reebTerm`: the element counted for one of them.
* `BorderedFloer.GeometricTwist.TwistSite.strip`: the first cells of the strip.

## Main results

* `BorderedFloer.GeometricTwist.typeDMatrix_eq_sum`: the matrix as a sum over counted unions.
* `BorderedFloer.GeometricTwist.TwistSite.eq_double_south`, `eq_double_north`,
  `eq_strip`, `false_of_copy_mem_target`: the classification.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer

variable {m g : ℕ}

open Classical in
/-- The counted unions of faces away from the base region between two sets of crossings. -/
def countedUnions (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) :
    Finset (Finset (Fin m × ZMod 4)) :=
  Finset.univ.filter fun S =>
    (∀ d, faceNext edge d ∈ S ↔ d ∈ S) ∧ Disjoint S P ∧ IsCountedPolygon p₀ edge S x y

theorem mem_countedUnions {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} {x y : Finset (Fin m)} {S : Finset (Fin m × ZMod 4)} :
    S ∈ countedUnions p₀ edge P x y ↔
      (∀ d, faceNext edge d ∈ S ↔ d ∈ S) ∧ Disjoint S P ∧ IsCountedPolygon p₀ edge S x y := by
  simp [countedUnions]

/-- What a union contributes: one, or the Reeb element of its corners at the extra point. -/
def reebTerm (p₀ : Fin m) (S : Finset (Fin m × ZMod 4)) : TorusAlgebra :=
  if cornerCount S p₀ = 0 then 1
  else TorusAlgebra.ρ (Finset.univ.filter fun j => (p₀, j) ∈ S)

/-- **The structure matrix as a sum over counted unions of faces.** -/
theorem typeDMatrix_eq_sum {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)}
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (low : Fin m → Fin g ⊕ Fin 2)
    (up : Fin m → Fin (g + 1))
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    typeDMatrix p₀ edge low up P x y = TorusAlgebra.ι (generatorIdem low x.1) *
      (∑ S ∈ countedUnions p₀ edge P x.1 y.1, reebTerm p₀ S) *
        TorusAlgebra.ι (generatorIdem low y.1) := by
  rw [typeDMatrix]
  congr 2
  exact sum_faceUnions hedge hP (fun S => IsCountedPolygon p₀ edge S x.1 y.1) (reebTerm p₀)

/-- The corners at a crossing, added up from one of them. -/
theorem cornerCount_eq_add (S : Finset (Fin m × ZMod 4)) (q : Fin m) (f : ZMod 4) :
    (cornerCount S q : ℤ) = (if (q, f) ∈ S then 1 else 0) + (if (q, f + 1) ∈ S then 1 else 0) +
      (if (q, f + 2) ∈ S then 1 else 0) + (if (q, f + 3) ∈ S then 1 else 0) := by
  have key : ∀ (B : ZMod 4 → Bool) (f : ZMod 4), (patternCount B : ℤ) =
      (if B f then 1 else 0) + (if B (f + 1) then 1 else 0) + (if B (f + 2) then 1 else 0) +
        (if B (f + 3) then 1 else 0) := by
    unfold patternCount
    decide
  rw [cornerCount_eq_patternCount, key _ f]
  simp [pattern]

/-- At an even end the alternating sum reads from that end. -/
theorem alternating_eq (a : ZMod 4 → ℤ) {f : ZMod 4} (hf : f = 0 ∨ f = 2) :
    a 1 + a 3 - a 0 - a 2 = a (f + 1) + a (f + 3) - a f - a (f + 2) := by
  obtain rfl | rfl := hf
  · simp
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl]
    ring

/-- A sequence that jumps by `c` at most at `i`. -/
theorem eq_add_of_step {f : ℕ → ℤ} {n i : ℕ} {c : ℤ} (hi : 1 ≤ i)
    (h : ∀ k < n, f (k + 1) = f k + if k + 1 = i then c else 0) :
    ∀ k ≤ n, f k = f 0 + if i ≤ k then c else 0 := by
  intro k hk
  induction k with
  | zero => simp [show ¬ i ≤ 0 by omega]
  | succ k ih =>
    rw [h k hk, ih (by omega)]
    split_ifs <;> omega

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)
  {T : Finset (Fin (m + n) × ZMod 4)} {z w : Finset (Fin (m + n))}

/-- The multiplicity of a union of new faces on the cell `k` of the strip. -/
def cellValue (T : Finset (Fin (m + n) × ZMod 4)) (k : ℕ) : ℤ :=
  if (old n (s.pt k), s.dir k) ∈ T then 1 else 0

/-- The multiplicity of a union of old faces on the side `north` of the arc `k`. -/
def sideValue (north : Bool) (U : Finset (Fin m × ZMod 4)) (k : ℕ) : ℤ :=
  if s.sideCorner north k ∈ U then 1 else 0

theorem cellValue_mem (k : ℕ) : 0 ≤ s.cellValue T k ∧ s.cellValue T k ≤ 1 := by
  unfold cellValue; split_ifs <;> omega

theorem sideValue_mem (north : Bool) (U : Finset (Fin m × ZMod 4)) (k : ℕ) :
    0 ≤ s.sideValue north U k ∧ s.sideValue north U k ≤ 1 := by
  unfold sideValue; split_ifs <;> omega

section Counted

variable (h2P : (p₀, 2) ∈ P)
  (hT : T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase z w)

include hT

theorem closed_of_counted : ∀ d, faceNext s.twistEdge d ∈ T ↔ d ∈ T :=
  (mem_countedUnions.1 hT).1

theorem disjoint_restrictSet : Disjoint (s.restrictSet T) P := by
  have h := (mem_countedUnions.1 hT).2.1
  rw [s.eq_twistSet (s.closed_of_counted hT)] at h
  exact (s.disjoint_twistBase_iff (s.faceNext_mem_restrictSet (s.closed_of_counted hT)) _).1 h

include h2P in
theorem two_notMem_restrictSet : (p₀, 2) ∉ s.restrictSet T := fun h =>
  Finset.disjoint_left.1 (s.disjoint_restrictSet hT) h h2P

theorem zero_notMem_restrictSet : (p₀, 0) ∉ s.restrictSet T := fun h =>
  Finset.disjoint_left.1 (s.disjoint_restrictSet hT) h s.zero_mem

theorem mem_iff_of_kind_eq_inl {d : Fin (m + n) × ZMod 4} {e : Fin m × ZMod 4}
    (h : s.kind d = Sum.inl e) : d ∈ T ↔ e ∈ s.restrictSet T := by
  conv_lhs => rw [s.eq_twistSet (s.closed_of_counted hT)]
  rw [s.mem_twistSet_of_kind_eq_inl h]

/-- The corners at an old crossing of the loop. -/
theorem old_corners {k : ℕ} (h : k < n) :
    let v := fun i => if (old n (s.pt (k + 1)), s.dir (k + 1) + i) ∈ T then (1 : ℤ) else 0
    v 0 = s.cellValue T (k + 1) ∧ v 1 = s.cellValue T k ∧
      v 2 = s.sideValue true (s.restrictSet T) k ∧
      v 3 = s.sideValue true (s.restrictSet T) (k + 1) := by
  have hc := s.closed_of_counted hT
  have hU := s.faceNext_mem_restrictSet hc
  obtain ⟨h0, h1, -⟩ := s.cell_mem_iff hc h
  have hk : ∀ i : ZMod 4, i ≠ 0 → i ≠ 1 →
      s.kind (old n (s.pt (k + 1)), s.dir (k + 1) + i) =
        Sum.inl (s.pt (k + 1), s.dir (k + 1) + i) := fun i hi hi' =>
    s.kind_old_of_ne (s.pt_ne (by omega) h) _ fun _ => by
      rw [s.pos_pt (by omega) h]
      exact ⟨(self_ne_add _ hi).symm, add_ne_add_of_ne _ hi'⟩
  refine ⟨by simp [cellValue], if_congr (h1.trans h0.symm) rfl rfl, if_congr ?_ rfl rfl,
    if_congr ?_ rfl rfl⟩
  · rw [s.mem_iff_of_kind_eq_inl hT (hk 2 (by decide) (by decide)),
      s.sideCorner_mem_iff hU h.le]
    simp
  · rw [s.mem_iff_of_kind_eq_inl hT (hk 3 (by decide) (by decide))]
    simp [sideCorner]

/-- The corners at a copy. -/
theorem copy_corners {k : ℕ} (h : k < n) :
    let v := fun i => if (s.copy (k + 1), s.dir (k + 1) + i) ∈ T then (1 : ℤ) else 0
    v 0 = s.sideValue false (s.restrictSet T) (k + 1) ∧
      v 1 = s.sideValue false (s.restrictSet T) k ∧
      v 2 = s.cellValue T k ∧ v 3 = s.cellValue T (k + 1) := by
  have hc := s.closed_of_counted hT
  have hU := s.faceNext_mem_restrictSet hc
  obtain ⟨h0, -, -⟩ := s.cell_mem_iff hc h
  refine ⟨if_congr ?_ rfl rfl, if_congr ?_ rfl rfl, if_congr h0.symm rfl rfl,
    if_congr ?_ rfl rfl⟩
  · rw [s.mem_iff_of_kind_eq_inl hT (s.kind_copy_of_ne (by omega) h (by simp; decide)
      (by simp; decide))]
    simp [sideCorner]
  · rw [s.mem_iff_of_kind_eq_inl hT (s.kind_copy_of_ne (by omega) h
      (add_ne_add_of_ne _ (by decide)) (add_ne_add_of_ne _ (by decide))),
      s.sideCorner_mem_iff hU h.le]
    simp
  · have e : s.dir (k + 1) + 3 = s.fwd (k + 1) - 1 := by
      rw [s.fwd_of_pos (by omega), sub_eq_add_neg]; rfl
    rw [e]
    rcases (show k + 1 ≤ n from h).eq_or_lt with e' | h'
    · obtain ⟨hl, hl'⟩ := s.last_mem_iff hc
      rw [e', hl', hl]
    · obtain ⟨g0, -, g3⟩ := s.cell_mem_iff hc h'
      rw [g3, g0]

/-- The jumps at the old crossing and at the copy are the points of the generators. -/
theorem jumps {k : ℕ} (h : k < n) :
    s.sideValue true (s.restrictSet T) (k + 1) - s.cellValue T (k + 1) -
        (s.sideValue true (s.restrictSet T) k - s.cellValue T k) =
      (if old n (s.pt (k + 1)) ∈ w then 1 else 0) -
        (if old n (s.pt (k + 1)) ∈ z then 1 else 0) ∧
    s.cellValue T (k + 1) - s.sideValue false (s.restrictSet T) (k + 1) -
        (s.cellValue T k - s.sideValue false (s.restrictSet T) k) =
      (if s.copy (k + 1) ∈ w then 1 else 0) - (if s.copy (k + 1) ∈ z then 1 else 0) := by
  have hdom := (mem_countedUnions.1 hT).2.2.1
  have hf := s.dir_eq (k + 1) h
  obtain ⟨a0, a1, a2, a3⟩ := s.old_corners hT h
  obtain ⟨b0, b1, b2, b3⟩ := s.copy_corners hT h
  simp only [add_zero] at a0 a1 a2 a3 b0 b1 b2 b3
  constructor
  · rw [← hdom _ fun e => s.pt_ne (by omega) h (old_injective n e),
      alternating_eq (fun i => if (old n (s.pt (k + 1)), i) ∈ T then 1 else 0) hf, a0, a1, a2, a3]
    ring
  · rw [← hdom _ (s.copy_ne_old (by omega) h p₀),
      alternating_eq (fun i => if (s.copy (k + 1), i) ∈ T then 1 else 0) hf, b0, b1, b2, b3]
    ring

include h2P in
/-- The values at the two ends of the loop. -/
theorem end_values :
    s.sideValue false (s.restrictSet T) 0 = 0 ∧ s.cellValue T n = 0 ∧
      s.sideValue true (s.restrictSet T) n = 0 ∧
      (s.cellValue T 0 = if (old n p₀, 2) ∈ T then 1 else 0) ∧
      (s.sideValue true (s.restrictSet T) 0 = if (p₀, 1) ∈ s.restrictSet T then 1 else 0) ∧
      s.sideValue false (s.restrictSet T) n = if (p₀, 3) ∈ s.restrictSet T then 1 else 0 := by
  have hc := s.closed_of_counted hT
  have hU := s.faceNext_mem_restrictSet hc
  have h2 := s.two_notMem_restrictSet h2P hT
  refine ⟨if_neg ?_, if_neg ?_, if_neg ?_, ?_, ?_, if_congr ?_ rfl rfl⟩
  · simpa [sideCorner, s.pt_zero, s.dir_zero] using h2
  · rw [(s.last_mem_iff hc).1]
    simpa [restrictSet, s.cornerImage_two] using h2
  · rw [s.sideCorner_mem_iff hU le_rfl, s.pt_succ_last, s.dir_succ_last]
    exact s.zero_notMem_restrictSet hT
  · rw [cellValue, s.pt_zero, s.dir_zero]
  · rw [sideValue, sideCorner, s.pt_zero, s.dir_zero]
    rfl
  · rw [s.sideCorner_mem_iff hU le_rfl, s.pt_succ_last, s.dir_succ_last]
    rfl

theorem eq_double {north : Bool}
    (h : ∀ k < n, s.cellValue T k = s.sideValue north (s.restrictSet T) k) :
    T = s.double north (s.restrictSet T) := by
  have hc := s.closed_of_counted hT
  conv_lhs => rw [s.eq_twistSet hc]
  refine congrArg (s.twistSet _) (Finset.ext fun k => ?_)
  simp only [cellsOf, sideCells, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hk
  rw [← (s.cell_mem_iff hc hk).1]
  have := h k hk
  unfold cellValue sideValue at this
  split_ifs at this <;> simp_all

include h2P in
/-- **Between generators that avoid the copies** a counted union is a double on the south. -/
theorem eq_double_south (hz : ∀ k, 1 ≤ k → k ≤ n → s.copy k ∉ z)
    (hw : ∀ k, 1 ≤ k → k ≤ n → s.copy k ∉ w) :
    T = s.double false (s.restrictSet T) ∧ s.CanDouble false (s.restrictSet T) := by
  obtain ⟨e1, e2, -, e4, -, e6⟩ := s.end_values h2P hT
  have hB := eq_add_of_step (f := fun k => s.cellValue T k - s.sideValue false (s.restrictSet T) k)
    (n := n) (i := n + 1) (c := 0) (by omega) fun k hk => by
      have := (s.jumps hT hk).2
      rw [if_neg (hz _ (by omega) hk), if_neg (hw _ (by omega) hk)] at this
      simp only [ite_self, add_zero]
      linarith
  have hn := hB n le_rfl
  simp only [e1, e2, sub_zero, ite_self, add_zero] at hn
  have := s.sideValue_mem false (s.restrictSet T) n
  have := s.cellValue_mem (T := T) 0
  refine ⟨s.eq_double hT fun k hk => ?_, s.faceNext_mem_restrictSet (s.closed_of_counted hT),
    s.zero_notMem_restrictSet hT, s.two_notMem_restrictSet h2P hT, ?_⟩
  · have := hB k hk.le
    simp only [e1, sub_zero, ite_self, add_zero] at this
    linarith
  · intro h
    simp only [Bool.false_eq_true, if_false] at h
    rw [if_pos h] at e6
    linarith

include h2P in
/-- Between generators that avoid the old loop the strip has the multiplicity of the north. -/
theorem cellValue_eq_north (hz : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ z)
    (hw : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ w) :
    ∀ k ≤ n, s.cellValue T k = s.sideValue true (s.restrictSet T) k := by
  obtain ⟨-, e2, e3, -, -, -⟩ := s.end_values h2P hT
  have hA := eq_add_of_step (f := fun k => s.sideValue true (s.restrictSet T) k - s.cellValue T k)
    (n := n) (i := n + 1) (c := 0) (by omega) fun k hk => by
      have := (s.jumps hT hk).1
      rw [if_neg (hz _ (by omega) hk), if_neg (hw _ (by omega) hk)] at this
      simp only [ite_self, add_zero]
      linarith
  intro k hk
  have hn := hA n le_rfl
  have := hA k hk
  simp only [e2, e3, sub_zero, ite_self, add_zero] at hn this
  linarith

include h2P in
/-- **Between generators that avoid the old loop** a counted union without the label `2` is a
double on the north. -/
theorem eq_double_north (hz : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ z)
    (hw : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ w) (h : (old n p₀, 2) ∉ T) :
    T = s.double true (s.restrictSet T) ∧ s.CanDouble true (s.restrictSet T) := by
  have hA := s.cellValue_eq_north h2P hT hz hw
  refine ⟨s.eq_double hT fun k hk => hA k hk.le,
    s.faceNext_mem_restrictSet (s.closed_of_counted hT), s.zero_notMem_restrictSet hT,
    s.two_notMem_restrictSet h2P hT, ?_⟩
  obtain ⟨-, -, -, e4, e5, -⟩ := s.end_values h2P hT
  have := hA 0 (Nat.zero_le n)
  rw [e4, e5, if_neg h] at this
  intro h'
  simp only [if_true] at h'
  rw [if_pos h'] at this
  exact zero_ne_one this

include h2P in
/-- Between generators that avoid the old loop the label `2` comes with the label `1`. -/
theorem labels_north (hz : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ z)
    (hw : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ w) (h : (old n p₀, 2) ∈ T) :
    (Finset.univ.filter fun j => (old n p₀, j) ∈ T) = {1, 2} := by
  have hA := s.cellValue_eq_north h2P hT hz hw
  obtain ⟨-, -, -, e4, e5, -⟩ := s.end_values h2P hT
  have h1 : (p₀, 1) ∈ s.restrictSet T := by
    have := hA 0 (Nat.zero_le n)
    rw [e4, e5, if_pos h] at this
    by_contra hn
    rw [if_neg hn] at this
    exact one_ne_zero this
  have hk : s.cornerImage (p₀, 1) = (old n p₀, 1) := by
    refine s.cornerImage_of_ne (by simp; decide) (by simp; decide) fun k hk hk' =>
      ⟨fun e => s.pt_ne hk hk' (congrArg Prod.fst e).symm,
        fun e => s.pt_ne hk hk' (congrArg Prod.fst e).symm⟩
  have h1' : (old n p₀, 1) ∈ T := by
    simpa [restrictSet, hk] using h1
  have h0 : (old n p₀, (0 : ZMod 4)) ∉ T := (mem_countedUnions.1 hT).2.2.2.2.2.2.1
  have h3 : (old n p₀, (3 : ZMod 4)) ∉ T := fun h3 => s.two_notMem_restrictSet h2P hT (by
    simpa [restrictSet, s.cornerImage_two] using h3)
  ext j
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    clear h0 h3; revert j; decide
  all_goals simp [h, h0, h1', h3] <;> decide

include h2P in
/-- **Nothing is counted to a copy** from a generator without one. -/
theorem false_of_copy_mem_target {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hz : ∀ k, 1 ≤ k → k ≤ n → s.copy k ∉ z)
    (hw : ∀ k, 1 ≤ k → k ≤ n → (s.copy k ∈ w ↔ k = i)) : False := by
  obtain ⟨e1, e2, -, -, -, -⟩ := s.end_values h2P hT
  have hB := eq_add_of_step (f := fun k => s.cellValue T k - s.sideValue false (s.restrictSet T) k)
    (n := n) (i := i) (c := 1) hi fun k hk => by
      have := (s.jumps hT hk).2
      rw [if_neg (hz _ (by omega) hk)] at this
      simp only [hw _ (by omega) hk] at this
      linarith
  have hn := hB n le_rfl
  simp only [e1, e2, if_pos hi', sub_zero] at hn
  have := s.sideValue_mem false (s.restrictSet T) n
  have := s.cellValue_mem (T := T) 0
  linarith

end Counted

/-- The first `i` cells of the strip. -/
def strip (i : ℕ) : Finset (Fin (m + n) × ZMod 4) :=
  s.twistSet ∅ (Finset.range i)

theorem faceNext_mem_strip (i : ℕ) (d : Fin (m + n) × ZMod 4) :
    faceNext s.twistEdge d ∈ s.strip i ↔ d ∈ s.strip i :=
  s.faceNext_mem_twistSet (by simp) _ d

/-- The corners in the first cells. -/
theorem mem_strip_iff {i : ℕ} (hi : i ≤ n) {d : Fin (m + n) × ZMod 4} :
    d ∈ s.strip i ↔ ∃ k < i, s.kind d = Sum.inr k := by
  rw [strip, mem_twistSet]
  cases s.kind d with
  | inl e => simp [InTwistSet]
  | inr k =>
    by_cases hk : k < n
    · simp [InTwistSet, hk]
    · simp [InTwistSet, hk]
      omega

include s in
theorem eq_strip (h2P : (p₀, 2) ∈ P)
    (hT : T ∈ countedUnions (old n p₀) s.twistEdge s.twistBase z w) {i j : ℕ} (hi : 1 ≤ i)
    (hi' : i ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n)
    (hzo : ∀ k, 1 ≤ k → k ≤ n → old n (s.pt k) ∉ z)
    (hzc : ∀ k, 1 ≤ k → k ≤ n → (s.copy k ∈ z ↔ k = i))
    (hwo : ∀ k, 1 ≤ k → k ≤ n → (old n (s.pt k) ∈ w ↔ k = j))
    (hwc : ∀ k, 1 ≤ k → k ≤ n → s.copy k ∉ w) :
    i = j ∧ T = s.strip i := by
  obtain ⟨e1, e2, e3, -, -, -⟩ := s.end_values h2P hT
  have hcount := (mem_countedUnions.1 hT).2.2
  set U := s.restrictSet T with hUdef
  have hA := eq_add_of_step (f := fun k => s.sideValue true U k - s.cellValue T k)
    (n := n) (i := j) (c := 1) hj fun k hk => by
      have := (s.jumps hT hk).1
      rw [if_neg (hzo _ (by omega) hk)] at this
      simp only [hwo _ (by omega) hk, ← hUdef] at this
      linarith
  have hB := eq_add_of_step (f := fun k => s.cellValue T k - s.sideValue false U k)
    (n := n) (i := i) (c := -1) hi fun k hk => by
      have := (s.jumps hT hk).2
      rw [if_neg (hwc _ (by omega) hk)] at this
      simp only [hzc _ (by omega) hk, ← hUdef] at this
      split_ifs at this ⊢ <;> linarith
  have hA0 : s.sideValue true U 0 - s.cellValue T 0 = -1 := by
    have := hA n le_rfl
    simp only [hUdef, e2, if_pos hj'] at this ⊢
    linarith
  have hB0 : s.cellValue T 0 - s.sideValue false U 0 = 1 := by
    have := s.sideValue_mem true U 0
    have := s.cellValue_mem (T := T) 0
    simp only [hUdef] at *
    omega
  -- the values along the loop
  have hval : ∀ k ≤ n, (k < i → s.cellValue T k = 1 ∧ s.sideValue false U k = 0) ∧
      (k < j → s.cellValue T k = 1 ∧ s.sideValue true U k = 0) ∧
      (i ≤ k → s.cellValue T k = s.sideValue false U k) ∧
      (j ≤ k → s.cellValue T k = s.sideValue true U k) := fun k hk => by
    have a := hA k hk
    have b := hB k hk
    simp only [hA0, hB0] at a b
    have := s.cellValue_mem (T := T) k
    have := s.sideValue_mem true U k
    have := s.sideValue_mem false U k
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      split_ifs at a b <;> omega
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hcopy3 := hcount.2.1 (s.copy (i + 1)) (s.copy_ne_old hi hi' p₀)
  have hold3 := hcount.2.1 (old n (s.pt (j + 1))) fun e => s.pt_ne hj hj' (old_injective n e)
  obtain ⟨a0, a1, a2, a3⟩ := s.old_corners hT (k := j) hj'
  obtain ⟨b0, b1, b2, b3⟩ := s.copy_corners hT (k := i) hi'
  simp only [add_zero, ← hUdef] at a0 a1 a2 a3 b0 b1 b2 b3
  have ca := cornerCount_eq_add T (old n (s.pt (j + 1))) (s.dir (j + 1))
  have cb := cornerCount_eq_add T (s.copy (i + 1)) (s.dir (i + 1))
  rw [a0, a1, a2, a3] at ca
  rw [b0, b1, b2, b3] at cb
  have hca : (cornerCount T (old n (s.pt (j + 1))) : ℤ) ≠ 3 := by exact_mod_cast hold3
  have hcb : (cornerCount T (s.copy (i + 1)) : ℤ) ≠ 3 := by exact_mod_cast hcopy3
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨-, p2, p3, -⟩ := hval (i + 1) hi'
      obtain ⟨q1, -, -, -⟩ := hval i (by omega)
      have := p2 (by omega); have := p3 le_rfl; have := q1 (by omega)
      omega
    · exact h
    · obtain ⟨p1, -, -, p4⟩ := hval (j + 1) hj'
      obtain ⟨-, q2, -, -⟩ := hval j (by omega)
      have := p1 (by omega); have := p4 le_rfl; have := q2 (by omega)
      omega
  -- the strip ends at `i + 1`
  have hlast : s.cellValue T (i + 1) = 0 ∧ s.sideValue true U (i + 1) = 0 ∧
      s.sideValue false U (i + 1) = 0 := by
    obtain ⟨-, -, p3, p4⟩ := hval (i + 1) hi'
    obtain ⟨-, q2, -, -⟩ := hval i (by omega)
    have := p3 le_rfl; have := p4 le_rfl; have := q2 (by omega)
    have := s.cellValue_mem (T := T) (i + 1)
    omega
  have hzero : ∀ k ≤ i + 1, s.sideValue true U k = 0 ∧ s.sideValue false U k = 0 := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · exact ⟨hlast.2.1, hlast.2.2⟩
    · exact ⟨((hval k (by omega)).2.1 hk).2, ((hval k (by omega)).1 hk).2⟩
  refine ⟨rfl, ?_⟩
  have hc := s.closed_of_counted hT
  have hsub : s.strip (i + 1) ⊆ T := fun d hd => by
    obtain ⟨k, hk, hd⟩ := (s.mem_strip_iff hi').1 hd
    have hone := ((hval k (by omega)).1 hk).1
    rw [s.eq_twistSet hc, s.mem_twistSet_of_kind_eq_inr hd, if_pos (by omega)]
    simp only [cellValue] at hone
    split_ifs at hone with h
    · simp [cellsOf, (s.cell_mem_iff hc (show k < n by omega)).1.1 h, show k < n by omega]
    · exact absurd hone zero_ne_one
  -- no corner of the union is next to the first cells
  refine (((exists_iterate_grow_iff s.twistEdge_twistEdge hc).1
    hcount.2.2.2.1.2.2).2 _ ⟨hsub, ?_, s.faceNext_mem_strip _⟩ ⟨(old n (s.pt 0), s.dir 0),
      (s.mem_strip_iff hi').2 ⟨0, by omega, s.kind_dir (Nat.zero_le n)⟩⟩).symm
  rintro ⟨q, l⟩ hx hn
  obtain ⟨l', hl'⟩ : ∃ l', (q, l') ∈ s.strip (i + 1) := hn.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨k, hk, hkind⟩ := (s.mem_strip_iff hi').1 hl'
  obtain ⟨e, hk', -⟩ | ⟨k', hk', he, hd⟩ := s.kind_cases (q, l')
  · rw [hkind] at hk'; exact absurd hk' Sum.inr_ne_inl
  obtain rfl : k = k' := Sum.inr_injective (hkind.symm.trans he)
  -- the crossing is the extra point or one of the first `i + 1` crossings of the strip
  have hold : ∀ a, a < i + 1 → (old n (s.pt (a + 1)), l) ∈ T →
      (old n (s.pt (a + 1)), l) ∈ s.strip (i + 1) := by
    intro a ha hmem
    obtain ⟨-, -, c2, c3⟩ := s.old_corners hT (k := a) (by omega)
    simp only [← hUdef, (hzero a (by omega)).1, (hzero (a + 1) (by omega)).1] at c2 c3
    rcases eq_add_cases (s.dir (a + 1)) l with rfl | rfl | rfl | rfl
    · refine (s.mem_strip_iff hi').2 ⟨a + 1, ?_, s.kind_dir (by omega)⟩
      by_contra hh
      obtain rfl : a = i := by omega
      have := hlast.1
      rw [cellValue, if_pos hmem] at this
      exact one_ne_zero this
    · exact (s.mem_strip_iff hi').2 ⟨a, ha, s.kind_left (by omega)⟩
    · rw [if_pos hmem] at c2; exact absurd c2 one_ne_zero
    · rw [if_pos hmem] at c3; exact absurd c3 one_ne_zero
  have hcopy : ∀ a, a < i + 1 → (s.copy (a + 1), l) ∈ T →
      (s.copy (a + 1), l) ∈ s.strip (i + 1) := by
    intro a ha hmem
    obtain ⟨c0, c1, -, c3⟩ := s.copy_corners hT (k := a) (by omega)
    simp only [← hUdef, add_zero, (hzero a (by omega)).2, (hzero (a + 1) (by omega)).2] at c0 c1 c3
    rcases eq_add_cases (s.dir (a + 1)) l with rfl | rfl | rfl | rfl
    · rw [if_pos hmem] at c0; exact absurd c0 one_ne_zero
    · rw [if_pos hmem] at c1; exact absurd c1 one_ne_zero
    · exact (s.mem_strip_iff hi').2 ⟨a, ha, s.kind_copy_two (by omega)⟩
    · refine (s.mem_strip_iff hi').2 ⟨a + 1, ?_, s.kind_copy_three (by omega) (by omega)⟩
      by_contra hh
      obtain rfl : a = i := by omega
      rw [if_pos hmem, hlast.1] at c3
      exact one_ne_zero c3
  have hextra : (old n p₀, l) ∈ T → (old n p₀, l) ∈ s.strip (i + 1) := by
    intro hmem
    obtain ⟨-, e2, -, -, e5, -⟩ := s.end_values h2P hT
    have h0 : (p₀, 1) ∉ U := fun h => by
      rw [← hUdef, if_pos h, (hzero 0 (by omega)).1] at e5
      exact zero_ne_one e5
    obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by
      clear hmem hn hx hold hcopy; revert l; decide
    · exact absurd hmem hcount.2.2.2.2.1
    · refine absurd ((s.mem_iff_of_kind_eq_inl hT (e := (p₀, 1)) ?_).1 hmem) h0
      rw [s.kind_old, s.pos_self, if_neg (by simp; decide), if_neg (by simp; decide),
        if_neg (by omega), if_neg (by omega)]
    · refine (s.mem_strip_iff hi').2 ⟨0, by omega, ?_⟩
      have := s.kind_dir (Nat.zero_le n)
      rwa [s.pt_zero, s.dir_zero] at this
    · refine absurd hmem fun h => ?_
      rw [cellValue, if_pos ((s.last_mem_iff hc).1.2 h)] at e2
      exact one_ne_zero e2
  obtain rfl | rfl | rfl | rfl : q = old n (s.pt k) ∨ q = old n (s.pt (k + 1)) ∨
      q = s.copy (k + 1) ∨ q = s.copy k := by
    rcases hd with h | h | ⟨-, h⟩ | h
    · exact .inl (congrArg Prod.fst h)
    · exact .inr (.inl (congrArg Prod.fst h))
    · exact .inr (.inr (.inl (congrArg Prod.fst h)))
    · exact .inr (.inr (.inr (congrArg Prod.fst h)))
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [s.pt_zero] at hx ⊢; exact hextra hx
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
      exact hold a (by omega) hx
  · exact hold k hk hx
  · exact hcopy k hk hx
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [s.copy_zero] at hx ⊢; exact hextra hx
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
      exact hcopy a (by omega) hx

end TwistSite

end BorderedFloer.GeometricTwist
