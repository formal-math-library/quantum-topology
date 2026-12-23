/-
Carrying unions of faces of a bordered code to the twisted code.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Corners
import Canon.Lemmas.BorderedFloer.GeometricTwist.Disc

/-!
# Doubling a union of faces along the twisted loop

A union of faces of a bordered code, away from the corners `0` and `2` at the extra point, is
carried to the twisted code on one of two sides: the cells of the strip are taken where the union
lies on that side of the loop.  Then at every old crossing, or at its copy on the other side, the
pattern of corners is the old one, and at the remaining crossings the pattern has no corner to
count.  The number of faces, the Euler sum and the closed parts correspond, so discs go to discs
and counted polygons to counted polygons.

## Main definitions

* `BorderedFloer.GeometricTwist.TwistSite.sideCorner`, `sideCells`: the sides and their cells.
* `BorderedFloer.GeometricTwist.TwistSite.double`: the union carried to the twisted code.
* `BorderedFloer.GeometricTwist.TwistSite.mainCrossing`, `twinCrossing`: the two new crossings.

## Main results

* `BorderedFloer.GeometricTwist.TwistSite.isEmbeddedDisc_double`: discs correspond.
* `BorderedFloer.GeometricTwist.TwistSite.isCountedPolygon_double`: counted polygons correspond.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer

variable {m g : ℕ}

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)

/-! ### Faces -/

theorem twistSet_mono {S S' : Finset (Fin m × ZMod 4)} (hS : S ⊆ S') {K K' : Finset ℕ}
    (hK : K ⊆ K') : s.twistSet S K ⊆ s.twistSet S' K' := fun d hd => by
  rw [mem_twistSet] at hd ⊢
  revert hd
  cases s.kind d with
  | inl e => exact fun h => hS h
  | inr k =>
    intro h
    by_cases hk : k < n
    · simp only [InTwistSet, if_pos hk] at h ⊢; exact hK h
    · simp only [InTwistSet, if_neg hk] at h ⊢; exact hS h

/-- The new circuit of a renamed corner is the union of the old one without cells. -/
theorem faceOf_cornerImage (d : Fin m × ZMod 4) :
    faceOf s.twistEdge (s.cornerImage d) = s.twistSet (faceOf edge d) ∅ := by
  have hedge' := s.twistEdge_twistEdge
  have hf := faceNext_mem_faceOf s.edge_edge d
  have hT := faceNext_mem_faceOf hedge' (s.cornerImage d)
  have hsub : faceOf s.twistEdge (s.cornerImage d) ⊆ s.twistSet (faceOf edge d) ∅ :=
    faceOf_subset hedge' (s.faceNext_mem_twistSet hf ∅)
      ((s.cornerImage_mem_twistSet hf d).2 (self_mem_faceOf s.edge_edge d))
  have hle : faceOf edge d ⊆ s.restrictSet (faceOf s.twistEdge (s.cornerImage d)) :=
    faceOf_subset s.edge_edge (s.faceNext_mem_restrictSet hT)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, self_mem_faceOf hedge' _⟩)
  refine hsub.antisymm ?_
  conv_rhs => rw [s.eq_twistSet hT]
  exact s.twistSet_mono hle (Finset.empty_subset _)

/-- The circuit of a corner of a cell is that cell. -/
theorem faceOf_cell {k : ℕ} (h : k < n) {d : Fin (m + n) × ZMod 4}
    (hd : s.kind d = Sum.inr k) : faceOf s.twistEdge d = s.twistSet ∅ {k} := by
  have hedge' := s.twistEdge_twistEdge
  have h0 : ∀ e, faceNext edge e ∈ (∅ : Finset (Fin m × ZMod 4)) ↔
      e ∈ (∅ : Finset (Fin m × ZMod 4)) := by simp
  have hT := faceNext_mem_faceOf hedge' d
  refine (faceOf_subset hedge' (s.faceNext_mem_twistSet h0 {k})
    ((s.mem_twistSet_of_kind_eq_inr hd).2 (by simp [h]))).antisymm ?_
  have hself := self_mem_faceOf hedge' d
  rw [s.eq_twistSet hT] at hself ⊢
  rw [s.mem_twistSet_of_kind_eq_inr hd, if_pos h] at hself
  exact s.twistSet_mono (Finset.empty_subset _) (by simpa using hself)

/-! ### Sides and cells -/

/-- The corner of the side `north` over the arc from the `k`th crossing of the loop. -/
def sideCorner (north : Bool) (k : ℕ) : Fin m × ZMod 4 :=
  (s.pt k, s.dir k + if north then 3 else 0)

/-- The cells under which the union lies on the side `north`. -/
def sideCells (north : Bool) (S : Finset (Fin m × ZMod 4)) : Finset ℕ :=
  (Finset.range n).filter fun k => s.sideCorner north k ∈ S

/-- The union of faces carried to the twisted code on the side `north`. -/
def double (north : Bool) (S : Finset (Fin m × ZMod 4)) : Finset (Fin (m + n) × ZMod 4) :=
  s.twistSet S (s.sideCells north S)

/-- The condition for carrying a union of faces on the side `north`: it avoids the corners `0`
and `2` at the extra point and the boundary corner of that side. -/
def CanDouble (_s : TwistSite p₀ edge low P n) (north : Bool) (S : Finset (Fin m × ZMod 4)) :
    Prop :=
  (∀ d, faceNext edge d ∈ S ↔ d ∈ S) ∧ (p₀, 0) ∉ S ∧ (p₀, 2) ∉ S ∧
    (p₀, if north then 1 else 3) ∉ S

variable {north : Bool} {S : Finset (Fin m × ZMod 4)}

theorem faceNext_back {k : ℕ} (h : k ≤ n) :
    faceNext edge (s.pt (k + 1), s.dir (k + 1) + 2) = (s.pt k, s.dir k + 3) := by
  rw [faceNext, ← s.edge_pt k h, s.edge_edge, sub_eq_add_neg]
  rfl

/-- The side corner of an arc, seen at its far crossing. -/
theorem sideCorner_mem_iff (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) {k : ℕ} (h : k ≤ n) :
    s.sideCorner north k ∈ S ↔
      (s.pt (k + 1), s.dir (k + 1) + if north then 2 else 1) ∈ S := by
  cases north
  · simpa [sideCorner, s.faceNext_old_dir h] using (hS (s.pt k, s.dir k)).symm
  · simpa [sideCorner, s.faceNext_back h] using hS (s.pt (k + 1), s.dir (k + 1) + 2)

theorem sideCorner_zero (hS : s.CanDouble north S) : s.sideCorner north 0 ∉ S := by
  obtain ⟨-, -, h2, h13⟩ := hS
  cases north
  · simpa [sideCorner, s.pt_zero, s.dir_zero] using h2
  · simpa [sideCorner, s.pt_zero, s.dir_zero, show (2 : ZMod 4) + 3 = 1 from rfl] using h13

theorem sideCorner_last (hS : s.CanDouble north S) : s.sideCorner north n ∉ S := by
  obtain ⟨hc, h0, -, h13⟩ := hS
  rw [s.sideCorner_mem_iff hc le_rfl, s.pt_succ_last, s.dir_succ_last]
  cases north
  · exact h13
  · exact h0

/-- A corner of a cell is carried exactly when the side corner over it is. -/
theorem mem_double_of_kind_eq_inr (hS : s.CanDouble north S) {d : Fin (m + n) × ZMod 4} {k : ℕ}
    (h : k ≤ n) (hd : s.kind d = Sum.inr k) :
    d ∈ s.double north S ↔ s.sideCorner north k ∈ S := by
  rw [double, s.mem_twistSet_of_kind_eq_inr hd]
  rcases h.eq_or_lt with rfl | h
  · simp [hS.2.2.1, s.sideCorner_last hS]
  · simp [h, sideCells]

theorem cornerImage_mem_double (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (d : Fin m × ZMod 4) :
    s.cornerImage d ∈ s.double north S ↔ d ∈ S :=
  s.cornerImage_mem_twistSet hS d

theorem faceNext_mem_double (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (d : Fin (m + n) × ZMod 4) :
    faceNext s.twistEdge d ∈ s.double north S ↔ d ∈ s.double north S :=
  s.faceNext_mem_twistSet hS _ d

theorem CanDouble.mono {U : Finset (Fin m × ZMod 4)} (hS : s.CanDouble north S) (h : U ⊆ S)
    (hU : ∀ d, faceNext edge d ∈ U ↔ d ∈ U) : s.CanDouble north U :=
  ⟨hU, fun e => hS.2.1 (h e), fun e => hS.2.2.1 (h e), fun e => hS.2.2.2 (h e)⟩

/-! ### The two crossings -/

/-- The exchange of the crossings of the loop with their copies, on the side `north` only. -/
def exchange (north : Bool) (q : Fin (m + n)) : Fin (m + n) :=
  if north then
    Fin.addCases (fun p => if 1 ≤ s.pos p then s.copy (s.pos p) else old n p)
      (fun i => old n (s.pt (i.val + 1))) q
  else q

/-- The new crossing with the old pattern. -/
def mainCrossing (north : Bool) (p : Fin m) : Fin (m + n) :=
  s.exchange north (old n p)

/-- The new crossing with the doubled pattern. -/
def twinCrossing (north : Bool) (k : ℕ) : Fin (m + n) :=
  s.exchange north (s.copy k)

theorem twinCrossing_eq {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.twinCrossing north k = if north then old n (s.pt k) else s.copy k := by
  cases north
  · simp [twinCrossing, exchange]
  · simp only [twinCrossing, exchange, if_true, s.addCases_copy _ _ h h', Nat.sub_add_cancel h]

theorem mainCrossing_eq (p : Fin m) :
    s.mainCrossing north p =
      if north = true ∧ 1 ≤ s.pos p then s.copy (s.pos p) else old n p := by
  cases north <;> simp [mainCrossing, exchange, old]

theorem exchange_involutive (north : Bool) : Involutive (s.exchange north) := by
  intro q
  cases north
  · rfl
  rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
  · show s.exchange true (s.mainCrossing true p) = _
    rw [s.mainCrossing_eq]
    split_ifs with hp
    · rcases s.pos_eq_zero_or p with h0 | ⟨h, h', e⟩
      · omega
      · show s.twinCrossing true _ = _
        rw [s.twinCrossing_eq h h', e]
        rfl
    · show s.mainCrossing true p = _
      rw [s.mainCrossing_eq, if_neg hp]
  · show s.exchange true (s.twinCrossing true k) = _
    rw [s.twinCrossing_eq h h', if_pos rfl]
    show s.mainCrossing true (s.pt k) = _
    rw [s.mainCrossing_eq, s.pos_pt h h', if_pos ⟨rfl, h⟩]

theorem mainCrossing_injective (north : Bool) : Injective (s.mainCrossing north) :=
  (s.exchange_involutive north).injective.comp (old_injective n)

@[simp] theorem mainCrossing_self (north : Bool) : s.mainCrossing north p₀ = old n p₀ := by
  simp [s.mainCrossing_eq]

theorem mainCrossing_ne_twinCrossing {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) (p : Fin m) :
    s.mainCrossing north p ≠ s.twinCrossing north k := fun e =>
  s.copy_ne_old h h' p ((s.exchange_involutive north).injective e).symm

/-- Every crossing of the new code is of one of the two kinds. -/
theorem eq_main_or_twin (north : Bool) (q : Fin (m + n)) :
    (∃ p, q = s.mainCrossing north p) ∨
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ q = s.twinCrossing north k := by
  rcases s.eq_old_or_copy (s.exchange north q) with ⟨p, e⟩ | ⟨k, h, h', e⟩
  · exact .inl ⟨p, by rw [mainCrossing, ← e, s.exchange_involutive north q]⟩
  · exact .inr ⟨k, h, h', by rw [twinCrossing, ← e, s.exchange_involutive north q]⟩

/-! ### Patterns -/

theorem kind_old_of_ne {p : Fin m} (hp : p ≠ p₀) (j : ZMod 4)
    (h : 1 ≤ s.pos p → j ≠ s.dir (s.pos p) ∧ j ≠ s.dir (s.pos p) + 1) :
    s.kind (old n p, j) = Sum.inl (p, j) := by
  have e : ∀ i, ((p, j) : Fin m × ZMod 4) ≠ (p₀, i) := fun i e => hp (congrArg Prod.fst e)
  rw [s.kind_old, if_neg (e 2), if_neg (e 3), if_neg fun e => (h e.1).1 e.2,
    if_neg fun e => (h e.1).2 e.2]

theorem kind_copy_of_ne {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) {j : ZMod 4} (h2 : j ≠ s.dir k + 2)
    (h3 : j ≠ s.dir k + 3) : s.kind (s.copy k, j) = Sum.inl (s.pt k, j) := by
  rw [s.kind_copy h h', if_neg h2, if_neg h3]

theorem kind_copy_three {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.kind (s.copy k, s.dir k + 3) = Sum.inr k := by
  rw [s.kind_copy h h', if_neg (add_ne_add_of_ne _ (by decide)), if_pos rfl]

theorem kind_copy_two' {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.kind (s.copy k, s.dir k + 2) = Sum.inr (k - 1) := by
  rw [s.kind_copy h h', if_pos rfl]

theorem kind_left' {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.kind (old n (s.pt k), s.dir k + 1) = Sum.inr (k - 1) := by
  have := s.kind_left (k := k - 1) (by omega)
  rwa [Nat.sub_add_cancel h] at this

/-- **The old pattern at the main crossing.** -/
theorem pattern_mainCrossing (hS : s.CanDouble north S) {p : Fin m} (hp : p ≠ p₀) :
    pattern (s.double north S) (s.mainCrossing north p) = pattern S p := by
  funext j
  simp only [pattern, decide_eq_decide]
  rw [s.mainCrossing_eq]
  rcases s.pos_eq_zero_or p with ⟨h0, -⟩ | ⟨h, h', e⟩
  · rw [if_neg (by omega), double,
      s.mem_twistSet_of_kind_eq_inl (s.kind_old_of_ne hp j (by omega))]
  obtain ⟨i, hi⟩ : ∃ i, s.pos p = i + 1 := ⟨s.pos p - 1, by omega⟩
  rw [hi] at h h' e ⊢
  subst e
  have hstep := s.sideCorner_mem_iff (north := north) hS.1 (k := i) (by omega)
  cases north
  · rw [if_neg (by simp)]
    rcases eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rw [s.mem_double_of_kind_eq_inr hS h' (s.kind_dir h')]
      simp [sideCorner]
    · rw [s.mem_double_of_kind_eq_inr hS (by omega) (s.kind_left' h h'), Nat.add_sub_cancel]
      simpa using hstep
    all_goals
      rw [double, s.mem_twistSet_of_kind_eq_inl (s.kind_old_of_ne hp _ fun _ => ?_)]
      rw [hi]
      exact ⟨(self_ne_add _ (by decide)).symm, add_ne_add_of_ne _ (by decide)⟩
  · rw [if_pos ⟨rfl, h⟩]
    rcases eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rw [double, s.mem_twistSet_of_kind_eq_inl
        (s.kind_copy_of_ne h h' (self_ne_add _ (by decide)) (self_ne_add _ (by decide)))]
    · rw [double, s.mem_twistSet_of_kind_eq_inl (s.kind_copy_of_ne h h'
        (add_ne_add_of_ne _ (by decide)) (add_ne_add_of_ne _ (by decide)))]
    · rw [s.mem_double_of_kind_eq_inr hS (by omega) (s.kind_copy_two' h h'), Nat.add_sub_cancel]
      simpa using hstep
    · rw [s.mem_double_of_kind_eq_inr hS h' (s.kind_copy_three h h')]
      simp [sideCorner]

/-- The doubled pattern: one value beside the forward end and one beside the backward end. -/
def twinPattern (f : ZMod 4) (a b : Bool) (j : ZMod 4) : Bool :=
  if j = f ∨ j = f + 3 then a else b

/-- **The doubled pattern at the twin crossing.** -/
theorem pattern_twinCrossing (hS : s.CanDouble north S) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    pattern (s.double north S) (s.twinCrossing north k) =
      twinPattern (s.dir k) (decide (s.sideCorner north k ∈ S))
        (decide (s.sideCorner north (k - 1) ∈ S)) := by
  have hstep := s.sideCorner_mem_iff (north := north) hS.1 (k := k - 1) (by omega)
  rw [Nat.sub_add_cancel h] at hstep
  funext j
  suffices e : (s.twinCrossing north k, j) ∈ s.double north S ↔
      if j = s.dir k ∨ j = s.dir k + 3 then s.sideCorner north k ∈ S
      else s.sideCorner north (k - 1) ∈ S by
    simp only [pattern, twinPattern]
    split_ifs at e ⊢ <;> exact decide_eq_decide.2 e
  have hne : ∀ i : ZMod 4, i ≠ 0 → i ≠ 3 → ¬(s.dir k + i = s.dir k ∨ s.dir k + i = s.dir k + 3) :=
    fun i hi hi' => by rintro (e | e) <;> simp_all
  rw [s.twinCrossing_eq h h']
  cases north <;> simp only [if_true, Bool.false_eq_true, if_false]
  · rcases eq_add_cases (s.dir k) j with rfl | rfl | rfl | rfl
    · rw [if_pos (.inl rfl), double, s.mem_twistSet_of_kind_eq_inl
        (s.kind_copy_of_ne h h' (self_ne_add _ (by decide)) (self_ne_add _ (by decide)))]
      simp [sideCorner]
    · rw [if_neg (hne _ (by decide) (by decide)), double, s.mem_twistSet_of_kind_eq_inl
        (s.kind_copy_of_ne h h' (add_ne_add_of_ne _ (by decide))
          (add_ne_add_of_ne _ (by decide)))]
      simpa using hstep.symm
    · rw [if_neg (hne _ (by decide) (by decide)),
        s.mem_double_of_kind_eq_inr hS (by omega) (s.kind_copy_two' h h')]
    · rw [if_pos (.inr rfl), s.mem_double_of_kind_eq_inr hS h' (s.kind_copy_three h h')]
  · have hk : ∀ i : ZMod 4, i ≠ 0 → i ≠ 1 →
        s.kind (old n (s.pt k), s.dir k + i) = Sum.inl (s.pt k, s.dir k + i) := fun i hi hi' =>
      s.kind_old_of_ne (s.pt_ne h h') _ fun _ => by
        rw [s.pos_pt h h']
        exact ⟨(self_ne_add _ hi).symm, add_ne_add_of_ne _ hi'⟩
    rcases eq_add_cases (s.dir k) j with rfl | rfl | rfl | rfl
    · rw [if_pos (.inl rfl), s.mem_double_of_kind_eq_inr hS h' (s.kind_dir h')]
    · rw [if_neg (hne _ (by decide) (by decide)),
        s.mem_double_of_kind_eq_inr hS (by omega) (s.kind_left' h h')]
    · rw [if_neg (hne _ (by decide) (by decide)), double,
        s.mem_twistSet_of_kind_eq_inl (hk _ (by decide) (by decide))]
      simpa using hstep.symm
    · rw [if_pos (.inr rfl), double,
        s.mem_twistSet_of_kind_eq_inl (hk _ (by decide) (by decide))]
      simp [sideCorner]

/-- At the extra point only the corner `1` is carried. -/
theorem mem_double_extra_iff (hS : s.CanDouble north S) (j : ZMod 4) :
    (old n p₀, j) ∈ s.double north S ↔ j = 1 ∧ (p₀, 1) ∈ S := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  · rw [double, s.mem_twistSet_of_kind_eq_inl (e := (p₀, 0))
      (by rw [s.kind_old, s.pos_self, if_neg, if_neg] <;> simp <;> decide +revert)]
    simp [hS.2.1, show (0 : ZMod 4) ≠ 1 from by decide]
  · rw [double, s.mem_twistSet_of_kind_eq_inl (e := (p₀, 1))
      (by rw [s.kind_old, s.pos_self, if_neg, if_neg] <;> simp <;> decide +revert)]
    simp
  · have := s.kind_dir (Nat.zero_le n)
    rw [s.pt_zero, s.dir_zero] at this
    rw [s.mem_double_of_kind_eq_inr hS (Nat.zero_le n) this]
    simp [s.sideCorner_zero hS, show (2 : ZMod 4) ≠ 1 from by decide]
  · rw [s.mem_double_of_kind_eq_inr hS le_rfl s.kind_three]
    simp [s.sideCorner_last hS, show (3 : ZMod 4) ≠ 1 from by decide]

/-- At the extra point the old union has at most one corner. -/
theorem mem_extra (hS : s.CanDouble north S) {j : ZMod 4} (h : (p₀, j) ∈ S) :
    j = if north then 3 else 1 := by
  obtain ⟨-, h0, h2, h13⟩ := hS
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by clear h; revert j; decide
  · exact absurd h h0
  · cases north
    · rfl
    · exact absurd h h13
  · exact absurd h h2
  · cases north
    · exact absurd h h13
    · rfl

/-! ### Closed parts -/

/-- A closed part is carried to a closed part. -/
theorem isClosedIn_double (hS : s.CanDouble north S) {U : Finset (Fin m × ZMod 4)}
    (hU : IsClosedIn edge S U) :
    IsClosedIn s.twistEdge (s.double north S) (s.double north U) := by
  obtain ⟨hsub, hN, hF⟩ := hU
  have hS' := hS.mono s hsub hF
  refine ⟨s.twistSet_mono hsub fun k hk => ?_, ?_, s.faceNext_mem_double hF⟩
  · simp only [sideCells, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hsub hk.2⟩
  rintro ⟨q, j⟩ hx hn
  rcases s.eq_main_or_twin north q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
  · by_cases hp : p = p₀
    · subst hp
      simp only [mainCrossing_self] at hx hn ⊢
      rw [s.mem_double_extra_iff hS] at hx
      rw [s.mem_double_extra_iff hS', s.mem_double_extra_iff hS'] at hn
      obtain rfl := hx.1
      exact absurd hn (by rintro (⟨e, -⟩ | ⟨e, -⟩) <;> exact absurd e (by decide))
    · have key : ∀ i, ((s.mainCrossing north p, i) ∈ s.double north S ↔ (p, i) ∈ S) ∧
          ((s.mainCrossing north p, i) ∈ s.double north U ↔ (p, i) ∈ U) := fun i =>
        ⟨by simpa [pattern] using congrFun (s.pattern_mainCrossing hS hp) i,
          by simpa [pattern] using congrFun (s.pattern_mainCrossing hS' hp) i⟩
      rw [(key j).1] at hx
      rw [(key _).2, (key _).2] at hn
      exact (key j).2.2 (hN (p, j) hx hn)
  · have keyS := fun i => congrFun (s.pattern_twinCrossing hS h h') i
    have keyU := fun i => congrFun (s.pattern_twinCrossing hS' h h') i
    simp only [pattern, twinPattern] at keyS keyU
    have hstep : ∀ V : Finset (Fin m × ZMod 4), (∀ d, faceNext edge d ∈ V ↔ d ∈ V) →
        (s.sideCorner north (k - 1) ∈ V ↔
          (s.pt k, s.dir k + if north then 2 else 1) ∈ V) := fun V hV => by
      simpa [Nat.sub_add_cancel h] using s.sideCorner_mem_iff (north := north) hV (k := k - 1)
        (by omega)
    -- the two values are at neighbouring old corners
    have hab : (s.sideCorner north (k - 1) ∈ U → s.sideCorner north k ∈ S →
        s.sideCorner north k ∈ U) ∧ (s.sideCorner north k ∈ U →
          s.sideCorner north (k - 1) ∈ S → s.sideCorner north (k - 1) ∈ U) := by
      rw [hstep U hF, hstep S hS.1]
      cases north
      · refine ⟨fun hb ha => hN _ ha (.inl ?_), fun ha hb => hN _ hb (.inr ?_)⟩
        · simpa [sideCorner] using hb
        · simpa [sideCorner] using ha
      · have h32 : (3 : ZMod 4) - 1 = 2 := rfl
        have h23 : (2 : ZMod 4) + 1 = 3 := rfl
        refine ⟨fun hb ha => hN _ ha (.inr ?_), fun ha hb => hN _ hb (.inl ?_)⟩
        · simpa [sideCorner, add_sub_assoc, h32] using hb
        · simpa [sideCorner, add_assoc, h23] using ha
    have hx' := keyS j
    rw [decide_eq_true hx] at hx'
    suffices hgoal : decide ((s.twinCrossing north k, j) ∈ s.double north U) = true from
      of_decide_eq_true hgoal
    rw [keyU]
    have main : ∀ i, (s.twinCrossing north k, i) ∈ s.double north U →
        (if j = s.dir k ∨ j = s.dir k + 3 then decide (s.sideCorner north k ∈ U)
          else decide (s.sideCorner north (k - 1) ∈ U)) = true := fun i hi => by
      have hi' := keyU i
      rw [decide_eq_true hi] at hi'
      revert hi' hx'
      split_ifs <;> simp only [eq_comm (a := true), decide_eq_true_eq] <;> intros <;>
        first | assumption | exact hab.1 ‹_› ‹_› | exact hab.2 ‹_› ‹_›
    rcases hn with hn | hn <;> exact main _ hn

/-- **Every closed part of a carried union is carried.** -/
theorem exists_isClosedIn_of_double (hS : s.CanDouble north S)
    {T : Finset (Fin (m + n) × ZMod 4)} (hT : IsClosedIn s.twistEdge (s.double north S) T) :
    IsClosedIn edge S (s.restrictSet T) ∧ T = s.double north (s.restrictSet T) := by
  obtain ⟨hsub, hN, hF⟩ := hT
  have hU := s.faceNext_mem_restrictSet hF
  have himg : ∀ d, d ∈ s.restrictSet T ↔ s.cornerImage d ∈ T := fun d => by simp [restrictSet]
  have hle : s.restrictSet T ⊆ S := fun d hd =>
    (s.cornerImage_mem_double hS.1 d).1 (hsub ((himg d).1 hd))
  have hS' := hS.mono s hle hU
  have heq : T = s.double north (s.restrictSet T) := by
    conv_lhs => rw [s.eq_twistSet hF]
    refine congrArg (s.twistSet _) (Finset.ext fun k => ?_)
    simp only [cellsOf, sideCells, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hk
    have h2 := s.mem_double_of_kind_eq_inr hS hk.le (s.kind_copy_two hk)
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact ⟨fun h' => absurd (h2.1 (hsub h')) (s.sideCorner_zero hS),
        fun h' => absurd h' (s.sideCorner_zero hS')⟩
    obtain ⟨hc0, -, hc3⟩ := s.cell_mem_iff hF hk
    cases north
    · -- the copy has the cell and the side corner next to each other
      have hc : s.cornerImage (s.sideCorner false k) = (s.copy k, s.dir k) := by
        simp [sideCorner, s.cornerImage_dir hk.le, s.fwd_of_pos h]
      have h31 : s.dir k + 3 = s.fwd k - 1 := by rw [s.fwd_of_pos h, sub_eq_add_neg]; rfl
      rw [himg, hc, ← hc3, ← h31]
      refine ⟨fun h' => hN _ ?_ (.inr ?_), fun h' => hN _ ?_ (.inl ?_)⟩
      · rw [← hc, s.cornerImage_mem_double hS.1, ← h2]
        exact hsub (hc3.1 (h31 ▸ h'))
      · rwa [sub_eq_add_neg]
      · rw [s.mem_double_of_kind_eq_inr hS hk.le (s.kind_copy_three h hk.le),
          ← s.cornerImage_mem_double (north := false) hS.1, hc]
        exact hsub h'
      · simpa [add_assoc, show (3 : ZMod 4) + 1 = 0 from rfl] using h'
    · have hc : s.cornerImage (s.sideCorner true k) = (old n (s.pt k), s.dir k + 3) := by
        refine s.cornerImage_of_ne (s.pt_ne_extra h hk.le _ _) (s.pt_ne_extra h hk.le _ _)
          fun i hi hi' => ⟨fun e => ?_, fun e => ?_⟩
        all_goals
          obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
          obtain rfl : k = i :=
            s.pt_injOn (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hi') e1
          revert e2
          simp
          decide
      rw [himg, hc, ← hc0]
      refine ⟨fun h' => hN _ ?_ (.inl ?_), fun h' => hN _ ?_ (.inr ?_)⟩
      · rw [← hc, s.cornerImage_mem_double hS.1, ← h2]
        exact hsub (hc0.1 h')
      · simpa [add_assoc, show (3 : ZMod 4) + 1 = 0 from rfl] using h'
      · rw [s.mem_double_of_kind_eq_inr hS hk.le (s.kind_dir hk.le),
          ← s.cornerImage_mem_double (north := true) hS.1, hc]
        exact hsub h'
      · rwa [sub_eq_add_neg]
  refine ⟨⟨hle, fun x hx hn => ?_, hU⟩, heq⟩
  obtain ⟨p, j⟩ := x
  by_cases hp : p = p₀
  · subst hp
    have e := s.mem_extra hS hx
    exfalso
    rcases hn with hn | hn
    · exact self_ne_add j (j := 1) (by decide) (e.trans (s.mem_extra hS (hle hn)).symm)
    · exact self_ne_add j (j := -1) (by decide)
        (e.trans ((s.mem_extra hS (hle hn)).symm.trans (sub_eq_add_neg j 1)))
  · have key : ∀ i, ((s.mainCrossing north p, i) ∈ s.double north S ↔ (p, i) ∈ S) ∧
        ((s.mainCrossing north p, i) ∈ s.double north (s.restrictSet T) ↔
          (p, i) ∈ s.restrictSet T) := fun i =>
      ⟨by simpa [pattern] using congrFun (s.pattern_mainCrossing hS hp) i,
        by simpa [pattern] using congrFun (s.pattern_mainCrossing hS' hp) i⟩
    refine (key j).2.1 (heq ▸ hN _ ((key j).1.2 hx) ?_)
    rw [← (key _).2, ← (key _).2, ← heq] at hn
    exact hn

theorem double_empty : s.double north ∅ = ∅ := by
  ext d
  simp only [double, mem_twistSet, sideCells, Finset.notMem_empty, iff_false]
  cases s.kind d with
  | inl e => simp [InTwistSet]
  | inr k => simp [InTwistSet]

/-- Connected unions correspond. -/
theorem isFacewiseConnected_double (hS : s.CanDouble north S) :
    IsFacewiseConnected s.twistEdge (s.double north S) ↔ IsFacewiseConnected edge S := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨Finset.nonempty_iff_ne_empty.2 fun e => ?_, fun U hU hUne => ?_⟩
    · rw [e, double_empty] at hne
      exact Finset.not_nonempty_empty hne
    obtain ⟨d, hd⟩ := hUne
    have := congrArg s.restrictSet (h _ (s.isClosedIn_double hS hU)
      ⟨_, (s.cornerImage_mem_double hU.2.2 d).2 hd⟩)
    rwa [double, double, s.restrictSet_twistSet hU.2.2, s.restrictSet_twistSet hS.1] at this
  · rintro ⟨⟨d, hd⟩, h⟩
    refine ⟨⟨_, (s.cornerImage_mem_double hS.1 d).2 hd⟩, fun T hT hne => ?_⟩
    obtain ⟨hU, e⟩ := s.exists_isClosedIn_of_double hS hT
    rw [e, h _ hU (Finset.nonempty_iff_ne_empty.2 fun e' => ?_)]
    rw [e', double_empty] at e
    exact Finset.not_nonempty_empty (e ▸ hne)

/-! ### Counting -/

/-- The faces of the carried union: one for each old face and one for each cell. -/
theorem card_image_faceOf_double (hS : s.CanDouble north S) :
    ((s.double north S).image (faceOf s.twistEdge)).card =
      (S.image (faceOf edge)).card + (s.sideCells north S).card := by
  have heq : (s.double north S).image (faceOf s.twistEdge) =
      (S.image (faceOf edge)).image (fun f => s.twistSet f ∅) ∪
        (s.sideCells north S).image (fun k => s.twistSet ∅ {k}) := by
    ext F
    simp only [Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases s.kind_cases d with ⟨e, he, hd'⟩ | ⟨k, hk, he, -⟩
      · exact .inl ⟨e, (s.mem_twistSet_of_kind_eq_inl he).1 hd,
          by rw [← hd', s.faceOf_cornerImage]⟩
      · have hside := (s.mem_double_of_kind_eq_inr hS hk he).1 hd
        have hkn : k < n := hk.lt_of_ne fun e => s.sideCorner_last hS (e ▸ hside)
        exact .inr ⟨k, by simp [sideCells, hkn, hside], (s.faceOf_cell hkn he).symm⟩
    · rintro (⟨e, he, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨_, (s.cornerImage_mem_double hS.1 e).2 he, s.faceOf_cornerImage e⟩
      · obtain ⟨hkn, hside⟩ := Finset.mem_filter.1 hk
        have hkn := Finset.mem_range.1 hkn
        exact ⟨_, (s.mem_double_of_kind_eq_inr hS hkn.le (s.kind_copy_two hkn)).2 hside,
          s.faceOf_cell hkn (s.kind_copy_two hkn)⟩
  have hclosed : ∀ f ∈ S.image (faceOf edge), ∀ x, faceNext edge x ∈ f ↔ x ∈ f := by
    intro f hf
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hf
    exact faceNext_mem_faceOf s.edge_edge d
  have hinj : Set.InjOn (fun f => s.twistSet f ∅) ↑(S.image (faceOf edge)) := fun a ha b hb e => by
    have := congrArg s.restrictSet e
    simp only at this
    rwa [s.restrictSet_twistSet (hclosed a (Finset.mem_coe.1 ha)),
      s.restrictSet_twistSet (hclosed b (Finset.mem_coe.1 hb))] at this
  have hinj' : Set.InjOn (fun k => s.twistSet ∅ {k}) ↑(s.sideCells north S) := fun a ha b hb e => by
    have := congrArg s.cellsOf e
    simp only at this
    rw [s.cellsOf_twistSet ∅ (K := {a}), s.cellsOf_twistSet ∅ (K := {b})] at this
    · simpa using this
    all_goals simp_all [sideCells]
  have hdis : Disjoint ((S.image (faceOf edge)).image fun f => s.twistSet f ∅)
      ((s.sideCells north S).image fun k => s.twistSet ∅ {k}) := by
    refine Finset.disjoint_left.2 fun F hF hF' => ?_
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨k, -, e⟩ := Finset.mem_image.1 hF'
    have := congrArg s.restrictSet e
    rw [s.restrictSet_twistSet (hclosed f hf), s.restrictSet_twistSet (by simp)] at this
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hf
    exact absurd (self_mem_faceOf s.edge_edge d) (this ▸ Finset.notMem_empty d)
  rw [heq, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injOn hinj']

/-- The Euler sum loses two for every cell. -/
theorem sum_eulerWeight_double (hS : s.CanDouble north S) :
    ∑ q, eulerWeight (pattern (s.double north S) q) =
      ∑ p, eulerWeight (pattern S p) - 2 * (s.sideCells north S).card := by
  have hmain : ∀ p, eulerWeight (pattern (s.double north S) (s.mainCrossing north p)) =
      eulerWeight (pattern S p) := fun p => by
    by_cases hp : p = p₀
    · subst hp
      rw [s.mainCrossing_self]
      have e1 : pattern (s.double north S) (old n p) = fun j =>
          decide (j = 1) && decide ((p, 1) ∈ S) := funext fun j => by
        simp [pattern, s.mem_double_extra_iff hS]
      have e2 : pattern S p = fun j =>
          decide (j = if north then 3 else 1) && decide ((p, if north then 3 else 1) ∈ S) :=
        funext fun j => by
          simp only [pattern, ← Bool.decide_and, decide_eq_decide]
          exact ⟨fun h => by obtain rfl := s.mem_extra hS h; exact ⟨rfl, h⟩,
            fun h => h.1 ▸ h.2⟩
      have h13 := hS.2.2.2
      rw [e1, e2]
      cases north
      · rfl
      · simp only [if_true] at h13 ⊢
        rw [decide_eq_false h13]
        generalize decide ((p, (3 : ZMod 4)) ∈ S) = c
        revert c
        decide
    · rw [s.pattern_mainCrossing hS hp]
  have key : ∀ f : ZMod 4, (f = 0 ∨ f = 2) → ∀ a b : Bool,
      eulerWeight (twinPattern f a b) = -((if a then 1 else 0) + if b then 1 else 0) := by
    unfold eulerWeight twinPattern
    decide
  let a : ℕ → ℤ := fun k => if s.sideCorner north k ∈ S then 1 else 0
  have htwin : ∀ i : Fin n,
      eulerWeight (pattern (s.double north S) (s.exchange north (Fin.natAdd m i))) =
        -(a (i.val + 1) + a i.val) := fun i => by
    have e : (Fin.natAdd m i) = s.copy (i.val + 1) := by
      rw [s.copy_eq_natAdd (by omega) i.isLt]
      simp
    rw [e, ← twinCrossing, s.pattern_twinCrossing hS (by omega) i.isLt,
      key _ (s.dir_eq _ i.isLt)]
    simp [a]
  rw [← Equiv.sum_comp (s.exchange_involutive north).toPerm, Fin.sum_univ_add]
  simp only [Involutive.coe_toPerm, htwin, Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl fun p _ => (show eulerWeight (pattern (s.double north S)
      (s.exchange north (Fin.castAdd n p))) = _ from hmain p),
    Fin.sum_univ_eq_sum_range (fun i => a (i + 1) + a i), Finset.sum_add_distrib]
  have hcard : ((s.sideCells north S).card : ℤ) = ∑ k ∈ Finset.range n, a k := by
    simp [a, sideCells, Finset.sum_boole]
  have hshift : ∑ k ∈ Finset.range n, a (k + 1) = ∑ k ∈ Finset.range n, a k := by
    have h1 := Finset.sum_range_succ' a n
    rw [Finset.sum_range_succ] at h1
    have e0 : a 0 = 0 := if_neg (s.sideCorner_zero hS)
    have en : a n = 0 := if_neg (s.sideCorner_last hS)
    linarith
  rw [hcard, hshift]
  ring

/-- **Discs correspond.** -/
theorem isEmbeddedDisc_double (hS : s.CanDouble north S) :
    IsEmbeddedDisc s.twistEdge (s.double north S) ↔ IsEmbeddedDisc edge S := by
  rw [isEmbeddedDisc_iff s.twistEdge_twistEdge (s.faceNext_mem_double hS.1),
    isEmbeddedDisc_iff s.edge_edge hS.1, s.isFacewiseConnected_double hS,
    s.card_image_faceOf_double hS, s.sum_eulerWeight_double hS]
  refine and_congr (by push_cast; omega) (and_congr_left' ⟨fun h p => ?_, fun h q => ?_⟩)
  · by_cases hp : p = p₀
    · subst hp
      intro j hj hj2
      simp only [pattern, decide_eq_true_eq] at hj hj2
      have := (s.mem_extra hS hj).trans (s.mem_extra hS hj2).symm
      exact absurd this (self_ne_add _ (by decide))
    · rw [← s.pattern_mainCrossing hS hp]
      exact h _
  · rcases s.eq_main_or_twin north q with ⟨p, rfl⟩ | ⟨k, h1, h2, rfl⟩
    · by_cases hp : p = p₀
      · subst hp
        intro j hj hj2
        simp only [pattern, decide_eq_true_eq, s.mainCrossing_self,
          s.mem_double_extra_iff hS] at hj hj2
        exact absurd (hj.1.trans hj2.1.symm) (self_ne_add _ (by decide))
      · rw [s.pattern_mainCrossing hS hp]
        exact h p
    · have key : ∀ f : ZMod 4, (f = 0 ∨ f = 2) → ∀ a b : Bool,
          IsSurfacePattern (twinPattern f a b) := by
        unfold IsSurfacePattern twinPattern
        decide
      rw [s.pattern_twinCrossing hS h1 h2]
      exact key _ (s.dir_eq k h2) _ _

/-! ### Counted polygons -/

theorem mem_image_mainCrossing_iff {x : Finset (Fin m)} {p : Fin m} :
    s.mainCrossing north p ∈ x.image (s.mainCrossing north) ↔ p ∈ x :=
  (s.mainCrossing_injective north).mem_finset_image

theorem twinCrossing_notMem_image {x : Finset (Fin m)} {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.twinCrossing north k ∉ x.image (s.mainCrossing north) := fun e => by
  obtain ⟨p, -, e⟩ := Finset.mem_image.1 e
  exact s.mainCrossing_ne_twinCrossing h h' p e

/-- At a twin crossing the corners come in pairs. -/
theorem twinCrossing_balanced (hS : s.CanDouble north S) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    cornerCount (s.double north S) (s.twinCrossing north k) ≠ 1 ∧
      cornerCount (s.double north S) (s.twinCrossing north k) ≠ 3 ∧
        let f : ZMod 4 → ℤ := fun i =>
          if (s.twinCrossing north k, i) ∈ s.double north S then 1 else 0
        f 1 + f 3 - f 0 - f 2 = 0 := by
  have key : ∀ e : ZMod 4, (e = 0 ∨ e = 2) → ∀ a b : Bool, let B := twinPattern e a b
      patternCount B ≠ 1 ∧ patternCount B ≠ 3 ∧
        (if B 1 then (1 : ℤ) else 0) + (if B 3 then 1 else 0) - (if B 0 then 1 else 0) -
          (if B 2 then 1 else 0) = 0 := by
    unfold patternCount twinPattern
    decide
  obtain ⟨h1, h3, h0⟩ := key _ (s.dir_eq k h') (decide (s.sideCorner north k ∈ S))
    (decide (s.sideCorner north (k - 1) ∈ S))
  rw [← s.pattern_twinCrossing hS h h'] at h1 h3 h0
  rw [cornerCount_eq_patternCount]
  exact ⟨h1, h3, by simpa [pattern] using h0⟩

theorem cornerCount_mainCrossing (hS : s.CanDouble north S) {p : Fin m} (hp : p ≠ p₀) :
    cornerCount (s.double north S) (s.mainCrossing north p) = cornerCount S p := by
  rw [cornerCount_eq_patternCount, cornerCount_eq_patternCount, s.pattern_mainCrossing hS hp]

theorem cornerCount_extra (hS : s.CanDouble north S) :
    cornerCount (s.double north S) (old n p₀) = if (p₀, 1) ∈ S then 1 else 0 := by
  rw [cornerCount, Finset.filter_congr fun j _ => s.mem_double_extra_iff hS j]
  by_cases h : (p₀, 1) ∈ S <;> simp [h, Finset.filter_eq']

theorem cornerCount_extra_old (hS : s.CanDouble north S) :
    cornerCount S p₀ = if (p₀, if north then 3 else 1) ∈ S then 1 else 0 := by
  have e : (Finset.univ.filter fun j : ZMod 4 => (p₀, j) ∈ S) =
      Finset.univ.filter fun j => j = (if north then 3 else 1) ∧
        (p₀, if north then 3 else 1) ∈ S :=
    Finset.filter_congr fun j _ => ⟨fun h => by obtain rfl := s.mem_extra hS h; exact ⟨rfl, h⟩,
      fun h => h.1 ▸ h.2⟩
  rw [cornerCount, e]
  by_cases h : (p₀, if north then 3 else 1) ∈ S <;> simp [h, Finset.filter_eq']

theorem mainCrossing_eq_extra_iff {p : Fin m} :
    s.mainCrossing north p = old n p₀ ↔ p = p₀ := by
  rw [← s.mainCrossing_self north, (s.mainCrossing_injective north).eq_iff]

/-- The crossings with a single corner away from the extra point correspond. -/
theorem card_single_double (hS : s.CanDouble north S) :
    (Finset.univ.filter fun q =>
        q ≠ old n p₀ ∧ cornerCount (s.double north S) q = 1).card =
      (Finset.univ.filter fun p => p ≠ p₀ ∧ cornerCount S p = 1).card := by
  refine (Finset.card_bij (fun p _ => s.mainCrossing north p) (fun p hp => ?_)
    (fun a _ b _ e => s.mainCrossing_injective north e) fun q hq => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun e => hp.1 (s.mainCrossing_eq_extra_iff.1 e),
      (s.cornerCount_mainCrossing hS hp.1).trans hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases s.eq_main_or_twin north q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
    · have hp : p ≠ p₀ := fun e => hq.1 (s.mainCrossing_eq_extra_iff.2 e)
      exact ⟨p, ⟨hp, (s.cornerCount_mainCrossing hS hp).symm.trans hq.2⟩, rfl⟩
    · exact absurd hq.2 (s.twinCrossing_balanced hS h h').1

include s in
/-- A disc with small faces and a single boundary corner turns at most twice elsewhere. -/
theorem card_single_le (hsmall : HasSmallFaces p₀ edge P)
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (hP : Disjoint S P)
    (hdisc : IsEmbeddedDisc edge S) (h3 : ∀ p, cornerCount S p ≠ 3)
    (hp₀ : cornerCount S p₀ = 1) :
    (Finset.univ.filter fun p => p ≠ p₀ ∧ cornerCount S p = 1).card ≤ 2 := by
  have htot := sum_defect s.edge_edge hS hdisc h3
  obtain ⟨j, hj⟩ : ∃ j, (p₀, j) ∈ S := by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < cornerCount S p₀ by omega)
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  have hle : ∀ f ∈ S.image (faceOf edge), (f.card : ℤ) ≤ 4 := fun f hf => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hf
    have := hsmall d (Finset.disjoint_left.1 hP hd)
    split_ifs at this <;> omega
  have hone : ((faceOf edge (p₀, j)).card : ℤ) = 3 := by
    have := hsmall _ (Finset.disjoint_left.1 hP hj)
    rw [if_pos (Finset.mem_image.2 ⟨_, self_mem_faceOf s.edge_edge _, rfl⟩)] at this
    exact_mod_cast this.1
  have hge : (1 : ℤ) ≤ ∑ f ∈ S.image (faceOf edge), (4 - (f.card : ℤ)) := by
    refine le_trans ?_ (Finset.single_le_sum (fun f hf => sub_nonneg.2 (hle f hf))
      (Finset.mem_image_of_mem _ hj))
    omega
  have hsplit : (Finset.univ.filter fun p => cornerCount S p = 1) =
      insert p₀ (Finset.univ.filter fun p => p ≠ p₀ ∧ cornerCount S p = 1) := by
    ext p
    by_cases hp : p = p₀ <;> simp [hp, hp₀]
  rw [hsplit, Finset.card_insert_of_notMem (by simp)] at htot
  push_cast at htot
  omega

theorem card_single_of_extra {T : Finset (Fin (m + n) × ZMod 4)}
    (h : cornerCount T (old n p₀) = 0) :
    (Finset.univ.filter fun q => cornerCount T q = 1) =
      Finset.univ.filter fun q => q ≠ old n p₀ ∧ cornerCount T q = 1 :=
  Finset.filter_congr fun q _ => ⟨fun e => ⟨fun e' => by subst e'; omega, e⟩, fun e => e.2⟩

/-- **Counted polygons correspond.** -/
theorem isCountedPolygon_double (hsmall : HasSmallFaces p₀ edge P)
    (hS : s.CanDouble north S) (hP : Disjoint S P) {x y : Finset (Fin m)} :
    IsCountedPolygon (old n p₀) s.twistEdge (s.double north S)
        (x.image (s.mainCrossing north)) (y.image (s.mainCrossing north)) ↔
      IsCountedPolygon p₀ edge S x y := by
  have hmem : ∀ {p : Fin m}, p ≠ p₀ → ∀ i,
      (s.mainCrossing north p, i) ∈ s.double north S ↔ (p, i) ∈ S := fun {p} hp i => by
    simpa [pattern] using congrFun (s.pattern_mainCrossing hS hp) i
  -- the conditions at the crossings
  have h1 : (∀ q, q ≠ old n p₀ →
      (if (q, 1) ∈ s.double north S then 1 else 0) +
        (if (q, 3) ∈ s.double north S then 1 else 0) -
        (if (q, 0) ∈ s.double north S then 1 else 0) -
        (if (q, 2) ∈ s.double north S then (1 : ℤ) else 0) =
      (if q ∈ y.image (s.mainCrossing north) then 1 else 0) -
        (if q ∈ x.image (s.mainCrossing north) then 1 else 0)) ↔
      ∀ p, p ≠ p₀ →
        (if (p, 1) ∈ S then 1 else 0) + (if (p, 3) ∈ S then 1 else 0) -
          (if (p, 0) ∈ S then 1 else 0) - (if (p, 2) ∈ S then (1 : ℤ) else 0) =
        (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0) := by
    refine ⟨fun h p hp => ?_, fun h q hq => ?_⟩
    · have := h (s.mainCrossing north p) fun e => hp (s.mainCrossing_eq_extra_iff.1 e)
      simp only [hmem hp, s.mem_image_mainCrossing_iff] at this
      exact this
    · rcases s.eq_main_or_twin north q with ⟨p, rfl⟩ | ⟨k, hk, hk', rfl⟩
      · have hp : p ≠ p₀ := fun e => hq (s.mainCrossing_eq_extra_iff.2 e)
        simp only [hmem hp, s.mem_image_mainCrossing_iff]
        exact h p hp
      · rw [if_neg (s.twinCrossing_notMem_image hk hk'),
          if_neg (s.twinCrossing_notMem_image hk hk')]
        exact (s.twinCrossing_balanced hS hk hk').2.2.trans (sub_self _).symm
  have h2 : (∀ q, q ≠ old n p₀ → cornerCount (s.double north S) q ≠ 3) ↔
      ∀ p, p ≠ p₀ → cornerCount S p ≠ 3 := by
    refine ⟨fun h p hp => ?_, fun h q hq => ?_⟩
    · rw [← s.cornerCount_mainCrossing hS hp]
      exact h _ fun e => hp (s.mainCrossing_eq_extra_iff.1 e)
    · rcases s.eq_main_or_twin north q with ⟨p, rfl⟩ | ⟨k, hk, hk', rfl⟩
      · have hp : p ≠ p₀ := fun e => hq (s.mainCrossing_eq_extra_iff.2 e)
        rw [s.cornerCount_mainCrossing hS hp]
        exact h p hp
      · exact (s.twinCrossing_balanced hS hk hk').2.1
  have h4 : (∀ q, q ∈ x.image (s.mainCrossing north) ∪ y.image (s.mainCrossing north) →
      cornerCount (s.double north S) q ≠ 4) ↔ ∀ p, p ∈ x ∪ y → cornerCount S p ≠ 4 := by
    have hextra : ∀ p, cornerCount (s.double north S) (s.mainCrossing north p) = 4 ↔
        cornerCount S p = 4 := fun p => by
      by_cases hp : p = p₀
      · subst hp
        rw [s.mainCrossing_self, s.cornerCount_extra hS, s.cornerCount_extra_old hS]
        split_ifs <;> simp
      · rw [s.cornerCount_mainCrossing hS hp]
    rw [← Finset.image_union, Finset.forall_mem_image]
    exact forall₂_congr fun p _ => not_congr (hextra p)
  have h5 : (old n p₀, (0 : ZMod 4)) ∉ s.double north S := by
    simp [s.mem_double_extra_iff hS, show (0 : ZMod 4) ≠ 1 from by decide]
  rw [IsCountedPolygon, IsCountedPolygon, h1, h2, h4, s.isEmbeddedDisc_double hS,
    iff_true_intro h5, iff_true_intro hS.2.1]
  refine and_congr_right fun _ => and_congr_right fun h3 => and_congr_right fun _ =>
    and_congr_right fun hdisc => and_congr_right fun _ => ?_
  have hnew := s.card_single_double hS
  have hold : cornerCount S p₀ = 0 → (Finset.univ.filter fun p => cornerCount S p = 1) =
      Finset.univ.filter fun p => p ≠ p₀ ∧ cornerCount S p = 1 := fun h =>
    Finset.filter_congr fun p _ => ⟨fun e => ⟨fun e' => by subst e'; omega, e⟩, fun e => e.2⟩
  have hnew' := fun h => congrArg Finset.card
    (card_single_of_extra (p₀ := p₀) (T := s.double north S) h)
  have c1 := s.cornerCount_extra hS
  have c2 := s.cornerCount_extra_old hS
  cases north
  · simp only [Bool.false_eq_true, if_false] at c2
    rw [c1, ← c2]
    by_cases h : cornerCount S p₀ = 0
    · rw [if_pos h, if_pos h, hnew' (c1.trans (c2.symm.trans h)), hnew, hold h]
    · rw [if_neg h, if_neg h, hnew]
  · have h13 := hS.2.2.2
    simp only [if_true] at c2 h13
    rw [if_neg h13] at c1
    rw [if_pos c1, hnew' c1, hnew]
    by_cases h : cornerCount S p₀ = 0
    · rw [if_pos h, hold h]
    · rw [if_neg h]
      have hone : cornerCount S p₀ = 1 := by
        rw [c2] at h ⊢
        split_ifs at h ⊢ <;> omega
      have := s.card_single_le hsmall hS.1 hP hdisc
        (fun p => if hp : p = p₀ then by subst hp; omega else h3 p hp) hone
      omega

end TwistSite

end BorderedFloer.GeometricTwist
