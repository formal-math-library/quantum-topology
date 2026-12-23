/-
Tests for diagrams of rational tangles.
-/
import Canon.Diagram.RationalTangle
import Mathlib.Tactic

namespace Diagram

/-! ### The value of a continued fraction -/

/-- The continued fractions `[3]`, `[0, 3]`, `[2, 2]` and `[4, -2, -2, 3]` have the values `3`,
`1/3`, `5/2` and `47/13`. -/
theorem fraction_values : fraction [3] = (3, 1) ∧ fraction [0, 3] = (1, 3) ∧
    fraction [2, 2] = (5, 2) ∧ fraction [4, -2, -2, 3] = (47, 13) := by decide

/-- The continued fractions `[0]` and `[0, 0]` of the two tangles without crossings have the
values `0/1` and `1/0`. -/
theorem fraction_trivial : fraction [0] = (0, 1) ∧ fraction [0, 0] = (1, 0) := by decide

/-- The value of `[a, …]` is `a` plus the inverse of the value of the rest, as rational numbers,
when the rest has a value different from `0` and from `1/0`. -/
theorem fraction_cons (a : ℤ) (l : List ℤ) (h1 : (fraction l).1 ≠ 0) (h2 : (fraction l).2 ≠ 0) :
    ((fraction (a :: l)).1 : ℚ) / (fraction (a :: l)).2 =
      a + (((fraction l).1 : ℚ) / (fraction l).2)⁻¹ := by
  have h1' : ((fraction l).1 : ℚ) ≠ 0 := by exact_mod_cast h1
  have h2' : ((fraction l).2 : ℚ) ≠ 0 := by exact_mod_cast h2
  simp only [fraction, Int.cast_add, Int.cast_mul]
  field_simp

/-- Numerator and denominator of the value of a continued fraction are coprime. -/
theorem fraction_coprime (l : List ℤ) : IsCoprime (fraction l).1 (fraction l).2 := by
  induction l with
  | nil => exact isCoprime_one_left
  | cons a l ih =>
    show IsCoprime (a * (fraction l).1 + (fraction l).2) (fraction l).1
    have := ih.symm.add_mul_left_left a
    rwa [add_comm, mul_comm] at this

/-! ### Diagrams of rational tangles -/

/-- The tangle `T(0)` has no crossings; its arcs join the two top ends and the two bottom ends. -/
theorem rationalTangle_zero : (rationalTangle [0]).numCrossings = 0 ∧
    (rationalTangle [0]).edge (Sum.inr endNW) = Sum.inr endNE ∧
    (rationalTangle [0]).edge (Sum.inr endSW) = Sum.inr endSE := by decide

/-- The tangle `T(0, 0)` has no crossings; its arcs join the two left ends and the two right
ends.  The empty continued fraction gives the same diagram. -/
theorem rationalTangle_infty : (rationalTangle [0, 0]).numCrossings = 0 ∧
    (rationalTangle [0, 0]).edge (Sum.inr endNW) = Sum.inr endSW ∧
    (rationalTangle [0, 0]).edge (Sum.inr endNE) = Sum.inr endSE ∧
    (rationalTangle []).edge (Sum.inr endNW) = Sum.inr endSW := by decide

/-- The number of crossings of the diagram of a list of integers is the sum of the absolute
values of its entries, whichever kind of band comes first. -/
theorem numCrossings_rationalAux (a : List ℤ) (b : Bool) :
    (rationalAux b a).numCrossings = (a.map Int.natAbs).sum := by
  have hh : ∀ (p : Bool) (n : ℕ) (T : TangleB.PD 2 2),
      ((hTwist p)^[n] T).numCrossings = T.numCrossings + n := by
    intro p n
    induction n with
    | zero => intro T; rfl
    | succ n ihn =>
      intro T
      rw [Function.iterate_succ_apply']
      show ((hTwist p)^[n] T).numCrossings + 1 = _
      rw [ihn]; ring
  have hv : ∀ (p : Bool) (n : ℕ) (T : TangleB.PD 2 2),
      ((vTwist p)^[n] T).numCrossings = T.numCrossings + n := by
    intro p n
    induction n with
    | zero => intro T; rfl
    | succ n ihn =>
      intro T
      rw [Function.iterate_succ_apply']
      show ((vTwist p)^[n] T).numCrossings + 1 = _
      rw [ihn]; ring
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x l ih =>
    cases b
    · show ((vTwist _)^[_] _).numCrossings = _
      rw [hv, ih]; simp [add_comm]
    · show ((hTwist _)^[_] _).numCrossings = _
      rw [hh, ih]; simp [add_comm]

/-- The diagram of the rational tangle `T(aₙ, …, a₁)` has `|aₙ| + ⋯ + |a₁|` crossings. -/
theorem numCrossings_rationalTangle (a : List ℤ) :
    (rationalTangle a).numCrossings = (a.map Int.natAbs).sum :=
  numCrossings_rationalAux a true

/-- The diagram of a rational tangle has no closed component without crossings. -/
theorem loops_rationalTangle (a : List ℤ) : (rationalTangle a).loops = 0 := by
  have hh : ∀ (p : Bool) (n : ℕ) (T : TangleB.PD 2 2), ((hTwist p)^[n] T).loops = T.loops := by
    intro p n
    induction n with
    | zero => intro T; rfl
    | succ n ihn => intro T; rw [Function.iterate_succ_apply']; exact ihn T
  have hv : ∀ (p : Bool) (n : ℕ) (T : TangleB.PD 2 2), ((vTwist p)^[n] T).loops = T.loops := by
    intro p n
    induction n with
    | zero => intro T; rfl
    | succ n ihn => intro T; rw [Function.iterate_succ_apply']; exact ihn T
  have key : ∀ (l : List ℤ) (b : Bool), (rationalAux b l).loops = 0 := by
    intro l
    induction l with
    | nil => intro b; cases b <;> rfl
    | cons x l ih =>
      intro b
      cases b
      · show ((vTwist _)^[_] _).loops = 0
        rw [hv, ih]
      · show ((hTwist _)^[_] _).loops = 0
        rw [hh, ih]
  exact key a true

/-- The tangle `T(1)` is one crossing: the ends NW, SW, SE, NE are joined to its darts `0`, `1`,
`2`, `3`, and the strand through the darts `1` and `3`, from SW to NE, is on top. -/
theorem rationalTangle_one : ∀ c : Fin (rationalTangle [1]).numCrossings,
    (rationalTangle [1]).edge (Sum.inr endNW) = Sum.inl (c, 0) ∧
    (rationalTangle [1]).edge (Sum.inr endSW) = Sum.inl (c, 1) ∧
    (rationalTangle [1]).edge (Sum.inr endSE) = Sum.inl (c, 2) ∧
    (rationalTangle [1]).edge (Sum.inr endNE) = Sum.inl (c, 3) ∧
    (rationalTangle [1]).oddOver c = true := by decide

/-- The tangle `T(-1)` is one crossing with the ends joined as in `T(1)`, and the strand through
the darts `0` and `2`, from NW to SE, on top. -/
theorem rationalTangle_neg_one : ∀ c : Fin (rationalTangle [-1]).numCrossings,
    (rationalTangle [-1]).edge (Sum.inr endNW) = Sum.inl (c, 0) ∧
    (rationalTangle [-1]).edge (Sum.inr endSW) = Sum.inl (c, 1) ∧
    (rationalTangle [-1]).edge (Sum.inr endSE) = Sum.inl (c, 2) ∧
    (rationalTangle [-1]).edge (Sum.inr endNE) = Sum.inl (c, 3) ∧
    (rationalTangle [-1]).oddOver c = false := by decide

/-- One vertical crossing is the same diagram as one horizontal crossing: `T(0, 1)` has the ends
NW, SW, SE, NE joined to the darts `0`, `1`, `2`, `3` of its crossing, as `T(1)` has. -/
theorem rationalTangle_zero_one : ∀ c : Fin (rationalTangle [0, 1]).numCrossings,
    (rationalTangle [0, 1]).edge (Sum.inr endNW) = Sum.inl (c, 0) ∧
    (rationalTangle [0, 1]).edge (Sum.inr endSW) = Sum.inl (c, 1) ∧
    (rationalTangle [0, 1]).edge (Sum.inr endSE) = Sum.inl (c, 2) ∧
    (rationalTangle [0, 1]).edge (Sum.inr endNE) = Sum.inl (c, 3) ∧
    (rationalTangle [0, 1]).oddOver c = true := by decide

/-- The tangle `T(3)` is a horizontal band: the left ends are joined to the crossing `0`, the
right ends to the crossing `2`, and the right darts of each crossing to the left darts of the
next one. -/
theorem rationalTangle_three :
    (rationalTangle [3]).edge (Sum.inr endNW) = Sum.inl (⟨0, by decide⟩, 0) ∧
    (rationalTangle [3]).edge (Sum.inr endSW) = Sum.inl (⟨0, by decide⟩, 1) ∧
    (rationalTangle [3]).edge (Sum.inl (⟨0, by decide⟩, 3)) = Sum.inl (⟨1, by decide⟩, 0) ∧
    (rationalTangle [3]).edge (Sum.inl (⟨0, by decide⟩, 2)) = Sum.inl (⟨1, by decide⟩, 1) ∧
    (rationalTangle [3]).edge (Sum.inl (⟨1, by decide⟩, 3)) = Sum.inl (⟨2, by decide⟩, 0) ∧
    (rationalTangle [3]).edge (Sum.inl (⟨1, by decide⟩, 2)) = Sum.inl (⟨2, by decide⟩, 1) ∧
    (rationalTangle [3]).edge (Sum.inr endNE) = Sum.inl (⟨2, by decide⟩, 3) ∧
    (rationalTangle [3]).edge (Sum.inr endSE) = Sum.inl (⟨2, by decide⟩, 2) := by decide

/-- The tangle `T(0, 3)` is a vertical band: the bottom ends are joined to the crossing `0`, the
top ends to the crossing `2`, and the top darts of each crossing to the bottom darts of the next
one. -/
theorem rationalTangle_zero_three :
    (rationalTangle [0, 3]).edge (Sum.inr endSW) = Sum.inl (⟨0, by decide⟩, 1) ∧
    (rationalTangle [0, 3]).edge (Sum.inr endSE) = Sum.inl (⟨0, by decide⟩, 2) ∧
    (rationalTangle [0, 3]).edge (Sum.inl (⟨0, by decide⟩, 0)) = Sum.inl (⟨1, by decide⟩, 1) ∧
    (rationalTangle [0, 3]).edge (Sum.inl (⟨0, by decide⟩, 3)) = Sum.inl (⟨1, by decide⟩, 2) ∧
    (rationalTangle [0, 3]).edge (Sum.inl (⟨1, by decide⟩, 0)) = Sum.inl (⟨2, by decide⟩, 1) ∧
    (rationalTangle [0, 3]).edge (Sum.inl (⟨1, by decide⟩, 3)) = Sum.inl (⟨2, by decide⟩, 2) ∧
    (rationalTangle [0, 3]).edge (Sum.inr endNW) = Sum.inl (⟨2, by decide⟩, 0) ∧
    (rationalTangle [0, 3]).edge (Sum.inr endNE) = Sum.inl (⟨2, by decide⟩, 3) := by decide

/-- In `T(2, 1)` the vertical band of `a₁ = 1` is added first and the horizontal band of
`a₂ = 2` afterwards, on its right: the left ends are joined to the crossing `0` of the inner
band and the right ends to the crossing `2`, the last one of the outer band. -/
theorem rationalTangle_two_one :
    (rationalTangle [2, 1]).edge (Sum.inr endNW) = Sum.inl (⟨0, by decide⟩, 0) ∧
    (rationalTangle [2, 1]).edge (Sum.inr endSW) = Sum.inl (⟨0, by decide⟩, 1) ∧
    (rationalTangle [2, 1]).edge (Sum.inr endNE) = Sum.inl (⟨2, by decide⟩, 3) ∧
    (rationalTangle [2, 1]).edge (Sum.inr endSE) = Sum.inl (⟨2, by decide⟩, 2) := by decide

/-- In `T(1, 2)` the horizontal band of `a₂ = 1` is the outer one: the bottom left end is joined
to the lower crossing `0` of the vertical band, the top left end to its upper crossing `1`, and
both right ends to the crossing `2`. -/
theorem rationalTangle_one_two :
    (rationalTangle [1, 2]).edge (Sum.inr endSW) = Sum.inl (⟨0, by decide⟩, 1) ∧
    (rationalTangle [1, 2]).edge (Sum.inr endNW) = Sum.inl (⟨1, by decide⟩, 0) ∧
    (rationalTangle [1, 2]).edge (Sum.inr endNE) = Sum.inl (⟨2, by decide⟩, 3) ∧
    (rationalTangle [1, 2]).edge (Sum.inr endSE) = Sum.inl (⟨2, by decide⟩, 2) := by decide

/-- The sign of an entry decides which strand is on top in its band: in `T(2, -3)` the three
crossings of the vertical band have the strand through the darts `0` and `2` on top, the two
crossings of the horizontal band the strand through the darts `1` and `3`. -/
theorem oddOver_rationalTangle_two_neg_three : ∀ c : Fin (rationalTangle [2, -3]).numCrossings,
    (rationalTangle [2, -3]).oddOver c = decide (3 ≤ c.val) := by decide

/-- A twist of a tangle whose two right ends are joined by an arc makes a curl: in `T(1, 0)`,
where the horizontal crossing is added to the tangle of two vertical arcs, the two left darts
of the crossing are joined to each other. -/
theorem rationalTangle_one_zero : ∀ c : Fin (rationalTangle [1, 0]).numCrossings,
    (rationalTangle [1, 0]).edge (Sum.inl (c, 0)) = Sum.inl (c, 1) ∧
    (rationalTangle [1, 0]).edge (Sum.inr endNW) = Sum.inr endSW ∧
    (rationalTangle [1, 0]).edge (Sum.inr endNE) = Sum.inl (c, 3) := by decide

/-- The continued fraction `[4, -2, -2, 3]` has the value `47/13`.  The diagram of its rational
tangle has eleven crossings: first a vertical band of three crossings whose overcrossings have
positive slope, then a horizontal band of two and a vertical band of two whose overcrossings have
negative slope, then a horizontal band of four whose overcrossings have positive slope. -/
theorem rationalTangle_four_bands : fraction [4, -2, -2, 3] = (47, 13) ∧
    (rationalTangle [4, -2, -2, 3]).numCrossings = 11 ∧
    ∀ c : Fin (rationalTangle [4, -2, -2, 3]).numCrossings,
      (rationalTangle [4, -2, -2, 3]).oddOver c = (decide (c.val < 3) || decide (7 ≤ c.val)) := by
  decide +kernel

/-- A crossing is added on the right of the two horizontal arcs with its darts `3` and `2` joined
to the ends NE and SE: these arcs are drawn in the strip.  With the darts `2` and `3` joined to
the ends NE and SE, the wrong way round, they are not: the four arcs at the crossing would leave
it in their clockwise order. -/
theorem isPlanar_crossing_right :
    TangleB.PD.IsPlanar (detach (detach (extendEdge zeroTangle.edge fun i => 3 - i)
      (Sum.inr endNE) (Sum.inl (Fin.last _, 3))) (Sum.inr endSE) (Sum.inl (Fin.last _, 2))) ∧
    ¬ TangleB.PD.IsPlanar (detach (detach (extendEdge zeroTangle.edge fun i => 3 - i)
      (Sum.inr endNE) (Sum.inl (Fin.last _, 2))) (Sum.inr endSE) (Sum.inl (Fin.last _, 3))) := by
  decide +kernel

/-! ### Colourings of the diagrams of rational tangles -/

section Colour

variable {α C : Type*} [DecidableEq α]

/-- A colouring that is constant on the pairs of a pairing, moved by the exchange that cuts the
pair `a`, `b` out, is constant on the pairs of the new pairing. -/
theorem colour_swap_detach {σ : α → α} {ψ : α → C} (h : ∀ x, ψ (σ x) = ψ x) (a b x : α) :
    ψ (Equiv.swap a (σ b) (detach σ a b x)) = ψ (Equiv.swap a (σ b) x) := by
  simp [detach, h]

/-- A colouring that is constant on the pairs of a pairing and gives `a` and `b` the same colour
is constant on the pairs of the pairing with the pair `a`, `b` cut out. -/
theorem colour_detach {σ : α → α} {ψ : α → C} (h : ∀ x, ψ (σ x) = ψ x) {a b : α}
    (hab : ψ a = ψ b) (x : α) : ψ (detach σ a b x) = ψ x := by
  have key : ∀ y, ψ (Equiv.swap a (σ b) y) = ψ y := by
    intro y
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h, hab]
    · rw [h2, h, hab]
    · rfl
  rw [← key (detach σ a b x), colour_swap_detach h, key]

end Colour

section Detach

variable {X : Type*} [DecidableEq X]

/-- Points that are related by a pairing `σ`, a relation `r` and the pair `a`, `b`, and that are
different from `a` and `b`, are related by the pairing with the pair `a`, `b` cut out and by
`r`. -/
theorem eqvGen_detach {σ : X → X} (h2 : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) {a b : X}
    (hab : a ≠ b) {r : X → X → Prop}
    (hr : ∀ x y, r x y → x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b) {x y : X}
    (h : Relation.EqvGen (fun x y => y = σ x ∨ r x y ∨ (x = a ∧ y = b)) x y)
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    Relation.EqvGen (fun x y => y = detach σ a b x ∨ r x y) x y := by
  classical
  set R' : X → X → Prop := fun x y => y = detach σ a b x ∨ r x y with hR'
  -- the class of a point after the cut; `a` and `b` take the classes of their old partners
  set π : X → Quot R' := fun x =>
    if x = a ∨ x = b then (if σ a = b then Quot.mk R' a else Quot.mk R' (σ x)) else Quot.mk R' x
    with hπ
  have hσ' : ∀ x, Quot.mk R' (detach σ a b x) = Quot.mk R' x :=
    fun x => (Quot.sound (r := R') (a := x) (b := detach σ a b x) (Or.inl rfl)).symm
  have hba : σ a = b → σ b = a := fun h => by rw [← h, h2]
  have hab' : σ b = a → σ a = b := fun h => by rw [← h, h2]
  have key : ∀ x y, (y = σ x ∨ r x y ∨ (x = a ∧ y = b)) → π x = π y := by
    rintro x y (rfl | hxy | ⟨rfl, rfl⟩)
    · by_cases hxa : x = a
      · subst hxa
        by_cases hs : σ x = b
        · simp [hπ, hs]
        · have h1 : σ x ≠ x := hne x
          simp [hπ, hs, h1]
      · by_cases hxb : x = b
        · subst hxb
          by_cases hs : σ a = x
          · simp [hπ, hs, hba hs]
          · have h1 : σ x ≠ a := fun h => hs (hab' h)
            have h3 : σ x ≠ x := hne x
            simp [hπ, hs, h1, h3, Ne.symm hab]
        · by_cases hsa : σ x = a
          · have hxs : x = σ a := by rw [← hsa, h2]
            have hs : σ a ≠ b := fun h => hxb (hxs.trans h)
            simp [hπ, hxa, hxb, hsa, ← hxs]
          · by_cases hsb : σ x = b
            · have hxs : x = σ b := by rw [← hsb, h2]
              have hs : σ a ≠ b := fun h => hxa (hxs.trans (hba h))
              simp [hπ, hxa, hxb, hsb, hs, ← hxs, Ne.symm hab]
            · have hd : detach σ a b x = σ x := detach_of_pair h2 rfl hxa hsa hxb hsb
              simp only [hπ, hxa, hxb, hsa, hsb, or_self, if_false]
              rw [← hd, hσ']
    · obtain ⟨h1, h2', h3, h4⟩ := hr x y hxy
      simp only [hπ, h1, h2', h3, h4, or_self, if_false]
      exact Quot.sound (Or.inr hxy)
    · by_cases hs : σ x = y
      · simp [hπ, hs]
      · simp only [hπ, true_or, or_true, if_true, hs, if_false]
        rw [← detach_partner h2 hne hab, hσ']
  have hall : ∀ x y, Relation.EqvGen (fun x y => y = σ x ∨ r x y ∨ (x = a ∧ y = b)) x y →
      π x = π y := by
    intro x y h
    induction h with
    | rel x y hxy => exact key x y hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have := hall x y h
  simp only [hπ, hx.1, hx.2, hy.1, hy.2, or_self, if_false] at this
  exact Quot.eq.1 this

end Detach

/-- Two points of a diagram with end points are joined when one is reached from the other along
arcs and across crossings. -/
def Joined {n : ℕ} {B : Type*} (e : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B) :
    (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B → Prop :=
  Relation.EqvGen fun x y => y = e x ∨ ∃ c i, x = Sum.inl (c, i) ∧ y = Sum.inl (c, i + 2)

section Joined

variable {n : ℕ} {B : Type*} {e : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B}

/-- The two ends of an arc are joined. -/
theorem joined_edge (x : (Fin n × ZMod 4) ⊕ B) : Joined e x (e x) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The two ends of a strand at a crossing are joined. -/
theorem joined_opp (c : Fin n) (i : ZMod 4) :
    Joined e (Sum.inl (c, i)) (Sum.inl (c, i + 2)) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨c, i, rfl, rfl⟩)

/-- A colouring that is constant along arcs and across crossings is constant on joined
points. -/
theorem Joined.colour_eq {C : Type*} {χ : (Fin n × ZMod 4) ⊕ B → C} (hedge : ∀ x, χ (e x) = χ x)
    (hopp : ∀ c i, χ (Sum.inl (c, i + 2)) = χ (Sum.inl (c, i))) {x y : (Fin n × ZMod 4) ⊕ B}
    (h : Joined e x y) : χ x = χ y := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨c, i, rfl, rfl⟩
    · exact (hedge x).symm
    · exact (hopp c i).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every point is joined to itself. -/
theorem Joined.refl (x : (Fin n × ZMod 4) ⊕ B) : Joined e x x :=
  Relation.EqvGen.refl x

/-- Being joined is symmetric. -/
theorem Joined.symm {x y : (Fin n × ZMod 4) ⊕ B} (h : Joined e x y) : Joined e y x :=
  Relation.EqvGen.symm _ _ h

/-- Being joined is transitive. -/
theorem Joined.trans {x y z : (Fin n × ZMod 4) ⊕ B} (h : Joined e x y) (h' : Joined e y z) :
    Joined e x z :=
  Relation.EqvGen.trans _ _ _ h h'

end Joined

section Swap

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The exchange of an end point and a dart fixes the other end points. -/
theorem swap_inr_inl_inr_of_ne {b e : B} (d : A) (h : e ≠ b) :
    Equiv.swap (Sum.inr b : A ⊕ B) (Sum.inl d) (Sum.inr e) = Sum.inr e :=
  Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp)

/-- The exchange of an end point and a dart fixes the other darts. -/
theorem swap_inr_inl_inl_of_ne {d d' : A} (b : B) (h : d' ≠ d) :
    Equiv.swap (Sum.inr b : A ⊕ B) (Sum.inl d) (Sum.inl d') = Sum.inl d' :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h])

end Swap

/-- A tangle diagram with four ends has a colouring of type `(P, Q)` when its darts can be
coloured by the two elements of `ZMod 2` so that the two ends of every arc and the two ends of
every strand at a crossing have the same colour, the ends NW, NE, SW, SE have the colours
`0`, `P`, `Q`, `P + Q`, and any two points of the same colour are joined. -/
def HasColouring (T : TangleB.PD 2 2) (P Q : ZMod 2) : Prop :=
  ∃ χ : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2,
    (∀ x, χ (T.edge x) = χ x) ∧ (∀ c i, χ (Sum.inl (c, i + 2)) = χ (Sum.inl (c, i))) ∧
    χ (Sum.inr endNW) = 0 ∧ χ (Sum.inr endNE) = P ∧ χ (Sum.inr endSW) = Q ∧
    χ (Sum.inr endSE) = P + Q ∧ ∀ x y, χ x = χ y → Joined T.edge x y

/-- The tangle diagram without crossings whose arcs join NW to SW and NE to SE has a colouring
of type `(1, 0)`. -/
theorem hasColouring_inftyTangle : HasColouring inftyTangle 1 0 := by
  have inj : ∀ k k' : Fin 2, ((k.val : ℕ) : ZMod 2) = ((k'.val : ℕ) : ZMod 2) → k = k' := by
    decide
  refine ⟨Sum.elim (fun _ => 0) (Sum.elim (fun k => (k.val : ZMod 2)) fun k => (k.val : ZMod 2)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨c, -⟩ | k | k)
    · exact c.elim0
    · rfl
    · rfl
  · intro c; exact c.elim0
  · rfl
  · rfl
  · rfl
  · rfl
  · rintro (⟨c, -⟩ | k | k) (⟨c', -⟩ | k' | k') hxy
    · exact c.elim0
    · exact c.elim0
    · exact c.elim0
    · exact c'.elim0
    · obtain rfl := inj k k' hxy
      exact Joined.refl _
    · obtain rfl := inj k k' hxy
      exact joined_edge (e := inftyTangle.edge) (Sum.inr (Sum.inl k))
    · exact c'.elim0
    · obtain rfl := inj k k' hxy
      exact (joined_edge (e := inftyTangle.edge) (Sum.inr (Sum.inl k))).symm
    · obtain rfl := inj k k' hxy
      exact Joined.refl _

/-- The tangle diagram without crossings whose arcs join NW to NE and SW to SE has a colouring
of type `(0, 1)`. -/
theorem hasColouring_zeroTangle : HasColouring zeroTangle 0 1 := by
  have rev : ∀ k k' : Fin 2, k = k' ∨ k' = Fin.rev k := by decide
  refine ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨c, -⟩ | k | k)
    · exact c.elim0
    · rfl
    · rfl
  · intro c; exact c.elim0
  · rfl
  · rfl
  · rfl
  · rfl
  · rintro (⟨c, -⟩ | k | k) (⟨c', -⟩ | k' | k') hxy
    · exact c.elim0
    · exact c.elim0
    · exact c.elim0
    · exact c'.elim0
    · rcases rev k k' with rfl | rfl
      · exact Joined.refl _
      · exact joined_edge (e := zeroTangle.edge) (Sum.inr (Sum.inl k))
    · exact absurd (show (1 : ZMod 2) = 0 from hxy) (by decide)
    · exact c'.elim0
    · exact absurd (show (0 : ZMod 2) = 1 from hxy) (by decide)
    · rcases rev k k' with rfl | rfl
      · exact Joined.refl _
      · exact joined_edge (e := zeroTangle.edge) (Sum.inr (Sum.inr k))

/-- The pairing of a tangle diagram with one crossing more pairs the darts of the new crossing
as `κ` says. -/
theorem extendEdge_last {n : ℕ} {B : Type*} (σ : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B)
    (κ : ZMod 4 → ZMod 4) (i : ZMod 4) :
    extendEdge σ κ (Sum.inl (Fin.last n, i)) = Sum.inl (Fin.last n, κ i) := by
  simp [extendEdge, splitLastCrossing, joinLastCrossing]

/-- A colouring of the darts of a tangle diagram with one crossing more, from a colouring of the
old darts and a colouring of the four darts of the new crossing. -/
def extendColour {n : ℕ} {B : Type*} (χ : (Fin n × ZMod 4) ⊕ B → ZMod 2) (f : ZMod 4 → ZMod 2)
    (x : (Fin (n + 1) × ZMod 4) ⊕ B) : ZMod 2 :=
  Sum.elim χ f (splitLastCrossing x)

/-- The extended colouring is constant on the pairs of the extended pairing when the two
colourings are constant on the pairs of the two pairings. -/
theorem extendColour_extendEdge {n : ℕ} {B : Type*}
    {σ : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B} {κ : ZMod 4 → ZMod 4}
    {χ : (Fin n × ZMod 4) ⊕ B → ZMod 2} {f : ZMod 4 → ZMod 2}
    (hχ : ∀ x, χ (σ x) = χ x) (hf : ∀ i, f (κ i) = f i) (x : (Fin (n + 1) × ZMod 4) ⊕ B) :
    extendColour χ f (extendEdge σ κ x) = extendColour χ f x := by
  unfold extendColour extendEdge
  rw [splitLastCrossing_joinLastCrossing]
  rcases splitLastCrossing x with y | i
  · simp [hχ]
  · simp [hf]

/-- The extended colouring at a dart of the new crossing. -/
theorem extendColour_last {n : ℕ} {B : Type*} (χ : (Fin n × ZMod 4) ⊕ B → ZMod 2)
    (f : ZMod 4 → ZMod 2) (i : ZMod 4) : extendColour χ f (Sum.inl (Fin.last n, i)) = f i := by
  simp [extendColour, splitLastCrossing]

/-- The extended colouring at an end point. -/
theorem extendColour_inr {n : ℕ} {B : Type*} (χ : (Fin n × ZMod 4) ⊕ B → ZMod 2)
    (f : ZMod 4 → ZMod 2) (b : B) : extendColour χ f (Sum.inr b) = χ (Sum.inr b) := by
  simp [extendColour, splitLastCrossing]

/-- The extended colouring at a dart of an old crossing. -/
theorem extendColour_of_lt {n : ℕ} {B : Type*} (χ : (Fin n × ZMod 4) ⊕ B → ZMod 2)
    (f : ZMod 4 → ZMod 2) {c : Fin (n + 1)} (h : c.val < n) (i : ZMod 4) :
    extendColour χ f (Sum.inl (c, i)) = χ (Sum.inl (⟨c.val, h⟩, i)) := by
  simp [extendColour, splitLastCrossing, h]

/-- The colouring of a tangle diagram with one crossing added: the colouring `extendColour χ f`
with the colours of the end `b₁` and the dart `j₁` of the new crossing exchanged, and the colours
of the end `b₂` and the dart `j₂` of the new crossing exchanged. -/
def twistColour {n : ℕ} (χ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2) (f : ZMod 4 → ZMod 2)
    (b₁ b₂ : Fin 2 ⊕ Fin 2) (j₁ j₂ : ZMod 4) (x : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    ZMod 2 :=
  extendColour χ f (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last n, j₁))
    (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last n, j₂)) x))

/-- The colouring `twistColour` is constant along the arcs of the diagram with one crossing
added. -/
theorem twistColour_edge (T : TangleB.PD 2 2) (κ : ZMod 4 → ZMod 4) (hκ : ∀ i, κ (κ i) = i)
    (b₁ b₂ : Fin 2 ⊕ Fin 2) (i₁ i₂ : ZMod 4) (h12 : i₂ ≠ i₁)
    (h12' : κ i₂ ≠ i₁) {χ : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2}
    (hχ : ∀ x, χ (T.edge x) = χ x) {f : ZMod 4 → ZMod 2} (hf : ∀ i, f (κ i) = f i)
    (x : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    twistColour χ f b₁ b₂ (κ i₁) (κ i₂)
        (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
          (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) x) =
      twistColour χ f b₁ b₂ (κ i₁) (κ i₂) x := by
  have h0 : ∀ x, extendColour χ f (extendEdge T.edge κ x) = extendColour χ f x :=
    extendColour_extendEdge hχ hf
  have e1 : detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁))
      (Sum.inl (Fin.last _, i₂)) = Sum.inl (Fin.last _, κ i₂) :=
    detach_of_pair (extendEdge_extendEdge T.edge_edge hκ) (extendEdge_last _ _ _) (by simp)
      (by simp) (by simp [h12]) (by simp [h12'])
  have h1 := colour_swap_detach h0 (Sum.inr b₁) (Sum.inl (Fin.last _, i₁))
  have h2 := colour_swap_detach
    (σ := detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
    (ψ := fun y => extendColour χ f (Equiv.swap (Sum.inr b₁)
      (extendEdge T.edge κ (Sum.inl (Fin.last _, i₁))) y)) h1
    (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) x
  rw [e1, extendEdge_last] at h2
  exact h2

section TwistColour

variable {n : ℕ} (χ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2) (f : ZMod 4 → ZMod 2)
  (b₁ b₂ : Fin 2 ⊕ Fin 2) (j₁ j₂ : ZMod 4)

/-- The colouring `twistColour` at a dart of an old crossing. -/
theorem twistColour_of_lt {c : Fin (n + 1)} (h : c.val < n) (i : ZMod 4) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inl (c, i)) = χ (Sum.inl (⟨c.val, h⟩, i)) := by
  have hc : c ≠ Fin.last n := fun hc => by simp [hc] at h
  have s : ∀ (b : Fin 2 ⊕ Fin 2) (j : ZMod 4), Equiv.swap (Sum.inr b) (Sum.inl (Fin.last n, j))
      (Sum.inl (c, i) : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) = Sum.inl (c, i) :=
    fun b j => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hc])
  unfold twistColour
  rw [s, s, extendColour_of_lt χ f h]

/-- The colouring `twistColour` at a dart of the new crossing other than `j₁` and `j₂`. -/
theorem twistColour_last {i : ZMod 4} (h1 : i ≠ j₁) (h2 : i ≠ j₂) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inl (Fin.last n, i)) = f i := by
  have s : ∀ (b : Fin 2 ⊕ Fin 2) (j : ZMod 4), i ≠ j →
      Equiv.swap (Sum.inr b) (Sum.inl (Fin.last n, j))
        (Sum.inl (Fin.last n, i) : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) =
        Sum.inl (Fin.last n, i) :=
    fun b j hj => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hj])
  unfold twistColour
  rw [s _ _ h2, s _ _ h1, extendColour_last]

/-- The colouring `twistColour` at the dart `j₂` of the new crossing. -/
theorem twistColour_last_right (hb : b₁ ≠ b₂) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inl (Fin.last n, j₂)) = χ (Sum.inr b₂) := by
  have s : Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last n, j₁))
      (Sum.inr b₂ : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) = Sum.inr b₂ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm hb]) (by simp)
  unfold twistColour
  rw [Equiv.swap_apply_right, s, extendColour_inr]

/-- The colouring `twistColour` at the dart `j₁` of the new crossing. -/
theorem twistColour_last_left (hj : j₁ ≠ j₂) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inl (Fin.last n, j₁)) = χ (Sum.inr b₁) := by
  have s : Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last n, j₂))
      (Sum.inl (Fin.last n, j₁) : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) =
      Sum.inl (Fin.last n, j₁) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hj])
  unfold twistColour
  rw [s, Equiv.swap_apply_right, extendColour_inr]

/-- The colouring `twistColour` at the end `b₂`. -/
theorem twistColour_inr_right (hj : j₁ ≠ j₂) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inr b₂) = f j₂ := by
  have s : Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last n, j₁))
      (Sum.inl (Fin.last n, j₂) : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) =
      Sum.inl (Fin.last n, j₂) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Ne.symm hj])
  unfold twistColour
  rw [Equiv.swap_apply_left, s, extendColour_last]

/-- The colouring `twistColour` at the end `b₁`. -/
theorem twistColour_inr_left (hb : b₁ ≠ b₂) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inr b₁) = f j₁ := by
  have s : Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last n, j₂))
      (Sum.inr b₁ : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) = Sum.inr b₁ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [hb]) (by simp)
  unfold twistColour
  rw [s, Equiv.swap_apply_left, extendColour_last]

/-- The colouring `twistColour` at an end other than `b₁` and `b₂`. -/
theorem twistColour_inr {e : Fin 2 ⊕ Fin 2} (h1 : e ≠ b₁) (h2 : e ≠ b₂) :
    twistColour χ f b₁ b₂ j₁ j₂ (Sum.inr e) = χ (Sum.inr e) := by
  have s : ∀ (b : Fin 2 ⊕ Fin 2) (j : ZMod 4), e ≠ b →
      Equiv.swap (Sum.inr b) (Sum.inl (Fin.last n, j))
        (Sum.inr e : (Fin (n + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) = Sum.inr e :=
    fun b j hb => Equiv.swap_apply_of_ne_of_ne (by simp [hb]) (by simp)
  unfold twistColour
  rw [s _ _ h2, s _ _ h1, extendColour_inr]

end TwistColour

/-- A colouring of the four darts of a crossing that agrees at `0`, `2` and at `1`, `3` is
constant on the two strands. -/
theorem colour_add_two (g : ZMod 4 → ZMod 2) (h02 : g 2 = g 0) (h13 : g 3 = g 1) (i : ZMod 4) :
    g (i + 2) = g i := by
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h4 i with rfl | rfl | rfl | rfl
  · exact h02
  · exact h13
  · exact h02.symm
  · exact h13.symm

/-- In a tangle diagram with one crossing added, points of the same colour are joined if this
holds in the old diagram: the new diagram is the old one with the two arcs that ended at `b₁`
and `b₂` prolonged across the new crossing. -/
theorem joined_addCrossing (T : TangleB.PD 2 2) (κ : ZMod 4 → ZMod 4) (hκ : ∀ i, κ (κ i) = i)
    (hκ' : ∀ i, κ i ≠ i) (b₁ b₂ : Fin 2 ⊕ Fin 2) (i₁ i₂ : ZMod 4) (hb : b₁ ≠ b₂)
    (h12 : i₂ ≠ i₁) (h12' : κ i₂ ≠ i₁) (ho1 : κ i₁ + 2 = i₂) (ho2 : κ i₂ + 2 = i₁)
    (hall : ∀ i : ZMod 4, i = κ i₁ ∨ i = κ i₂ ∨ i = i₁ ∨ i = i₂)
    {χ : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2}
    (hχ : ∀ x, χ (T.edge x) = χ x) {f : ZMod 4 → ZMod 2} (hf : ∀ i, f (κ i) = f i)
    (hopp' : ∀ c i, twistColour χ f b₁ b₂ (κ i₁) (κ i₂) (Sum.inl (c, i + 2)) =
      twistColour χ f b₁ b₂ (κ i₁) (κ i₂) (Sum.inl (c, i)))
    (hc : ∀ x y, χ x = χ y → Joined T.edge x y)
    (x y : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))
    (hxy : twistColour χ f b₁ b₂ (κ i₁) (κ i₂) x = twistColour χ f b₁ b₂ (κ i₁) (κ i₂) y) :
    Joined (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last _, i₂))) x y := by
  have hκ12 : κ i₁ ≠ κ i₂ := fun h => h12 (by rw [← hκ i₂, ← h, hκ])
  have hi1 : i₁ ≠ κ i₁ := fun h => hκ' i₁ h.symm
  have hi21 : i₂ ≠ κ i₁ := fun h => h12' (by rw [h, hκ])
  have hi2 : i₂ ≠ κ i₂ := fun h => hκ' i₂ h.symm
  have hi12 : i₁ ≠ κ i₂ := fun h => h12' h.symm
  have hl : ∀ {j j' : ZMod 4}, j ≠ j' →
      ((Fin.last T.numCrossings, j) : Fin (T.numCrossings + 1) × ZMod 4) ≠ (Fin.last _, j') :=
    fun h h' => h (Prod.mk.inj h').2
  -- the arcs of the new diagram
  have e0 : extendEdge T.edge κ (Sum.inl (Fin.last _, i₁)) = Sum.inl (Fin.last _, κ i₁) :=
    extendEdge_last _ _ _
  have e1 : detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁))
      (Sum.inl (Fin.last _, i₂)) = Sum.inl (Fin.last _, κ i₂) :=
    detach_of_pair (extendEdge_extendEdge T.edge_edge hκ) (extendEdge_last _ _ _) (by simp)
      (by simp) (by simp [h12]) (by simp [h12'])
  have F1 : ∀ z, detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) z =
      Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
        (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
          (extendEdge T.edge κ (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
            (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂)) z)))) := by
    intro z
    have h : detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
        (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) z =
        Equiv.swap (Sum.inr b₂) (detach (extendEdge T.edge κ) (Sum.inr b₁)
          (Sum.inl (Fin.last _, i₁)) (Sum.inl (Fin.last _, i₂)))
        (Equiv.swap (Sum.inr b₁) (extendEdge T.edge κ (Sum.inl (Fin.last _, i₁)))
          (extendEdge T.edge κ (Equiv.swap (Sum.inr b₁)
            (extendEdge T.edge κ (Sum.inl (Fin.last _, i₁)))
            (Equiv.swap (Sum.inr b₂) (detach (extendEdge T.edge κ) (Sum.inr b₁)
              (Sum.inl (Fin.last _, i₁)) (Sum.inl (Fin.last _, i₂))) z)))) := rfl
    rw [h, e1, e0]
  -- the old points among the new ones
  have F4 : ∀ x : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
        (Sum.inr b₂) (Sum.inl (Fin.last _, i₂))
        (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
          (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
            (joinLastCrossing (Sum.inl x)))) =
      Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
        (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
          (joinLastCrossing (Sum.inl (T.edge x)))) := by
    intro x
    rw [F1, Equiv.swap_apply_self, Equiv.swap_apply_self]
    unfold extendEdge
    rw [splitLastCrossing_joinLastCrossing]
    rfl
  have C : ∀ x : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      twistColour χ f b₁ b₂ (κ i₁) (κ i₂)
        (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
          (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
            (joinLastCrossing (Sum.inl x)))) = χ x := by
    intro x
    unfold twistColour extendColour
    rw [Equiv.swap_apply_self, Equiv.swap_apply_self, splitLastCrossing_joinLastCrossing]
    rfl
  have P1 : Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
      (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
        (joinLastCrossing (Sum.inl (Sum.inr b₁)) :
          (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))) =
      Sum.inl (Fin.last _, κ i₁) := by
    show Equiv.swap _ _ (Equiv.swap (Sum.inr b₁) _ (Sum.inr b₁)) = _
    rw [Equiv.swap_apply_left, swap_inr_inl_inl_of_ne _ (hl hκ12)]
  have P2 : Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
      (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
        (joinLastCrossing (Sum.inl (Sum.inr b₂)) :
          (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))) =
      Sum.inl (Fin.last _, κ i₂) := by
    show Equiv.swap _ _ (Equiv.swap (Sum.inr b₁) _ (Sum.inr b₂)) = _
    rw [swap_inr_inl_inr_of_ne _ (Ne.symm hb), Equiv.swap_apply_left]
  have P3 : ∀ e, e ≠ b₁ → e ≠ b₂ → Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
      (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
        (joinLastCrossing (Sum.inl (Sum.inr e)) :
          (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))) = Sum.inr e := by
    intro e he1 he2
    show Equiv.swap _ _ (Equiv.swap (Sum.inr b₁) _ (Sum.inr e)) = _
    rw [swap_inr_inl_inr_of_ne _ he1, swap_inr_inl_inr_of_ne _ he2]
  have P4 : ∀ (c : Fin T.numCrossings) (i : ZMod 4),
      Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
      (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
        (joinLastCrossing (Sum.inl (Sum.inl (c, i))) :
          (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))) =
      Sum.inl (c.castSucc, i) := by
    intro c i
    have hc : ∀ j : ZMod 4, ((c.castSucc, i) : Fin (T.numCrossings + 1) × ZMod 4) ≠
        (Fin.last _, j) := fun j h => (Fin.castSucc_lt_last c).ne (Prod.mk.inj h).1
    show Equiv.swap _ _ (Equiv.swap (Sum.inr b₁) _ (Sum.inl (c.castSucc, i))) = _
    rw [swap_inr_inl_inl_of_ne _ (hc _), swap_inr_inl_inl_of_ne _ (hc _)]
  -- joined old points stay joined
  have J : ∀ x y, Joined T.edge x y →
      Joined (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
        (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)))
        (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
          (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
            (joinLastCrossing (Sum.inl x))))
        (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
          (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
            (joinLastCrossing (Sum.inl y)))) := by
    intro x y h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨c, i, rfl, rfl⟩
      · rw [← F4]
        exact joined_edge _
      · rw [P4, P4]
        exact joined_opp _ _
    | refl x => exact Joined.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  -- the two ends that were moved, and the new crossing
  have E1 : detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) (Sum.inr b₁) = Sum.inl (Fin.last _, i₁) := by
    rw [F1, swap_inr_inl_inr_of_ne _ hb, Equiv.swap_apply_left, extendEdge_last, hκ,
      swap_inr_inl_inl_of_ne _ (hl hi1), swap_inr_inl_inl_of_ne _ (hl hi12)]
  have E2 : detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) (Sum.inr b₂) = Sum.inl (Fin.last _, i₂) := by
    rw [F1, Equiv.swap_apply_left, swap_inr_inl_inl_of_ne _ (hl (Ne.symm hκ12)),
      extendEdge_last, hκ, swap_inr_inl_inl_of_ne _ (hl hi21),
      swap_inr_inl_inl_of_ne _ (hl hi2)]
  have Q1 : Joined (detach (detach (extendEdge T.edge κ) (Sum.inr b₁)
      (Sum.inl (Fin.last _, i₁))) (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)))
      (Sum.inl (Fin.last _, κ i₁)) (Sum.inl (Fin.last _, i₂)) := by
    have := joined_opp (e := detach (detach (extendEdge T.edge κ) (Sum.inr b₁)
      (Sum.inl (Fin.last _, i₁))) (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)))
      (Fin.last T.numCrossings) (κ i₁)
    rwa [ho1] at this
  have Q2 : Joined (detach (detach (extendEdge T.edge κ) (Sum.inr b₁)
      (Sum.inl (Fin.last _, i₁))) (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)))
      (Sum.inl (Fin.last _, κ i₂)) (Sum.inl (Fin.last _, i₁)) := by
    have := joined_opp (e := detach (detach (extendEdge T.edge κ) (Sum.inr b₁)
      (Sum.inl (Fin.last _, i₁))) (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)))
      (Fin.last T.numCrossings) (κ i₂)
    rwa [ho2] at this
  -- every new point is joined to an old one
  have K : ∀ z : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
      ∃ x : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2),
        Joined (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
          (Sum.inr b₂) (Sum.inl (Fin.last _, i₂))) z
          (Equiv.swap (Sum.inr b₂) (Sum.inl (Fin.last _, κ i₂))
            (Equiv.swap (Sum.inr b₁) (Sum.inl (Fin.last _, κ i₁))
              (joinLastCrossing (Sum.inl x)))) := by
    rintro (⟨c, i⟩ | e)
    · by_cases hc : c.val < T.numCrossings
      · refine ⟨Sum.inl (⟨c.val, hc⟩, i), ?_⟩
        rw [P4]
        exact Joined.refl _
      · have hc' : c = Fin.last T.numCrossings :=
          Fin.ext (by have := c.isLt; simp only [Fin.val_last]; omega)
        subst hc'
        rcases hall i with rfl | rfl | rfl | rfl
        · exact ⟨Sum.inr b₁, by rw [P1]; exact Joined.refl _⟩
        · exact ⟨Sum.inr b₂, by rw [P2]; exact Joined.refl _⟩
        · exact ⟨Sum.inr b₂, by rw [P2]; exact Q2.symm⟩
        · exact ⟨Sum.inr b₁, by rw [P1]; exact Q1.symm⟩
    · by_cases he1 : e = b₁
      · subst he1
        refine ⟨Sum.inr b₂, ?_⟩
        rw [P2]
        have := joined_edge (e := detach (detach (extendEdge T.edge κ) (Sum.inr e)
          (Sum.inl (Fin.last _, i₁))) (Sum.inr b₂) (Sum.inl (Fin.last _, i₂))) (Sum.inr e)
        rw [E1] at this
        exact this.trans Q2.symm
      · by_cases he2 : e = b₂
        · subst he2
          refine ⟨Sum.inr b₁, ?_⟩
          rw [P1]
          have := joined_edge (e := detach (detach (extendEdge T.edge κ) (Sum.inr b₁)
            (Sum.inl (Fin.last _, i₁))) (Sum.inr e) (Sum.inl (Fin.last _, i₂))) (Sum.inr e)
          rw [E2] at this
          exact this.trans Q1.symm
        · exact ⟨Sum.inr e, by rw [P3 e he1 he2]; exact Joined.refl _⟩
  have hedge' : ∀ z, twistColour χ f b₁ b₂ (κ i₁) (κ i₂)
      (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
        (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)) z) = twistColour χ f b₁ b₂ (κ i₁) (κ i₂) z :=
    twistColour_edge T κ hκ b₁ b₂ i₁ i₂ h12 h12' hχ hf
  obtain ⟨x₀, hx₀⟩ := K x
  obtain ⟨y₀, hy₀⟩ := K y
  have cx := hx₀.colour_eq hedge' hopp'
  have cy := hy₀.colour_eq hedge' hopp'
  rw [C] at cx cy
  exact (hx₀.trans (J _ _ (hc _ _ (by rw [← cx, ← cy, hxy])))).trans hy₀.symm

/-- A colouring of a tangle diagram given by its data. -/
theorem hasColouring_mk {n : ℕ}
    {e : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    {he : ∀ d, e (e d) = d} {he' : ∀ d, e d ≠ d} {oo : Fin n → Bool} {l : ℕ}
    {hp : TangleB.PD.IsPlanar e} {P Q : ZMod 2}
    (χ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2) (h1 : ∀ x, χ (e x) = χ x)
    (h2 : ∀ c i, χ (Sum.inl (c, i + 2)) = χ (Sum.inl (c, i))) (h3 : χ (Sum.inr endNW) = 0)
    (h4 : χ (Sum.inr endNE) = P) (h5 : χ (Sum.inr endSW) = Q) (h6 : χ (Sum.inr endSE) = P + Q)
    (h7 : ∀ x y, χ x = χ y → Joined e x y) : HasColouring ⟨n, e, he, he', oo, l, hp⟩ P Q :=
  ⟨χ, h1, h2, h3, h4, h5, h6, h7⟩

/-- Twisting the two right ends once about each other turns a colouring of type `(P, Q)` into
a colouring of type `(P + Q, Q)`. -/
theorem HasColouring.hTwist {T : TangleB.PD 2 2} {P Q : ZMod 2} (h : HasColouring T P Q)
    (pos : Bool) : HasColouring (hTwist pos T) (P + Q) Q := by
  obtain ⟨χ, hedge, hopp, hNW, hNE, hSW, hSE, hc⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : ZMod 4 → ZMod 2, f = fun i => if i = 0 ∨ i = 3 then P + Q else P :=
    ⟨_, rfl⟩
  have hfκ : ∀ i : ZMod 4, f (3 - i) = f i := by
    have h4 : ∀ i : ZMod 4, ((3 - i = 0 ∨ 3 - i = 3) ↔ (i = 0 ∨ i = 3)) := by decide
    intro i
    simp only [hf, h4]
  have f0 : f 0 = P + Q := by rw [hf]; exact if_pos (by decide)
  have f1 : f 1 = P := by rw [hf]; exact if_neg (by decide)
  have f2 : f 2 = P := by rw [hf]; exact if_neg (by decide)
  have f3 : f 3 = P + Q := by rw [hf]; exact if_pos (by decide)
  have hopp' : ∀ (c : Fin (T.numCrossings + 1)) (i : ZMod 4),
      twistColour χ f endNE endSE 0 1 (Sum.inl (c, i + 2)) =
        twistColour χ f endNE endSE 0 1 (Sum.inl (c, i)) := by
    intro c i
    by_cases hc : c.val < T.numCrossings
    · rw [twistColour_of_lt _ _ _ _ _ _ hc, twistColour_of_lt _ _ _ _ _ _ hc]
      exact hopp _ _
    · have hc' : c = Fin.last T.numCrossings :=
        Fin.ext (by have := c.isLt; simp only [Fin.val_last]; omega)
      subst hc'
      refine colour_add_two (fun i => twistColour χ f endNE endSE 0 1
        (Sum.inl (Fin.last T.numCrossings, i))) ?_ ?_ i
      · show twistColour _ _ _ _ _ _ _ = twistColour _ _ _ _ _ _ _
        rw [twistColour_last _ _ _ _ _ _ (by decide) (by decide),
          twistColour_last_left _ _ _ _ _ _ (by decide), hNE, f2]
      · show twistColour _ _ _ _ _ _ _ = twistColour _ _ _ _ _ _ _
        rw [twistColour_last _ _ _ _ _ _ (by decide) (by decide),
          twistColour_last_right _ _ _ _ _ _ (by decide), hSE, f3]
  refine hasColouring_mk (n := T.numCrossings + 1) (twistColour χ f endNE endSE 0 1)
    ?_ hopp' ?_ ?_ ?_ ?_ ?_
  · exact twistColour_edge T (fun i => 3 - i) (by decide) endNE endSE 3 2
      (by decide) (by decide) hedge hfκ
  · rw [twistColour_inr _ _ _ _ _ _ (by decide) (by decide), hNW]
  · rw [twistColour_inr_left _ _ _ _ _ _ (by decide), f0]
  · rw [twistColour_inr _ _ _ _ _ _ (by decide) (by decide), hSW]
  · rw [twistColour_inr_right _ _ _ _ _ _ (by decide), f1, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  · exact joined_addCrossing T (fun i => 3 - i) (by decide) (by decide) endNE endSE 3 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hedge hfκ hopp' hc

/-- Twisting the two top ends once about each other turns a colouring of type `(P, Q)` into a
colouring of type `(P, P + Q)`. -/
theorem HasColouring.vTwist {T : TangleB.PD 2 2} {P Q : ZMod 2} (h : HasColouring T P Q)
    (pos : Bool) : HasColouring (vTwist pos T) P (P + Q) := by
  obtain ⟨χ, hedge, hopp, hNW, hNE, hSW, hSE, hc⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : ZMod 4 → ZMod 2, f = fun i => if i = 0 ∨ i = 1 then P else 0 :=
    ⟨_, rfl⟩
  have hfκ : ∀ i : ZMod 4, f (1 - i) = f i := by
    have h4 : ∀ i : ZMod 4, ((1 - i = 0 ∨ 1 - i = 1) ↔ (i = 0 ∨ i = 1)) := by decide
    intro i
    simp only [hf, h4]
  have f0 : f 0 = P := by rw [hf]; exact if_pos (by decide)
  have f1 : f 1 = P := by rw [hf]; exact if_pos (by decide)
  have f2 : f 2 = 0 := by rw [hf]; exact if_neg (by decide)
  have f3 : f 3 = 0 := by rw [hf]; exact if_neg (by decide)
  have hedge' := twistColour_edge T (fun i => 1 - i) (by decide) endNW endNE 0 3
      (by decide) (by decide) hedge hfκ
  have hopp' : ∀ (c : Fin (T.numCrossings + 1)) (i : ZMod 4),
      twistColour χ f endNW endNE 1 2 (Sum.inl (c, i + 2)) =
        twistColour χ f endNW endNE 1 2 (Sum.inl (c, i)) := by
    intro c i
    by_cases hc : c.val < T.numCrossings
    · rw [twistColour_of_lt _ _ _ _ _ _ hc, twistColour_of_lt _ _ _ _ _ _ hc]
      exact hopp _ _
    · have hc' : c = Fin.last T.numCrossings :=
        Fin.ext (by have := c.isLt; simp only [Fin.val_last]; omega)
      subst hc'
      refine colour_add_two (fun i => twistColour χ f endNW endNE 1 2
        (Sum.inl (Fin.last T.numCrossings, i))) ?_ ?_ i
      · show twistColour _ _ _ _ _ _ _ = twistColour _ _ _ _ _ _ _
        rw [twistColour_last_right _ _ _ _ _ _ (by decide),
          twistColour_last _ _ _ _ _ _ (by decide) (by decide), hNE, f0]
      · show twistColour _ _ _ _ _ _ _ = twistColour _ _ _ _ _ _ _
        rw [twistColour_last _ _ _ _ _ _ (by decide) (by decide),
          twistColour_last_left _ _ _ _ _ _ (by decide), hNW, f3]
  refine hasColouring_mk (n := T.numCrossings + 1)
    (fun x => twistColour χ f endNW endNE 1 2 x + P) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    exact congrArg (· + P) (hedge' x)
  · intro c i
    exact congrArg (· + P) (hopp' c i)
  · show twistColour _ _ _ _ _ _ _ + P = 0
    rw [twistColour_inr_left _ _ _ _ _ _ (by decide), f1, CharTwo.add_self_eq_zero]
  · show twistColour _ _ _ _ _ _ _ + P = P
    rw [twistColour_inr_right _ _ _ _ _ _ (by decide), f2, zero_add]
  · show twistColour _ _ _ _ _ _ _ + P = P + Q
    rw [twistColour_inr _ _ _ _ _ _ (by decide) (by decide), hSW, add_comm]
  · show twistColour _ _ _ _ _ _ _ + P = P + (P + Q)
    rw [twistColour_inr _ _ _ _ _ _ (by decide) (by decide), hSE, add_comm]
  · intro x y hxy
    exact joined_addCrossing T (fun i => 1 - i) (by decide) (by decide) endNW endNE 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hedge hfκ hopp' hc
      x y (add_right_cancel hxy)

/-- Twisting the two right ends `k` times adds `k Q` to `P`. -/
theorem HasColouring.iterate_hTwist {T : TangleB.PD 2 2} {P Q : ZMod 2} (h : HasColouring T P Q)
    (pos : Bool) (k : ℕ) : HasColouring ((Diagram.hTwist pos)^[k] T) (P + k * Q) Q := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.hTwist pos
    rwa [add_assoc, ← add_one_mul, ← Nat.cast_succ] at this

/-- Twisting the two top ends `k` times adds `k P` to `Q`. -/
theorem HasColouring.iterate_vTwist {T : TangleB.PD 2 2} {P Q : ZMod 2} (h : HasColouring T P Q)
    (pos : Bool) (k : ℕ) : HasColouring ((Diagram.vTwist pos)^[k] T) P (Q + k * P) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.vTwist pos
    rwa [add_comm P, add_assoc, ← add_one_mul, ← Nat.cast_succ] at this

/-- An integer and its absolute value have the same parity. -/
theorem natAbs_cast_zmod_two (a : ℤ) : ((a.natAbs : ℕ) : ZMod 2) = (a : ZMod 2) := by
  rcases Int.natAbs_eq a with h | h
  · conv_rhs => rw [h]
    simp
  · conv_rhs => rw [h]
    simp

/-- The diagram of a continued fraction has a colouring whose type is the value of the
continued fraction modulo `2`. -/
theorem hasColouring_rationalAux : ∀ (b : Bool) (l : List ℤ),
    HasColouring (rationalAux b l)
      (if b then ((fraction l).1 : ZMod 2) else ((fraction l).2 : ZMod 2))
      (if b then ((fraction l).2 : ZMod 2) else ((fraction l).1 : ZMod 2))
  | true, [] => by simpa [rationalAux, fraction] using hasColouring_inftyTangle
  | false, [] => by simpa [rationalAux, fraction] using hasColouring_zeroTangle
  | true, a :: l => by
    have h := (hasColouring_rationalAux false l).iterate_hTwist (decide (0 < a)) a.natAbs
    simp only [Bool.false_eq_true, if_false, natAbs_cast_zmod_two] at h
    simp only [if_true, rationalAux, fraction, Int.cast_add, Int.cast_mul]
    rwa [add_comm] at h
  | false, a :: l => by
    have h := (hasColouring_rationalAux true l).iterate_vTwist (decide (0 < a)) a.natAbs
    simp only [if_true, natAbs_cast_zmod_two] at h
    simp only [Bool.false_eq_true, if_false, rationalAux, fraction, Int.cast_add, Int.cast_mul]
    rwa [add_comm] at h

/-- The rational tangle diagram of a continued fraction with value `p/q` has a colouring of
type `(p, q)` modulo `2`. -/
theorem hasColouring_rationalTangle (a : List ℤ) :
    HasColouring (rationalTangle a) ((fraction a).1 : ZMod 2) ((fraction a).2 : ZMod 2) := by
  have h := hasColouring_rationalAux true a
  simp only [if_true] at h
  exact h

/-- **The colouring of a rational tangle diagram.**  The darts of the diagram of the rational
tangle of a continued fraction with value `p/q` can be coloured by the integers modulo `2` so
that the two ends of every arc and the two ends of every strand at a crossing have the same
colour, and the ends NW, NE, SW, SE have the colours `0`, `p`, `q`, `p + q`. -/
theorem exists_colouring_rationalTangle (a : List ℤ) :
    ∃ χ : (Fin (rationalTangle a).numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → ZMod 2,
      (∀ x, χ ((rationalTangle a).edge x) = χ x) ∧
      (∀ c i, χ (Sum.inl (c, i + 2)) = χ (Sum.inl (c, i))) ∧
      χ (Sum.inr endNW) = 0 ∧ χ (Sum.inr endNE) = ((fraction a).1 : ZMod 2) ∧
      χ (Sum.inr endSW) = ((fraction a).2 : ZMod 2) ∧
      χ (Sum.inr endSE) = ((fraction a).1 : ZMod 2) + ((fraction a).2 : ZMod 2) := by
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, -⟩ := hasColouring_rationalTangle a
  exact ⟨χ, h1, h2, h3, h4, h5, h6⟩

end Diagram
