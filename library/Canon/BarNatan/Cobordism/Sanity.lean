import Canon.BarNatan.Cobordism
import Canon.Lemmas.BarNatan.Degree
import Canon.Lemmas.BarNatan.LoopIso
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card

/-!
# Tests for smoothings and cobordisms

The two smoothings of a crossing and the saddle between them, disks, tubes and pairs of pants
between collections of loops; the matchings with four and with six boundary points, counted by
the Catalan numbers; weights and genera of composites (sphere, torus, the surface made of two
saddles, a punctured torus made of two disks with six boundary points); the unit laws and the
associativity of the composition, and the additivity of the Euler characteristic.
-/

namespace BarNatan

namespace CobordismSanity

/-- The smoothing without boundary points made of `n` loops. -/
def loops (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- A smoothing of a crossing: the arcs join the boundary points `0, 1` and `2, 3`. -/
def sideways : Smoothing 4 := ⟨![1, 0, 3, 2], by decide, by decide, by decide, Fin 0⟩

/-- The other smoothing of a crossing: the arcs join the boundary points `0, 3` and `1, 2`. -/
def upright : Smoothing 4 := ⟨![3, 2, 1, 0], by decide, by decide, by decide, Fin 0⟩

/-- The smoothing `sideways` together with one loop. -/
def sidewaysLoop : Smoothing 4 := ⟨![1, 0, 3, 2], by decide, by decide, by decide, Fin 1⟩

/-- The three smoothings with six boundary points used for the punctured torus. -/
def hex (p : Fin 6 → Fin 6) (h₁ : ∀ i, p (p i) = i) (h₂ : ∀ i, p i ≠ i)
    (h₃ : IsCrossingless p) : Smoothing 6 :=
  ⟨p, h₁, h₂, h₃, Fin 0⟩

/-- The `i`-th loop of the bottom smoothing `loops m`, as a port. -/
def bot {m n : ℕ} (i : Fin m) : Port (loops m) (loops n) := Sum.inr (Sum.inl i)

/-- The `i`-th loop of the top smoothing `loops n`, as a port. -/
def top {m n : ℕ} (i : Fin n) : Port (loops m) (loops n) := Sum.inr (Sum.inr i)

/-- The connected genus-`0` cobordism between two smoothings. -/
def whole {k : ℕ} (O O' : Smoothing k) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The saddle between the two smoothings of a crossing. -/
def saddle : Cobordism sideways upright := whole sideways upright

/-- The saddle read backwards. -/
def saddleBack : Cobordism upright sideways := whole upright sideways

/-- The disk bounded by a loop, as a cobordism to the empty smoothing. -/
def cap : Cobordism (loops 1) (loops 0) := whole (loops 1) (loops 0)

/-- The disk bounded by a loop, as a cobordism from the empty smoothing. -/
def cup : Cobordism (loops 0) (loops 1) := whole (loops 0) (loops 1)

/-- The surface of genus one with a circle at the bottom and a circle at the top. -/
def handle : Cobordism (loops 1) (loops 1) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => 1
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The weight of the component of the cobordism `C` through the port `x`: the Euler
characteristic of the component minus half the number of its boundary points. -/
def weight {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') (x : Port O O') : ℤ :=
  partWeight O O' (C.genus x) (C.cls x)

/-- The Euler characteristic of a cobordism minus half the number of its boundary points: the
sum of the weights of its components with boundary, and `2 - 2 * g` for each closed component of
genus `g`. -/
def degree {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') : ℤ :=
  ∑ K ∈ Finset.univ.image C.cls, partWeight O O' (K.sup C.genus) K +
    (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum

/-! ### Smoothings -/

/-- The arcs of the smoothing `sideways` do not cross, nor do the arcs from `0` to `3` and from
`1` to `2`; the arcs from `0` to `2` and from `1` to `3` cross. -/
theorem isCrossingless_four : IsCrossingless sideways.pair ∧ IsCrossingless ![3, 2, 1, 0] ∧
    ¬ IsCrossingless ![2, 3, 0, 1] := by decide

/-- Nested arcs, arcs side by side and a mix of both are smoothings with six boundary points;
three arcs that cross each other are not, nor are two crossing arcs beside a third arc. -/
theorem exists_pair_six : (∃ O : Smoothing 6, O.pair = ![5, 4, 3, 2, 1, 0]) ∧
    (∃ O : Smoothing 6, O.pair = ![1, 0, 3, 2, 5, 4]) ∧
    (∃ O : Smoothing 6, O.pair = ![5, 2, 1, 4, 3, 0]) ∧
    (¬ ∃ O : Smoothing 6, O.pair = ![3, 4, 5, 0, 1, 2]) ∧
    ¬ ∃ O : Smoothing 6, O.pair = ![1, 0, 4, 5, 2, 3] :=
  ⟨⟨hex _ (by decide) (by decide) (by decide), rfl⟩,
    ⟨hex _ (by decide) (by decide) (by decide), rfl⟩,
    ⟨hex _ (by decide) (by decide) (by decide), rfl⟩,
    fun ⟨O, h⟩ => absurd (h ▸ O.noncrossing) (by decide),
    fun ⟨O, h⟩ => absurd (h ▸ O.noncrossing) (by decide)⟩

/-- The arcs of a smoothing pair the boundary points. -/
theorem pair_involutive {k : ℕ} (O : Smoothing k) : Function.Involutive O.pair :=
  O.pair_pair

/-- With four boundary points there are exactly two ways of joining them by arcs without
crossing: the two smoothings of a crossing. -/
theorem pair_eq_of_four (O : Smoothing 4) : O.pair = ![1, 0, 3, 2] ∨ O.pair = ![3, 2, 1, 0] := by
  have key : ∀ a b c d : Fin 4, (∀ i, ![a, b, c, d] (![a, b, c, d] i) = i) →
      (∀ i, ![a, b, c, d] i ≠ i) →
      (∀ i j, i < j → j < ![a, b, c, d] i → ![a, b, c, d] j < ![a, b, c, d] i) →
      ![a, b, c, d] = ![1, 0, 3, 2] ∨ ![a, b, c, d] = ![3, 2, 1, 0] := by
    decide
  have h : O.pair = ![O.pair 0, O.pair 1, O.pair 2, O.pair 3] := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  rw [h]
  refine key _ _ _ _ ?_ ?_ ?_
  · rw [← h]
    exact O.pair_pair
  · rw [← h]
    exact O.pair_ne
  · rw [← h]
    exact O.noncrossing

/-- No smoothing joins the boundary points `0` and `2` of four: the arc would cross the arc at
the point `1`. -/
theorem pair_zero_ne_two (O : Smoothing 4) : O.pair 0 ≠ 2 := by
  rcases pair_eq_of_four O with h | h <;> rw [h] <;> decide

set_option synthInstance.maxSize 100000 in
/-- With six boundary points there are exactly five ways of joining them by arcs without
crossing. -/
theorem pair_of_six (O : Smoothing 6) :
    O.pair = ![1, 0, 3, 2, 5, 4] ∨ O.pair = ![1, 0, 5, 4, 3, 2] ∨ O.pair = ![3, 2, 1, 0, 5, 4] ∨
    O.pair = ![5, 2, 1, 4, 3, 0] ∨ O.pair = ![5, 4, 3, 2, 1, 0] := by
  have key : ∀ a : Fin 6, a ≠ 0 → ∀ b : Fin 6, b ≠ 1 → (a = 1 ↔ b = 0) →
      ∀ c : Fin 6, c ≠ 2 → (a = 2 ↔ c = 0) → (b = 2 ↔ c = 1) →
      ∀ d : Fin 6, d ≠ 3 → (a = 3 ↔ d = 0) → (b = 3 ↔ d = 1) → (c = 3 ↔ d = 2) →
      ∀ e : Fin 6, e ≠ 4 → (a = 4 ↔ e = 0) → (b = 4 ↔ e = 1) → (c = 4 ↔ e = 2) →
      (d = 4 ↔ e = 3) → ∀ f : Fin 6, f ≠ 5 →
      (∀ i, ![a, b, c, d, e, f] (![a, b, c, d, e, f] i) = i) →
      IsCrossingless ![a, b, c, d, e, f] →
      ![a, b, c, d, e, f] = ![1, 0, 3, 2, 5, 4] ∨ ![a, b, c, d, e, f] = ![1, 0, 5, 4, 3, 2] ∨
      ![a, b, c, d, e, f] = ![3, 2, 1, 0, 5, 4] ∨ ![a, b, c, d, e, f] = ![5, 2, 1, 4, 3, 0] ∨
      ![a, b, c, d, e, f] = ![5, 4, 3, 2, 1, 0] := by
    decide
  have h : O.pair = ![O.pair 0, O.pair 1, O.pair 2, O.pair 3, O.pair 4, O.pair 5] := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
  have sw : ∀ i j, O.pair i = j ↔ O.pair j = i := fun i j =>
    ⟨fun h => h ▸ O.pair_pair i, fun h => h ▸ O.pair_pair j⟩
  rw [h]
  refine key _ (O.pair_ne 0) _ (O.pair_ne 1) (sw 0 1) _ (O.pair_ne 2) (sw 0 2) (sw 1 2)
    _ (O.pair_ne 3) (sw 0 3) (sw 1 3) (sw 2 3) _ (O.pair_ne 4) (sw 0 4) (sw 1 4) (sw 2 4)
    (sw 3 4) _ (O.pair_ne 5) ?_ ?_
  · rw [← h]
    exact O.pair_pair
  · rw [← h]
    exact O.noncrossing

/-- The number of ways of joining four, respectively six, boundary points by arcs without
crossing is the Catalan number `2`, respectively `5`. -/
theorem ncard_range_pair : (Set.range fun O : Smoothing 4 => O.pair).ncard = 2 ∧
    (Set.range fun O : Smoothing 6 => O.pair).ncard = 5 := by
  have h4 : (Set.range fun O : Smoothing 4 => O.pair) =
      (({![1, 0, 3, 2], ![3, 2, 1, 0]} : Finset (Fin 4 → Fin 4)) : Set (Fin 4 → Fin 4)) := by
    ext p
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨O, rfl⟩
      exact pair_eq_of_four O
    · rintro (rfl | rfl)
      · exact ⟨sideways, rfl⟩
      · exact ⟨upright, rfl⟩
  have h6 : (Set.range fun O : Smoothing 6 => O.pair) =
      (({![1, 0, 3, 2, 5, 4], ![1, 0, 5, 4, 3, 2], ![3, 2, 1, 0, 5, 4], ![5, 2, 1, 4, 3, 0],
        ![5, 4, 3, 2, 1, 0]} : Finset (Fin 6 → Fin 6)) : Set (Fin 6 → Fin 6)) := by
    ext p
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨O, rfl⟩
      exact pair_of_six O
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨hex _ (by decide) (by decide) (by decide), rfl⟩
      · exact ⟨hex _ (by decide) (by decide) (by decide), rfl⟩
      · exact ⟨hex _ (by decide) (by decide) (by decide), rfl⟩
      · exact ⟨hex _ (by decide) (by decide) (by decide), rfl⟩
      · exact ⟨hex _ (by decide) (by decide) (by decide), rfl⟩
  rw [h4, h6, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨by decide, by decide⟩

/-- The arcs of two smoothings with the same boundary points close up to circles: one circle
for the two smoothings of a crossing, two circles for a smoothing of a crossing and itself, and
one more for a loop. -/
theorem circleCount_crossing : circleCount sideways upright Finset.univ = 1 ∧
    circleCount sideways sideways Finset.univ = 2 ∧
    circleCount sidewaysLoop sideways Finset.univ = 3 := by decide

/-- A boundary point is not joined to itself. -/
theorem pair_ne_self {k : ℕ} (O : Smoothing k) (i : Fin k) : O.pair i ≠ i :=
  O.pair_ne i

/-- The number of boundary points of a smoothing is even. -/
theorem even_boundary {k : ℕ} (O : Smoothing k) : Even k := by
  have hcard : (Finset.univ.filter fun i => i < O.pair i).card =
      (Finset.univ.filter fun i => O.pair i < i).card := by
    refine Finset.card_bij (fun i _ => O.pair i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [O.pair_pair]
    · intro i _ j _ hij
      rw [← O.pair_pair i, hij, O.pair_pair]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨O.pair j, ?_, O.pair_pair j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [O.pair_pair]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i => i < O.pair i)
  have hneg : (Finset.univ.filter fun i => ¬ i < O.pair i) =
      Finset.univ.filter fun i => O.pair i < i := by
    refine Finset.filter_congr fun i _ => ?_
    have := O.pair_ne i
    omega
  rw [hneg, ← hcard, Finset.card_univ, Fintype.card_fin] at hsplit
  exact ⟨_, hsplit.symm⟩

/-! ### Cobordisms -/

/-- The vertical lines over a boundary point and over the point reached from it along an arc of
the bottom smoothing and then along an arc of the top smoothing lie on one component. -/
theorem rel_turn {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') (i : Fin k) :
    Sum.inl (O'.pair (O.pair i)) ∈ C.cls (Sum.inl i) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, C.rel.trans (C.rel_pair i) (C.rel_pair' (O.pair i))⟩

/-- Every cobordism between the two smoothings of a crossing is connected: the arcs of the two
smoothings join the four vertical lines. -/
theorem cls_of_crossing (C : Cobordism sideways upright) (x : Port sideways upright) :
    C.cls x = Finset.univ := by
  have h01 : C.rel.r (Sum.inl 0) (Sum.inl 1) := C.rel_pair 0
  have h03 : C.rel.r (Sum.inl 0) (Sum.inl 3) := C.rel_pair' 0
  have h32 : C.rel.r (Sum.inl 3) (Sum.inl 2) := C.rel_pair 3
  have h0 : ∀ y : Port sideways upright, C.rel.r (Sum.inl 0) y := fun y =>
    match y with
    | Sum.inl ⟨0, _⟩ => C.rel.refl _
    | Sum.inl ⟨1, _⟩ => h01
    | Sum.inl ⟨2, _⟩ => C.rel.trans h03 h32
    | Sum.inl ⟨3, _⟩ => h03
    | Sum.inr (Sum.inl l) => l.elim0
    | Sum.inr (Sum.inr l) => l.elim0
  exact Finset.filter_true_of_mem fun y _ => C.rel.trans (C.rel.symm (h0 x)) (h0 y)

/-- The genus is the same at two ports of one component. -/
theorem genus_of_crossing (C : Cobordism sideways upright) (i j : Fin 4) :
    C.genus (Sum.inl i) = C.genus (Sum.inl j) := by
  refine C.genus_congr _ _ ?_
  have h : (Sum.inl j : Port sideways upright) ∈ C.cls (Sum.inl i) := by
    rw [cls_of_crossing]
    exact Finset.mem_univ _
  exact (Finset.mem_filter.1 h).2

/-- A cobordism between the two smoothings of a crossing is determined by the genus of its
component with boundary and by its closed components. -/
theorem eq_of_crossing (C D : Cobordism sideways upright)
    (hg : C.genus (Sum.inl 0) = D.genus (Sum.inl 0)) (hc : C.closed = D.closed) : C = D := by
  have hall : ∀ (E : Cobordism sideways upright) (x y : Port sideways upright), E.rel.r x y := by
    intro E x y
    have h : y ∈ E.cls x := by
      rw [cls_of_crossing]
      exact Finset.mem_univ _
    exact (Finset.mem_filter.1 h).2
  refine Cobordism.ext' (fun x y => ⟨fun _ => hall D x y, fun _ => hall C x y⟩) (fun x => ?_) hc
  rw [C.genus_congr x (Sum.inl 0) (hall C _ _), D.genus_congr x (Sum.inl 0) (hall D _ _), hg]

/-- A cobordism without boundary is determined by the genera of its components. -/
theorem eq_of_closed (C D : Cobordism (loops 0) (loops 0)) (h : C.closed = D.closed) : C = D :=
  Cobordism.ext' (fun x => (Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0)
    (fun l => l.elim0)) x : ∀ y, C.rel.r x y ↔ D.rel.r x y))
    (fun x => Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0) (fun l => l.elim0)) x) h

/-- Smoothings with the same arcs and equally many loops are isomorphic: there are cobordisms
between them, in both directions, whose composites are the product cobordisms.  The names and
the positions of the loops of a smoothing play no role. -/
theorem exists_comp_eq_id {k : ℕ} {O O' : Smoothing k} (h : O.pair = O'.pair)
    (e : O.Loop ≃ O'.Loop) : ∃ (C : Cobordism O O') (D : Cobordism O' O),
      C.comp D = Cobordism.id O ∧ D.comp C = Cobordism.id O' :=
  ⟨Cobordism.ofIso ⟨fun q => congrFun h q, e⟩,
    Cobordism.ofIso (Smoothing.Iso.symm ⟨fun q => congrFun h q, e⟩),
    Cobordism.ofIso_comp_ofIso_symm _, Cobordism.ofIso_symm_comp_ofIso _⟩

/-- The weight of a saddle is `-1`. -/
theorem weight_saddle : weight saddle (Sum.inl 0) = -1 := by decide

/-- The weight of a disk bounded by a loop is `1`, at the bottom or at the top. -/
theorem weight_cap_cup :
    weight cap (bot 0) = 1 ∧ weight cup (top 0) = 1 := by decide

/-- The weight of a pair of pants is `-1` and the weight of a tube is `0`. -/
theorem weight_pants_tube : weight (whole (loops 2) (loops 1)) (top 0) = -1 ∧
    weight (whole (loops 2) (loops 0)) (bot 0) = 0 := by decide

/-! ### The identity cobordism -/

/-- The components of the product cobordism: a curtain over each arc and a cylinder over each
loop, all distinct. -/
theorem id_cls : (Cobordism.id sidewaysLoop).cls (Sum.inl 0) = {Sum.inl 0, Sum.inl 1} ∧
    (Cobordism.id sidewaysLoop).cls (Sum.inl 2) = {Sum.inl 2, Sum.inl 3} ∧
    (Cobordism.id sidewaysLoop).cls (Sum.inr (Sum.inl (0 : Fin 1))) =
      {Sum.inr (Sum.inl (0 : Fin 1)), Sum.inr (Sum.inr (0 : Fin 1))} ∧
    (Cobordism.id (loops 2)).cls (bot 1) = {bot 1, top 1} := by decide

/-- The component of a product cobordism through a vertical line is the curtain over the arc at
that boundary point: it meets the two vertical lines at the ends of the arc and nothing else. -/
theorem id_cls_inl {k : ℕ} (O : Smoothing k) (i : Fin k) :
    (Cobordism.id O).cls (Sum.inl i) = {Sum.inl i, Sum.inl (O.pair i)} := by
  ext x
  simp only [Cobordism.cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  change Cobordism.idLabel O (Sum.inl i) = Cobordism.idLabel O x ↔ _
  rcases x with j | l | l
  · simp only [Cobordism.idLabel, Sum.inl.injEq]
    have hi := O.pair_pair i
    have hj := O.pair_pair j
    constructor
    · intro h
      rcases le_total i (O.pair i) with h1 | h1 <;> rcases le_total j (O.pair j) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2] at h
        exact Or.inl h.symm
      · rw [min_eq_left h1, min_eq_right h2] at h
        exact Or.inr (by rw [h, hj])
      · rw [min_eq_right h1, min_eq_left h2] at h
        exact Or.inr h.symm
      · rw [min_eq_right h1, min_eq_right h2] at h
        exact Or.inl (by rw [← hi, h, hj])
    · rintro (rfl | rfl)
      · rfl
      · rw [hi, min_comm]
  · simp [Cobordism.idLabel]
  · simp [Cobordism.idLabel]

/-- The component of a product cobordism through a loop is the cylinder over the loop: it meets
the loop at the bottom, the same loop at the top, and nothing else. -/
theorem id_cls_loop {k : ℕ} (O : Smoothing k) (l : O.Loop) :
    (Cobordism.id O).cls (Sum.inr (Sum.inl l)) = {Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} := by
  ext x
  simp only [Cobordism.cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  change Cobordism.idLabel O (Sum.inr (Sum.inl l)) = Cobordism.idLabel O x ↔ _
  rcases x with j | m | m
  · simp [Cobordism.idLabel]
  · simp only [Cobordism.idLabel, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
    exact eq_comm
  · simp only [Cobordism.idLabel, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
    exact eq_comm

/-- Curtains and cylinders have genus `0` and weight `0`, and there is no closed component. -/
theorem id_weight : (∀ x, (Cobordism.id sidewaysLoop).genus x = 0) ∧
    (∀ x, weight (Cobordism.id sidewaysLoop) x = 0) ∧
    (Cobordism.id sidewaysLoop).closed = 0 := by decide

/-- The product cobordism of any smoothing `O`: the two ends of an arc of `O` lie on one
component, every component has genus `0`, and there are no closed components. -/
theorem id_cylinder {k : ℕ} (O : Smoothing k) :
    (∀ i, (Cobordism.id O).rel.r (Sum.inl i) (Sum.inl (O.pair i))) ∧
      (∀ x, (Cobordism.id O).genus x = 0) ∧ (Cobordism.id O).closed = 0 :=
  ⟨(Cobordism.id O).rel_pair, fun _ => rfl, rfl⟩

/-- The product cobordism is a unit for the saddle, on both sides. -/
theorem id_comp_saddle : (Cobordism.id sideways).comp saddle = saddle ∧
    saddle.comp (Cobordism.id upright) = saddle := by decide

/-- The cylinder over a loop is a unit for the two disks bounded by the loop. -/
theorem id_comp_cap : (Cobordism.id (loops 1)).comp cap = cap ∧
    cup.comp (Cobordism.id (loops 1)) = cup := by decide

/-- The product cobordism is a left unit for the composition. -/
theorem id_comp {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    (Cobordism.id O).comp C = C :=
  Cobordism.id_comp C

/-- The product cobordism is a right unit for the composition. -/
theorem comp_id {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    C.comp (Cobordism.id O') = C :=
  Cobordism.comp_id C

/-- A product cobordism has degree `0`. -/
theorem degree_id {k : ℕ} (O : Smoothing k) : degree (Cobordism.id O) = 0 :=
  Cobordism.degree_id O

/-! ### A saddle beside other arcs and loops -/

/-- The smoothing with the loops of `O` whose arcs join every point `i` to `p i`. -/
def rejoin {k : ℕ} (O : Smoothing k) (p : Fin k → Fin k) (h₁ : ∀ i, p (p i) = i)
    (h₂ : ∀ i, p i ≠ i) (h₃ : IsCrossingless p) : Smoothing k :=
  ⟨p, h₁, h₂, h₃, O.Loop⟩

/-- Two ports lie on the same component of the product cobordism, one of them a boundary point. -/
theorem idLabel_inl_iff {k : ℕ} (O : Smoothing k) (x : Port O O) (i : Fin k) :
    Cobordism.idLabel O x = Cobordism.idLabel O (Sum.inl i) ↔
      x = Sum.inl i ∨ x = Sum.inl (O.pair i) := by
  have h := congrArg (x ∈ ·) (id_cls_inl O i)
  simp only [Cobordism.cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at h
  rw [← h]
  exact eq_comm

/-- A port on the component of the port `x`, for the surface made of the product `O × I` by
joining the curtains over the arcs at the boundary points `a` and `b`. -/
def saddleLabel {k : ℕ} (O : Smoothing k) (a b : Fin k) (x : Port O O) : Port O O :=
  if Cobordism.idLabel O x = Cobordism.idLabel O (Sum.inl b) then
    Cobordism.idLabel O (Sum.inl a) else Cobordism.idLabel O x

/-- The components of that surface: those of `O × I`, with two of them joined. -/
theorem saddleLabel_eq_iff {k : ℕ} (O : Smoothing k) (a b : Fin k) (x y : Port O O) :
    saddleLabel O a b x = saddleLabel O a b y ↔
      Cobordism.idLabel O x = Cobordism.idLabel O y ∨
      ((x = Sum.inl a ∨ x = Sum.inl (O.pair a)) ∨ x = Sum.inl b ∨ x = Sum.inl (O.pair b)) ∧
        ((y = Sum.inl a ∨ y = Sum.inl (O.pair a)) ∨ y = Sum.inl b ∨ y = Sum.inl (O.pair b)) := by
  simp only [← idLabel_inl_iff, saddleLabel]
  generalize Cobordism.idLabel O x = X
  generalize Cobordism.idLabel O y = Y
  generalize Cobordism.idLabel O (Sum.inl a) = A
  generalize Cobordism.idLabel O (Sum.inl b) = B
  by_cases hX : X = B <;> by_cases hY : Y = B <;> simp only [hX, hY, if_true, if_false] <;> grind

/-- The saddle that joins the arcs of `O` at the boundary points `a` and `b`, beside curtains
over the other arcs and cylinders over the loops.  At the top it ends in the smoothing with the
arcs `p`, which join `a` to `b`, the other ends of the two arcs to each other, and every other
point as in `O`. -/
def saddleAt {k : ℕ} (O : Smoothing k) (p : Fin k → Fin k) (h₁ : ∀ i, p (p i) = i)
    (h₂ : ∀ i, p i ≠ i) (h₃ : IsCrossingless p) (a b : Fin k) (ha : p a = b)
    (hb : p (O.pair a) = O.pair b)
    (hp : ∀ i, ¬((i = a ∨ i = O.pair a) ∨ i = b ∨ i = O.pair b) → p i = O.pair i) :
    Cobordism O (rejoin O p h₁ h₂ h₃) where
  rel := Setoid.ker (saddleLabel O a b)
  decRel := fun x y => inferInstanceAs (Decidable (saddleLabel O a b x = saddleLabel O a b y))
  rel_pair := fun i => (saddleLabel_eq_iff O a b _ _).2 (Or.inl ((Cobordism.id O).rel_pair i))
  rel_pair' := fun i => by
    change saddleLabel O a b (Sum.inl i) = saddleLabel O a b (Sum.inl (p i))
    rw [saddleLabel_eq_iff]
    simp only [Sum.inl.injEq]
    by_cases h : (i = a ∨ i = O.pair a) ∨ i = b ∨ i = O.pair b
    · right
      have h1 := h₁ a
      have h2 := h₁ (O.pair a)
      refine ⟨h, ?_⟩
      grind
    · left
      rw [hp i h]
      exact (Cobordism.id O).rel_pair i
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := 0

section

variable {k : ℕ} (O : Smoothing k) (p : Fin k → Fin k) (h₁ : ∀ i, p (p i) = i)
  (h₂ : ∀ i, p i ≠ i) (h₃ : IsCrossingless p) (a b : Fin k) (ha : p a = b)
  (hb : p (O.pair a) = O.pair b)
  (hp : ∀ i, ¬((i = a ∨ i = O.pair a) ∨ i = b ∨ i = O.pair b) → p i = O.pair i)

/-- The component of the saddle meets the four vertical lines at the ends of the two arcs and
nothing else. -/
theorem saddleAt_cls : (saddleAt O p h₁ h₂ h₃ a b ha hb hp).cls (Sum.inl a) =
    {Sum.inl a, Sum.inl (O.pair a), Sum.inl b, Sum.inl (O.pair b)} := by
  have key (x : Port O O) : saddleLabel O a b (Sum.inl a) = saddleLabel O a b x ↔
      x = Sum.inl a ∨ x = Sum.inl (O.pair a) ∨ x = Sum.inl b ∨ x = Sum.inl (O.pair b) := by
    rw [eq_comm, saddleLabel_eq_iff, idLabel_inl_iff]
    grind
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact (Cobordism.mem_cls _).trans (key x)

/-- The other components of the surface are those of `O × I`: curtains over the other arcs and
cylinders over the loops. -/
theorem saddleAt_cls_other (x : Port O O)
    (hx : x ∉ ({Sum.inl a, Sum.inl (O.pair a), Sum.inl b, Sum.inl (O.pair b)} : Finset _)) :
    (saddleAt O p h₁ h₂ h₃ a b ha hb hp).cls x = (Cobordism.id O).cls x := by
  have key (y : Port O O) : saddleLabel O a b x = saddleLabel O a b y ↔
      Cobordism.idLabel O x = Cobordism.idLabel O y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [saddleLabel_eq_iff]
    grind
  ext y
  exact (Cobordism.mem_cls _).trans
    ((key y).trans (Cobordism.mem_cls (Cobordism.id O) (x := x) (y := y)).symm)

/-- The two arcs being different, the component of the saddle is a disk with four boundary
points: its Euler characteristic minus half the number of these points is `-1`. -/
theorem saddleAt_weight (hab : b ≠ O.pair a) :
    weight (saddleAt O p h₁ h₂ h₃ a b ha hb hp) (Sum.inl a) = -1 := by
  have hE := O.sameCircle_equivalence (rejoin O p h₁ h₂ h₃)
  have h1 := O.sameCircle_pair (rejoin O p h₁ h₂ h₃) a
  have h2 : O.SameCircle (rejoin O p h₁ h₂ h₃) a b :=
    ha ▸ O.sameCircle_pair' (rejoin O p h₁ h₂ h₃) a
  have h3 := hE.trans h2 (O.sameCircle_pair (rejoin O p h₁ h₂ h₃) b)
  have hne := O.pair_ne a
  have hne' := O.pair_ne b
  have hp₁ := O.pair_pair a
  have hp₂ := O.pair_pair b
  have hab' := h₂ a
  have hf : (Finset.univ.filter fun i : Fin k => (Sum.inl i : Port O (rejoin O p h₁ h₂ h₃)) ∈
      ({Sum.inl a, Sum.inl (O.pair a), Sum.inl b, Sum.inl (O.pair b)} : Finset _)) =
        {a, O.pair a, b, O.pair b} := by
    ext i
    simp
  have hcard : ({a, O.pair a, b, O.pair b} : Finset (Fin k)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne'.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      grind
  have himage : (({a, O.pair a, b, O.pair b} : Finset (Fin k)).image fun i =>
      Finset.univ.filter (O.SameCircle (rejoin O p h₁ h₂ h₃) i)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨Finset.univ.filter (O.SameCircle (rejoin O p h₁ h₂ h₃) a), ?_⟩
    have hs {i : Fin k} (hi : O.SameCircle (rejoin O p h₁ h₂ h₃) a i) :
        Finset.univ.filter (O.SameCircle (rejoin O p h₁ h₂ h₃) i) =
          Finset.univ.filter (O.SameCircle (rejoin O p h₁ h₂ h₃) a) :=
      Finset.filter_congr fun j _ => ⟨hE.trans hi, hE.trans (hE.symm hi)⟩
    simp only [Finset.image_insert, Finset.image_singleton, hs h1, hs h2, hs h3,
      Finset.insert_eq_of_mem, Finset.mem_singleton]
  unfold weight partWeight
  rw [saddleAt_cls]
  unfold circleCount pointCount
  rw [hf, hcard, himage]
  simp [saddleAt]

end

/-! ### Composition -/

/-- Two disks glued along their boundary loop make a sphere. -/
theorem cup_comp_cap : (cup.comp cap).closed = {0} := by decide

/-- A disk placed atop a disk: the two stay apart, and no closed component appears. -/
theorem cap_comp_cup : (cap.comp cup).cls (bot 0) = {bot 0} ∧
    (cap.comp cup).closed = 0 ∧ ∀ x, (cap.comp cup).genus x = 0 := by decide

/-- The composite keeps the closed components of its two factors: a sphere placed under a torus,
and a sphere placed under a sphere. -/
theorem closed_comp : ((cup.comp cap).comp
      ((whole (loops 0) (loops 2)).comp (whole (loops 2) (loops 0)))).closed = {0, 1} ∧
    ((cup.comp cap).comp (cup.comp cap)).closed = {0, 0} := by decide

/-- Two tubes glued along their two boundary loops make a torus. -/
theorem tube_comp_tube :
    ((whole (loops 0) (loops 2)).comp (whole (loops 2) (loops 0))).closed = {1} := by decide

/-- A saddle followed by the opposite saddle is a tube between the two curtains: one component
of genus `0` and weight `-2`. -/
theorem saddle_comp_saddleBack : saddle.comp saddleBack = whole sideways sideways ∧
    weight (saddle.comp saddleBack) (Sum.inl 0) = -2 := by decide

/-- A loop split in two and merged again bounds a torus with two holes; two loops merged and
split again bound a sphere with four holes. -/
theorem genus_pants_comp_pants :
    ((whole (loops 1) (loops 2)).comp (whole (loops 2) (loops 1))).genus (bot 0) = 1 ∧
    ((whole (loops 2) (loops 1)).comp (whole (loops 1) (loops 2))).genus (bot 0) = 0 := by
  decide

/-- A loop split in two and merged again bounds the surface of genus one with a circle at the
bottom and a circle at the top, of weight `-2`; it is not the cylinder over the loop. -/
theorem split_comp_merge :
    (whole (loops 1) (loops 2)).comp (whole (loops 2) (loops 1)) = handle ∧
    weight handle (bot 0) = -2 ∧ handle ≠ Cobordism.id (loops 1) := by decide

/-- Two disks with six boundary points whose boundaries go around three arcs each, glued along
the three middle arcs, make a punctured torus. -/
theorem genus_hex : ((whole (hex ![3, 2, 1, 0, 5, 4] (by decide) (by decide) (by decide))
      (hex ![5, 4, 3, 2, 1, 0] (by decide) (by decide) (by decide))).comp
    (whole (hex ![5, 4, 3, 2, 1, 0] (by decide) (by decide) (by decide))
      (hex ![1, 0, 5, 4, 3, 2] (by decide) (by decide) (by decide)))).genus (Sum.inl 0) = 1 := by
  decide

/-- Composition is associative on a disk, a pair of pants and a tube, which make a torus. -/
theorem comp_assoc_torus : (cup.comp (whole (loops 1) (loops 2))).comp (whole (loops 2) (loops 0)) =
      cup.comp ((whole (loops 1) (loops 2)).comp (whole (loops 2) (loops 0))) ∧
    ((cup.comp (whole (loops 1) (loops 2))).comp (whole (loops 2) (loops 0))).closed = {1} := by
  decide

/-- The composition of cobordisms is associative. -/
theorem comp_assoc {k : ℕ} {O₀ O₁ O₂ O₃ : Smoothing k} (C : Cobordism O₀ O₁)
    (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃) :
    (C.comp C').comp C'' = C.comp (C'.comp C'') :=
  Cobordism.comp_assoc C C' C''

/-- The weight of a component of a composite is the sum of the weights of the components of the
two cobordisms it is made of: the halvings and the truncation in the genus of a glued component
lose nothing. -/
theorem weight_comp {k : ℕ} {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'')
    (x : Port O O'') :
    weight (C.comp C') x = C.glueWeight C' (C.glueCls C' (Cobordism.keepPort O' x)) :=
  Cobordism.weight_comp C C' x

/-- The Euler characteristic is additive under composition: the degree of a composite is the sum
of the degrees. -/
theorem degree_comp {k : ℕ} {O O' O'' : Smoothing k} (C : Cobordism O O')
    (C' : Cobordism O' O'') : degree (C.comp C') = degree C + degree C' :=
  Cobordism.degree_comp C C'

/-- The degrees of a saddle, of a disk, of a pair of pants, of a sphere and of a torus. -/
theorem degree_values : degree saddle = -1 ∧ degree cap = 1 ∧ degree cup = 1 ∧
    degree (whole (loops 2) (loops 1)) = -1 ∧ degree (cup.comp cap) = 2 ∧
    degree ((whole (loops 0) (loops 2)).comp (whole (loops 2) (loops 0))) = 0 := by decide

end CobordismSanity

end BarNatan
