/-
A planar arc diagram with evenly many points on every hole has a checkerboard typing.
-/
import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.CombinatorialMap.Checkerboard
import Canon.Lemmas.Diagram.Checkerboard
import Mathlib.GroupTheory.Perm.Fin

/-!
# Checkerboard typings of planar arc diagrams

The marked points of an arc diagram with the passage to the next point on the same circle and
with the arcs form a combinatorial map whose vertices are the circles.  For a planar code with an
even number of marked points on every hole, the two-colouring of the regions given by
`CombinatorialMapB.exists_checkerboard` yields a typing of the marked points that changes along
every arc and alternates around every circle.

## Main results

* `BarNatan.ArcDiagram.numPieces_eq_numOrbits`: the pieces counted by `numPieces` are the orbits
  of the rotation and the arcs together.
* `BarNatan.ArcDiagram.IsDrawable.exists_checkerboard`: a planar code with evenly many points on
  every hole has a two-colouring of its marked points that changes along every arc and from each
  marked point to the next one on its circle.
-/

open CombinatorialMapB

namespace BarNatan

/-- Any two points of `Fin n` lie on one cycle of the rotation. -/
theorem sameCycle_finRotate : ∀ (n : ℕ) (p q : Fin n), (finRotate n).SameCycle p q
  | 0, p, _ => p.elim0
  | 1, p, q => by rw [Subsingleton.elim p q]
  | n + 2, p, q => by
    have hs : ∀ x : Fin (n + 2), finRotate (n + 2) x ≠ x := fun x => by
      rw [← Equiv.Perm.mem_support, support_finRotate]
      exact Finset.mem_univ x
    exact isCycle_finRotate.sameCycle (hs p) (hs q)

/-- The rotation moves a point of `Fin n` other than the last one to the point with the next
number. -/
theorem val_finRotate_of_lt : ∀ {n : ℕ} (p : Fin n), (p : ℕ) + 1 < n →
    ((finRotate n p : Fin n) : ℕ) = p + 1
  | 0, p, _ => p.elim0
  | n + 1, p, h => coe_finRotate_of_ne_last fun hp => by
      rw [hp, Fin.val_last] at h
      exact h.not_ge h.le

/-- A two-colouring of `Fin n` that changes under the rotation takes the same value at two points
exactly when their numbers have the same parity. -/
theorem eq_iff_even_of_finRotate {n : ℕ} (c : Fin n → Bool)
    (hc : ∀ p, c (finRotate n p) = !c p) (p q : Fin n) :
    c p = c q ↔ (Even (p : ℕ) ↔ Even (q : ℕ)) := by
  have h0 : 0 < n := p.pos
  have key : ∀ (m : ℕ) (hm : m < n), c ⟨m, hm⟩ = (decide (Even m) == c ⟨0, h0⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp
    | succ m ih =>
      intro hm
      have h1 : finRotate n ⟨m, Nat.lt_of_succ_le hm.le⟩ = ⟨m + 1, hm⟩ :=
        Fin.ext (val_finRotate_of_lt ⟨m, Nat.lt_of_succ_le hm.le⟩ hm)
      rw [← h1, hc, ih (Nat.lt_of_succ_le hm.le)]
      by_cases he : Even m
      · have he' : ¬ Even (m + 1) := fun h => (Nat.even_add_one.1 h) he
        simp [he, he']
      · have he' : Even (m + 1) := Nat.even_add_one.2 he
        simp [he, he']
  have hp := key p p.isLt
  have hq := key q q.isLt
  rw [Fin.eta] at hp hq
  rw [hp, hq]
  by_cases h1 : Even (p : ℕ) <;> by_cases h2 : Even (q : ℕ) <;> cases c ⟨0, h0⟩ <;> simp [h1, h2]

/-- A relation between two permutations carries cycles to cycles: if `φ` intertwines `f` and `g`
then it maps points on one cycle of `f` to points on one cycle of `g`. -/
theorem sameCycle_map {α β : Type*} {f : Equiv.Perm α} {g : Equiv.Perm β} (φ : α → β)
    (h : ∀ a, g (φ a) = φ (f a)) {a b : α} (hab : f.SameCycle a b) :
    g.SameCycle (φ a) (φ b) := by
  obtain ⟨j, rfl⟩ := hab
  refine ⟨j, ?_⟩
  have hinv : ∀ a, g⁻¹ (φ a) = φ (f⁻¹ a) := fun a => by
    rw [Equiv.Perm.inv_eq_iff_eq, h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  induction j generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  | pred i ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]

/-- The number of values of a function on a finite type is the number of classes of any
equivalence relation whose classes are the fibres of the function. -/
theorem card_image_eq_natCard_quotient {α β : Type*} [Fintype α] [DecidableEq β] (s : Setoid α)
    (f : α → β) (h : ∀ x y, f x = f y ↔ s.r x y) :
    (Finset.univ.image f).card = Nat.card (Quotient s) := by
  have hs : s = Setoid.ker f := by
    ext x y
    exact (h x y).symm
  rw [hs, Nat.card_congr (Setoid.quotientKerEquivRange f), Nat.card_coe_set_eq,
    ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]

namespace ArcDiagram

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ}

/-- The rotation does not change the circle of a marked point. -/
theorem circle_rotPerm (x : ArcEnd ι ks k) : circle (rotPerm ι ks k x) = circle x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- Two marked points on the same circle lie on one cycle of the rotation. -/
theorem sameCycle_rotPerm_of_circle_eq {x y : ArcEnd ι ks k} (h : circle x = circle y) :
    (rotPerm ι ks k).SameCycle x y := by
  rcases x with q | ⟨i, p⟩ <;> rcases y with q' | ⟨i', p'⟩
  · exact sameCycle_map (f := (finRotate k).symm) Sum.inl (fun _ => rfl)
      (Equiv.Perm.sameCycle_inv.2 (sameCycle_finRotate k q q'))
  · exact absurd h (by simp [circle])
  · exact absurd h (by simp [circle])
  · obtain rfl : i = i' := Option.some_injective _ h
    exact sameCycle_map (f := finRotate (ks i)) (fun p => (Sum.inr ⟨i, p⟩ : ArcEnd ι ks k))
      (fun _ => rfl)
      (sameCycle_finRotate (ks i) p p')

/-- The passage from one of `k` points on a circle to the point `k / 2` steps further. -/
def antipode (k : ℕ) (q : Fin k) : Fin k :=
  ⟨(q.val + k / 2) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt)⟩

/-- On a circle with evenly many points, the passage to the opposite point is an involution. -/
theorem antipode_antipode {k : ℕ} (h : Even k) (q : Fin k) : antipode k (antipode k q) = q := by
  obtain ⟨m, rfl⟩ := h
  apply Fin.ext
  have hq := q.isLt
  have h1 : (m + m) / 2 = m := by omega
  simp only [antipode, h1]
  rcases Nat.lt_or_ge (q.val + m) (m + m) with h2 | h2
  · rw [Nat.mod_eq_of_lt h2, show q.val + m + m = q.val + (m + m) from Nat.add_assoc _ _ _,
      Nat.add_mod_right,
      Nat.mod_eq_of_lt hq]
  · have h3 : (q.val + m) % (m + m) = q.val - m := by
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h3, Nat.mod_eq_of_lt (by omega)]
    omega

/-- On a circle with evenly many points, no point is opposite to itself. -/
theorem antipode_ne {k : ℕ} (h : Even k) (q : Fin k) : antipode k q ≠ q := by
  obtain ⟨m, rfl⟩ := h
  intro h'
  have h2 := congrArg Fin.val h'
  have hq := q.isLt
  have h1 : (m + m) / 2 = m := by omega
  simp only [antipode, h1] at h2
  rcases Nat.lt_or_ge (q.val + m) (m + m) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h2
    omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h2
    omega

/-- The involution of the marked points that exchanges, on every circle, each point with the
opposite one. -/
def pairUpEnd (ι : Type*) (ks : ι → ℕ) (k : ℕ) : ArcEnd ι ks k → ArcEnd ι ks k :=
  Sum.map (antipode k) (Sigma.map id fun i => antipode (ks i))

/-- The points exchanged by `pairUpEnd` lie on the same circle. -/
theorem circle_pairUpEnd (x : ArcEnd ι ks k) : circle (pairUpEnd ι ks k x) = circle x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- On circles with evenly many points, `pairUpEnd` is an involution. -/
theorem pairUpEnd_pairUpEnd (hk : Even k) (hks : ∀ i, Even (ks i)) (x : ArcEnd ι ks k) :
    pairUpEnd ι ks k (pairUpEnd ι ks k x) = x := by
  rcases x with q | ⟨i, p⟩
  · exact congrArg Sum.inl (antipode_antipode hk q)
  · exact congrArg (fun p => (Sum.inr ⟨i, p⟩ : ArcEnd ι ks k)) (antipode_antipode (hks i) p)

/-- On circles with evenly many points, `pairUpEnd` has no fixed point. -/
theorem pairUpEnd_ne (hk : Even k) (hks : ∀ i, Even (ks i)) (x : ArcEnd ι ks k) :
    pairUpEnd ι ks k x ≠ x := by
  rcases x with q | ⟨i, p⟩
  · exact fun h => antipode_ne hk q (Sum.inl_injective h)
  · intro h
    have h1 : (⟨i, antipode (ks i) p⟩ : Σ i, Fin (ks i)) = ⟨i, p⟩ := Sum.inr_injective h
    exact antipode_ne (hks i) p (eq_of_heq (Sigma.mk.inj h1).2)

/-- Two circles are adjacent in a diagram when an arc joins a marked point of the first to a
marked point of the second. -/
def Adj (D : ArcDiagram ι ks k) (c c' : Option ι) : Prop :=
  ∃ x, circle x = c ∧ circle (D.pair x) = c'

/-- Adjacency of circles is symmetric. -/
theorem adj_symm (D : ArcDiagram ι ks k) {c c' : Option ι} (h : D.Adj c c') : D.Adj c' c := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨D.pair x, rfl, by rw [D.pair_pair]⟩

/-- A two-colouring of the regions of a diagram, read at the marked points, changes from each
marked point to the next one on its circle. -/
theorem apply_rotPerm_of_checkerboard (D : ArcDiagram ι ks k) {χ : ArcEnd ι ks k → Bool}
    (h1 : ∀ d, χ (rotPerm ι ks k (D.pairPerm d)) = χ d) (h2 : ∀ d, χ (D.pairPerm d) = !χ d)
    (d : ArcEnd ι ks k) : χ (rotPerm ι ks k d) = !χ d := by
  have h := h1 (D.pairPerm d)
  have h3 : D.pairPerm (D.pairPerm d) = d := D.pair_pair d
  rw [h3] at h
  rw [h, h2]

section Planar

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If every hole carries an even number of marked points then so does the outer circle. -/
theorem even_outer (D : ArcDiagram ι ks k) (hks : ∀ i, Even (ks i)) : Even k := by
  have h := even_card_of_involutive D.pair D.pair_pair D.pair_ne
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at h
  have h2 : Even (∑ i, Fintype.card (Fin (ks i))) :=
    Finset.even_sum _ fun i _ => by rw [Fintype.card_fin]; exact hks i
  exact (Nat.even_add.1 h).2 h2

/-- Membership in a ball of radius `n + 1`. -/
theorem mem_ball_succ (D : ArcDiagram ι ks k) (c y : Option ι) (n : ℕ) :
    y ∈ D.ball c (n + 1) ↔ y ∈ D.ball c n ∨ ∃ c' ∈ D.ball c n, D.Adj c' y := by
  simp only [ball, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Adj]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, hx, x, rfl, rfl⟩
  · rintro (h | ⟨c', hc', x, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hc', rfl⟩

/-- Balls grow with the radius. -/
theorem ball_subset_succ (D : ArcDiagram ι ks k) (c : Option ι) (n : ℕ) :
    D.ball c n ⊆ D.ball c (n + 1) :=
  fun x hx => (D.mem_ball_succ c x n).2 (Or.inl hx)

/-- The centre lies in every ball. -/
theorem self_mem_ball (D : ArcDiagram ι ks k) (c : Option ι) (n : ℕ) : c ∈ D.ball c n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact D.ball_subset_succ c n ih

/-- Once a ball stops growing it is stable. -/
theorem ball_stable (D : ArcDiagram ι ks k) (c : Option ι) (n : ℕ)
    (h : D.ball c (n + 1) = D.ball c n) (m : ℕ) : D.ball c (n + m) = D.ball c n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [← add_assoc, mem_ball_succ, ih, ← mem_ball_succ, h]

/-- A ball that keeps growing has more than `n` elements at radius `n`. -/
theorem lt_card_ball (D : ArcDiagram ι ks k) (c : Option ι) (n : ℕ)
    (h : ∀ j < n, D.ball c (j + 1) ≠ D.ball c j) : n < (D.ball c n).card := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 : D.ball c n ⊂ D.ball c (n + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨D.ball_subset_succ c n, (h n (Nat.lt_succ_self n)).symm⟩
    have h3 := Finset.card_lt_card h2
    exact (Nat.succ_le_of_lt h1).trans_lt h3

/-- The ball whose radius is the number of holes is closed under adjacency. -/
theorem ball_closed (D : ArcDiagram ι ks k) (c : Option ι) {x y : Option ι}
    (hx : x ∈ D.ball c (Fintype.card ι)) (hxy : D.Adj x y) : y ∈ D.ball c (Fintype.card ι) := by
  have hex : ∃ j < Fintype.card ι + 1, D.ball c (j + 1) = D.ball c j := by
    by_contra hne
    have hne : ∀ j < Fintype.card ι + 1, D.ball c (j + 1) ≠ D.ball c j :=
      fun j hj hjj => hne ⟨j, hj, hjj⟩
    have h1 := D.lt_card_ball c (Fintype.card ι + 1) hne
    have h2 := Finset.card_le_univ (D.ball c (Fintype.card ι + 1))
    rw [Fintype.card_option] at h2
    exact h1.not_ge h2
  obtain ⟨j, hj, hstab⟩ := hex
  have e1 : D.ball c (Fintype.card ι) = D.ball c j := by
    have := D.ball_stable c j hstab (Fintype.card ι - j)
    rwa [Nat.add_sub_cancel' (Nat.le_of_lt_succ hj : j ≤ Fintype.card ι)] at this
  have e2 : D.ball c (Fintype.card ι + 1) = D.ball c j := by
    have := D.ball_stable c j hstab (Fintype.card ι + 1 - j)
    rwa [Nat.add_sub_cancel' (hj.le : j ≤ Fintype.card ι + 1)] at this
  rw [← e1] at e2
  rw [← e2, mem_ball_succ]
  exact Or.inr ⟨x, hx, hxy⟩

/-- The ball whose radius is the number of holes consists of the circles joined to the centre by a
chain of arcs. -/
theorem mem_ball_iff (D : ArcDiagram ι ks k) (c y : Option ι) :
    y ∈ D.ball c (Fintype.card ι) ↔ Relation.ReflTransGen D.Adj c y := by
  constructor
  · have key : ∀ n, ∀ y, y ∈ D.ball c n → Relation.ReflTransGen D.Adj c y := by
      intro n
      induction n with
      | zero =>
        intro y hy
        simp only [ball, Finset.mem_singleton] at hy
        rw [hy]
      | succ n ih =>
        intro y hy
        rcases (D.mem_ball_succ c y n).1 hy with h | ⟨c', hc', hadj⟩
        · exact ih y h
        · exact (ih c' hc').tail hadj
    exact key _ y
  · intro h
    induction h with
    | refl => exact D.self_mem_ball c _
    | tail _ hbc ih => exact D.ball_closed c ih hbc

/-- The balls around two adjacent circles, of radius the number of holes, coincide. -/
theorem ball_eq_of_adj (D : ArcDiagram ι ks k) {c c' : Option ι} (h : D.Adj c c') :
    D.ball c (Fintype.card ι) = D.ball c' (Fintype.card ι) := by
  ext y
  rw [mem_ball_iff, mem_ball_iff]
  exact ⟨fun h1 => Relation.ReflTransGen.head (D.adj_symm h) h1,
    fun h1 => Relation.ReflTransGen.head h h1⟩

/-- Two marked points lie in one orbit of the rotation and the arcs together exactly when the
balls around their circles, of radius the number of holes, coincide. -/
theorem ball_eq_iff_orbitRel (D : ArcDiagram ι ks k) (x y : ArcEnd ι ks k) :
    D.ball (circle x) (Fintype.card ι) = D.ball (circle y) (Fintype.card ι) ↔
      (MulAction.orbitRel (Subgroup.closure
        ({rotPerm ι ks k, D.pairPerm} : Set (Equiv.Perm (ArcEnd ι ks k)))) (ArcEnd ι ks k)).r
        x y := by
  let s : Setoid (ArcEnd ι ks k) := MulAction.orbitRel (Subgroup.closure
    ({rotPerm ι ks k, D.pairPerm} : Set (Equiv.Perm (ArcEnd ι ks k)))) (ArcEnd ι ks k)
  have hrot : ∀ a b : ArcEnd ι ks k, circle a = circle b → s.r a b := by
    intro a b hab
    obtain ⟨j, hj⟩ := sameCycle_rotPerm_of_circle_eq hab.symm
    change (MulAction.orbitRel _ _).r _ _
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨rotPerm ι ks k ^ j, zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) j⟩, hj⟩
  have hpair : ∀ a : ArcEnd ι ks k, s.r (D.pair a) a := by
    intro a
    change (MulAction.orbitRel _ _).r _ _
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨D.pairPerm, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
  constructor
  · intro h
    have hy : circle y ∈ D.ball (circle x) (Fintype.card ι) := by
      rw [h]
      exact D.self_mem_ball _ _
    rw [mem_ball_iff] at hy
    have key : ∀ c, Relation.ReflTransGen D.Adj (circle x) c → ∀ z, circle z = c → s.r x z := by
      intro c hc
      induction hc with
      | refl => exact fun z hz => hrot x z hz.symm
      | tail _ hbc ih =>
        obtain ⟨w, hw, hw'⟩ := hbc
        intro z hz
        exact s.iseqv.trans (ih w hw)
          (s.iseqv.trans (s.iseqv.symm (hpair w)) (hrot _ _ (hw'.trans hz.symm)))
    exact key _ hy y rfl
  · intro h
    change (MulAction.orbitRel _ _).r _ _ at h
    rw [MulAction.orbitRel_apply] at h
    obtain ⟨g, rfl⟩ := h
    refine apply_closure_eq (f := fun z : ArcEnd ι ks k =>
      D.ball (circle z) (Fintype.card ι)) ?_ g.2 y
    intro g hg d
    rcases hg with rfl | hg
    · exact congrArg (fun c => D.ball c (Fintype.card ι)) (circle_rotPerm d)
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact (D.ball_eq_of_adj ⟨d, rfl, rfl⟩).symm

/-- The pieces of a diagram are the orbits of the rotation and the arcs together. -/
theorem numPieces_eq_numOrbits (D : ArcDiagram ι ks k) :
    D.numPieces =
      numOrbits ({rotPerm ι ks k, D.pairPerm} : Set (Equiv.Perm (ArcEnd ι ks k))) :=
  card_image_eq_natCard_quotient _ _ D.ball_eq_iff_orbitRel

/-- A planar code with an even number of marked points on every hole has a two-colouring of its
marked points that changes along every arc and from each marked point to the next one on its
circle. -/
theorem IsDrawable.exists_checkerboard {D : ArcDiagram ι ks k} (h : D.IsDrawable)
    (hks : ∀ i, Even (ks i)) :
    ∃ χ : ArcEnd ι ks k → Bool, (∀ x, χ (D.pair x) = !χ x) ∧
      ∀ x, χ (rotPerm ι ks k x) = !χ x := by
  have hk : Even k := D.even_outer hks
  obtain ⟨χ, h1, h2⟩ := CombinatorialMapB.exists_checkerboard (rotPerm ι ks k) D.pairPerm
    (Function.Involutive.toPerm (pairUpEnd ι ks k) (pairUpEnd_pairUpEnd hk hks))
    D.pair_pair D.pair_ne (pairUpEnd_pairUpEnd hk hks) (pairUpEnd_ne hk hks)
    (fun d => sameCycle_rotPerm_of_circle_eq (circle_pairUpEnd d).symm) (by
      rw [← Diagram.numCycles_eq_numOrbits, ← Diagram.numCycles_eq_numOrbits,
        ← Diagram.numCycles_eq_numOrbits, ← numPieces_eq_numOrbits]
      exact h)
  exact ⟨χ, h2, D.apply_rotPerm_of_checkerboard h1 h2⟩

end Planar

end ArcDiagram

end BarNatan
