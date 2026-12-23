/-
The genus of a glued component of two stacked cobordisms is a natural number.
-/
import Canon.BarNatan.Cobordism
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.InvolutionPair
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# The genus of a glued component

Two abstract cobordisms `C : O → O'` and `C' : O' → O''` between smoothings with `k` boundary
points are composed by gluing their components along the arcs and the loops of the middle
smoothing `O'`.  The genus of a glued component `K` is read off from its Euler characteristic:
`BarNatan.Cobordism.glueGenus` halves the number

`2 - (boundary circles of K) - (half the boundary points of K) - (weights of the pieces of K)`.

This file proves that this number is even and non-negative
(`BarNatan.Cobordism.two_mul_glueGenus`), so that no information is lost in the halving.

## Outline

* `BarNatan.Smoothing.even_pair_iff`: an arc of a crossingless matching joins boundary points of
  different parity.  Hence the circles of two smoothings through a set of boundary points
  correspond to the cycles, on the even points, of the permutation that follows an arc of the
  first smoothing and then an arc of the second (`BarNatan.Smoothing.card_image_sameCircle`).
* The genus formula for two permutations (`Equiv.Perm.exists_genus`), applied to the even
  boundary points of `K` and the permutations of the pairs `(O, O')` and `(O', O'')`, bounds the
  numbers of circles of the three pairs of smoothings by the number of orbits of the three
  pairings.
* `BarNatan.Cobordism.seamConn_all`: the seam graph of `K` is connected.  Its vertices are the
  components of `C` and of `C'` inside `K`, the orbits of the three pairings on the boundary
  points of `K` and the middle loops of `K`; its edges are the circles of `(O, O')` and of
  `(O', O'')` through boundary points of `K`, and every middle loop twice.  A connected graph has
  at most one vertex more than it has edges (`BarNatan.card_le_card_add_one_of_connected`).
* `BarNatan.Cobordism.sum_partWeight`: the weights of the components of a cobordism inside a
  union of components, added up.
-/

namespace BarNatan

/-! ### Counting classes -/

/-- Summing, over the classes of an equivalence relation inside a saturated set `S`, the number
of values that a map `φ` takes on the points `b` of `B` lying over the class gives the number of
values of `φ` on the points lying over `S`, provided that two points with the same value lie over
one class. -/
theorem sum_card_image_filter_cls {α β γ : Type*} [Fintype α] [DecidableEq α] [DecidableEq γ]
    (r : Setoid α) [DecidableRel r.r] (S : Finset α) (hS : ∀ x ∈ S, ∀ y, r.r x y → y ∈ S)
    (B : Finset β) (ι : β → α) (φ : β → γ) (hφ : ∀ b b', φ b = φ b' → r.r (ι b) (ι b')) :
    ∑ c ∈ S.image (fun x => Finset.univ.filter (r.r x)),
        ((B.filter fun b => ι b ∈ c).image φ).card =
      ((B.filter fun b => ι b ∈ S).image φ).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, b, ⟨hb, hxb⟩, rfl⟩
      exact ⟨b, ⟨hb, hS x hx _ hxb⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hbS⟩, rfl⟩
      exact ⟨ι b, hbS, b, ⟨hb, r.refl _⟩, rfl⟩
  · intro c hc c' hc' hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy hy'
    apply hne
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_coe] at hc hc' hy hy'
    obtain ⟨x, -, rfl⟩ := hc
    obtain ⟨x', -, rfl⟩ := hc'
    obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hy
    obtain ⟨b', ⟨-, hb'⟩, hbb⟩ := hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    have h1 : r.r x x' := r.trans hb (r.trans (r.symm (hφ _ _ hbb)) (r.symm hb'))
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => r.trans (r.symm h1) h, fun h => r.trans h1 h⟩

/-- The number of classes of an equivalence relation `r` that meet a set `S` is the cardinality
of any family of representatives: points `f q` of `S`, pairwise inequivalent, such that every
point of `S` is equivalent to one of them. -/
theorem card_image_filter_eq_natCard {α Q : Type*} [Fintype α] [DecidableEq α] [Finite Q]
    (r : α → α → Prop) [DecidableRel r] (hr : Equivalence r) (S : Finset α) (f : Q → α)
    (hf : ∀ q, f q ∈ S) (hinj : ∀ q q', r (f q) (f q') → q = q')
    (hsurj : ∀ x ∈ S, ∃ q, r x (f q)) :
    (S.image fun x => Finset.univ.filter (r x)).card = Nat.card Q := by
  classical
  cases nonempty_fintype Q
  have hcongr : ∀ x y, r x y → Finset.univ.filter (r x) = Finset.univ.filter (r y) := by
    intro x y h
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => hr.trans (hr.symm h) h', fun h' => hr.trans h h'⟩
  have himg : (S.image fun x => Finset.univ.filter (r x)) =
      Finset.univ.image fun q => Finset.univ.filter (r (f q)) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨q, hq⟩ := hsurj x hx
      exact ⟨q, (hcongr _ _ hq).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨f q, hf q, rfl⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
  intro q q' h
  apply hinj
  have : f q' ∈ Finset.univ.filter (r (f q')) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr.refl _
  have h' : Finset.univ.filter (r (f q)) = Finset.univ.filter (r (f q')) := h
  rw [← h'] at this
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this

/-- A connected graph has at most one vertex more than it has edges.  The graph is given by its
finite types of vertices `V` and of edges `E` and by the two ends `s e`, `t e` of every edge. -/
theorem card_le_card_add_one_of_connected {V E : Type*} [Finite V] [Finite E] (s t : E → V)
    (h : ∀ u v, Relation.EqvGen (fun u v => ∃ e, s e = u ∧ t e = v) u v) :
    Nat.card V ≤ Nat.card E + 1 := by
  classical
  cases nonempty_fintype E
  have key : ∀ F : Finset E, Nat.card V ≤ F.card +
      Nat.card (Quotient (Relation.EqvGen.setoid fun u v => ∃ e ∈ F, s e = u ∧ t e = v)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, zero_add]
      refine Nat.card_le_card_of_injective (fun v => Quotient.mk _ v) fun u v huv => ?_
      have h1 : Relation.EqvGen (fun u v => ∃ e ∈ (∅ : Finset E), s e = u ∧ t e = v) u v :=
        Quotient.exact huv
      have h2 : Relation.EqvGen.setoid (fun u v => ∃ e ∈ (∅ : Finset E), s e = u ∧ t e = v) ≤
          ⊥ := Setoid.eqvGen_le fun x y ⟨e, he, _⟩ => absurd he (Finset.notMem_empty e)
      exact h2 h1
    | insert e F he ih =>
      rw [Finset.card_insert_of_notMem he]
      set r := Relation.EqvGen.setoid fun u v => ∃ e ∈ F, s e = u ∧ t e = v with hr
      set r' := Relation.EqvGen.setoid fun u v => ∃ e' ∈ insert e F, s e' = u ∧ t e' = v with hr'
      have hle : r ≤ r' := Setoid.eqvGen_le fun x y ⟨e', he', h1⟩ =>
        Relation.EqvGen.rel _ _ ⟨e', Finset.mem_insert_of_mem he', h1⟩
      have hmerge : ∀ u v, r' u v →
          r u v ∨ (r u (s e) ∧ r v (t e)) ∨ (r u (t e) ∧ r v (s e)) := by
        have : r' ≤ ⟨_, Setoid.merge_equivalence r (s e) (t e)⟩ := by
          refine Setoid.eqvGen_le ?_
          rintro x y ⟨e', he', rfl, rfl⟩
          rcases Finset.mem_insert.1 he' with rfl | he'
          · exact Or.inr (Or.inl ⟨r.refl _, r.refl _⟩)
          · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e', he', rfl, rfl⟩)
        exact fun u v huv => this huv
      have hcard : Nat.card (Quotient r) ≤ Nat.card (Quotient r') + 1 := by
        by_cases hst : r (s e) (t e)
        · have hle' : r' ≤ r := fun u v huv => by
            rcases hmerge u v huv with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1
            · exact r.trans h1 (r.trans hst (r.symm h2))
            · exact r.trans h1 (r.trans (r.symm hst) (r.symm h2))
          rw [le_antisymm hle hle']
          exact Nat.le_succ _
        · exact (Setoid.card_quotient_eq_add_one_of_merge r r' (s e) (t e) hle
            (Relation.EqvGen.rel _ _ ⟨e, Finset.mem_insert_self e F, rfl, rfl⟩) hst hmerge).le
      omega
  have h1 := key Finset.univ
  have h2 : Nat.card (Quotient (Relation.EqvGen.setoid
      fun u v => ∃ e ∈ (Finset.univ : Finset E), s e = u ∧ t e = v)) ≤ 1 := by
    rw [Finite.card_le_one_iff_subsingleton]
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | _ u =>
      induction b using Quotient.inductionOn with
      | _ v =>
        refine Quotient.sound ?_
        refine Relation.EqvGen.mono ?_ _ _ (h u v)
        rintro x y ⟨e, he⟩
        exact ⟨e, Finset.mem_univ e, he⟩
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  omega

variable {k : ℕ}

namespace Smoothing

/-! ### The parity of a smoothing -/

/-- The boundary points strictly between `i` and its partner are paired among themselves. -/
theorem pair_mem_Ioo (O : Smoothing k) {i j : Fin k} (hij : i < j) (hj : j < O.pair i) :
    i < O.pair j ∧ O.pair j < O.pair i := by
  refine ⟨?_, O.noncrossing i j hij hj⟩
  by_contra h
  have h2 : O.pair j ≠ i := fun h2 => by
    have h3 := congrArg O.pair h2
    rw [O.pair_pair] at h3
    exact hj.ne h3
  have h3 : O.pair j < i := lt_of_le_of_ne (not_lt.1 h) h2
  have h4 := O.noncrossing (O.pair j) i h3 (by rw [O.pair_pair]; exact hij)
  rw [O.pair_pair] at h4
  exact absurd h4 (not_lt.2 hj.le)

/-- The number of boundary points strictly between `i` and its partner is even. -/
theorem even_card_Ioo_pair (O : Smoothing k) (i : Fin k) :
    Even (Finset.Ioo i (O.pair i)).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h := Finset.sum_involution (s := Finset.Ioo i (O.pair i)) (f := fun _ => (1 : ZMod 2))
    (fun j _ => O.pair j) (fun _ _ => by decide) (fun j _ _ => O.pair_ne j)
    (fun j hj => by
      rw [Finset.mem_Ioo] at hj ⊢
      exact O.pair_mem_Ioo hj.1 hj.2) (fun j _ => O.pair_pair j)
  simpa using h

/-- The pairing of a smoothing exchanges the boundary points of even and of odd index: the arcs
of a crossingless matching join points of different parity. -/
theorem even_pair_iff (O : Smoothing k) (i : Fin k) :
    Even (O.pair i : ℕ) ↔ ¬ Even (i : ℕ) := by
  have key : ∀ j : Fin k, j < O.pair j → ((O.pair j : ℕ) + (j : ℕ)) % 2 = 1 := by
    intro j hj
    have h1 := O.even_card_Ioo_pair j
    rw [Fin.card_Ioo, Nat.even_iff] at h1
    have h2 : (j : ℕ) < (O.pair j : ℕ) := hj
    omega
  rw [Nat.even_iff, Nat.even_iff]
  rcases lt_trichotomy i (O.pair i) with h | h | h
  · have := key i h
    omega
  · exact absurd h.symm (O.pair_ne i)
  · have := key (O.pair i) (by rw [O.pair_pair]; exact h)
    rw [O.pair_pair] at this
    omega

/-- Among the boundary points satisfying a condition stable under the pairing of a smoothing,
exactly half have even index. -/
theorem card_filter_eq_two_mul (O : Smoothing k) (P : Fin k → Prop) [DecidablePred P]
    (hP : ∀ i, P i → P (O.pair i)) :
    (Finset.univ.filter P).card = 2 * (Finset.univ.filter fun i => P i ∧ Even (i : ℕ)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P)
    (fun i : Fin k => Even (i : ℕ))
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : (Finset.univ.filter fun i => P i ∧ ¬ Even (i : ℕ)).card =
      (Finset.univ.filter fun i => P i ∧ Even (i : ℕ)).card := by
    refine Finset.card_nbij' O.pair O.pair ?_ ?_ (fun i _ => O.pair_pair i)
      (fun i _ => O.pair_pair i)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hP i hi.1, (O.even_pair_iff i).2 hi.2⟩
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hP i hi.1, fun h => (O.even_pair_iff i).1 h hi.2⟩
  omega

/-! ### Circles and cycles -/

/-- The pairing of a smoothing, as a permutation of the boundary points. -/
def pairPerm (O : Smoothing k) : Equiv.Perm (Fin k) := ⟨O.pair, O.pair, O.pair_pair, O.pair_pair⟩

/-- The permutation `pairPerm` is the pairing. -/
theorem pairPerm_apply (O : Smoothing k) (i : Fin k) : O.pairPerm i = O.pair i := rfl

/-- Two boundary points lie on the same circle of two smoothings exactly when they are related
by the circle relation of the two pairings. -/
theorem sameCircle_iff_circleRel (O O' : Smoothing k) (i j : Fin k) :
    O.SameCircle O' i j ↔ InvolutionPair.CircleRel O.pairPerm O'.pairPerm i j := by
  have key : ∀ y, (O'.pairPerm * O.pairPerm).SameCycle i y →
      ∃ n : Fin k, (O.turn O')^[n] i = y := by
    intro y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hm : 0 < Function.minimalPeriod (O'.pairPerm * O.pairPerm) i :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ((O'.pairPerm * O.pairPerm).injective.mem_periodicPts i)
    have hmk : Function.minimalPeriod (O'.pairPerm * O.pairPerm) i ≤ k := by
      simpa using Function.minimalPeriod_le_card (f := ⇑(O'.pairPerm * O.pairPerm)) (x := i)
    refine ⟨⟨n % Function.minimalPeriod (O'.pairPerm * O.pairPerm) i,
      lt_of_lt_of_le (Nat.mod_lt _ hm) hmk⟩, ?_⟩
    change (⇑(O'.pairPerm * O.pairPerm))^[n % Function.minimalPeriod (O'.pairPerm * O.pairPerm) i]
      i = y
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
    exact hn
  constructor
  · rintro ⟨n, h | h⟩
    · refine Or.inl ⟨(n : ℕ), ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
      exact h
    · refine Or.inr ⟨(n : ℕ), ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, pairPerm_apply, ← h, O.pair_pair]
      rfl
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := key j h
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := key _ h
      exact ⟨n, Or.inr (by rw [hn, pairPerm_apply, O.pair_pair])⟩

/-- Lying on the same circle of two smoothings is an equivalence relation. -/
theorem sameCircle_equivalence (O O' : Smoothing k) : Equivalence (O.SameCircle O') := by
  have h := InvolutionPair.circleRel_equivalence (e := O.pairPerm) (a := O'.pairPerm)
    O.pair_pair O'.pair_pair
  exact ⟨fun i => (sameCircle_iff_circleRel O O' i i).2 (h.refl i),
    fun h1 => (sameCircle_iff_circleRel O O' _ _).2
      (h.symm ((sameCircle_iff_circleRel O O' _ _).1 h1)),
    fun h1 h2 => (sameCircle_iff_circleRel O O' _ _).2
      (h.trans ((sameCircle_iff_circleRel O O' _ _).1 h1)
        ((sameCircle_iff_circleRel O O' _ _).1 h2))⟩

/-- The two ends of an arc of the first smoothing lie on the same circle. -/
theorem sameCircle_pair (O O' : Smoothing k) (i : Fin k) : O.SameCircle O' i (O.pair i) :=
  (sameCircle_iff_circleRel O O' _ _).2 (InvolutionPair.circleRel_apply_left O.pair_pair i)

/-- The two ends of an arc of the second smoothing lie on the same circle. -/
theorem sameCircle_pair' (O O' : Smoothing k) (i : Fin k) : O.SameCircle O' i (O'.pair i) :=
  (sameCircle_iff_circleRel O O' _ _).2
    (InvolutionPair.circleRel_apply_right O.pair_pair O'.pair_pair i)

/-- Two boundary points of even index lie on the same circle of two smoothings exactly when
they lie on one cycle of the permutation that follows an arc of the first smoothing, then an arc
of the second. -/
theorem sameCircle_iff_sameCycle (O O' : Smoothing k) {i j : Fin k} (hi : Even (i : ℕ))
    (hj : Even (j : ℕ)) :
    O.SameCircle O' i j ↔ (O'.pairPerm * O.pairPerm).SameCycle i j := by
  have hχ : ∀ (U : Smoothing k) (d : Fin k),
      decide (Even ((U.pairPerm d : Fin k) : ℕ)) = !decide (Even (d : ℕ)) := by
    intro U d
    rw [pairPerm_apply, ← decide_not]
    exact decide_eq_decide.2 (U.even_pair_iff d)
  have h := InvolutionPair.circleRel_iff_sameCycle (e := O.pairPerm) (a := O'.pairPerm)
    (χ := fun d : Fin k => decide (Even (d : ℕ))) O.pair_pair O'.pair_pair (hχ O) (hχ O') true i j
  rw [if_pos (decide_eq_true hi), if_pos (decide_eq_true hj)] at h
  exact (sameCircle_iff_circleRel O O' i j).trans h

/-- The permutation of the even boundary points satisfying a condition `P`, stable under the
pairings of two smoothings, that follows an arc of the first smoothing, then an arc of the
second. -/
def evenTurn (O O' : Smoothing k) (P : Fin k → Prop) (hP : ∀ i, P i → P (O.pair i))
    (hP' : ∀ i, P i → P (O'.pair i)) : Equiv.Perm {i : Fin k // P i ∧ Even (i : ℕ)} where
  toFun x := ⟨O'.pair (O.pair x), hP' _ (hP _ x.2.1), by
    rw [even_pair_iff, even_pair_iff, not_not]; exact x.2.2⟩
  invFun x := ⟨O.pair (O'.pair x), hP _ (hP' _ x.2.1), by
    rw [even_pair_iff, even_pair_iff, not_not]; exact x.2.2⟩
  left_inv x := Subtype.ext (by simp only [pair_pair])
  right_inv x := Subtype.ext (by simp only [pair_pair])

/-- The value of `evenTurn`. -/
theorem evenTurn_apply (O O' : Smoothing k) (P : Fin k → Prop) (hP : ∀ i, P i → P (O.pair i))
    (hP' : ∀ i, P i → P (O'.pair i)) (x : {i : Fin k // P i ∧ Even (i : ℕ)}) :
    (evenTurn O O' P hP hP' x : Fin k) = O'.pair (O.pair x) := rfl

/-- Following the arcs of `O`, `O'`, and then those of `O'`, `O''`, amounts to following the arcs
of `O`, `O''`. -/
theorem evenTurn_mul (O O' O'' : Smoothing k) (P : Fin k → Prop) (hP : ∀ i, P i → P (O.pair i))
    (hP' : ∀ i, P i → P (O'.pair i)) (hP'' : ∀ i, P i → P (O''.pair i)) :
    evenTurn O' O'' P hP' hP'' * evenTurn O O' P hP hP' = evenTurn O O'' P hP hP'' := by
  ext x
  simp only [Equiv.Perm.mul_apply, evenTurn_apply, pair_pair]

/-- Two even points satisfying `P` lie on one cycle of `evenTurn` exactly when they lie on the
same circle of the two smoothings. -/
theorem sameCycle_evenTurn_iff (O O' : Smoothing k) (P : Fin k → Prop)
    (hP : ∀ i, P i → P (O.pair i)) (hP' : ∀ i, P i → P (O'.pair i))
    (x y : {i : Fin k // P i ∧ Even (i : ℕ)}) :
    (evenTurn O O' P hP hP').SameCycle x y ↔ O.SameCircle O' x y := by
  rw [sameCircle_iff_sameCycle O O' x.2.2 y.2.2]
  constructor
  · intro h
    have := Equiv.Perm.sameCycle_setoid_le_of_step (evenTurn O O' P hP hP')
      (Setoid.comap Subtype.val (Equiv.Perm.SameCycle.setoid (O'.pairPerm * O.pairPerm)))
      (fun u => ⟨1, by rw [zpow_one]; rfl⟩)
    exact this h
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have key : ∀ m : ℕ, (((evenTurn O O' P hP hP') ^ m) x : Fin k) =
        ((O'.pairPerm * O.pairPerm) ^ m) x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
        rfl
    exact ⟨n, Subtype.ext (by rw [zpow_natCast, key, hn])⟩

/-- The number of circles of two smoothings through the boundary points satisfying a condition
`P` stable under both pairings is the number of cycles of `evenTurn`. -/
theorem card_image_sameCircle (O O' : Smoothing k) (P : Fin k → Prop) [DecidablePred P]
    (hP : ∀ i, P i → P (O.pair i)) (hP' : ∀ i, P i → P (O'.pair i)) :
    ((Finset.univ.filter P).image fun i => Finset.univ.filter (O.SameCircle O' i)).card =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (evenTurn O O' P hP hP'))) := by
  refine card_image_filter_eq_natCard (O.SameCircle O') (sameCircle_equivalence O O') _
    (fun q => ((Quotient.out q : {i : Fin k // P i ∧ Even (i : ℕ)}) : Fin k)) ?_ ?_ ?_
  · intro q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Quotient.out q).2.1
  · intro q q' h
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound ((sameCycle_evenTurn_iff O O' P hP hP' _ _).2 h)
  · intro x hx
    have hx' : P x := by simpa using hx
    by_cases he : Even (x : ℕ)
    · refine ⟨Quotient.mk _ ⟨x, hx', he⟩, ?_⟩
      have h1 := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid (evenTurn O O' P hP hP'))
        ⟨x, hx', he⟩
      exact (sameCircle_equivalence O O').symm ((sameCycle_evenTurn_iff O O' P hP hP' _ _).1 h1)
    · refine ⟨Quotient.mk _ ⟨O.pair x, hP x hx', (O.even_pair_iff x).2 he⟩, ?_⟩
      have h1 := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid (evenTurn O O' P hP hP'))
        ⟨O.pair x, hP x hx', (O.even_pair_iff x).2 he⟩
      exact (sameCircle_equivalence O O').trans (O.sameCircle_pair O' x)
        ((sameCircle_equivalence O O').symm ((sameCycle_evenTurn_iff O O' P hP hP' _ _).1 h1))

end Smoothing

/-- Counting the elements of a sum type that satisfy a condition, summand by summand. -/
theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun a => p (Sum.inl a)).card +
        (Finset.univ.filter fun b => p (Sum.inr b)).card := by
  rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

namespace Cobordism

variable {O O' O'' : Smoothing k}

/-- A port lies in the class of `x` exactly when it is related to `x`. -/
theorem mem_cls (C : Cobordism O O') {x y : Port O O'} : y ∈ C.cls x ↔ C.rel.r x y := by
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Related ports have the same class. -/
theorem cls_eq_of_rel (C : Cobordism O O') {x y : Port O O'} (h : C.rel.r x y) :
    C.cls x = C.cls y := by
  ext w
  rw [mem_cls, mem_cls]
  exact ⟨fun h' => C.rel.trans (C.rel.symm h) h', fun h' => C.rel.trans h h'⟩

/-- Boundary points on the same circle of the two smoothings lie on the same component of a
cobordism between them. -/
theorem rel_of_sameCircle (C : Cobordism O O') {i j : Fin k} (h : O.SameCircle O' i j) :
    C.rel.r (Sum.inl i) (Sum.inl j) := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ m : ℕ, C.rel.r (Sum.inl i) (Sum.inl ((O.turn O')^[m] i)) := by
    intro m
    induction m with
    | zero => exact C.rel.refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact C.rel.trans ih (C.rel.trans (C.rel_pair _) (C.rel_pair' _))
  rcases hn with rfl | rfl
  · exact key n
  · exact C.rel.trans (key n) (C.rel_pair _)

/-- The weights of the components of a cobordism inside a union `S` of components add up to
twice their number, minus twice the sum of their genera, minus the number of circles through
boundary points of `S`, minus the number of loops in `S`, minus the number of even boundary
points of `S`. -/
theorem sum_partWeight (C : Cobordism O O') (S : Finset (Port O O'))
    (hS : ∀ x ∈ S, ∀ y, C.rel.r x y → y ∈ S) :
    ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r =
      2 * ((S.image C.cls).card : ℤ) - 2 * ((∑ r ∈ S.image C.cls, r.sup C.genus : ℕ) : ℤ)
        - (((Finset.univ.filter fun i : Fin k => Sum.inl i ∈ S).image
            fun i => Finset.univ.filter (O.SameCircle O' i)).card : ℤ)
        - ((Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ S).card : ℤ)
        - ((Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ S).card : ℤ) := by
  have h1 := sum_card_image_filter_cls C.rel S hS Finset.univ (Sum.inl : Fin k → Port O O')
    (fun i => Finset.univ.filter (O.SameCircle O' i)) (fun b b' h => by
      have h' : b' ∈ Finset.univ.filter (O.SameCircle O' b') := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Smoothing.sameCircle_equivalence O O').refl b'
      rw [← h] at h'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
      exact C.rel_of_sameCircle h')
  have h2 := sum_card_image_filter_cls C.rel S hS Finset.univ
    (Sum.inr : O.Loop ⊕ O'.Loop → Port O O') id (fun b b' (h : b = b') => h ▸ C.rel.refl _)
  have h3 := sum_card_image_filter_cls C.rel S hS
    (Finset.univ.filter fun i : Fin k => Even (i : ℕ)) (Sum.inl : Fin k → Port O O') id
    (fun b b' (h : b = b') => h ▸ C.rel.refl _)
  simp only [Finset.image_id] at h2 h3
  simp only [Finset.filter_filter] at h3
  change ∑ c ∈ S.image C.cls, _ = _ at h1 h2 h3
  have hterm : ∀ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r =
      2 - 2 * ((r.sup C.genus : ℕ) : ℤ)
        - ((((Finset.univ.filter fun i : Fin k => Sum.inl i ∈ r).image
            fun i => Finset.univ.filter (O.SameCircle O' i)).card : ℕ) : ℤ)
        - (((Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ r).card : ℕ) : ℤ)
        - (((Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ r).card : ℕ) : ℤ) := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
    have hc := O.card_filter_eq_two_mul (fun i => (Sum.inl i : Port O O') ∈ C.cls x)
      (fun i hi => by
        rw [mem_cls] at hi ⊢
        exact C.rel.trans hi (C.rel_pair i))
    have hc' : pointCount (C.cls x) / 2 =
        (Finset.univ.filter fun i : Fin k => Even (i : ℕ) ∧ Sum.inl i ∈ C.cls x).card := by
      unfold pointCount
      rw [hc]
      simp only [and_comm]
      omega
    unfold partWeight circleCount
    rw [hc']
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Nat.cast_sum]
  rw [h1, h2, h3]
  ring

/-! ### The glued component -/

/-- A port of the stack lies on the glued component through `z` exactly when it is glued to
`z`. -/
theorem mem_glueCls (C : Cobordism O O') (C' : Cobordism O' O'') {z x : Mid O O' O''} :
    x ∈ C.glueCls C' z ↔ (C.glue C').r z x := by
  simp only [glueCls, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A port of the lower cobordism is recovered from its place in the stack. -/
theorem asLow_lowPort (p : Port O O') : asLow (lowPort O'' p) = some p := by
  rcases p with i | l | l <;> rfl

/-- A port of the upper cobordism is recovered from its place in the stack. -/
theorem asUp_upPort (p : Port O' O'') : asUp (upPort O p) = some p := by
  rcases p with i | l | l <;> rfl

/-- A port of the stack that comes from a port of the lower cobordism is its place in the
stack. -/
theorem eq_lowPort_of_mem_asLow {x : Mid O O' O''} {p : Port O O'} (h : p ∈ asLow x) :
    x = lowPort O'' p := by
  rcases x with i | l | l | l <;> simp only [asLow, Option.mem_def, Option.some.injEq,
    reduceCtorEq] at h <;> subst h <;> rfl

/-- A port of the stack that comes from a port of the upper cobordism is its place in the
stack. -/
theorem eq_upPort_of_mem_asUp {x : Mid O O' O''} {p : Port O' O''} (h : p ∈ asUp x) :
    x = upPort O p := by
  rcases x with i | l | l | l <;> simp only [asUp, Option.mem_def, Option.some.injEq,
    reduceCtorEq] at h <;> subst h <;> rfl

/-- Ports on one component of the lower cobordism are glued. -/
theorem glue_lowPort (C : Cobordism O O') (C' : Cobordism O' O'') {p q : Port O O'}
    (h : C.rel.r p q) : (C.glue C').r (lowPort O'' p) (lowPort O'' q) :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨p, asLow_lowPort p, q, asLow_lowPort q, h⟩)

/-- Ports on one component of the upper cobordism are glued. -/
theorem glue_upPort (C : Cobordism O O') (C' : Cobordism O' O'') {p q : Port O' O''}
    (h : C'.rel.r p q) : (C.glue C').r (upPort O p) (upPort O q) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨p, asUp_upPort p, q, asUp_upPort q, h⟩)

section Seam

variable (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'')

/-- The ports of the lower cobordism on a glued component form a union of components. -/
theorem lowPort_mem_glueCls {p q : Port O O'} (hp : lowPort O'' p ∈ C.glueCls C' z)
    (h : C.rel.r p q) : lowPort O'' q ∈ C.glueCls C' z := by
  rw [mem_glueCls] at hp ⊢
  exact (C.glue C').trans hp (C.glue_lowPort C' h)

/-- The ports of the upper cobordism on a glued component form a union of components. -/
theorem upPort_mem_glueCls {p q : Port O' O''} (hp : upPort O p ∈ C.glueCls C' z)
    (h : C'.rel.r p q) : upPort O q ∈ C.glueCls C' z := by
  rw [mem_glueCls] at hp ⊢
  exact (C.glue C').trans hp (C.glue_upPort C' h)

/-- The boundary points on a glued component are stable under the pairing of the bottom
smoothing. -/
theorem inl_pair_mem_glueCls (i : Fin k) (h : (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z) :
    (Sum.inl (O.pair i) : Mid O O' O'') ∈ C.glueCls C' z :=
  C.lowPort_mem_glueCls C' z (p := Sum.inl i) (q := Sum.inl (O.pair i)) h (C.rel_pair i)

/-- The boundary points on a glued component are stable under the pairing of the middle
smoothing. -/
theorem inl_pair'_mem_glueCls (i : Fin k) (h : (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z) :
    (Sum.inl (O'.pair i) : Mid O O' O'') ∈ C.glueCls C' z :=
  C.lowPort_mem_glueCls C' z (p := Sum.inl i) (q := Sum.inl (O'.pair i)) h (C.rel_pair' i)

/-- The boundary points on a glued component are stable under the pairing of the top
smoothing. -/
theorem inl_pair''_mem_glueCls (i : Fin k) (h : (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z) :
    (Sum.inl (O''.pair i) : Mid O O' O'') ∈ C.glueCls C' z :=
  C.upPort_mem_glueCls C' z (p := Sum.inl i) (q := Sum.inl (O''.pair i)) h (C'.rel_pair' i)

/-- The even boundary points on the glued component through `z`. -/
abbrev GluePoint : Type :=
  {i : Fin k // (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z ∧ Even (i : ℕ)}

/-- On the even boundary points of a glued component: follow an arc of the bottom smoothing,
then an arc of the middle one. -/
def lowTurn : Equiv.Perm (C.GluePoint C' z) :=
  Smoothing.evenTurn O O' (fun i => (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z)
    (C.inl_pair_mem_glueCls C' z) (C.inl_pair'_mem_glueCls C' z)

/-- On the even boundary points of a glued component: follow an arc of the middle smoothing,
then an arc of the top one. -/
def upTurn : Equiv.Perm (C.GluePoint C' z) :=
  Smoothing.evenTurn O' O'' (fun i => (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z)
    (C.inl_pair'_mem_glueCls C' z) (C.inl_pair''_mem_glueCls C' z)

/-- The vertices of the seam graph of a glued component: the components of the lower cobordism
and those of the upper cobordism it is made of, the orbits of its even boundary points under the
three pairings, and its middle loops. -/
abbrev SeamVertex : Type :=
  ({r // r ∈ (Finset.univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z).image C.cls} ⊕
      {r // r ∈ (Finset.univ.filter fun p => upPort O p ∈ C.glueCls C' z).image C'.cls}) ⊕
    (Quotient (Equiv.Perm.SameCycle.setoid (C.upTurn C' z) ⊔
        Equiv.Perm.SameCycle.setoid (C.lowTurn C' z)) ⊕
      {l : O'.Loop // (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z})

/-- The edges of the seam graph of a glued component: the circles of the bottom and the middle
smoothing, the circles of the middle and the top smoothing, and every middle loop twice. -/
abbrev SeamEdge : Type :=
  (Quotient (Equiv.Perm.SameCycle.setoid (C.lowTurn C' z)) ⊕
      Quotient (Equiv.Perm.SameCycle.setoid (C.upTurn C' z))) ⊕
    ({l : O'.Loop // (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z} ⊕
      {l : O'.Loop // (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z})

/-- The vertex of a component of the lower cobordism. -/
def vLow (p : Port O O') (hp : lowPort O'' p ∈ C.glueCls C' z) : C.SeamVertex C' z :=
  Sum.inl (Sum.inl ⟨C.cls p,
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)⟩)

/-- The vertex of a component of the upper cobordism. -/
def vUp (p : Port O' O'') (hp : upPort O p ∈ C.glueCls C' z) : C.SeamVertex C' z :=
  Sum.inl (Sum.inr ⟨C'.cls p,
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)⟩)

/-- The vertex of the orbit of an even boundary point. -/
def vOrb (x : C.GluePoint C' z) : C.SeamVertex C' z :=
  Sum.inr (Sum.inl (Quotient.mk _ x))

/-- The vertex of a middle loop. -/
def vMid (l : O'.Loop) (hl : (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z) :
    C.SeamVertex C' z :=
  Sum.inr (Sum.inr ⟨l, hl⟩)

variable {C C' z}

/-- Related ports of the lower cobordism give the same vertex. -/
theorem vLow_congr {p q : Port O O'} (hp : lowPort O'' p ∈ C.glueCls C' z)
    (hq : lowPort O'' q ∈ C.glueCls C' z) (h : C.rel.r p q) :
    C.vLow C' z p hp = C.vLow C' z q hq :=
  congrArg (fun r => Sum.inl (Sum.inl r)) (Subtype.ext (C.cls_eq_of_rel h))

/-- Related ports of the upper cobordism give the same vertex. -/
theorem vUp_congr {p q : Port O' O''} (hp : upPort O p ∈ C.glueCls C' z)
    (hq : upPort O q ∈ C.glueCls C' z) (h : C'.rel.r p q) :
    C.vUp C' z p hp = C.vUp C' z q hq :=
  congrArg (fun r => Sum.inl (Sum.inr r)) (Subtype.ext (C'.cls_eq_of_rel h))

/-- Even points on one cycle of the lower turn give the same orbit. -/
theorem vOrb_congr_low {x y : C.GluePoint C' z} (h : (C.lowTurn C' z).SameCycle x y) :
    C.vOrb C' z x = C.vOrb C' z y :=
  congrArg (fun r => Sum.inr (Sum.inl r)) (Quotient.sound
    ((le_sup_right : Equiv.Perm.SameCycle.setoid (C.lowTurn C' z) ≤ _) h))

/-- Even points on one cycle of the upper turn give the same orbit. -/
theorem vOrb_congr_up {x y : C.GluePoint C' z} (h : (C.upTurn C' z).SameCycle x y) :
    C.vOrb C' z x = C.vOrb C' z y :=
  congrArg (fun r => Sum.inr (Sum.inl r)) (Quotient.sound
    ((le_sup_left : Equiv.Perm.SameCycle.setoid (C.upTurn C' z) ≤ _) h))

/-- Even points on one cycle of the lower turn lie on one component of the lower cobordism. -/
theorem rel_of_sameCycle_lowTurn {x y : C.GluePoint C' z} (h : (C.lowTurn C' z).SameCycle x y) :
    C.rel.r (Sum.inl x.1) (Sum.inl y.1) :=
  C.rel_of_sameCircle ((Smoothing.sameCycle_evenTurn_iff O O' _ _ _ x y).1 h)

/-- Even points on one cycle of the upper turn lie on one component of the upper cobordism. -/
theorem rel_of_sameCycle_upTurn {x y : C.GluePoint C' z} (h : (C.upTurn C' z).SameCycle x y) :
    C'.rel.r (Sum.inl x.1) (Sum.inl y.1) :=
  C'.rel_of_sameCircle ((Smoothing.sameCycle_evenTurn_iff O' O'' _ _ _ x y).1 h)

variable (C C' z)

/-- The first end of an edge of the seam graph: the component of the lower or of the upper
cobordism that contains the circle or the loop. -/
def seamSrc : C.SeamEdge C' z → C.SeamVertex C' z
  | Sum.inl (Sum.inl q) =>
    Quotient.lift (fun x : C.GluePoint C' z => C.vLow C' z (Sum.inl x.1) x.2.1)
      (fun x y h => vLow_congr x.2.1 y.2.1 (rel_of_sameCycle_lowTurn h)) q
  | Sum.inl (Sum.inr q) =>
    Quotient.lift (fun x : C.GluePoint C' z => C.vUp C' z (Sum.inl x.1) x.2.1)
      (fun x y h => vUp_congr x.2.1 y.2.1 (rel_of_sameCycle_upTurn h)) q
  | Sum.inr (Sum.inl l) => C.vLow C' z (Sum.inr (Sum.inr l.1)) l.2
  | Sum.inr (Sum.inr l) => C.vUp C' z (Sum.inr (Sum.inl l.1)) l.2

/-- The second end of an edge of the seam graph: the orbit of the circle, or the middle loop. -/
def seamTgt : C.SeamEdge C' z → C.SeamVertex C' z
  | Sum.inl (Sum.inl q) =>
    Quotient.lift (fun x : C.GluePoint C' z => C.vOrb C' z x) (fun _ _ h => vOrb_congr_low h) q
  | Sum.inl (Sum.inr q) =>
    Quotient.lift (fun x : C.GluePoint C' z => C.vOrb C' z x) (fun _ _ h => vOrb_congr_up h) q
  | Sum.inr (Sum.inl l) => C.vMid C' z l.1 l.2
  | Sum.inr (Sum.inr l) => C.vMid C' z l.1 l.2

/-- Two vertices of the seam graph are joined by a chain of edges. -/
def SeamConn (u v : C.SeamVertex C' z) : Prop :=
  Relation.EqvGen (fun u v => ∃ e, C.seamSrc C' z e = u ∧ C.seamTgt C' z e = v) u v

variable {C C' z}

/-- The component of the lower cobordism through an even boundary point is joined to the orbit
of the point. -/
theorem seamConn_vLow_vOrb (x : C.GluePoint C' z) :
    C.SeamConn C' z (C.vLow C' z (Sum.inl x.1) x.2.1) (C.vOrb C' z x) :=
  Relation.EqvGen.rel _ _ ⟨Sum.inl (Sum.inl (Quotient.mk _ x)), rfl, rfl⟩

/-- The component of the upper cobordism through an even boundary point is joined to the orbit
of the point. -/
theorem seamConn_vUp_vOrb (x : C.GluePoint C' z) :
    C.SeamConn C' z (C.vUp C' z (Sum.inl x.1) x.2.1) (C.vOrb C' z x) :=
  Relation.EqvGen.rel _ _ ⟨Sum.inl (Sum.inr (Quotient.mk _ x)), rfl, rfl⟩

/-- The component of the lower cobordism through a middle loop is joined to the loop. -/
theorem seamConn_vLow_vMid (l : O'.Loop)
    (hl : (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z) :
    C.SeamConn C' z (C.vLow C' z (Sum.inr (Sum.inr l)) hl) (C.vMid C' z l hl) :=
  Relation.EqvGen.rel _ _ ⟨Sum.inr (Sum.inl ⟨l, hl⟩), rfl, rfl⟩

/-- The component of the upper cobordism through a middle loop is joined to the loop. -/
theorem seamConn_vUp_vMid (l : O'.Loop)
    (hl : (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z) :
    C.SeamConn C' z (C.vUp C' z (Sum.inr (Sum.inl l)) hl) (C.vMid C' z l hl) :=
  Relation.EqvGen.rel _ _ ⟨Sum.inr (Sum.inr ⟨l, hl⟩), rfl, rfl⟩

variable (C C' z)

/-- An even boundary point on the arc of the middle smoothing through a boundary point of the
glued component. -/
def evenRep (i : Fin k) (h : (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z) : C.GluePoint C' z :=
  if he : Even (i : ℕ) then ⟨i, h, he⟩
  else ⟨O'.pair i, C.inl_pair'_mem_glueCls C' z i h, (O'.even_pair_iff i).2 he⟩

/-- The vertex of the seam graph attached to a port of the glued component: the orbit of a
boundary point, the middle loop, or the component of a bottom or of a top loop. -/
def seamOf : (x : Mid O O' O'') → x ∈ C.glueCls C' z → C.SeamVertex C' z
  | Sum.inl i, h => C.vOrb C' z (C.evenRep C' z i h)
  | Sum.inr (Sum.inl l), h => C.vLow C' z (Sum.inr (Sum.inl l)) h
  | Sum.inr (Sum.inr (Sum.inl l)), h => C.vMid C' z l h
  | Sum.inr (Sum.inr (Sum.inr l)), h => C.vUp C' z (Sum.inr (Sum.inr l)) h

variable {C C' z}

/-- The vertex attached to a port of the lower cobordism is joined to its component. -/
theorem seamConn_seamOf_lowPort (p : Port O O') (hp : lowPort O'' p ∈ C.glueCls C' z) :
    C.SeamConn C' z (C.seamOf C' z (lowPort O'' p) hp) (C.vLow C' z p hp) := by
  rcases p with i | l | l
  · have h1 : C.vLow C' z (Sum.inl i) hp =
        C.vLow C' z (Sum.inl (C.evenRep C' z i hp).1) (C.evenRep C' z i hp).2.1 := by
      refine vLow_congr _ _ ?_
      unfold evenRep
      split_ifs
      · exact C.rel.refl _
      · exact C.rel_pair' i
    rw [h1]
    exact Relation.EqvGen.symm _ _ (seamConn_vLow_vOrb _)
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _ (seamConn_vLow_vMid l hp)

/-- The vertex attached to a port of the upper cobordism is joined to its component. -/
theorem seamConn_seamOf_upPort (p : Port O' O'') (hp : upPort O p ∈ C.glueCls C' z) :
    C.SeamConn C' z (C.seamOf C' z (upPort O p) hp) (C.vUp C' z p hp) := by
  rcases p with i | l | l
  · have h1 : C.vUp C' z (Sum.inl i) hp =
        C.vUp C' z (Sum.inl (C.evenRep C' z i hp).1) (C.evenRep C' z i hp).2.1 := by
      refine vUp_congr _ _ ?_
      unfold evenRep
      split_ifs
      · exact C'.rel.refl _
      · exact C'.rel_pair i
    rw [h1]
    exact Relation.EqvGen.symm _ _ (seamConn_vUp_vOrb _)
  · exact Relation.EqvGen.symm _ _ (seamConn_vUp_vMid l hp)
  · exact Relation.EqvGen.refl _

/-- The vertices attached to two glued ports are joined. -/
theorem seamConn_seamOf {x y : Mid O O' O''} (h : (C.glue C').r x y) :
    ∀ (hx : x ∈ C.glueCls C' z) (hy : y ∈ C.glueCls C' z),
      C.SeamConn C' z (C.seamOf C' z x hx) (C.seamOf C' z y hy) := by
  induction h with
  | rel x y hxy =>
    intro hx hy
    rcases hxy with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · obtain rfl := eq_lowPort_of_mem_asLow hp
      obtain rfl := eq_lowPort_of_mem_asLow hq
      refine Relation.EqvGen.trans _ _ _ (seamConn_seamOf_lowPort p hx) ?_
      rw [vLow_congr hx hy hpq]
      exact Relation.EqvGen.symm _ _ (seamConn_seamOf_lowPort q hy)
    · obtain rfl := eq_upPort_of_mem_asUp hp
      obtain rfl := eq_upPort_of_mem_asUp hq
      refine Relation.EqvGen.trans _ _ _ (seamConn_seamOf_upPort p hx) ?_
      rw [vUp_congr hx hy hpq]
      exact Relation.EqvGen.symm _ _ (seamConn_seamOf_upPort q hy)
  | refl x => exact fun _ _ => Relation.EqvGen.refl _
  | symm x y _ ih => exact fun hx hy => Relation.EqvGen.symm _ _ (ih hy hx)
  | trans x y w hxy _ ih ih' =>
    intro hx hw
    have hy : y ∈ C.glueCls C' z := by
      rw [mem_glueCls] at hx ⊢
      exact (C.glue C').trans hx hxy
    exact Relation.EqvGen.trans _ _ _ (ih hx hy) (ih' hy hw)

/-- Every vertex of the seam graph is joined to the vertex attached to a port. -/
theorem exists_seamConn_seamOf (u : C.SeamVertex C' z) :
    ∃ (x : Mid O O' O'') (hx : x ∈ C.glueCls C' z), C.SeamConn C' z u (C.seamOf C' z x hx) := by
  rcases u with (⟨r, hr⟩ | ⟨r, hr⟩) | (q | ⟨l, hl⟩)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    have hp' : lowPort O'' p ∈ C.glueCls C' z := (Finset.mem_filter.1 hp).2
    exact ⟨_, hp', Relation.EqvGen.symm _ _ (seamConn_seamOf_lowPort p hp')⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    have hp' : upPort O p ∈ C.glueCls C' z := (Finset.mem_filter.1 hp).2
    exact ⟨_, hp', Relation.EqvGen.symm _ _ (seamConn_seamOf_upPort p hp')⟩
  · induction q using Quotient.inductionOn with
    | _ x =>
      refine ⟨Sum.inl x.1, x.2.1, ?_⟩
      have h1 : C.evenRep C' z x.1 x.2.1 = x := by
        unfold evenRep
        rw [dif_pos x.2.2]
      change C.SeamConn C' z (C.vOrb C' z x) (C.vOrb C' z (C.evenRep C' z x.1 x.2.1))
      rw [h1]
      exact Relation.EqvGen.refl _
  · exact ⟨_, hl, Relation.EqvGen.refl _⟩

/-- The seam graph of a glued component is connected. -/
theorem seamConn_all (u v : C.SeamVertex C' z) : C.SeamConn C' z u v := by
  obtain ⟨x, hx, hu⟩ := exists_seamConn_seamOf u
  obtain ⟨y, hy, hv⟩ := exists_seamConn_seamOf v
  have hxy : (C.glue C').r x y :=
    (C.glue C').trans ((C.glue C').symm ((mem_glueCls C C').1 hx)) ((mem_glueCls C C').1 hy)
  exact Relation.EqvGen.trans _ _ _ hu
    (Relation.EqvGen.trans _ _ _ (seamConn_seamOf hxy hx hy) (Relation.EqvGen.symm _ _ hv))

end Seam

/-! ### The genus of a glued component -/

/-- In the seam graph of a glued component, the components of the two cobordisms and the orbits
of the boundary points are at most one more than the seam circles and the middle loops. -/
theorem card_pieces_add_card_orbits_le (C : Cobordism O O') (C' : Cobordism O' O'')
    (z : Mid O O' O'') :
    ((Finset.univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z).image C.cls).card +
        ((Finset.univ.filter fun p => upPort O p ∈ C.glueCls C' z).image C'.cls).card +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (C.upTurn C' z) ⊔
          Equiv.Perm.SameCycle.setoid (C.lowTurn C' z))) ≤
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (C.lowTurn C' z))) +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (C.upTurn C' z))) +
        (Finset.univ.filter fun l : O'.Loop =>
          (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ C.glueCls C' z).card + 1 := by
  have h := card_le_card_add_one_of_connected (C.seamSrc C' z) (C.seamTgt C' z)
    (fun u v => seamConn_all u v)
  simp only [Nat.card_sum] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe,
    Nat.card_eq_fintype_card (α := {l : O'.Loop // _}), Fintype.card_subtype] at h
  omega

/-- The place of a boundary point of the lower cobordism in the stack. -/
theorem lowPort_inl (i : Fin k) : lowPort O'' (Sum.inl i : Port O O') = Sum.inl i := rfl

/-- The place of a bottom loop of the lower cobordism in the stack. -/
theorem lowPort_inr_inl (l : O.Loop) :
    lowPort O'' (Sum.inr (Sum.inl l) : Port O O') = Sum.inr (Sum.inl l) := rfl

/-- The place of a top loop of the lower cobordism in the stack. -/
theorem lowPort_inr_inr (l : O'.Loop) :
    lowPort O'' (Sum.inr (Sum.inr l) : Port O O') = Sum.inr (Sum.inr (Sum.inl l)) := rfl

/-- The place of a boundary point of the upper cobordism in the stack. -/
theorem upPort_inl (i : Fin k) : upPort O (Sum.inl i : Port O' O'') = Sum.inl i := rfl

/-- The place of a bottom loop of the upper cobordism in the stack. -/
theorem upPort_inr_inl (l : O'.Loop) :
    upPort O (Sum.inr (Sum.inl l) : Port O' O'') = Sum.inr (Sum.inr (Sum.inl l)) := rfl

/-- The place of a top loop of the upper cobordism in the stack. -/
theorem upPort_inr_inr (l : O''.Loop) :
    upPort O (Sum.inr (Sum.inr l) : Port O' O'') = Sum.inr (Sum.inr (Sum.inr l)) := rfl

/-- The place of a boundary point of the composite in the stack. -/
theorem keepPort_inl (i : Fin k) : keepPort O' (Sum.inl i : Port O O'') = Sum.inl i := rfl

/-- The place of a bottom loop of the composite in the stack. -/
theorem keepPort_inr_inl (l : O.Loop) :
    keepPort O' (Sum.inr (Sum.inl l) : Port O O'') = Sum.inr (Sum.inl l) := rfl

/-- The place of a top loop of the composite in the stack. -/
theorem keepPort_inr_inr (l : O''.Loop) :
    keepPort O' (Sum.inr (Sum.inr l) : Port O O'') = Sum.inr (Sum.inr (Sum.inr l)) := rfl

/-- The boundary circles of the composite that lie on a set `K` of ports of the stack: the
circles of the bottom and the top smoothing through boundary points of `K`, the bottom loops and
the top loops in `K`. -/
theorem circleCount_keepPort (K : Finset (Mid O O' O'')) :
    circleCount O O'' (Finset.univ.filter fun x => keepPort O' x ∈ K) =
      ((Finset.univ.filter fun i : Fin k => (Sum.inl i : Mid O O' O'') ∈ K).image
          fun i => Finset.univ.filter (O.SameCircle O'' i)).card +
        ((Finset.univ.filter fun l : O.Loop => (Sum.inr (Sum.inl l) : Mid O O' O'') ∈ K).card +
          (Finset.univ.filter fun l : O''.Loop =>
            (Sum.inr (Sum.inr (Sum.inr l)) : Mid O O' O'') ∈ K).card) := by
  unfold circleCount
  rw [card_filter_sum]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, keepPort_inl, keepPort_inr_inl,
    keepPort_inr_inr]

/-- The loops of the lower cobordism on a set `K` of ports of the stack: the bottom loops and the
middle loops in `K`. -/
theorem card_loops_lowPort (K : Finset (Mid O O' O'')) :
    (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop =>
        Sum.inr l ∈ Finset.univ.filter fun p => lowPort O'' p ∈ K).card =
      (Finset.univ.filter fun l : O.Loop => (Sum.inr (Sum.inl l) : Mid O O' O'') ∈ K).card +
        (Finset.univ.filter fun l : O'.Loop =>
          (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ K).card := by
  rw [card_filter_sum]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lowPort_inr_inl, lowPort_inr_inr]

/-- The loops of the upper cobordism on a set `K` of ports of the stack: the middle loops and the
top loops in `K`. -/
theorem card_loops_upPort (K : Finset (Mid O O' O'')) :
    (Finset.univ.filter fun l : O'.Loop ⊕ O''.Loop =>
        Sum.inr l ∈ Finset.univ.filter fun p => upPort O p ∈ K).card =
      (Finset.univ.filter fun l : O'.Loop =>
          (Sum.inr (Sum.inr (Sum.inl l)) : Mid O O' O'') ∈ K).card +
        (Finset.univ.filter fun l : O''.Loop =>
          (Sum.inr (Sum.inr (Sum.inr l)) : Mid O O' O'') ∈ K).card := by
  rw [card_filter_sum]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, upPort_inr_inl, upPort_inr_inr]

/-- The arithmetic behind the genus of a glued component: the genus formula of the three
pairings and the connectivity of the seam graph make the defect an even natural number. -/
theorem exists_two_mul_eq_defect (P₁ P₂ G₁ G₂ cl cu cn a L b n g ρ : ℕ)
    (hg : cu + cl + cn + 2 * g = n + 2 * ρ) (hs : P₁ + P₂ + ρ ≤ cl + cu + L + 1) :
    ∃ m : ℕ, (2 - ((cn + (a + b) : ℕ) : ℤ) - (n : ℤ) -
      ((2 * (P₁ : ℤ) - 2 * (G₁ : ℤ) - (cl : ℤ) - ((a + L : ℕ) : ℤ) - (n : ℤ)) +
        (2 * (P₂ : ℤ) - 2 * (G₂ : ℤ) - (cu : ℤ) - ((L + b : ℕ) : ℤ) - (n : ℤ)))) = 2 * (m : ℤ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
  exact ⟨G₁ + G₂ + g + d, by push_cast; omega⟩

/-- **The genus of a glued component is a natural number.**  For the component `K` of the stack
of two cobordisms through a port `z`, the number `2 - (boundary circles of K) - (half the number
of boundary points of K) - (sum of the weights of the pieces of K)` is even and non-negative: it
is twice the genus that `glueGenus` attaches to `K`. -/
theorem two_mul_glueGenus (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'') :
    (2 * C.glueGenus C' (C.glueCls C' z) : Int) =
      2 - circleCount O O'' (Finset.univ.filter fun x => keepPort O' x ∈ C.glueCls C' z)
        - (pointCount (C.glueCls C' z) / 2 : Nat) - C.glueWeight C' (C.glueCls C' z) := by
  suffices h : ∃ m : ℕ, (2 - (circleCount O O''
      (Finset.univ.filter fun x => keepPort O' x ∈ C.glueCls C' z) : ℤ)
        - (pointCount (C.glueCls C' z) / 2 : ℕ) - C.glueWeight C' (C.glueCls C' z)) =
      2 * (m : ℤ) by
    obtain ⟨m, hm⟩ := h
    unfold glueGenus
    omega
  -- the genus formula for the three pairings on the even boundary points
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus (C.upTurn C' z) (C.lowTurn C' z)
  have hmul : C.upTurn C' z * C.lowTurn C' z =
      Smoothing.evenTurn O O'' (fun i => (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z)
        (C.inl_pair_mem_glueCls C' z) (C.inl_pair''_mem_glueCls C' z) :=
    Smoothing.evenTurn_mul O O' O'' _ _ _ _
  rw [hmul] at hg
  have hcl : ((Finset.univ.filter fun i : Fin k =>
      (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z).image
        fun i => Finset.univ.filter (O.SameCircle O' i)).card =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (C.lowTurn C' z))) :=
    Smoothing.card_image_sameCircle O O' _ _ _
  have hcu : ((Finset.univ.filter fun i : Fin k =>
      (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z).image
        fun i => Finset.univ.filter (O'.SameCircle O'' i)).card =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (C.upTurn C' z))) :=
    Smoothing.card_image_sameCircle O' O'' _ _ _
  have hcn := Smoothing.card_image_sameCircle O O''
    (fun i => (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z)
    (C.inl_pair_mem_glueCls C' z) (C.inl_pair''_mem_glueCls C' z)
  have hn : Nat.card (C.GluePoint C' z) = (Finset.univ.filter fun i : Fin k =>
      Even (i : ℕ) ∧ (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [and_comm]
  have hpc : pointCount (C.glueCls C' z) / 2 = (Finset.univ.filter fun i : Fin k =>
      Even (i : ℕ) ∧ (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z).card := by
    have := O.card_filter_eq_two_mul (fun i => (Sum.inl i : Mid O O' O'') ∈ C.glueCls C' z)
      (C.inl_pair_mem_glueCls C' z)
    unfold pointCount
    rw [this]
    simp only [and_comm]
    omega
  -- the connectivity of the seam graph
  have hseam := card_pieces_add_card_orbits_le C C' z
  -- the weights of the pieces
  have hWl := C.sum_partWeight (Finset.univ.filter fun p => lowPort O'' p ∈ C.glueCls C' z)
    (fun x hx y hxy => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, C.lowPort_mem_glueCls C' z hx.2 hxy⟩)
  have hWu := C'.sum_partWeight (Finset.univ.filter fun p => upPort O p ∈ C.glueCls C' z)
    (fun x hx y hxy => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, C.upPort_mem_glueCls C' z hx.2 hxy⟩)
  rw [card_loops_lowPort] at hWl
  rw [card_loops_upPort] at hWu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lowPort_inl, upPort_inl] at hWl hWu
  rw [hcl] at hWl
  rw [hcu] at hWu
  rw [circleCount_keepPort, hcn, hpc]
  unfold glueWeight
  rw [hWl, hWu, ← hn]
  exact exists_two_mul_eq_defect _ _ _ _ _ _ _ _ _ _ _ g _ hg (by omega)

/-- The ports of the composite on the component through `x`: those whose place in the stack lies
on the glued component through `x`. -/
theorem cls_comp (C : Cobordism O O') (C' : Cobordism O' O'') (x : Port O O'') :
    (C.comp C').cls x =
      Finset.univ.filter fun y => keepPort O' y ∈ C.glueCls C' (keepPort O' x) := by
  ext y
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, mem_glueCls]
  exact Iff.rfl

/-- **The weight is additive under composition**: the weight of a component of the composite is
the sum of the weights of the components of the two cobordisms it is made of. -/
theorem weight_comp (C : Cobordism O O') (C' : Cobordism O' O'') (x : Port O O'') :
    (C.comp C').weight x = C.glueWeight C' (C.glueCls C' (keepPort O' x)) := by
  have h := C.two_mul_glueGenus C' (keepPort O' x)
  have hp : pointCount (Finset.univ.filter fun y => keepPort O' y ∈ C.glueCls C' (keepPort O' x)) =
      pointCount (C.glueCls C' (keepPort O' x)) := by
    unfold pointCount
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, keepPort_inl]
  unfold weight partWeight
  rw [cls_comp, hp]
  change (2 : ℤ) - 2 * ((C.glueGenus C' (C.glueCls C' (keepPort O' x)) : ℕ) : ℤ) - _ - _ = _
  omega

end Cobordism

end BarNatan
