/-
Counting strands when strands are pulled straight through crossings or moved across a triangle.
-/
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.FirstReturn

/-!
# Counting strands under the operations of the Reidemeister moves

The Reidemeister moves on diagram codes erase crossings, the strands being pulled straight through
them, or carry the arcs along by an exchange of passages at a triangle.  This file proves that
these operations keep the number of components.  It is written below the file that defines the
moves, so that the tests of the moves can use it: pulling strands straight is described here by
the equations that determine it (`Diagram.PD.IsStraightening`), and the exchange at a triangle by
its six transpositions.

## Main results

* `Equiv.Perm.card_cycles_mul_swap_conj`, `Diagram.numCycles_mul_swap_conj`: conjugating the arc
  pairing by a transposition that joins the two ends of a strand at a crossing turns these two
  darts into fixed points of the passage along the strands, unless the strand closes up.
* `Diagram.PD.IsStraightening.apply_of_mem`, `Diagram.PD.IsStraightening.numCycles_add`: the arcs
  after strands are pulled straight, and the count of the cycles of the passage along them.
* `Diagram.PD.IsStraightening.numComponents_eq`: erasing the crossings of a list without
  repetitions keeps the number of components.
* `Diagram.PD.numCrossings_eq_add_length`: erasing crossings lowers their number by the length of
  the list.
* `Diagram.PD.numComponents_conjEdge_triangle`: the exchange of passages at a triangle keeps the
  number of components.
-/

open Equiv

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α] [Finite α]

/-- Let `e` and `o` be involutions without fixed points and let `v` be the partner under `e` of
`o a`.  If `v ≠ a`, then conjugating `e` by the transposition of `a` and `v` makes `a` and `o a`
fixed points of the product with `o`, and the number of cycles of `o * e` goes up by two. -/
theorem card_cycles_mul_swap_conj {o e : Perm α} (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x)
    (ho : ∀ x, o (o x) = x) (hone : ∀ x, o x ≠ x) (a : α) (h : e (o a) ≠ a) :
    Nat.card (Quotient (SameCycle.setoid (o * (swap a (e (o a)) * e * swap a (e (o a)))))) =
      Nat.card (Quotient (SameCycle.setoid (o * e))) + 2 := by
  set b := o a with hb
  set v := e b with hv
  have hba : b ≠ a := hone a
  have hvb : v ≠ b := hne b
  have hova : o v ≠ b := by
    intro h'
    apply h
    have : o (o v) = o b := congrArg o h'
    rw [ho, hb, ho] at this
    exact this
  -- first step: multiply `o * e` on the left by the transposition of `b` and its image
  have h1 : o * swap a v * e = swap b (o v) * (o * e) := by
    rw [← mul_assoc]
    congr 1
    rw [hb, swap_mul_eq_mul_swap]
    simp
  have hs1 : (o * e).SameCycle b (o v) := by
    have : (o * e) b = o v := rfl
    rw [← this]
    exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  have c1 := card_cycles_swap_mul_of_sameCycle (o * e) hs1 (Ne.symm hova)
  rw [← h1] at c1
  -- second step: multiply on the right by the transposition of `a` and `v`
  have hg : (o * swap a v * e) v = a := by
    simp only [Perm.mul_apply, hv, he]
    rw [swap_apply_of_ne_of_ne hba (Ne.symm hvb), hb, ho]
  have hs2 : (o * swap a v * e).SameCycle a v := by
    have : (o * swap a v * e).SameCycle v ((o * swap a v * e) v) :=
      sameCycle_apply_right.2 (SameCycle.refl _ _)
    rw [hg] at this
    exact this.symm
  have c2 := card_cycles_mul_swap_of_sameCycle (o * swap a v * e) hs2 (Ne.symm h)
  have h2 : o * (swap a v * e * swap a v) = o * swap a v * e * swap a v := by
    simp only [mul_assoc]
  rw [h2, c2, c1]

end Equiv.Perm

namespace Diagram

/-! ### Conjugating a pairing by a transposition -/

section SwapConj

variable {α : Type*} [DecidableEq α]

/-- A pairing conjugated by a transposition is a pairing. -/
theorem swap_conj_involutive {e : α → α} (he : Function.Involutive e) (u v : α) :
    Function.Involutive (⇑(swap u v) ∘ e ∘ ⇑(swap u v)) := by
  intro d
  have he' : ∀ x, e (e x) = x := he
  simp only [Function.comp_apply, swap_apply_self, he']

/-- A map without fixed points conjugated by a transposition has no fixed points. -/
theorem swap_conj_ne {e : α → α} (hne : ∀ x, e x ≠ x) (u v d : α) :
    (⇑(swap u v) ∘ e ∘ ⇑(swap u v)) d ≠ d := by
  intro h
  apply hne (swap u v d)
  have h' := congrArg (swap u v) h
  simpa only [Function.comp_apply, swap_apply_self] using h'

/-- Conjugating a pairing `e` by the transposition of `a` and the partner of `b` makes `b` the
partner of `a`. -/
theorem swap_conj_left {e : α → α} (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {a b : α}
    (hab : a ≠ b) : (⇑(swap a (e b)) ∘ e ∘ ⇑(swap a (e b))) a = b := by
  have he' : ∀ x, e (e x) = x := he
  simp only [Function.comp_apply, swap_apply_left, he']
  exact swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm (hne b))

/-- Conjugating a pairing `e` by the transposition of `a` and the partner of `b` makes `a` the
partner of `b`. -/
theorem swap_conj_right {e : α → α} (hne : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) :
    (⇑(swap a (e b)) ∘ e ∘ ⇑(swap a (e b))) b = a := by
  simp only [Function.comp_apply]
  rw [swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm (hne b)), swap_apply_right]

/-- A pair of `e` that does not meet `a` and `b` stays a pair when `e` is conjugated by the
transposition of `a` and the partner of `b`. -/
theorem swap_conj_of_pair {e : α → α} (he : Function.Involutive e) {a b g g' : α}
    (hg : e g = g') (h1 : g ≠ a) (h2 : g' ≠ a) (h3 : g ≠ b) (h4 : g' ≠ b) :
    (⇑(swap a (e b)) ∘ e ∘ ⇑(swap a (e b))) g = g' := by
  have h5 : g ≠ e b := fun h => h4 (by rw [← hg, h, he b])
  have h6 : g' ≠ e b := fun h => h3 (by rw [← he g, hg, h, he b])
  simp only [Function.comp_apply]
  rw [swap_apply_of_ne_of_ne h1 h5, hg, swap_apply_of_ne_of_ne h2 h6]

/-- If `a` and `b` are partners under the pairing `e`, conjugating `e` by the transposition of
`a` and the partner of `b` changes nothing. -/
theorem swap_conj_eq_self {e : α → α} (he : Function.Involutive e) {a b : α} (h : e a = b) :
    ⇑(swap a (e b)) ∘ e ∘ ⇑(swap a (e b)) = e := by
  have hb : e b = a := by rw [← h, he a]
  funext d
  simp only [Function.comp_apply, hb, swap_self, Equiv.refl_apply]

/-- Let `o` and `e` be pairings without fixed points, and conjugate `e` by the transposition of
`a` and the partner under `e` of `o a`, which makes `a` and `o a` partners.  If they were not
partners under `e`, the permutation `o` after `e` gains the two fixed points `a` and `o a`, so
its number of cycles goes up by two; if they were partners, nothing changes. -/
theorem numCycles_mul_swap_conj [Fintype α] (o : Perm α) (ho : ∀ x, o (o x) = x)
    (hone : ∀ x, o x ≠ x) {e : α → α} (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) (a : α) :
    numCycles (o * Function.Involutive.toPerm (⇑(swap a (e (o a))) ∘ e ∘ ⇑(swap a (e (o a))))
        (swap_conj_involutive he _ _)) + 2 * (if e a = o a then 1 else 0) =
      numCycles (o * Function.Involutive.toPerm e he) + 2 := by
  by_cases h : e a = o a
  · rw [if_pos h]
    have : Function.Involutive.toPerm (⇑(swap a (e (o a))) ∘ e ∘ ⇑(swap a (e (o a))))
        (swap_conj_involutive he _ _) = Function.Involutive.toPerm e he := by
      ext d
      exact congrFun (swap_conj_eq_self he h) d
    rw [this]
  · rw [if_neg h]
    have h' : Function.Involutive.toPerm e he (o a) ≠ a := by
      intro hh
      apply h
      have : e (e (o a)) = e a := congrArg e hh
      rw [he] at this
      exact this.symm
    have hperm : Function.Involutive.toPerm (⇑(swap a (e (o a))) ∘ e ∘ ⇑(swap a (e (o a))))
        (swap_conj_involutive he _ _) =
        swap a (Function.Involutive.toPerm e he (o a)) * Function.Involutive.toPerm e he *
          swap a (Function.Involutive.toPerm e he (o a)) := by
      ext d
      rfl
    rw [hperm, numCycles_eq_natCard, numCycles_eq_natCard,
      Equiv.Perm.card_cycles_mul_swap_conj (fun x => he x) hne ho hone a h']

end SwapConj

/-- Let `ι` be an injective map that intertwines a permutation `σ` with a permutation `g` of a
larger type, and suppose that `g` fixes every point outside the range of `ι`.  Then `g` has as
many cycles as `σ`, plus one for each point outside the range. -/
theorem numCycles_eq_add_card_not_range {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (σ : Perm Y) (g : Perm X) (ι : Y → X) (hι : Function.Injective ι)
    (h : ∀ y, g (ι y) = ι (σ y)) (hfix : ∀ x, x ∉ Set.range ι → g x = x) :
    numCycles g = numCycles σ + Nat.card {x : X // x ∉ Set.range ι} := by
  have hpow : ∀ (n : ℕ) (y : Y), (g ^ n) (ι y) = ι ((σ ^ n) y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ, Perm.mul_apply, h, ih, pow_succ, Perm.mul_apply]
  have hs : ∀ a b, (Perm.SameCycle.setoid σ) a b ↔ (Perm.SameCycle.setoid g) (ι a) (ι b) := by
    intro a b
    constructor
    · intro hab
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hab
      exact ⟨(n : ℤ), by rw [zpow_natCast, hpow, hn]⟩
    · intro hab
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hab
      rw [hpow] at hn
      exact ⟨(n : ℤ), by rw [zpow_natCast]; exact hι hn⟩
  rw [numCycles_eq_natCard, numCycles_eq_natCard,
    Setoid.card_quotient_eq_add_card_not_range _ _ ι hs]
  congr 1
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun x : {x : X // x ∉ Set.range ι} =>
      (⟨Quotient.mk _ x.1, fun y hq => x.2 ⟨y, by
        have hxy : g.SameCycle x.1 (ι y) := Quotient.exact hq
        exact (hxy.eq_of_left (hfix x.1 x.2)).symm⟩⟩ :
        {q : Quotient (Perm.SameCycle.setoid g) // ∀ y, q ≠ Quotient.mk _ (ι y)})) ⟨?_, ?_⟩)
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ hq
    have hxx : g.SameCycle x x' := Quotient.exact (congrArg Subtype.val hq)
    exact Subtype.ext (hxx.eq_of_left (hfix x hx))
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨⟨x, ?_⟩, rfl⟩
      rintro ⟨y, rfl⟩
      exact hq y rfl

namespace PD

/-! ### Relabelling darts -/

/-- Darts with different labels are different. -/
theorem dart_ne_of_snd_ne {D : PD} {c c' : D.Crossing} {i j : ZMod 4} (hij : i ≠ j) :
    ((c, i) : D.Dart) ≠ (c', j) :=
  fun h => hij (congrArg Prod.snd h)

/-- The darts at the crossings of a list without repetitions: four for each entry. -/
theorem card_darts_mem (D : PD) {cs : List D.Crossing} (hcs : cs.Nodup) :
    Nat.card {d : D.Dart // d.1 ∈ cs} = 4 * cs.length := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun d : D.Dart => d.1 ∈ cs) = cs.toFinset ×ˢ Finset.univ := by
    ext d
    simp
  rw [this, Finset.card_product, List.toFinset_card_of_nodup hcs, Finset.card_univ, ZMod.card,
    mul_comm]

variable {D' D : PD} {cs : List D'.Crossing}

/-- The map of the darts of a diagram into the darts of a second diagram given by a map `f` of
the crossings and rotations `r` of the labels of the darts at each crossing. -/
def relabelDart (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) : D'.Dart :=
  (f d.1, d.2 + r d.1)

/-- The map of darts given by an injective map of the crossings is injective. -/
theorem relabelDart_injective {f : D.Crossing → D'.Crossing} (hf : Function.Injective f)
    (r : D.Crossing → ZMod 4) : Function.Injective (relabelDart f r) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have h1 : x = y := hf (congrArg Prod.fst h)
  subst h1
  have h2 : i + r x = j + r x := congrArg Prod.snd h
  rw [add_right_cancel h2]

/-- The map of darts given by a map of the crossings and rotations of the labels carries opposite
darts to opposite darts. -/
theorem opp_relabelDart (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) :
    D'.opp (relabelDart f r d) = relabelDart f r (D.opp d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- The map of darts given by a map of the crossings and rotations of the labels carries the next
dart counterclockwise to the next dart counterclockwise. -/
theorem rot_relabelDart (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) :
    D'.rot (relabelDart f r d) = relabelDart f r (D.rot d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- If the crossings of a list are exactly those missed by `f`, the darts in the range of the
map of darts given by `f` are the darts at the crossings outside the list. -/
theorem mem_range_relabelDart_iff {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hmem : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b) (d' : D'.Dart) :
    d' ∈ Set.range (relabelDart f r) ↔ d'.1 ∉ cs := by
  constructor
  · rintro ⟨d, rfl⟩ hd
    exact (hmem _).1 hd d.1 rfl
  · intro hd
    have : ∃ x, f x = d'.1 := by
      by_contra hcon
      exact hd ((hmem _).2 fun x hx => hcon ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := this
    exact ⟨(x, d'.2 - r x), Prod.ext hx (sub_add_cancel _ _)⟩

/-- If an injective map of the crossings of `D` into those of `D'` misses exactly the crossings
of a list without repetitions, then `D'` has as many crossings as `D` and the list together. -/
theorem numCrossings_eq_add_length {f : D.Crossing → D'.Crossing} (hcs : cs.Nodup)
    (hf : Function.Injective f) (hmem : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b) :
    D'.numCrossings = D.numCrossings + cs.length := by
  classical
  have h1 : (Finset.univ.image f) = Finset.univ \ cs.toFinset := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨x, rfl⟩ hb
      exact (hmem _).1 hb x rfl
    · intro hb
      by_contra hcon
      exact hb ((hmem b).2 fun x hx => hcon ⟨x, hx⟩)
  have h2 := congrArg Finset.card h1
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup hcs] at h2
  have h3 : cs.length ≤ D'.numCrossings := by
    have := hcs.length_le_card
    rwa [Fintype.card_fin] at this
  omega

/-! ### Pulling strands straight -/

/-- The operation `T` is the cutting of a pair out of a pairing, the maps `S cs` are the arcs of
the diagram `D` after the strands through the crossings of the list `cs` have been pulled
straight, and `n cs` is the number of strands that close up on the way: `T e a b` is `e`
conjugated by the transposition of `a` and the partner of `b`; `S []` is the arc pairing, and
`S (c :: cs)` is `S cs` with the pairs `(c, 0)`, `(c, 2)` and `(c, 1)`, `(c, 3)` cut out one
after the other; `n` counts, at each step, the pairs that were pairs already.  These equations
determine `T`, `S` and `n`; the predicate lets results on erased crossings be stated in files
that come before the definition of the Reidemeister moves. -/
structure IsStraightening (D : PD)
    (T : (D.Dart → D.Dart) → D.Dart → D.Dart → D.Dart → D.Dart)
    (S : List D.Crossing → D.Dart → D.Dart) (n : List D.Crossing → ℕ) : Prop where
  /-- Cutting out a pair is conjugation by a transposition. -/
  cut : ∀ e a b d, T e a b d = swap a (e b) (e (swap a (e b) d))
  /-- With no crossing listed, the arcs are those of the diagram. -/
  nil : S [] = D.edge
  /-- At a listed crossing the two ends of each strand are cut out. -/
  cons : ∀ c cs, S (c :: cs) = T (T (S cs) (c, 0) (c, 2)) (c, 1) (c, 3)
  /-- With no crossing listed, no strand closes up. -/
  count_nil : n [] = 0
  /-- A strand closes up when its two ends at the crossing were joined by an arc already. -/
  count_cons : ∀ c cs, n (c :: cs) = n cs + (if S cs (c, 0) = (c, 2) then 1 else 0) +
    (if T (S cs) (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0)

namespace IsStraightening

variable {D : PD} {T : (D.Dart → D.Dart) → D.Dart → D.Dart → D.Dart → D.Dart}
  {S : List D.Crossing → D.Dart → D.Dart} {n : List D.Crossing → ℕ}

/-- Cutting a pair out of a pairing, as a conjugation by a transposition. -/
theorem cut_eq (h : IsStraightening D T S n) (e : D.Dart → D.Dart) (a b : D.Dart) :
    T e a b = ⇑(swap a (e b)) ∘ e ∘ ⇑(swap a (e b)) :=
  funext (h.cut e a b)

/-- The arcs after strands are pulled straight, in terms of two conjugations. -/
theorem cons_eq (h : IsStraightening D T S n) (c : D.Crossing) (cs : List D.Crossing) :
    S (c :: cs) = ⇑(swap ((c, 1) : D.Dart) ((⇑(swap ((c, 0) : D.Dart) (S cs (c, 2))) ∘ S cs ∘
        ⇑(swap ((c, 0) : D.Dart) (S cs (c, 2)))) (c, 3))) ∘
      (⇑(swap ((c, 0) : D.Dart) (S cs (c, 2))) ∘ S cs ∘ ⇑(swap ((c, 0) : D.Dart) (S cs (c, 2)))) ∘
      ⇑(swap ((c, 1) : D.Dart) ((⇑(swap ((c, 0) : D.Dart) (S cs (c, 2))) ∘ S cs ∘
        ⇑(swap ((c, 0) : D.Dart) (S cs (c, 2)))) (c, 3))) := by
  rw [h.cons, h.cut_eq, h.cut_eq]

/-- The arcs of a diagram with some strands pulled straight pair the darts. -/
theorem involutive (h : IsStraightening D T S n) (cs : List D.Crossing) :
    Function.Involutive (S cs) := by
  induction cs with
  | nil =>
    rw [h.nil]
    exact D.edge_edge
  | cons c cs ih =>
    rw [h.cons_eq]
    exact swap_conj_involutive (swap_conj_involutive ih _ _) _ _

/-- After strands are pulled straight no dart is joined to itself. -/
theorem apply_ne (h : IsStraightening D T S n) (cs : List D.Crossing) (d : D.Dart) :
    S cs d ≠ d := by
  induction cs generalizing d with
  | nil =>
    rw [h.nil]
    exact D.edge_ne d
  | cons c cs ih =>
    rw [h.cons_eq]
    exact swap_conj_ne (fun x => swap_conj_ne ih _ _ x) _ _ d

/-- After the strands through the crossings of a list are pulled straight, the two ends of each
strand at such a crossing are joined to each other. -/
theorem apply_of_mem (h : IsStraightening D T S n) {cs : List D.Crossing} {c : D.Crossing}
    (hc : c ∈ cs) (i : ZMod 4) : S cs (c, i) = (c, i + 2) := by
  induction cs with
  | nil => exact absurd hc (by simp)
  | cons c₀ cs ih =>
    have he := h.involutive cs
    have hne := h.apply_ne cs
    have h02 : ((c₀, 0) : D.Dart) ≠ (c₀, 2) := dart_ne_of_snd_ne (by decide)
    have h13 : ((c₀, 1) : D.Dart) ≠ (c₀, 3) := dart_ne_of_snd_ne (by decide)
    rw [h.cons_eq]
    generalize hE : (⇑(swap ((c₀, 0) : D.Dart) (S cs (c₀, 2))) ∘ S cs ∘
      ⇑(swap ((c₀, 0) : D.Dart) (S cs (c₀, 2)))) = E
    have he₁ : Function.Involutive E := hE ▸ swap_conj_involutive he _ _
    have hne₁ : ∀ x, E x ≠ x := fun x => hE ▸ swap_conj_ne hne _ _ x
    have hL₁ : E (c₀, 0) = (c₀, 2) := hE ▸ swap_conj_left he hne h02
    have hR₁ : E (c₀, 2) = (c₀, 0) := hE ▸ swap_conj_right hne h02
    by_cases hcc : c = c₀
    · subst hcc
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
        (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i
      rcases hi with rfl | rfl | rfl | rfl
      · exact swap_conj_of_pair he₁ hL₁ (dart_ne_of_snd_ne (by decide))
          (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
          (dart_ne_of_snd_ne (by decide))
      · exact swap_conj_left he₁ hne₁ h13
      · exact swap_conj_of_pair he₁ hR₁ (dart_ne_of_snd_ne (by decide))
          (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
          (dart_ne_of_snd_ne (by decide))
      · exact swap_conj_right hne₁ h13
    · have hc' : c ∈ cs := by
        rcases List.mem_cons.mp hc with h' | h'
        · exact absurd h' hcc
        · exact h'
      have hx : ∀ (m k : ZMod 4), ((c, m) : D.Dart) ≠ (c₀, k) :=
        fun m k h' => hcc (congrArg Prod.fst h')
      have h1 : E (c, i) = (c, i + 2) :=
        hE ▸ swap_conj_of_pair he (ih hc') (hx _ _) (hx _ _) (hx _ _) (hx _ _)
      exact swap_conj_of_pair he₁ h1 (hx _ _) (hx _ _) (hx _ _) (hx _ _)

/-- Pulling strands straight pairs the darts at the other crossings among themselves. -/
theorem fst_not_mem (h : IsStraightening D T S n) {cs : List D.Crossing} {d : D.Dart}
    (hd : d.1 ∉ cs) : (S cs d).1 ∉ cs := by
  intro hmem
  have h1 := h.apply_of_mem hmem (S cs d).2
  rw [Prod.mk.eta, h.involutive cs d] at h1
  exact hd (by rw [h1]; exact hmem)

/-- Pulling the strands through the crossings of a list straight: each strand through an erased
crossing leaves its two darts there as fixed points of the passage along the strands, unless it
closes up.  So the number of cycles of this passage, plus twice the number of strands that close
up, is the number of cycles of the passage along the strands of the diagram plus four for each
entry of the list. -/
theorem numCycles_add (h : IsStraightening D T S n) (cs : List D.Crossing) :
    numCycles (D.oppPerm * Function.Involutive.toPerm (S cs) (h.involutive cs)) + 2 * n cs =
      numCycles (D.oppPerm * D.edgePerm) + 4 * cs.length := by
  induction cs with
  | nil =>
    have h0 : Function.Involutive.toPerm (S []) (h.involutive []) = D.edgePerm :=
      Equiv.ext fun d => congrFun h.nil d
    rw [h0, h.count_nil]
    rfl
  | cons c cs ih =>
    have inv0 := h.involutive cs
    have ne0 := h.apply_ne cs
    have e2 : ((c, 2) : D.Dart) = D.oppPerm (c, 0) :=
      Prod.ext rfl (show (2 : ZMod 4) = 0 + 2 by decide)
    have e3 : ((c, 3) : D.Dart) = D.oppPerm (c, 1) :=
      Prod.ext rfl (show (3 : ZMod 4) = 1 + 2 by decide)
    obtain ⟨E, hE⟩ : ∃ E : D.Dart → D.Dart, E = ⇑(swap ((c, 0) : D.Dart) (S cs (D.oppPerm (c, 0)))) ∘
        S cs ∘ ⇑(swap ((c, 0) : D.Dart) (S cs (D.oppPerm (c, 0)))) := ⟨_, rfl⟩
    have inv1 : Function.Involutive E := hE ▸ swap_conj_involutive inv0 _ _
    have ne1 : ∀ x, E x ≠ x := fun x => hE ▸ swap_conj_ne ne0 _ _ x
    have s1 : numCycles (D.oppPerm * Function.Involutive.toPerm E inv1) +
        2 * (if S cs (c, 0) = D.oppPerm (c, 0) then 1 else 0) =
        numCycles (D.oppPerm * Function.Involutive.toPerm (S cs) inv0) + 2 := by
      subst hE
      exact numCycles_mul_swap_conj D.oppPerm D.opp_opp D.opp_ne inv0 ne0 ((c, 0) : D.Dart)
    have s2 := numCycles_mul_swap_conj D.oppPerm D.opp_opp D.opp_ne inv1 ne1 ((c, 1) : D.Dart)
    have hS : S (c :: cs) = ⇑(swap ((c, 1) : D.Dart) (E (D.oppPerm (c, 1)))) ∘ E ∘
        ⇑(swap ((c, 1) : D.Dart) (E (D.oppPerm (c, 1)))) := by
      rw [h.cons_eq, hE, e2, e3]
    have hc : n (c :: cs) = n cs + (if S cs (c, 0) = D.oppPerm (c, 0) then 1 else 0) +
        (if E (c, 1) = D.oppPerm (c, 1) then 1 else 0) := by
      have := h.count_cons c cs
      rw [h.cut_eq, e2, e3] at this
      rw [hE]
      exact this
    have hl : (c :: cs).length = cs.length + 1 := rfl
    have hp : Function.Involutive.toPerm (S (c :: cs)) (h.involutive (c :: cs)) =
        Function.Involutive.toPerm _
          (swap_conj_involutive inv1 ((c, 1) : D.Dart) (E (D.oppPerm (c, 1)))) :=
      Equiv.ext fun d => congrFun hS d
    rw [hc, hl, hp]
    omega

/-- Erasing the crossings of a list without repetitions does not change the number of components
of the link: let `S` be the arcs of `D'` with strands pulled straight and `n` the count of the
strands that close up, and let the diagram `D` be matched by the relabelling `f`, `r` with `D'`
outside the crossings of the list, its arcs being those of `S cs` and each closed strand being a
component of `D` without crossings.  Then `D` and `D'` have the same number of components. -/
theorem numComponents_eq {D' D : PD} {T : (D'.Dart → D'.Dart) → D'.Dart → D'.Dart → D'.Dart → D'.Dart}
    {S : List D'.Crossing → D'.Dart → D'.Dart} {n : List D'.Crossing → ℕ}
    (h : IsStraightening D' T S n) {cs : List D'.Crossing} (hcs : cs.Nodup)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hloops : D.loops = D'.loops + n cs) (hf : Function.Injective f)
    (hmem : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hedge : ∀ x i, S cs (f x, i + r x) =
      (f (D.edge (x, i)).1, (D.edge (x, i)).2 + r (D.edge (x, i)).1)) :
    D.numComponentsB = D'.numComponentsB := by
  have hι := relabelDart_injective hf r
  have hg : ∀ d, (D'.oppPerm * Function.Involutive.toPerm (S cs) (h.involutive cs))
      (relabelDart f r d) = relabelDart f r ((D.oppPerm * D.edgePerm) d) := by
    intro d
    change D'.opp (S cs (relabelDart f r d)) = relabelDart f r (D.opp (D.edge d))
    rw [← opp_relabelDart]
    congr 1
    exact hedge d.1 d.2
  have hfix : ∀ x, x ∉ Set.range (relabelDart f r) →
      (D'.oppPerm * Function.Involutive.toPerm (S cs) (h.involutive cs)) x = x := by
    intro x hx
    have hx' : x.1 ∈ cs := by
      by_contra hh
      exact hx ((mem_range_relabelDart_iff hmem x).2 hh)
    change D'.opp (S cs x) = x
    have := h.apply_of_mem hx' x.2
    rw [Prod.mk.eta] at this
    rw [this]
    exact D'.opp_opp x
  have key := numCycles_eq_add_card_not_range _ _ (relabelDart f r) hι hg hfix
  have hcard : Nat.card {x : D'.Dart // x ∉ Set.range (relabelDart f r)} = 4 * cs.length := by
    rw [← D'.card_darts_mem hcs]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [mem_range_relabelDart_iff hmem]; exact not_not)
  have hC := h.numCycles_add cs
  unfold numComponentsB
  omega

end IsStraightening

/-! ### Moving a strand across a triangle -/

section Triangle

variable (D : PD)

/-- For darts `x`, `y` at different crossings, the darts `x`, `y` and their opposites are four
different darts. -/
theorem nodup_opp_pair {x y : D.Dart} (h : x.1 ≠ y.1) : [x, D.opp y, D.opp x, y].Nodup := by
  have fst_opp : ∀ z : D.Dart, (D.opp z).1 = z.1 := fun _ => rfl
  have h1 : x ≠ D.opp y := fun hh => h ((congrArg Prod.fst hh).trans (fst_opp y))
  have h2 : x ≠ D.opp x := fun hh => D.opp_ne x hh.symm
  have h3 : x ≠ y := fun hh => h (congrArg Prod.fst hh)
  have h4 : D.opp y ≠ D.opp x := fun hh =>
    h (((fst_opp y).symm.trans (congrArg Prod.fst hh)).trans (fst_opp x)).symm
  have h5 : D.opp y ≠ y := D.opp_ne y
  have h6 : D.opp x ≠ y := fun hh => h ((fst_opp x).symm.trans (congrArg Prod.fst hh))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩

/-- The exchange of the two passages of a strand through two different crossings commutes with
the passage across the crossings. -/
theorem oppPerm_mul_swap_mul_swap {x y : D.Dart} (h : x.1 ≠ y.1) :
    D.oppPerm * (swap x (D.opp y) * swap (D.opp x) y) =
      swap x (D.opp y) * swap (D.opp x) y * D.oppPerm := by
  have hc : Commute (swap x (D.opp y)) (swap (D.opp x) y) :=
    (Perm.disjoint_swap_swap (D.nodup_opp_pair h)).commute
  have e1 : D.oppPerm * swap x (D.opp y) = swap (D.opp x) y * D.oppPerm := by
    rw [mul_swap_eq_swap_mul, D.oppPerm_apply, D.oppPerm_apply, D.opp_opp]
  have e2 : D.oppPerm * swap (D.opp x) y = swap x (D.opp y) * D.oppPerm := by
    rw [mul_swap_eq_swap_mul, D.oppPerm_apply, D.oppPerm_apply, D.opp_opp]
  rw [← mul_assoc, e1, mul_assoc, e2, ← mul_assoc, hc.eq]

/-- The exchange of passages at a triangle with corners at the darts `a`, `b`, `c` of three
different crossings, written as the product of its six transpositions, commutes with the passage
across the crossings. -/
theorem oppPerm_mul_triangle_swaps {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    D.oppPerm * (swap (D.rot a) (D.opp b) * swap (D.opp (D.rot a)) b *
        swap (D.rot b) (D.opp c) * swap (D.opp (D.rot b)) c *
        swap (D.rot c) (D.opp a) * swap (D.opp (D.rot c)) a) =
      swap (D.rot a) (D.opp b) * swap (D.opp (D.rot a)) b *
        swap (D.rot b) (D.opp c) * swap (D.opp (D.rot b)) c *
        swap (D.rot c) (D.opp a) * swap (D.opp (D.rot c)) a * D.oppPerm := by
  have h1 := D.oppPerm_mul_swap_mul_swap (x := D.rot a) (y := b) hab
  have h2 := D.oppPerm_mul_swap_mul_swap (x := D.rot b) (y := c) hbc
  have h3 := D.oppPerm_mul_swap_mul_swap (x := D.rot c) (y := a) (Ne.symm hac)
  have ht : swap (D.rot a) (D.opp b) * swap (D.opp (D.rot a)) b *
        swap (D.rot b) (D.opp c) * swap (D.opp (D.rot b)) c *
        swap (D.rot c) (D.opp a) * swap (D.opp (D.rot c)) a =
      (swap (D.rot a) (D.opp b) * swap (D.opp (D.rot a)) b) *
        ((swap (D.rot b) (D.opp c) * swap (D.opp (D.rot b)) c) *
          (swap (D.rot c) (D.opp a) * swap (D.opp (D.rot c)) a)) := by
    simp only [mul_assoc]
  rw [ht]
  generalize swap (D.rot a) (D.opp b) * swap (D.opp (D.rot a)) b = P₁ at h1 ⊢
  generalize swap (D.rot b) (D.opp c) * swap (D.opp (D.rot b)) c = P₂ at h2 ⊢
  generalize swap (D.rot c) (D.opp a) * swap (D.opp (D.rot c)) a = P₃ at h3 ⊢
  calc D.oppPerm * (P₁ * (P₂ * P₃)) = D.oppPerm * P₁ * (P₂ * P₃) := by rw [mul_assoc]
    _ = P₁ * (D.oppPerm * P₂ * P₃) := by rw [h1]; simp only [mul_assoc]
    _ = P₁ * (P₂ * (D.oppPerm * P₃)) := by rw [h2]; simp only [mul_assoc]
    _ = P₁ * (P₂ * P₃) * D.oppPerm := by rw [h3]; simp only [mul_assoc]

/-- The condition under which the arcs of `D` can be carried along by the permutation `ρ` of the
darts: the arcs that join `ρ d` to `ρ (D.edge d)` satisfy Euler's formula for the sphere.  The
exchange of passages at a triangle satisfies it (`Diagram.PD.conjPlanar_trianglePerm`). -/
def ConjPlanar (ρ : Perm D.Dart) : Prop :=
  faceCount (fun d : D.Dart => ρ (D.edge (ρ.symm d)))
      (fun d => by rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]) =
    D.numCrossings + 2 * pieceCount fun d : D.Dart => ρ (D.edge (ρ.symm d))

instance (ρ : Perm D.Dart) : Decidable (D.ConjPlanar ρ) :=
  inferInstanceAs (Decidable (_ = _))

/-- The diagram `D` with its arcs carried along by a permutation `ρ` of the darts that keeps it on
the sphere (`D.ConjPlanar ρ`): the arc that joined `d` to `D.edge d` now joins `ρ d` to
`ρ (D.edge d)`.  The crossings, their over strands and the components without crossings are kept.
For a permutation that does not keep the diagram on the sphere this is `D` itself. -/
abbrev conjEdge (ρ : Perm D.Dart) : PD :=
  { D with
    edge := fun d => if D.ConjPlanar ρ then ρ (D.edge (ρ.symm d)) else D.edge d
    edge_edge := fun d => by
      split_ifs
      · rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
      · exact D.edge_edge d
    edge_ne := fun d h => by
      split_ifs at h
      · exact D.edge_ne _ (ρ.eq_symm_apply.mpr h)
      · exact D.edge_ne d h
    planar := ⟨by
      by_cases hp : D.ConjPlanar ρ
      · simp only [if_pos hp]
        exact ⟨_, hp⟩
      · simp only [if_neg hp]
        exact D.planar.out⟩ }

/-- The arcs of the diagram with its arcs carried along by a permutation `ρ` of the darts that
keeps the diagram on the sphere: the partner of `d` is the image under `ρ` of the partner of
`ρ⁻¹ d`. -/
theorem conjEdge_edge {ρ : Perm D.Dart} (hp : D.ConjPlanar ρ) (d : D.Dart) :
    (D.conjEdge ρ).edge d = ρ (D.edge (ρ.symm d)) :=
  if_pos hp

/-- The arcs of the diagram with its arcs carried along by a permutation `ρ` of the darts are the
arcs of `D` carried along by `ρ`, or they are the arcs of `D`. -/
theorem conjEdge_edge_or (ρ : Perm D.Dart) :
    (∀ d : D.Dart, (D.conjEdge ρ).edge d = ρ (D.edge (ρ.symm d))) ∨
      ∀ d : D.Dart, (D.conjEdge ρ).edge d = D.edge d := by
  by_cases hp : D.ConjPlanar ρ
  · exact Or.inl fun _ => if_pos hp
  · exact Or.inr fun _ => if_neg hp

/-- If carrying the arcs along by a permutation of the darts gives back the arcs of `D`, it gives
back `D`. -/
theorem conjEdge_eq_self {ρ : Perm D.Dart} (h : ∀ d : D.Dart, (D.conjEdge ρ).edge d = D.edge d) :
    D.conjEdge ρ = D := by
  have h' : (D.conjEdge ρ).edge = D.edge := funext h
  cases D
  unfold conjEdge at h' ⊢
  congr 1

/-- Carrying the arcs along by a permutation of the darts keeps the over strands. -/
theorem conjEdge_isOver (ρ : Perm D.Dart) (d : D.Dart) : (D.conjEdge ρ).isOver d = D.isOver d :=
  rfl

/-- Carrying the arcs along by a permutation of the darts keeps the number of components without
crossings. -/
theorem conjEdge_loops (ρ : Perm D.Dart) : (D.conjEdge ρ).loops = D.loops :=
  rfl

/-- Carrying the arcs along by a permutation of the darts that commutes with the passage across
the crossings does not change the number of components. -/
theorem numComponents_conjEdge (ρ : Perm D.Dart) (hρ : D.oppPerm * ρ = ρ * D.oppPerm) :
    (D.conjEdge ρ).numComponentsB = D.numComponentsB := by
  rcases D.conjEdge_edge_or ρ with h | h
  · have key : numCycles (D.oppPerm * D.edgePerm) =
        numCycles ((D.conjEdge ρ).oppPerm * (D.conjEdge ρ).edgePerm) := by
      refine numCycles_eq_of_conj ρ _ _ fun d => ?_
      have e1 : ((D.conjEdge ρ).oppPerm * (D.conjEdge ρ).edgePerm) (ρ d) =
          D.oppPerm ((D.conjEdge ρ).edge (ρ d)) := rfl
      rw [e1, h, Equiv.symm_apply_apply]
      exact congrFun (congrArg DFunLike.coe hρ) (D.edge d)
    unfold numComponentsB
    rw [← key]
  · rw [D.conjEdge_eq_self h]

/-- Carrying the arcs along by the exchange of passages at a triangle with corners at three
different crossings, written as the product of its six transpositions, does not change the number
of components. -/
theorem numComponents_conjEdge_triangle {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    (D.conjEdge (swap (D.rot a) (D.opp b) * swap (D.opp (D.rot a)) b *
        swap (D.rot b) (D.opp c) * swap (D.opp (D.rot b)) c *
        swap (D.rot c) (D.opp a) * swap (D.opp (D.rot c)) a)).numComponentsB = D.numComponentsB :=
  D.numComponents_conjEdge _ (D.oppPerm_mul_triangle_swaps hab hbc hac)

end Triangle

end PD

end Diagram
