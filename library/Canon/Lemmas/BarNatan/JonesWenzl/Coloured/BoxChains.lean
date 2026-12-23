/-
Diagrams with several boxes on their bands: one box on each band is enough.
-/
import Canon.Khovanov.ColouredTangle.CableArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BoxSeries
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole

/-!
# Chains of boxes

A diagram with boxes of one strand is a boxed form of a diagram when its arcs, continued straight
through the boxes, are the arcs of the diagram, every arc meets a box and the boxes are directed
alike along each curve.  In its cable every curve then is a band that runs through a chain of
boxes; with a projector in each box, all but one box of each chain can be filled with identity
tangles.

## Main definitions

* `BarNatan.ArcDiagram.boxSwap`: going straight through a box.
* `BarNatan.ArcDiagram.IsBoxedForm`: boxed forms of a diagram.

## Main results

* `BarNatan.ArcDiagram.IsBoxedForm.nonempty_homotopyEquiv_cutBands`: a boxed form gives the
  complex of the diagram with one box on each band.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {ι κ : Type} {ks : ι → ℕ} {k : ℕ}

/-- The marked points of a diagram with boxes of one strand. -/
abbrev BoxedEnd (ι κ : Type) (ks : ι → ℕ) (k : ℕ) : Type :=
  ArcEnd (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k

/-- A marked point of the diagram without boxes. -/
abbrev oldEnd (x : ArcEnd ι ks k) : BoxedEnd ι κ ks k := cutOld (fun _ : κ => 1) x

/-- The bottom point of a box of one strand. -/
abbrev botEnd (ks : ι → ℕ) (k : ℕ) (j : κ) : BoxedEnd ι κ ks k :=
  cutBox (fun _ : κ => 1) ks k j (0 : Fin 2)

/-- The top point of a box of one strand. -/
abbrev topEnd (ks : ι → ℕ) (k : ℕ) (j : κ) : BoxedEnd ι κ ks k :=
  cutBox (fun _ : κ => 1) ks k j (1 : Fin 2)

/-- Going straight through a box; the other marked points stay. -/
def boxSwap : BoxedEnd ι κ ks k → BoxedEnd ι κ ks k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩
  | Sum.inr ⟨Sum.inr j, q⟩ => Sum.inr ⟨toLex (Sum.inr j), Fin.rev q⟩

/-- The box swap fixes the old ends. -/
theorem boxSwap_oldEnd (x : ArcEnd ι ks k) :
    boxSwap (oldEnd (κ := κ) x) = oldEnd (κ := κ) x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The box swap exchanges the two points of a box. -/
theorem boxSwap_cutBox (j : κ) (q : Fin (1 + 1)) :
    boxSwap (cutBox (fun _ => 1) ks k j q) = cutBox (fun _ => 1) ks k j q.rev :=
  rfl

/-- The box swap is an involution. -/
theorem boxSwap_involutive : Function.Involutive (boxSwap (ι := ι) (κ := κ) (ks := ks) (k := k))
  | Sum.inl _ => rfl
  | Sum.inr ⟨Sum.inl _, _⟩ => rfl
  | Sum.inr ⟨Sum.inr j, q⟩ =>
    congrArg (fun q' : Fin (1 + 1) => (Sum.inr ⟨toLex (Sum.inr j), q'⟩ : BoxedEnd ι κ ks k))
      (Fin.rev_rev (q : Fin (1 + 1)))

/-- The boxed forms of `A`: diagrams with boxes of one strand without closed arcs whose points
are directed, `out` holding where the curve leaves the point along its arc, from bottom to top
through every box; every arc meets a box, and going straight through the boxes gives the arcs
and the number of closed arcs of `A`. -/
structure IsBoxedForm
    (A : ArcDiagram ι ks k) (out : BoxedEnd ι κ ks k → Bool)
    (G : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k) : Prop where
  /-- All closed curves run through boxes. -/
  loops : G.loops = 0
  /-- An arc is left at exactly one of its ends. -/
  out_pair : ∀ x, out (G.pair x) = !out x
  /-- The curves leave the boxes at the top. -/
  out_box : ∀ j q, out (cutBox (fun _ => 1) ks k j q) = decide ((q : ℕ) = 1)
  /-- Every arc meets a box. -/
  old_pair : ∀ u v, G.pair (oldEnd u) ≠ oldEnd v
  /-- The arcs of the diagram are curves through boxes. -/
  rel : ∀ u, (curveSetoid G.pair_pair boxSwap_involutive).r (oldEnd u) (oldEnd (A.pair u))
  /-- The closed arcs of the diagram are the closed curves. -/
  card : Nat.card (ClosedCurve G.pair_pair boxSwap_involutive) = A.loops

/-- One box on every arc of `A`, given at the end at which the arc sets out, and one on every
closed arc. -/
structure IsStartCut (A : ArcDiagram ι ks k) (start : ArcEnd ι ks k → Bool)
    (b : κ → Option (Fin 1 → ArcEnd ι ks k)) : Prop where
  /-- An arc sets out at exactly one of its ends. -/
  start_pair : ∀ x, start (A.pair x) = !start x
  /-- Different boxes are on different arcs, and no arc is given twice. -/
  isCut : IsCut (n := fun _ : κ => 1) A b
  /-- The given ends are those at which an arc sets out. -/
  given_iff : ∀ x, start x = true ↔ ∃ j f, b j = some f ∧ f 0 = x
  /-- As many boxes stand on closed arcs as there are closed arcs. -/
  card_none : Nat.card {j // b j = none} = A.loops

/-- The directions in a diagram with boxes: those of the diagram, and upwards through every
box. -/
def boxedOut (start : ArcEnd ι ks k → Bool) : BoxedEnd ι κ ks k → Bool
  | Sum.inl q => start (Sum.inl q)
  | Sum.inr ⟨Sum.inl i, p⟩ => start (Sum.inr ⟨i, p⟩)
  | Sum.inr ⟨Sum.inr _, q⟩ => decide ((q : ℕ) = 1)

/-- An old end has the direction given at the start. -/
theorem boxedOut_oldEnd (start : ArcEnd ι ks k → Bool) (x : ArcEnd ι ks k) :
    boxedOut (κ := κ) start (oldEnd x) = start x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

namespace IsBoxedForm

variable (G : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k)

/-- `boxBefore G j j'`: the top of the box `j'` is joined to the bottom of the box `j`. -/
def boxBefore (j j' : κ) : Prop := G.pair (botEnd ks k j) = topEnd ks k j'

/-- Following the chain backwards from the box `j` reaches the box `s`. -/
abbrev Reaches (j s : κ) : Prop := Relation.ReflTransGen (boxBefore G) j s

/-- A box is followed by at most one box. -/
theorem boxBefore_rightUnique : Relator.RightUnique (boxBefore G) := fun _ _ _ h h' =>
  Sum.inr_injective (toLex.injective (Sigma.mk.inj (Sum.inr_injective (h.symm.trans h'))).1)

/-- A box follows at most one box. -/
theorem boxBefore_left_unique {a c b : κ} (h : boxBefore G a b) (h' : boxBefore G c b) : a = c :=
  Sum.inr_injective (toLex.injective (Sigma.mk.inj (Sum.inr_injective
    ((congrArg G.pair (h.trans h'.symm)).trans (G.pair_pair _) |>.symm.trans
      (G.pair_pair _)).symm)).1)

/-- A set of boxes to keep: every chain reaches it backwards, and none of its members reaches
another one. -/
def IsKept (S : Finset κ) : Prop :=
  (∀ j, ∃ s ∈ S, Reaches G j s) ∧ ∀ s ∈ S, ∀ s' ∈ S, Reaches G s s' → s = s'

/-- A choice of kept boxes exists. -/
theorem exists_isKept [Fintype κ] [DecidableEq κ] : ∃ S, IsKept G S := by
  classical
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun S : Finset κ => ∀ j, ∃ s ∈ S, Reaches G j s) Finset.card
    ⟨Finset.univ, by simpa using fun j => ⟨j, Relation.ReflTransGen.refl⟩⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun s hs s' hs' h => ?_⟩
  by_contra hne
  have h2 : S.erase s ∈ Finset.univ.filter fun S : Finset κ => ∀ j, ∃ s ∈ S, Reaches G j s := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩
    obtain ⟨t, ht, hjt⟩ := hS.2 j
    by_cases e : t = s
    · exact ⟨s', Finset.mem_erase.2 ⟨Ne.symm hne, hs'⟩, (e ▸ hjt).trans h⟩
    · exact ⟨t, Finset.mem_erase.2 ⟨e, ht⟩, hjt⟩
  exact absurd (hmin _ h2) (not_le.2 (Finset.card_erase_lt_of_mem hs))

variable {G}
  {A : ArcDiagram ι ks k} {out : BoxedEnd ι κ ks k → Bool} {S : Finset κ}

/-- The bottom of a box points in. -/
theorem out_botEnd (h : IsBoxedForm A out G) (j : κ) : out (botEnd ks k j) = false := by
  rw [botEnd, h.out_box]
  rfl

/-- The top of a box points out. -/
theorem out_topEnd (h : IsBoxedForm A out G) (j : κ) : out (topEnd ks k j) = true := by
  rw [topEnd, h.out_box]
  rfl

/-- The arc at the bottom of a box comes from the top of a box or from a marked point at which
the curve sets out. -/
theorem pair_botEnd (h : IsBoxedForm A out G) (j : κ) :
    (∃ j', boxBefore G j j') ∨
      ∃ u, G.pair (botEnd ks k j) = oldEnd u ∧ out (oldEnd u) = true := by
  have ho : out (G.pair (botEnd ks k j)) = true := by rw [h.out_pair, h.out_botEnd]; rfl
  obtain ⟨y, hy⟩ : ∃ y, G.pair (botEnd ks k j) = y := ⟨_, rfl⟩
  rw [hy] at ho
  induction y using cut_cases with
  | old u => exact Or.inr ⟨u, hy, ho⟩
  | box j' q =>
    rw [h.out_box] at ho
    obtain rfl : q = (1 : Fin 2) := Fin.ext (by simpa using ho)
    exact Or.inl ⟨j', hy⟩

/-- A kept box with a box before it lies on a closed chain. -/
theorem reaches_of_boxBefore (hS : IsKept G S) {s p : κ} (hs : s ∈ S) (hp : boxBefore G s p) :
    Reaches G p s := by
  obtain ⟨t, ht, hr⟩ := hS.1 p
  obtain rfl := hS.2 s hs t ht (Relation.ReflTransGen.head hp hr)
  exact hr

/-- What reaches a box on a closed chain lies on this chain. -/
theorem transGen_of_reaches {s : κ} (hc : Relation.TransGen (boxBefore G) s s) {j : κ}
    (h : Reaches G j s) : Relation.TransGen (boxBefore G) s j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hc
  | @head a c hac _ ih =>
    obtain ⟨d, hsd, hdc⟩ := Relation.TransGen.tail'_iff.1 ih
    obtain rfl := boxBefore_left_unique G hdc hac
    rcases Relation.ReflTransGen.cases_tail hsd with rfl | ⟨e, hse, hed⟩
    · exact hc
    · exact Relation.TransGen.tail'_iff.2 ⟨e, hse, hed⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Being reached from on a closed chain is the same along every curve. -/
theorem reaches_iff_of_rel (h : IsBoxedForm A out G) {s : κ}
    (hc : Relation.TransGen (boxBefore G) s s) {x y : BoxedEnd ι κ ks k}
    (hxy : (curveSetoid G.pair_pair boxSwap_involutive).r x y) :
    (∃ j q, x = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s) ↔
      ∃ j q, y = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s := by
  have key : ∀ x, (∃ j q, x = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s) →
      ∃ j q, G.pair x = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s := by
    rintro x ⟨j, q, rfl, hj⟩
    obtain ⟨c, hsc, hcj⟩ := Relation.TransGen.tail'_iff.1 (transGen_of_reaches hc hj)
    fin_cases q
    · rcases h.pair_botEnd j with ⟨p, hp⟩ | ⟨u, hu, -⟩
      · refine ⟨p, _, hp, ?_⟩
        rcases Relation.ReflTransGen.cases_head hj with rfl | ⟨c', hc', hr⟩
        · obtain ⟨d, hd, hr⟩ := Relation.TransGen.head'_iff.1 hc
          rwa [boxBefore_rightUnique G hp hd]
        · rwa [boxBefore_rightUnique G hp hc']
      · exfalso
        rcases Relation.ReflTransGen.cases_head hj with rfl | ⟨c', hc', -⟩
        · obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 hc
          exact cutOld_ne_cutBox _ _ _ (hu.symm.trans hd)
        · exact cutOld_ne_cutBox _ _ _ (hu.symm.trans hc')
    · exact ⟨c, _, (congrArg G.pair hcj.symm).trans (G.pair_pair _),
        Relation.ReflTransGen.head hcj hj⟩
  refine Iff.of_eq (curveSetoid_eq_of_forall G.pair_pair boxSwap_involutive
    (fun x => ∃ j q, x = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s) (fun z => propext
      ⟨fun hz => by simpa [G.pair_pair] using key _ hz, key z⟩) (fun z => ?_) hxy)
  have swap : ∀ z, (∃ j q, z = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s) →
      ∃ j q, boxSwap z = cutBox (fun _ => 1) ks k j q ∧ Reaches G j s :=
    fun z ⟨j, q, e, hj⟩ => ⟨j, _, (congrArg boxSwap e).trans (boxSwap_cutBox j q), hj⟩
  exact propext ⟨fun hz => by simpa [boxSwap_involutive z] using swap _ hz, swap z⟩

/-- Two points are joined by arcs and by straight ways through the boxes not in `S`: every
function that is the same at the two ends of these has one value at both. -/
def Joined (G : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k) (S : Finset κ)
    (x y : BoxedEnd ι κ ks k) : Prop :=
  ∀ (β : Type) (W : BoxedEnd ι κ ks k → β), (∀ z, W (G.pair z) = W z) →
    (∀ j, j ∉ S → W (botEnd ks k j) = W (topEnd ks k j)) → W x = W y

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Joined ends lie on one curve. -/
theorem Joined.rel {x y : BoxedEnd ι κ ks k} (h : Joined G S x y) :
    (curveSetoid G.pair_pair boxSwap_involutive).r x y :=
  Quotient.exact (h _ (Quotient.mk (curveSetoid G.pair_pair boxSwap_involutive))
    (fun z => Quotient.sound ((curveSetoid _ _).symm
      (curveSetoid_apply_arc G.pair_pair boxSwap_involutive z)))
    fun j _ => Quotient.sound
      (curveSetoid_apply_seam G.pair_pair boxSwap_involutive (botEnd ks k j)))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The top of a box is joined to the top of the kept box that it reaches. -/
theorem joined_topEnd (hS : IsKept G S) {j s : κ} (hs : s ∈ S) (h : Reaches G j s) :
    Joined G S (topEnd ks k j) (topEnd ks k s) := by
  intro β W hW hSW
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a c hac hcs ih =>
    by_cases ha : a ∈ S
    · exact congrArg (fun t => W (topEnd ks k t))
        (hS.2 a ha s hs (Relation.ReflTransGen.head hac hcs))
    · rw [← hSW a ha, ← hW, hac, ih]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A kept box with a box before it has top and bottom joined. -/
theorem joined_of_boxBefore (hS : IsKept G S) {s p : κ} (hs : s ∈ S) (hp : boxBefore G s p) :
    Joined G S (botEnd ks k s) (topEnd ks k s) := by
  intro β W hW hSW
  rw [← hW, hp]
  exact joined_topEnd hS hs (reaches_of_boxBefore hS hs hp) β W hW hSW

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A chain that ends at a marked point starts at a kept box. -/
theorem no_boxBefore_of_pair_topEnd (hS : IsKept G S) {j s : κ}
    {v : ArcEnd ι ks k} (hj : G.pair (topEnd ks k j) = oldEnd v) (hs : s ∈ S)
    (hjs : Reaches G j s) (p : κ) : ¬boxBefore G s p := by
  intro hp
  have hc : Relation.TransGen (boxBefore G) s s :=
    Relation.TransGen.head' hp (reaches_of_boxBefore hS hs hp)
  obtain ⟨c, -, hcj⟩ := Relation.TransGen.tail'_iff.1 (transGen_of_reaches hc hjs)
  exact cutOld_ne_cutBox v c _
    (hj.symm.trans ((congrArg G.pair hcj.symm).trans (G.pair_pair _)))

/-- The kept box at the beginning of an arc of the diagram, joined to both of its ends. -/
theorem exists_firstBox (h : IsBoxedForm A out G) (hS : IsKept G S) {u : ArcEnd ι ks k}
    (hu : out (oldEnd u) = true) (hu' : out (oldEnd (A.pair u)) = false) :
    ∃ s ∈ S, G.pair (botEnd ks k s) = oldEnd u ∧
      Joined G S (oldEnd u) (botEnd ks k s) ∧
      Joined G S (oldEnd (A.pair u)) (topEnd ks k s) := by
  obtain ⟨y, hy⟩ : ∃ y, G.pair (oldEnd (A.pair u)) = y := ⟨_, rfl⟩
  have ho : out y = true := by rw [← hy, h.out_pair, hu']; rfl
  induction y using cut_cases with
  | old v => exact absurd hy (h.old_pair _ _)
  | box j q =>
    rw [h.out_box] at ho
    obtain rfl : q = (1 : Fin 2) := Fin.ext (by simpa using ho)
    have hj : G.pair (topEnd ks k j) = oldEnd (A.pair u) :=
      (congrArg G.pair hy.symm).trans (G.pair_pair _)
    obtain ⟨s, hs, hjs⟩ := hS.1 j
    rcases h.pair_botEnd s with ⟨p, hp⟩ | ⟨u', hu'', hou⟩
    · exact absurd hp (no_boxBefore_of_pair_topEnd hS hj hs hjs p)
    have hv : Joined G S (oldEnd (A.pair u)) (topEnd ks k s) := fun β W hW hSW => by
      rw [← hj, hW]
      exact joined_topEnd hS hs hjs β W hW hSW
    have hrel : (curveSetoid G.pair_pair boxSwap_involutive).r (oldEnd (A.pair u)) (oldEnd u') :=
      (curveSetoid _ _).trans hv.rel
        ((curveSetoid _ _).trans ((curveSetoid _ _).symm
          (curveSetoid_apply_seam G.pair_pair boxSwap_involutive (botEnd ks k s)))
          (hu'' ▸ curveSetoid_apply_arc G.pair_pair boxSwap_involutive (botEnd ks k s)))
    have key : ∀ w, out (oldEnd w) = true →
        (curveSetoid G.pair_pair boxSwap_involutive).r (oldEnd (A.pair u)) (oldEnd w) →
        oldEnd (κ := κ) w = through G.pair boxSwap (oldEnd (A.pair u)) := by
      intro w hw hr
      rcases eq_or_eq_through_of_curveSetoid G.pair_pair boxSwap_involutive
        (boxSwap_oldEnd _) (boxSwap_oldEnd _) hr with e | e
      · rw [e, hu'] at hw
        cases hw
      · exact e
    have e : oldEnd (κ := κ) u' = oldEnd u :=
      (key u' hou hrel).trans (key u hu ((curveSetoid _ _).symm (h.rel u))).symm
    exact ⟨s, hs, hu''.trans e, fun β W hW _ => by rw [← e, ← hu'', hW], hv⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- The kept boxes on closed chains match the closed arcs of the diagram. -/
theorem card_cyclic (h : IsBoxedForm A out G) (hS : IsKept G S) :
    Nat.card {s // s ∈ S ∧ ∃ p, boxBefore G s p} = A.loops := by
  rw [← h.card]
  have hcyc : ∀ z : {s // s ∈ S ∧ ∃ p, boxBefore G s p},
      Relation.TransGen (boxBefore G) z.1 z.1 := fun ⟨s, hs, p, hp⟩ =>
    Relation.TransGen.head' hp (reaches_of_boxBefore hS hs hp)
  refine Nat.card_eq_of_bijective (fun z => ClosedCurve.ofPoint G.pair_pair boxSwap_involutive
    (botEnd ks k z.1) fun x hx => ?_) ⟨fun z z' e => ?_, fun c => ?_⟩
  · obtain ⟨j, q, rfl, -⟩ := (h.reaches_iff_of_rel (hcyc z) hx).1
      ⟨z.1, _, rfl, Relation.ReflTransGen.refl⟩
    intro e
    have e' := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr_injective e)).2)
    have h2 := Fin.val_rev (q : Fin (1 + 1))
    have h3 : ((q : Fin (1 + 1)).rev : ℕ) = (q : ℕ) := e'
    omega
  · obtain ⟨j, q, e', hj⟩ := (h.reaches_iff_of_rel (hcyc z')
      ((ClosedCurve.ofPoint_eq_iff _ _ _ _).1 e.symm)).1 ⟨z'.1, _, rfl,
        Relation.ReflTransGen.refl⟩
    obtain rfl : z.1 = j :=
      Sum.inr_injective (toLex.injective (Sigma.mk.inj (Sum.inr_injective e')).1)
    exact Subtype.ext (hS.2 _ z.2.1 _ z'.2.1 hj)
  · obtain ⟨x, hx, rfl⟩ := ClosedCurve.exists_ofPoint _ _ c
    induction x using cut_cases with
    | old u => exact absurd (boxSwap_oldEnd u) (hx _ ((curveSetoid _ _).refl _))
    | box j q =>
      have hq : (curveSetoid G.pair_pair boxSwap_involutive).r (cutBox (fun _ => 1) ks k j q)
          (topEnd ks k j) := by
        fin_cases q
        · exact curveSetoid_apply_seam G.pair_pair boxSwap_involutive (botEnd ks k j)
        · exact (curveSetoid _ _).refl _
      obtain ⟨s, hs, hjs⟩ := hS.1 j
      have hr : (curveSetoid G.pair_pair boxSwap_involutive).r (cutBox (fun _ => 1) ks k j q)
          (botEnd ks k s) :=
        (curveSetoid _ _).trans ((curveSetoid _ _).trans hq (joined_topEnd hS hs hjs).rel)
          ((curveSetoid _ _).symm
            (curveSetoid_apply_seam G.pair_pair boxSwap_involutive (botEnd ks k s)))
      rcases h.pair_botEnd s with hp | ⟨u, hu, -⟩
      · exact ⟨⟨s, hs, hp⟩,
          (ClosedCurve.ofPoint_eq_iff _ _ _ _).2 ((curveSetoid _ _).symm hr)⟩
      · exact absurd (boxSwap_oldEnd u) (hx _ ((curveSetoid _ _).trans hr
          (hu ▸ curveSetoid_apply_arc G.pair_pair boxSwap_involutive (botEnd ks k s))))

end IsBoxedForm

/-! ### The cable of a diagram with boxes -/

section Rename

variable {R : Type} [CommRing R] {ι₁ : Type} {ks₁ : ι₁ → ℕ}

/-- The marked points of a diagram whose holes are numbered anew. -/
def renameEnd (f : ι₁ ≃ ι) (h : ∀ o, ks₁ o = ks (f o)) : ArcEnd ι₁ ks₁ k ≃ ArcEnd ι ks k :=
  Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sigmaCongrRight fun o => finCongr (h o)).trans
      (Equiv.sigmaCongrLeft (β := fun i => Fin (ks i)) f))

variable [Fintype ι] [LinearOrder ι] [Fintype ι₁] [LinearOrder ι₁]

/-- A diagram with the holes numbered anew has the same operation. -/
theorem exists_renamed (f : ι₁ ≃ ι) (h : ∀ o, ks₁ o = ks (f o)) (D : ArcDiagram ι ks k)
    (hD : D.IsDrawable) :
    ∃ (D₁ : ArcDiagram ι₁ ks₁ k) (hD₁ : D₁.IsDrawable),
      (∀ x, renameEnd f h (D₁.pair x) = D.pair (renameEnd f h x)) ∧ D₁.loops = D.loops ∧
      ∀ (Ω : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ks i))) ℤ) (hΩ : ∀ i, boundedAbove (Ω i))
        (Ω₁ : ∀ o, CochainComplex (Mat_ (ShiftedDotted R (ks₁ o))) ℤ)
        (hΩ₁ : ∀ o, boundedAbove (Ω₁ o)), (∀ o, HEq (Ω₁ o) (Ω (f o))) →
        Nonempty (boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD)
            (Or.inl rfl) Ω hΩ ≅
          boundedAboveOperation (D₁.shiftedDotOp hD₁) (isSlotAdditive_shiftedDotOp R D₁ hD₁)
            (Or.inl rfl) Ω₁ hΩ₁) := by
  obtain rfl : ks₁ = fun o => ks (f o) := funext h
  have he : ∀ u : ArcEnd ι₁ (fun o => ks (f o)) k, renameEnd f h u = renamedEnd f u := by
    rintro (q | ⟨o, p⟩) <;> rfl
  refine ⟨D.reindex f.symm, hD.reindex f.symm, fun x => ?_, rfl,
    fun Ω hΩ Ω₁ hΩ₁ hh => ?_⟩
  · rw [he, he]
    exact pair_renamedEnd f D x
  · obtain rfl : Ω₁ = fun o => Ω (f o) := funext fun o => eq_of_heq (hh o)
    exact nonempty_boundedAboveOperation_reindexHoles f D hD _ _ rfl _ Ω hΩ

end Rename

variable {m : ℕ} {ksm : ι → ℕ} (hk : ∀ i, ksm i = ks i * m)

include hk in
/-- The sizes of the holes and boxes of a cable. -/
theorem boxedCable_sizes : ∀ c : ι ⊕ₗ κ,
    cutSizes ksm (fun _ => m) c = cutSizes ks (fun _ => 1) c * m
  | Sum.inl i => hk i
  | Sum.inr _ => (Nat.two_mul m).symm

/-- The cable of a diagram with boxes of one strand. -/
abbrev boxedCable (G : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k) :
    ArcDiagram (ι ⊕ₗ κ) (cutSizes ksm fun _ : κ => m) (k * m) :=
  G.cable m (boxedCable_sizes hk)

/-- The marked point of the cable at the place `p` of the band through `x`, places being counted
at the ends at which the band sets out. -/
def bandEnd (out : BoxedEnd ι κ ks k → Bool) (x : BoxedEnd ι κ ks k) (p : Fin m) :
    ArcEnd (ι ⊕ₗ κ) (cutSizes ksm fun _ : κ => m) (k * m) :=
  cableEnd m (boxedCable_sizes hk) (x, if out x then p else p.rev)

/-- The cable pairs corresponding ends of bands. -/
theorem boxedCable_pair_bandEnd {G : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k}
    {out : BoxedEnd ι κ ks k → Bool} (hout : ∀ x, out (G.pair x) = !out x)
    (x : BoxedEnd ι κ ks k) (p : Fin m) :
    (boxedCable hk G).pair (bandEnd hk out x p) = bandEnd hk out (G.pair x) p := by
  rw [bandEnd, cable_pair_cableEnd, bandEnd, hout]
  cases out x <;> simp

/-- The cable ends at the bottom of a box. -/
theorem cableEnd_botEnd (j : κ) (p : Fin m) :
    cableEnd m (boxedCable_sizes hk) (botEnd ks k j, p) =
      cutBox (fun _ : κ => m) ksm (k * m) j (Fin.castAdd m p) :=
  congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext (by
    show (p : ℕ) + m * 0 = p
    simp)))

/-- The cable ends at the top of a box. -/
theorem cableEnd_topEnd (j : κ) (p : Fin m) :
    cableEnd m (boxedCable_sizes hk) (topEnd ks k j, p) =
      cutBox (fun _ : κ => m) ksm (k * m) j (Fin.natAdd m p) :=
  congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext (by
    show (p : ℕ) + m * 1 = m + p
    omega)))

variable [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {R : Type} [CommRing R]

/-- The complexes in the holes and boxes: `K` in the holes, `C` in the boxes of `S` and identity
tangles in the others. -/
noncomputable def keptSlots (K : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ksm i))) ℤ)
    (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) (S : Finset κ) :
    ∀ c : ι ⊕ₗ κ, CochainComplex (Mat_ (ShiftedDotted R (cutSizes ksm (fun _ => m) c))) ℤ
  | Sum.inl i => K i
  | Sum.inr j => if j ∈ S then C else
      diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))

omit [Fintype ι] [LinearOrder ι] [Fintype κ] in
/-- The complexes in the kept slots are bounded above. -/
theorem boundedAbove_keptSlots {K : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ksm i))) ℤ}
    (hK : ∀ i, boundedAbove (K i)) {C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
    (hC : boundedAbove C) (S : Finset κ) : ∀ c, boundedAbove (keptSlots K C S c)
  | Sum.inl i => hK i
  | Sum.inr j => by
    have key : boundedAbove (if j ∈ S then C else
        diagramComplex R (ComplexShape.up ℤ)
          (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))) := by
      split
      · exact hC
      · exact boundedAbove_diagramComplex R _ _
    exact key

variable {G : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks fun _ : κ => 1) k} {A : ArcDiagram ι ks k}
  {start : ArcEnd ι ks k → Bool}
  {K : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (ksm i))) ℤ} (hK : ∀ i, boundedAbove (K i))
  {C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ} (hC : boundedAbove C)
  {Q : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
  (hQ : IsCategorifiedProjector (Or.inl rfl) Q) (hCQ : Nonempty (HomotopyEquiv C Q))

include hQ hCQ in
/-- The upper one of two boxes in series can be emptied. -/
theorem nonempty_homotopyEquiv_keptSlots_erase (hG : (boxedCable hk G).IsDrawable)
    {S : Finset κ} {j j' : κ}
    (hj : j ∈ S) (hj' : j' ∈ S) (hne : j ≠ j') (hb : IsBoxedForm.boxBefore G j j') :
    Nonempty (HomotopyEquiv
      (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
        (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C S)
        (boundedAbove_keptSlots hK hC S))
      (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
        (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C (S.erase j))
        (boundedAbove_keptSlots hK hC _))) := by
  let f : (ι ⊕ₗ {x // x ≠ j ∧ x ≠ j'}) ⊕ₗ Fin 2 ≃ ι ⊕ₗ κ :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => toLex (Sum.inl i)
        | Sum.inl (Sum.inr x) => toLex (Sum.inr x.1)
        | Sum.inr t => toLex (Sum.inr (if t = 0 then j else j'))
      invFun := fun
        | Sum.inl i => toLex (Sum.inl (toLex (Sum.inl i)))
        | Sum.inr x => if h0 : x = j then toLex (Sum.inr 0) else
            if h1 : x = j' then toLex (Sum.inr 1) else
              toLex (Sum.inl (toLex (Sum.inr ⟨x, h0, h1⟩)))
      left_inv := by
        rintro ((i | x) | t)
        · rfl
        · exact (dif_neg x.2.1).trans (dif_neg x.2.2)
        · fin_cases t
          · exact dif_pos rfl
          · exact (dif_neg (Ne.symm hne)).trans (dif_pos rfl)
      right_inv := by
        rintro (i | x)
        · rfl
        · by_cases h0 : x = j
          · subst h0
            simp
            rfl
          · by_cases h1 : x = j'
            · subst h1
              simp [h0]
              rfl
            · simp [h0, h1]
              rfl }
  let ks' : ι ⊕ₗ {x // x ≠ j ∧ x ≠ j'} → ℕ := cutSizes ksm fun _ => m
  have hf : ∀ c, boxedSizes ks' m 2 c = cutSizes ksm (fun _ => m) (f c) := by
    rintro ((i | x) | t) <;> rfl
  obtain ⟨B, hB, hpair, -, hop⟩ := exists_renamed (R := R) f hf (boxedCable hk G) hG
  have hend : ∀ (t : Fin 2) (p : Fin (m + m)),
      renameEnd (k := k * m) f hf (Sum.inr ⟨toLex (Sum.inr t), p⟩) =
        cutBox (fun _ : κ => m) ksm (k * m) (if t = 0 then j else j') p := fun _ _ => rfl
  have hmid : ∀ p : Fin m, B.pair (Sum.inr ⟨toLex (Sum.inr 1), (Fin.natAdd m p : Fin (m + m))⟩) =
      Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m))⟩ := by
    intro p
    refine (renameEnd (k := k * m) f hf).injective ?_
    rw [hpair, hend, hend, if_neg (show (1 : Fin 2) ≠ 0 by decide), if_pos rfl,
      ← cableEnd_topEnd hk, cable_pair_cableEnd, ← cableEnd_botEnd hk]
    exact congrArg (fun x => cableEnd m (boxedCable_sizes hk) (x, p.rev))
      ((congrArg G.pair hb).symm.trans (G.pair_pair _))
  let Ω₁ := fun (S : Finset κ) => fun c : (ι ⊕ₗ {x // x ≠ j ∧ x ≠ j'}) ⊕ₗ Fin 2 =>
    (match c with
      | Sum.inl (Sum.inl i) => K i
      | Sum.inl (Sum.inr x) => if x.1 ∈ S then C else
          diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))
      | Sum.inr t => if (if t = 0 then j else j') ∈ S then C else
          diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m)) :
      CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks' m 2 c))) ℤ)
  have hΩ₁ : ∀ S c, boundedAbove (Ω₁ S c) := by
    rintro S ((i | x) | t)
    · exact hK i
    · exact boundedAbove_keptSlots hK hC S (toLex (Sum.inr x.1))
    · exact boundedAbove_keptSlots hK hC S (toLex (Sum.inr (if t = 0 then j else j')))
  have hh : ∀ S c, HEq (Ω₁ S c) (keptSlots K C S (f c)) := by
    rintro S ((i | x) | t) <;> exact HEq.rfl
  obtain ⟨e₁⟩ := hop _ (boundedAbove_keptSlots hK hC S) (Ω₁ S) (hΩ₁ S) (hh S)
  obtain ⟨e₂⟩ := hop _ (boundedAbove_keptSlots hK hC (S.erase j)) (Ω₁ (S.erase j)) (hΩ₁ _)
    (hh _)
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_eraseBox B hB hmid (Ω₁ S) (hΩ₁ S) (Ω₁ (S.erase j))
    (hΩ₁ _) hQ
    (fun t => by
      rw [show Ω₁ S (toLex (Sum.inr t)) = C from if_pos (by fin_cases t <;> assumption)]
      exact hCQ)
    (fun c => by
      rcases c with i | x
      · rfl
      · change (if x.1 ∈ S.erase j then C else _) = if x.1 ∈ S then C else _
        simp [Finset.mem_erase, x.2.1])
    (by
      change (if j' ∈ S.erase j then C else _) = if j' ∈ S then C else _
      simp [Finset.mem_erase, Ne.symm hne])
    (if_neg fun hm => (Finset.mem_erase.1 hm).1 rfl)
  exact ⟨(HomotopyEquiv.ofIso e₁).trans (φ.trans (HomotopyEquiv.ofIso e₂.symm))⟩

include hQ hCQ in
/-- Projectors in the kept boxes are enough. -/
theorem nonempty_homotopyEquiv_keptSlots_univ (hG : (boxedCable hk G).IsDrawable) {S : Finset κ}
    (hS : IsBoxedForm.IsKept G S) :
    Nonempty (HomotopyEquiv
      (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
        (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C Finset.univ)
        (boundedAbove_keptSlots hK hC _))
      (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
        (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C S)
        (boundedAbove_keptSlots hK hC _))) := by
  classical
  -- the number of steps back to `S`
  have hex : ∀ j, ∃ n : ℕ, ∃ s ∈ S,
      Nat.rec (motive := fun _ => κ → Prop) (· = s)
        (fun _ P a => ∃ c, IsBoxedForm.boxBefore G a c ∧ P c) n j := fun j => by
    obtain ⟨s, hs, hr⟩ := hS.1 j
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, s, hs, rfl⟩
    | @head a c hac _ ih =>
      obtain ⟨n, t, ht, hn⟩ := ih
      exact ⟨n + 1, t, ht, c, hac, hn⟩
  let dist : κ → ℕ := fun j => Nat.find (hex j)
  have hdist : ∀ a, a ∉ S → ∃ c, IsBoxedForm.boxBefore G a c ∧ dist c < dist a := by
    intro a ha
    obtain ⟨s, hs, hn⟩ := Nat.find_spec (hex a)
    rcases hd : Nat.find (hex a) with _ | n
    · rw [hd] at hn
      exact absurd ((show a = s from hn) ▸ hs) ha
    · rw [hd] at hn
      obtain ⟨c, hac, hc⟩ := hn
      exact ⟨c, hac, lt_of_le_of_lt (Nat.find_le ⟨s, hs, hc⟩)
        (show n < Nat.find (hex a) by omega)⟩
  suffices hT : ∀ T : Finset κ, S ⊆ T →
      (∀ a ∈ T, a ∉ S → ∀ c, IsBoxedForm.boxBefore G a c → c ∈ T) →
      Nonempty (HomotopyEquiv
        (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
          (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C T)
          (boundedAbove_keptSlots hK hC _))
        (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
          (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C S)
          (boundedAbove_keptSlots hK hC _))) from
    hT _ (Finset.subset_univ S) fun _ _ _ c _ => Finset.mem_univ c
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hST hcl
    by_cases hTS : (T \ S).Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (T \ S) dist hTS
      rw [Finset.mem_sdiff] at hj
      obtain ⟨j', hjj', hlt⟩ := hdist j hj.2
      have hne : j ≠ j' := fun e => absurd hlt (e ▸ lt_irrefl _)
      obtain ⟨φ⟩ := nonempty_homotopyEquiv_keptSlots_erase hk hK hC hQ hCQ hG hj.1
        (hcl j hj.1 hj.2 j' hjj') hne hjj'
      obtain ⟨ψ⟩ := ih (T.erase j) (Finset.erase_ssubset hj.1)
        (fun a ha => Finset.mem_erase.2 ⟨fun e => hj.2 (e ▸ ha), hST ha⟩)
        fun a ha haS c hac => Finset.mem_erase.2 ⟨fun e => by
          subst e
          obtain ⟨c', hc', hlt'⟩ := hdist a haS
          rw [IsBoxedForm.boxBefore_rightUnique G hc' hac] at hlt'
          exact absurd (hmax a (Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase ha, haS⟩))
            (not_le.2 hlt'), hcl a (Finset.mem_of_mem_erase ha) haS c hac⟩
      exact ⟨φ.trans ψ⟩
    · obtain rfl : T = S := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 hTS)) hST
      exact ⟨HomotopyEquiv.refl _⟩

omit [LinearOrder ι] [Fintype ι] in
/-- The boxes of a start cut are entered at the bottom and left at the top. -/
theorem IsStartCut.boxedOut_cutPair [DecidableEq ι] {κ₀ : Type} [Fintype κ₀]
    {b : κ₀ → Option (Fin 1 → ArcEnd ι ks k)} (hb : IsStartCut A start b)
    (x : BoxedEnd ι κ₀ ks k) :
    boxedOut start (cutPair hb.isCut x) = !boxedOut start x := by
  induction x using cut_cases with
  | old u =>
    rcases given_or_pair_given_or_not_cut (A := A) b u with
      ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h1, h2⟩
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      rw [cutPair_of_given hb.isCut hf, boxedOut_oldEnd, (hb.given_iff _).2 ⟨j, f, hf, rfl⟩]
      rfl
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      rw [cutPair_of_pair_given hb.isCut hf, boxedOut_oldEnd, hb.start_pair,
        (hb.given_iff _).2 ⟨j, f, hf, rfl⟩]
      rfl
    · exfalso
      rcases hu : start u with _ | _
      · obtain ⟨j, f, hf, e⟩ := (hb.given_iff (A.pair u)).1 (by rw [hb.start_pair, hu]; rfl)
        exact h2 ⟨j, 0⟩ (cutPoint_eq_some_iff.2 ⟨f, hf, e⟩)
      · obtain ⟨j, f, hf, e⟩ := (hb.given_iff u).1 hu
        exact h1 ⟨j, 0⟩ (cutPoint_eq_some_iff.2 ⟨f, hf, e⟩)
  | box j q =>
    rcases hj : b j with - | f
    · rw [cutPair_cutBox_none hb.isCut hj]
      fin_cases q <;> rfl
    · rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · obtain rfl : p = 0 := Subsingleton.elim _ _
        rw [cutPair_boxBottom hb.isCut hj, boxedOut_oldEnd, (hb.given_iff _).2 ⟨j, f, hj, rfl⟩]
        rfl
      · obtain rfl : p = 0 := Subsingleton.elim _ _
        rw [cutPair_boxTop hb.isCut hj, boxedOut_oldEnd, hb.start_pair,
          (hb.given_iff _).2 ⟨j, f, hj, rfl⟩]
        rfl

/-- A box kept on each band: they match the boxes of a start cut. -/
theorem IsBoxedForm.exists_keptEquiv (h : IsBoxedForm A (boxedOut start) G) {κ₀ : Type}
    [Fintype κ₀] {b : κ₀ → Option (Fin 1 → ArcEnd ι ks k)} (hb : IsStartCut A start b)
    {S : Finset κ} (hS : IsBoxedForm.IsKept G S) :
    ∃ σ : κ₀ ≃ {s // s ∈ S},
      (∀ j f, b j = some f →
        IsBoxedForm.Joined G S (oldEnd (f 0)) (botEnd ks k (σ j).1) ∧
          IsBoxedForm.Joined G S (oldEnd (A.pair (f 0))) (topEnd ks k (σ j).1)) ∧
      ∀ j, b j = none → IsBoxedForm.Joined G S (botEnd ks k (σ j).1) (topEnd ks k (σ j).1) := by
  classical
  have hfirst : ∀ j f, b j = some f → ∃ s : {s // s ∈ S},
      G.pair (botEnd ks k s.1) = oldEnd (f 0) ∧
      IsBoxedForm.Joined G S (oldEnd (f 0)) (botEnd ks k s.1) ∧
      IsBoxedForm.Joined G S (oldEnd (A.pair (f 0))) (topEnd ks k s.1) := fun j f hf => by
    have hs : start (f 0) = true := (hb.given_iff _).2 ⟨j, f, hf, rfl⟩
    obtain ⟨s, hs', h1, h2, h3⟩ := h.exists_firstBox hS (u := f 0)
      (by rw [boxedOut_oldEnd, hs]) (by rw [boxedOut_oldEnd, hb.start_pair, hs]; rfl)
    exact ⟨⟨s, hs'⟩, h1, h2, h3⟩
  choose first hfirst₁ hfirst₂ using hfirst
  let cyc : {j // b j = none} ≃ {s // s ∈ S ∧ ∃ p, IsBoxedForm.boxBefore G s p} :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hb.card_none,
        h.card_cyclic hS])
  let σ₀ : κ₀ → {s // s ∈ S} := fun j =>
    if hj : b j = none then ⟨(cyc ⟨j, hj⟩).1, (cyc ⟨j, hj⟩).2.1⟩
    else first j _ (Option.some_get (Option.ne_none_iff_isSome.1 hj)).symm
  have hsome : ∀ j f (hf : b j = some f), σ₀ j = first j f hf := fun j f hf => by
    have hn : b j ≠ none := by rw [hf]; exact Option.some_ne_none f
    have e : (b j).get (Option.ne_none_iff_isSome.1 hn) = f := by simp [hf]
    exact (dif_neg hn).trans (by congr 1)
  have hnone : ∀ j (hj : b j = none), (σ₀ j).1 = (cyc ⟨j, hj⟩).1 :=
    fun j hj => congrArg Subtype.val (dif_pos hj)
  have hno : ∀ {j f} (hf : b j = some f) (p : κ),
      ¬IsBoxedForm.boxBefore G (first j f hf).1 p := fun hf p hp =>
    cutOld_ne_cutBox _ _ _ ((hfirst₁ _ _ hf).symm.trans hp)
  refine ⟨Equiv.ofBijective σ₀ ⟨fun j j' e => ?_, fun s => ?_⟩, fun j f hf => ?_, fun j hj => ?_⟩
  · rcases hj : b j with _ | f <;> rcases hj' : b j' with _ | f'
    · have h1 := congrArg Subtype.val e
      rw [hnone j hj, hnone j' hj'] at h1
      exact congrArg Subtype.val (cyc.injective (Subtype.ext h1))
    · exfalso
      obtain ⟨p, hp⟩ := (cyc ⟨j, hj⟩).2.2
      rw [← hnone j hj, e, hsome j' f' hj'] at hp
      exact hno hj' p hp
    · exfalso
      obtain ⟨p, hp⟩ := (cyc ⟨j', hj'⟩).2.2
      rw [← hnone j' hj', ← e, hsome j f hj] at hp
      exact hno hj p hp
    · rw [hsome j f hj, hsome j' f' hj'] at e
      have h1 := (hfirst₁ j f hj).symm.trans
        ((congrArg (fun s : {s // s ∈ S} => G.pair (botEnd ks k s.1)) e).trans
          (hfirst₁ j' f' hj'))
      exact congrArg Sigma.fst (hb.isCut.inj (cutPoint_of_eq_some hj 0)
        ((cutPoint_of_eq_some hj' 0).trans (congrArg some (cutOld_injective h1).symm)))
  · rcases h.pair_botEnd s.1 with hp | ⟨u, hu, hou⟩
    · refine ⟨(cyc.symm ⟨s.1, s.2, hp⟩).1, Subtype.ext ?_⟩
      rw [hnone _ (cyc.symm ⟨s.1, s.2, hp⟩).2]
      exact congrArg Subtype.val (cyc.apply_symm_apply ⟨s.1, s.2, hp⟩)
    · rw [boxedOut_oldEnd] at hou
      obtain ⟨j, f, hf, rfl⟩ := (hb.given_iff u).1 hou
      refine ⟨j, Subtype.ext ?_⟩
      rw [hsome j f hf]
      exact Sum.inr_injective (toLex.injective (Sigma.mk.inj (Sum.inr_injective
        ((G.pair_pair _).symm.trans ((congrArg G.pair ((hfirst₁ j f hf).trans hu.symm)).trans
          (G.pair_pair _))))).1)
  · change IsBoxedForm.Joined G S _ (botEnd ks k (σ₀ j).1) ∧
      IsBoxedForm.Joined G S _ (topEnd ks k (σ₀ j).1)
    rw [hsome j f hf]
    exact hfirst₂ j f hf
  · change IsBoxedForm.Joined G S (botEnd ks k (σ₀ j).1) (topEnd ks k (σ₀ j).1)
    rw [hnone j hj]
    obtain ⟨hs, p, hp⟩ := (cyc ⟨j, hj⟩).2
    exact IsBoxedForm.joined_of_boxBefore hS hs hp

include hQ hCQ in
/-- **One box on each band is enough**: with a projector in every box, the cable of a boxed form
gives the complex of the cable with one box on every arc and closed arc. -/
theorem IsBoxedForm.nonempty_homotopyEquiv_cutBands (h : IsBoxedForm A (boxedOut start) G)
    (hG : (boxedCable hk G).IsDrawable) {κ₀ : Type} [Fintype κ₀] [LinearOrder κ₀]
    {b : κ₀ → Option (Fin 1 → ArcEnd ι ks k)} (hb : IsStartCut A start b)
    (hA : (boxedCable hk (cutBands A b hb.isCut)).IsDrawable) :
    Nonempty (HomotopyEquiv
      (boundedAboveOperation ((boxedCable hk G).shiftedDotOp hG)
        (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl) (keptSlots K C Finset.univ)
        (boundedAbove_keptSlots hK hC _))
      (boundedAboveOperation ((boxedCable hk (cutBands A b hb.isCut)).shiftedDotOp hA)
        (isSlotAdditive_shiftedDotOp R _ hA) (Or.inl rfl) (keptSlots K C Finset.univ)
        (boundedAbove_keptSlots hK hC _))) := by
  classical
  obtain ⟨S, hS⟩ := IsBoxedForm.exists_isKept G
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_keptSlots_univ hk hK hC hQ hCQ hG hS
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_keptEquiv hb hS
  let f : (ι ⊕ₗ κ₀) ⊕ₗ {x // x ∉ S} ≃ ι ⊕ₗ κ :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => toLex (Sum.inl i)
        | Sum.inl (Sum.inr j) => toLex (Sum.inr (σ j).1)
        | Sum.inr x => toLex (Sum.inr x.1)
      invFun := fun
        | Sum.inl i => toLex (Sum.inl (toLex (Sum.inl i)))
        | Sum.inr x => if hx : x ∈ S then toLex (Sum.inl (toLex (Sum.inr (σ.symm ⟨x, hx⟩))))
            else toLex (Sum.inr ⟨x, hx⟩)
      left_inv := by
        rintro ((i | j) | x)
        · rfl
        · refine (dif_pos (σ j).2).trans ?_
          simp
          rfl
        · exact dif_neg x.2
      right_inv := by
        rintro (i | x)
        · rfl
        · by_cases hx : x ∈ S
          · simp only [dif_pos hx]
            exact congrArg (fun y => toLex (Sum.inr y))
              (congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩))
          · simp only [dif_neg hx]
            rfl }
  let ks₂ : (ι ⊕ₗ κ₀) ⊕ₗ {x // x ∉ S} → ℕ :=
    cutSizes (cutSizes ksm fun _ : κ₀ => m) fun _ => m
  have hf : ∀ c, ks₂ c = cutSizes ksm (fun _ => m) (f c) := by
    rintro ((i | j) | x) <;> rfl
  obtain ⟨B, hB, hpair, hloops, hop⟩ := exists_renamed (R := R) f hf (boxedCable hk G) hG
  let Ω₂ : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (ks₂ c))) ℤ := fun
    | Sum.inl c => keptSlots K C Finset.univ c
    | Sum.inr _ => diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))
  have hΩ₂ : ∀ c, boundedAbove (Ω₂ c) := by
    rintro (c | x)
    · exact boundedAbove_keptSlots hK hC _ c
    · exact boundedAbove_diagramComplex R _ _
  obtain ⟨e₂⟩ := hop (keptSlots K C S) (boundedAbove_keptSlots hK hC S) Ω₂ hΩ₂ (by
    rintro ((i | j) | x)
    · exact HEq.rfl
    · exact heq_of_eq ((if_pos (Finset.mem_univ j)).trans (if_pos (σ j).2).symm)
    · exact heq_of_eq (if_neg x.2).symm)
  -- the filled diagram
  let parts := boxParts (cutSizes ksm fun _ : κ₀ => m) (fun _ : {x // x ∉ S} => m)
  let φ : BoxedEnd ι κ₀ ks k → BoxedEnd ι κ ks k := fun
    | Sum.inl q => Sum.inl q
    | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩
    | Sum.inr ⟨Sum.inr j, q⟩ => Sum.inr ⟨toLex (Sum.inr (σ j).1), q⟩
  have hφo : ∀ x, boxedOut start (φ x) = boxedOut start x := by
    rintro (q | ⟨i | j, p⟩) <;> rfl
  have hφc : ∀ x p, renameEnd f hf (cutOld (fun _ : {x // x ∉ S} => m)
      (cableEnd m (boxedCable_sizes (κ := κ₀) hk) (x, p))) =
        cableEnd m (boxedCable_sizes hk) (φ x, p) := by
    rintro (q | ⟨i | j, r⟩) p <;> rfl
  let inB : BoxedEnd ι κ ks k → Fin m → ArcEnd _ ks₂ (k * m) := fun x p =>
    (renameEnd f hf).symm (bandEnd hk (boxedOut start) x p)
  have hin : ∀ (x : BoxedEnd ι κ₀ ks k) (p : Fin m), inB (φ x) p =
      cutOld (fun _ : {x // x ∉ S} => m) (bandEnd hk (boxedOut start) x p) := fun x p => by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [bandEnd, bandEnd, hφo, hφc]
  have hlift : ∀ v, SubstRel B parts (substIncl (boxLift v))
      (Sum.inl (cutOld (fun _ => m) v)) := by
    rintro (q | ⟨c, p⟩)
    · exact (curveSetoid _ _).refl' _
    · exact (substRel_arc (toLex (Sum.inl c)) (E := parts)
        (z := Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), p⟩) (w := Sum.inl p) rfl).trans
        (curveSetoid_apply_seam (substArc_involutive B parts) substSeam_involutive _)
  have hbox : ∀ (r : {x // x ∉ S}) (q : Fin (m + m)),
      SubstRel B parts (Sum.inl (cutBox (fun _ => m) _ (k * m) r q))
        (Sum.inl (cutBox (fun _ => m) _ (k * m) r q.rev)) := fun r q =>
    (show SubstRel B parts (Sum.inl (cutBox (fun _ => m) _ (k * m) r q))
        (Sum.inr ⟨toLex (Sum.inr r), Sum.inl q⟩) from
      curveSetoid_apply_seam (substArc_involutive B parts) substSeam_involutive _).trans
      ((substRel_arc (toLex (Sum.inr r)) (z := Sum.inl q) (w := Sum.inl q.rev)
        (congrArg Sum.inl (ofDiagram_id_pair_eq_rev _ q))).trans
        (curveSetoid_apply_seam (substArc_involutive B parts) substSeam_involutive _))
  have hbot : ∀ (r : {x // x ∉ S}) (p : Fin m), inB (botEnd ks k r.1) p =
      cutBox (fun _ => m) _ (k * m) r (Fin.castAdd m p.rev) := fun r p => by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [bandEnd, h.out_botEnd, if_neg (by decide), cableEnd_botEnd hk]
    rfl
  have htop : ∀ (r : {x // x ∉ S}) (p : Fin m), inB (topEnd ks k r.1) p =
      cutBox (fun _ => m) _ (k * m) r (Fin.castAdd m p.rev).rev := fun r p => by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [bandEnd, h.out_topEnd, if_pos rfl, cableEnd_topEnd hk,
      show (Fin.castAdd m p.rev).rev = Fin.natAdd m p from Fin.ext (by simp; omega)]
    rfl
  have hjoin : ∀ {x y}, IsBoxedForm.Joined G S x y → ∀ p,
      SubstRel B parts (Sum.inl (inB x p)) (Sum.inl (inB y p)) := fun {x y} hxy p => by
    refine Quotient.exact (congrFun (hxy _ (fun z p => Quotient.mk
      (curveSetoid (substArc_involutive B parts) substSeam_involutive) (Sum.inl (inB z p)))
      (fun z => funext fun p => Quotient.sound ?_)
      (fun j hj => funext fun p => Quotient.sound ?_)) p)
    · have hz : inB (G.pair z) p = B.pair (inB z p) := by
        refine (renameEnd f hf).injective ?_
        rw [hpair, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          boxedCable_pair_bandEnd hk h.out_pair]
      rw [hz]
      exact (curveSetoid _ _).symm' (curveSetoid_apply_arc (substArc_involutive B parts)
        substSeam_involutive (Sum.inl (inB z p)))
    · rw [hbot ⟨j, hj⟩, htop ⟨j, hj⟩]
      exact hbox _ _
  have hkey : ∀ x, IsBoxedForm.Joined G S (φ x) (φ (cutPair hb.isCut x)) := by
    intro x
    induction x using cut_cases with
    | old u =>
      have hu : ∀ u : ArcEnd ι ks k, φ (cutOld (fun _ : κ₀ => 1) u) = oldEnd u := by
        rintro (q | ⟨i, p⟩) <;> rfl
      rw [hu]
      rcases given_or_pair_given_or_not_cut (A := A) b u with
        ⟨j, g, hg, p, rfl⟩ | ⟨j, g, hg, p, rfl⟩ | ⟨h1, h2⟩
      · obtain rfl : p = 0 := Subsingleton.elim _ _
        rw [cutPair_of_given hb.isCut hg]
        exact (hσ j g hg).1
      · obtain rfl : p = 0 := Subsingleton.elim _ _
        rw [cutPair_of_pair_given hb.isCut hg]
        exact (hσ j g hg).2
      · exfalso
        rcases hu : start u with _ | _
        · obtain ⟨j, g, hg, e⟩ := (hb.given_iff (A.pair u)).1 (by rw [hb.start_pair, hu]; rfl)
          exact h2 ⟨j, 0⟩ (cutPoint_eq_some_iff.2 ⟨g, hg, e⟩)
        · obtain ⟨j, g, hg, e⟩ := (hb.given_iff u).1 hu
          exact h1 ⟨j, 0⟩ (cutPoint_eq_some_iff.2 ⟨g, hg, e⟩)
    | box j q =>
      have hu : ∀ u : ArcEnd ι ks k, φ (cutOld (fun _ : κ₀ => 1) u) = oldEnd u := by
        rintro (q | ⟨i, p⟩) <;> rfl
      rcases hj : b j with - | g
      · rw [cutPair_cutBox_none hb.isCut hj]
        fin_cases q
        · exact hσ' j hj
        · exact fun β W h₁ h₂ => (hσ' j hj β W h₁ h₂).symm
      · rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · obtain rfl : p = 0 := Subsingleton.elim _ _
          rw [cutPair_boxBottom hb.isCut hj, hu]
          exact fun β W h₁ h₂ => ((hσ j g hj).1 β W h₁ h₂).symm
        · obtain rfl : p = 0 := Subsingleton.elim _ _
          rw [cutPair_boxTop hb.isCut hj, hu]
          exact fun β W h₁ h₂ => ((hσ j g hj).2 β W h₁ h₂).symm
  have hp : ∀ x, (boxedCable hk (cutBands A b hb.isCut)).pair
        (joinEnd (boxSlot _ _) (boxSlot_sizes (κ := {x // x ∉ S})) x) =
      joinEnd (boxSlot _ _) (boxSlot_sizes (κ := {x // x ∉ S}))
        ((B.subst parts).pair x) := by
    refine joinEnd_pair_of_rel fun z => ?_
    obtain ⟨v, rfl⟩ := boxLift_surjective z
    obtain ⟨⟨x, π⟩, rfl⟩ := (cableEnd m (boxedCable_sizes hk)).surjective v
    obtain ⟨p, rfl⟩ : ∃ p, (if boxedOut start x then p else Fin.rev p) = π :=
      ⟨if boxedOut start x then π else π.rev, by cases boxedOut start x <;> simp⟩
    refine ⟨_, boxLift (bandEnd hk (boxedOut start) (cutPair hb.isCut x) p), Or.inl rfl,
      (hlift _).trans ((?_ : SubstRel B parts _ _).trans (hlift _).symm), ?_⟩
    · have hr := hjoin (hkey x) p
      rwa [hin, hin] at hr
    · rw [joinEnd_boxLift, joinEnd_boxLift]
      exact boxedCable_pair_bandEnd hk hb.boxedOut_cutPair x p
  have hl : (boxedCable hk (cutBands A b hb.isCut)).loops = (B.subst parts).loops := by
    rw [subst_loops_of_rel, hloops, Finset.sum_eq_zero fun c _ => by rcases c with c | r <;> rfl,
      Nat.add_zero]
    · show m * 0 = m * G.loops
      rw [h.loops]
    · rintro (c | r) q
      · exact ⟨boxLift (Sum.inr ⟨c, q⟩), (curveSetoid _ _).symm'
          (substRel_arc (toLex (Sum.inl c)) (E := parts)
            (z := Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), q⟩) (w := Sum.inl q) rfl)⟩
      · obtain ⟨s, hs, hrs⟩ := hS.1 r.1
        obtain ⟨j, hjs⟩ := σ.surjective ⟨s, hs⟩
        have htop' : ∀ p, ∃ v, SubstRel B parts (Sum.inl (inB (topEnd ks k r.1) p))
            (substIncl (boxLift v)) := fun p =>
          ⟨bandEnd hk (boxedOut start) (topEnd ks k j) p,
            (hjoin (IsBoxedForm.joined_topEnd hS hs hrs) p).trans (by
              rw [show topEnd ks k s = φ (topEnd ks k j) from by
                show _ = topEnd ks k (σ j).1
                rw [hjs], hin]
              exact (hlift _).symm)⟩
        have hseam : SubstRel B parts (Sum.inr ⟨toLex (Sum.inr r), Sum.inl q⟩)
            (Sum.inl (cutBox (fun _ => m) _ (k * m) r q)) :=
          curveSetoid_apply_seam (substArc_involutive B parts) substSeam_involutive _
        change Fin (m + m) at q
        induction q using Fin.addCases with
        | left p =>
          obtain ⟨v, hv⟩ := htop' p.rev
          rw [htop, Fin.rev_rev] at hv
          exact ⟨boxLift v, hseam.trans ((hbox r _).trans hv)⟩
        | right p =>
          obtain ⟨v, hv⟩ := htop' p
          rw [htop, show (Fin.castAdd m p.rev).rev = Fin.natAdd m p from
            Fin.ext (by simp; omega)] at hv
          exact ⟨boxLift v, hseam.trans hv⟩
  obtain ⟨e₃⟩ := nonempty_boundedAboveOperation_fillBoxes (R := R) (Or.inl rfl) hB hA hp hl
    Ω₂ hΩ₂ fun r => rfl
  exact ⟨e₁.trans (HomotopyEquiv.ofIso (e₂ ≪≫ e₃))⟩

end ArcDiagram

end BarNatan
