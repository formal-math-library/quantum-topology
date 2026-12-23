/-
Tests for the smoothing of one crossing, the addition of a circle and the oriented state.
-/
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.DetachCycles
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.LinkPoly.SkeinStateSum
import Mathlib.Data.Fintype.Pi

namespace Diagram

namespace PD

namespace ResolveSanity

open Diagram.Example

/-! ### The crossings that remain -/

theorem skip_below : skip (1 : Fin 3) (0 : Fin 2) = 0 := by decide

theorem skip_above : skip (1 : Fin 3) (1 : Fin 2) = 2 := by decide

theorem skip_first : skip (0 : Fin 3) (0 : Fin 2) = 1 := by decide

theorem skip_last : skip (2 : Fin 3) (1 : Fin 2) = 1 := by decide

theorem unskip_above : unskip (1 : Fin 3) (2 : Fin 3) (by decide) = 1 := by decide

theorem unskip_below : unskip (1 : Fin 3) (0 : Fin 3) (by decide) = 0 := by decide

/-- The remaining crossings keep their order. -/
theorem skip_strictMono {n : ℕ} (c : Fin n) : StrictMono (skip c) := by
  intro i j hij
  have h : i.1 < j.1 := hij
  change (skip c i).1 < (skip c j).1
  rw [skip_val, skip_val]
  split_ifs <;> omega

/-- The remaining crossings are exactly the crossings other than the smoothed one. -/
theorem exists_skip_eq_iff {n : ℕ} (c j : Fin n) : (∃ i, skip c i = j) ↔ j ≠ c :=
  ⟨fun ⟨i, hi⟩ => hi ▸ skip_ne c i, fun h => ⟨unskip c j h, skip_unskip c j h⟩⟩

/-! ### Smoothing one crossing: general facts -/

/-- Smoothing a crossing removes exactly this crossing. -/
theorem numCrossings_resolve (D : PD) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).numCrossings + 1 = D.numCrossings := by
  have h : (D.resolve c b).numCrossings = D.numCrossings - 1 := rfl
  have hc := c.2
  omega

/-- The over and under strands at the other crossings are not changed. -/
theorem isOver_resolve (D : PD) (c : D.Crossing) (b : Bool) (x : (D.resolve c b).Dart) :
    (D.resolve c b).isOver x = D.isOver (D.resolveDart c b x) :=
  rfl

/-- Smoothing a crossing closes up at most two circles and removes none. -/
theorem loops_resolve_le (D : PD) (c : D.Crossing) (b : Bool) :
    D.loops ≤ (D.resolve c b).loops ∧ (D.resolve c b).loops ≤ D.loops + 2 := by
  have h : (D.resolve c b).loops = D.loops + D.resolveLoops c b := rfl
  have h2 : D.resolveLoops c b ≤ 2 := by
    rw [resolveLoops_eq_detach]
    split_ifs <;> omega
  omega

theorem resolveDart_injective (D : PD) (c : D.Crossing) (b : Bool) :
    Function.Injective (D.resolveDart c b) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (skip_injective c h1) h2

/-- The darts of the smoothing are the darts of the diagram away from the smoothed crossing. -/
theorem exists_resolveDart_eq_iff (D : PD) (c : D.Crossing) (b : Bool) (d : D.Dart) :
    (∃ x, D.resolveDart c b x = d) ↔ d.1 ≠ c :=
  ⟨fun ⟨x, hx⟩ => hx ▸ skip_ne c x.1,
    fun h => ⟨(unskip c d.1 h, d.2), Prod.ext (skip_unskip c d.1 h) rfl⟩⟩

theorem resolveDart_edge (D : PD) (c : D.Crossing) (b : Bool) (x : (D.resolve c b).Dart) :
    D.resolveDart c b ((D.resolve c b).edge x) = D.resolveEdge c b (D.resolveDart c b x) :=
  Prod.ext (skip_unskip c _ (D.resolveEdge_fst_ne c b _ (skip_ne c x.1))) rfl

/-- An arc of the diagram that does not end at the smoothed crossing is an arc of the
smoothing. -/
theorem resolveDart_edge_of_ne (D : PD) (c : D.Crossing) (b : Bool) (x : (D.resolve c b).Dart)
    (h : (D.edge (D.resolveDart c b x)).1 ≠ c) :
    D.resolveDart c b ((D.resolve c b).edge x) = D.edge (D.resolveDart c b x) :=
  (resolveDart_edge D c b x).trans ((if_neg (skip_ne c x.1)).trans (if_pos h))

/-- The arcs of the smoothing are the arcs of the diagram from which the two arcs of the
smoothing, the one at the dart `0` and the one at the dart `2`, have been cut out: the two ends
of each become partners, and the arcs that ended there are joined. -/
theorem resolveEdge_eq_cut (D : PD) (c : D.Crossing) (b : Bool) :
    D.resolveEdge c b = detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
      (D.smooth (fun _ => b) (c, 2)) :=
  D.resolveEdge_eq_detach c b

/-- The circles closed up by a smoothing, counted one arc of the smoothing after the other. -/
theorem resolveLoops_eq_cut (D : PD) (c : D.Crossing) (b : Bool) :
    D.resolveLoops c b = (if D.edge (c, 0) = D.smooth (fun _ => b) (c, 0) then 1 else 0) +
      (if detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0)) (c, 2) =
        D.smooth (fun _ => b) (c, 2) then 1 else 0) :=
  D.resolveLoops_eq_detach c b

theorem resolveDart_smooth (D : PD) (c : D.Crossing) (b : Bool) (s : D.State)
    (x : (D.resolve c b).Dart) :
    D.resolveDart c b ((D.resolve c b).smooth (fun x => s (skip c x)) x) =
      D.smooth s (D.resolveDart c b x) := by
  by_cases hx : (D.resolve c b).isOver x = s (skip c x.1)
  · have e1 : (D.resolve c b).smooth (fun x => s (skip c x)) x = (x.1, x.2 + 1) := if_pos hx
    have e2 : D.smooth s (D.resolveDart c b x) = (skip c x.1, x.2 + 1) := if_pos hx
    rw [e1, e2]
    rfl
  · have e1 : (D.resolve c b).smooth (fun x => s (skip c x)) x = (x.1, x.2 - 1) := if_neg hx
    have e2 : D.smooth s (D.resolveDart c b x) = (skip c x.1, x.2 - 1) := if_neg hx
    rw [e1, e2]
    rfl

/-- The circles of a state are those of its restriction to the diagram in which one crossing has
been replaced by the smoothing that the state prescribes: the rule behind the expansion of the
Kauffman bracket at a crossing. -/
theorem numCircles_resolve (D : PD) (c : D.Crossing) (s : D.State) :
    (D.resolve c (s c)).numCircles (fun x => s (skip c x)) = D.numCircles s :=
  numCircles_eq_of_smoothed D (D.resolve c (s c)) c s (fun x => s (skip c x))
    (D.resolveDart c (s c)) (resolveDart_injective D c (s c)) (fun x => skip_ne c x.1)
    (fun d hd => (exists_resolveDart_eq_iff D c (s c) d).2 hd)
    (fun x => (resolveDart_edge D c (s c) x).trans (congrFun (D.resolveEdge_eq_detach c (s c)) _))
    (resolveDart_smooth D c (s c) s)
    (congrArg (D.loops + ·) (D.resolveLoops_eq_detach c (s c)))

/-- The circles of a state of a smoothing are the circles of the state of the diagram that takes
the value `b` at the smoothed crossing. -/
theorem numCircles_resolve_extend (D : PD) (c : D.Crossing) (b : Bool)
    (t : (D.resolve c b).State) :
    (D.resolve c b).numCircles t =
      D.numCircles (fun j => if h : j = c then b else t (unskip c j h)) := by
  have key : ∀ s : D.State, s c = b → (fun x => s (skip c x)) = t →
      (D.resolve c b).numCircles t = D.numCircles s := by
    intro s hs ht
    subst hs ht
    exact numCircles_resolve D c s
  refine key _ (dif_pos rfl) ?_
  funext x
  change (if h : skip c x = c then b else t (unskip c (skip c x) h)) = t x
  rw [dif_neg (skip_ne c x)]
  exact congrArg t (unskip_skip c x)

/-! ### Smoothing one crossing: examples -/

theorem loops_resolve_kink_false : (kink.resolve (0 : Fin 1) false).loops = 2 := by decide

theorem loops_resolve_kink_true : (kink.resolve (0 : Fin 1) true).loops = 1 := by decide

theorem loops_resolve_kinkNeg_false : (kinkNeg.resolve (0 : Fin 1) false).loops = 1 := by decide

theorem loops_resolve_kinkNeg_true : (kinkNeg.resolve (0 : Fin 1) true).loops = 2 := by decide

theorem numComponents_resolve_kink_false :
    (kink.resolve (0 : Fin 1) false).numComponentsB = 2 := by decide

/-- The `A`-smoothing of a crossing of the Hopf link diagram is the positive curl. -/
theorem resolve_hopf_false_iso_kink : (hopf.resolve (0 : Fin 2) false).Iso kink :=
  ⟨rfl, Equiv.refl _, fun _ => 0, by decide, by decide⟩

/-- The `B`-smoothing of a crossing of the Hopf link diagram is the negative curl. -/
theorem resolve_hopf_true_iso_kinkNeg : (hopf.resolve (0 : Fin 2) true).Iso kinkNeg :=
  ⟨rfl, Equiv.refl _, fun _ => 1, by decide, by decide⟩

/-- The `B`-smoothing of a crossing of the left-handed trefoil is the Hopf link diagram. -/
theorem resolve_trefoilLeft_true_iso_hopf : (trefoilLeft.resolve (0 : Fin 3) true).Iso hopf :=
  ⟨rfl, Equiv.refl _, fun _ => 0, by decide, by decide⟩

/-- The `A`-smoothing of a crossing of the right-handed trefoil is the Hopf link diagram. -/
theorem resolve_trefoilRight_false_iso_hopf : (trefoilRight.resolve (0 : Fin 3) false).Iso hopf :=
  ⟨rfl, Equiv.refl _, fun c : Fin 2 => if c = 0 then 1 else 3, by decide, by decide⟩

theorem numComponents_resolve_trefoilLeft_false :
    (trefoilLeft.resolve (0 : Fin 3) false).numComponentsB = 1 := by decide

theorem numComponents_resolve_trefoilLeft_true :
    (trefoilLeft.resolve (0 : Fin 3) true).numComponentsB = 2 := by decide

theorem numComponents_resolve_trefoilRight_false :
    (trefoilRight.resolve (0 : Fin 3) false).numComponentsB = 2 := by decide

theorem numComponents_resolve_trefoilRight_true :
    (trefoilRight.resolve (0 : Fin 3) true).numComponentsB = 1 := by decide

/-- The `A`-smoothing of a crossing of the left-handed trefoil is an unknot diagram with two
positive curls: its all-`A` state has three circles, its all-`B` state one. -/
theorem numCircles_resolve_trefoilLeft_false :
    (trefoilLeft.resolve (0 : Fin 3) false).numCircles (fun _ => false) = 3 ∧
      (trefoilLeft.resolve (0 : Fin 3) false).numCircles (fun _ => true) = 1 := by decide

theorem numComponents_resolve_figureEight :
    (figureEight.resolve (0 : Fin 4) false).numComponentsB = 2 ∧
      (figureEight.resolve (0 : Fin 4) true).numComponentsB = 1 := by decide

/-- The smoothings of a crossing of a diagram on the sphere are diagrams on the sphere: smoothing
a crossing of a link diagram drawn in the plane gives a link diagram drawn in the plane. -/
theorem isPlanar_resolve {D : PD} (hD : D.IsPlanar) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).IsPlanar :=
  hD.of_smoothed c (fun _ => b) (skip c) (skip_injective c) (skip_ne c)
    (fun d hd => (exists_skip_eq_iff c d).2 hd)
    fun x => (resolveDart_edge D c b x).trans (congrFun (resolveEdge_eq_cut D c b) _)

theorem isPlanar_resolve_trefoilLeft :
    (trefoilLeft.resolve (0 : Fin 3) false).IsPlanar ∧
      (trefoilLeft.resolve (1 : Fin 3) true).IsPlanar := by decide

theorem isPlanar_resolve_figureEight :
    (figureEight.resolve (2 : Fin 4) false).IsPlanar ∧
      (figureEight.resolve (3 : Fin 4) true).IsPlanar := by decide

/-- The `A`-smoothing of a crossing of the left-handed trefoil is not the Hopf link diagram. -/
theorem not_iso_resolve_trefoilLeft_false_hopf :
    ¬ (trefoilLeft.resolve (0 : Fin 3) false).Iso hopf := by
  intro h
  have h1 := h.numComponents_eq
  revert h1
  decide

/-- The two smoothings of a crossing differ. -/
theorem resolve_kink_false_ne_true :
    kink.resolve (0 : Fin 1) false ≠ kink.resolve (0 : Fin 1) true := by
  intro h
  have h1 := congrArg PD.loops h
  revert h1
  decide

/-! ### Adding a circle -/

theorem numCrossings_addLoop (D : PD) : D.addLoop.numCrossings = D.numCrossings :=
  rfl

theorem loops_addLoop (D : PD) : D.addLoop.loops = D.loops + 1 :=
  rfl

/-- Adding a circle adds a component. -/
theorem numComponents_addLoop (D : PD) : D.addLoop.numComponentsB = D.numComponentsB + 1 :=
  Nat.add_assoc _ _ _ |>.symm

/-- Adding a circle adds a circle to every state. -/
theorem numCircles_addLoop (D : PD) (s : D.State) :
    D.addLoop.numCircles s = D.numCircles s + 1 :=
  Nat.add_assoc _ _ _ |>.symm

theorem ball_addLoop (D : PD) (c : D.Crossing) (k : ℕ) : D.addLoop.ball c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D.addLoop.ball c k ∪ (D.addLoop.ball c k).biUnion
        (fun c' => Finset.univ.image fun i => (D.edge (c', i)).1) =
      D.ball c k ∪ (D.ball c k).biUnion fun c' => Finset.univ.image fun i => (D.edge (c', i)).1
    rw [ih]
    rfl

/-- Adding a circle does not change the pieces of the diagram that contain crossings. -/
theorem numPieces_addLoop (D : PD) : D.addLoop.numPieces = D.numPieces := by
  have h : (fun c => D.addLoop.ball c D.numCrossings) = fun c => D.ball c D.numCrossings :=
    funext fun c => ball_addLoop D c _
  change (Finset.univ.image fun c => D.addLoop.ball c D.numCrossings).card = D.numPieces
  rw [h]
  rfl

/-- Adding a circle to a diagram on the sphere gives a diagram on the sphere. -/
theorem isPlanar_addLoop (D : PD) : D.addLoop.IsPlanar ↔ D.IsPlanar := by
  unfold IsPlanar
  rw [numPieces_addLoop]
  exact Iff.rfl

theorem addLoop_unlink (k : ℕ) : (unlink k).addLoop = unlink (k + 1) :=
  rfl

theorem addLoop_empty : Example.empty.addLoop = unknot :=
  rfl

theorem numComponents_addLoop_hopf : hopf.addLoop.numComponentsB = 3 := by decide

/-- The diagram with a circle added is a different diagram. -/
theorem not_iso_addLoop (D : PD) : ¬ D.addLoop.Iso D := by
  intro h
  have h1 : D.loops + 1 = D.loops := h.1
  omega

/-! ### The rules of the Kauffman bracket -/

section Bracket

open LaurentPolynomial LinkPoly

/-- Every state sum expands at a crossing.  Let a state with `i` crossings smoothed the `A` way,
`j` crossings smoothed the `B` way and `k` circles have the weight `a ^ i * b ^ j * w k`.  The sum
of the weights of the states of a diagram is `a` times the sum for the diagram with the crossing
`c` replaced by its `A`-smoothing plus `b` times the sum for the diagram with `c` replaced by its
`B`-smoothing: a bracket with `⟨D⟩ = a ⟨D_A⟩ + b ⟨D_B⟩`. -/
theorem sum_states_resolve {R : Type*} [CommRing R] (a b : R) (w : ℕ → R) (D : PD)
    (c : D.Crossing) :
    ∑ s : D.State, a ^ (Finset.univ.filter fun i => s i = false).card *
        b ^ (Finset.univ.filter fun i => s i = true).card * w (D.numCircles s) =
      a * ∑ t : (D.resolve c false).State, a ^ (Finset.univ.filter fun i => t i = false).card *
          b ^ (Finset.univ.filter fun i => t i = true).card *
          w ((D.resolve c false).numCircles t) +
        b * ∑ t : (D.resolve c true).State, a ^ (Finset.univ.filter fun i => t i = false).card *
          b ^ (Finset.univ.filter fun i => t i = true).card *
          w ((D.resolve c true).numCircles t) :=
  StateSum.sum_bracket_expand a b w (skip_injective c) (skip_ne c)
    (fun i hi => (exists_skip_eq_iff c i).2 hi) D.numCircles
    (D.resolve c false).numCircles (D.resolve c true).numCircles
    (fun s hs => (hs ▸ numCircles_resolve D c s).symm)
    (fun s hs => (hs ▸ numCircles_resolve D c s).symm)

/-- The rule of the Kauffman bracket at a crossing, for the state sum at a unit `A` of any
commutative ring: the sum for a diagram is `A` times the sum for the diagram with the crossing
replaced by its `A`-smoothing plus `A⁻¹` times the sum for the diagram with the crossing replaced
by its `B`-smoothing. -/
theorem bracketAt_resolve {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (c : D.Crossing) :
    bracketAt A D = (A : R) * bracketAt A (D.resolve c false) +
      ((A⁻¹ : Rˣ) : R) * bracketAt A (D.resolve c true) :=
  sum_states_resolve (A : R) ((A⁻¹ : Rˣ) : R)
    (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) D c

/-- The rule that defines the Kauffman bracket: at every crossing `c` of every diagram,
`⟨D⟩ = A ⟨D_A⟩ + A⁻¹ ⟨D_B⟩`, where `D_A` and `D_B` are the diagram with `c` replaced by its
`A`-smoothing and by its `B`-smoothing. -/
theorem kauffmanBracket_resolve (D : PD) (c : D.Crossing) :
    kauffmanBracket D = T 1 * kauffmanBracket (D.resolve c false) +
      T (-1) * kauffmanBracket (D.resolve c true) := by
  have h := bracketAt_resolve (isUnit_T (R := ℤ) 1).unit D c
  rw [inv_unit_T] at h
  exact h

/-- A further circle without crossings multiplies the Kauffman bracket by
`δ = -A ^ 2 - A ^ (-2)`: `⟨D ⊔ O⟩ = δ ⟨D⟩`. -/
theorem kauffmanBracket_addLoop (D : PD) :
    kauffmanBracket D.addLoop = (-T 2 - T (-2)) * kauffmanBracket D := by
  have h2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; rfl
  have h2' : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by rw [T_pow]; rfl
  unfold kauffmanBracket bracketAt
  rw [Finset.mul_sum, inv_unit_T, h2, h2']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [numCircles_addLoop D s, pow_succ]
  change _ = (-T 1 ^ 2 - T (-1) ^ 2) *
    (T 1 ^ _ * T (-1) ^ _ * (-T 1 ^ 2 - T (-1) ^ 2) ^ D.numCircles s)
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

/-- The Kauffman bracket of `k` circles without crossings is `δ ^ k`, where
`δ = -A ^ 2 - A ^ (-2)`; in particular the bracket of the empty diagram is `1`. -/
theorem kauffmanBracket_unlink (k : ℕ) : kauffmanBracket (unlink k) = (-T 2 - T (-2)) ^ k := by
  induction k with
  | zero =>
    have : IsEmpty (unlink 0).Crossing := (inferInstance : IsEmpty (Fin 0))
    have : Unique (unlink 0).State := Pi.uniqueOfIsEmpty _
    have h : ∀ s : (unlink 0).State, (unlink 0).numCircles s = 0 := by decide
    unfold kauffmanBracket bracketAt
    rw [Fintype.sum_unique, h]
    simp [Finset.univ_eq_empty]
  | succ k ih => rw [← addLoop_unlink, kauffmanBracket_addLoop, ih, pow_succ, mul_comm]

end Bracket

/-! ### The oriented state -/

/-- The oriented state chooses the `A`-smoothing exactly at the positive crossings. -/
theorem sign_eq_one_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = 1 ↔ D.orientedState o c = false := by
  have key : ∀ p q : Bool, (if (p != q) = true then (1 : ℤ) else -1) = 1 ↔ (p == q) = false := by
    decide
  rw [orientedState_apply]
  exact key _ _

/-- The oriented state chooses the `B`-smoothing exactly at the negative crossings. -/
theorem sign_eq_neg_one_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = -1 ↔ D.orientedState o c = true := by
  have key : ∀ p q : Bool, (if (p != q) = true then (1 : ℤ) else -1) = -1 ↔ (p == q) = true := by
    decide
  rw [orientedState_apply]
  exact key _ _

/-- Each arc of the smoothing of the oriented state joins a dart at which a strand arrives to a
dart at which a strand leaves. -/
theorem out_smooth_orientedState (D : PD) (o : D.Orientation) (d : D.Dart) :
    o.out (D.smooth (D.orientedState o) d) = !o.out d := by
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ i,
      f (if (decide (i = 1 ∨ i = 3) == v) = ((f 0 == f 1) == v) then i + 1 else i - 1) = !f i := by
    decide
  obtain ⟨c, i⟩ := d
  have h := key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i
  show o.out (if D.isOver (c, i) = D.orientedState o c then (c, i + 1) else (c, i - 1)) =
    !o.out (c, i)
  rw [D.isOver_eq c i, D.orientedState_apply o c]
  by_cases hc : (decide (i = 1 ∨ i = 3) == D.oddOver c) =
      ((o.out (c, 0) == o.out (c, 1)) == D.oddOver c)
  · rw [if_pos hc] at h ⊢
    exact h
  · rw [if_neg hc] at h ⊢
    exact h

/-- The oriented state is the only state whose smoothing respects the directions of the
strands. -/
theorem eq_orientedState (D : PD) (o : D.Orientation) (s : D.State)
    (h : ∀ d, o.out (D.smooth s d) = !o.out d) : s = D.orientedState o := by
  have key : ∀ (f : ZMod 4 → Bool) (v t : Bool), (∀ j, f (j + 2) = !f j) →
      (∀ i, f (if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) = !f i) →
      t = ((f 0 == f 1) == v) := by
    decide
  funext c
  rw [orientedState_apply]
  refine key (fun j => o.out (c, j)) (D.oddOver c) (s c) (fun j => o.out_opp (c, j)) fun i => ?_
  have hi := h (c, i)
  unfold smooth at hi
  rw [D.isOver_eq c i] at hi
  by_cases hc : (decide (i = 1 ∨ i = 3) == D.oddOver c) = s c
  · rw [if_pos hc] at hi ⊢
    exact hi
  · rw [if_neg hc] at hi ⊢
    exact hi

theorem orientedState_trefoilLeft :
    trefoilLeft.orientedState trefoilLeftOrientation = fun _ => true := by decide

theorem orientedState_trefoilRight :
    trefoilRight.orientedState trefoilRightOrientation = fun _ => false := by decide

theorem orientedState_hopf : hopf.orientedState hopfOrientation = fun _ => false := by decide

theorem orientedState_hopfNeg : hopf.orientedState hopfOrientationNeg = fun _ => true := by decide

/-- Reversing all strands does not change the oriented state. -/
theorem orientedState_trefoilLeft_rev :
    trefoilLeft.orientedState trefoilLeftOrientationRev =
      trefoilLeft.orientedState trefoilLeftOrientation := by decide

/-- The standard diagrams of the trefoil and of the figure-eight knot have two and three Seifert
circles. -/
theorem numCircles_orientedState :
    trefoilLeft.numCircles (trefoilLeft.orientedState trefoilLeftOrientation) = 2 ∧
      trefoilRight.numCircles (trefoilRight.orientedState trefoilRightOrientation) = 2 ∧
      figureEight.numCircles (figureEight.orientedState figureEightOrientation) = 3 := by
  decide

/-- The all-`A` state of the left-handed trefoil does not respect the orientation. -/
theorem orientedState_trefoilLeft_ne :
    trefoilLeft.orientedState trefoilLeftOrientation ≠ fun _ => false := by decide

end ResolveSanity

end PD

end Diagram
