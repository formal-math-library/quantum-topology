/-
Relation (iv) of the planar algebra BMW is a third Reidemeister move of diagram codes.
-/
import Canon.Lemmas.BMWPlanar.BridgeErase
import Canon.Lemmas.BMWPlanar.BridgeMoves
import Canon.Diagram.Reidemeister

/-!
# Relation (iv) as a third Reidemeister move

The two sides of relation (iv) of the planar algebra BMW are three boxes at the crossings of three
strings that bound a triangle.  This file shows that codes which have the arcs of two lists of
named slices that differ by the two sides of the relation differ by a third Reidemeister move
(`PlanarAlgebraB.BMW.Model.Presents.isOmega3`).

The pairings of the two lists differ only at the three points that hang at the place of the
relation, at the marks and darts of the three boxes and at the legs of the two caps.  Both are
conjugates of the pairing before the relation by permutations of these thirty-one points, and
such permutations are computed in a finite model (`TPt`): a cut of the pairing multiplies the
conjugating permutation by a transposition.  The comparison of the two sides, after the exchange
of passages at the triangle and quarter turns of the three boxes, is then a finite check.  Points
that hang may be partners of each other; the model does not need to know.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### A finite model of the points at a triangle -/

/-- The points of the model: three points that hang, the darts and the marks of three boxes,
and the legs of two caps. -/
private inductive TPt : Type
  | hang (j : Fin 3)
  | dart (c : Fin 3) (k : ZMod 4)
  | mark (c : Fin 3) (k : ZMod 4)
  | leg (m : Fin 2) (b : Bool)
  deriving DecidableEq

namespace TPt

/-- A statement about all points of the model is a statement about the points of each kind. -/
private theorem forall_iff {P : TPt → Prop} : (∀ n, P n) ↔
    (∀ j, P (hang j)) ∧ (∀ c k, P (dart c k)) ∧ (∀ c k, P (mark c k)) ∧ ∀ m b, P (leg m b) :=
  ⟨fun h => ⟨fun _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _⟩,
    fun h n => by
      cases n
      · exact h.1 _
      · exact h.2.1 _ _
      · exact h.2.2.1 _ _
      · exact h.2.2.2 _ _⟩

private instance {P : TPt → Prop} [DecidablePred P] : Decidable (∀ n, P n) :=
  decidable_of_iff _ forall_iff.symm

/-- The pairing of the named points of the model before anything is read. -/
private def base : TPt → TPt
  | hang j => hang j
  | dart c k => mark c k
  | mark c k => dart c k
  | leg m b => leg m (!b)

/-- The points of the model that carry a name: all but the three that hang. -/
private def IsNamed : TPt → Bool
  | hang _ => false
  | _ => true

private theorem isNamed_base {n : TPt} (h : n.IsNamed = true) : n.base.IsNamed = true := by
  cases n <;> first | rfl | exact absurd h (by simp [IsNamed])

/-- A pairing of the model is kept as the permutation that conjugates the first pairing into
it; this is the permutation after the pair `a`, `b` is cut out. -/
private def dt (A : Equiv.Perm TPt) (a b : TPt) : Equiv.Perm TPt :=
  Equiv.swap a (A (A.symm b).base) * A

end TPt

/-- A slice of the model: a cap with one of the two names, a cup, or a box with one of the three
names, at a place counted from the first of the three points that hang. -/
private inductive TSlice : Type
  | cap (m : Fin 2) (t : ℕ)
  | cup (t : ℕ)
  | box (c : Fin 3) (t : ℕ) (lab : Label 2)

/-- A state of the model: the permutation that conjugates the first pairing into the pairing of
the state, and the points that hang in place of the three points. -/
private structure TSt where
  /-- The conjugating permutation. -/
  A : Equiv.Perm TPt
  /-- The points that hang. -/
  w : List TPt

namespace TSt

/-- A slice of the model is read; there is no result when the slice does not fit or a pair to
be cut out is not known to the model. -/
private def step (T : TSt) : TSlice → Option TSt
  | .cap m t =>
    if t ≤ T.w.length then
      some ⟨T.A, T.w.take t ++ TPt.leg m false :: TPt.leg m true :: T.w.drop t⟩
    else none
  | .cup t =>
    match T.w.drop t with
    | a :: b :: rest =>
      if (T.A.symm b).IsNamed = true ∧ a ≠ T.A (T.A.symm b).base then
        some ⟨TPt.dt T.A a b, T.w.take t ++ rest⟩
      else none
    | _ => none
  | .box c t _ =>
    match T.w.drop t with
    | a :: b :: rest =>
      if (T.A.symm (TPt.mark c 0)).IsNamed = true ∧
          ((TPt.dt T.A a (TPt.mark c 0)).symm (TPt.mark c 3)).IsNamed = true then
        some ⟨TPt.dt (TPt.dt T.A a (TPt.mark c 0)) b (TPt.mark c 3),
          T.w.take t ++ TPt.mark c 1 :: TPt.mark c 2 :: rest⟩
      else none
    | _ => none

/-- A list of slices of the model is read. -/
private def read (T : TSt) : List TSlice → Option TSt
  | [] => some T
  | sl :: w => (T.step sl).bind fun T' => T'.read w

end TSt

/-! ### The two sides of the relation in the model -/

namespace TPt

/-- The conjugating permutation of the left side. -/
private def permL : Equiv.Perm TPt :=
  dt (dt (dt (dt (dt (dt (dt 1 (hang 0) (mark 0 0)) (hang 1) (mark 0 3)) (hang 2) (mark 1 0))
    (leg 0 false) (mark 1 3)) (mark 0 2) (mark 1 1)) (mark 0 1) (mark 2 0)) (mark 1 2) (mark 2 3)

/-- The conjugating permutation of the right side. -/
private def permR : Equiv.Perm TPt :=
  dt (dt (dt (dt (dt (dt (dt (dt 1 (hang 2) (mark 2 0)) (leg 0 false) (mark 2 3))
    (hang 1) (mark 2 1)) (hang 0) (mark 1 0)) (mark 2 2) (mark 1 3)) (leg 0 true) (mark 0 0))
    (leg 1 false) (mark 0 3)) (mark 1 2) (mark 0 1)

/-- The exchange of passages at the triangle with corners at the dart `1` of the first box, the
dart `1` of the second and the dart `3` of the third. -/
private def permP : Equiv.Perm TPt :=
  Equiv.swap (dart 0 2) (dart 1 3) * Equiv.swap (dart 0 0) (dart 1 1) *
    Equiv.swap (dart 1 2) (dart 2 1) * Equiv.swap (dart 1 0) (dart 2 3) *
    Equiv.swap (dart 2 0) (dart 0 3) * Equiv.swap (dart 2 2) (dart 0 1)

/-- The quarter turns of the three boxes. -/
private def quarter (c : Fin 3) : ZMod 4 :=
  if c = 1 then 3 else 1

/-- The quarter turns of the darts of the three boxes. -/
private def permD : Equiv.Perm TPt where
  toFun
    | dart c k => dart c (k + quarter c)
    | n => n
  invFun
    | dart c k => dart c (k - quarter c)
    | n => n
  left_inv n := by cases n <;> simp
  right_inv n := by cases n <;> simp

/-- The permutation that carries the flipped left side to the right side: the quarter turns of
the darts, and the points that hang after the left side go to those after the right side. -/
private def permT : Equiv.Perm TPt :=
  permD * Equiv.swap (mark 2 1) (mark 1 1) * Equiv.swap (mark 2 2) (mark 0 2) *
    Equiv.swap (leg 0 true) (leg 1 true)

/-- The points of the model that are not compared: those cut out by the left side, and the legs
of the second cap. -/
private def dead : TPt → Bool
  | hang _ => true
  | mark c k => decide (c ≠ 2 ∨ k = 0 ∨ k = 3)
  | leg m b => decide (m = 1 ∨ b = false)
  | dart _ _ => false

end TPt

/-- The left side of the relation. -/
private def leftWord : List TSlice :=
  [.box 0 0 Label.Q, .cap 0 3, .box 1 2 Label.Q, .cup 1, .box 2 0 Label.R]

/-- The right side of the relation. -/
private def rightWord : List TSlice :=
  [.cap 0 3, .box 2 2 Label.Q, .cup 1, .box 1 0 Label.R, .cap 1 3, .box 0 2 Label.R, .cup 1]

/-- The state of the model before the relation. -/
private def TSt.start : TSt :=
  ⟨1, [.hang 0, .hang 1, .hang 2]⟩

/-- The state of the model after the left side. -/
private def TSt.left : TSt :=
  ⟨TPt.permL, [.mark 2 1, .mark 2 2, .leg 0 true]⟩

/-- The state of the model after the right side. -/
private def TSt.right : TSt :=
  ⟨TPt.permR, [.mark 1 1, .mark 0 2, .leg 1 true]⟩

/-- The state of the model after the left side, with the passages at the triangle exchanged. -/
private def TSt.flipped : TSt :=
  ⟨TPt.permP * TPt.permL, [.mark 2 1, .mark 2 2, .leg 0 true]⟩

/-- The model reads the left side. -/
private theorem read_leftWord : TSt.start.read leftWord = some TSt.left := by
  rfl

/-- The model reads the right side. -/
private theorem read_rightWord : TSt.start.read rightWord = some TSt.right := by
  rfl

namespace TPt

set_option maxRecDepth 100000 in
/-- The permutation that compares the two sides fixes the three points that hang. -/
private theorem permC_hang (j : Fin 3) :
    (permR.symm * permT * (permP * permL)) (hang j) = hang j := by
  revert j
  decide

set_option maxRecDepth 100000 in
/-- The permutation that compares the two sides commutes with the first pairing at the named
points that the flipped left side carries to points of comparison. -/
private theorem permC_good : ∀ n, dead ((permP * permL) n) = false →
    IsNamed n = false ∨ (IsNamed ((permR.symm * permT * (permP * permL)) n) = true ∧
      base ((permR.symm * permT * (permP * permL)) n) =
        (permR.symm * permT * (permP * permL)) (base n)) := by
  decide

set_option maxRecDepth 100000 in
/-- After the left side, the dart `2` of the first box is joined to the dart `1` of the
second. -/
private theorem permL_edge_zero : (permL.symm (dart 0 2)).IsNamed = true ∧
    permL (permL.symm (dart 0 2)).base = dart 1 1 := by
  decide

set_option maxRecDepth 100000 in
/-- After the left side, the dart `2` of the second box is joined to the dart `3` of the
third. -/
private theorem permL_edge_one : (permL.symm (dart 1 2)).IsNamed = true ∧
    permL (permL.symm (dart 1 2)).base = dart 2 3 := by
  decide

set_option maxRecDepth 100000 in
/-- After the left side, the dart `0` of the third box is joined to the dart `1` of the
first. -/
private theorem permL_edge_two : (permL.symm (dart 2 0)).IsNamed = true ∧
    permL (permL.symm (dart 2 0)).base = dart 0 1 := by
  decide

set_option maxRecDepth 100000 in
/-- The points that are not compared are partners of each other in the flipped left side. -/
private theorem dead_closed : ∀ m, dead m = true → IsNamed ((permP * permL).symm m) = true ∧
    dead ((permP * permL) (base ((permP * permL).symm m))) = true := by
  decide

end TPt

/-! ### The model in the points of a network -/

section Embedding

variable (x : Fin 3 → Pt) (ν : Fin 3 → ℕ) (μ : Fin 2 → ℕ)

/-- The points of the model as points of a network: the three points `x` that hang, the boxes
named `ν` and the caps named `μ`. -/
private def emb : TPt → Pt
  | .hang j => x j
  | .dart c k => Pt.dart (ν c) k
  | .mark c k => Pt.mark (ν c) k
  | .leg m b => Pt.leg (μ m) b

/-- The slices of the model as named slices, `i` places from the left. -/
private def toSlice (i : ℕ) : TSlice → ℕ × Slice Label
  | .cap m t => (μ m, Slice.cap (i + t))
  | .cup t => (0, Slice.cup (i + t))
  | .box c t lab => (ν c, Slice.box (i + t) lab)

variable {x ν μ}

/-- Different points of the model are different points of the network. -/
private theorem emb_injective (hx : Function.Injective x) (hν : Function.Injective ν)
    (hμ : Function.Injective μ) (hxd : ∀ j c k, x j ≠ Pt.dart c k)
    (hxm : ∀ j c k, x j ≠ Pt.mark (ν c) k) (hxl : ∀ j m b, x j ≠ Pt.leg (μ m) b) :
    Function.Injective (emb x ν μ) := by
  intro a b h
  cases a <;> cases b <;> simp only [emb, Pt.dart.injEq, Pt.mark.injEq, Pt.leg.injEq,
    reduceCtorEq] at h
  · rw [hx h]
  · exact absurd h (hxd _ _ _)
  · exact absurd h (hxm _ _ _)
  · exact absurd h (hxl _ _ _)
  · exact absurd h.symm (hxd _ _ _)
  · rw [hν h.1, h.2]
  · exact absurd h.symm (hxm _ _ _)
  · rw [hν h.1, h.2]
  · exact absurd h.symm (hxl _ _ _)
  · rw [hμ h.1, h.2]

variable (hι : Function.Injective (emb x ν μ))

/-- A product of permutations of the model, as a permutation of the points. -/
private theorem lift_mul (A B : Equiv.Perm TPt) :
    liftPerm hι (A * B) = liftPerm hι A * liftPerm hι B :=
  (@Equiv.Perm.extendDomain_mul TPt Pt (· ∈ Set.range (emb x ν μ)) (Classical.decPred _)
    (Equiv.ofInjective _ hι) A B).symm

/-- The inverse of a permutation of the model, as a permutation of the points. -/
private theorem lift_symm (A : Equiv.Perm TPt) : (liftPerm hι A).symm = liftPerm hι A.symm :=
  @Equiv.Perm.extendDomain_symm TPt Pt A (· ∈ Set.range (emb x ν μ)) (Classical.decPred _)
    (Equiv.ofInjective _ hι)

private theorem lift_symm_emb (A : Equiv.Perm TPt) (n : TPt) :
    (liftPerm hι A).symm (emb x ν μ n) = emb x ν μ (A.symm n) := by
  rw [lift_symm, liftPerm_apply]

/-- A transposition of the model is the transposition of the two points. -/
private theorem lift_swap (a b : TPt) :
    liftPerm hι (Equiv.swap a b) = Equiv.swap (emb x ν μ a) (emb x ν μ b) := by
  ext y
  by_cases hy : y ∈ Set.range (emb x ν μ)
  · obtain ⟨n, rfl⟩ := hy
    rw [liftPerm_apply, hι.swap_apply]
  · rw [liftPerm_of_notMem hι _ hy, Equiv.swap_apply_of_ne_of_ne (fun h => hy ⟨a, h.symm⟩)
      fun h => hy ⟨b, h.symm⟩]

/-- The pairing of the state `S₀` conjugated by a permutation of the model. -/
private noncomputable def cj (S₀ : St) (A : Equiv.Perm TPt) : Pt → Pt :=
  fun y => liftPerm hι A (S₀.e ((liftPerm hι A).symm y))

/-- The state of the network for a state of the model: the pairing of `S₀` conjugated, and the
points of the model that hang between the points `l` and `r`. -/
private noncomputable def TSt.st (S₀ : St) (l r : List Pt) (T : TSt) : St :=
  ⟨cj hι S₀ T.A, l ++ T.w.map (emb x ν μ) ++ r, S₀.loops⟩

/-- The pairing conjugated by the identity. -/
private theorem cj_one (S₀ : St) : cj hι S₀ 1 = S₀.e := by
  funext y
  have h1 : liftPerm hι 1 = 1 := by
    ext z
    by_cases hz : z ∈ Set.range (emb x ν μ)
    · obtain ⟨n, rfl⟩ := hz
      rw [liftPerm_apply]
      rfl
    · rw [liftPerm_of_notMem hι _ hz]
      rfl
  show liftPerm hι 1 (S₀.e ((liftPerm hι 1).symm y)) = S₀.e y
  rw [h1]
  rfl

/-- Carrying the pairing of a state of the model along by a permutation of the model. -/
private theorem conj_st (S₀ : St) (l r : List Pt) (T : TSt) (B : Equiv.Perm TPt) :
    conj (liftPerm hι B) (T.st hι S₀ l r) = TSt.st hι S₀ l r ⟨B * T.A, T.w⟩ := by
  refine St.ext ?_ rfl rfl
  funext y
  show liftPerm hι B (liftPerm hι T.A (S₀.e ((liftPerm hι T.A).symm ((liftPerm hι B).symm y)))) =
    liftPerm hι (B * T.A) (S₀.e ((liftPerm hι (B * T.A)).symm y))
  rw [lift_mul]
  rfl

/-- A conjugate of a pairing is a pairing. -/
private theorem isPairing_cj {S₀ : St} (h : IsPairing S₀.e) (A : Equiv.Perm TPt) :
    IsPairing (cj hι S₀ A) := by
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · show liftPerm hι A
      (S₀.e ((liftPerm hι A).symm (liftPerm hι A (S₀.e ((liftPerm hι A).symm y))))) = y
    rw [Equiv.symm_apply_apply, h.1, Equiv.apply_symm_apply]
  · have hy' : liftPerm hι A (S₀.e ((liftPerm hι A).symm y)) = y := hy
    exact h.2 ((liftPerm hι A).symm y) (by rw [Equiv.eq_symm_apply]; exact hy')

variable {S₀ : St}
  (hbase : ∀ n : TPt, n.IsNamed = true → S₀.e (emb x ν μ n) = emb x ν μ n.base)

include hbase in
/-- The partner, in a conjugated pairing, of a point of the model known to the model. -/
private theorem cj_emb (A : Equiv.Perm TPt) {n : TPt} (hn : (A.symm n).IsNamed = true) :
    cj hι S₀ A (emb x ν μ n) = emb x ν μ (A (A.symm n).base) := by
  show liftPerm hι A (S₀.e ((liftPerm hι A).symm (emb x ν μ n))) = _
  rw [lift_symm_emb, hbase _ hn, liftPerm_apply]

include hbase in
/-- A pair of points of the model is cut out of a conjugated pairing. -/
private theorem detach_cj (A : Equiv.Perm TPt) (a : TPt) {b : TPt}
    (hb : (A.symm b).IsNamed = true) :
    detach (cj hι S₀ A) (emb x ν μ a) (emb x ν μ b) = cj hι S₀ (TPt.dt A a b) := by
  funext d
  show Equiv.swap (emb x ν μ a) (cj hι S₀ A (emb x ν μ b))
    (cj hι S₀ A (Equiv.swap (emb x ν μ a) (cj hι S₀ A (emb x ν μ b)) d)) = _
  rw [cj_emb hι hbase A hb, ← lift_swap hι]
  have hs : (liftPerm hι (Equiv.swap a (A (A.symm b).base))).symm =
      liftPerm hι (Equiv.swap a (A (A.symm b).base)) := by
    rw [lift_symm, Equiv.symm_swap]
  show _ = liftPerm hι (Equiv.swap a (A (A.symm b).base) * A)
    (S₀.e ((liftPerm hι (Equiv.swap a (A (A.symm b).base) * A)).symm d))
  rw [lift_mul]
  show _ = liftPerm hι (Equiv.swap a (A (A.symm b).base)) (liftPerm hι A (S₀.e ((liftPerm hι A).symm
    ((liftPerm hι (Equiv.swap a (A (A.symm b).base))).symm d))))
  rw [hs]
  rfl

include hbase in
/-- Reading a slice of the model is reading the slice in the network. -/
private theorem step_st (he₀ : IsPairing S₀.e) {l r : List Pt} {i : ℕ} (hl : l.length = i)
    {T T' : TSt} {sl : TSlice} (h : T.step sl = some T') :
    Model.step (T.st hι S₀ l r) (toSlice ν μ i sl) = T'.st hι S₀ l r := by
  have hw : ∀ t, l ++ T.w.map (emb x ν μ) ++ r =
      l ++ (T.w.take t).map (emb x ν μ) ++ ((T.w.drop t).map (emb x ν μ) ++ r) := by
    intro t
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.map _ _),
      ← List.map_append, List.take_append_drop]
  cases sl with
  | cap m t =>
    simp only [TSt.step] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    show capStep (μ m) (i + t) _ = _
    rw [capStep_of_row (μ m) (l := l ++ (T.w.take t).map (emb x ν μ))
      (r := (T.w.drop t).map (emb x ν μ) ++ r)
      (hw t) (by simp [hl, ht])]
    refine St.ext rfl ?_ rfl
    simp [TSt.st, emb]
  | cup t =>
    simp only [TSt.step] at h
    rcases hd : T.w.drop t with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hd] at h; exact absurd h (by simp)
    · rw [hd] at h; exact absurd h (by simp)
    · rw [hd] at h
      simp only at h
      split_ifs at h with hc
      obtain rfl := Option.some.inj h
      have ht : t ≤ T.w.length := by
        by_contra hcon
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        exact absurd hd (by simp)
      show cupStep (i + t) _ = _
      rw [cupStep_of_row (l := l ++ (T.w.take t).map (emb x ν μ)) (p := emb x ν μ a)
        (q := emb x ν μ b) (r := rest.map (emb x ν μ) ++ r)
        (by have h2 := hw t
            rw [hd, List.map_cons, List.map_cons] at h2
            exact h2)
        (by simp [hl, ht])]
      have hne : (T.st hι S₀ l r).e (emb x ν μ a) ≠ emb x ν μ b := by
        intro hab
        have := ((isPairing_cj hι he₀ T.A).apply_eq_iff).1 hab
        rw [cj_emb hι hbase T.A hc.1] at this
        exact hc.2 (hι this)
      refine St.ext (detach_cj hι hbase T.A a hc.1) ?_ ?_
      · simp [TSt.st]
      · show S₀.loops + (if (T.st hι S₀ l r).e (emb x ν μ a) = emb x ν μ b then 1 else 0) = S₀.loops
        rw [if_neg hne, Nat.add_zero]
  | box c t lab =>
    simp only [TSt.step] at h
    rcases hd : T.w.drop t with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hd] at h; exact absurd h (by simp)
    · rw [hd] at h; exact absurd h (by simp)
    · rw [hd] at h
      simp only at h
      split_ifs at h with hc
      obtain rfl := Option.some.inj h
      have ht : t ≤ T.w.length := by
        by_contra hcon
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        exact absurd hd (by simp)
      show boxStep (ν c) (i + t) _ = _
      rw [boxStep_of_row (ν c) (l := l ++ (T.w.take t).map (emb x ν μ)) (p := emb x ν μ a)
        (q := emb x ν μ b) (r := rest.map (emb x ν μ) ++ r)
        (by have h2 := hw t
            rw [hd, List.map_cons, List.map_cons] at h2
            exact h2)
        (by simp [hl, ht])]
      refine St.ext ?_ ?_ rfl
      · show detach (detach (cj hι S₀ T.A) (emb x ν μ a) (emb x ν μ (TPt.mark c 0)))
          (emb x ν μ b) (emb x ν μ (TPt.mark c 3)) = _
        rw [detach_cj hι hbase T.A a hc.1, detach_cj hι hbase _ b hc.2]
        rfl
      · simp [TSt.st, emb]

include hbase in
/-- Reading a list of slices of the model is reading the slices in the network. -/
private theorem read_st (he₀ : IsPairing S₀.e) {l r : List Pt} {i : ℕ} (hl : l.length = i)
    {w : List TSlice} : ∀ {T T' : TSt}, T.read w = some T' →
      runWord (w.map (toSlice ν μ i)) (T.st hι S₀ l r) = T'.st hι S₀ l r := by
  induction w with
  | nil =>
    intro T T' h
    obtain rfl := Option.some.inj h
    rfl
  | cons sl w ih =>
    intro T T' h
    rcases hs : T.step sl with _ | T₁
    · simp [TSt.read, hs] at h
    · have h' : T₁.read w = some T' := by simpa [TSt.read, hs] using h
      rw [List.map_cons, runWord_cons, step_st hι hbase he₀ hl hs]
      exact ih h'

include hbase in
/-- A permutation of the model that fixes the three points that hang commutes with the pairing
of `S₀` at the partner of a point that is not a named point of the model. -/
private theorem lift_apply_e (he₀ : IsPairing S₀.e) {C : Equiv.Perm TPt}
    (hfix : ∀ j, C (TPt.hang j) = TPt.hang j) {z : Pt}
    (hz : ∀ m : TPt, m.IsNamed = true → z ≠ emb x ν μ m) :
    liftPerm hι C (S₀.e z) = S₀.e z := by
  by_cases hu : S₀.e z ∈ Set.range (emb x ν μ)
  · obtain ⟨m, hm⟩ := hu
    rcases hn : m.IsNamed with _ | _
    · cases m with
      | hang j => rw [← hm, liftPerm_apply, hfix]
      | dart c k => exact absurd hn (by simp [TPt.IsNamed])
      | mark c k => exact absurd hn (by simp [TPt.IsNamed])
      | leg m b => exact absurd hn (by simp [TPt.IsNamed])
    · exfalso
      refine hz m.base (TPt.isNamed_base hn) ?_
      rw [← hbase m hn, hm, he₀.1]
  · exact liftPerm_of_notMem hι _ hu

include hbase in
/-- The pairings of two states of the model correspond, up to a permutation `T` of the model,
on the points of the network other than a set `dead` of points of the model, when this is so in
the model. -/
private theorem agree_cj (he₀ : IsPairing S₀.e) {A B T : Equiv.Perm TPt} {dead : TPt → Bool}
    (hfix : ∀ j, (A.symm * T * B) (TPt.hang j) = TPt.hang j)
    (hgood : ∀ n, dead (B n) = false → n.IsNamed = false ∨
      (((A.symm * T * B) n).IsNamed = true ∧
        ((A.symm * T * B) n).base = (A.symm * T * B) n.base))
    (hclosed : ∀ m, dead m = true →
      (B.symm m).IsNamed = true ∧ dead (B (B.symm m).base) = true) :
    Agree (liftPerm hι T) {y | ∀ n, y = emb x ν μ n → dead n = false} (cj hι S₀ A)
      (cj hι S₀ B) := by
  refine ⟨isPairing_cj hι he₀ A, isPairing_cj hι he₀ B, fun y hy n hn => ?_, fun y hy => ?_⟩
  · by_contra hd
    obtain ⟨h1, h2⟩ := hclosed n (by simpa using hd)
    have hy' : y = cj hι S₀ B (emb x ν μ n) := by rw [← hn, (isPairing_cj hι he₀ B).1]
    rw [cj_emb hι hbase B h1] at hy'
    rw [hy _ hy'] at h2
    exact absurd h2 (by simp)
  · -- the point `z` with `y = lift B z`
    have key : S₀.e (liftPerm hι (A.symm * T * B) ((liftPerm hι B).symm y)) =
        liftPerm hι (A.symm * T * B) (S₀.e ((liftPerm hι B).symm y)) := by
      by_cases hz : (liftPerm hι B).symm y ∈ Set.range (emb x ν μ)
      · obtain ⟨n, hn⟩ := hz
        have hyn : y = emb x ν μ (B n) := by
          rw [← liftPerm_apply hι, hn, Equiv.apply_symm_apply]
        rw [← hn]
        rcases hnamed : n.IsNamed with _ | _
        · have hfn : (A.symm * T * B) n = n := by
            cases n with
            | hang j => exact hfix j
            | dart c k => exact absurd hnamed (by simp [TPt.IsNamed])
            | mark c k => exact absurd hnamed (by simp [TPt.IsNamed])
            | leg m b => exact absurd hnamed (by simp [TPt.IsNamed])
          rw [liftPerm_apply, hfn]
          refine (lift_apply_e hι hbase he₀ hfix fun m hm h => ?_).symm
          rw [hι h, hm] at hnamed
          exact absurd hnamed (by simp)
        · rcases hgood n (hy _ hyn) with h | ⟨h1, h2⟩
          · rw [h] at hnamed
            exact absurd hnamed (by simp)
          · rw [liftPerm_apply, hbase _ h1, h2, hbase _ hnamed, liftPerm_apply]
      · rw [liftPerm_of_notMem hι _ hz]
        exact (lift_apply_e hι hbase he₀ hfix fun m _ h => hz ⟨m, h.symm⟩).symm
    show liftPerm hι A (S₀.e ((liftPerm hι A).symm (liftPerm hι T y))) =
      liftPerm hι T (liftPerm hι B (S₀.e ((liftPerm hι B).symm y)))
    have h1 : (liftPerm hι A).symm (liftPerm hι T y) =
        liftPerm hι (A.symm * T * B) ((liftPerm hι B).symm y) := by
      rw [lift_mul, lift_mul, ← lift_symm]
      show _ = (liftPerm hι A).symm (liftPerm hι T (liftPerm hι B ((liftPerm hι B).symm y)))
      rw [Equiv.apply_symm_apply]
    rw [h1, key, lift_mul, lift_mul, ← lift_symm]
    show liftPerm hι A ((liftPerm hι A).symm (liftPerm hι T (liftPerm hι B _))) = _
    rw [Equiv.apply_symm_apply]

include hbase in
/-- Two states of the model correspond as states of the network when this is so in the
model. -/
private theorem sim_st (he₀ : IsPairing S₀.e) {TA TB : TSt} {T : Equiv.Perm TPt}
    {dead : TPt → Bool}
    (hfix : ∀ j, (TA.A.symm * T * TB.A) (TPt.hang j) = TPt.hang j)
    (hgood : ∀ n, dead (TB.A n) = false → n.IsNamed = false ∨
      (((TA.A.symm * T * TB.A) n).IsNamed = true ∧
        ((TA.A.symm * T * TB.A) n).base = (TA.A.symm * T * TB.A) n.base))
    (hclosed : ∀ m, dead m = true →
      (TB.A.symm m).IsNamed = true ∧ dead (TB.A (TB.A.symm m).base) = true)
    (hw : TA.w = TB.w.map T) (hlive : ∀ n ∈ TB.w, dead n = false) {l r : List Pt}
    (hlr : ∀ y ∈ l ++ r, y ∉ Set.range (emb x ν μ))
    (hnd : (TB.st hι S₀ l r).row.Nodup)
    (hmarker : ∀ y ∈ (TB.st hι S₀ l r).row, ∀ c k, y ≠ Pt.dart c k) :
    Sim (liftPerm hι T) {y | ∀ n, y = emb x ν μ n → dead n = false} (TA.st hι S₀ l r)
      (TB.st hι S₀ l r) := by
  have hfixl : ∀ l' : List Pt, (∀ y ∈ l', y ∉ Set.range (emb x ν μ)) →
      l'.map (liftPerm hι T) = l' := by
    intro l' hl'
    conv_rhs => rw [← List.map_id l']
    exact List.map_congr_left fun y hy => liftPerm_of_notMem hι _ (hl' y hy)
  refine
    { toAgree := agree_cj hι hbase he₀ hfix hgood hclosed
      nodup' := hnd
      marker' := hmarker
      row := ?_
      row_mem := ?_ }
  · show l ++ TA.w.map (emb x ν μ) ++ r = (l ++ TB.w.map (emb x ν μ) ++ r).map (liftPerm hι T)
    rw [List.map_append, List.map_append, hfixl l fun y hy => hlr y (List.mem_append_left _ hy),
      hfixl r fun y hy => hlr y (List.mem_append_right _ hy), hw, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun n _ => (liftPerm_apply hι T n).symm
  · intro y hy n hn
    have hy' : y ∈ l ++ TB.w.map (emb x ν μ) ++ r := hy
    rw [List.mem_append, List.mem_append] at hy'
    rcases hy' with (hy' | hy') | hy'
    · exact absurd ⟨n, hn.symm⟩ (hlr y (List.mem_append_left _ hy'))
    · obtain ⟨n', hn', rfl⟩ := List.mem_map.1 hy'
      rw [← hι hn]
      exact hlive n' hn'
    · exact absurd ⟨n, hn.symm⟩ (hlr y (List.mem_append_right _ hy'))

end Embedding

/-! ### The relation below a state of a network -/

/-- The place of the relation below the state `S₀`: three points `x` that hang side by side
between the points `l` and `r`, and names `ν` of three boxes and `μ` of two caps that are
different and fresh. -/
private structure TFrame (S₀ : St) (x : Fin 3 → Pt) (ν : Fin 3 → ℕ) (μ : Fin 2 → ℕ)
    (l r : List Pt) : Prop where
  wf : WF S₀
  row : S₀.row = l ++ x 0 :: x 1 :: x 2 :: r
  injν : Function.Injective ν
  injμ : Function.Injective μ
  mark : ∀ c k, S₀.e (Pt.mark (ν c) k) = Pt.dart (ν c) k ∧ Pt.mark (ν c) k ∉ S₀.row
  leg : ∀ m b, S₀.e (Pt.leg (μ m) b) = Pt.leg (μ m) (!b) ∧ Pt.leg (μ m) b ∉ S₀.row

namespace TFrame

variable {S₀ : St} {x : Fin 3 → Pt} {ν : Fin 3 → ℕ} {μ : Fin 2 → ℕ} {l r : List Pt}

private theorem mem_row (F : TFrame S₀ x ν μ l r) (j : Fin 3) : x j ∈ S₀.row := by
  rw [F.row]
  fin_cases j <;> simp

/-- The three points are different and hang nowhere else. -/
private theorem apart (F : TFrame S₀ x ν μ l r) :
    x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 ∧ ∀ j, x j ∉ l ++ r := by
  have hnd := F.wf.nodup
  rw [F.row] at hnd
  obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hnd
  obtain ⟨h20, h2⟩ := List.nodup_cons.1 h2
  obtain ⟨h21, h2⟩ := List.nodup_cons.1 h2
  obtain ⟨h22, -⟩ := List.nodup_cons.1 h2
  simp only [List.mem_cons, not_or] at h20 h21
  refine ⟨h20.1, h20.2.1, h21.1, fun j hj => ?_⟩
  rcases List.mem_append.1 hj with hj | hj
  · exact h3 (x j) hj (x j) (by fin_cases j <;> simp) rfl
  · fin_cases j
    · exact h20.2.2 hj
    · exact h21.2 hj
    · exact h22 hj

private theorem injective (F : TFrame S₀ x ν μ l r) : Function.Injective (emb x ν μ) := by
  obtain ⟨h01, h02, h12, -⟩ := F.apart
  refine emb_injective ?_ F.injν F.injμ (fun j c k => F.wf.marker _ (F.mem_row j) c k)
    (fun j c k h => (F.mark c k).2 (h ▸ F.mem_row j))
    (fun j m b h => (F.leg m b).2 (h ▸ F.mem_row j))
  have key : ∀ a b : Fin 3, a < b → x a ≠ x b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact h01 | exact h02 | exact h12
  intro a b h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (key a b hlt)
  · exact heq
  · exact absurd h.symm (key b a hgt)

private theorem base (F : TFrame S₀ x ν μ l r) (n : TPt) (hn : n.IsNamed = true) :
    S₀.e (emb x ν μ n) = emb x ν μ n.base := by
  cases n with
  | hang j => exact absurd hn (by simp [TPt.IsNamed])
  | dart c k =>
    show S₀.e (Pt.dart (ν c) k) = Pt.mark (ν c) k
    rw [← (F.mark c k).1, F.wf.pairing.1]
  | mark c k => exact (F.mark c k).1
  | leg m b => exact (F.leg m b).1

private theorem notMem_range (F : TFrame S₀ x ν μ l r) {y : Pt} (hy : y ∈ l ++ r) :
    y ∉ Set.range (emb x ν μ) := by
  rintro ⟨n, rfl⟩
  have hrow : emb x ν μ n ∈ S₀.row := by
    rw [F.row]
    rcases List.mem_append.1 hy with h | h
    · exact List.mem_append_left _ h
    · simp [h]
  cases n with
  | hang j => exact F.apart.2.2.2 j hy
  | dart c k => exact F.wf.marker _ hrow _ _ rfl
  | mark c k => exact (F.mark c k).2 hrow
  | leg m b => exact (F.leg m b).2 hrow

private theorem start_eq (F : TFrame S₀ x ν μ l r) (hι : Function.Injective (emb x ν μ)) :
    TSt.start.st hι S₀ l r = S₀ := by
  refine St.ext (cj_one hι S₀) ?_ rfl
  show l ++ [TPt.hang 0, TPt.hang 1, TPt.hang 2].map (emb x ν μ) ++ r = S₀.row
  rw [F.row]
  simp [emb]

/-- The state after a list of slices of the model is read at the place of the relation. -/
private theorem runWord_eq (F : TFrame S₀ x ν μ l r) (hι : Function.Injective (emb x ν μ))
    {i : ℕ} (hl : l.length = i) {w : List TSlice} {T : TSt} (h : TSt.start.read w = some T) :
    runWord (w.map (toSlice ν μ i)) S₀ = T.st hι S₀ l r := by
  have h' := read_st hι F.base F.wf.pairing hl (l := l) (r := r) h
  rwa [F.start_eq hι] at h'

end TFrame

/-! ### Entries of a list with a block of three -/

section GetD

variable {α : Type*} {X : List α} {k : ℕ} (hX : X.length = k) (Y : List α) (m₀ m₁ m₂ d : α)

include hX

private theorem getD_three_lt {t : ℕ} (ht : t < k) :
    (X ++ [m₀, m₁, m₂] ++ Y).getD t d = X.getD t d := by
  rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]

private theorem getD_three_zero : (X ++ [m₀, m₁, m₂] ++ Y).getD k d = m₀ := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hX, Nat.sub_self]
  rfl

private theorem getD_three_one : (X ++ [m₀, m₁, m₂] ++ Y).getD (k + 1) d = m₁ := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hX, Nat.add_sub_cancel_left]
  rfl

private theorem getD_three_two : (X ++ [m₀, m₁, m₂] ++ Y).getD (k + 2) d = m₂ := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hX, Nat.add_sub_cancel_left]
  rfl

private theorem getD_three_ge {t : ℕ} (ht : k + 3 ≤ t) :
    (X ++ [m₀, m₁, m₂] ++ Y).getD t d = Y.getD (t - (k + 3)) d := by
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  congr 1
  simp
  omega

end GetD

/-- The exchange of the first and the last of three places in a row. -/
private theorem exists_swapOuter (k n : ℕ) : ∃ ρ : ℕ → ℕ, (∀ t, ρ (ρ t) = t) ∧
    (∀ t, t < k + 3 + n → ρ t < k + 3 + n) ∧
    ∀ t, (t < k ∧ ρ t = t) ∨ (t = k ∧ ρ t = k + 2) ∨ (t = k + 1 ∧ ρ t = k + 1) ∨
      (t = k + 2 ∧ ρ t = k) ∨ (k + 3 ≤ t ∧ ρ t = t) := by
  refine ⟨fun t => if t = k then k + 2 else if t = k + 2 then k else t, fun t => ?_,
    fun t ht => ?_, fun t => ?_⟩
  · simp only
    split_ifs <;> omega
  · simp only
    split_ifs <;> omega
  · simp only
    split_ifs <;> omega

private theorem add_fin_three (k n t : ℕ) (j : Fin 3) (h : t < k ∨ k + 3 ≤ t) :
    k + j < k + 3 + n ∧ k + j ≠ t := by
  omega

/-! ### The third Reidemeister move -/

/-- The relation for boxes and caps named by `ν` and `μ`: the code of the left side is the code
of the right side with a triangle flipped. -/
private theorem flipsTriangle_of_presents {nu nv : List (ℕ × Slice Label)} {D D' : PD}
    {ν : Fin 3 → ℕ} {μ : Fin 2 → ℕ} {i : ℕ}
    (hadm : Admissible (nu ++ leftWord.map (toSlice ν μ i) ++ nv))
    (hadm' : Admissible (nu ++ rightWord.map (toSlice ν μ i) ++ nv))
    (hrow : i + 3 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ leftWord.map (toSlice ν μ i) ++ nv))
      (boxFlags ((nu ++ leftWord.map (toSlice ν μ i) ++ nv).map Prod.snd))
      (runWord (nu ++ leftWord.map (toSlice ν μ i) ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ rightWord.map (toSlice ν μ i) ++ nv))
      (boxFlags ((nu ++ rightWord.map (toSlice ν μ i) ++ nv).map Prod.snd))
      (runWord (nu ++ rightWord.map (toSlice ν μ i) ++ nv) init) D') :
    PD.FlipsTriangle D D' := by
  -- the state before the relation and the three points that hang at its place
  have hS₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨l, r', p, q, hrow₁, hl⟩ := exists_row_eq (S := runWord nu init) (i := i) (by omega)
  obtain ⟨s, r, rfl⟩ : ∃ s r, r' = s :: r := by
    cases r' with
    | nil =>
      have := congrArg List.length hrow₁
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    | cons s r => exact ⟨s, r, rfl⟩
  -- the names of the relation are different and fresh
  have hmemL : ∀ sl ∈ leftWord, toSlice ν μ i sl ∈ nu ++ leftWord.map (toSlice ν μ i) :=
    fun sl h => List.mem_append_right _ (List.mem_map_of_mem h)
  have hmemR : ∀ sl ∈ rightWord, toSlice ν μ i sl ∈ nu ++ rightWord.map (toSlice ν μ i) :=
    fun sl h => List.mem_append_right _ (List.mem_map_of_mem h)
  have hfL : ∀ sl ∈ leftWord, Fresh (runWord nu init) (toSlice ν μ i sl) :=
    fun sl h => fresh_runWord_init hadm.left (List.mem_map_of_mem h)
  have hfR : ∀ sl ∈ rightWord, Fresh (runWord nu init) (toSlice ν μ i sl) :=
    fun sl h => fresh_runWord_init hadm'.left (List.mem_map_of_mem h)
  have hboxL : ∀ c : Fin 3, ∃ sl ∈ leftWord, ∀ k, Pt.mark (ν c) k ∈ named (toSlice ν μ i sl) := by
    intro c
    fin_cases c
    · exact ⟨.box 0 0 Label.Q, by simp [leftWord], fun k => ⟨k, rfl⟩⟩
    · exact ⟨.box 1 2 Label.Q, by simp [leftWord], fun k => ⟨k, rfl⟩⟩
    · exact ⟨.box 2 0 Label.R, by simp [leftWord], fun k => ⟨k, rfl⟩⟩
  have hcap0 : TSlice.cap 0 3 ∈ leftWord := by simp [leftWord]
  have hcap1 : TSlice.cap 1 3 ∈ rightWord := by simp [rightWord]
  have hpL := List.pairwise_iff_getElem.1 (List.pairwise_map.1 hadm.left.right)
  have hpR := List.pairwise_iff_getElem.1 (List.pairwise_map.1 hadm'.left.right)
  have hν01 : ν 0 ≠ ν 1 := fun h => Set.disjoint_left.1
    (hpL 0 2 (by decide) (by decide) (by decide)) ⟨0, rfl⟩ ⟨0, congrArg (Pt.mark · 0) h⟩
  have hν02 : ν 0 ≠ ν 2 := fun h => Set.disjoint_left.1
    (hpL 0 4 (by decide) (by decide) (by decide)) ⟨0, rfl⟩ ⟨0, congrArg (Pt.mark · 0) h⟩
  have hν12 : ν 1 ≠ ν 2 := fun h => Set.disjoint_left.1
    (hpL 2 4 (by decide) (by decide) (by decide)) ⟨0, rfl⟩ ⟨0, congrArg (Pt.mark · 0) h⟩
  have hμ01 : μ 0 ≠ μ 1 := fun h => Set.disjoint_left.1
    (hpR 0 4 (by decide) (by decide) (by decide)) ⟨false, rfl⟩
    ⟨false, congrArg (Pt.leg · false) h⟩
  have F : TFrame (runWord nu init) ![p, q, s] ν μ l r :=
    { wf := hS₀
      row := hrow₁
      injν := by
        intro a b h
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd h hν01 | exact absurd h hν02 | exact absurd h hν12 |
            exact absurd h.symm hν01 | exact absurd h.symm hν02 | exact absurd h.symm hν12
      injμ := by
        intro a b h
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd h hμ01 | exact absurd h.symm hμ01
      mark := fun c k => by
        obtain ⟨sl, hsl, hm⟩ := hboxL c
        exact hfL sl hsl _ (hm k)
      leg := fun m b => by
        fin_cases m
        · exact hfL _ hcap0 _ ⟨b, rfl⟩
        · exact hfR _ hcap1 _ ⟨b, rfl⟩ }
  have hι := F.injective
  -- the states after the two sides
  have hL := F.runWord_eq hι hl read_leftWord
  have hR := F.runWord_eq hι hl read_rightWord
  have hWL : WF (TSt.st hι (runWord nu init) l r TSt.left) := by
    rw [← hL, ← runWord_append]
    exact wf_runWord_init hadm.left
  -- the points that carry the names of the slices below the relation
  have hadm₀ : Admissible (nu ++ nv) :=
    List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu _)
      (List.Sublist.refl nv)) hadm
  have hnv : ∀ ng ∈ nv, ∀ y ∈ named ng,
      y ∉ Set.range (emb ![p, q, s] ν μ) ∧ y ∉ (runWord nu init).row := by
    intro ng hng y hy
    have hyrow : y ∉ (runWord nu init).row := (fresh_runWord_init hadm₀ hng y hy).2
    refine ⟨?_, hyrow⟩
    rintro ⟨n, rfl⟩
    cases n with
    | hang j => exact hyrow (F.mem_row j)
    | dart c k => exact dart_notMem_named _ _ _ hy
    | mark c k =>
      obtain ⟨sl, hsl, hm⟩ := hboxL c
      exact Set.disjoint_left.1 (hadm.disjoint (hmemL sl hsl) hng) (hm k) hy
    | leg m b =>
      fin_cases m
      · exact Set.disjoint_left.1 (hadm.disjoint (hmemL _ hcap0) hng) ⟨b, rfl⟩ hy
      · exact Set.disjoint_left.1 (hadm'.disjoint (hmemR _ hcap1) hng) ⟨b, rfl⟩ hy
  -- the right side corresponds to the left side with the passages exchanged
  have hsim : Sim (liftPerm hι TPt.permT)
      {y | ∀ n, y = emb ![p, q, s] ν μ n → TPt.dead n = false}
      (TSt.st hι (runWord nu init) l r TSt.right)
      (TSt.st hι (runWord nu init) l r TSt.flipped) :=
    sim_st hι F.base F.wf.pairing TPt.permC_hang TPt.permC_good TPt.dead_closed (by decide)
      (by decide) (fun y hy => F.notMem_range hy) hWL.nodup hWL.marker
  have hf : ∀ ng ∈ nv, ∀ y ∈ named ng,
      y ∈ {y | ∀ n, y = emb ![p, q, s] ν μ n → TPt.dead n = false} ∧
        liftPerm hι TPt.permT y = y ∧ y ∉ (TSt.st hι (runWord nu init) l r TSt.flipped).row := by
    intro ng hng y hy
    obtain ⟨h1, h2⟩ := hnv ng hng y hy
    refine ⟨fun n hn => absurd ⟨n, hn.symm⟩ h1, liftPerm_of_notMem hι _ h1, fun hrow' => ?_⟩
    have hrow'' : y ∈ l ++ [TPt.mark 2 1, TPt.mark 2 2, TPt.leg 0 true].map
        (emb ![p, q, s] ν μ) ++ r := hrow'
    rw [List.mem_append, List.mem_append] at hrow''
    rcases hrow'' with (h | h) | h
    · exact h2 (by rw [F.row]; exact List.mem_append_left _ h)
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
      exact h1 ⟨n, rfl⟩
    · exact h2 (by rw [F.row]; simp [h])
  obtain ⟨L', -, hdart, hsim', hloops⟩ := hsim.runWord hadm.right hf
  -- the exchange of passages moves darts only, and commutes with reading the slices below
  have hP : trianglePerm (ν 0, 1) (ν 1, 1) (ν 2, 3) = liftPerm hι TPt.permP := by
    simp only [TPt.permP, lift_mul, lift_swap]
    rfl
  have hPfix : ∀ y, (∀ c k, y ≠ Pt.dart c k) → liftPerm hι TPt.permP y = y := by
    intro y hy
    refine liftPerm_of_fixed hι _ fun n hn => ?_
    have key : ∀ n : TPt, (∀ c k, n ≠ TPt.dart c k) → TPt.permP n = n := by decide
    exact key n fun c k h => hy (ν c) k (by rw [← hn, h]; rfl)
  have hconj : conj (trianglePerm (ν 0, 1) (ν 1, 1) (ν 2, 3))
      (runWord nv (TSt.st hι (runWord nu init) l r TSt.left)) =
      runWord nv (TSt.st hι (runWord nu init) l r TSt.flipped) := by
    rw [hP, ← runWord_conj (fun y hy => hPfix y (hWL.marker y hy))
      (fun ng _ y hy => hPfix y fun c k h => dart_notMem_named c k ng (h ▸ hy)), conj_st]
    rfl
  -- the turns of the darts
  obtain ⟨rn, hrn⟩ : ∃ rn : ℕ → ZMod 4, rn = fun n =>
      if n = ν 0 then 1 else if n = ν 1 then 3 else if n = ν 2 then 1 else 0 := ⟨_, rfl⟩
  have hrn0 : rn (ν 0) = 1 := by simp [hrn]
  have hrn1 : rn (ν 1) = 3 := by simp [hrn, hν01.symm]
  have hrn2 : rn (ν 2) = 1 := by simp [hrn, hν02.symm, hν12.symm]
  have hrn' : ∀ n, (∀ j, ν j ≠ n) → rn n = 0 := by
    intro n hn
    rw [hrn]
    simp only
    rw [if_neg (fun h => hn 0 h.symm), if_neg (fun h => hn 1 h.symm),
      if_neg (fun h => hn 2 h.symm)]
  have hturn : ∀ c k, liftPerm hι TPt.permT (Pt.dart c k) = turn rn (Pt.dart c k) := by
    intro c k
    show _ = Pt.dart c (k + rn c)
    by_cases hc : ∃ j, ν j = c
    · obtain ⟨j, rfl⟩ := hc
      have e1 : Pt.dart (ν j) k = emb ![p, q, s] ν μ (.dart j k) := rfl
      have e2 : ∀ (j : Fin 3) (k : ZMod 4),
          TPt.permT (.dart j k) = .dart j (k + TPt.quarter j) := by decide
      have e3 : rn (ν j) = TPt.quarter j := by
        fin_cases j
        · exact hrn0
        · exact hrn1
        · exact hrn2
      rw [e1, liftPerm_apply, e2, e3]
      rfl
    · rw [hrn' c fun j h => hc ⟨j, h⟩, add_zero]
      refine liftPerm_of_notMem hι _ ?_
      rintro ⟨n, hn⟩
      cases n with
      | hang j => exact F.wf.marker _ (F.mem_row j) c k hn
      | dart j k' => exact hc ⟨j, by injection hn⟩
      | mark j k' => exact nomatch hn
      | leg m b => exact nomatch hn
  have hdartL : ∀ c k, Pt.dart c k ∈ L' := by
    intro c k
    refine hdart c k fun n hn => ?_
    cases n with
    | hang j => exact absurd hn.symm (F.wf.marker _ (F.mem_row j) c k)
    | dart j k' => rfl
    | mark j k' => exact nomatch hn
    | leg m b => exact nomatch hn
  -- the codes have the arcs of the two states
  have hrunL : runWord (nu ++ leftWord.map (toSlice ν μ i) ++ nv) init =
      runWord nv (TSt.st hι (runWord nu init) l r TSt.left) := by
    rw [runWord_append, runWord_append, hL]
  have hrunR : runWord (nu ++ rightWord.map (toSlice ν μ i) ++ nv) init =
      runWord nv (TSt.st hι (runWord nu init) l r TSt.right) := by
    rw [runWord_append, runWord_append, hR]
  have hbn : boxNames (nu ++ leftWord.map (toSlice ν μ i) ++ nv) =
      boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv := by
    rw [boxNames_append, boxNames_append]
    rfl
  have hbn' : boxNames (nu ++ rightWord.map (toSlice ν μ i) ++ nv) =
      boxNames nu ++ [ν 2, ν 1, ν 0] ++ boxNames nv := by
    rw [boxNames_append, boxNames_append]
    rfl
  have hfl : boxFlags ((nu ++ leftWord.map (toSlice ν μ i) ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ [false, false, true] ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append]
    rfl
  have hfl' : boxFlags ((nu ++ rightWord.map (toSlice ν μ i) ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ [false, true, true] ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append]
    rfl
  have hnd : (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).Nodup :=
    hbn ▸ nodup_boxNames hadm
  have hnd' : (boxNames nu ++ [ν 2, ν 1, ν 0] ++ boxNames nv).Nodup :=
    hbn' ▸ nodup_boxNames hadm'
  rw [hbn, hfl, hrunL] at hD
  rw [hbn', hfl', hrunR] at hD'
  -- the three crossings of the triangle
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, (boxNames nu).length = k₀ := ⟨_, rfl⟩
  have hlenF : (boxFlags (nu.map Prod.snd)).length = k₀ := (length_boxFlags nu).trans hk₀
  have hlen : (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).length =
      k₀ + 3 + (boxNames nv).length := by
    rw [List.length_append, List.length_append, hk₀]
    rfl
  have hlen' : (boxNames nu ++ [ν 2, ν 1, ν 0] ++ boxNames nv).length =
      k₀ + 3 + (boxNames nv).length := by
    rw [List.length_append, List.length_append, hk₀]
    rfl
  have hnum : D.numCrossings = k₀ + 3 + (boxNames nv).length := hD.num.trans hlen
  obtain ⟨a, ha⟩ : ∃ a : D.Dart, a = (⟨k₀, by omega⟩, 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : D.Dart, b = (⟨k₀ + 1, by omega⟩, 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : D.Dart, c = (⟨k₀ + 2, by omega⟩, 3) := ⟨_, rfl⟩
  have ha1 : (a.1 : ℕ) = k₀ := by rw [ha]
  have ha2 : a.2 = 1 := by rw [ha]
  have hb1 : (b.1 : ℕ) = k₀ + 1 := by rw [hb]
  have hb2 : b.2 = 1 := by rw [hb]
  have hc1 : (c.1 : ℕ) = k₀ + 2 := by rw [hc]
  have hc2 : c.2 = 3 := by rw [hc]
  have hna : (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD k₀ 0 = ν 0 :=
    getD_three_zero hk₀ _ _ _ _ _
  have hnb : (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD (k₀ + 1) 0 = ν 1 :=
    getD_three_one hk₀ _ _ _ _ _
  have hnc : (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD (k₀ + 2) 0 = ν 2 :=
    getD_three_two hk₀ _ _ _ _ _
  have hfa : (boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
      boxFlags (nv.map Prod.snd)).getD k₀ false = false := getD_three_zero hlenF _ _ _ _ _
  have hfb : (boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
      boxFlags (nv.map Prod.snd)).getD (k₀ + 1) false = false := getD_three_one hlenF _ _ _ _ _
  have hfc : (boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
      boxFlags (nv.map Prod.snd)).getD (k₀ + 2) false = true := getD_three_two hlenF _ _ _ _ _
  -- the arcs of the triangle
  have hfreshL : ∀ ng ∈ nv, Fresh (TSt.st hι (runWord nu init) l r TSt.left) ng := by
    intro ng hng
    rw [← hL, ← runWord_append]
    exact fresh_runWord_init hadm hng
  have hedge : ∀ (c₁ c₂ : Fin 3) (k₁ k₂ : ZMod 4),
      (TPt.permL.symm (.dart c₁ k₁)).IsNamed = true →
      TPt.permL (TPt.permL.symm (.dart c₁ k₁)).base = .dart c₂ k₂ →
      (runWord nv (TSt.st hι (runWord nu init) l r TSt.left)).e (Pt.dart (ν c₁) k₁) =
        Pt.dart (ν c₂) k₂ := by
    intro c₁ c₂ k₁ k₂ h1 h2
    have h0 : (TSt.st hι (runWord nu init) l r TSt.left).e (Pt.dart (ν c₁) k₁) =
        Pt.dart (ν c₂) k₂ := by
      have h3 := cj_emb hι F.base TPt.permL h1
      rw [h2] at h3
      exact h3
    rw [runWord_e_of hWL hadm.right hfreshL (fun h => hWL.marker _ h _ _ rfl)
      (by rw [h0]; exact fun h => hWL.marker _ h _ _ rfl)
      (fun ng _ => dart_notMem_named _ _ ng)
      (fun ng _ => by rw [h0]; exact dart_notMem_named _ _ ng), h0]
  have hinj := pt_injective hnd (le_of_eq hD.num)
  have hoa : D.isOver a = false := by
    rw [hD.isOver]
    show (decide (a.2 = 1 ∨ a.2 = 3) == (boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
      boxFlags (nv.map Prod.snd)).getD (a.1 : ℕ) false) = false
    rw [ha1, ha2, hfa]
    decide
  have hob : D.isOver b = false := by
    rw [hD.isOver]
    show (decide (b.2 = 1 ∨ b.2 = 3) == (boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
      boxFlags (nv.map Prod.snd)).getD (b.1 : ℕ) false) = false
    rw [hb1, hb2, hfb]
    decide
  have hoc : D.isOver c = true := by
    rw [hD.isOver]
    show (decide (c.2 = 1 ∨ c.2 = 3) == (boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
      boxFlags (nv.map Prod.snd)).getD (c.1 : ℕ) false) = true
    rw [hc1, hc2, hfc]
    decide
  refine ⟨a, b, c, fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h' := congrArg Fin.val h
    rw [ha1, hb1] at h'
    simp at h'
  · have h' := congrArg Fin.val h
    rw [hb1, hc1] at h'
    simp at h'
  · have h' := congrArg Fin.val h
    rw [ha1, hc1] at h'
    simp at h'
  · apply hinj
    rw [← hD.apply_pt]
    show _ = Pt.dart ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD (b.1 : ℕ) 0) b.2
    show (runWord nv _).e (Pt.dart ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD
      (a.1 : ℕ) 0) (a.2 + 1)) = _
    rw [ha1, ha2, hb1, hb2, hna, hnb]
    exact hedge 0 1 2 1 TPt.permL_edge_zero.1 TPt.permL_edge_zero.2
  · apply hinj
    rw [← hD.apply_pt]
    show _ = Pt.dart ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD (c.1 : ℕ) 0) c.2
    show (runWord nv _).e (Pt.dart ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD
      (b.1 : ℕ) 0) (b.2 + 1)) = _
    rw [hb1, hb2, hc1, hc2, hnb, hnc]
    exact hedge 1 2 2 3 TPt.permL_edge_one.1 TPt.permL_edge_one.2
  · apply hinj
    rw [← hD.apply_pt]
    show _ = Pt.dart ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD (a.1 : ℕ) 0) a.2
    show (runWord nv _).e (Pt.dart ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD
      (c.1 : ℕ) 0) (c.2 + 1)) = _
    rw [hc1, hc2, ha1, ha2, hnc, hna]
    exact hedge 2 0 0 1 TPt.permL_edge_two.1 TPt.permL_edge_two.2
  · rw [hoa, hob, hoc]
    simp
  · -- the arcs of the code with the triangle flipped are those of the left side with passages
    -- exchanged
    have hflip := hD.conj_trianglePerm_apply_pt hnd a b c
    rw [ha1, ha2, hb1, hb2, hc1, hc2, hna, hnb, hnc, hconj] at hflip
    -- the first and the third box of the left side are the third and the first of the right
    obtain ⟨ρ, hρρ, hρlt, hρc⟩ := exists_swapOuter k₀ (boxNames nv).length
    obtain ⟨σ, hσv⟩ : ∃ σ : Fin (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).length ≃
        Fin (boxNames nu ++ [ν 2, ν 1, ν 0] ++ boxNames nv).length,
        ∀ t, ((σ t : Fin _) : ℕ) = ρ t :=
      ⟨{ toFun := fun t => ⟨ρ t, by rw [hlen']; exact hρlt t (hlen ▸ t.2)⟩
         invFun := fun t => ⟨ρ t, by rw [hlen]; exact hρlt t (hlen' ▸ t.2)⟩
         left_inv := fun t => Fin.ext (hρρ t)
         right_inv := fun t => Fin.ext (hρρ t) }, fun t => rfl⟩
    have hσn : ∀ t, (boxNames nu ++ [ν 2, ν 1, ν 0] ++ boxNames nv).getD (σ t) 0 =
        (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD t 0 := by
      intro t
      rw [hσv]
      rcases hρc t with ⟨h, hρt⟩ | ⟨h, hρt⟩ | ⟨h, hρt⟩ | ⟨h, hρt⟩ | ⟨h, hρt⟩
      · rw [hρt, getD_three_lt hk₀ _ _ _ _ _ h, getD_three_lt hk₀ _ _ _ _ _ h]
      · rw [hρt, h, getD_three_two hk₀, getD_three_zero hk₀]
      · rw [hρt, h, getD_three_one hk₀, getD_three_one hk₀]
      · rw [hρt, h, getD_three_zero hk₀, getD_three_two hk₀]
      · rw [hρt, getD_three_ge hk₀ _ _ _ _ _ h, getD_three_ge hk₀ _ _ _ _ _ h]
    -- the other boxes are not turned
    have hother : ∀ t : ℕ, t < k₀ + 3 + (boxNames nv).length → t < k₀ ∨ k₀ + 3 ≤ t →
        rn ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD t 0) = 0 := by
      intro t ht h
      refine hrn' _ fun j hj => ?_
      have hj' : (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD (k₀ + j) 0 = ν j := by
        fin_cases j
        · exact hna
        · exact hnb
        · exact hnc
      obtain ⟨hj1, hj2⟩ := add_fin_three k₀ (boxNames nv).length t j h
      rw [← hj', List.getD_eq_getElem _ _ (by rw [hlen]; exact hj1),
        List.getD_eq_getElem _ _ (by rw [hlen]; exact ht)] at hj
      exact hj2 ((hnd.getElem_inj_iff).1 hj)
    have hz : decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) = false := by decide
    have hσf : ∀ t : Fin (boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).length,
        (boxFlags (nu.map Prod.snd) ++ [false, true, true] ++
          boxFlags (nv.map Prod.snd)).getD (σ t) false =
        ((boxFlags (nu.map Prod.snd) ++ [false, false, true] ++
          boxFlags (nv.map Prod.snd)).getD t false !=
          decide (rn ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD t 0) = 1 ∨
            rn ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD t 0) = 3)) := by
      intro t
      have ht := lt_of_lt_of_eq t.2 hlen
      rw [hσv]
      rcases hρc t with ⟨h, hρt⟩ | ⟨h, hρt⟩ | ⟨h, hρt⟩ | ⟨h, hρt⟩ | ⟨h, hρt⟩
      · rw [hρt, hother t ht (Or.inl h), hz, getD_three_lt hlenF _ _ _ _ _ h,
          getD_three_lt hlenF _ _ _ _ _ h, Bool.bne_false]
      · rw [hρt, h, hna, hrn0, getD_three_two hlenF, getD_three_zero hlenF]
        decide
      · rw [hρt, h, hnb, hrn1, getD_three_one hlenF, getD_three_one hlenF]
        decide
      · rw [hρt, h, hnc, hrn2, getD_three_zero hlenF, getD_three_two hlenF]
        decide
      · rw [hρt, hother t ht (Or.inr h), hz, getD_three_ge hlenF _ _ _ _ _ h,
          getD_three_ge hlenF _ _ _ _ _ h, Bool.bne_false]
    refine ⟨?_, Presents.exists_relabel_turn
      (fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) hD.num hflip
      hD.isOver hD' hnd' σ hσn rn hσf fun t k => ?_⟩
    · have hloops' : (runWord nv (TSt.st hι (runWord nu init) l r TSt.right)).loops +
            (runWord nu init).loops =
          (runWord nv (TSt.st hι (runWord nu init) l r TSt.flipped)).loops +
            (runWord nu init).loops := hloops
      have hloops₀ := congrArg St.loops hconj
      have hloops'' : (runWord nv (TSt.st hι (runWord nu init) l r TSt.left)).loops =
          (runWord nv (TSt.st hι (runWord nu init) l r TSt.flipped)).loops := hloops₀
      show D.loops = D'.loops
      rw [hD.loops, hD'.loops]
      omega
    · have h1 := hsim'.agree _
        (hdartL ((boxNames nu ++ [ν 0, ν 1, ν 2] ++ boxNames nv).getD t 0) k)
      rw [hturn] at h1
      rw [h1]
      have h2 := hflip (finCongr hD.num.symm t, k)
      simp only [pt, finCongr_apply, Fin.val_cast] at h2
      rw [h2, hturn]

/-- **Relation (iv) is a third Reidemeister move.**  Codes that have the arcs of the states read
off two lists of named slices which differ by the two sides of relation (iv) differ by a third
Reidemeister move: the three boxes of the left side are the crossings of a triangle, and the code
of the right side is the code of the left side with this triangle flipped.  The boxes that
correspond under the move carry the same name: the first, second and third box of the left side
are the third, second and first box of the right side. -/
theorem Presents.isOmega3 {nu nv : List (ℕ × Slice Label)} {D D' : PD} {ν₁ ν₂ ν₃ μ μ' i : ℕ}
    (hadm : Admissible (nu ++ [(ν₁, Slice.box i Label.Q), (μ, Slice.cap (i + 3)),
      (ν₂, Slice.box (i + 2) Label.Q), (0, Slice.cup (i + 1)), (ν₃, Slice.box i Label.R)] ++ nv))
    (hadm' : Admissible (nu ++ [(μ, Slice.cap (i + 3)), (ν₃, Slice.box (i + 2) Label.Q),
      (0, Slice.cup (i + 1)), (ν₂, Slice.box i Label.R), (μ', Slice.cap (i + 3)),
      (ν₁, Slice.box (i + 2) Label.R), (0, Slice.cup (i + 1))] ++ nv))
    (hrow : i + 3 ≤ (runWord nu init).row.length)
    (hD : Presents
      (boxNames (nu ++ [(ν₁, Slice.box i Label.Q), (μ, Slice.cap (i + 3)),
        (ν₂, Slice.box (i + 2) Label.Q), (0, Slice.cup (i + 1)),
        (ν₃, Slice.box i Label.R)] ++ nv))
      (boxFlags ((nu ++ [(ν₁, Slice.box i Label.Q), (μ, Slice.cap (i + 3)),
        (ν₂, Slice.box (i + 2) Label.Q), (0, Slice.cup (i + 1)),
        (ν₃, Slice.box i Label.R)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν₁, Slice.box i Label.Q), (μ, Slice.cap (i + 3)),
        (ν₂, Slice.box (i + 2) Label.Q), (0, Slice.cup (i + 1)),
        (ν₃, Slice.box i Label.R)] ++ nv) init) D)
    (hD' : Presents
      (boxNames (nu ++ [(μ, Slice.cap (i + 3)), (ν₃, Slice.box (i + 2) Label.Q),
        (0, Slice.cup (i + 1)), (ν₂, Slice.box i Label.R), (μ', Slice.cap (i + 3)),
        (ν₁, Slice.box (i + 2) Label.R), (0, Slice.cup (i + 1))] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap (i + 3)), (ν₃, Slice.box (i + 2) Label.Q),
        (0, Slice.cup (i + 1)), (ν₂, Slice.box i Label.R), (μ', Slice.cap (i + 3)),
        (ν₁, Slice.box (i + 2) Label.R), (0, Slice.cup (i + 1))] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap (i + 3)), (ν₃, Slice.box (i + 2) Label.Q),
        (0, Slice.cup (i + 1)), (ν₂, Slice.box i Label.R), (μ', Slice.cap (i + 3)),
        (ν₁, Slice.box (i + 2) Label.R), (0, Slice.cup (i + 1))] ++ nv) init) D') :
    D.IsOmega3 D' :=
  Or.inl (flipsTriangle_of_presents (ν := ![ν₁, ν₂, ν₃]) (μ := ![μ, μ']) hadm hadm' hrow hD hD')

end Model

end BMW

end PlanarAlgebraB
