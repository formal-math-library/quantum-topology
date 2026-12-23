import Canon.Diagram.StripTangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# State sums on sliced tangle diagrams

Weights on a finite set of states, one four-index array for each crossing and one two-index
array for a maximum and for a minimum, give every row of a sliced tangle diagram an operator on
the functions of words of states: a word of states sits on the top ends of the row, and the
operator sums over the states of the bottom ends.  States to the right of the row are passed on
unchanged, so a row with vertical strands on its right has the same operator.

## Main definitions

* `Diagram.Sliced.Weights`: the weights.
* `Diagram.Sliced.Weights.rowOp`, `Diagram.Sliced.Weights.wordOp`: the operators of rows and of
  words.
* `Diagram.Sliced.Weights.IsRegular`: the laws that make the operators invariant under the
  moves of regular isotopy.
* `Diagram.Sliced.Weights.mat`: the matrix of a diagram with `n` ends on both sides.

## Main results

* `Diagram.Sliced.Weights.mat_eq_of_rel`: the matrix is unchanged by regular isotopy.
* `Diagram.Sliced.Weights.mat_append`: stacking multiplies the matrices.
-/

open Finset

namespace Diagram.Sliced

/-- Weights for the pieces of sliced diagrams on a set `ι` of states: `pos x y u v` and
`neg x y u v` for the crossings with `x`, `y` on top and `u`, `v` below, `cap u v` for a maximum
and `cup x y` for a minimum. -/
structure Weights (R : Type*) (ι : Type*) where
  /-- The weight of `Elementary.crossPos`. -/
  pos : ι → ι → ι → ι → R
  /-- The weight of `Elementary.crossNeg`. -/
  neg : ι → ι → ι → ι → R
  /-- The weight of a minimum, whose ends are on the top. -/
  cup : ι → ι → R
  /-- The weight of a maximum, whose ends are at the bottom. -/
  cap : ι → ι → R

namespace Weights

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The ends of a row on one side, with the first piece split off. -/
theorem ends_cons (e : Elementary) (s : List Elementary) (b : Bool) :
    simpleEnds (e :: s) b = simpleEnds s b + e.ends b := by
  simp [simpleEnds, Nat.add_comm]

/-- The numbers of ends of the five pieces. -/
theorem ends_pieces :
    (∀ b, Elementary.id.ends b = 1) ∧ (∀ b, Elementary.crossPos.ends b = 2) ∧
      (∀ b, Elementary.crossNeg.ends b = 2) ∧ Elementary.max.ends false = 2 ∧
        Elementary.max.ends true = 0 ∧ Elementary.min.ends false = 0 ∧
          Elementary.min.ends true = 2 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-! ### An operator to the right of `k` strands -/

/-- The operator `T` applied to the right of `k` states that are passed on unchanged; it gives
`0` on words shorter than `k`. -/
def under : ℕ → ((List ι → R) → List ι → R) → (List ι → R) → List ι → R
  | 0, T, f, u => T f u
  | _ + 1, _, _, [] => 0
  | k + 1, T, f, x :: u => under k T (fun v => f (x :: v)) u

/-- Applying two operators under `k` strands one after the other. -/
theorem under_under (k : ℕ) (S T : (List ι → R) → List ι → R) (f : List ι → R) (u : List ι) :
    under k S (under k T f) u = under k (fun g => S (T g)) f u := by
  induction k generalizing f u with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => rfl
    | cons x u => exact ih _ u

/-- The operator under `k` strands sees a function only through what the operator itself sees. -/
theorem under_congr (k : ℕ) {S T : (List ι → R) → List ι → R} {f g : List ι → R} {u : List ι}
    (h : ∀ p v : List ι, p ++ v = u → p.length = k →
      S (fun w => f (p ++ w)) v = T (fun w => g (p ++ w)) v) :
    under k S f u = under k T g u := by
  induction k generalizing f g u with
  | zero => simpa [under] using h [] u rfl rfl
  | succ k ih =>
    cases u with
    | nil => rfl
    | cons x u =>
      refine ih fun p v hu hp => ?_
      simpa using h (x :: p) v (by rw [List.cons_append, hu]) (by simp [hp])

/-- The identity under `k` strands is the identity on words of length at least `k`. -/
theorem under_id (k : ℕ) (f : List ι → R) {u : List ι} (hu : k ≤ u.length) :
    under k (fun g => g) f u = f u := by
  induction k generalizing f u with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons x u => exact ih _ (by simpa using hu)

/-- The operator under `k` strands is additive. -/
theorem under_add (k : ℕ) (T : (List ι → R) →ₗ[R] List ι → R) (f g : List ι → R) :
    under k T (f + g) = under k T f + under k T g := by
  funext u
  induction k generalizing f g u with
  | zero => exact congrFun (map_add T f g) u
  | succ k ih =>
    cases u with
    | nil => simp [under]
    | cons x u => exact ih _ _ u

/-- The operator under `k` strands commutes with scalars. -/
theorem under_smul (k : ℕ) (T : (List ι → R) →ₗ[R] List ι → R) (c : R) (f : List ι → R) :
    under k T (c • f) = c • under k T f := by
  funext u
  induction k generalizing f u with
  | zero => exact congrFun (map_smul T c f) u
  | succ k ih =>
    cases u with
    | nil => simp [under]
    | cons x u => exact ih _ u

/-- The operator under `k` strands as a linear map. -/
def underMap (k : ℕ) (T : (List ι → R) →ₗ[R] List ι → R) : (List ι → R) →ₗ[R] List ι → R where
  toFun := under k T
  map_add' := under_add k T
  map_smul' := under_smul k T

variable [Fintype ι] (W : Weights R ι)

/-! ### The operators of rows -/

/-- The operator of a row: at a word of states on the top ends, possibly followed by further
states, the sum over the states of the bottom ends of the products of the weights times the
value of the function. -/
def rowOp : List Elementary → (List ι → R) → List ι → R
  | [], f, u => f u
  | .id :: s, f, x :: u => rowOp s (fun v => f (x :: v)) u
  | .crossPos :: s, f, x :: y :: u =>
    ∑ p, ∑ r, W.pos x y p r * rowOp s (fun v => f (p :: r :: v)) u
  | .crossNeg :: s, f, x :: y :: u =>
    ∑ p, ∑ r, W.neg x y p r * rowOp s (fun v => f (p :: r :: v)) u
  | .max :: s, f, u => ∑ i, ∑ j, W.cap i j * rowOp s (fun v => f (i :: j :: v)) u
  | .min :: s, f, x :: y :: u => W.cup x y * rowOp s f u
  | _, _, _ => 0

/-- The operator of a word of rows, the first row being the top one. -/
def wordOp : List (List Elementary) → (List ι → R) → List ι → R
  | [], f => f
  | s :: w, f => W.rowOp s (wordOp w f)

/-- The operator of a row is additive. -/
theorem rowOp_add (s : List Elementary) (f g : List ι → R) :
    W.rowOp s (f + g) = W.rowOp s f + W.rowOp s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons e s ih =>
    have h : ∀ (a b : List ι → R) (u : List ι),
        W.rowOp s (fun v => a v + b v) u = W.rowOp s a u + W.rowOp s b u :=
      fun a b u => congrFun (ih a b) u
    funext u
    rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> cases e <;>
      simp [rowOp, h, ih, mul_add, Finset.sum_add_distrib]

/-- The operator of a row commutes with scalars. -/
theorem rowOp_smul (s : List Elementary) (c : R) (f : List ι → R) :
    W.rowOp s (c • f) = c • W.rowOp s f := by
  induction s generalizing f with
  | nil => rfl
  | cons e s ih =>
    have h : ∀ (a : List ι → R) (u : List ι),
        W.rowOp s (fun v => c * a v) u = c * W.rowOp s a u :=
      fun a u => congrFun (ih a) u
    funext u
    rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> cases e <;>
      simp [rowOp, h, ih, Finset.mul_sum, mul_left_comm]

/-- The operator of a row as a linear map. -/
def rowMap (s : List Elementary) : (List ι → R) →ₗ[R] List ι → R where
  toFun := W.rowOp s
  map_add' := W.rowOp_add s
  map_smul' := W.rowOp_smul s

/-- The operator of a word as a linear map. -/
def wordMap : List (List Elementary) → ((List ι → R) →ₗ[R] List ι → R)
  | [] => LinearMap.id
  | s :: w => W.rowMap s ∘ₗ wordMap w

/-- The linear map of a word is its operator. -/
theorem wordMap_apply (w : List (List Elementary)) (f : List ι → R) :
    W.wordMap w f = W.wordOp w f := by
  induction w with
  | nil => rfl
  | cons s w ih => exact congrArg (W.rowOp s) ih

/-- The operator of a row of two parts, the right one first. -/
theorem rowOp_append (s t : List Elementary) (f : List ι → R) (u : List ι) :
    W.rowOp (s ++ t) f u = W.rowOp s (under (simpleEnds s false) (W.rowOp t) f) u := by
  induction s generalizing f u with
  | nil => rfl
  | cons e s ih =>
    rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> cases e <;>
      simp [rowOp, ih, under, ends_cons, ends_pieces]

/-- A linear operator to the right of a row commutes with the operator of the row. -/
theorem under_rowOp (s : List Elementary) (T : (List ι → R) →ₗ[R] List ι → R) (f : List ι → R)
    (u : List ι) :
    under (simpleEnds s true) T (W.rowOp s f) u =
      W.rowOp s (under (simpleEnds s false) T f) u := by
  induction s generalizing f u with
  | nil => rfl
  | cons e s ih =>
    have hlin : ∀ (k : ℕ) (c : ι → ι → R) (g : ι → ι → List ι → R) (w : List ι),
        under k T (fun v => ∑ i, ∑ j, c i j * g i j v) w =
          ∑ i, ∑ j, c i j * under k T (g i j) w := by
      intro k c g w
      have h : (fun v => ∑ i, ∑ j, c i j * g i j v) = ∑ i, ∑ j, c i j • g i j := by
        funext v
        simp [Finset.sum_apply]
      have := congrFun (congrArg (underMap k T) h) w
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    cases e with
    | id =>
      rcases u with _ | ⟨x, u⟩
      · simp [rowOp, under, ends_cons, ends_pieces]
      · simpa [rowOp, under, ends_cons, ends_pieces] using ih _ u
    | crossPos =>
      rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩
      · simp [rowOp, under, ends_cons, ends_pieces]
      · simp [rowOp, under, ends_cons, ends_pieces]
      · simp [rowOp, under, ends_cons, ends_pieces, hlin, ← ih]
    | crossNeg =>
      rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩
      · simp [rowOp, under, ends_cons, ends_pieces]
      · simp [rowOp, under, ends_cons, ends_pieces]
      · simp [rowOp, under, ends_cons, ends_pieces, hlin, ← ih]
    | max =>
      have h : ∀ g v, W.rowOp (.max :: s) g v =
          ∑ i, ∑ j, W.cap i j * W.rowOp s (fun w => g (i :: j :: w)) v := by
        intro g v
        simp [rowOp]
      have h' := funext (h f)
      simp [h, h', under, ends_cons, ends_pieces, hlin, ← ih]
    | min =>
      rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩
      · simp [rowOp, under, ends_cons, ends_pieces]
      · simp [rowOp, under, ends_cons, ends_pieces]
      · have h : (fun v => W.cup x y * W.rowOp s f v) = W.cup x y • W.rowOp s f := rfl
        simp [rowOp, under, ends_cons, ends_pieces, h, under_smul, ← ih]

/-- The value of the operator of a row depends only on the values of the function on the words
of the matching length. -/
theorem rowOp_congr (s : List Elementary) {f g : List ι → R} {u : List ι}
    (h : ∀ v : List ι, v.length + simpleEnds s true = u.length + simpleEnds s false →
      f v = g v) :
    W.rowOp s f u = W.rowOp s g u := by
  induction s generalizing f g u with
  | nil => exact h u rfl
  | cons e s ih =>
    cases e <;> rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> simp only [rowOp] <;>
      first
        | (refine ih fun v hv => h _ ?_
           simp [ends_cons, ends_pieces] at hv ⊢
           omega)
        | (refine congrArg _ (ih fun v hv => h _ ?_)
           simp [ends_cons, ends_pieces] at hv ⊢
           omega)
        | (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
             congrArg _ (ih fun v hv => h _ ?_)
           simp [ends_cons, ends_pieces] at hv ⊢
           omega)

/-- A row of vertical strands is the identity on words that cover it. -/
theorem rowOp_replicate (k : ℕ) (f : List ι → R) {u : List ι} (hu : k ≤ u.length) :
    W.rowOp (List.replicate k .id) f u = f u := by
  induction k generalizing f u with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons x u =>
      simp only [List.replicate_succ, rowOp]
      exact ih _ (by simpa using hu)

/-- The number of ends of a row of vertical strands. -/
theorem ends_replicate (k : ℕ) (b : Bool) :
    simpleEnds (List.replicate k Elementary.id) b = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [simpleEnds, List.replicate_succ, show Elementary.id.ends b = 1 from rfl, Nat.add_comm]

/-- The numbers of ends of rows side by side add up. -/
theorem ends_append (s t : List Elementary) (b : Bool) :
    simpleEnds (s ++ t) b = simpleEnds s b + simpleEnds t b := by
  simp [simpleEnds]

/-- Vertical strands on the left of a row. -/
theorem rowOp_replicate_append (l : ℕ) (s : List Elementary) (f : List ι → R) {u : List ι}
    (hu : l ≤ u.length) :
    W.rowOp (List.replicate l .id ++ s) f u = under l (W.rowOp s) f u := by
  rw [rowOp_append, ends_replicate, W.rowOp_replicate l _ hu]

/-- Vertical strands on the right of a row do not change its operator. -/
theorem rowOp_append_replicate (s : List Elementary) (r : ℕ) (f : List ι → R) {u : List ι}
    (hu : simpleEnds s true + r ≤ u.length) :
    W.rowOp (s ++ List.replicate r .id) f u = W.rowOp s f u := by
  rw [rowOp_append]
  refine W.rowOp_congr s fun v hv => ?_
  refine (under_congr _ fun p w hpw hp => ?_).trans (under_id _ f (by omega))
  refine W.rowOp_replicate r _ ?_
  have := congrArg List.length hpw
  simp at this
  omega

/-! ### Words -/

/-- The operator of a stack is the composite. -/
theorem wordOp_append (a b : List (List Elementary)) (f : List ι → R) :
    W.wordOp (a ++ b) f = W.wordOp a (W.wordOp b f) := by
  induction a with
  | nil => rfl
  | cons s a ih => simp [wordOp, ih]

/-- The value of the operator of a sliced diagram at a word of states depends only on the values
of the function on the words of the matching length. -/
theorem wordOp_congr {w : List (List Elementary)} {b t : ℕ} (hw : IsSliced w b t)
    {f g : List ι → R} {u : List ι}
    (h : ∀ v : List ι, v.length + t = u.length + b → f v = g v) :
    W.wordOp w f u = W.wordOp w g u := by
  induction w generalizing t u with
  | nil =>
    cases hw
    exact h u rfl
  | cons s w ih =>
    exact W.rowOp_congr s fun v hv => ih hw.2 fun x hx => h x (by have := hw.1; omega)

/-- A word with vertical strands on both sides of every row acts as the word under the left
strands. -/
theorem wordOp_map_pad {L : List (List Elementary)} {b t : ℕ} (hL : IsSliced L b t) (l r : ℕ)
    (f : List ι → R) {u : List ι} (hu : l + t + r ≤ u.length) :
    W.wordOp (L.map (pad l r)) f u = under l (W.wordOp L) f u := by
  induction L generalizing t u with
  | nil => exact (under_id l f (by omega)).symm
  | cons s L ih =>
    have ht := hL.1
    have e : W.wordOp (List.map (pad l r) (s :: L)) f u =
        W.rowOp (pad l r s) (W.wordOp (L.map (pad l r)) f) u := rfl
    rw [e, W.rowOp_congr (g := under l (W.wordOp L) f) (pad l r s) fun v hv => ih hL.2 (u := v) (by
        simp [pad, ends_append, ends_replicate] at hv
        omega)]
    rw [pad, List.append_assoc, W.rowOp_replicate_append l _ _ (by omega)]
    refine Eq.trans ?_ (under_under l (W.rowOp s) (W.wordOp L) f u)
    refine under_congr l fun p v hpv hp => W.rowOp_append_replicate s r _ ?_
    have := congrArg List.length hpv
    simp at this
    omega

/-! ### Invariance -/

/-- The two words have the same operator at all words of at least `t` states. -/
def Same (t : ℕ) (L L' : List (List Elementary)) : Prop :=
  ∀ (f : List ι → R) (u : List ι), t ≤ u.length → W.wordOp L f u = W.wordOp L' f u

/-- Rows side by side may be drawn at different heights, the left one above. -/
theorem same_split_left (s t : List Elementary) :
    W.Same (simpleEnds (s ++ t) true) [s ++ t]
      [s ++ List.replicate (simpleEnds t true) .id,
        List.replicate (simpleEnds s false) .id ++ t] := by
  intro f u hu
  rw [ends_append] at hu
  simp only [wordOp]
  rw [rowOp_append, W.rowOp_append_replicate s _ _ hu]
  refine W.rowOp_congr s fun v hv => ?_
  exact (W.rowOp_replicate_append _ t f (by omega)).symm

/-- Rows side by side may be drawn at different heights, the right one above. -/
theorem same_split_right (s t : List Elementary) :
    W.Same (simpleEnds (s ++ t) true) [s ++ t]
      [List.replicate (simpleEnds s true) .id ++ t,
        s ++ List.replicate (simpleEnds t false) .id] := by
  intro f u hu
  rw [ends_append] at hu
  simp only [wordOp]
  rw [rowOp_append, W.rowOp_replicate_append _ t _ (by omega)]
  refine (W.under_rowOp s (W.rowMap t) f u).symm.trans ?_
  refine under_congr _ fun p v hpv hp => W.rowOp_congr t fun w hw => ?_
  refine (W.rowOp_append_replicate s _ f ?_).symm
  have := congrArg List.length hpv
  simp at this ⊢
  omega

variable [DecidableEq ι]

/-- The laws for invariance under regular isotopy: the second move in both orders, the third
move, the two zigzags, and the slides of a crossing under a maximum. -/
structure IsRegular : Prop where
  pos_neg : ∀ x y u v, ∑ p, ∑ r, W.pos x y p r * W.neg p r u v = if x = u ∧ y = v then 1 else 0
  neg_pos : ∀ x y u v, ∑ p, ∑ r, W.neg x y p r * W.pos p r u v = if x = u ∧ y = v then 1 else 0
  braid : ∀ x y w u v t, ∑ p, ∑ r, ∑ s, W.pos x y p r * W.pos r w s t * W.pos p s u v =
    ∑ p, ∑ r, ∑ s, W.pos y w r s * W.pos x r u p * W.pos p s v t
  zigzag : ∀ i l, ∑ j, W.cap i j * W.cup j l = if i = l then 1 else 0
  zigzag' : ∀ i l, ∑ j, W.cup i j * W.cap j l = if i = l then 1 else 0
  slide : ∀ x a b c, ∑ i, W.pos x i a b * W.cap i c = ∑ j, W.cap a j * W.neg j x b c
  slide' : ∀ x a b c, ∑ i, W.neg x i a b * W.cap i c = ∑ j, W.cap a j * W.pos j x b c

variable {W}

omit [DecidableEq ι] in
/-- A four-fold sum with the outer pair of indices moved inside. -/
theorem sum₄_comm {M : Type*} [AddCommMonoid M] (F : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

/-- A product of two crossing weights with the pairing of a pair of states. -/
theorem sum_pair_eq (F G : ι → ι → ι → ι → R) (g : ι → ι → R) (x y : ι)
    (h : ∀ u v, ∑ p, ∑ r, F x y p r * G p r u v = if x = u ∧ y = v then 1 else 0) :
    ∑ p, ∑ r, F x y p r * ∑ u, ∑ v, G p r u v * g u v = g x y := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum₄_comm]
  simp only [← Finset.sum_mul, h]
  simp [ite_and, Finset.sum_ite_eq]

/-- The third Reidemeister move at three states. -/
theorem IsRegular.braid_apply (hW : W.IsRegular) (x y w : ι) (g : ι → ι → ι → R) :
    ∑ p, ∑ r, W.pos x y p r * ∑ s, ∑ t, W.pos r w s t * ∑ a, ∑ b, W.pos p s a b * g a b t =
      ∑ r, ∑ s, W.pos y w r s * ∑ a, ∑ p, W.pos x r a p * ∑ b, ∑ t, W.pos p s b t * g a b t := by
  have h1 : ∀ (F : ι → ι → ι → ι → ι → ι → R),
      ∑ p, ∑ r, ∑ s, ∑ t, ∑ a, ∑ b, F p r s t a b =
        ∑ a, ∑ b, ∑ t, ∑ p, ∑ r, ∑ s, F p r s t a b := by
    intro F
    calc ∑ p, ∑ r, ∑ s, ∑ t, ∑ a, ∑ b, F p r s t a b
        = ∑ q : ι × ι × ι × ι × ι × ι,
            F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ q : ι × ι × ι × ι × ι × ι,
            F q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 q.2.2.1 q.1 q.2.1 :=
          Fintype.sum_equiv
            { toFun := fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.2.1, q.1, q.2.1, q.2.2.1)
              invFun := fun q => (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.1, q.2.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ fun _ => rfl
      _ = ∑ a, ∑ b, ∑ t, ∑ p, ∑ r, ∑ s, F p r s t a b := by
          simp only [Fintype.sum_prod_type]
  have h2 : ∀ (F : ι → ι → ι → ι → ι → ι → R),
      ∑ r, ∑ s, ∑ a, ∑ p, ∑ b, ∑ t, F r s a p b t =
        ∑ a, ∑ b, ∑ t, ∑ p, ∑ r, ∑ s, F r s a p b t := by
    intro F
    calc ∑ r, ∑ s, ∑ a, ∑ p, ∑ b, ∑ t, F r s a p b t
        = ∑ q : ι × ι × ι × ι × ι × ι,
            F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ q : ι × ι × ι × ι × ι × ι,
            F q.2.2.2.2.1 q.2.2.2.2.2 q.1 q.2.2.2.1 q.2.1 q.2.2.1 :=
          Fintype.sum_equiv
            { toFun := fun q => (q.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.2.1, q.1, q.2.1)
              invFun := fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.1, q.2.2.2.1, q.2.1, q.2.2.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ fun _ => rfl
      _ = ∑ a, ∑ b, ∑ t, ∑ p, ∑ r, ∑ s, F r s a p b t := by
          simp only [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine (h1 _).trans (Eq.trans ?_ (h2 _).symm)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun t _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, hW.braid x y w a b t]

omit [DecidableEq ι] in
/-- A maximum above a crossing, slid to the other end of the maximum. -/
theorem slide_apply (F G : ι → ι → ι → ι → R) (x : ι) (g : ι → ι → ι → R)
    (h : ∀ a b c, ∑ i, F x i a b * W.cap i c = ∑ j, W.cap a j * G j x b c) :
    ∑ i, ∑ c, W.cap i c * ∑ a, ∑ b, F x i a b * g a b c =
      ∑ a, ∑ j, W.cap a j * ∑ b, ∑ c, G j x b c * g a b c := by
  calc ∑ i, ∑ c, W.cap i c * ∑ a, ∑ b, F x i a b * g a b c
      = ∑ a, ∑ b, ∑ c, (∑ i, F x i a b * W.cap i c) * g a b c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum₄_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a, ∑ b, ∑ c, (∑ j, W.cap a j * G j x b c) * g a b c := by simp only [h]
    _ = ∑ a, ∑ j, W.cap a j * ∑ b, ∑ c, G j x b c * g a b c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm (s := (univ : Finset ι)) (t := (univ : Finset ι))
          (f := fun j b => ∑ c, W.cap a j * (G j x b c * g a b c))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring

/-- The moves of regular isotopy do not change the operators. -/
theorem IsRegular.same_of_mem (hW : W.IsRegular) {L L' : List (List Elementary)}
    (h : (L, L') ∈ regularMoves) :
    ∃ b t, IsSliced L b t ∧ IsSliced L' b t ∧ W.Same t L L' := by
  simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, 0, by decide, by decide, fun f u _ => rfl⟩
  · refine ⟨2, 2, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> simp at hu
    simp only [wordOp, rowOp]
    exact sum_pair_eq W.pos W.neg (fun a b => f (a :: b :: u)) x y (hW.pos_neg x y)
  · refine ⟨2, 2, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> simp at hu
    simp only [wordOp, rowOp]
    exact sum_pair_eq W.neg W.pos (fun a b => f (a :: b :: u)) x y (hW.neg_pos x y)
  · refine ⟨3, 3, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨w, u⟩⟩⟩ <;> simp at hu
    simp only [wordOp, rowOp]
    exact hW.braid_apply x y w fun a b c => f (a :: b :: c :: u)
  · refine ⟨1, 1, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, u⟩ <;> simp at hu
    simp only [wordOp, rowOp, ← mul_assoc]
    simp [← Finset.sum_mul, hW.zigzag]
  · refine ⟨1, 1, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, u⟩ <;> simp at hu
    simp only [wordOp, rowOp, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, mul_comm (W.cap _ _), hW.zigzag']
  · refine ⟨3, 1, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, u⟩ <;> simp at hu
    simp only [wordOp, rowOp]
    exact slide_apply W.pos W.neg x (fun a b c => f (a :: b :: c :: u)) (hW.slide x)
  · refine ⟨3, 1, by decide, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, u⟩ <;> simp at hu
    simp only [wordOp, rowOp]
    exact slide_apply W.neg W.pos x (fun a b c => f (a :: b :: c :: u)) (hW.slide' x)

/-- A word that is sliced with the same number of strands on every side can be split. -/
theorem isSliced_split {a b : List (List Elementary)} {bot top : ℕ}
    (h : IsSliced (a ++ b) bot top) : ∃ mid, IsSliced a mid top ∧ IsSliced b bot mid := by
  induction a generalizing top with
  | nil => exact ⟨top, rfl, h⟩
  | cons s a ih =>
    obtain ⟨mid, h1, h2⟩ := ih h.2
    exact ⟨mid, ⟨h.1, h1⟩, h2⟩

/-- A single row is sliced between its numbers of ends. -/
theorem isSliced_singleton (s : List Elementary) :
    IsSliced [s] (simpleEnds s false) (simpleEnds s true) := ⟨rfl, rfl⟩

/-- Both sides of a local move have the same ends and the same operators. -/
theorem IsRegular.same_of_isLocalRegularMove (hW : W.IsRegular)
    {L L' : List (List Elementary)} (h : IsLocalRegularMove L L') :
    ∃ b t, IsSliced L b t ∧ IsSliced L' b t ∧ W.Same t L L' := by
  rcases h with h | ⟨s, t, rfl, rfl | rfl⟩
  · exact hW.same_of_mem h
  · exact ⟨_, _, isSliced_singleton _, by simp [IsSliced, ends_append, ends_replicate],
      W.same_split_left s t⟩
  · exact ⟨_, _, isSliced_singleton _, by simp [IsSliced, ends_append, ends_replicate],
      W.same_split_right s t⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Vertical strands on the sides of every row add their number to the ends of a word. -/
theorem isSliced_map_pad {L : List (List Elementary)} {b t : ℕ} (hL : IsSliced L b t) (l r : ℕ) :
    IsSliced (L.map (pad l r)) (l + b + r) (l + t + r) := by
  induction L generalizing t with
  | nil => cases hL; exact rfl
  | cons s L ih =>
    obtain ⟨h1, h2⟩ := hL
    refine ⟨by simp [pad, ends_append, ends_replicate, h1, Nat.add_assoc], ?_⟩
    have : simpleEnds (pad l r s) false = l + simpleEnds s false + r := by
      simp [pad, ends_append, ends_replicate, Nat.add_assoc]
    rw [this]
    exact ih h2

/-! ### Matrices of diagrams with `n` ends on both sides -/

variable (W)

/-- The matrix of a word with `n` ends at the top and at the bottom. -/
def mat (n : ℕ) (w : List (List Elementary)) : Matrix (Fin n → ι) (Fin n → ι) R :=
  Matrix.of fun u v => W.wordOp w (fun l => if l = List.ofFn v then 1 else 0) (List.ofFn u)

variable {W}

/-- The moves of regular isotopy do not change the matrix. -/
theorem IsRegular.mat_eq_of_isRegularMove (hW : W.IsRegular) {n : ℕ}
    {w w' : List (List Elementary)} (hw : IsSliced w n n) (h : IsRegularMove w w') :
    W.mat n w = W.mat n w' := by
  obtain ⟨u, v, L, L', l, r, hm, rfl, rfl⟩ := h
  obtain ⟨b, t, hL, hL', hsame⟩ := hW.same_of_isLocalRegularMove hm
  rw [List.append_assoc] at hw
  obtain ⟨m, hu, hLv⟩ := isSliced_split hw
  obtain ⟨m', hLp, -⟩ := isSliced_split hLv
  have hm : (L = [] ∧ m = m') ∨ (L ≠ [] ∧ m = l + t + r) := by
    cases L with
    | nil => exact Or.inl ⟨rfl, (hLp : m' = m).symm⟩
    | cons s L =>
      refine Or.inr ⟨by simp, ?_⟩
      have h1 := hLp.1
      have h2 := (isSliced_map_pad hL l r).1
      omega
  rcases hm with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact absurd hm (by
      rintro (h | ⟨s, s', h, -⟩)
      · simp [regularMoves] at h
      · simp at h)
  · ext x y
    simp only [mat, Matrix.of_apply, List.append_assoc, wordOp_append]
    refine W.wordOp_congr hu fun z hz => ?_
    have hz' : l + t + r ≤ z.length := by simp at hz; omega
    rw [W.wordOp_map_pad hL l r _ hz', W.wordOp_map_pad hL' l r _ hz']
    refine under_congr l fun p q hpq hp => hsame _ _ ?_
    have := congrArg List.length hpq
    simp at this
    omega

/-- Regularly isotopic diagrams have the same matrix. -/
theorem IsRegular.mat_eq_of_rel (hW : W.IsRegular) {n : ℕ}
    {a b : {w : List (List Elementary) // IsSliced w n n}}
    (h : (regularSetoid n).r a b) : W.mat n a.1 = W.mat n b.1 := by
  induction h with
  | rel x y hxy => exact hW.mat_eq_of_isRegularMove x.2 hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (W)

/-- The empty word has the identity matrix. -/
theorem mat_nil (n : ℕ) : W.mat n [] = 1 := by
  ext u v
  simp [mat, wordOp, Matrix.one_apply, List.ofFn_inj]

/-- A function on words of length `n` is the combination of the indicators of these words. -/
theorem wordOp_eq_sum {n : ℕ} {w : List (List Elementary)} (hw : IsSliced w n n)
    (g : List ι → R) {u : List ι} (hu : u.length = n) :
    W.wordOp w g u =
      ∑ v : Fin n → ι, W.wordOp w (fun l => if l = List.ofFn v then 1 else 0) u *
        g (List.ofFn v) := by
  have h : W.wordOp w g u = W.wordMap w
      (∑ v : Fin n → ι, g (List.ofFn v) • fun l => if l = List.ofFn v then (1 : R) else 0) u := by
    rw [wordMap_apply]
    refine W.wordOp_congr hw fun l hl => ?_
    have hl' : l.length = n := by omega
    subst hl'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (fun i => l[i]) (fun v _ hv => if_neg fun e => hv ?_) (by simp),
      if_pos (by simp), ]
    · simp
    · exact List.ofFn_injective (e.symm.trans (by simp))
  rw [h, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, wordMap_apply, mul_comm]

/-- Stacking multiplies the matrices. -/
theorem mat_append {n : ℕ} {a : List (List Elementary)} (ha : IsSliced a n n)
    (b : List (List Elementary)) : W.mat n (a ++ b) = W.mat n a * W.mat n b := by
  ext u v
  simp only [mat, Matrix.mul_apply, Matrix.of_apply, wordOp_append]
  exact W.wordOp_eq_sum ha _ (by simp)

variable {W}

/-- The matrices as a monoid homomorphism on the tangles in the strip. -/
def IsRegular.matHom (hW : W.IsRegular) (n : ℕ) :
    StripTangle n →* Matrix (Fin n → ι) (Fin n → ι) R where
  toFun := Quotient.lift (fun a => W.mat n a.1) fun _ _ h => hW.mat_eq_of_rel h
  map_one' := W.mat_nil n
  map_mul' x y := Quotient.inductionOn₂ x y fun a b => W.mat_append a.2 b.1

/-- The homomorphism on the tangle of a diagram is the matrix of the diagram. -/
theorem IsRegular.matHom_mk (hW : W.IsRegular) {n : ℕ} (w : List (List Elementary))
    (h : IsSliced w n n) : hW.matHom n (StripTangle.mk w h) = W.mat n w := rfl

end Weights

end Diagram.Sliced
