/-
Train tracks of parallel copies of a closed curve with crossover arrows.
-/
import Canon.BorderedFloer.ExtendedTypeD
import Canon.Lemmas.BorderedFloer.PuncturedTorus.FewestCrossings
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Parallel curves with crossover arrows

Hanselman, Rasmussen and Watson draw a curve with a local system of dimension `n` as a train track:
`n` parallel copies of the curve with crossover arrows between them.  An arrow from one copy to
another is a pair of oriented edges that cross each other, one for each direction of travel, so a
smooth path that meets it may change from the first copy to the second, whichever way it goes.

The train track is cut open along `α ∪ β`.  Its matrix counts the smooth oriented paths through the
square from one crossing to another, with the weight `U` for those that have the base point on their
left.

## Main definitions

* `BorderedFloer.StrandPath`: the smooth paths along parallel strands with crossover arrows.
* `BorderedFloer.ParallelTrack`: the train track of parallel copies of a curve.
* `BorderedFloer.ParallelTrack.SquarePath`: its smooth oriented paths through the square.
* `BorderedFloer.ParallelTrack.matrix`: the matrix that counts them.

## Main results

* `BorderedFloer.StrandPath.natCast_card`: the number of smooth paths along the strands modulo two
  is a product of elementary matrices.
-/

noncomputable section

namespace BorderedFloer

open PuncturedTorus (axes axisCrossings)

/-- The smooth paths along `n` parallel strands, past the crossover arrows of a list, from the
strand `p` to the strand `q`: past each arrow a path stays on its strand, or it follows the arrow
from the strand where the arrow starts to the strand where it ends.

See more: hrw-bordered-floer-homology p.31 ; hrw-bordered-floer-homology p.50 -/
inductive StrandPath {n : ℕ} : List (Fin n × Fin n) → Fin n → Fin n → Type
  /-- Without arrows a path stays on its strand. -/
  | refl (p : Fin n) : StrandPath [] p p
  /-- The path stays on its strand at the first arrow. -/
  | stay (a : Fin n × Fin n) {l : List (Fin n × Fin n)} {p q : Fin n} (P : StrandPath l p q) :
      StrandPath (a :: l) p q
  /-- The path follows the first arrow. -/
  | follow (a : Fin n × Fin n) {l : List (Fin n × Fin n)} {q : Fin n} (P : StrandPath l a.2 q) :
      StrandPath (a :: l) a.1 q

/-- The product of the elementary matrices of the crossover arrows of a list, in their order. -/
def arrowMatrix {n : ℕ} (l : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (l.map fun a => Matrix.transvection a.1 a.2 1).prod

namespace StrandPath

variable {n : ℕ} {l : List (Fin n × Fin n)} {p q : Fin n}

/-- The paths past no arrow. -/
def nilEquiv : StrandPath ([] : List (Fin n × Fin n)) p q ≃ PLift (p = q) where
  toFun P := by cases P; exact ⟨rfl⟩
  invFun h := h.down ▸ refl p
  left_inv P := by cases P; rfl
  right_inv := by rintro ⟨rfl⟩; rfl

/-- The paths past the first arrow of a list. -/
def consEquiv (a : Fin n × Fin n) :
    StrandPath (a :: l) p q ≃ StrandPath l p q ⊕ PLift (p = a.1) × StrandPath l a.2 q where
  toFun P := by
    cases P with
    | stay _ P => exact Sum.inl P
    | follow _ P => exact Sum.inr (⟨rfl⟩, P)
  invFun P := match P with
    | Sum.inl P => stay a P
    | Sum.inr (h, P) => h.down ▸ follow a P
  left_inv P := by cases P <;> rfl
  right_inv P := by
    rcases P with P | ⟨⟨h⟩, P⟩
    · rfl
    · subst h; rfl

instance : Finite (StrandPath l p q) := by
  induction l generalizing p with
  | nil => exact .of_equiv _ nilEquiv.symm
  | cons a l ih =>
    have := @ih p
    have := @ih a.2
    exact .of_equiv _ (consEquiv a).symm

/-- **The number of paths modulo two is a product of elementary matrices**, one for every arrow, in
the order in which the arrows are passed. -/
theorem natCast_card (l : List (Fin n × Fin n)) (p q : Fin n) :
    (Nat.card (StrandPath l p q) : ZMod 2) = arrowMatrix l p q := by
  unfold arrowMatrix
  induction l generalizing p with
  | nil =>
    rw [Nat.card_congr nilEquiv, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs with h
    · simp [h]
    · have : IsEmpty (PLift (p = q)) := ⟨fun e => h e.down⟩
      simp
  | cons a l ih =>
    rw [Nat.card_congr (consEquiv a), Nat.card_sum, Nat.card_prod, List.map_cons, List.prod_cons,
      Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Nat.cast_add,
      Nat.cast_mul, ih, ih]
    congr 1
    rcases eq_or_ne p a.1 with rfl | h
    · simp
    · have : IsEmpty (PLift (p = a.1)) := ⟨fun e => h e.down⟩
      simp [Matrix.single_mul_apply_of_ne, h]

end StrandPath

/-- The side of the square around the point `m` of the plane on which the point `x` of its boundary
lies: the right, bottom, left and top sides have the numbers `0`, `1`, `2` and `3`. -/
def squareSide (m x : ℝ × ℝ) : Fin 4 :=
  if x.1 = ⌊m.1⌋ + 1 then 0 else if x.2 = ⌊m.2⌋ then 1 else if x.1 = ⌊m.1⌋ then 2 else 3

/-- The train track made of `n` parallel copies of an immersed closed curve and of crossover arrows
between them.  The curve is transverse to `α` and `β`, it crosses them as rarely as any curve freely
homotopic to it, though at least once, and it has no loop between two crossings.  No arrow meets `α`
or `β`.  The arrows are listed for each arc from one crossing to the next, in the order in which the
curve passes them, and the pair `(p, q)` is an arrow from the copy `p` to the copy `q`.

See more: hrw-bordered-floer-homology p.50 ; hrw-bordered-floer-homology p.51 -/
structure ParallelTrack (n : ℕ) where
  /-- A lift of the curve. -/
  curve : ℝ → ℝ × ℝ
  /-- The curve is immersed. -/
  isImmersed : IsImmersedCurve curve
  /-- The curve is transverse to `α`. -/
  transverse_fst : ∀ t, ∀ m : ℤ, (curve t).1 = m → (deriv curve t).1 ≠ 0
  /-- The curve is transverse to `β`. -/
  transverse_snd : ∀ t, ∀ m : ℤ, (curve t).2 = m → (deriv curve t).2 ≠ 0
  /-- The curve has the fewest crossings with `α` and `β` in its free homotopy class. -/
  isMinimal : ∀ γ, IsFreelyHomotopic curve γ →
    (axisCrossings curve).encard ≤ (axisCrossings γ).encard
  /-- One less than the number of crossings. -/
  last : ℕ
  /-- The parameters of the crossings in order. -/
  crossing : ℤ → ℝ
  /-- The crossings are in order. -/
  strictMono_crossing : StrictMono crossing
  /-- Every crossing is listed. -/
  range_crossing : Set.range crossing = curve ⁻¹' axes
  /-- The crossings repeat with the period of the curve. -/
  crossing_add : ∀ i, crossing (i + (last + 1)) = crossing i + 1
  /-- The curve does not meet itself between two crossings. -/
  injOn : ∀ i, Set.InjOn curve (Set.Icc (crossing i) (crossing (i + 1)))
  /-- The crossover arrows on the arc after each crossing. -/
  arrows : Fin (last + 1) → List (Fin n × Fin n)
  /-- An arrow joins two different copies. -/
  arrow_ne : ∀ i, ∀ a ∈ arrows i, a.1 ≠ a.2

namespace ParallelTrack

variable {n : ℕ} (T : ParallelTrack n)

/-- A point in the middle of the arc after the crossing `i`. -/
def middle (i : ℤ) : ℝ × ℝ :=
  T.curve ((T.crossing i + T.crossing (i + 1)) / 2)

/-- The side of the square on which the arc after the crossing `i` starts. -/
def startSide (i : ℤ) : Fin 4 :=
  squareSide (T.middle i) (T.curve (T.crossing i))

/-- The side of the square on which the arc after the crossing `i` ends. -/
def endSide (i : ℤ) : Fin 4 :=
  squareSide (T.middle i) (T.curve (T.crossing (i + 1)))

/-- The crossings of the train track with `α` and `β`: a crossing of the curve on each copy. -/
abbrev Crossing : Type :=
  Fin (T.last + 1) × Fin n

/-- The smooth oriented paths of the train track through the square, from one marked point of its
boundary to another.  A crossing `x` of the train track gives a marked point on each of two opposite
sides, `(x, a)` on the side `a`.  A path follows one of the arcs of the curve, forwards or
backwards.

See more: hrw-bordered-floer-homology p.27 -/
inductive SquarePath : T.Crossing × Fin 4 → T.Crossing × Fin 4 → Type
  /-- A path in the direction of the curve. -/
  | forward (i : Fin (T.last + 1)) {p q : Fin n} (P : StrandPath (T.arrows i) p q) :
      SquarePath ((i, p), T.startSide i) ((i + 1, q), T.endSide i)
  /-- A path against the direction of the curve. -/
  | backward (i : Fin (T.last + 1)) {p q : Fin n} (P : StrandPath (T.arrows i).reverse p q) :
      SquarePath ((i + 1, p), T.endSide i) ((i, q), T.startSide i)

/-- The matrix of the train track: it counts the smooth oriented paths through the square modulo
two.  A path has the base point, in the upper right corner, on its right when its first side comes
before its last one in the order right, bottom, left, top; otherwise it has the weight `U`.

See more: hrw-bordered-floer-homology p.27
Convention: the variable `U` of `F₂[U]/U²` is the dual number `ε`. -/
def matrix : Matrix (T.Crossing × Fin 4) (T.Crossing × Fin 4) (DualNumber (ZMod 2)) :=
  fun u v => (Nat.card (T.SquarePath u v) : DualNumber (ZMod 2)) *
    if u.2 < v.2 then 1 else DualNumber.eps

/-- The matrix that the arrows define once round the curve: its entry at `(p, q)` is the number
modulo two of the smooth paths from the copy `p` to the copy `q` in the direction of the curve.

See more: hrw-bordered-floer-homology p.50 -/
def localSystem : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun p q => Nat.card (StrandPath (List.ofFn T.arrows).flatten p q)

end ParallelTrack

end BorderedFloer
