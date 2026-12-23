/-
The second and the third move of coloured complexes in small disks.
-/
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TanglePlan

/-!
# The second and the third move in small disks

With projectors in the boxes the two pictures of the second move, and those of the third, have
homotopy equivalent coloured complexes.  Both pictures are drawn in layers, so their classes are
products of projectors on bands and crossings of cables, and the boxes between the crossings are
absorbed.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_bigon`.
* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_triangle`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram ShiftedDotted

variable {R : Type} [CommRing R] {m N : ℕ}

/-- A projector on one of the bands is a box. -/
theorem isBox_bandBox {r : ℕ} (hN : N = m * r) {C : BddTangleComplex R m}
    (hC : C.IsProjectorLike) (b : Fin r) : StackClass.IsBox m (m * b) (bandBox hN C b) :=
  StackClass.isBox_boxAt _ hC

/-- A projector on one of the bands is absorbed. -/
theorem isBandAbsorbed_bandBox {r : ℕ} (hN : N = m * r) {C : BddTangleComplex R m}
    (hC : C.IsProjectorLike) (b : Fin r) : StackClass.IsBandAbsorbed m (bandBox hN C b) :=
  (isBox_bandBox hN hC b).isBandAbsorbed

/-- Moves among three crossings come to the front. -/
theorem shiftClass_three (x y z : ℤ) (a u b v c w d : StackClass R N) :
    a * (shiftClass R N x * u) * b * (shiftClass R N y * v) * c * (shiftClass R N z * w) * d =
      shiftClass R N (x + y + z) * (a * u * b * v * c * w * d) := by
  have h : ∀ (k : ℤ) (p q : StackClass R N),
      p * (shiftClass R N k * q) = shiftClass R N k * (p * q) := fun k p q => by
    rw [← mul_assoc, ← (shiftClass_commute k p).eq, mul_assoc]
  rw [shiftClass_add, shiftClass_add]
  simp only [mul_assoc]
  rw [h x a, h y b, h y u, h y a, h z c, h z v, h z b, h z u, h z a]

/-- Moves among two crossings come to the front. -/
theorem shiftClass_two (x y : ℤ) (a u b v c : StackClass R N) :
    a * (shiftClass R N x * u) * b * (shiftClass R N y * v) * c =
      shiftClass R N (x + y) * (a * u * b * v * c) := by
  have h : ∀ (k : ℤ) (p q : StackClass R N),
      p * (shiftClass R N k * q) = shiftClass R N k * (p * q) := fun k p q => by
    rw [← mul_assoc, ← (shiftClass_commute k p).eq, mul_assoc]
  rw [shiftClass_add]
  simp only [mul_assoc]
  rw [h x a, h y b, h y u, h y a]

/-- The boxed bracket is bounded above. -/
theorem boundedAbove_boxedBracket {s : List Bool} (T : OrientedTangleDiagram s)
  (C : BddTangleComplex R m) :
    boundedAbove (T.boxedBracket R m C.1 C.2) :=
  boundedAbove_boundedAboveOperation _
    (isSlotAdditive_shiftedDotOp R _ (T.isDrawable_colouredArcs m)) (Or.inl rfl) _ _

/-- Transported complexes are bounded above. -/
theorem boundedAbove_rec {k k' : ℕ} (h : k = k')
    {X : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ} (hX : boundedAbove X) :
    boundedAbove (h ▸ X : CochainComplex (Mat_ (ShiftedDotted R k')) ℤ) := by
  subst h
  exact hX

/-- Equal classes give equivalent moved complexes. -/
theorem nonempty_homotopyEquiv_shifted_of_mk_eq {k : ℕ} (h : k = N + N)
    {X Y : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ} (hX : boundedAbove X) (hY : boundedAbove Y)
    (e : StackClass.mk (⟨h ▸ X, boundedAbove_rec h hX⟩ : BddTangleComplex R N) =
      StackClass.mk ⟨h ▸ Y, boundedAbove_rec h hY⟩) (a b : ℤ) :
    Nonempty (HomotopyEquiv (shiftedComplex (shiftBy R k a) b (Or.inl rfl) X)
      (shiftedComplex (shiftBy R k a) b (Or.inl rfl) Y)) := by
  subst h
  exact nonempty_homotopyEquiv_shiftedComplex _ _ _ (StackClass.mk_eq_mk.1 e)

/-- A class moved by `d` gives a complex equivalent to the one moved back. -/
theorem nonempty_homotopyEquiv_shifted_of_mk_shift {k : ℕ} (h : k = N + N)
    {X Y : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ} (hX : boundedAbove X) (hY : boundedAbove Y)
    (d : ℤ) (e : StackClass.mk (⟨h ▸ X, boundedAbove_rec h hX⟩ : BddTangleComplex R N) =
      shiftClass R N d * StackClass.mk ⟨h ▸ Y, boundedAbove_rec h hY⟩)
    {a b a' b' : ℤ} (ha : a = -d) (hb : b = -d) (ha' : a' = 0) (hb' : b' = 0) :
    Nonempty (HomotopyEquiv (shiftedComplex (shiftBy R k a) b (Or.inl rfl) X)
      (shiftedComplex (shiftBy R k a') b' (Or.inl rfl) Y)) := by
  subst h ha hb ha' hb'
  let A : BddTangleComplex R N := ⟨X, hX⟩
  let B : BddTangleComplex R N := ⟨Y, hY⟩
  refine (StackClass.mk_eq_mk (X := A.shift (-d)) (Y := B.shift 0)).1 ?_
  rw [mk_shift, mk_shift, show StackClass.mk A = _ from e, ← mul_assoc, ← shiftClass_add,
    neg_add_cancel]

namespace OrientedTangleDiagram

open StackClass

/-- The layers of the bigon, from the top. -/
def bigonLayers (a c : Bool) : Fin 8 → (bigon a c).PlanLayer 2 :=
  ![Sum.inr (Sum.inr ⟨(1 : Fin 2), (3 : Fin 4)⟩, 0),
    Sum.inr (Sum.inr ⟨(1 : Fin 2), (2 : Fin 4)⟩, 1), Sum.inl ((1 : Fin 2), 0),
    Sum.inr (Sum.inr ⟨(0 : Fin 2), (3 : Fin 4)⟩, 0),
    Sum.inr (Sum.inr ⟨(0 : Fin 2), (2 : Fin 4)⟩, 1), Sum.inl ((0 : Fin 2), 0),
    Sum.inr (Sum.inl (0 : Fin 4), 0), Sum.inr (Sum.inl (1 : Fin 4), 1)]

/-- Every hole of the bigon has one layer. -/
theorem bijective_bigonLayers (a c : Bool) :
    Function.Bijective fun i => (bigon a c).layerHole (bigonLayers a c i) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩ <;>
    (cases a <;> cases c <;> decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- The layers draw the bigon. -/
theorem draws_bigon (a c : Bool) :
    ((bigon a c).tanglePlan (bigonLayers a c) (bijective_bigonLayers a c)).Draws
      ((cutBands (bigon a c).arcs (bigon a c).boxArc
        (bigon a c).isParallel_boxArc.isCut).castOuter
          (rfl : [a, c, !c, !a].length = 2 + 2)) := by
  constructor <;> (cases a <;> cases c <;> decide +kernel)

/-- The layers of two parallel strands. -/
def parallelLayers (a c : Bool) : Fin 2 → (parallel a c).PlanLayer 2 :=
  ![Sum.inr (Sum.inl (0 : Fin 4), 0), Sum.inr (Sum.inl (1 : Fin 4), 1)]

/-- Every hole of the parallel strands has one layer. -/
theorem bijective_parallelLayers (a c : Bool) :
    Function.Bijective fun i => (parallel a c).layerHole (parallelLayers a c i) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩ <;>
    (cases a <;> cases c <;> decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- The layers draw the parallel strands. -/
theorem draws_parallel (a c : Bool) :
    ((parallel a c).tanglePlan (parallelLayers a c) (bijective_parallelLayers a c)).Draws
      ((cutBands (parallel a c).arcs (parallel a c).boxArc
        (parallel a c).isParallel_boxArc.isCut).castOuter
          (rfl : [a, c, !c, !a].length = 2 + 2)) := by
  constructor <;> (cases a <;> cases c <;> decide +kernel)

/-- The numbers of positive and negative crossings. -/
theorem numPositive_bigon (a c : Bool) :
    (bigon a c).numPositive = 1 ∧ (bigon a c).numNegative = 1 ∧
      (parallel a c).numPositive = 0 ∧ (parallel a c).numNegative = 0 := by
  cases a <;> cases c <;> decide +kernel

/-- **The second move in a small disk.** -/
theorem nonempty_homotopyEquiv_bigon {C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
    (hC : boundedAbove C)
    (hP : ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv C Q))
    (a c : Bool) :
    Nonempty (HomotopyEquiv ((bigon a c).boxedTangleComplex R m C hC)
      ((parallel a c).boxedTangleComplex R m C hC)) := by
  have hk : 4 * m = (m + m) + (m + m) := four_mul_eq_add m
  have hN : m + m = m * 2 := (Nat.mul_two m).symm
  have hL := letterMoves R (m + m)
  let C₀ : BddTangleComplex R m := ⟨C, hC⟩
  have hC₀ : C₀.IsProjectorLike := hP
  obtain ⟨p₁, n₁, p₂, n₂⟩ := numPositive_bigon a c
  have e₁ := (bigon a c).mk_boxedBracket hN C₀ hL hC₀ (rfl : [a, c, !c, !a].length = 2 + 2) hk
    (bigonLayers a c) (bijective_bigonLayers a c) (draws_bigon a c)
    (X := ⟨hk ▸ (bigon a c).boxedBracket R m C hC,
      boundedAbove_rec hk (boundedAbove_boxedBracket _ C₀)⟩) (rec_heq_self hk _)
  have e₂ := (parallel a c).mk_boxedBracket hN C₀ hL hC₀ (rfl : [a, c, !c, !a].length = 2 + 2) hk
    (parallelLayers a c) (bijective_parallelLayers a c) (draws_parallel a c)
    (X := ⟨hk ▸ (parallel a c).boxedBracket R m C hC,
      boundedAbove_rec hk (boundedAbove_boxedBracket _ C₀)⟩) (rec_heq_self hk _)
  let B := bandBox hN C₀ 0 * bandBox hN C₀ 1
  have hB : IsBandFull m 2 B := ⟨bandBox hN C₀, isBox_bandBox hN hC₀, by simp [B, List.ofFn_succ]⟩
  have hA : IsBandAbsorbed m B :=
    (isBandAbsorbed_bandBox hN hC₀ 0).mul (isBandAbsorbed_bandBox hN hC₀ 1)
  have key := hL.banded_cancel (letterMoves R (m + m - 2)) (k := 0) hN
    (by omega : m * (0 + 2) ≤ m + m) true hA hA hB
  have k₁ : (List.ofFn fun i => (bigon a c).layerClass hN C₀ hL (bigonLayers a c i)).prod =
      shiftClass R (m + m) (-((m * m : ℤ) * signedShift true) +
        -((m * m : ℤ) * signedShift false)) * B := by
    conv_rhs => rw [← key]
    rw [← shiftClass_two]
    simp [List.ofFn_succ, bigonLayers, layerClass, B, bigon, TangleDiagram.bigon,
      TangleDiagram.ofTable, mul_assoc]
  have k₂ : (List.ofFn fun i => (parallel a c).layerClass hN C₀ hL (parallelLayers a c i)).prod =
      B := by
    simp [List.ofFn_succ, parallelLayers, layerClass, B]
  rw [k₁, ← e₂.trans k₂] at e₁
  refine nonempty_homotopyEquiv_shifted_of_mk_shift hk (boundedAbove_boxedBracket _ C₀)
    (boundedAbove_boxedBracket _ C₀) _ e₁ ?_ ?_ ?_ ?_ <;>
    simp [p₁, n₁, p₂, n₂, signedShift]

/-- The layers of the triangle, from the top. -/
def triangleLayers (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    Fin 12 → (triangle h a b c).PlanLayer 3 :=
  ![Sum.inr (Sum.inr ⟨(1 : Fin 3), (3 : Fin 4)⟩, 0),
    Sum.inr (Sum.inr ⟨(0 : Fin 3), (3 : Fin 4)⟩, 1),
    Sum.inr (Sum.inr ⟨(0 : Fin 3), (2 : Fin 4)⟩, 2), Sum.inl ((0 : Fin 3), 1),
    Sum.inr (Sum.inr ⟨(1 : Fin 3), (2 : Fin 4)⟩, 1),
    Sum.inr (Sum.inr ⟨(2 : Fin 3), (2 : Fin 4)⟩, 2), Sum.inl ((1 : Fin 3), 0),
    Sum.inr (Sum.inr ⟨(2 : Fin 3), (3 : Fin 4)⟩, 1), Sum.inl ((2 : Fin 3), 1),
    Sum.inr (Sum.inl (0 : Fin 6), 0), Sum.inr (Sum.inl (1 : Fin 6), 1),
    Sum.inr (Sum.inl (2 : Fin 6), 2)]

/-- The layers of the triangle after the move. -/
def triangleLayers' (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    Fin 12 → (triangle' h a b c).PlanLayer 3 :=
  ![Sum.inr (Sum.inr ⟨(2 : Fin 3), (3 : Fin 4)⟩, 0),
    Sum.inr (Sum.inr ⟨(2 : Fin 3), (2 : Fin 4)⟩, 1),
    Sum.inr (Sum.inr ⟨(1 : Fin 3), (2 : Fin 4)⟩, 2), Sum.inl ((2 : Fin 3), 0),
    Sum.inr (Sum.inr ⟨(0 : Fin 3), (3 : Fin 4)⟩, 0),
    Sum.inr (Sum.inr ⟨(1 : Fin 3), (3 : Fin 4)⟩, 1), Sum.inl ((1 : Fin 3), 1),
    Sum.inr (Sum.inr ⟨(0 : Fin 3), (2 : Fin 4)⟩, 1), Sum.inl ((0 : Fin 3), 0),
    Sum.inr (Sum.inl (0 : Fin 6), 0), Sum.inr (Sum.inl (1 : Fin 6), 1),
    Sum.inr (Sum.inl (2 : Fin 6), 2)]

/-- Every hole of the triangle has one layer. -/
theorem bijective_triangleLayers (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (Function.Bijective fun i => (triangle h a b c).layerHole (triangleLayers h a b c i)) ∧
      Function.Bijective fun i => (triangle' h a b c).layerHole (triangleLayers' h a b c i) := by
  constructor <;> refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩ <;>
    (revert h; cases a <;> cases b <;> cases c <;> decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- The layers draw the triangle. -/
theorem draws_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ((triangle h a b c).tanglePlan (triangleLayers h a b c)
      (bijective_triangleLayers h a b c).1).Draws
      ((cutBands (triangle h a b c).arcs (triangle h a b c).boxArc
        (triangle h a b c).isParallel_boxArc.isCut).castOuter
          (rfl : [a, b, c, !a, !b, !c].length = 3 + 3)) := by
  constructor <;> (revert h; cases a <;> cases b <;> cases c <;> decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- The layers draw the triangle after the move. -/
theorem draws_triangle' (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    ((triangle' h a b c).tanglePlan (triangleLayers' h a b c)
      (bijective_triangleLayers h a b c).2).Draws
      ((cutBands (triangle' h a b c).arcs (triangle' h a b c).boxArc
        (triangle' h a b c).isParallel_boxArc.isCut).castOuter
          (rfl : [a, b, c, !a, !b, !c].length = 3 + 3)) := by
  constructor <;> (revert h; cases a <;> cases b <;> cases c <;> decide +kernel)

/-- The move keeps the numbers of positive and negative crossings. -/
theorem numPositive_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle h a b c).numPositive = (triangle' h a b c).numPositive ∧
      (triangle h a b c).numNegative = (triangle' h a b c).numNegative := by
  revert h
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- The heights of three strands are ordered. -/
theorem decide_lt_transitive : ∀ h : Equiv.Perm (Fin 3),
    decide (h 1 < h 2) = decide (h 0 < h 1) → decide (h 0 < h 2) = decide (h 1 < h 2) := by
  decide +kernel

/-- **The third move in a small disk.** -/
theorem nonempty_homotopyEquiv_triangle {C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
    (hC : boundedAbove C)
    (hP : ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv C Q))
    (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    Nonempty (HomotopyEquiv ((triangle h a b c).boxedTangleComplex R m C hC)
      ((triangle' h a b c).boxedTangleComplex R m C hC)) := by
  have hk : 6 * m = (m + m + m) + (m + m + m) := by omega
  have hN : m + m + m = m * 3 := by omega
  have hL := letterMoves R (m + m + m)
  let C₀ : BddTangleComplex R m := ⟨C, hC⟩
  have hC₀ : C₀.IsProjectorLike := hP
  obtain ⟨p, n⟩ := numPositive_triangle h a b c
  have e₁ := (triangle h a b c).mk_boxedBracket hN C₀ hL hC₀
    (rfl : [a, b, c, !a, !b, !c].length = 3 + 3) hk
    (triangleLayers h a b c) (bijective_triangleLayers h a b c).1 (draws_triangle h a b c)
    (X := ⟨hk ▸ (triangle h a b c).boxedBracket R m C hC,
      boundedAbove_rec hk (boundedAbove_boxedBracket _ C₀)⟩) (rec_heq_self hk _)
  have e₂ := (triangle' h a b c).mk_boxedBracket hN C₀ hL hC₀
    (rfl : [a, b, c, !a, !b, !c].length = 3 + 3) hk
    (triangleLayers' h a b c) (bijective_triangleLayers h a b c).2 (draws_triangle' h a b c)
    (X := ⟨hk ▸ (triangle' h a b c).boxedBracket R m C hC,
      boundedAbove_rec hk (boundedAbove_boxedBracket _ C₀)⟩) (rec_heq_self hk _)
  let x := decide (h 0 < h 1)
  let y := decide (h 0 < h 2)
  let z := decide (h 1 < h 2)
  let q := fun o => -((m * m : ℤ) * signedShift o)
  let β := bandBox hN C₀
  have hB : IsBandFull m 3 (β 0 * β 1 * β 2) :=
    ⟨β, isBox_bandBox hN hC₀, by simp [List.ofFn_succ, mul_assoc]⟩
  have hb := fun k => isBandAbsorbed_bandBox hN hC₀ k
  have hxyz : z = x → y = z := decide_lt_transitive h
  have key := hL.banded_braid (letterMoves R (m + m + m - 2)) (k := 0) hN
    (by omega : m * (0 + 3) ≤ m + m + m) hxyz (((hb 0).mul (hb 1)).mul (hb 2))
    ((hb 0).mul (hb 1)) (hb 1) hB (((hb 0).mul (hb 1)).mul (hb 2)) ((hb 1).mul (hb 2)) (hb 1)
  have k₁ : (List.ofFn fun i =>
      (triangle h a b c).layerClass hN C₀ hL (triangleLayers h a b c i)).prod =
      shiftClass R (m + m + m) (q x + q y + q z) * (β 0 * β 1 * β 2 * hL.cableUnit m 1 x *
        (β 1 * β 2) * hL.cableUnit m 0 y * β 1 * hL.cableUnit m 1 z * (β 0 * β 1 * β 2)) := by
    rw [← shiftClass_three]
    simp [List.ofFn_succ, triangleLayers, layerClass, β, q, x, y, z, triangle,
      TangleDiagram.triangle, TangleDiagram.ofTable, mul_assoc]
  have k₂ : (List.ofFn fun i =>
      (triangle' h a b c).layerClass hN C₀ hL (triangleLayers' h a b c i)).prod =
      shiftClass R (m + m + m) (q z + q y + q x) * (β 0 * β 1 * β 2 * hL.cableUnit m 0 z *
        (β 0 * β 1) * hL.cableUnit m 1 y * β 1 * hL.cableUnit m 0 x * (β 0 * β 1 * β 2)) := by
    rw [← shiftClass_three]
    simp [List.ofFn_succ, triangleLayers', layerClass, β, q, x, y, z, triangle',
      TangleDiagram.triangle', TangleDiagram.ofTable, mul_assoc]
  rw [key, show q z + q y + q x = q x + q y + q z by ring] at k₂
  rw [k₁, ← e₂.trans k₂] at e₁
  unfold boxedTangleComplex
  simp only [p, n]
  exact nonempty_homotopyEquiv_shifted_of_mk_eq hk (boundedAbove_boxedBracket _ C₀)
    (boundedAbove_boxedBracket _ C₀) e₁ _ _

end OrientedTangleDiagram

end BarNatan
