/-
The products of the bimodules of a word of pieces without closed circles.
-/
import Canon.Lemmas.BorderedKnot.Assembly.Start
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Invariance.Transport
import Canon.Lemmas.BorderedKnot.Invariance.WordPairing
import Canon.Lemmas.BorderedKnot.RowProduct

/-!
# Products along words of pieces

Along a word of pieces without closed circles every partial product is defined, is a type D
structure and is graded by the pairing of its line by the strands above.  One more piece below
equivalent products gives equivalent products.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.WordAssembled`: what is known of a partial product.
* `BorderedKnot.IsInvariantMove`: two windows give equivalent products below every partial
  product.

## Main results

* `BorderedKnot.WordAssembled.foldl`: a word keeps it.
* `BorderedKnot.PartialProduct.EquivalentAlong.foldl`: a word below equivalent products.
-/

namespace BorderedKnot

open Diagram DAOperations Finset

/-- A partial product on the line `l` that is defined, is a type D structure and is graded by
the pairing `f`. -/
structure WordAssembled (l : List Bool) (A : PartialProduct) (f : ℕ → ℕ) : Prop where
  defined : A.defined
  points : A.points = l.length
  upward : A.upward = upwardPoints l
  occupied : 2 * A.occupied = l.length
  bimodule : A.module.IsDABimodule
  adapted : A.module.IsGradedBy (Sum.map f id)

/-- Below every partial product the two windows give equivalent products. -/
def IsInvariantMove (x y : List Piece) : Prop :=
  ∀ l m A f, WordAssembled l A f → lineAfter x l = some m → lineAfter y l = some m →
    IsCircleFree f x → IsCircleFree f y →
      PartialProduct.EquivalentAlong (pairingBelow x f) (x.foldl PartialProduct.addPiece A)
        (y.foldl PartialProduct.addPiece A)

variable {l m : List Bool} {A B : PartialProduct} {f : ℕ → ℕ}

/-- The product over no pieces. -/
theorem wordAssembled_start (f : ℕ → ℕ) : WordAssembled [] PartialProduct.start f :=
  ⟨trivial, rfl, rfl, rfl, (start_laws (Sum.map f id)).1, (start_laws (Sum.map f id)).2⟩

/-- The pairing of a partial product pairs its line. -/
theorem WordAssembled.isPairedLine (h : WordAssembled l A f) : IsPairedLine l.length f :=
  fun _ ht =>
    let ⟨h₁, h₂, h₃, _⟩ := pairing_spec h.adapted.1 (h.points.symm ▸ ht)
    ⟨h.points ▸ h₁, h₂, h₃⟩

/-- The upward points of a line lie on it. -/
theorem upwardPoints_subset (l : List Bool) : upwardPoints l ⊆ Icc 1 l.length :=
  filter_subset _ _

/-- One more piece keeps the assembly. -/
theorem WordAssembled.addPiece (h : WordAssembled l A f) {x : Piece}
    (hx : x.nextLine l = some m) (hne : x.1 = .min → f x.2.1 ≠ x.2.1 + 1) :
    WordAssembled m (A.addPiece x) (x.pairingBelow f) := by
  obtain ⟨n, k, S, X, corners, dfd⟩ := A
  obtain ⟨hdef, hn, hS, hk, hX, hAA⟩ := h
  dsimp only at hdef hn hS hk hX hAA
  subst hn hS
  obtain ⟨hid, hc, hcl, hlen, -, -⟩ := Piece.nextLine_spec hx
  obtain ⟨e, c, u⟩ := x
  dsimp only at hid hc hne
  simp only [PartialProduct.addPiece, PartialProduct.addRow,
    MarkedSlicedDiagram.pieceKind_row hid]
  have hu : (Piece.below (e, c, u)).getD (c - 1) false = u :=
    MarkedSlicedDiagram.getD_below (e, c, u)
  have hi := MarkedSlicedDiagram.pieceIndex_row hid hc u
  generalize pieceIndex (Piece.row (e, c, u)) = i at hi ⊢
  subst hi
  generalize (Piece.below (e, i, u)).getD (i - 1) false = v at hu ⊢
  subst hu
  have hle : ∀ b, m.length ≤ b → upwardPoints m ⊆ Icc 1 b := fun b hb =>
    (upwardPoints_subset m).trans (Icc_subset_Icc le_rfl hb)
  cases e <;> simp only [Elementary.ends, ne_eq, not_true] at hid hcl hlen
  case crossPos =>
    obtain ⟨h₁, h₂, h₃⟩ := positiveCrossing_box hc (by omega) positiveCrossing_isDABimodule hX hAA
    exact ⟨⟨hdef, h₁, h₂, hk,
        (image_swap_of_nextLine rfl hx).trans_subset (hle _ (by dsimp only; omega)), _,
        h₃.isAdapted_pairs fun _ => hk⟩,
      by dsimp only; omega, image_swap_of_nextLine rfl hx, by dsimp only; omega, h₂, h₃⟩
  case crossNeg =>
    obtain ⟨h₁, h₂, h₃⟩ := negativeCrossing_box hc (by omega) negativeCrossing_isDABimodule hX hAA
    exact ⟨⟨hdef, h₁, h₂, hk,
        (image_swap_of_nextLine rfl hx).trans_subset (hle _ (by dsimp only; omega)), _,
        h₃.isAdapted_pairs fun _ => hk⟩,
      by dsimp only; omega, image_swap_of_nextLine rfl hx, by dsimp only; omega, h₂, h₃⟩
  case max =>
    obtain ⟨h₁, h₂, h₃⟩ := maximum_box (upwardPoints_subset l) hc (by omega) v hX hAA
    have hk : 2 * (k + 1) = l.length + 2 := by omega
    exact ⟨⟨hdef, h₁, h₂, hk,
        (maximumPoints_of_nextLine hx).trans_subset (hle _ (by dsimp only; omega)), _,
        h₃.isAdapted_pairs fun _ => hk⟩,
      by dsimp only; omega, maximumPoints_of_nextLine hx, by dsimp only; omega, h₂, h₃⟩
  case min =>
    obtain ⟨hm, hone⟩ := minimumPoints_of_nextLine hx
    obtain ⟨h₁, h₂, h₃⟩ := minimum_box (fun _ _ _ _ => positiveCrossing_isDABimodule)
      (upwardPoints_subset l) hc (by omega) hone hX hAA (hne rfl)
    have hk : 2 * (k - 1) = l.length - 2 := by omega
    exact ⟨⟨hdef, h₁, h₂, hk, hm.trans_subset (hle _ (by dsimp only; omega)), _,
        h₃.isAdapted_pairs fun _ => hk⟩,
      by dsimp only; omega, hm, by dsimp only; omega, h₂, h₃⟩

/-- A word without closed circles keeps the assembly. -/
theorem WordAssembled.foldl : ∀ {w : List Piece} {l : List Bool} {A : PartialProduct}
    {f : ℕ → ℕ}, WordAssembled l A f → lineAfter w l = some m → IsCircleFree f w →
      WordAssembled m (w.foldl PartialProduct.addPiece A) (pairingBelow w f)
  | [], _, _, _, h, hw, _ => by obtain rfl := Option.some.inj hw; exact h
  | x :: w, _, _, _, h, hw, hc => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hw
    obtain ⟨n, hn, hw⟩ := hw
    exact (h.addPiece hn hc.1).foldl hw hc.2

/-- A grading by pairs only sees the pairing on the points of the line. -/
theorem isGradedBy_congr {n k : ℕ} {S : Finset ℕ} {X : DAOperations n k S 0 0 ∅} {g : ℕ → ℕ}
    (hfg : ∀ t ∈ Icc 1 n, f t = g t) (h : X.IsGradedBy (Sum.map f id)) :
    X.IsGradedBy (Sum.map g id) := by
  have key : ∀ p ∈ boundaryPoints n 0, Sum.map f id p = Sum.map g id p := by
    rintro (t | t) hp
    · exact congrArg Sum.inl (hfg t (inl_mem_disjSum.1 hp))
    · rfl
  obtain ⟨hm, hM, gr, h₁, h₂, h₃⟩ := h
  refine ⟨fun p hp => ?_, hM, gr, fun x p hp => key p hp ▸ h₁ x p hp, h₂,
    fun x as y b hb p hp => key p hp ▸ h₃ x as y b hb p hp⟩
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hm p hp
  rw [← key p hp, ← key _ g₁]
  exact ⟨g₁, g₂, g₃, g₄⟩

/-- Equivalence of type D structures only sees the pairing on the points of the line. -/
theorem DAOperations.IsEquivalentD.congr_pairing {n k : ℕ} {S : Finset ℕ}
    {X Y : DAOperations n k S 0 0 ∅} {f g : ℕ → ℕ} (h : DAOperations.IsEquivalentD f X Y)
    (hfg : ∀ t ∈ Icc 1 n, f t = g t) : DAOperations.IsEquivalentD g X Y := by
  induction h with
  | rel P Q h =>
    exact Relation.EqvGen.rel _ _
      (h.imp_left fun ⟨F, H, h₁, h₂⟩ => ⟨F, H, h₁, isGradedBy_congr hfg h₂⟩)
  | refl P => exact Relation.EqvGen.refl _
  | symm P Q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans P Q R _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- Equivalence only sees the pairing on the points of the line. -/
theorem PartialProduct.EquivalentAlong.congr {g : ℕ → ℕ}
    (h : PartialProduct.EquivalentAlong f A B) (hfg : ∀ t ∈ Icc 1 A.points, f t = g t) :
    PartialProduct.EquivalentAlong g A B := by
  cases h with
  | mk X Y cX cY dX dY h => exact .mk X Y cX cY dX dY (h.congr_pairing hfg)

/-- Equivalence to a structure only sees the pairing on the points of the line. -/
theorem PartialProduct.EquivalentTo.congr {g : ℕ → ℕ} {n k : ℕ} {S : Finset ℕ}
    {Y : DAOperations n k S 0 0 ∅} (h : PartialProduct.EquivalentTo f A Y)
    (hfg : ∀ t ∈ Icc 1 n, f t = g t) : PartialProduct.EquivalentTo g A Y := by
  cases h with
  | mk X Y cX dX h => exact .mk X Y cX dX (h.congr_pairing hfg)

/-- One more piece below equivalent products gives equivalent products. -/
theorem PartialProduct.EquivalentAlong.addPiece (h : PartialProduct.EquivalentAlong f A B)
    (hA : WordAssembled l A f) {x : Piece} (hx : x.nextLine l = some m)
    (hne : x.1 = .min → f x.2.1 ≠ x.2.1 + 1) :
    PartialProduct.EquivalentAlong (x.pairingBelow f) (A.addPiece x) (B.addPiece x) := by
  cases h with
  | @mk n k S X Y cX cY dX dY h =>
    obtain ⟨-, hn, hS, -, -, -⟩ := hA
    dsimp only at hn hS
    subst hn hS
    obtain ⟨hid, hc, hcl, hlen, -, -⟩ := Piece.nextLine_spec hx
    obtain ⟨e, c, u⟩ := x
    dsimp only at hid hc hne
    simp only [PartialProduct.addPiece, PartialProduct.addRow,
      MarkedSlicedDiagram.pieceKind_row hid]
    have hu : (Piece.below (e, c, u)).getD (c - 1) false = u :=
      MarkedSlicedDiagram.getD_below (e, c, u)
    have hi := MarkedSlicedDiagram.pieceIndex_row hid hc u
    generalize pieceIndex (Piece.row (e, c, u)) = i at hi ⊢
    subst hi
    generalize (Piece.below (e, i, u)).getD (i - 1) false = v at hu ⊢
    subst hu
    cases e <;> simp only [Elementary.ends, ne_eq, not_true] at hid hcl hlen
    case crossPos =>
      exact .mk _ _ _ _ _ _ (h.box_inner positiveCrossing_isDABimodule fun T hT hTA =>
        (positiveCrossing_box hc (by omega) positiveCrossing_isDABimodule hT hTA).2)
    case crossNeg =>
      exact .mk _ _ _ _ _ _ (h.box_inner negativeCrossing_isDABimodule fun T hT hTA =>
        (negativeCrossing_box hc (by omega) negativeCrossing_isDABimodule hT hTA).2)
    case max =>
        exact .mk _ _ _ _ _ _ (h.box_inner
        (maximum_isDABimodule (upwardPoints_subset l) hc (by omega))
        fun T hT hTA => (maximum_box (upwardPoints_subset l) hc (by omega) v hT hTA).2)
    case min =>
      obtain ⟨-, hone⟩ := minimumPoints_of_nextLine hx
      exact .mk _ _ _ _ _ _ (h.box_inner (minimum_isDABimodule
        (fun _ _ _ _ => positiveCrossing_isDABimodule) hc (by omega) (upwardPoints_subset l) hone)
        fun T hT hTA => (minimum_box (fun _ _ _ _ => positiveCrossing_isDABimodule)
          (upwardPoints_subset l) hc (by omega) hone hT hTA (hne rfl)).2)

/-- A word without closed circles below equivalent products gives equivalent products. -/
theorem PartialProduct.EquivalentAlong.foldl : ∀ {w : List Piece} {l : List Bool}
    {A B : PartialProduct} {f : ℕ → ℕ}, PartialProduct.EquivalentAlong f A B →
      WordAssembled l A f → lineAfter w l = some m → IsCircleFree f w →
        PartialProduct.EquivalentAlong (pairingBelow w f) (w.foldl PartialProduct.addPiece A)
          (w.foldl PartialProduct.addPiece B)
  | [], _, _, _, _, h, _, _, _ => h
  | x :: w, _, _, _, _, h, hA, hw, hc => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hw
    obtain ⟨n, hn, hw⟩ := hw
    exact (h.addPiece hA hn hc.1).foldl (hA.addPiece hn hc.1) hw hc.2

end BorderedKnot
