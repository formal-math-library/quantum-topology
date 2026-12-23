import Canon.Bridge.Proofs.SpinModular.InvertibleLine
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking

/-!
# The sums over the crossings of a closed line

An asymmetric function of the labels at the crossings, read with the strand coming from the left
first at a positive crossing and last at a negative one, has on a closed word the same sum as its
transpose. So it is half a symmetric crossing sum, which the linking matrix computes.

## Main definitions

* `Canon.SpinModular.orientedSum`: the sum of an asymmetric function over the crossings.

## Main results

* `Canon.SpinModular.orientedSum_transpose`
* `Canon.SpinModular.orientedSum_ofFn_eq_crossingLabelSum`
* `Canon.SpinModular.two_mul_orientedSum_eq_linkingMatrix`
-/

noncomputable section

namespace Canon.SpinModular

open SlicedTangle (swapAt)
open BraidLine (top)
open BraidWord BraidGroup

universe w

variable {α : Type w} {n : ℕ}

/-- An asymmetric function at the crossing at a place of a line. -/
def orientedLetter (G : α → α → ℤ) : List α → ℕ → Bool → ℤ
  | _ :: L, i + 1, o => orientedLetter G L i o
  | a :: b :: _, 0, o => if o then G a b else -G b a
  | [], _, _ => 0
  | [_], 0, _ => 0

/-- The sum of an asymmetric function over the crossings of a word. -/
def orientedSum (G : α → α → ℤ) : List α → List (ℕ × Bool) → ℤ
  | _, [] => 0
  | L, x :: v => orientedLetter G L x.1 x.2 + orientedSum G (swapAt L x.1) v

/-- The excess of a function over its transpose on the ordered pairs of places of a line. -/
def pairExcess (G : α → α → ℤ) : List α → ℤ
  | [] => 0
  | a :: L => (L.map fun x => G a x - G x a).sum + pairExcess G L

theorem sum_map_swapAt (φ : α → ℤ) : ∀ (L : List α) (i : ℕ),
    ((swapAt L i).map φ).sum = (L.map φ).sum
  | [], i => by cases i <;> rfl
  | [_], 0 => rfl
  | a :: b :: L, 0 => by
    show φ b + (φ a + (L.map φ).sum) = φ a + (φ b + (L.map φ).sum)
    ring
  | a :: L, i + 1 => congrArg (φ a + ·) (sum_map_swapAt φ L i)

theorem pairExcess_swapAt (G : α → α → ℤ) : ∀ (L : List α) (i : ℕ) (o : Bool),
    pairExcess G L - pairExcess G (swapAt L i) =
      2 * (orientedLetter G L i o - orientedLetter (fun a b => G b a) L i o)
  | [], i, o => by cases i <;> simp [orientedLetter, swapAt]
  | [_], 0, o => by simp [orientedLetter, swapAt]
  | a :: b :: L, 0, o => by
    show ((G a b - G b a) + (L.map fun x => G a x - G x a).sum) +
        ((L.map fun x => G b x - G x b).sum + pairExcess G L) -
      (((G b a - G a b) + (L.map fun x => G b x - G x b).sum) +
        ((L.map fun x => G a x - G x a).sum + pairExcess G L)) = _
    cases o <;> simp [orientedLetter] <;> ring
  | a :: L, i + 1, o => by
    show (L.map fun x => G a x - G x a).sum + pairExcess G L -
      (((swapAt L i).map fun x => G a x - G x a).sum + pairExcess G (swapAt L i)) =
      2 * (orientedLetter G L i o - orientedLetter (fun a b => G b a) L i o)
    rw [sum_map_swapAt]
    linear_combination pairExcess_swapAt G L i o

theorem pairExcess_top (G : α → α → ℤ) : ∀ (L : List α) (v : List (ℕ × Bool)),
    pairExcess G L - pairExcess G (top L v) =
      2 * (orientedSum G L v - orientedSum (fun a b => G b a) L v)
  | L, [] => by simp [orientedSum, top]
  | L, x :: v => by
    rw [orientedSum, orientedSum, top]
    linear_combination pairExcess_swapAt G L x.1 x.2 + pairExcess_top G (swapAt L x.1) v

/-- **On a closed word an asymmetric sum is that of the transpose.** -/
theorem orientedSum_transpose (G : α → α → ℤ) {L : List α} {v : List (ℕ × Bool)}
    (h : top L v = L) : orientedSum G L v = orientedSum (fun a b => G b a) L v := by
  have := pairExcess_top G L v
  rw [h, sub_self] at this
  omega

theorem orientedLetter_add (G H : α → α → ℤ) : ∀ (L : List α) (i : ℕ) (o : Bool),
    orientedLetter (fun a b => G a b + H a b) L i o =
      orientedLetter G L i o + orientedLetter H L i o
  | [], i, o => by cases i <;> simp [orientedLetter]
  | [_], 0, o => by simp [orientedLetter]
  | a :: b :: L, 0, o => by cases o <;> simp [orientedLetter, add_comm]
  | _ :: L, i + 1, o => orientedLetter_add G H L i o

theorem orientedSum_add (G H : α → α → ℤ) : ∀ (L : List α) (v : List (ℕ × Bool)),
    orientedSum (fun a b => G a b + H a b) L v = orientedSum G L v + orientedSum H L v
  | _, [] => rfl
  | L, x :: v => by
    rw [orientedSum, orientedSum, orientedSum, orientedLetter_add, orientedSum_add G H _ v]
    ring

theorem orientedLetter_of_getElem? (G : α → α → ℤ) : ∀ (L : List α) (i : ℕ) (o : Bool) (a b : α),
    L[i]? = some a → L[i + 1]? = some b →
      orientedLetter G L i o = if o then G a b else -G b a
  | [], i, o, a, b, h, _ => by simp at h
  | [_], 0, o, a, b, _, h => by simp at h
  | x :: y :: L, 0, o, a, b, h, h' => by
    obtain rfl : x = a := by simpa using h
    obtain rfl : y = b := by simpa using h'
    rfl
  | x :: L, i + 1, o, a, b, h, h' =>
    orientedLetter_of_getElem? G L i o a b (by simpa using h) (by simpa using h')

/-- The sum over a word read from the other side is the crossing sum. -/
theorem orientedSum_ofFn_eq_crossingLabelSum {G : α → α → ℤ} (hG : ∀ x y, G x y = G y x) :
    ∀ (w : BraidWord (n + 1)) (f : Fin (n + 1) → α),
      orientedSum G (List.ofFn (f ∘ Fin.rev))
          (CableFormula.natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))) =
        crossingLabelSum G w f
  | [], f => rfl
  | (e, b) :: w, f => by
    have ih := orientedSum_ofFn_eq_crossingLabelSum hG w (labelBelow (e, b) f)
    have hrev : coloursAbove (f ∘ Fin.rev) (Fin.rev e) = labelBelow (e, b) f ∘ Fin.rev := by
      funext q
      rw [← Fin.rev_rev q, coloursAbove_rev]
      simp [labelBelow]
    show orientedLetter G _ (Fin.rev e : ℕ) b + orientedSum G (swapAt _ (Fin.rev e : ℕ)) _ = _
    rw [BraidLine.swapAt_ofFn, hrev, crossingLabelSum]
    refine congrArg₂ (· + ·) ?_ ih
    have := e.isLt
    rw [orientedLetter_of_getElem? G _ _ _ (f (right e)) (f (left e))
      (by rw [List.getElem?_ofFn, dif_pos (by simp [Fin.val_rev])]
          refine congrArg some (congrArg f (Fin.ext ?_))
          simp [Fin.val_rev, right]; omega)
      (by rw [List.getElem?_ofFn, dif_pos (by simp [Fin.val_rev]; omega)]
          refine congrArg some (congrArg f (Fin.ext ?_))
          simp [Fin.val_rev, left]; omega)]
    cases b <;> simp [hG]

variable {F : SpatialFramedLink} {f : Fin (n + 1) → Fin F.numComponents} {w : BraidWord (n + 1)}

/-- **An oriented crossing sum on a labelled closure.** -/
theorem two_mul_orientedSum_eq_linkingMatrix (h : IsLabelledClosure (ofWord w) F f)
    (G : Fin F.numComponents → Fin F.numComponents → ℤ)
    {L : List (Fin F.numComponents)} {v : List (ℕ × Bool)} (hL : L = List.ofFn (f ∘ Fin.rev))
    (hv : v = CableFormula.natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)))
    (htop : top L v = L) :
    2 * orientedSum G L v = ∑ j, ∑ l, F.linkingMatrix j l * (G j l + G l j) := by
  rw [two_mul]
  conv_lhs => arg 2; rw [orientedSum_transpose G htop]
  subst hL hv
  rw [← orientedSum_add, orientedSum_ofFn_eq_crossingLabelSum fun x y => add_comm _ _]
  have := h.crossingLabelSum_eq (G := fun x y => G x y + G y x) (fun x y => add_comm _ _)
    _root_.id
  simpa [smul_eq_mul] using this

end Canon.SpinModular

end
