import Canon.Lemmas.BMW.TangleHom
import Canon.Lemmas.BMW.TangleMoves
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Closing the last two strands in the Kauffman tangle algebra

A tangle on `m + 2` strands between a maximum at the last two top points and a minimum at the
last two bottom points is a tangle on `m` strands.  This closure is linear on the Kauffman
tangle algebra and commutes with the tangles of the first `m` strands.

## Main definitions

* `KauffmanTangleAlgebra.closeLast`: the closure.

## Main results

* `KauffmanTangleAlgebra.closeLast_mk`: the closure of the class of a diagram.
-/

open Diagram Diagram.Sliced

namespace KauffmanTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n m : ℕ}

/-- The product of the classes of two diagrams is the class of the stacked diagram. -/
theorem mk_mul_mk {w w' : List (List Elementary)} (h : IsSliced w n n) (h' : IsSliced w' n n) :
    mk lam δ z (StripTangle.mk w h) * mk lam δ z (StripTangle.mk w' h') =
      mk lam δ z (StripTangle.mk (w ++ w') (isSliced_stack h h')) :=
  (map_mul _ _ _).symm

/-- The class of the empty diagram is `1`. -/
theorem mk_nil (h : IsSliced [] n n) : mk lam δ z (StripTangle.mk [] h) = 1 :=
  map_one (mk lam δ z)

/-- The row of the maximum at the last two of `m + 2` points. -/
abbrev capRow (m : ℕ) : List Elementary := pad m 0 [.max]

/-- The row of the minimum at the last two of `m + 2` points. -/
abbrev cupRow (m : ℕ) : List Elementary := pad m 0 [.min]

/-- The row with the cap at the last two points goes from `m + 2` points to `m`. -/
theorem isSliced_capRow (m : ℕ) : IsSliced [capRow m] (m + 2) m :=
  isSliced_row (by simp [capRow, pad, simpleEnds, Elementary.ends])
    (by simp [capRow, pad, simpleEnds, Elementary.ends])

/-- The row with the cup at the last two points goes from `m` points to `m + 2`. -/
theorem isSliced_cupRow (m : ℕ) : IsSliced [cupRow m] m (m + 2) :=
  isSliced_row (by simp [cupRow, pad, simpleEnds, Elementary.ends])
    (by simp [cupRow, pad, simpleEnds, Elementary.ends])

/-- The closed word. -/
abbrev closeWord (m : ℕ) (w : List (List Elementary)) : List (List Elementary) :=
  [capRow m] ++ w ++ [cupRow m]

/-- The closure of a diagram on `m + 2` strands is a diagram on `m` strands. -/
theorem isSliced_closeWord {w : List (List Elementary)} (h : IsSliced w (m + 2) (m + 2)) :
    IsSliced (closeWord m w) m m :=
  isSliced_stack (isSliced_stack (isSliced_capRow m) h) (isSliced_cupRow m)

/-- The closure of a tangle. -/
noncomputable def closeTangle (m : ℕ) :
    StripTangle (m + 2) → KauffmanTangleAlgebra R lam δ z m :=
  Quotient.lift (fun a => mk lam δ z (StripTangle.mk _ (isSliced_closeWord a.2))) fun a b hab =>
    mk_congr ((((show RegularEq _ _ a.1 b.1 from ⟨a.2, b.2,
        hab⟩).prepend (isSliced_capRow m)).append
      (isSliced_cupRow m)).sameTangle) _ _

/-- The closure on formal sums of tangles. -/
noncomputable def closeSum (m : ℕ) :
    MonoidAlgebra R (StripTangle (m + 2)) →ₗ[R] KauffmanTangleAlgebra R lam δ z m :=
  (MonoidAlgebra.basis (StripTangle (m + 2)) R).constr R (closeTangle lam δ z m)

/-- On a tangle the linear closure is the closure of that tangle. -/
theorem closeSum_of (T : StripTangle (m + 2)) :
    closeSum lam δ z m (MonoidAlgebra.of R _ T) = closeTangle lam δ z m T := by
  rw [closeSum, show MonoidAlgebra.of R _ T =
    MonoidAlgebra.basis (StripTangle (m + 2)) R T by simp, Module.Basis.constr_basis]

/-- The linear closure of a diagram is the class of the closed diagram. -/
theorem closeSum_diagram {w : List (List Elementary)} (h : IsSliced w (m + 2) (m + 2)) :
    closeSum lam δ z m (diagram R h) = mk lam δ z (StripTangle.mk _ (isSliced_closeWord h)) :=
  closeSum_of lam δ z _

/-- The closures of two sums related by a local relation between fixed rows are equal. -/
theorem closeSum_rel_diagram {a b : List (List Elementary)} (ha : IsSliced a (m + 2) (m + 2))
    (hb : IsSliced b (m + 2) (m + 2)) {x y : MonoidAlgebra R (StripTangle (m + 2))}
    (h : Rel R lam δ z (m + 2) x y) :
    closeSum lam δ z m (diagram R ha * x * diagram R hb) =
      closeSum lam δ z m (diagram R ha * y * diagram R hb) := by
  obtain ⟨u, v, l, r, h⟩ := h
  let c := fun w => closeWord m (a ++ w ++ b)
  have hc : ∀ {w}, IsSliced w (m + 2) (m + 2) → IsSliced (c w) m m := fun hw =>
    isSliced_closeWord (isSliced_stack (isSliced_stack ha hw) hb)
  have hs : ∀ L, c (inContext u v l r L) =
      inContext ([capRow m] ++ a ++ u) (v ++ b ++ [cupRow m]) l r L := fun L => by
    simp [c, inContext, closeWord, List.append_assoc]
  have hd : ∀ {w} (hw : IsSliced w (m + 2) (m + 2)),
      closeSum lam δ z m (diagram R ha * diagram R hw * diagram R hb) =
        mk lam δ z (StripTangle.mk (c w) (hc hw)) := fun hw => by
    rw [show diagram R ha * diagram R hw * diagram R hb =
      diagram R (isSliced_stack (isSliced_stack ha hw) hb) from by
        simp only [diagram, ← map_mul]; rfl]
    exact closeSum_diagram lam δ z _
  rcases h with ⟨hp, hm, hE, hI, rfl, rfl⟩ | ⟨hk', hc', rfl, rfl⟩ | ⟨hk', hc', rfl, rfl⟩ |
    ⟨ho, hv, rfl, rfl⟩
  · simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_smul, hd]
    exact mk_skein _ _ _ _ (hs _) (hs _) (hs _) (hs _) _ _ _ _
  · simp only [mul_smul_comm, smul_mul_assoc, map_smul, hd]
    exact mk_curl_pos _ _ _ _ (hs _) (hs _) _ _
  · simp only [mul_smul_comm, smul_mul_assoc, map_smul, hd]
    exact mk_curl_neg _ _ _ _ (hs _) (hs _) _ _
  · simp only [mul_smul_comm, smul_mul_assoc, map_smul, hd]
    exact mk_loop _ _ _ _ (hs _) (hs _) _ _

/-- The closure kills the relations, multiplied on both sides. -/
theorem closeSum_rel {x y : MonoidAlgebra R (StripTangle (m + 2))}
    (h : RingQuot.Rel (Rel R lam δ z (m + 2)) x y) (a b : MonoidAlgebra R (StripTangle (m + 2))) :
    closeSum lam δ z m (a * x * b) = closeSum lam δ z m (a * y * b) := by
  induction h generalizing a b with
  | of h =>
    induction a using MonoidAlgebra.induction_on with
    | of A =>
      induction b using MonoidAlgebra.induction_on with
      | of B =>
        induction A using Quotient.inductionOn with
        | _ A =>
          induction B using Quotient.inductionOn with
          | _ B => exact closeSum_rel_diagram lam δ z A.2 B.2 h
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | smul c p hp => simp only [mul_smul_comm, map_smul, hp]
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
    | smul c p hp => simp only [smul_mul_assoc, map_smul, hp]
  | add_left _ ih => simp only [mul_add, add_mul, map_add, ih]
  | mul_left _ ih => simpa only [mul_assoc] using ih a (_ * b)
  | mul_right _ ih => simpa only [mul_assoc] using ih (a * _) b

/-- The homomorphism from the formal sums of tangles. -/
noncomputable def proj (n : ℕ) :
    MonoidAlgebra R (StripTangle n) →ₐ[R] KauffmanTangleAlgebra R lam δ z n :=
  RingQuot.mkAlgHom R (Rel R lam δ z n)

/-- Every class in the Kauffman tangle algebra comes from a combination of tangles. -/
theorem proj_surjective (n : ℕ) : Function.Surjective (proj lam δ z n) :=
  RingQuot.mkAlgHom_surjective R _

/-- The closure depends only on the class in the Kauffman tangle algebra. -/
theorem closeSum_eq_of_proj_eq {x y : MonoidAlgebra R (StripTangle (m + 2))}
    (h : proj lam δ z (m + 2) x = proj lam δ z (m + 2) y) :
    closeSum lam δ z m x = closeSum lam δ z m y := by
  simp only [proj, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def] at h
  have h' := Quot.eqvGen_exact (congrArg RingQuot.toQuot h)
  suffices H : ∀ p q, Relation.EqvGen (RingQuot.Rel (Rel R lam δ z (m + 2))) p q →
      closeSum lam δ z m (1 * p * 1) = closeSum lam δ z m (1 * q * 1) by
    simpa using H _ _ h'
  intro p q hpq
  induction hpq with
  | rel p q h => exact closeSum_rel lam δ z h 1 1
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q s _ _ i j => exact i.trans j

/-- The closure of the last two strands: the tangle between a maximum on top and a minimum
below. -/
noncomputable def closeLast (m : ℕ) :
    KauffmanTangleAlgebra R lam δ z (m + 2) →ₗ[R] KauffmanTangleAlgebra R lam δ z m where
  toFun x := closeSum lam δ z m (Function.surjInv (proj_surjective lam δ z (m + 2)) x)
  map_add' x y := by
    rw [← map_add]
    apply closeSum_eq_of_proj_eq
    simp [map_add, Function.surjInv_eq (proj_surjective lam δ z (m + 2))]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    apply closeSum_eq_of_proj_eq
    simp [map_smul, Function.surjInv_eq (proj_surjective lam δ z (m + 2))]

/-- The closure of the class of a diagram is the class of the closed diagram. -/
theorem closeLast_mk {w : List (List Elementary)} (h : IsSliced w (m + 2) (m + 2)) :
    closeLast lam δ z m (mk lam δ z (StripTangle.mk w h)) =
      mk lam δ z (StripTangle.mk _ (isSliced_closeWord h)) :=
  (closeSum_eq_of_proj_eq lam δ z
    (Function.surjInv_eq (proj_surjective lam δ z (m + 2)) _)).trans (closeSum_diagram lam δ z h)

end KauffmanTangleAlgebra
