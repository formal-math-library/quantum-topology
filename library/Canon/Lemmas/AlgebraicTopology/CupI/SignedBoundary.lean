import Canon.Lemmas.AlgebraicTopology.CupI.Diagonal
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The signed boundary formula for the Steenrod diagonals

`AlgebraicTopology.CupI.signedSum k F s` is the signed sum of a function `F` of two faces, with
values in a commutative ring, over the pairs of faces cut out of the vertex set `s` by `k` cut
vertices, the sign of a pair being `(-1) ^ cupISignExponent s J`.

* `signedSum_succ_insert`: the recursion on the least vertex;
* `signedSum_boundary`: with `∂` the alternating boundary on pairs of faces and `T` their graded
  exchange, `Dₖ₊₁ ∂ - ∂ Dₖ₊₁ = (-1)^|s| (1 + (-1)ᵏ T) Dₖ` on the vertex set `s`.

The sign attached to a new least vertex `a` is forced by this formula.
-/

namespace AlgebraicTopology

namespace CupI

open Finset

variable {α : Type*} [LinearOrder α]

/-- A least vertex that is not a cut vertex does not change the exponent. -/
theorem cupISignExponent_insert_of_notMem {a : α} {s J : Finset α} (ha : ∀ x ∈ s, a < x)
    (hJ : J ⊆ s) : cupISignExponent (insert a s) J = cupISignExponent s J := by
  refine sum_congr rfl fun j hj => ?_
  have hja : ¬ j < a := (ha j (hJ hj)).not_gt
  rw [filter_insert, if_neg hja]

/-- A least cut vertex `a` adds `r (l + 1)` to the exponent, `l` and `r` being the numbers of
elements of the two faces cut out of the vertices after it. -/
theorem cupISignExponent_insert_insert {a : α} {s J : Finset α} (ha : ∀ x ∈ s, a < x)
    (hJ : J ⊆ s) :
    cupISignExponent (insert a s) (insert a J) =
      (cupIBack s J).card * ((cupIFront s J).card + 1) + cupISignExponent s J := by
  have haJ : a ∉ J := fun h => lt_irrefl a (ha a (hJ h))
  unfold cupISignExponent
  rw [sum_insert haJ, filter_insert, filter_insert, if_neg (lt_irrefl a),
    if_neg (lt_irrefl a), filter_true_of_mem ha, filter_true_of_mem fun x hx => ha x (hJ hx)]
  refine (add_right_inj _).2 (sum_congr rfl fun j hj => ?_)
  have hja : ¬ j < a := (ha j (hJ hj)).not_gt
  rw [filter_insert, if_neg hja, filter_insert, if_neg hja]

/-- A strictly increasing map keeps the exponent. -/
theorem cupISignExponent_map {β : Type*} [LinearOrder β] (e : α ↪o β) (s J : Finset α) :
    cupISignExponent (s.map e.toEmbedding) (J.map e.toEmbedding) = cupISignExponent s J := by
  unfold cupISignExponent
  rw [sum_map]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ t : Finset α, (t.map e.toEmbedding).filter (e.toEmbedding j < ·) =
      (t.filter (j < ·)).map e.toEmbedding := by
    intro t
    rw [filter_map]
    congr 1
    ext y
    simp
  rw [h s, h J, cupIBack_map, cupIFront_map, card_map, card_map]

variable {A : Type*} [CommRing A]

/-- The sum of `± F (cupIFront s J) (cupIBack s J)` over the sets `J` of `k` cut vertices in
`s`, with the signs of Steenrod's cup-`i` products. -/
def signedSum (k : ℕ) (F : Finset α → Finset α → A) (s : Finset α) : A :=
  ∑ J ∈ s.powersetCard k, (-1 : A) ^ cupISignExponent s J * F (cupIFront s J) (cupIBack s J)

/-- With no cut vertex the only pair is `(s, ∅)`, with sign `+1`. -/
theorem signedSum_zero (F : Finset α → Finset α → A) (s : Finset α) :
    signedSum 0 F s = F s ∅ := by
  simp [signedSum, cupISignExponent, cupIFront_empty, cupIBack_empty]

/-- The empty simplex has no non-empty set of cut vertices. -/
theorem signedSum_succ_empty (k : ℕ) (F : Finset α → Finset α → A) :
    signedSum (k + 1) F (∅ : Finset α) = 0 := by
  unfold signedSum
  rw [powersetCard_eq_empty.2 (by simp), sum_empty]

/-- The signed sum depends only on the values of `F` on the pairs of subsets of `s` that
together have `|s| + k` elements. -/
theorem signedSum_congr {k : ℕ} {F G : Finset α → Finset α → A} {s : Finset α}
    (h : ∀ L ⊆ s, ∀ R ⊆ s, L.card + R.card = s.card + k → F L R = G L R) :
    signedSum k F s = signedSum k G s := by
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJs, hk⟩ := mem_powersetCard.1 hJ
  rw [h _ (cupIFront_subset s J) _ (cupIBack_subset s J)
    (by rw [card_cupIFront_add_card_cupIBack hJs, hk])]

/-- The signed sum is additive. -/
theorem signedSum_add (k : ℕ) (F G : Finset α → Finset α → A) (s : Finset α) :
    signedSum k (fun L R => F L R + G L R) s = signedSum k F s + signedSum k G s := by
  simp only [signedSum, mul_add, sum_add_distrib]

/-- The signed sum is compatible with subtraction. -/
theorem signedSum_sub (k : ℕ) (F G : Finset α → Finset α → A) (s : Finset α) :
    signedSum k (fun L R => F L R - G L R) s = signedSum k F s - signedSum k G s := by
  simp only [signedSum, mul_sub, sum_sub_distrib]

/-- The signed sum commutes with multiplication by a constant. -/
theorem signedSum_mul (k : ℕ) (c : A) (F : Finset α → Finset α → A) (s : Finset α) :
    signedSum k (fun L R => c * F L R) s = c * signedSum k F s := by
  simp only [signedSum, mul_sum, mul_left_comm c]

/-- Naturality under strictly increasing maps. -/
theorem signedSum_map {β : Type*} [LinearOrder β] (e : α ↪o β) (k : ℕ)
    (F : Finset β → Finset β → A) (s : Finset α) :
    signedSum k F (s.map e.toEmbedding) =
      signedSum k (fun L R => F (L.map e.toEmbedding) (R.map e.toEmbedding)) s := by
  unfold signedSum
  rw [powersetCard_map, sum_map]
  refine sum_congr rfl fun J _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, cupISignExponent_map,
    cupIFront_map, cupIBack_map]

/-- `F` with a vertex added to the first face. -/
def coneLeft (a : α) (F : Finset α → Finset α → A) (L R : Finset α) : A :=
  F (insert a L) R

/-- `F` with the two faces exchanged and a vertex added to both, with the sign of a new least
cut vertex. -/
def coneBoth (a : α) (F : Finset α → Finset α → A) (L R : Finset α) : A :=
  (-1) ^ (R.card * (L.card + 1)) * F (insert a R) (insert a L)

/-- `F` with the two faces exchanged, with the Koszul sign of their dimensions. -/
def swapFaces (F : Finset α → Finset α → A) (L R : Finset α) : A :=
  (-1) ^ ((L.card + 1) * (R.card + 1)) * F R L

/-- The boundary of a pair of faces: the alternating sum over the vertices of the first face,
and, with the sign of the dimension of the first face, over those of the second. -/
def signedFaceBoundary (F : Finset α → Finset α → A) (L R : Finset α) : A :=
  ∑ x ∈ L, (-1) ^ (L.filter (· < x)).card * F (L.erase x) R +
    (-1) ^ (L.card + 1) * ∑ x ∈ R, (-1) ^ (R.filter (· < x)).card * F L (R.erase x)

/-- **The recursion on the least vertex.** -/
theorem signedSum_succ_insert {a : α} {s : Finset α} (ha : ∀ x ∈ s, a < x) (k : ℕ)
    (F : Finset α → Finset α → A) :
    signedSum (k + 1) F (insert a s) =
      signedSum (k + 1) (coneLeft a F) s + signedSum k (coneBoth a F) s := by
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  unfold signedSum
  rw [powersetCard_succ_insert has, sum_union, sum_image]
  · congr 1
    · refine sum_congr rfl fun J hJ => ?_
      have hJs := (mem_powersetCard.1 hJ).1
      rw [cupIFront_insert_of_notMem ha hJs, cupIBack_insert_of_notMem ha hJs,
        cupISignExponent_insert_of_notMem ha hJs]
      rfl
    · refine sum_congr rfl fun J hJ => ?_
      have hJs := (mem_powersetCard.1 hJ).1
      rw [cupIFront_insert_insert ha hJs, cupIBack_insert_insert ha hJs,
        cupISignExponent_insert_insert ha hJs]
      unfold coneBoth
      ring
  · intro J hJ J' hJ' h
    have hJs := (mem_powersetCard.1 hJ).1
    have hJs' := (mem_powersetCard.1 hJ').1
    have e := congrArg (fun t => t.erase a) h
    simpa [erase_insert (fun h => has (hJs h)), erase_insert (fun h => has (hJs' h))] using e
  · rw [disjoint_left]
    intro J hJ hJ'
    obtain ⟨J', -, rfl⟩ := mem_image.1 hJ'
    exact has ((mem_powersetCard.1 hJ).1 (mem_insert_self a J'))

/-- Alternating sum over the vertices after a new least vertex. -/
theorem alternatingSum_erase_insert {a : α} {L : Finset α} (ha : ∀ x ∈ L, a < x)
    (g : Finset α → A) :
    ∑ x ∈ insert a L, (-1) ^ ((insert a L).filter (· < x)).card * g ((insert a L).erase x) =
      g L - ∑ x ∈ L, (-1) ^ (L.filter (· < x)).card * g (insert a (L.erase x)) := by
  have haL : a ∉ L := fun h => lt_irrefl a (ha a h)
  have h0 : (insert a L).filter (· < a) = ∅ :=
    filter_eq_empty_iff.2 fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · exact lt_irrefl _
      · exact (ha x hx).not_gt
  rw [sum_insert haL, h0, card_empty, pow_zero, one_mul, erase_insert haL, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [card_filter_lt_insert haL (ha x hx), erase_insert_of_ne (ha x hx).ne]
  ring

/-- The boundary and a new vertex in the first face. -/
theorem coneLeft_boundary {a : α} {L : Finset α} (ha : ∀ x ∈ L, a < x)
    (F : Finset α → Finset α → A) (R : Finset α) :
    coneLeft a (signedFaceBoundary F) L R = F L R - signedFaceBoundary (coneLeft a F) L R := by
  have haL : a ∉ L := fun h => lt_irrefl a (ha a h)
  unfold coneLeft signedFaceBoundary
  rw [alternatingSum_erase_insert ha fun M => F M R, card_insert_of_notMem haL]
  ring

/-- The boundary and a new vertex in both faces. -/
theorem coneBoth_boundary {a : α} {L R : Finset α} (haL : ∀ x ∈ L, a < x)
    (haR : ∀ x ∈ R, a < x) (F : Finset α → Finset α → A) :
    coneBoth a (signedFaceBoundary F) L R =
      (-1) ^ (R.card * (L.card + 1)) * F R (insert a L) +
        (-1) ^ (R.card * L.card) * F (insert a R) L -
        signedFaceBoundary (coneBoth a F) L R := by
  have h2 : ∀ x ∈ R, (-1 : A) ^ (R.filter (· < x)).card *
      coneBoth a F L (R.erase x) =
        (-1) ^ (R.card * (L.card + 1) + (L.card + 1)) *
          ((-1) ^ (R.filter (· < x)).card * F (insert a (R.erase x)) (insert a L)) := by
    intro x hx
    obtain ⟨r, hr⟩ : ∃ r, R.card = r + 1 := ⟨R.card - 1, by
      have := card_pos.2 ⟨x, hx⟩; omega⟩
    unfold coneBoth
    rw [card_erase_of_mem hx, hr, Nat.add_sub_cancel]
    have e : (-1 : A) ^ ((r + 1) * (L.card + 1) + (L.card + 1)) = (-1) ^ (r * (L.card + 1)) := by
      rw [show (r + 1) * (L.card + 1) + (L.card + 1) =
        r * (L.card + 1) + ((L.card + 1) + (L.card + 1)) by ring, pow_add,
        Even.neg_one_pow ⟨_, rfl⟩, mul_one]
    rw [e]
    ring
  have h1 : ∀ x ∈ L, (-1 : A) ^ (L.filter (· < x)).card *
      coneBoth a F (L.erase x) R =
        (-1) ^ (R.card * L.card) *
          ((-1) ^ (L.filter (· < x)).card * F (insert a R) (insert a (L.erase x))) := by
    intro x hx
    unfold coneBoth
    rw [card_erase_add_one hx]
    ring
  have haR' : a ∉ R := fun h => lt_irrefl a (haR a h)
  unfold signedFaceBoundary
  rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ← mul_sum]
  unfold coneBoth
  beta_reduce
  rw [alternatingSum_erase_insert haR fun M => F M (insert a L),
    alternatingSum_erase_insert haL fun M => F (insert a R) M, card_insert_of_notMem haR']
  have e1 : (-1 : A) ^ (R.card * (L.card + 1)) * (-1) ^ (R.card + 1 + 1) =
      (-1) ^ (R.card * L.card) := by
    rw [← pow_add, show R.card * (L.card + 1) + (R.card + 1 + 1) =
      R.card * L.card + ((R.card + 1) + (R.card + 1)) by ring, pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  have e2 : (-1 : A) ^ (L.card + 1) * (-1) ^ (R.card * (L.card + 1) + (L.card + 1)) =
      (-1) ^ (R.card * (L.card + 1)) := by
    rw [← pow_add, show L.card + 1 + (R.card * (L.card + 1) + (L.card + 1)) =
      R.card * (L.card + 1) + ((L.card + 1) + (L.card + 1)) by ring, pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  linear_combination
    (F (insert a R) L -
      ∑ x ∈ L, (-1) ^ (L.filter (· < x)).card * F (insert a R) (insert a (L.erase x))) * e1 +
    (∑ x ∈ R, (-1) ^ (R.filter (· < x)).card * F (insert a (R.erase x)) (insert a L)) * e2

/-- The exchange anticommutes with a new vertex in both faces. -/
theorem coneBoth_swapFaces {a : α} {L R : Finset α} (haL : a ∉ L) (haR : a ∉ R)
    (F : Finset α → Finset α → A) :
    coneBoth a (swapFaces F) L R = -swapFaces (coneBoth a F) L R := by
  unfold coneBoth swapFaces
  rw [card_insert_of_notMem haL, card_insert_of_notMem haR]
  have e : (-1 : A) ^ (R.card * (L.card + 1)) * (-1) ^ ((R.card + 1 + 1) * (L.card + 1 + 1)) =
      (-1) ^ R.card := by
    rw [← pow_add, show R.card * (L.card + 1) + (R.card + 1 + 1) * (L.card + 1 + 1) =
      R.card + ((R.card * L.card + R.card + L.card + 2) +
        (R.card * L.card + R.card + L.card + 2)) by ring, pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  have e' : (-1 : A) ^ ((L.card + 1) * (R.card + 1)) * (-1) ^ (L.card * (R.card + 1)) =
      (-1) ^ (R.card + 1) := by
    rw [← pow_add, show (L.card + 1) * (R.card + 1) + L.card * (R.card + 1) =
      R.card + 1 + ((L.card * (R.card + 1)) + (L.card * (R.card + 1))) by ring, pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  linear_combination F (insert a L) (insert a R) * e + F (insert a L) (insert a R) * e'

/-- The boundary formula with no cut vertex. -/
theorem signedSum_boundary_zero (F : Finset α → Finset α → A) (s : Finset α) :
    ∑ x ∈ s, (-1) ^ (s.filter (· < x)).card * signedSum 0 F (s.erase x) =
      signedSum 0 (signedFaceBoundary F) s := by
  simp only [signedSum_zero]
  unfold signedFaceBoundary
  rw [sum_empty, mul_zero, add_zero]

/-- **The signed boundary formula for the Steenrod diagonals**: on a vertex set `s`,
`∑ₓ ± Dₖ₊₁(s - x) = (Dₖ₊₁ ∂)(s) + (-1)^|s| (Dₖ(s) + (-1)ᵏ T Dₖ(s))`. -/
theorem signedSum_boundary (k : ℕ) (F : Finset α → Finset α → A) (s : Finset α) :
    ∑ x ∈ s, (-1) ^ (s.filter (· < x)).card * signedSum (k + 1) F (s.erase x) =
      signedSum (k + 1) (signedFaceBoundary F) s +
        (-1) ^ s.card * (signedSum k F s + (-1) ^ k * signedSum k (swapFaces F) s) := by
  induction s using Finset.induction_on_min generalizing k F with
  | empty =>
    rw [sum_empty, signedSum_succ_empty, zero_add]
    cases k with
    | zero =>
      rw [signedSum_zero, signedSum_zero]
      unfold swapFaces
      simp
    | succ k => simp [signedSum_succ_empty]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have lt_of : ∀ L ⊆ s, ∀ x ∈ L, a < x := fun L hL x hx => ha x (hL hx)
    have hnot : ∀ L ⊆ s, a ∉ L := fun L hL h => has (hL h)
    have h1 : signedSum (k + 1) (signedFaceBoundary F) (insert a s) =
        signedSum (k + 1) F s - signedSum (k + 1) (signedFaceBoundary (coneLeft a F)) s +
          (signedSum k (fun L R => (-1) ^ (R.card * (L.card + 1)) * F R (insert a L)) s +
            signedSum k (fun L R => (-1) ^ (R.card * L.card) * F (insert a R) L) s -
            signedSum k (signedFaceBoundary (coneBoth a F)) s) := by
      rw [signedSum_succ_insert ha, ← signedSum_sub, ← signedSum_add, ← signedSum_sub]
      congr 1
      · exact signedSum_congr fun L hL R _ _ => coneLeft_boundary (lt_of L hL) F R
      · exact signedSum_congr fun L hL R hR _ =>
          coneBoth_boundary (lt_of L hL) (lt_of R hR) F
    have h2 : ∑ x ∈ insert a s, (-1) ^ ((insert a s).filter (· < x)).card *
          signedSum (k + 1) F ((insert a s).erase x) =
        signedSum (k + 1) F s -
          (∑ x ∈ s, (-1) ^ (s.filter (· < x)).card * signedSum (k + 1) (coneLeft a F) (s.erase x) +
            ∑ x ∈ s, (-1) ^ (s.filter (· < x)).card * signedSum k (coneBoth a F) (s.erase x)) := by
      rw [alternatingSum_erase_insert ha (signedSum (k + 1) F), ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [signedSum_succ_insert (fun y hy => ha y (mem_of_mem_erase hy)), mul_add]
    have h3 : signedSum k (swapFaces (coneLeft a F)) s =
        (-1) ^ (s.card + k + 1) *
          signedSum k (fun L R => (-1) ^ (R.card * L.card) * F (insert a R) L) s := by
      rw [← signedSum_mul]
      refine signedSum_congr fun L _ R _ hLR => ?_
      unfold swapFaces coneLeft
      rw [← hLR, ← mul_assoc, ← pow_add]
      congr 2
      ring
    have hc : (insert a s).card = s.card + 1 := card_insert_of_notMem has
    have hsq : ∀ m : ℕ, (-1 : A) ^ m * (-1) ^ m = 1 := fun m => by
      rw [← pow_add]; exact Even.neg_one_pow ⟨m, rfl⟩
    rw [h1, h2, hc, ih k (coneLeft a F), h3]
    cases k with
    | zero =>
      rw [signedSum_boundary_zero, signedSum_zero (swapFaces F), signedSum_zero F,
        signedSum_zero (coneLeft a F),
        signedSum_zero (fun L R => (-1 : A) ^ (R.card * (L.card + 1)) * F R (insert a L)),
        signedSum_zero (fun L R => (-1 : A) ^ (R.card * L.card) * F (insert a R) L)]
      unfold swapFaces coneLeft
      simp only [hc, card_empty, Nat.zero_mul, pow_zero, one_mul, Nat.zero_add, mul_one]
      linear_combination
        (F ∅ (insert a s) + F (insert a (∅ : Finset α)) s) * hsq s.card
    | succ k =>
      have h4 : signedSum k (coneBoth a (swapFaces F)) s =
          -signedSum k (swapFaces (coneBoth a F)) s := by
        rw [← neg_one_mul (signedSum k _ s), ← signedSum_mul]
        refine signedSum_congr fun L hL R hR _ => ?_
        rw [coneBoth_swapFaces (hnot L hL) (hnot R hR), neg_one_mul]
      have h5 : signedSum (k + 1) (coneLeft a (swapFaces F)) s =
          (-1) ^ (s.card + (k + 1)) *
            signedSum (k + 1) (fun L R => (-1) ^ (R.card * (L.card + 1)) * F R (insert a L)) s := by
        rw [← signedSum_mul]
        refine signedSum_congr fun L hL R _ hLR => ?_
        unfold swapFaces coneLeft
        beta_reduce
        rw [← hLR, card_insert_of_notMem (hnot L hL), ← mul_assoc, ← pow_add,
          show (L.card + 1 + 1) * (R.card + 1) = R.card * L.card + L.card + 2 * R.card + 2 by ring,
          show L.card + R.card + R.card * (L.card + 1) = R.card * L.card + L.card + 2 * R.card
            by ring]
        simp [pow_add]
      rw [ih k (coneBoth a F), signedSum_succ_insert ha (F := F),
        signedSum_succ_insert ha (F := swapFaces F), h4, h5]
      linear_combination
        ((-1) ^ (k + 1) * (-1) ^ (k + 1) *
            (signedSum (k + 1) (fun L R => (-1) ^ (R.card * L.card) * F (insert a R) L) s +
              signedSum (k + 1)
                (fun L R => (-1) ^ (R.card * (L.card + 1)) * F R (insert a L)) s)) *
            hsq s.card +
          (signedSum (k + 1) (fun L R => (-1) ^ (R.card * L.card) * F (insert a R) L) s +
              signedSum (k + 1)
                (fun L R => (-1) ^ (R.card * (L.card + 1)) * F R (insert a L)) s) *
            hsq (k + 1)

end CupI

end AlgebraicTopology
