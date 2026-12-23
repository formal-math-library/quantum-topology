/-
Euler counts of unions of faces of a bordered code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic

/-!
# Euler counts

Four times the faces and crossings of a union of faces of a bordered code differ from twice its
ends by the turns of its boundary, the corners of its bigons and a term read off its corners at
the extra point.  For each run of labels that a counted polygon can have, this makes the turns
and bigon corners two when the union is a disc, and two modulo four in any case.

## Main definitions

* `BorderedFloer.CodeGluing.bigonCorners`, `turns`, `ends`: the three numbers.

## Main statements

* `BorderedFloer.CodeGluing.euler_bordered`: the count.
* `BorderedFloer.CodeGluing.even_card_ends`: the ends come in pairs.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P S : Finset (Fin m × ZMod 4)}

/-- The corners of `S` that lie on circuits of two corners. -/
def bigonCorners (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S : Finset (Fin m × ZMod 4)) :
    Finset (Fin m × ZMod 4) :=
  S.filter fun d => faceNext edge (faceNext edge d) = d

/-- The crossings other than the extra point at which the boundary of `S` turns. -/
def turns (p₀ : Fin m) (S : Finset (Fin m × ZMod 4)) : Finset (Fin m) :=
  Finset.univ.filter fun p => p ≠ p₀ ∧ cornerCount S p = 1

/-- The ends whose arc lies in the closure of `S`. -/
def ends (S : Finset (Fin m × ZMod 4)) : Finset (Fin m × ZMod 4) :=
  Finset.univ.filter fun d => d ∈ S ∨ (d.1, d.2 - 1) ∈ S

/-- What three or two opposite corners at one crossing add to the count. -/
def excess (T : Finset (ZMod 4)) : ℕ :=
  (if T.card = 3 then 1 else 0) + if T = {0, 2} ∨ T = {1, 3} then 2 else 0

/-- A sum over the corners of a union of faces, face by face. -/
theorem sum_corners_eq (hedge : ∀ d, edge (edge d) = d) (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (u : Fin m × ZMod 4 → ℕ) :
    ∑ d ∈ S, u d = ∑ Φ ∈ S.image (faceOf edge), ∑ d ∈ Φ, u d := by
  rw [← Finset.sum_fiberwise_of_maps_to fun d hd => Finset.mem_image_of_mem (faceOf edge) hd]
  refine Finset.sum_congr rfl fun Φ hΦ => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hΦ
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2 ▸ mem_faceOf_self hedge d,
    fun h => ⟨faceOf_subset hedge hS hc h, faceOf_eq_of_mem hedge h⟩⟩

/-- A corner is a bigon corner exactly when its circuit has at most two corners. -/
theorem faceNext_faceNext_eq_iff (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    faceNext edge (faceNext edge d) = d ↔
      (faceOf edge d).card = 1 ∨ (faceOf edge d).card = 2 := by
  rw [card_faceOf hedge, ← Nat.dvd_prime Nat.prime_two, ← isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

/-- The four cases of a face of a union of faces of a bordered code. -/
theorem IsLoopCode.face_cases (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    {d : Fin m × ZMod 4} (hd : d ∈ S) :
    ((faceOf edge d).card = 3 ∧ ((faceOf edge d).filter fun e => e.1 = p₀).card = 1) ∨
      ((faceOf edge d).filter fun e => e.1 = p₀).card = 0 ∧
        ((faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4) := by
  have := h.hasSmallFaces d (hS.2 d hd)
  split_ifs at this with hp
  · exact Or.inl this
  · refine Or.inr ⟨Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hep => hp ?_), this⟩
    exact Finset.mem_image.2 ⟨e, he, hep⟩

/-- In a face of `S` every corner is a bigon corner or none is. -/
theorem sum_bigon_eq (h : IsLoopCode p₀ edge low P) (d : Fin m × ZMod 4) :
    (∑ e ∈ faceOf edge d, if faceNext edge (faceNext edge e) = e then 1 else 0) =
      if (faceOf edge d).card = 1 ∨ (faceOf edge d).card = 2 then (faceOf edge d).card else 0 := by
  rw [Finset.sum_congr rfl fun e he => by
    rw [if_congr (faceNext_faceNext_eq_iff h.edge_edge e) rfl rfl,
      faceOf_eq_of_mem h.edge_edge he]]
  split_ifs <;> simp

/-- Four times the number of faces of a union of faces of a bordered code. -/
theorem four_mul_card_image_faceOf (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S) :
    4 * (S.image (faceOf edge)).card =
      S.card + (pointLabels p₀ S).card + (bigonCorners edge S).card := by
  have hJ : (pointLabels p₀ S).card = ∑ d ∈ S, if d.1 = p₀ then 1 else 0 := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun j _ => (p₀, j)) (fun j hj => ?_)
      (fun i _ j _ e => congrArg Prod.snd e) (fun d hd => ?_)
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).2, rfl⟩
    · obtain ⟨hd', rfl⟩ := Finset.mem_filter.1 hd
      exact ⟨d.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'⟩, rfl⟩
  rw [hJ, bigonCorners, Finset.card_filter, Finset.card_eq_sum_ones S, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, sum_corners_eq h.edge_edge hS.1,
    Finset.card_eq_sum_ones (S.image _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun Φ hΦ => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hΦ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_bigon_eq h d, ← Finset.card_filter]
  rcases h.face_cases hS hd with ⟨h3, h1⟩ | ⟨h0, h2 | h4⟩
  · simp [h3, h1]
  · simp [h0, h2]
  · simp [h0, h4]

/-- The bigon corners of a union of faces come in pairs. -/
theorem even_card_bigonCorners (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S) :
    Even (bigonCorners edge S).card := by
  rw [bigonCorners, Finset.card_filter, sum_corners_eq h.edge_edge hS.1]
  refine Finset.even_sum _ fun Φ hΦ => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hΦ
  rw [sum_bigon_eq h d]
  rcases h.face_cases hS hd with ⟨h3, -⟩ | ⟨-, h2 | h4⟩
  · simp [h3]
  · simp [h2]
  · simp [h4]

/-- The count of ends at one crossing. -/
theorem excess_count : ∀ T : Finset (ZMod 4),
    4 * (if T.Nonempty then 1 else 0) + T.card + excess T =
      2 * (univ.filter fun j => j ∈ T ∨ j - 1 ∈ T).card + if T.card = 1 then 1 else 0 := by
  decide

/-- The ends of any set of corners, crossing by crossing. -/
theorem four_mul_card_crossings (S : Finset (Fin m × ZMod 4)) :
    4 * (S.image Prod.fst).card + S.card + ∑ p, excess (univ.filter fun j => (p, j) ∈ S) =
      2 * (ends S).card + (univ.filter fun p => cornerCount S p = 1).card := by
  have hV : (S.image Prod.fst).card =
      ∑ p, if (univ.filter fun j => (p, j) ∈ S).Nonempty then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext p
    simp [Finset.Nonempty, mem_image]
  have hcard : S.card = ∑ p, cornerCount S p := by
    conv_lhs => rw [← Finset.filter_univ_mem S, card_filter_prod]
    rfl
  rw [hV, hcard, ends, card_filter_prod, card_filter, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have := excess_count (univ.filter fun j => (p, j) ∈ S)
  simp only [cornerCount, mem_filter, mem_univ, true_and] at *
  convert this using 3
  congr 1

/-- A crossing without three or two opposite corners has no excess. -/
theorem excess_eq_zero {p : Fin m} (h3 : cornerCount S p ≠ 3)
    (hopp : ∀ j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    excess (univ.filter fun j => (p, j) ∈ S) = 0 := by
  have key : ∀ T : Finset (ZMod 4), T.card ≠ 3 →
      (∀ j ∈ T, j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) → excess T = 0 := by decide
  exact key _ h3 fun j hj hj2 => by simpa using hopp j (by simpa using hj) (by simpa using hj2)

/-- **The Euler count of a union of faces of a bordered code.** -/
theorem euler_bordered (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (h3 : ∀ p, p ≠ p₀ → cornerCount S p ≠ 3)
    (hopp : ∀ p j, p ≠ p₀ → (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    4 * (S.image Prod.fst).card + 4 * (S.image (faceOf edge)).card +
        excess (pointLabels p₀ S) =
      2 * (ends S).card + (turns p₀ S).card + (bigonCorners edge S).card +
        ((if (pointLabels p₀ S).card = 1 then 1 else 0) + (pointLabels p₀ S).card) := by
  have hV := four_mul_card_crossings S
  rw [Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ _)
    (fun p _ hp => excess_eq_zero (h3 p hp) fun j => hopp p j hp)] at hV
  have hF := four_mul_card_image_faceOf h hS
  have hT : (univ.filter fun p => cornerCount S p = 1).card =
      (turns p₀ S).card + if (pointLabels p₀ S).card = 1 then 1 else 0 := by
    rw [card_filter, turns, card_filter, ← Finset.sum_ite_eq' univ p₀
      (fun p => if (pointLabels p₀ S).card = 1 then (1 : ℕ) else 0) |>.trans
      (if_pos (mem_univ _)), ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p = p₀
    · subst hp
      simp only [cornerCount, pointLabels, ne_eq, not_true, false_and, if_false, if_true, zero_add]
      congr
    · simp [hp]
  rw [pointLabels] at *
  omega

/-- An arc in the closure of a union of faces has both ends there. -/
theorem edge_mem_ends (hedge : ∀ d, edge (edge d) = d) (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    {d : Fin m × ZMod 4} (hd : d ∈ ends S) : edge d ∈ ends S := by
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  rcases hd with hd | hd
  · exact Or.inr ((hS d).2 hd)
  · exact Or.inl ((hS (edge d)).1 (by rwa [faceNext, hedge]))

/-- The ends come in pairs. -/
theorem even_card_ends (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S) :
    Even (ends S).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.cast_card]
  refine Finset.sum_involution (fun d _ => edge d) (fun d _ => by decide)
    (fun d _ _ => h.edge_ne d) (fun d hd => edge_mem_ends h.edge_edge hS.1 hd)
    (fun d _ => h.edge_edge d)

end BorderedFloer.CodeGluing
