/-
Counts in a union of faces of a glued code and in its halves.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Loops
import Canon.Lemmas.BorderedFloer.CodeGluing.Squares

/-!
# Counting by halves

The turns, bigon corners and domain conditions of a union of faces of a glued code are those of
its two halves, and the Euler count of the glued code has no term from an extra point.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.card_turns_eq`: turns add.
* `BorderedFloer.CodeGluing.IsGluedCode.card_bigonCorners_eq`: bigon corners add.
* `BorderedFloer.CodeGluing.IsGluedCode.euler_glued`: the Euler count of the glued code.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {S : Finset (Fin n × ZMod 4)}
  {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}

/-- A sum over the crossings of the glued code, piece by piece. -/
theorem sum_pieces (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) {A : Type*} [AddCommMonoid A]
    (F : Fin n → A) {F₁ : Fin m₁ → A} {F₂ : Fin m₂ → A}
    (hl : ∀ p : {p // p ≠ p₁}, F (e (Sum.inl p)) = F₁ p.1)
    (hr : ∀ q : {q // q ≠ p₂}, F (e (Sum.inr q)) = F₂ q.1) :
    ∑ r, F r = ∑ p ∈ univ.filter (fun p => p ≠ p₁), F₁ p +
      ∑ q ∈ univ.filter (fun q => q ≠ p₂), F₂ q := by
  rw [← e.sum_comp F, Fintype.sum_sum_type,
    Finset.sum_subtype _ (p := fun p => p ≠ p₁) (fun p => by simp) F₁,
    Finset.sum_subtype _ (p := fun q => q ≠ p₂) (fun q => by simp) F₂]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => hl p)
    (Finset.sum_congr rfl fun q _ => hr q)

/-- A corner count of the first half is that of the whole. -/
theorem cornerCount_left (p : {p // p ≠ p₁}) :
    cornerCount S (e (Sum.inl p)) = cornerCount (leftHalf edge₁ e S) p.1 := by
  unfold cornerCount
  exact congrArg Finset.card (Finset.filter_congr fun k _ => (mem_leftHalf p k).symm)

/-- A corner count of the second half is that of the whole. -/
theorem cornerCount_right (q : {q // q ≠ p₂}) :
    cornerCount S (e (Sum.inr q)) = cornerCount (rightHalf edge₂ e S) q.1 :=
  cornerCount_left (e := (Equiv.sumComm _ _).trans e) q

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hS : IsFaceUnion edge P S)

omit H in
/-- **The turns of the two halves add.** -/
theorem card_turns_eq :
    (univ.filter fun r => cornerCount S r = 1).card =
      (turns p₁ (leftHalf edge₁ e S)).card + (turns p₂ (rightHalf edge₂ e S)).card := by
  rw [card_filter, sum_pieces e _
    (F₁ := fun p => if cornerCount (leftHalf edge₁ e S) p = 1 then 1 else 0)
    (F₂ := fun q => if cornerCount (rightHalf edge₂ e S) q = 1 then 1 else 0)
    (fun p => by rw [cornerCount_left]) (fun q => by rw [cornerCount_right])]
  simp only [turns, Finset.sum_boole, Finset.filter_filter, Nat.cast_id]

include H h₁ h₂ hS in
/-- The bigon corners at a crossing of the first piece. -/
theorem card_bigon_at (p : {p // p ≠ p₁}) :
    (univ.filter fun k : ZMod 4 => (e (Sum.inl p), k) ∈ bigonCorners edge S).card =
      (univ.filter fun k : ZMod 4 => (p.1, k) ∈ bigonCorners edge₁ (leftHalf edge₁ e S)).card := by
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  simp only [bigonCorners, Finset.mem_filter, mem_leftHalf]
  exact and_congr_right fun hk => H.bigon_left_iff h₁ h₂ p k (hS.2 _ hk)

/-- There are no bigon corners at an extra point. -/
theorem notMem_bigonCorners {S₁ : Finset (Fin m₁ × ZMod 4)} (h₁ : IsLoopCode p₁ edge₁ low₁ P₁)
    (hS₁ : IsFaceUnion edge₁ P₁ S₁) (j : ZMod 4) : (p₁, j) ∉ bigonCorners edge₁ S₁ := fun h => by
  obtain ⟨hm, hfix⟩ := Finset.mem_filter.1 h
  have hc := (h₁.faceOf_filter (hS₁.2 _ hm) (mem_faceOf_self h₁.edge_edge _)).1
  rcases (faceNext_faceNext_eq_iff h₁.edge_edge _).1 hfix with h' | h' <;> omega

/-- The bigon corners of a bordered union, crossing by crossing. -/
theorem card_bigonCorners_sum {S₁ : Finset (Fin m₁ × ZMod 4)}
    (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hS₁ : IsFaceUnion edge₁ P₁ S₁) :
    (bigonCorners edge₁ S₁).card = ∑ p ∈ univ.filter (fun p => p ≠ p₁),
      (univ.filter fun k : ZMod 4 => (p, k) ∈ bigonCorners edge₁ S₁).card := by
  conv_lhs => rw [← Finset.filter_univ_mem (bigonCorners edge₁ S₁), card_filter_prod]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
  obtain rfl : p = p₁ := by simpa using hp
  exact Finset.card_eq_zero.2
    (Finset.filter_eq_empty_iff.2 fun k _ => notMem_bigonCorners h₁ hS₁ k)

include H h₁ h₂ hS in
/-- **The bigon corners of the two halves add.** -/
theorem card_bigonCorners_eq :
    (bigonCorners edge S).card = (bigonCorners edge₁ (leftHalf edge₁ e S)).card +
      (bigonCorners edge₂ (rightHalf edge₂ e S)).card := by
  have hR : IsFaceUnion edge₂ P₂ (rightHalf edge₂ e S) := H.symm.isFaceUnion_leftHalf h₂ h₁ hS
  rw [card_bigonCorners_sum h₁ (H.isFaceUnion_leftHalf h₁ h₂ hS), card_bigonCorners_sum h₂ hR]
  conv_lhs => rw [← Finset.filter_univ_mem (bigonCorners edge S), card_filter_prod]
  exact sum_pieces e _ (H.card_bigon_at h₁ h₂ hS) (H.symm.card_bigon_at h₂ h₁ hS)

include H h₁ h₂ hS in
/-- Four times the number of faces of a union of faces of the glued code. -/
theorem four_mul_card_glued_faces :
    4 * (S.image (faceOf edge)).card = S.card + (bigonCorners edge S).card := by
  rw [bigonCorners, Finset.card_filter, Finset.card_eq_sum_ones S, ← Finset.sum_add_distrib,
    sum_corners_eq H.edge_edge hS.1, Finset.card_eq_sum_ones (S.image _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun Φ hΦ => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hΦ
  rw [Finset.sum_congr rfl fun c hc => by
    rw [if_congr (faceNext_faceNext_eq_iff H.edge_edge c) rfl rfl,
      faceOf_eq_of_mem H.edge_edge hc]]
  rcases H.hasBigonSquareFaces h₁ h₂ d (hS.2 d hd) with h | h <;> simp [h]

include H h₁ h₂ hS in
/-- **The Euler count of the glued code.** -/
theorem euler_glued (h3 : ∀ r, cornerCount S r ≠ 3)
    (hopp : ∀ r j, (r, j) ∈ S → (r, j + 2) ∈ S → (r, j + 1) ∈ S ∨ (r, j + 3) ∈ S) :
    4 * (S.image Prod.fst).card + 4 * (S.image (faceOf edge)).card =
      2 * (ends S).card +
        ((turns p₁ (leftHalf edge₁ e S)).card + (turns p₂ (rightHalf edge₂ e S)).card) +
        ((bigonCorners edge₁ (leftHalf edge₁ e S)).card +
          (bigonCorners edge₂ (rightHalf edge₂ e S)).card) := by
  have hV := four_mul_card_crossings S
  rw [Finset.sum_eq_zero fun r _ => excess_eq_zero (h3 r) fun j => hopp r j] at hV
  rw [← card_turns_eq, ← H.card_bigonCorners_eq h₁ h₂ hS]
  have hF := H.four_mul_card_glued_faces h₁ h₂ hS
  omega

end IsGluedCode

end BorderedFloer.CodeGluing
