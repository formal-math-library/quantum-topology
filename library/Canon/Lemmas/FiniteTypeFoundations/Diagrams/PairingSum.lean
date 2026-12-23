import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct

/-!
# A pairing along two sets of colours is a pairing in two steps

When the second series is a product of a series on one set of glued colours and a series on the
other, the two sets may be glued one after the other.

## Main results

* `DiagramSpace.pairing_sum`, `JacobiSeries.pairing_sum`.
* `JacobiSeries.pairing_recolour_free`: renaming the colours that are not glued.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C D E G H : Type}

/-- The colours kept between the two steps. -/
def stepColours : (C ⊕ G) ⊕ E → (C ⊕ E) ⊕ G :=
  Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr)

/-- The colours kept after the second step. -/
def lastColours : D ⊕ (C ⊕ E) → C ⊕ (D ⊕ E) :=
  Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)

namespace DiagramSpace

/-- The colours of the glued legs in their two groups. -/
def groupCopies : (G ⊕ G) ⊕ (H ⊕ H) → (G ⊕ H) ⊕ (G ⊕ H) :=
  Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))

/-- The weight of the grouped copies. -/
theorem crossWeight_groupCopies :
    (fun z => crossWeight k (G ⊕ H) (z.map groupCopies)) =
      blockWeight (crossWeight k G) (crossWeight k H) := by
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
      simp [blockWeight, groupCopies, crossWeight_mk] <;>
      by_cases h : a = b <;> simp [h]

/-- **Gluing two sets of colours in two steps.** -/
theorem pairing_sum (Y : DiagramSpace k (C ⊕ (G ⊕ H))) (X : DiagramSpace k (D ⊕ G))
    (Z : DiagramSpace k (E ⊕ H)) :
    pairing k C (D ⊕ E) (G ⊕ H) Y
        (recolour k (Sum.map Sum.inl Sum.inl) X * recolour k (Sum.map Sum.inr Sum.inr) Z) =
      recolour k lastColours (pairing k D (C ⊕ E) G X (recolour k stepColours
        (pairing k (C ⊕ G) E H (recolour k (Equiv.sumAssoc C G H).symm Y) Z))) := by
  rw [pairing_eq_wick, pairing_eq_wick, pairing_eq_wick, recolour_recolour_apply,
    mul_comm (recolour k pairingInl X), ← wick_recolour_left 0 (crossWeight k H),
    ← wick_mul_inl, wick_wick_block, ← wick_recolour_left, ← crossWeight_groupCopies, ← wick_recolour_right]
  simp only [map_mul, recolour_recolour_apply]
  rw [← mul_assoc, mul_right_comm]
  congr 4 <;>
    first
    | (funext x; rcases x with x | x <;> rfl)
    | exact congrArg (recolour k) (funext fun x => by rcases x with x | x | x <;> rfl)
    | exact congrArg (recolour k) (funext fun x => by rcases x with x | x <;> rfl)

/-- Renaming the colours that are not glued. -/
theorem pairing_recolour_free {C' D' S : Type} (f : C → C') (g : D → D')
    (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (D ⊕ S)) :
    pairing k C' D' S (recolour k (Sum.map f id) x) (recolour k (Sum.map g id) y) =
      recolour k (Sum.map f g) (pairing k C D S x y) := by
  rw [pairing_eq_wick, pairing_eq_wick, ← wick_recolour_left]
  simp only [map_mul, recolour_recolour_apply]
  congr 3 <;>
    exact congrArg (recolour k) (funext fun z => by rcases z with z | z <;> rfl)

end DiagramSpace

namespace JacobiSeries

/-- Renaming the colours that are not glued. -/
theorem pairing_recolour_free {C' D' S : Type} (f : C → C') (g : D → D')
    (x : JacobiSeries k (C ⊕ S)) (y : JacobiSeries k (D ⊕ S)) :
    pairing k C' D' S (recolour k (Sum.map f id) x) (recolour k (Sum.map g id) y) =
      recolour k (Sum.map f g) (pairing k C D S x y) := by
  refine GradedCompletion.ext fun n => ?_
  simp only [component_pairing, recolour, GradedCompletion.component_map,
    DiagramSpace.pairing_recolour_free, ← map_sum, DiagramSpace.degreeProj_recolour]

variable {Y : JacobiSeries k (C ⊕ (G ⊕ H))} {X : JacobiSeries k (D ⊕ G)}

/-- **Gluing two sets of colours in two steps**, for substantial series. -/
theorem pairing_sum (Z : JacobiSeries k (E ⊕ H))
    (hY : Y ∈ substantial k (Set.range Sum.inr)) (hX : X ∈ substantial k (Set.range Sum.inr)) :
    pairing k C (D ⊕ E) (G ⊕ H) Y
        (recolour k (Sum.map Sum.inl Sum.inl) X * recolour k (Sum.map Sum.inr Sum.inr) Z) =
      recolour k lastColours (pairing k D (C ⊕ E) G X (recolour k stepColours
        (pairing k (C ⊕ G) E H (recolour k (Equiv.sumAssoc C G H).symm Y) Z))) := by
  refine GradedCompletion.ext fun n => ?_
  set M := 4 * (4 * n + 1) + 1 with hM
  have hn : 4 * n < M := by omega
  have hY' : recolour k (Equiv.sumAssoc C G H).symm Y ∈ substantial k (Set.range Sum.inr) :=
    recolour_mem_substantial _ (by rintro (c | g | h) ⟨b, hb⟩ <;> simp at hb ⊢) hY
  have hc : ∀ {A B : Type} (f : A → B) (x : JacobiSeries k A),
      GradedCompletion.component _ n (recolour k f x) =
        DiagramSpace.recolour k f (GradedCompletion.component _ n x) := fun f x => by
    rw [recolour, GradedCompletion.component_map]
  rw [component_pairing_of_lt _ hY hn, truncation_mul,
    DiagramSpace.degreeProj_pairing_right hn (truncation_mem_substantialPart hY M),
    hc, component_pairing_of_lt _ hX (show 4 * n < 4 * n + 1 by omega), truncation_recolour,
    truncation_recolour (Sum.map Sum.inr Sum.inr), truncation_recolour stepColours,
    truncation_pairing Z hY' (Nat.lt_succ_self (4 * (4 * n + 1))),
    ← DiagramSpace.degreeTrunc_recolour,
    DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hX _),
    ← degreeTrunc_truncation X (show 4 * n + 1 ≤ M by omega),
    DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hX M)]
  simp only [truncation_recolour]
  rw [DiagramSpace.pairing_sum, DiagramSpace.degreeProj_recolour]

end JacobiSeries

end FiniteTypeFoundations

end
