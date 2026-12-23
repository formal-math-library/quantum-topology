import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingAssoc
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingDegree

/-!
# The composition of top-substantial series is associative

The terms of a given degree of a composite depend only on the truncations of the two series, so
associativity follows from that of the pairing of diagrams.

## Main definitions and results

* `JacobiSeries.truncation x N`: the sum of the terms of degree less than `N`.
* `JacobiSeries.component_pairing_of_lt`: a term of a pairing from any long enough truncations.
* `TsA.comp_assoc`: associativity.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' D E S : Type}

namespace DiagramSpace

/-- The projection onto a degree is the identity there. -/
theorem degreeProj_eq_self {n : ℕ} {x : DiagramSpace k C} (hx : x ∈ degreePart k C n) :
    degreeProj n x = x :=
  BasedSpace.degreeProj_of_mem hx

/-- The projection onto a degree vanishes on the other degrees. -/
theorem degreeProj_eq_zero {n j : ℕ} (hj : j ≠ n) {x : DiagramSpace k C}
    (hx : x ∈ degreePart k C j) : degreeProj n x = 0 :=
  BasedSpace.degreeProj_of_mem_ne hj hx

/-- Truncation commutes with a change of colours. -/
theorem degreeTrunc_recolour (u : C → D) (N : ℕ) (x : DiagramSpace k C) :
    degreeTrunc k D N (recolour k u x) = recolour k u (degreeTrunc k C N x) := by
  simp only [degreeTrunc, LinearMap.sum_apply, map_sum, degreeProj_recolour]

end DiagramSpace

namespace JacobiSeries

/-- The sum of the terms of degree less than `N`, as a combination of diagrams. -/
def truncation (x : JacobiSeries k C) (N : ℕ) : DiagramSpace k C :=
  ∑ i ∈ Finset.range N, GradedCompletion.component _ i x

/-- A truncation of a substantial series is substantial. -/
theorem truncation_mem_substantialPart {T : Set C} {x : JacobiSeries k C}
    (hx : x ∈ substantial k T) (N : ℕ) :
    truncation x N ∈ DiagramSpace.substantialPart k T :=
  Submodule.sum_mem _ fun i _ => mem_substantial.mp hx i

/-- The truncation of a change of colours. -/
theorem truncation_recolour (u : C → D) (x : JacobiSeries k C) (N : ℕ) :
    truncation (recolour k u x) N = DiagramSpace.recolour k u (truncation x N) := by
  simp only [truncation, map_sum, recolour, GradedCompletion.component_map]

/-- A truncation of a truncation. -/
theorem degreeTrunc_truncation (x : JacobiSeries k C) {N M : ℕ} (h : N ≤ M) :
    DiagramSpace.degreeTrunc k C N (truncation x M) = truncation x N := by
  simp only [DiagramSpace.degreeTrunc, LinearMap.sum_apply, truncation, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · exact DiagramSpace.degreeProj_eq_self (GradedCompletion.component_mem i x)
  · exact fun j _ hj => DiagramSpace.degreeProj_eq_zero hj (GradedCompletion.component_mem j x)
  · exact fun hi' => absurd (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hi) h)) hi'

variable {x : JacobiSeries k (C ⊕ S)} (y : JacobiSeries k (C' ⊕ S))

/-- **A term of a pairing** is that of the pairing of any long enough truncations. -/
theorem component_pairing_of_lt (hx : x ∈ substantial k (Set.range Sum.inr)) {n M : ℕ}
    (hM : 4 * n < M) :
    GradedCompletion.component _ n (pairing k C C' S x y) = DiagramSpace.degreeProj n
      (DiagramSpace.pairing k C C' S (truncation x M) (truncation y M)) := by
  have key : ∀ M', 4 * n < M' → DiagramSpace.degreeProj n
      (DiagramSpace.pairing k C C' S (truncation x M') (truncation y M')) =
      DiagramSpace.degreeProj n
        (DiagramSpace.pairing k C C' S (truncation x (4 * n + 1)) (truncation y (4 * n + 1))) :=
    fun M' hM' => by
    rw [← DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hx M') (truncation y M'), degreeTrunc_truncation x hM',
      ← DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
        (truncation_mem_substantialPart hx _) (truncation y M'), degreeTrunc_truncation y hM']
  rw [component_pairing, key M hM, ← key (7 * n + 1) (by omega)]
  simp only [truncation, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- A truncation of a pairing. -/
theorem truncation_pairing (hx : x ∈ substantial k (Set.range Sum.inr)) {N M : ℕ}
    (hM : 4 * N < M) :
    truncation (pairing k C C' S x y) N = DiagramSpace.degreeTrunc k _ N
      (DiagramSpace.pairing k C C' S (truncation x M) (truncation y M)) := by
  simp only [truncation, DiagramSpace.degreeTrunc, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi => component_pairing_of_lt y hx (by
    have := Finset.mem_range.mp hi
    omega)

section associativity

variable {F G H : Type} {X : JacobiSeries k (F ⊕ G)} {Y : JacobiSeries k (H ⊕ G)}
  {Y' : JacobiSeries k (G ⊕ H)} (Z : JacobiSeries k (E ⊕ H))

/-- A term of an iterated pairing that glues `G` first. -/
theorem component_pairing_pairing_left (hX : X ∈ substantial k (Set.range Sum.inr))
    (hY : Y ∈ substantial k (Set.range Sum.inl)) {n M : ℕ} (hM : 4 * (4 * n + 1) < M) :
    GradedCompletion.component _ n (pairing k F E H (pairing k F H G X Y) Z) =
      DiagramSpace.degreeProj n (DiagramSpace.pairing k F E H
        (DiagramSpace.pairing k F H G (truncation X M) (truncation Y M)) (truncation Z M)) := by
  have hP := DiagramSpace.pairing_mem_substantialPart (truncation_mem_substantialPart hX M)
    (truncation_mem_substantialPart hY M)
  rw [component_pairing_of_lt Z (pairing_mem_substantial hX hY) (Nat.lt_succ_self (4 * n)),
    truncation_pairing Y hX hM,
    DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _) hP,
    ← degreeTrunc_truncation Z (show 4 * n + 1 ≤ M by omega),
    DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _) hP]

/-- A term of an iterated pairing that glues `H` first. -/
theorem component_pairing_pairing_right (hX : X ∈ substantial k (Set.range Sum.inr))
    (hY : Y' ∈ substantial k (Set.range Sum.inr)) {n M : ℕ} (hM : 4 * (4 * n + 1) < M) :
    GradedCompletion.component _ n
        (pairing k F E G X (recolour k Sum.swap (pairing k G E H Y' Z))) =
      DiagramSpace.degreeProj n (DiagramSpace.pairing k F E G (truncation X M)
        (DiagramSpace.recolour k Sum.swap
          (DiagramSpace.pairing k G E H (truncation Y' M) (truncation Z M)))) := by
  rw [component_pairing_of_lt _ hX (Nat.lt_succ_self (4 * n)), truncation_recolour,
    truncation_pairing Z hY hM, ← DiagramSpace.degreeTrunc_recolour,
    DiagramSpace.degreeProj_pairing_right (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hX _),
    ← degreeTrunc_truncation X (show 4 * n + 1 ≤ M by omega),
    DiagramSpace.degreeProj_pairing_left (Nat.lt_succ_self _)
      (truncation_mem_substantialPart hX M)]

/-- **The pairing of substantial series is associative.** -/
theorem pairing_pairing (hX : X ∈ substantial k (Set.range Sum.inr))
    (hY : Y ∈ substantial k (Set.range Sum.inl)) :
    pairing k F E H (pairing k F H G X Y) Z =
      pairing k F E G X (recolour k Sum.swap (pairing k G E H (recolour k Sum.swap Y) Z)) := by
  refine GradedCompletion.ext fun n => ?_
  have hY' : recolour k Sum.swap Y ∈ substantial k (Set.range Sum.inr) :=
    recolour_mem_substantial Sum.swap (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) hY
  rw [component_pairing_pairing_left Z hX hY (Nat.lt_succ_self _),
    component_pairing_pairing_right Z hX hY' (Nat.lt_succ_self _), truncation_recolour,
    DiagramSpace.pairing_pairing]

end associativity

end JacobiSeries

namespace TsA

/-- **The composition in `ᵗˢA` is associative.** -/
theorem comp_assoc {e h g f : ℕ} (x : TsA k g f) (y : TsA k h g) (z : TsA k e h) :
    comp (comp x y) z = comp x (comp y z) := by
  refine Subtype.ext ?_
  simp only [comp]
  rw [JacobiSeries.recolour_recolour_apply, Sum.swap_swap_eq, JacobiSeries.recolour_id_apply]
  exact congrArg (JacobiSeries.recolour k Sum.swap) (JacobiSeries.pairing_pairing z.1
    (JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) x.2) y.2)

end TsA

end FiniteTypeFoundations

end
