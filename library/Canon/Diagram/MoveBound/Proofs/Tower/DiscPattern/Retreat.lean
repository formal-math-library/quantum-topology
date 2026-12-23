/-
Compressions until the numbers of a surface have a property.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutManifold
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Loop

/-!
# Compressions of a surface of numbers

A two-sided surface in the complex of tetrahedra is compressed until its numbers have a property,
when numbers without it leave a compressor whose points are bounded by a power of the points of
the surface.  The points of the last surface are bounded by one power of one numeral, whose
exponent is fixed by the complexity.

## Main definitions

* `LowDimensionalTopology.Tower.compressionBound`: the numeral.

## Main results

* `LowDimensionalTopology.Tower.exists_tracked_carrying`: the surface and its numbers.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A bound on the points after `c` compressions of a surface with `n` points in a complex with
`m` darts along discs of at most `T * (points + 2) ^ k` triangles. -/
def compressionBound (m T k c n : ℕ) : ℕ :=
  ((4 * T * (m + 3) + 3) * (n + 2)) ^ (2 * k + 3) ^ c

/-- The bound after the steps is above their iterate. -/
theorem iterate_le_compressionBound (m T k c n : ℕ) :
    (fun i => i + 2 * ((m + 3 * i) * (2 * (T * (i + 2) ^ k))))^[c] n ≤
      compressionBound m T k c n := by
  set B := 4 * T * (m + 3) + 3 with hB
  suffices key : (fun i => i + 2 * ((m + 3 * i) * (2 * (T * (i + 2) ^ k))))^[c] n + 2 ≤
      (B * (n + 2)) ^ (2 * k + 3) ^ c from le_trans (Nat.le_add_right _ 2) key
  have hstep : ∀ i, i + 2 * ((m + 3 * i) * (2 * (T * (i + 2) ^ k))) + 2 ≤
      (B * (i + 2)) ^ (k + 1) := fun i => by
    have h₁ : m + 3 * i ≤ (m + 3) * (i + 2) := by
      have := Nat.zero_le (m * i)
      rw [add_mul, mul_add]
      omega
    calc i + 2 * ((m + 3 * i) * (2 * (T * (i + 2) ^ k))) + 2
        ≤ (i + 2) + 2 * ((m + 3) * (i + 2) * (2 * (T * (i + 2) ^ k))) := by
          have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 * (T * (i + 2) ^ k)) h₁)
          omega
      _ = (i + 2) + 4 * T * (m + 3) * (i + 2) ^ (k + 1) := by ring
      _ ≤ (i + 2) ^ (k + 1) + 4 * T * (m + 3) * (i + 2) ^ (k + 1) :=
          Nat.add_le_add_right (Nat.le_self_pow k.succ_ne_zero _) _
      _ = (4 * T * (m + 3) + 1) * (i + 2) ^ (k + 1) := by ring
      _ ≤ B ^ (k + 1) * (i + 2) ^ (k + 1) := Nat.mul_le_mul_right _
          ((show 4 * T * (m + 3) + 1 ≤ B by omega).trans (Nat.le_self_pow k.succ_ne_zero _))
      _ = (B * (i + 2)) ^ (k + 1) := (Nat.mul_pow _ _ _).symm
  induction c with
  | zero => simpa using Nat.le_mul_of_pos_left (n + 2) (show 0 < B by omega)
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    refine (hstep _).trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left B ih) _).trans ?_)
    set E := (2 * k + 3) ^ c
    have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
    calc (B * (B * (n + 2)) ^ E) ^ (k + 1) ≤ ((B * (n + 2)) ^ (E + 1)) ^ (k + 1) := by
          refine Nat.pow_le_pow_left ?_ _
          rw [pow_succ, mul_comm B]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right B (by omega))
      _ = (B * (n + 2)) ^ ((E + 1) * (k + 1)) := (pow_mul _ _ _).symm
      _ ≤ (B * (n + 2)) ^ (2 * k + 3) ^ (c + 1) := Nat.pow_le_pow_right (Nat.mul_pos (by omega)
          (by omega)) (by
            rw [pow_succ]
            show (E + 1) * (k + 1) ≤ E * (2 * k + 3)
            nlinarith [Nat.mul_le_mul_right (k + 2) hE])

/-- **Compressed to numbers with a property.** When numbers without a property carrying a
surface leave a compressor of boundedly many points, some surface tracked by a given one is carried
by numbers with the property, within bounds read off the complexity. -/
theorem exists_tracked_carrying {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
    (heq : ∀ t u, range (V t) = range (V u) → t = u) (hlink : IsEdgeLinked V)
    (R : (Fin n × Fin 10 → ℕ) → Prop) {T k : ℕ} (P : h.simplicialComplex.Pattern)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hcomp : ∀ (Q : h.simplicialComplex.Pattern) (t : Point Q.count → Bool),
      Q.IsCoorientation t →
      Q.complexity ≤ P.complexity →
      (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) →
      (∀ x, CarriesPattern x Q → R x) ∨
        ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool), Pattern.IsCompressor D t b ∧
          D.IsDisc ∧ ¬ Pattern.IsRimNull D ∧ Fintype.card (Point D.count) ≤
            (h.simplicialComplex.size + 3 * Fintype.card (Point Q.count)) *
              (2 * (T * (Fintype.card (Point Q.count) + 2) ^ k))) :
    let W := compressionBound h.simplicialComplex.size T k P.complexity
      (Fintype.card (Point P.count))
    ∃ (Q : h.simplicialComplex.Pattern) (t : Point Q.count → Bool)
      (x : Fin n × Fin 10 → ℕ),
      Q.IsCoorientation t ∧ CarriesPattern x Q ∧ R x ∧
      (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) ∧
      (∀ d, h.simplicialComplex.kind d ≠ .glued → Q.count d ≤ P.count d) ∧
      Q.complexity ≤ P.complexity ∧ Fintype.card (Point Q.count) ≤ W ∧
      Pattern.IsTrackedWithin Q ((64 * (W + h.simplicialComplex.size + 1)) ^
        ((P.complexity + 1) * ((2 * h.simplicialComplex.size + 7) * (W + 5)))) s t := by
  intro W
  obtain ⟨Q, t, ht, hgood, honce, hlake, hcx, hW, htr⟩ :=
    Pattern.exists_tracked_of_producer h.isSpherical_simplicialComplex (fun _ => rfl)
      (F := fun i => (h.simplicialComplex.size + 3 * i) * (2 * (T * (i + 2) ^ k)))
      (fun i j hij => Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _))))
      (fun Q _ => ∀ x, CarriesPattern x Q → R x) P hs
      (iterate_le_compressionBound _ T k _ _) hcomp
  obtain ⟨x, hx⟩ := exists_carriesPattern heq hlink Q honce
  exact ⟨Q, t, x, ht, hx, hgood x hx, honce, hlake, hcx, hW, htr⟩

end LowDimensionalTopology.Tower
