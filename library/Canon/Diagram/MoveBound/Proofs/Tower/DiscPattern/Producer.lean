/-
A surface that crosses every edge once and has a property, or a compressor.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Compressor
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Converse

/-!
# Discs beside a surface of numbers

A two-sided surface in the complex of tetrahedra whose curves cross every edge once lies on the
flat discs of numbers. If every failure of a property of the numbers has in the space cut along
them an essential disc of boundedly many triangles, then the surface has the property or a
compressor of boundedly many points with a rim that is not null.

## Main definitions

* `LowDimensionalTopology.Tower.CarriesPattern`: numbers carrying a pattern.

## Main results

* `LowDimensionalTopology.Tower.exists_carriesPattern`: the numbers of a surface.
* `LowDimensionalTopology.Tower.forall_or_exists_compressor`: the alternative of the compressions.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}

/-- The numbers `x` carry the pattern `Q`: their discs divide every edge as its points do and
every arc joins two points on one disc. -/
def CarriesPattern (x : Fin n × Fin 10 → ℕ) (Q : h.simplicialComplex.Pattern) : Prop :=
  IsLabelledNumbers V x ∧ (∀ d : Fin h.simplicialComplex.size, Q.count d + 1 = dartGaps x d) ∧
    ∀ p : Point Q.count, ∃ (k : Fin 7) (j : ℕ),
      j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      ∀ q ∈ [p, Q.arc p], discLevel x (dartEquiv h p.1).1 k
        (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
          ((q.2.1 + 1 : ℕ) / (Q.count q.1 + 1 : ℕ))) = j + 1

/-- **A surface that crosses every edge once is carried by numbers.** -/
theorem exists_carriesPattern (heq : ∀ t u, range (V t) = range (V u) → t = u)
    (hlink : IsEdgeLinked V) (Q : h.simplicialComplex.Pattern)
    (honce : ∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    ∃ x, CarriesPattern x Q := by
  obtain ⟨x, hx, hcount, harc⟩ := h.exists_labelledNumbers Q heq hlink honce
  exact ⟨x, hx, hcount, harc⟩

/-- **A property or a compressor.** Let numbers without a property leave an essential disc of
boundedly many triangles in the space cut along them. Then the surface has the property at all
its numbers or a compressor of boundedly many points with a rim that is not null. -/
theorem forall_or_exists_compressor (Q : h.simplicialComplex.Pattern) {s : Point Q.count → Bool}
    (hs : Q.IsCoorientation s) (R : (Fin n × Fin 10 → ℕ) → Prop) {K : ℕ}
    (hman : ∀ x, CarriesPattern x Q → IsPLManifoldSet 3 (cutComplement V x))
    (hdisc : ∀ x (hx : CarriesPattern x Q), ¬ R x →
      ∃ (b : Bool) (j : (Fin 2 → ℝ) → Fin N → ℝ) (m : ℕ)
        (tri : Fin m → Finset (Fin N → ℝ)),
        (IsPLDiscIn (cutComplement V x) (sideRegion (P := Q) x s b) j ∨
          IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
            j '' plBall 2 ⊆ plBoundary 3 (cutComplement V x)) ∧
        IsEssential (sideRegion (P := Q) x s b)
          (⟨inclusion (sideRegion_subset_closedSide hx.1 hx.2.1 hx.2.2 (hman x hx)),
            continuous_inclusion _⟩ : C(sideRegion (P := Q) x s b, closedSide (P := Q) x s b))
          (j '' plSphere 1) ∧
        j '' plBall 2 = ⋃ i, convexHull ℝ (tri i : Set (Fin N → ℝ)) ∧ m ≤ K) :
    (∀ x, CarriesPattern x Q → R x) ∨
      ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool), Pattern.IsCompressor D s b ∧
        D.IsDisc ∧ ¬ Pattern.IsRimNull D ∧ Fintype.card (Point D.count) ≤
          (h.simplicialComplex.size + 3 * Fintype.card (Point Q.count)) * (2 * K) := by
  refine or_iff_not_imp_left.2 fun hgood => ?_
  simp only [not_forall] at hgood
  obtain ⟨x, hx, hR⟩ := hgood
  obtain ⟨b, j, m, tri, hj, hess, hS, hm⟩ := hdisc x hx hR
  obtain ⟨D, hD, hdisk, hnull, hle⟩ := exists_compressor hx.1 hx.2.1 hx.2.2 (hman x hx) hs
    hj hess hS
  refine ⟨D, b, hD, hdisk, hnull, hle.trans ?_⟩
  have hcut : (h.simplicialComplex.cut Q).size =
      h.simplicialComplex.size + 3 * Fintype.card (Point Q.count) := by
    show Fintype.card Q.CutDart = _
    rw [Fintype.card_congr Q.cutDartEquiv, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    omega
  rw [hcut, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)

end LowDimensionalTopology.Tower
