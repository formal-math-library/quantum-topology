/-
A disc beside a surface as a compressor.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Main
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.RimPotential

/-!
# A disc beside a surface as a compressor

A disc with its rim in the boundary of the cut space off the closed lakes of the other side,
essential in the closed side, leaves a compressor of boundedly many points.  A null rim would make
the polygon through the points null on the closed side, so its rim is not null.

## Main results

* `LowDimensionalTopology.Tower.exists_compressor`.

This file contains auxiliary lemmas only.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ} {s : Point P.count → Bool} {b : Bool}
  (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
  (hman : IsPLManifoldSet 3 (cutComplement V x))

include hx hcount harc hman in
/-- **A disc beside a surface leaves a compressor.** -/
theorem exists_compressor (hs : P.IsCoorientation s)
    {j : (Fin 2 → ℝ) → Fin N → ℝ} (hj : IsPLDiscIn (cutComplement V x) (sideRegion x s b) j ∨
      IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
        j '' plBall 2 ⊆ plBoundary 3 (cutComplement V x))
    (hess : IsEssential (sideRegion (P := P) x s b)
      (⟨inclusion (sideRegion_subset_closedSide hx hcount harc hman), continuous_inclusion _⟩ :
        C(sideRegion (P := P) x s b, closedSide (P := P) x s b)) (j '' plSphere 1))
    {ι : Type*} [Fintype ι] {tri : ι → Finset (Fin N → ℝ)}
    (hS : j '' plBall 2 = ⋃ i, convexHull ℝ (tri i : Set (Fin N → ℝ))) :
    ∃ D : (h.simplicialComplex.cut P).Pattern, Pattern.IsCompressor D s b ∧ D.IsDisc ∧
      ¬ Pattern.IsRimNull D ∧ Fintype.card (Point D.count) ≤
        (h.simplicialComplex.cut P).size * (2 * Fintype.card ι) := by
  have hZ : IsPLManifoldSet 3 (placedSpace (h.simplicialComplex.cut P) (cutPos x P)) := by
    rwa [placedSpace_cutPos hx hcount harc]
  obtain ⟨D, xD, k, r, g, hD, hk, hle, hxD, hside, hr, -, hg, hnull⟩ :=
    exists_discPattern (isPlaced_cutPos hx hcount harc) hZ
      (exists_isOpen_sideRegion hx hcount harc)
      (B := fun d => Pattern.OnSide s b ((cutEquiv P).symm d))
      (fun d hd ⟨y, hyd, hy⟩ => ⟨cut_kind_eq_lake hd, by_contra fun hn => hy.2
        (mem_biUnion (x := d) ⟨cut_kind_eq_lake hd, hn⟩ hyd)⟩)
      (fun d hd => convex_facet_inter_sideRegion hx hcount harc hman hd)
      (by rwa [placedSpace_cutPos hx hcount harc]) _ hess hS
  refine ⟨D, ⟨hs, fun q hq => ?_, fun q p hqp => ?_⟩, hD,
    fun hn => hnull (nullhomotopic_of_isRimNull hx hcount harc hman hs D xD k r g hk hxD hside hr
      hg hn), ?_⟩
  · have := hside q (cut_kind_eq_lake hq)
    rcases hu : (cutEquiv P).symm q.1 with y | p | p <;> rw [hu] at this
    · exact this.elim
    · exact this.elim
    · exact ⟨p, by rw [← hu, Equiv.apply_symm_apply]⟩
  · have := hside q (by rw [hqp, cut_kind]; rfl)
    rw [hqp, Equiv.symm_apply_apply] at this
    exact this
  · simp only [PatternedComplex.Point, Fintype.card_sigma, Fintype.card_fin]
    exact (Finset.sum_le_sum fun d _ => hle d).trans (by simp)

end LowDimensionalTopology.Tower
