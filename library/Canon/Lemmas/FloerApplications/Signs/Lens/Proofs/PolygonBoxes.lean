/-
The discs of polygons with one corner of the first generator are in boxes.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.BoxFrames
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonDisc

/-!
# Discs in boxes

When the closed polygon of an empty bigon or square holds at most one point of the first generator,
it is a bigon, and the disc moves that point in the closed polygon and fixes the other points.

## Main results

* `FarFloer.Signs.exists_polygonDisc_boxSet`: the disc.
-/

open Set Metric Function SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.NICE
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {P : Based.BasedDiagram}

/-- **The disc of a bigon**: it moves one point in the closed polygon and fixes the others. -/
theorem exists_polygonDisc_boxSet {x y : P.Generator} {f : P.Surface → ℤ}
    (h : IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f) {Q : Fin P.d → P.Surface}
    (hQ : mk Q = x.1) {i : Fin P.d} {L : Set P.Surface} (hL : IsClosed L)
    (hf : ∀ q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper), f q ≠ 0 → q ∈ L)
    (hi : ∀ k, k ≠ i → Q k ∉ L) :
    ∃ (ψ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper)) x.1 y.1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)),
      IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (torus (range ∘ P.lower)) (torus (range ∘ P.upper)) x.1 y.1 ψ ∧
      ∀ z, u z ∈ boxSet (update (fun k => {Q k}) i L) := by
  classical
  have hc := isClosed_circles (Based.Cells.cellPair P)
  have hd := pairwise_disjoint_circles (Based.Cells.cellPair P)
  have hdense := (Based.Cells.cellPair P).dense_off
  have hsub : closure {q | q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) ∧ f q ≠ 0} ⊆ L :=
    closure_minimal (fun q hq => hf q hq.1 hq.2) hL
  have hxQ : points x.1 = Q i ::ₘ (Finset.univ.erase i).val.map Q := by
    rw [← hQ, ← points_mk_update, update_eq_self]
  have hrest : ∀ q ∈ (Finset.univ.erase i).val.map Q, q ∉ L := fun q hq => by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hq
    exact hi k (Finset.ne_of_mem_erase (Finset.mem_def.2 hk))
  have hcorner : ∀ {q R}, q ∈ L → points x.1 = q ::ₘ R →
      q = Q i ∧ R = (Finset.univ.erase i).val.map Q := fun {q R} hq hR => by
    have h1 : q = Q i := by
      have h2 : q ∈ points x.1 := hR ▸ Multiset.mem_cons_self q R
      rw [hxQ, Multiset.mem_cons] at h2
      exact h2.resolve_right fun h3 => hrest q h3 hq
    subst h1
    exact ⟨rfl, (Multiset.cons_inj_right _).1 (hR.symm.trans hxQ)⟩
  rcases h with h | h
  · obtain ⟨M, h₁, h₀⟩ := (Based.Cells.cellPair P).exists_bigonModel_of_isEmptyPolygon h x.2 y.2
    have hM := (Sutured.image_closedBall_subset_closure M.chart hdense h₁).trans hsub
    obtain ⟨u, hW, hu, hdom, -, g, hg, hpts⟩ := exists_singleton_bigon M (hc false) (hc true)
      (hd false) (hd true) hdense h₁ h₀
    obtain ⟨-, hR⟩ := hcorner (hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2
      (norm_circlePoint M.φ₀).le))) M.points_eq
    refine ⟨_, u, hdom, ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, hu⟩,
      fun z => ⟨update Q i (M.chart.param (g z)), fun k => ?_, ?_⟩⟩
    · rcases eq_or_ne k i with rfl | hk
      · rw [update_self, update_self]
        exact hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2
          (hg.norm_le M.lt M.lt' (mem_closedBall_zero_iff.1 z.2))))
      · rw [update_of_ne hk, update_of_ne hk]
        rfl
    · exact SymmetricProductSpace.ext (by rw [hpts, points_mk_update, hR])
  · obtain ⟨M, h₁, h₀⟩ := (Based.Cells.cellPair P).exists_squareModel_of_isEmptyPolygon h x.2 y.2
    have hM := (Sutured.image_closedBall_subset_closure M.chart hdense h₁).trans hsub
    have hmem : ∀ t, M.chart.param (circlePoint t) ∈ L := fun t =>
      hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_circlePoint t).le))
    obtain ⟨-, hR⟩ := hcorner (hmem _) M.points_eq
    exact absurd (hmem _) (hrest _ (hR ▸ Multiset.mem_cons_self _ _))

end FarFloer.Signs

end
