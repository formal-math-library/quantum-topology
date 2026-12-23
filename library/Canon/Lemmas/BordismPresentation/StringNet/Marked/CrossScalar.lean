import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossDim
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossPull
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegDisc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local

/-!
# A small loop round a marked point is its dimension

Where strands may be pulled across a marked point, a small loop round the point that crosses the
edge from it is pulled off this edge, and then bounds an empty disc.

## Main results

* `BordismPresentation.StringNets.eventually_crossLoop_eq_smul`: the loop is its dimension.
* `BordismPresentation.StringNets.exists_crossLoop_eq_smul`: in a square of a cell decomposition.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t a

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [IsSpherical C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {P : Set S} {N : Type*} [AddCommGroup N] [Module k N]

/-- **A small loop round a marked point is its dimension** under a linear map that does not see on
which side of the point a strand passes. -/
theorem eventually_crossLoop_eq_smul {I : Type a} {v : I → ℝ → S} {V : I → C} {i : I}
    (φ : MarkedSpace k σ P v V →ₗ[k] N) {y : Center C}
    (hφ : ∀ H H' : MarkedGraph σ P v V,
      IsPullAcross σ P y (v i 0) H.1.toGraphData H'.1.toGraphData →
        φ (markedMk k H) = φ (markedMk k H'))
    (hC : IsUnitCentral C) (hP : P.Finite) (hv : ∀ i, v i 0 ∈ P) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ univ h) (hi : h squareCentre = v i 0) {q : ℝ} (hq : 0 < q)
    (hleg : ∀ s ∈ Icc (0 : ℝ) 1,
      v i (q * s) = h (AffineMap.lineMap squareCentre (rim (5 / 8)) s)) (A : C)
    (G : MarkedGraph σ P v V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : MarkedGraph σ P v V,
      IsCrossLoop h (5 / 8) r y A G.1.toGraphData L.1.toGraphData →
        φ (markedMk k L) = PivotalCategoryB.scalarDim k A • φ (markedMk k G) := by
  filter_upwards [eventually_isPullAcross hP hd hi (hv i) hq hleg (y := y) A G]
    with r ⟨D, hD, hDP, hDG, hr⟩ L hL
  obtain ⟨l, g, p, w, δ, hg, hw, hδ, hline, hmem, hpull⟩ := hr L hL
  have hf := isLocalIn_markedClass (k := k) (σ := σ) (V := V) hP hv
  -- the loop pulled off the edge, and the other one with a vertex where the first is pulled to
  obtain ⟨H, hH, hfH⟩ := hf.exists_rimLoop_eq_smul hC hP hD hDP hDG (s := 1 / 8)
    ⟨by norm_num, by norm_num⟩ A
  obtain ⟨L', hL', hfL'⟩ := hf.exists_strandGraph (subset_univ _) L.1 hg (τ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ hw hδ hline hmem
  have hHm : IsMarkedGraph P v V H.toGraphData := by
    refine G.2.of_agreeOutside hv
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hD)).isClosed hDP ?_
    rw [hH]
    exact agreeOutside_loopData _ _ A fun t _ => mem_image_of_mem D
      (rim_mem ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1
  have hLm : IsMarkedGraph P v V L'.toGraphData := by
    refine L.2.of_agreeOutside hv isClosed_singleton (disjoint_singleton_left.2 ?_)
      (hL'.symm ▸ agreeOutside_strandData ⟨by norm_num, by norm_num⟩ (mem_singleton _))
    rw [hline _ (by simpa using hδ.le)]
    exact hg.mapsTo (openUnitSquare_subset hmem)
  have key := hφ ⟨H, hHm⟩ ⟨L', hLm⟩ (hpull L' H hL' hH)
  rw [← markedClass_of_isMarkedGraph, ← markedClass_of_isMarkedGraph] at key ⊢
  rw [← map_smul, ← hfH, key, hfL']

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Φ : Set F}

/-- **Round every marked point there is a square in which small loops are their dimensions** under a
linear map that does not see on which side of the point a strand passes. -/
theorem exists_crossLoop_eq_smul (Δ : CellDecomposition σ M base) {V : Φ → C} {f : Φ}
    (φ : MarkedSpace k σ P (markedArc Δ) V →ₗ[k] N) {y : Center C}
    (hφ : ∀ H H' : MarkedGraph σ P (markedArc Δ) V,
      IsPullAcross σ P y (markedArc Δ f 0) H.1.toGraphData H'.1.toGraphData →
        φ (markedMk k H) = φ (markedMk k H'))
    (hC : IsUnitCentral C) (hP : P.Finite) (hv : ∀ f : Φ, markedArc Δ f 0 ∈ P) (A : C) :
    ∃ (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ), IsLegSquare Δ f h time place τ q ∧
      ∀ G : MarkedGraph σ P (markedArc Δ) V, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ L : MarkedGraph σ P (markedArc Δ) V,
          IsCrossLoop h τ r y A G.1.toGraphData L.1.toGraphData →
            φ (markedMk k L) = PivotalCategoryB.scalarDim k A • φ (markedMk k G) := by
  obtain ⟨g, hg, hgp, -, q, hq, hleg⟩ := exists_disc_leg_up Δ f univ_mem
  have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      markedArc Δ f t ∈ g '' segment ℝ squareCentre (⟨1 / 2, 1⟩ : ℂ) := by
    filter_upwards [Ioc_mem_nhdsGT hq.1] with t ht
    have h1 : t / q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le hq.1.le, (div_le_one hq.1).2 ht.2⟩
    rw [← mul_div_cancel₀ t hq.1.ne', hleg _ h1, segment_eq_image_lineMap]
    exact mem_image_of_mem g (mem_image_of_mem _ h1)
  obtain ⟨a, -, ha⟩ := exists_isLegSquare_box Δ f hg hgp hup.frequently le_rfl
    (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl le_rfl one_pos (zero_add 1)
  obtain ⟨ρ, time, place, q', H⟩ := ha.exists
  exact ⟨_, time, place, 5 / 8, q', H, eventually_crossLoop_eq_smul φ hφ hC hP hv H.disc
    (H.centre.trans (markedArc_zero Δ f).symm) H.leg_place.1
    (fun s hs => H.leg s ⟨hs.1, by linarith [hs.2]⟩) A⟩

end BordismPresentation.StringNets
