/-
Tests of Heegaard diagrams on surfaces.
-/
import Canon.Export.Surgery.SurfaceDiagram
import Canon.Lemmas.Export.Surgery.TorusSystems
import Canon.Lemmas.Surface.TypeGenus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tests for `Export.IsSurfaceDiagram`

* on the flat torus one row, one column and a point off both form the diagram of genus one with
  one basepoint; two opposite rows, two opposite columns and two points in diagonally opposite
  squares form one with two basepoints;
* the same circles with both points over the same half of the rows form none, and neither do the
  rows taken twice, since a family is not transverse to itself;
* the basepoints of a diagram are distinct, and there is at least one; on the torus the genus is
  one;
* a diagram has all the properties that `Manifold3.IsPointedHeegaardDiagram` asks on the surface
  itself, that is, apart from the splitting and the discs in the handlebodies.
-/

namespace Export.SurfaceDiagramTests

open Set Manifold Manifold3 TorusSystem
open scoped Manifold ContDiff Real

noncomputable section

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Two opposite rows, two opposite columns and two points in diagonally opposite squares form a
diagram of genus one with two basepoints. -/
theorem isSurfaceDiagram_torus_two :
    IsSurfaceDiagram (FlatTorus.orientation 2) 1 2 rows cols
      (points !₂[1 / 4, 1 / 4] !₂[3 / 4, 3 / 4]) := by
  refine ⟨isOfType_flatTorus, two_pos, isSmoothEmbedding_rows, isSmoothEmbedding_cols,
    rows_disjoint, cols_disjoint, fun p hp => ?_, fun i => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, rfl⟩ := FlatTorus.proj_surjective p
    rw [rows, cols, circleSet_rows, circleSet_cols, mem_inter_iff, mem_ofPred_eq,
      mem_ofPred_eq] at hp
    refine ⟨squareChart q, squareChart_mem_maximalAtlas q,
      fun x hx => squareChart_preservesAt q hx, squareChart_target q, ?_, ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · exact squareChart_source q ▸ ⟨0, squareMap_zero q⟩
    · exact squareMap_zero q ▸ squareChart_apply q 0
    · obtain ⟨u, rfl⟩ := squareChart_source q ▸ hx
      rw [squareChart_apply, rows, circleSet_rows, mem_ofPred_eq]
      exact side_squareMap_eq_zero_iff 1 q u hp.1
    · obtain ⟨u, rfl⟩ := squareChart_source q ▸ hx
      rw [squareChart_apply, cols, circleSet_cols, mem_ofPred_eq]
      exact side_squareMap_eq_zero_iff 0 q u hp.2
  · rw [rows, cols, circleSet_rows, circleSet_cols, mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or]
    fin_cases i <;> exact ⟨side_quarters_ne 1 _ (by simp), side_quarters_ne 0 _ (by simp)⟩
  · rw [rows, circleSet_rows] at hx ⊢
    exact existsUnique_mem_component 1 (w := ![!₂[1 / 4, 1 / 4], !₂[3 / 4, 3 / 4]])
      ⟨by simp, by simp; norm_num⟩ ⟨by simp; norm_num, by simp; norm_num⟩ hx
  · rw [cols, circleSet_cols] at hx ⊢
    exact existsUnique_mem_component 0 (w := ![!₂[1 / 4, 1 / 4], !₂[3 / 4, 3 / 4]])
      ⟨by simp, by simp; norm_num⟩ ⟨by simp; norm_num, by simp; norm_num⟩ hx

/-- With both points in one piece cut out by the rows there is no diagram. -/
theorem not_isSurfaceDiagram_one_piece :
    ¬ IsSurfaceDiagram (FlatTorus.orientation 2) 1 2 rows cols
      (points !₂[1 / 4, 1 / 4] !₂[3 / 4, 1 / 4]) := fun h => by
  have hsub : FlatTorus.proj '' {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Ioo (0 : ℝ) (0 + 1 / 2)} ⊆
      (circleSet rows)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [rows, circleSet_rows, mem_compl_iff, mem_ofPred_eq, side_proj]
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1, Real.pi_pos])
      (by nlinarith [hx.2, Real.pi_pos])).ne'
  have hmem : ∀ i, points !₂[1 / 4, 1 / 4] !₂[3 / 4, 1 / 4] i ∈
      FlatTorus.proj '' {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Ioo (0 : ℝ) (0 + 1 / 2)} := fun i => by
    refine mem_image_of_mem _ ?_
    fin_cases i <;> simp <;> norm_num
  obtain ⟨j, -, hj⟩ := h.alpha_component _ (hsub (hmem 0))
  have hC := fun i => (isPreconnected_strip 1 0).subset_connectedComponentIn (hmem 0) hsub (hmem i)
  exact absurd ((hj 0 (hC 0)).trans (hj 1 (hC 1)).symm) (by decide)

/-- The rows taken twice form no diagram: a family of circles is not transverse to itself. -/
theorem not_isSurfaceDiagram_self :
    ¬ IsSurfaceDiagram (FlatTorus.orientation 2) 1 2 rows rows
      (points !₂[1 / 4, 1 / 4] !₂[3 / 4, 3 / 4]) := fun h => by
  have h0 : FlatTorus.proj (0 : E2) ∈ circleSet rows := by
    rw [rows, circleSet_rows, mem_ofPred_eq, side_proj]
    simp
  obtain ⟨c, -, -, hct, -, -, ha, hb⟩ := h.transverse _ ⟨h0, h0⟩
  have hs : c.symm !₂[1, 0] ∈ c.source := c.map_target (hct ▸ mem_univ _)
  have he : c (c.symm !₂[1, 0]) = !₂[(1 : ℝ), 0] := c.right_inv (hct ▸ mem_univ _)
  have h1 := (hb _ hs).1 ((ha _ hs).2 (by rw [he]; simp))
  rw [he] at h1
  simp at h1

/-- One row, one column and a point off both form the diagram of genus one with one basepoint. -/
theorem isSurfaceDiagram_torus_one :
    IsSurfaceDiagram (FlatTorus.orientation 2) 1 1 (fun _ => row 0) (fun _ => col 0)
      (fun _ => FlatTorus.proj !₂[1 / 2, 1 / 2]) := by
  have hR : circleSet (fun _ : Fin (1 + 1 - 1) => row 0) = range (row 0) := by
    ext q
    simp only [circleSet, mem_iUnion]
    exact ⟨fun ⟨_, hi⟩ => hi, fun hq => ⟨0, hq⟩⟩
  have hC : circleSet (fun _ : Fin (1 + 1 - 1) => col 0) = range (col 0) := by
    ext q
    simp only [circleSet, mem_iUnion]
    exact ⟨fun ⟨_, hi⟩ => hi, fun hq => ⟨0, hq⟩⟩
  have hnot : ∀ n : ℤ, (1 / 2 : ℝ) ≠ 0 + n := fun n hn => by
    have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  refine ⟨isOfType_flatTorus, one_pos, fun _ => isSmoothEmbedding_row 0,
    fun _ => isSmoothEmbedding_col 0, ?_, ?_, fun p hp => ?_, fun i => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  · exact fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  · obtain ⟨q, rfl⟩ := FlatTorus.proj_surjective p
    rw [hR, hC, mem_inter_iff, mem_range_row_iff, mem_range_col_iff] at hp
    obtain ⟨⟨n, hn⟩, m, hm⟩ := hp
    have hq : FlatTorus.proj (0 : E2) = FlatTorus.proj q := FlatTorus.proj_eq_proj_iff.2 fun i => by
      fin_cases i
      · exact ⟨m, by simp [hm]⟩
      · exact ⟨n, by simp [hn]⟩
    rw [← hq, hR, hC]
    refine ⟨squareChart 0, squareChart_mem_maximalAtlas 0,
      fun x hx => squareChart_preservesAt 0 hx, squareChart_target 0, ?_, ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · exact squareChart_source (0 : E2) ▸ ⟨0, squareMap_zero 0⟩
    · exact squareMap_zero (0 : E2) ▸ squareChart_apply 0 0
    · obtain ⟨u, rfl⟩ := squareChart_source (0 : E2) ▸ hx
      rw [squareChart_apply]
      simpa using squareMap_mem_row_iff 0 u (d := 0) (by norm_num)
    · obtain ⟨u, rfl⟩ := squareChart_source (0 : E2) ▸ hx
      rw [squareChart_apply]
      simpa using squareMap_mem_col_iff 0 u
  · rw [hR, hC, mem_union, mem_range_row_iff, mem_range_col_iff, not_or]
    exact ⟨fun ⟨n, hn⟩ => hnot n (by simpa using hn), fun ⟨n, hn⟩ => hnot n (by simpa using hn)⟩
  · rw [hR] at hx ⊢
    refine ⟨0, ?_, fun i _ => Subsingleton.elim (α := Fin 1) i 0⟩
    obtain ⟨a, rfl⟩ := FlatTorus.proj_surjective x
    refine mem_component_compl 1 hx (mem_range_row_iff 0) ?_
    exact fun ⟨n, hn⟩ => hnot n (by simpa using hn)
  · rw [hC] at hx ⊢
    refine ⟨0, ?_, fun i _ => Subsingleton.elim (α := Fin 1) i 0⟩
    obtain ⟨a, rfl⟩ := FlatTorus.proj_surjective x
    refine mem_component_compl 0 hx (mem_range_col_iff 0) ?_
    exact fun ⟨n, hn⟩ => hnot n (by simpa using hn)

/-- The torus has no diagram of genus zero, say without circles. -/
theorem not_isSurfaceDiagram_genus_zero :
    ¬ IsSurfaceDiagram (FlatTorus.orientation 2) 0 1 (fun _ => row 0) (fun _ => col 0)
      (fun _ => FlatTorus.proj !₂[1 / 2, 1 / 2]) := fun h =>
  absurd (Surface.IsOfType.genus_unique h.isOfType isOfType_flatTorus) zero_ne_one

/-- The basepoints of a diagram are distinct. -/
theorem injective_basepoint {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {g k : ℕ} {α β : Fin (g + k - 1) → Circle → S}
    {w : Fin k → S} (h : IsSurfaceDiagram o g k α β w) : Function.Injective w := fun i j hij => by
  have hi : w i ∈ (circleSet α)ᶜ := fun hm => h.basepoint_notMem i (Or.inl hm)
  obtain ⟨l, -, hl⟩ := h.alpha_component (w i) hi
  have hj : w j ∈ connectedComponentIn (circleSet α)ᶜ (w i) :=
    Eq.mp (congrArg (· ∈ connectedComponentIn (circleSet α)ᶜ (w i)) hij)
      (mem_connectedComponentIn hi)
  exact (hl i (mem_connectedComponentIn hi)).trans (hl j hj).symm

/-- Link with pointed Heegaard diagrams: on the whole surface in place of a Heegaard surface a
diagram has every property asked there that does not mention the handlebodies. -/
theorem link_pointedHeegaardDiagram {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {g k : ℕ} {α β : Fin (g + k - 1) → Circle → S}
    {w : Fin k → S} (h : IsSurfaceDiagram o g k α β w) :
    (∀ i, Topology.IsEmbedding (α i)) ∧ (∀ i, Topology.IsEmbedding (β i)) ∧
      (∀ p ∈ circleSet α ∩ circleSet β,
        ∃ c, IsCrossingChart (univ : Set S) (circleSet α) (circleSet β) p c) ∧
      0 < k ∧ Function.Injective w ∧
      (∀ i, w i ∈ univ \ (circleSet α ∪ circleSet β)) ∧
      (∀ x ∈ univ \ circleSet α,
        ∃! i, w i ∈ connectedComponentIn (univ \ circleSet α) x) ∧
      ∀ x ∈ univ \ circleSet β,
        ∃! i, w i ∈ connectedComponentIn (univ \ circleSet β) x := by
  refine ⟨fun i => (h.alpha_isSmoothEmbedding i).isEmbedding,
    fun i => (h.beta_isSmoothEmbedding i).isEmbedding, fun p hp => ?_, h.basepoint_pos,
    injective_basepoint h, fun i => ⟨trivial, h.basepoint_notMem i⟩, ?_, ?_⟩
  · obtain ⟨c, -, -, hct, hps, hp0, hα, hβ⟩ := h.transverse p hp
    let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
    refine ⟨(Homeomorph.Set.univ S).toOpenPartialHomeomorph.trans
      ((c.transHomeomorph e).trans OpenPartialHomeomorph.univUnitBall), ?_, ?_, fun z hz => ?_⟩
    · ext z
      simp [hct, e, OpenPartialHomeomorph.univUnitBall]
    · simp [e, OpenPartialHomeomorph.univUnitBall_symm_apply_zero, ← hp0, c.left_inv hps]
    · have hq : ∀ q, c.symm q ∈ c.source ∧ c (c.symm q) = q := fun q =>
        ⟨c.map_target (hct ▸ mem_univ q), c.right_inv (hct ▸ mem_univ q)⟩
      obtain ⟨hs, he⟩ := hq (e.symm (OpenPartialHomeomorph.univUnitBall.symm z))
      have hpos : 0 < (√(1 - ‖z‖ ^ 2))⁻¹ := by
        have : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
        have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        positivity
      constructor
      · refine (hα _ hs).trans ?_
        rw [he]
        simp [e, OpenPartialHomeomorph.univUnitBall, hpos.ne']
      · refine (hβ _ hs).trans ?_
        rw [he]
        simp [e, OpenPartialHomeomorph.univUnitBall, hpos.ne']
  · simpa [← compl_eq_univ_sdiff] using h.alpha_component
  · simpa [← compl_eq_univ_sdiff] using h.beta_component

/-- A diagram has a basepoint. -/
theorem not_isSurfaceDiagram_no_basepoint {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (g : ℕ) (α β : Fin (g + 0 - 1) → Circle → S)
    (w : Fin 0 → S) : ¬ IsSurfaceDiagram o g 0 α β w := fun h =>
  absurd h.basepoint_pos (lt_irrefl 0)

end

end Export.SurfaceDiagramTests
