/-
The pieces of triangles as a sequentially compact family over the families of structures.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# The pieces of triangles as a compact family

Over the families over the triangle with given paths at the vertices and given corner size, the
holomorphic triangles in the piece of level `K`, between any common points of the three tori, form
a sequentially compact family, and every holomorphic triangle lies in one of natural level.

## Main definitions and results

* `FloerAnalysis.trianglePieceSet`: the triangles of a family in a piece, over all vertices.
* `FloerAnalysis.MultiAnalyticData.isSeqCompactFamily_trianglePieceSet`: compactness.
* `FloerAnalysis.MultiAnalyticData.exists_mem_trianglePieceSet`: the pieces exhaust the triangles.
-/

open Set Filter Metric Complex Topology
open HeegaardFloer (IsNearlySymmetricPathFor torus diskExtension)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The triangles of the family `J` between common points of the sets, smooth off the vertices,
in the piece of level `K`. -/
def trianglePieceSet (Tα Tβ Tγ : Set X) (e : X → W) (K : ℝ)
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p) :
    Set C(closedBall (0 : ℂ) 1, X) :=
  {u | ∃ x ∈ Tα ∩ Tβ, ∃ y ∈ Tβ ∩ Tγ, ∃ v ∈ Tα ∩ Tγ, IsWhitneyTriangle Tα Tβ Tγ x y v u ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle ∧
    (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z I =
      J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ))) ∧
    IsPieceTriangle e x y v K u}

end General

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

include hij hjl hil in
/-- **The pieces form a compact family.** -/
theorem isSeqCompactFamily_trianglePieceSet [FiniteDimensional ℝ W] {T : ℝ}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {K : ℝ} (hK : 0 < K) :
    TR.IsSeqCompactFamily fun J :
      {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) //
        IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
          Δ.nearDiagonal Δ.metric Jab Jbc Jac T J} =>
      trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) e K J.1 := by
  intro J J' hlim u hu
  choose x hx y hy v hv hW hsm heq hp using hu
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  -- the vertices are constant along a subsequence
  have := ((he j i hij.symm).finite_inter).to_subtype
  have := ((he l j hjl.symm).finite_inter).to_subtype
  have := ((he l i hil.symm).finite_inter).to_subtype
  obtain ⟨⟨a, b, c⟩, habc⟩ : ∃ q : D.Generator i j × D.Generator j l × D.Generator i l,
      ∃ᶠ n in atTop, x n = q.1 ∧ y n = q.2.1 ∧ v n = q.2.2 := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    exact hn (⟨x n, hx n⟩, ⟨y n, hy n⟩, ⟨v n, hv n⟩) ⟨rfl, rfl, rfl⟩
  obtain ⟨σ, hσ, hσabc⟩ := extraction_of_frequently_atTop habc
  have hlim' : Tendsto (fun n => (J (σ n)).1) atTop (𝓝 J'.1) :=
    (tendsto_subtype_rng.1 hlim).comp hσ.tendsto_atTop
  -- the families as one compact family
  set F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun n => (J (σ n)).1
  have hcpt := isCompact_iff_compactSpace.1 hlim'.isCompact_insert_range
  have hF : ∀ o : ↥(insert J'.1 (range F)), IsTriangleFamily (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T
      o.1 := by
    rintro ⟨G, rfl | ⟨n, rfl⟩⟩
    exacts [J'.2, (J (σ n)).2]
  set mem : ℕ → ↥(insert J'.1 (range F)) :=
    fun n => ⟨F n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hlow := (Δ.isLocalStructureFamily_lower continuous_subtype_val hF j i).comp mem
  have hup := (Δ.isLocalStructureFamily_upper continuous_subtype_val hF l i).comp mem
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ∈ puncturedTriangle := fun hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  obtain ⟨ψ, U, hψ, hU, hUW, hUs, hUe, hUp⟩ :=
    exists_subseq_pieceTriangle (he i l hil) (he i j hij) hK (x := a.1) (y := b.1) (v := c.1)
      (P := fun n => (J (σ n)).1) (P' := J'.1)
      (fun n z hz => ((J (σ n)).2.2.1 z (hball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
      (fun z hz => (J'.2.2.1 z (hball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hup hlow
      (fun p z hz q hq => Δ.tendsto_chartCoeff_triangles (fun n => (J (σ n)).2) J'.2 hlim' p
        (g := fun w => discChart 1 (w.1 + w.2 * I))
        ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem hz.1)), by
          rw [discChart, one_mul]
          exact stripMap_notMem_vertices (re_coord_mem hz.1) fun h => hz.2
            (Prod.ext (by simpa using congrArg re h) (by simpa using congrArg im h))⟩ hq)
      (u := fun n => u (σ n))
      (fun n => by
        obtain ⟨h₁, h₂, h₃⟩ := hσabc n
        exact h₁ ▸ h₂ ▸ h₃ ▸ hW (σ n))
      (fun n => hsm (σ n)) (fun n => heq (σ n))
      (fun n => by
        obtain ⟨h₁, h₂, h₃⟩ := hσabc n
        exact h₁ ▸ h₂ ▸ h₃ ▸ hp (σ n))
  exact ⟨σ ∘ ψ, U, hσ.comp hψ, ⟨a, a.2, b, b.2, c, c.2, hUW, hUs, hUe, hUp⟩, hU⟩

include hij hjl hil in
/-- **The pieces exhaust the holomorphic triangles.** -/
theorem exists_mem_trianglePieceSet
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac) {T : ℝ}
    {J : ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) :
    ∃ k : ℕ, u ∈ trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e (k + 1) J := by
  obtain ⟨hsm, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac hJ hu
  rw [← stripForm_eq_cornerForm] at hx hv
  obtain ⟨K, hK, hp⟩ := exists_isPieceTriangle he hsm hx hy hv
  exact ⟨⌈K⌉₊, x, x.2, y, y.2, v, v.2, hu.1, hsm, hu.2.2.2,
    hp.mono hK ((Nat.le_ceil K).trans (le_add_of_nonneg_right zero_le_one))⟩

end MultiAnalyticData

end FloerAnalysis
