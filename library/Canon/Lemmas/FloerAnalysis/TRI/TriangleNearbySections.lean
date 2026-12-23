/-
Triangles of a piece near a triangle are nearby sections.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCountable
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceSection
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting

/-!
# Nearby sections in the pieces of triangles

For the families over the triangle of a Heegaard multi-diagram with its analytic data, the
triangles of a piece near a triangle of that piece are sections near its section in every chart
family, and solve the equation there.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasNearbySections_trianglePieceSet`: the property.
-/

open Set Filter Metric Complex Topology
open HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- **Nearby triangles of a piece are nearby sections.** -/
theorem hasNearbySections_trianglePieceSet {T : ℝ}
    (hup : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {K : ℝ} (hK : 0 < K) :
    HasNearbySections (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T p
      fun J => trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) e K J.1 := by
  intro J x y v u hu hs Φ Ψ V₀ W₀ ρ R h ξ₀ hξ₀ O hO
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have := firstCountableTopology_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T)
    (hJ₀ i j).1 (hJ₀ j l).1
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    hup.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hpiece : ∀ {P : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
      {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      w ∈ trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) e K P →
      IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v w → IsPieceTriangle e x y v K w := by
    rintro P w ⟨x', -, y', -, v', -, hw', -, -, hp⟩ hw
    rwa [← (hw.1 ⟨-I, by simp⟩ rfl).symm.trans (hw'.1 ⟨-I, by simp⟩ rfl),
      ← (hw.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hw'.2.1 ⟨-1, by simp⟩ rfl),
      ← (hw.2.2.1 ⟨I, by simp⟩ rfl).symm.trans (hw'.2.2.1 ⟨I, by simp⟩ rfl)] at hp
  by_contra hnot
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [Classical.not_imp] at hbad
  have hlim : Tendsto (fun n => (q n).1.1) atTop (𝓝 J.1) :=
    tendsto_subtype_rng.1 ((continuous_fst.tendsto _).comp hq)
  -- the families as one compact family
  set F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun n => (q n).1.1
  have hcpt := isCompact_iff_compactSpace.1 hlim.isCompact_insert_range
  have hF : ∀ o : ↥(insert J.1 (range F)), IsTriangleFamily (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T
      o.1 := by
    rintro ⟨G, rfl | ⟨n, rfl⟩⟩
    exacts [J.2, (q n).1.2]
  have hfamUp := (Δ.isLocalStructureFamily_upper continuous_subtype_val hF l i).comp
    fun n => ⟨F n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ∈ puncturedTriangle := fun hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  obtain ⟨ξ, hξ, hev⟩ := exists_sections_tendsto_of_pieces h hup hp' hK
    (P := F) (P' := J.1)
    (fun n z hz => ((q n).1.2.2.1 z (hball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hfamUp
    (fun a z hz c hc => Δ.tendsto_chartCoeff_triangles (fun n => (q n).1.2) J.2 hlim a
      (g := fun w => discChart 1 (w.1 + w.2 * I))
      (by rw [discChart, one_mul]; exact trianglePoint_mem hz) hc)
    (u := fun n => (q n).2) (fun n => (hbad n).2.1.1) (fun n => (hbad n).2.1.2.1)
    (fun n => (hbad n).2.1.2.2) (fun n => hpiece (hbad n).1 (hbad n).2.1.1)
    hs.1 hs.2.1 (hpiece hu hs.1) ((continuous_snd.tendsto _).comp hq) hξ₀
    (0 : EuclideanSpace ℝ (Fin 0))
  obtain ⟨n, hn, hnO⟩ := (hev.and (hξ.eventually_mem hO)).exists
  exact (hbad n).2.2 ⟨ξ n, hnO, hn.1, hn.2⟩

end MultiAnalyticData

end FloerAnalysis
