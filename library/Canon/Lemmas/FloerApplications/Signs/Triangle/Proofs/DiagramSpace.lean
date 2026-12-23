/-
The spaces of triangles of a diagram as spaces with coordinates of sign one.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# The triangles of a diagram of index one

In the metric pulled back by an embedding the triangles of a class of a family of a diagram are a
space of triangles, and where the family is regular and the class has index one the coordinates of
sign one orient them.

## Main results

* `FarFloer.Signs.isTriangleSetting_family`: a triangle family is a setting at all vertices.
* `FarFloer.Signs.isTriangleSpace_triangleModuli`: the triangles of a class are a space.
* `FarFloer.Signs.exists_section_triangleModuli`: small readings give a section.
* `FarFloer.Signs.isOrientingFamily_triangleModuli`: the orientation.
-/

open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hfam : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace N.Surface N.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
    (torus (range ∘ N.curve a)) e)
  {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}

include hij hjl hab hbc hac hfam he

omit [FiniteDimensional ℝ W] in
/-- **A triangle family of a diagram is a setting** at every three vertices. -/
theorem isTriangleSetting_family :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsTriangleSetting (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 y.1 v.1 Jab Jbc Jac K :=
  letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  isTriangleSetting_of_ends x.2 y.2 v.2 hab.1 hbc.1 hac.1 hfam.1
    (fun z hz => (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
    hfam.2.2.1 hfam.2.2.2.1 hfam.2.2.2.2 fun _ _ _ _ _ _ hc =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc ⟨K, hfam⟩ 0

include hil hp hp'

/-- **The triangles of a class** are a space of triangles. -/
theorem isTriangleSpace_triangleModuli (c : N.TriClass x y v) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsTriangleSpace p K c (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)) :=
  letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  isTriangleSpace_subtype (fun _ hu => ⟨hu.1, hu.2.1⟩)
    (fun _ hu => Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hab hbc hac hu)
    (fun z hz => (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
    (fun _ _ _ _ _ _ hc _ hu _ hξ =>
      rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc hac hfam hu hc hξ)
    fun _ _ _ _ _ _ hc _ hu _ hξ _ hO =>
      Δ.eventually_exists_section (J := ⟨K, hfam⟩) hij hjl hil hab hbc hac he hp hp'
        (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
        (Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) hc hu hξ hO

omit hp in
/-- A triangle of the class with small readings in a chart family is a section of it. -/
theorem exists_section_triangleModuli {c : N.TriClass x y v}
    {Φ : (ℝ × ℝ) × (Fin N.d → ℂ) → SymmetricProductSpace N.Surface N.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace N.Surface N.d → Fin N.d → ℂ}
    {V₀ : Set ((ℝ × ℝ) × (Fin N.d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace N.Surface N.d)} {ρ R : ℝ}
    (hc : IsTriangleChart (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R)
    (a : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c) {r : ℝ} (hr : r < ρ)
    (hread : ∀ q ∈ FloerAnalysis.triangleStrip,
      (q, stripForm a.1 q) ∈ W₀ ∧ ‖Ψ (q, stripForm a.1 q)‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections N.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) a.1 := by
  obtain ⟨n, x', -, y', -, v', -, hW', -, -, hpiece⟩ := Δ.exists_mem_trianglePieceSet hij hjl hil
    hab hbc hac hfam (he j i hij.symm).contMDiff a.2
  obtain ⟨hW, hsm, -⟩ :=
    Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hab hbc hac a.2
  obtain rfl : x' = x.1 := (hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hW.1 _ rfl)
  obtain rfl : y' = y.1 := (hW'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hW.2.1 _ rfl)
  obtain rfl : v' = v.1 := (hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hW.2.2.1 _ rfl)
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans (hread ((1 / 2 : ℝ), 0) ⟨⟨by norm_num, trivial⟩, by simp⟩).2
  exact (exists_smallSection_triangle (he j i hij.symm) hc hp' hW hsm (by positivity) hpiece hr0 hr
    hread).imp fun _ h => h.1

/-- **The coordinates of sign one orient the triangles** of a class of index one of a regular
family, in the metric pulled back by an embedding. -/
theorem isOrientingFamily_triangleModuli
    {𝒥ab 𝒥bc 𝒥ac :
      Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (hK : K ∈ 𝒦)
    (hreg : HasRegularTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) p K)
    (c : N.TriClass x y v)
    (hindex : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c 1) :
    letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    GLUB.IsOrientingFamily (positiveTriangleCoordinates o p K c
      (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d))) := by
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  refine isOrientingFamily_positiveTriangleCoordinates
    (isTriangleSetting_family Δ hij hjl hab hbc hac hfam he)
    (isTriangleSpace_triangleModuli Δ hij hjl hil hp hp' hab hbc hac hfam he c) hK hp hp' fun u =>
      exists_regular_chart (isTriangleSetting_family Δ hij hjl hab hbc hac hfam he) hp hp'
        (hreg x.1 y.1 v.1 c u.1 u.2) fun Φ Ψ V₀ W₀ ρ R hc ξ hξ => ?_
  have hsm := Δ.isSmoothTriangle_of_mem (J := ⟨K, hfam⟩) hij hjl hil hab hbc hac u.2
  exact Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T ⟨K, hfam⟩ x.1 y.1 v.1 u.1 hsm
    u.2.1 1 (u.2.2.1.symm ▸ hindex) Φ Ψ V₀ W₀ ρ R hc ξ hξ

end FarFloer.Signs

end
