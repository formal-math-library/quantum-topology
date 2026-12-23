/-
The spaces of triangles of a path of families, class by class.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyFinite
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli

/-!
# The triangles of a path by index

Let a path of families over the triangle be regular: in every chart family the equation in time
and section has derivative onto at each pair of a time and a triangle.  Then no pair has a class
of index below minus one, those of index minus one are isolated and those of index zero form a
curve.  If the path is, outside the interval from `0` to `1`, one of two families without
triangles of negative index, the pairs of index minus one lie strictly inside and are finitely
many (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.neg_one_le_index_of_mem_path`: the bound on the index.
* `FloerAnalysis.MultiAnalyticData.exists_realChart_path`: the curve in index zero.
* `FloerAnalysis.MultiAnalyticData.discreteTopology_pathModuli`: isolation in index minus one.
* `FloerAnalysis.MultiAnalyticData.finite_pathTrianglePoints`: finiteness.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
  (hHc : Continuous H)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}

include hij hjl hil hab hbc hac hH hp' in
/-- Each pair has a section in some chart family. -/
theorem exists_sectionChart_path (a : pathModuli H k) :
    ∃ Φ Ψ V₀ W₀ ρ R, IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R ∧
      ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨hsm, K, hK, hpc⟩ :=
    Δ.exists_isPieceTriangle_of_mem hij hjl hil hab hbc hac (he i l hil) (hH a.1.1) a.2
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ, -⟩ := Δ.exists_sectionChart_triangle hij hjl hil hac
    (he i l hil) hp' a.2.fst hsm hK hpc
  exact ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ⟩

variable {μ : ℤ}
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ)
  (hreg : ∀ a : pathModuli H k, ∀ Φ Ψ V₀ W₀ ρ R,
    IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R →
    ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
        (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (a.1.1, ξ)))

private theorem neg_one_le_of_eq_add {n m : ℕ} {ν μ : ℤ} (h : (n : ℤ) = ν + m) (hν : ν = μ)
    (hm : m = 1) : -1 ≤ μ := by omega

include hij hjl hil hab hbc hac hH hHs hp hp' hfred hindex hμ hreg in
/-- The class of a pair of a regular path has index at least minus one. -/
theorem neg_one_le_index_of_mem_path (a : pathModuli H k) : -1 ≤ μ := by
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ⟩ :=
    Δ.exists_sectionChart_path (p := p) hij hjl hil hab hbc hac hH hp' a
  have hI := Δ.isFredholm_fderiv_path hij hjl hil hab hbc hac hH hHs hp hp' hfred hindex
    hμ a.2 h hξ
  exact neg_one_le_of_eq_add (finrank_ker_of_surjective _ (hreg a _ _ _ _ _ _ h ξ hξ) hI.1).2 hI.2
    (Module.finrank_self ℝ)

include hij hjl hil hab hbc hac hH hHs hHc hp hp' hfred hindex hμ hreg in
/-- **The pairs of index zero form a curve.** -/
theorem exists_realChart_path (h0 : μ = 0) (a : pathModuli H k) :
    ∃ c : OpenPartialHomeomorph (pathModuli H k) ℝ, a ∈ c.source := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ⟩ :=
    Δ.exists_sectionChart_path (p := p) hij hjl hil hab hbc hac hH hp' a
  obtain ⟨c, hc⟩ := Δ.exists_chart_path hij hjl hil hab hbc hac (he i l hil) hH hHs hHc hp hp'
    hfred hindex hμ (n := 1) (by simp [h0]) h a hξ (hreg a _ _ _ _ _ _ h ξ hξ)
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)
  exact ⟨c.trans φ.toOpenPartialHomeomorph, by simpa using hc⟩

include hij hjl hil hab hbc hac hH hHs hHc hp hp' hfred hindex hμ hreg in
/-- **The pairs of index minus one are isolated.** -/
theorem discreteTopology_pathModuli (h1 : μ = -1) : DiscreteTopology (pathModuli H k) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun a => ?_
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, h, ξ, hξ⟩ :=
    Δ.exists_sectionChart_path (p := p) hij hjl hil hab hbc hac hH hp' a
  obtain ⟨c, hc⟩ := Δ.exists_chart_path hij hjl hil hab hbc hac (he i l hil) hH hHs hHc hp hp'
    hfred hindex hμ (n := 0) (by simp [h1]) h a hξ (hreg a _ _ _ _ _ _ h ξ hξ)
  have : c.source = {a} := eq_singleton_iff_unique_mem.2
    ⟨hc, fun _ hb => c.injOn hb hc (Subsingleton.elim _ _)⟩
  exact this ▸ c.open_source

omit hμ hreg

variable
  (hregular : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ), IsWFreeTriangle D.w ψ → μ ≤ 0 →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    ∀ a : pathModuli H ψ, ∀ Φ Ψ V₀ W₀ ρ R,
      IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
          (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (a.1.1, ξ)))
  {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH₀ : ∀ τ ≤ 0, EqOn (H τ) K (ball 0 1)) (hH₁ : ∀ τ, 1 ≤ τ → EqOn (H τ) K' (ball 0 1))
  (hneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ), IsWFreeTriangle D.w ψ → μ < 0 →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ = ∅ ∧ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' ψ = ∅)

include hH₀ hH₁ hneg in
/-- The times of the pairs of negative index lie strictly inside the interval. -/
theorem time_mem_Ioo_of_index_neg {ψ : D.TriClass x y v} (hfree : IsWFreeTriangle D.w ψ)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    (hlt : μ < 0) (a : pathModuli H ψ) : a.1.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hK, hK'⟩ := hneg x y v ψ μ hfree hlt hμ
  constructor <;> refine lt_of_not_ge fun hle => ?_
  · exact hK.subset ((triangleModuli_congr (hH₀ _ hle) ψ).subset a.2)
  · exact hK'.subset ((triangleModuli_congr (hH₁ _ hle) ψ).subset a.2)

include hij hjl hil hab hbc hac hH hHs hHc hp hp' hfred hindex hregular hH₀ hH₁ hneg in
/-- **The pairs of index minus one are finitely many.** -/
theorem finite_pathTrianglePoints (hadm : D.IsAdmissible) (hdab : D.HasPositiveDiscs i j Jab)
    (hdbc : D.HasPositiveDiscs j l Jbc) (hdac : D.HasPositiveDiscs i l Jac)
    {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop}
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Finite (D.TrianglePoints S (-1) (fun _ _ _ ψ => ↥(pathModuli H ψ)) x y v) := by
  refine Δ.finite_pathPoints hadm hij hjl hil hHc hH hab hbc hac hdab hdbc hdac 0 1
    (fun τ x y v ψ μ hfree hlow hμ => eq_empty_of_forall_notMem fun u hu => ?_)
    (fun x y v ψ hfree hμ => Δ.discreteTopology_pathModuli hij hjl hil hab hbc hac hH hHs hHc hp
      hp' hfred hindex hμ (hregular x y v ψ _ hfree (by norm_num) hμ) rfl) x y v
  rcases hlow with hlow | ⟨rfl, hτ⟩
  · have := Δ.neg_one_le_index_of_mem_path hij hjl hil hab hbc hac hH hHs hp hp' hfred hindex hμ
      (hregular x y v ψ μ hfree (by omega) hμ) ⟨(τ, u), hu⟩
    omega
  · exact hτ (Ioo_subset_Icc_self (time_mem_Ioo_of_index_neg hH₀ hH₁ hneg hfree hμ (by norm_num)
      ⟨(τ, u), hu⟩))

end FloerAnalysis.MultiAnalyticData
