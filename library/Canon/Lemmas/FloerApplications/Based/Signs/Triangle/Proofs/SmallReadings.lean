/-
Lemmas only: members of a based regular family with small readings have sections.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.DiagramSpace
import Canon.Lemmas.FloerApplications.Based.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts

/-!
# Small readings have sections, for based multi-diagrams

A holomorphic triangle of a regular family is smooth off the vertices and lies in a piece.  So
where its readings in a chart family of its class stay below some bound under the radius it is a
section of that family, as the approximations along a neck ask.

## Main results

* `FarFloer.Based.exists_section_of_readings`: the sections.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp' hJij hJjl hJil hK

/-- **Small readings have sections.**  A triangle of a regular family whose readings in a chart
family of its class are at most some bound below the radius is a section of the family. -/
theorem exists_section_of_readings {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (c : D.TriClass x y v)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R)
    (a : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c) {r : ℝ} (hr : r < ρ)
    (hread : ∀ q ∈ triangleStrip,
      (q, stripForm a.1 q) ∈ W ∧ ‖Ψ (q, stripForm a.1 q)‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) a.1 := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨hsm, K', hK', hpc⟩ := Δ.exists_isPieceTriangle_of_mem hij hjl hil hJij.path hJjl.path
    hJil.path (he i l hil) hfam a.2
  obtain ⟨ξ, hξ, -⟩ := exists_smallSection_triangle (he i l hil) hΦ hp' a.2.fst hsm hK' hpc
    (le_max_right r 0) (max_lt hr hΦ.radius_pos)
    fun q hq => ⟨(hread q hq).1, (hread q hq).2.trans (le_max_left r 0)⟩
  exact ⟨ξ, hξ⟩

end FarFloer.Based

end
