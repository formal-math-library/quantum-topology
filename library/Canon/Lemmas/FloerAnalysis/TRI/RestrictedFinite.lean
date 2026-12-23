/-
The counted holomorphic triangles of a selection are finitely many.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassFinite
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite

/-!
# Finitely many counted triangles

When the non-negative selected classes have bounded multiplicities at the marked points, the
selected holomorphic triangles of index at most zero are finitely many: finitely many classes
under each bound carry triangles, and each carries finitely many when the triangles are cut out
transversally (Ozsváth and Szabó, Theorem 8.12).

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_trianglePoints_triangleModuli`: the finiteness.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.MultiAnalyticData

open FamilySpace (Family)

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop} {μ : ℤ}

include Δ in
/-- **The counted triangles of a family are finitely many**: when the non-negative selected
classes have bounded multiplicities, the paths at the vertices have no discs of index below one,
the family has no triangles of negative index and those of index zero are isolated. -/
theorem finite_trianglePoints_triangleModuli (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (hdab : D.HasPositiveDiscs i j Jab) (hdbc : D.HasPositiveDiscs j l Jbc)
    (hdac : D.HasPositiveDiscs i l Jac)
    (hneg : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v) (ν : ℤ),
      IsWFreeTriangle D.w k → ν < 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k ν →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k = ∅)
    (hμ : μ ≤ 0) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (hiso : ∀ k : D.TriClass x y v, IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ →
      S x y v k → DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k))
    (hbound : ∃ b : ℕ, ∀ ψ : D.TriClass x y v, IsWFreeTriangle D.w ψ → S x y v ψ →
      (∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ)) :
    Finite (D.TrianglePoints S μ
      (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) x y v) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  exact Δ.finite_trianglePoints x y v hbound
    (fun ψ h => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ h)
    (fun b => (Δ.finite_triangleClasses G hij hjl hil hab hbc hac hfam x y v b).subset
      fun ψ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
    fun ψ hw hi hS => (Δ.finite_triangleModuli hij hjl hil hfam hab hbc hac hdab hdbc hdac hneg hw
      hμ hi (hiso ψ hw hi hS)).to_subtype

end FloerAnalysis.MultiAnalyticData
