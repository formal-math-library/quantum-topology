/-
Classes of a diagram of a knot in the three-sphere with one pair of basepoints.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.DiagramJoined
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.DiagramSpan
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid

/-!
# Classes of a knot diagram with one basepoint

In the three-sphere the circles span the loops of the surface, so two generators of a diagram of
a knot with one pair of basepoints are joined by a class; and the diagram has no periodic domain,
so a class is determined in domain and index by its multiplicity at the basepoint.

## Main results

* `FloerAnalysis.PointedDiagram.eqOn_of_isKnotDiagramOf`: one domain for one value at `w`.
* `FloerAnalysis.PointedDiagram.isMaslovIndex_eq_of_isKnotDiagramOf`: one index.
* `FloerAnalysis.PointedDiagram.exists_class_of_isKnotDiagramOf`: the classes, with their index.
-/

open Set Metric HeegaardFloer Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram} {z : Fin D.k → D.Surface}

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- With one pair of basepoints, two classes with the same ends and the same multiplicity at the
basepoint have one domain. -/
theorem eqOn_of_isKnotDiagramOf (hk : D.k = 1) (h : D.IsKnotDiagramOf o z K)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') (hw : ∀ m, f (D.w m) = f' (D.w m)) :
    EqOn f f' (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun p hp => by
  have hper := D.isPeriodicDomain_sub hf hf' hw
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hz : ∀ i, (f' - f) (z i) = 0 := fun i => by
    rw [← Fintype.sum_subsingleton (fun j => (f' - f) (z j)) i]
    exact Diag.sum_eq_zero_of_isKnotDiagramOf Diag.isNull_sphere_three h hper
  exact (sub_eq_zero.1
    (Diag.eq_zero_of_isKnotDiagramOf Diag.isNull_sphere_three h hper hz p hp)).symm

/-- With one pair of basepoints, two classes with the same ends and the same multiplicity at the
basepoint have one Maslov index. -/
theorem isMaslovIndex_eq_of_isKnotDiagramOf (hk : D.k = 1) (h : D.IsKnotDiagramOf o z K)
    {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') (hw : ∀ m, f (D.w m) = f' (D.w m))
    {μ μ' : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ') : μ = μ' := by
  have h' := (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ').2.2 μ' f
    hμ' (hf'.congr (eqOn_of_isKnotDiagramOf hk h hf hf' hw).symm)
  exact_mod_cast
    ((existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 μ f hμ hf).trans h'.symm

/-- Two generators are joined by a class with a Maslov index and one multiplicity at the basepoint,
zero when each family has two circles or more.  With one circle in each family a torus has one
class between two generators and its multiplicity can be non-zero. -/
theorem exists_class_of_isKnotDiagramOf (h : D.IsKnotDiagramOf o z K) (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (c μ : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ (∀ m, f (D.w m) = c) ∧
        (2 ≤ D.d → c = 0) := by
  obtain ⟨H₁, H₂, ι, hι, -⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hspan := IsDiagramOf.degree_eq_sum (D := D) (o := o) ⟨H₁, H₂, ι, hι⟩
  obtain ⟨φ, f, c, hf, hc⟩ := exists_isDomain_of_span hspan x y
  rcases Nat.lt_or_ge D.d 2 with hd | hd
  · obtain ⟨μ, hμ, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).1
    exact ⟨φ, f, c, μ, hf, hμ, hc, fun h => absurd h (by omega)⟩
  · obtain ⟨ψ, g, hg, hgw⟩ := exists_isDomain_apply_w hd φ fun _ => 0
    obtain ⟨μ, hμ, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ).1
    exact ⟨ψ, g, 0, μ, hg, hμ, hgw, fun _ => rfl⟩

end FloerAnalysis.PointedDiagram
