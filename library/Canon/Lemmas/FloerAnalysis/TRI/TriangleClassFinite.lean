/-
Finitely many classes of bounded multiplicity contain holomorphic triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# The classes of holomorphic triangles

The energy of a holomorphic triangle is bounded by the multiplicities of its class at the marked
points.  A sequence of triangles with bounded energy has a subsequence with one class, so only
finitely many classes that avoid the basepoints and have multiplicities under a bound contain
holomorphic triangles (Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_triangleClasses`: the finiteness.
* `FloerAnalysis.MultiAnalyticData.multiplicity_nonneg_of_trianglePoint`: positivity, as the
  counts of the restricted classes take it.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open FamilySpace (Family)

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A class with a holomorphic triangle is non-negative at the marked points. -/
theorem multiplicity_nonneg_of_trianglePoint
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (ψ : D.TriClass x y v)
    (h : Nonempty ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) :
    ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m := fun q hq _ hm =>
  h.elim fun u =>
    (Δ.multiplicity_nonneg_of_triangle hfam u.2 (Δ.marked_finite_and_off.2 q hq) hm).1

variable (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
  fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include G in
/-- **Finitely many classes.**  Under each bound on the multiplicities at the marked points only
finitely many classes that avoid the basepoints contain holomorphic triangles. -/
theorem finite_triangleClasses (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (b : ℕ) :
    {ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
      Nonempty ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) ∧
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ)}.Finite := by
  by_contra hinf
  have ψ := Set.Infinite.natEmbedding _ hinf
  choose hfree u hb using fun k => (ψ k).2
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle G hab hbc hac hfam
  obtain ⟨φ, x', y', v', c₀, U, hφ, -, hR⟩ := Δ.exists_subseq_triangle_breaking G hij hjl hil
    (J := fun _ => J) (fun _ => hfam) hfam tendsto_const_nhds hab hbc hac hfree
    (fun k => (u k).some.2) (A := C * b) fun k => by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact hC x y v _ _ (u k).some.2
        (Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac hfam (u k).some.2) b (hb k)
  obtain ⟨-, c, -, hev, -⟩ := hR (fun _ _ _ _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact (hφ (Nat.lt_succ_self N)).ne
    (ψ.injective (Subtype.ext ((hN N le_rfl).trans (hN (N + 1) N.le_succ).symm)))

end FloerAnalysis.MultiAnalyticData
