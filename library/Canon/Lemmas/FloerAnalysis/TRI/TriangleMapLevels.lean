/-
The entries of the triangle map, and that it does not raise compatible levels.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TRI.LevelBounds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# The triangle map and levels

The entry of the triangle map at three generators is the number of rigid triangles connecting
them, modulo two.  A holomorphic triangle has non-negative multiplicities, so in a multi-diagram
the triangle map of every family over the triangle does not raise compatible levels.

## Main results

* `FloerAnalysis.triangleMap_single_tmul_single_apply`: the entries.
* `FloerAnalysis.MultiAnalyticData.doesNotRaiseLevel_triangleMap`: levels are not raised.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis

/-- **The entries of the triangle map.**  With finitely many outputs the entry at three
generators is the number of their rigid triangles modulo two. -/
theorem triangleMap_single_tmul_single_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} (a b c : Fin d → Set S) (w : Fin k → S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) :
    triangleMap a b c w J (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      ((rigidTriangles a b c w J x y v).ncard : ZMod 2) := by
  classical
  have := Fintype.ofFinite ↥(torus a ∩ torus c)
  rw [triangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single v (fun v' _ hv' => Finsupp.single_eq_of_ne' hv')
      fun hv => absurd (Finset.mem_univ v) hv, Finsupp.single_eq_same]

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {z : Finset D.Surface}
  {A : ∀ i j, D.Generator i j → ℚ} {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **The triangle map does not raise compatible levels.** -/
theorem doesNotRaiseLevel_triangleMap (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hA : D.IsLevelSystem z A) (hij : i < j) (hjl : j < l)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J) :
    DoesNotRaiseLevel
      ((Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator j l) (ZMod 2) (D.Generator j l →₀ ZMod 2)))
      (tensorLevel (A i j) (A j l)) (A i l)
      (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w J) := by
  have : Finite ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l)) :=
    (D.pair i l (hij.trans hjl).ne).finite_generator
  rintro ⟨x, y⟩ v hv
  rw [Finsupp.mem_support_iff, Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
    Finsupp.coe_basisSingleOne, triangleMap_single_tmul_single_apply] at hv
  obtain ⟨u, ψ, hψ, -, hu⟩ := Set.nonempty_of_ncard_ne_zero fun h => hv (by rw [h, Nat.cast_zero])
  exact Δ.level_le_of_triangle hz hA hij hjl ψ hψ fun q hq m hm =>
    (Δ.multiplicity_nonneg_of_triangle hfam hu (Δ.marked_finite_and_off.2 q hq) hm).1

end MultiAnalyticData

end FloerAnalysis
