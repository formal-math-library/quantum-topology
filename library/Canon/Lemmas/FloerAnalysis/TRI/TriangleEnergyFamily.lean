/-
One energy bound for the triangles of a compact family of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTaming

/-!
# Energy along families of families

A compact continuous family of families over the triangle with fixed paths is tamed with one
constant, so the energy bound of one family holds for all of them; this covers a convergent
sequence of families with its limit (Ozsváth and Szabó, proof of Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_triangles`: compact families.
* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_tendsto`: convergent sequences.
-/

open Complex Metric Set Filter Function HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open FamilySpace (Family)

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- **One energy bound for a compact family of families.** -/
theorem exists_energy_bound_triangles (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {K : ι → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hK : Continuous K)
    (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K o))
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    ∃ A : ℝ≥0, ∀ o, ∀ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ,
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming_triangleFamily hg hV hdiag hK hfam
  obtain ⟨C, -, hC⟩ := exists_isTamedField_of_taming (g := Δ.metric) G hV hdiag hC₁
  obtain ⟨K₀, hK₀⟩ := Δ.exists_energy_le_of_isTamedField G (i := i) (j := j) (l := l)
  obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
  refine ⟨C.toNNReal * K₀ * M, fun o ψ hψ u hu => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  refine hK₀ (K o) C.toNNReal (hfam o)
    (fun z hz => (hC (K o z) fun p hp a b hab' => htame o z hz p hp a b hab').mono
      (Real.le_coe_toNNReal C)) x y v ψ u hu
    (Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac (hfam o) hu) M
    (hM ψ hψ fun z hz m hm =>
      (multiplicity_nonneg_of_triangle Δ (hfam o) hu (Δ.marked_finite_and_off.2 z hz) hm).1)

/-- **One energy bound along a convergent sequence of families.** -/
theorem exists_energy_bound_tendsto (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ m, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (J m))
    (hfam' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J')
    (hJ : Tendsto J atTop (𝓝 J'))
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    ∃ A : ℝ≥0, ∀ m, ∀ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1),
      IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J m) ψ,
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  have : CompactSpace ↥(insert J' (range J)) :=
    isCompact_iff_compactSpace.1 hJ.isCompact_insert_range
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_triangles G hadm hij hjl hil hab hbc hac
    (K := fun o : ↥(insert J' (range J)) => o.1) continuous_subtype_val
    (fun o => by rcases o.2 with h | ⟨m, h⟩ <;> [rw [h]; rw [← h]] <;> [exact hfam'; exact hfam m])
    x y v
  exact ⟨A, fun m => hA ⟨J m, mem_insert_of_mem _ (mem_range_self m)⟩⟩

end FloerAnalysis.MultiAnalyticData
