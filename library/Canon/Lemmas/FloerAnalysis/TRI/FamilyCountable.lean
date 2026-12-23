/-
The space of families over the triangle is first countable.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming

/-!
# First countability of the families over the triangle

On a compact manifold the countably many cores of the punctured triangle, times finitely many
coordinate balls, test convergence of smooth families with all derivatives, so the smooth families
and the families over the triangle of a corner size form first countable spaces.

## Main results

* `FloerAnalysis.FamilySpace.firstCountableTopology_smoothFamilies`.
* `FloerAnalysis.firstCountableTopology_isTriangleFamily`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

namespace FamilySpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {A : ℂ → X → Set (E →L[ℝ] E)}

/-- On a compact manifold the smooth families with values in given sets form a first countable
space. -/
theorem firstCountableTopology_smoothFamilies [FiniteDimensional ℝ E] [CompactSpace X] :
    FirstCountableTopology (smoothFamilies E A) := by
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := E) (X := X)
  have : ProperSpace E := FiniteDimensional.proper_real E
  set B : X → ℕ → Set (ℂ × E) :=
    fun x n => triangleCore n ×ˢ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x)
  refine ⟨fun J => ?_⟩
  let N : t × ℕ × ℕ × ℕ → Set (smoothFamilies E A) := fun i =>
    {J' | ∀ p ∈ B i.1 i.2.1, dist (familyDeriv J.1 i.1 i.2.2.1 p)
      (familyDeriv J'.1 i.1 i.2.2.1 p) < 1 / (i.2.2.2 + 1)}
  have hN : 𝓝 J = ⨅ i, 𝓟 (N i) := by
    refine le_antisymm (le_iInf fun i => le_principal_iff.2 ?_) ?_
    · have h : B i.1 i.2.1 ⊆ familyDomain E (i.1 : X) :=
        prod_mono (triangleCore_subset _) (hr i.1 i.1.2)
      have hu : TendstoUniformlyOn
          (fun J' : smoothFamilies E A => familyDeriv J'.1 i.1 i.2.2.1)
          (familyDeriv J.1 i.1 i.2.2.1) (𝓝 J) (B i.1 i.2.1) :=
        tendsto_nhds_iff.1 (continuous_subtype_val.tendsto J) (i.1 : X) i.2.2.1 (B i.1 i.2.1)
          ((isCompact_triangleCore _).prod (isCompact_closedBall _ _)) h
      exact tendstoUniformlyOn_familyDeriv_iff.1 hu _ (by positivity)
    · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
      refine tendsto_nhds_of_cover hcov (fun i => i.2.1) J.2.1 fun x hx n j =>
        tendstoUniformlyOn_familyDeriv_iff.2 fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      filter_upwards [mem_iInf_of_mem (f := fun i => 𝓟 (N i)) (⟨x, hx⟩, n, j, m)
        (mem_principal_self _)] with J' hJ' p hp using (hJ' p hp).trans hm
  rw [hN]
  infer_instance

end FamilySpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ}

/-- The families over the triangle of a corner size form a first countable space. -/
theorem firstCountableTopology_isTriangleFamily [CompactSpace S]
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g) :
    FirstCountableTopology
      {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsTriangleFamily a b c B V g Jab Jbc Jac T J} := by
  set Q := FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T)
  have hPQ : ∀ J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      IsTriangleFamily a b c B V g Jab Jbc Jac T J → J ∈ Q :=
    fun J hJ => ((isTriangleFamily_iff hdab hdbc).1 hJ).1
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  have := FamilySpace.firstCountableTopology_smoothFamilies (E := Fin d → ℂ)
    (X := SymmetricProductSpace S d) (A := triangleValues V Jab Jbc Jac T)
  exact (Topology.IsEmbedding.inclusion
    (s := {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTriangleFamily a b c B V g Jab Jbc Jac T J}) hPQ).toIsInducing.firstCountableTopology

end FloerAnalysis
