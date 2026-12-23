/-
The Levi-Civita connection by its two conditions, in Mathlib's form and by the formula in charts.
-/
import Canon.Lemmas.Checks.SeibergWitten.DiracBundle
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Riemannian.FrameFormulas
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

/-!
# The Levi-Civita connection in its different forms

A connection of the tangent bundle without torsion that is compatible with the metric is the
Levi-Civita connection.  The metric condition is Mathlib's, and such a connection is given by the
formula with Christoffel symbols of `Manifold.leviCivita`.

## Main statements

* `Checks.SeibergWitten.isLeviCivita_iff_isMetricCompatible`: Mathlib's metric connections.
* `Checks.SeibergWitten.isLeviCivita_iff_riemannian`: the condition of the frame formulas.
* `Checks.SeibergWitten.IsLeviCivita.apply_eq_leviCivita`: the formula in charts.
-/

open Bundle FiberBundle
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SeibergWitten

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Mathlib's metric connections.** On a Riemannian manifold the Levi-Civita connection is the one
without torsion that is compatible with the metric. -/
theorem isLeviCivita_iff_isMetricCompatible [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (hg : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = inner ℝ v w)
    (lc : CovariantDerivative I E (fun x : M => TangentSpace I x)) :
    IsLeviCivita g lc ↔ lc.torsion = 0 ∧ CovariantDerivative.IsMetricCompatible (I := I) (F := E)
      (V := fun x : M => TangentSpace I x) (by exact lc) := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  refine ⟨fun h => ⟨h.1, fun {x X σ τ} _ hσ hτ => ?_⟩, fun h => ⟨h.1, fun {Y Z x} hY hZ v => ?_⟩⟩
  · simpa only [hg] using h.2 hσ hτ (X x)
  · simpa only [hg, extend_apply_self] using h.2 (mdifferentiableAt_extend I E v) hY hZ

end

/-- **The condition of the frame formulas** of 3-manifolds. -/
theorem isLeviCivita_iff_riemannian {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace I x))
    (lc : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace I x)) :
    IsLeviCivita g lc ↔ Riemannian.IsLeviCivita g lc :=
  ⟨fun h => ⟨h.1, fun _ _ _ v hY hZ => h.2 hY hZ v⟩,
    fun h => ⟨h.1, fun hY hZ v => h.2 _ _ _ v hY hZ⟩⟩

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {Y Z : (x : M) → TangentSpace (𝓡 n) x} {x : M}

/-- The inner product of two differentiable vector fields is differentiable. -/
theorem mdifferentiableAt_inner
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x := by
  have h : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ))
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (g.inner y (Y y) (Z y))) x :=
    MDifferentiableAt.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n))
      (F₂ := EuclideanSpace ℝ (Fin n)) (g.contMDiff.mdifferentiableAt (by simp)) hY hZ
  exact ((mdifferentiableAt_totalSpace _ _).1 h).2

/-- **The formula in charts.** The Levi-Civita connection is given by the Christoffel symbols of the
metric. -/
theorem IsLeviCivita.apply_eq_leviCivita {lc : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (h : IsLeviCivita g lc)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : TangentSpace (𝓡 n) x) : lc Y x v = Manifold.leviCivita g Y x v := by
  let S (Z : (x : M) → TangentSpace (𝓡 n) x) (u : TangentSpace (𝓡 n) x) :
    TangentSpace (𝓡 n) x := lc Z x u - Manifold.leviCivita g Z x u
  have htor {Z W : (x : M) → TangentSpace (𝓡 n) x}
      (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x)
      (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, W y⟩ : TangentBundle (𝓡 n) M)) x) :
      S W (Z x) = S Z (W x) := by
    have h1 := (lc.torsion_eq_zero_iff.1 h.1) hZ hW
    rw [← Manifold.leviCivita_sub_leviCivita g Z W x, sub_eq_sub_iff_sub_eq_sub] at h1
    exact h1
  have hmet {Z W : (x : M) → TangentSpace (𝓡 n) x}
      (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x)
      (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, W y⟩ : TangentBundle (𝓡 n) M)) x)
      (u : TangentSpace (𝓡 n) x) : g.inner x (S Z u) (W x) = -g.inner x (S W u) (Z x) := by
    have h1 := (h.2 hZ hW u).symm.trans
      (Manifold.mfderiv_inner_eq_leviCivita g hZ hW (mdifferentiableAt_inner hZ hW) u)
    rw [g.symm x (S W u)]
    simp only [S, map_sub, sub_apply]
    linarith
  have hX (u : TangentSpace (𝓡 n) x) := mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) u
  have hw (w : TangentSpace (𝓡 n) x) : g.inner x (S Y v) w = 0 := by
    have h1 := hmet hY (hX w) v
    have h2 := htor (hX v) (hX w)
    have h3 := hmet (hX v) hY w
    have h4 := htor hY (hX w)
    have h5 := hmet (hX w) (hX v) (Y x)
    have h6 := htor hY (hX v)
    simp only [extend_apply_self] at h1 h2 h3 h4 h5 h6
    rw [h2, h3, ← h4, h5, h6] at h1
    linarith
  by_contra hne
  exact (g.pos x (S Y v) (sub_ne_zero.2 hne)).ne' (hw _)

end

end Checks.SeibergWitten
