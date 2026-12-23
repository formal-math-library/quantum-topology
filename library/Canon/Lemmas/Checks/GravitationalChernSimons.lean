/-
The gravitational Chern–Simons integral through the Levi-Civita connection of the metric.
-/
import Canon.Lemmas.Links3.Manifold.OrthonormalFrame
import Canon.Manifold.GravitationalChernSimons

/-!
# The gravitational Chern–Simons integral and the Levi-Civita connection

`Manifold.IsGravitationalChernSimons` writes the connection form of an orthonormal frame through
the structure functions of the frame.  Here it is written as the matrix `g (∇ e_j, e_k)` of the
Levi-Civita connection `∇` of the metric.

## Main result

* `Checks.isGravitationalChernSimons_iff_leviCivita`.
-/

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace Checks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- In an orthonormal frame the connection form of the frame is the matrix of the Levi-Civita
connection. -/
theorem frameConnectionEntry_eq_leviCivita
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (k j : Fin 3) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    frameConnectionEntry he k j x ![v] = g.inner x (leviCivita g (e j) x v) (e k x) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ∀ v, g.inner x (leviCivita g (e j) x v) (e k x) = L v := by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fderiv ℝ (leviCivita.chartField (e j) x) (extChartAt (𝓡 3) x x) +
        (Riemannian.christoffelCLM (leviCivita.chartMetric g x) (extChartAt (𝓡 3) x x)).flip (e j x)
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := g.inner x
    exact ⟨B.flip (e k x) ∘L D, fun v => congrArg (fun w => B (_ + w) (e k x))
      (Riemannian.christoffelCLM_apply _ _ _ _).symm⟩
  have hsum (c : Fin 3 → ℝ) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
      L (∑ i, c i • w i) = ∑ i, c i * L (w i) := by
    simp [map_sum]
  refine Eq.trans ?_ ((hL v).trans ((congrArg L
    (he.coeff_sum_eq (fun _ => v) (mem_univ x))).trans (hsum _ _))).symm
  show (∑ i, frameLeviCivitaCoeff he i j k x • he.coeff i x) v = _
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, ← hL]
  exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans
    (congrArg _ (Published3.Links.inner_leviCivita_frame he hg i j k x).symm)

/-- **The gravitational Chern–Simons integral** is `(1/8π²) ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)` for the
matrix `A` of one-forms with the entries `g (∇ e_j, e_k)`, where `∇` is the Levi-Civita connection
and `e` the smooth orthonormal framing made of the framing `f` by the Gram–Schmidt process. -/
theorem isGravitationalChernSimons_iff_leviCivita [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (r : ℝ) :
    IsGravitationalChernSimons o g f r ↔
      ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (A : Fin 3 → Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
        IsGramSchmidtFrame g f e ∧
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ ∧
        (∀ k j x v, A k j x ![v] = g.inner x (leviCivita g (e j) x v) (e k x)) ∧
        r = 1 / (8 * Real.pi ^ 2) * integral (𝓡 3) o (matrixChernSimonsForm A) := by
  constructor
  · rintro ⟨e, hG, he, hr⟩
    exact ⟨e, frameConnectionEntry he, hG, he,
      frameConnectionEntry_eq_leviCivita he fun x i => (hG x i).1, hr⟩
  · rintro ⟨e, A, hG, he, hA, hr⟩
    refine ⟨e, hG, he, ?_⟩
    have h : frameConnectionEntry he = A := by
      funext k j x
      ext v
      rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, hA,
        frameConnectionEntry_eq_leviCivita he fun x i => (hG x i).1]
    rwa [h]

end Checks
