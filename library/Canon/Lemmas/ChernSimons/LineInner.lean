/-
The Hermitian form of the Chern–Simons line of a connection on a closed surface.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine

/-!
# The Hermitian form of the Chern–Simons line

The form of the Chern–Simons line is read at one classifying map and one fundamental cycle.  On a
closed surface it is the same at all others.

## Main results

* `ChernSimons.UniversalData.inner_line_conj_mul`: the form from the values at any map and cycle.
* `ChernSimons.UniversalData.inner_lineAt_conj_mul`: the same for the line at one cycle.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth (𝓡 2) I IQ}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} (hA : Q.IsConnection I IQ hQ A)

/-- The value at a point, if there is one. -/
private theorem someValue_eq {X V : Type} [AddCommGroup V] [Module ℂ V] (h : Nonempty X)
    (f : X → V) : someValue X V f = f h.some := by
  simp [someValue, h]

/-- Multiples of a number of modulus one. -/
private theorem conj_smul_mul {u : ℂ} (hu : ‖u‖ = 1) (a b : ℂ) :
    conj (a * u) * (b * u) = conj a * b := by
  rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', hu]
  simp

include hA

/-- **The Hermitian form of the Chern–Simons line** of a connection on a closed surface is given by
the values at any classifying map and any fundamental cycle. -/
theorem inner_line_conj_mul {o : Orientation (𝓡 2) Y} (ρ σ : D.line o A)
    (F : PrincipalBundle.connectionMaps D.connection A) (y : SmoothFundamentalCycle o 2) :
    inner ℂ ρ σ = conj (ρ.1 F y) * σ.1 F y := by
  obtain ⟨u, -, hu, hspan⟩ := D.exists_line_generator hA o
  obtain ⟨a, ha⟩ := hspan ρ.1 ρ.2
  obtain ⟨b, hb⟩ := hspan σ.1 σ.2
  have h : ∀ F y, conj (ρ.1 F y) * σ.1 F y = conj a * b := fun F y => by
    rw [ha, hb]
    exact conj_smul_mul (hu F y) a b
  show conj (someValue _ ℂ (someValue _ _ ρ.1)) * someValue _ ℂ (someValue _ _ σ.1) = _
  rw [someValue_eq ⟨F⟩, someValue_eq ⟨F⟩, someValue_eq ⟨y⟩, someValue_eq ⟨y⟩, h, h]

/-- The form of the line at one fundamental cycle is given by the values at any classifying map. -/
theorem inner_lineAt_conj_mul {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0)
    (ρ σ : D.lineAt A y) (F : PrincipalBundle.connectionMaps D.connection A) :
    inner ℂ ρ σ = conj (ρ.1 F) * σ.1 F := by
  obtain ⟨u, -, hu, hspan⟩ := D.exists_lineAt_generator hA hy
  obtain ⟨a, ha⟩ := hspan ρ.1 ρ.2
  obtain ⟨b, hb⟩ := hspan σ.1 σ.2
  have h : ∀ F, conj (ρ.1 F) * σ.1 F = conj a * b := fun F => by
    rw [ha, hb]
    exact conj_smul_mul (hu F) a b
  show conj (someValue _ ℂ ρ.1) * someValue _ ℂ σ.1 = _
  rw [someValue_eq ⟨F⟩, someValue_eq ⟨F⟩, h, h]

end ChernSimons.UniversalData
