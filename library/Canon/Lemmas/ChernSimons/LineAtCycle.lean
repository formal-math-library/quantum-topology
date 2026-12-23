/-
The Chern–Simons line at one fundamental cycle and the line of the surface.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine

/-!
# The Chern–Simons line at a fundamental cycle

An invariant section of the integration lines of the classifying maps is a function of a
classifying map and a fundamental cycle. It is determined by its values at one fundamental cycle,
and these values can be any function that the paths of classifying maps transform by their phases.
So the line at the cycle is the line of invariant sections, with the same Hermitian form.

## Main results

* `ChernSimons.UniversalData.mem_lineAt_iff_existsUnique`: the elements of the line at a cycle are
  the values of invariant sections, each of exactly one.
* `ChernSimons.UniversalData.inner_lineAt_eq`: the two Hermitian forms agree.
-/

open Manifold
open scoped Manifold ContDiff ComplexConjugate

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
  {o : Orientation (𝓡 2) Y} (y : SmoothFundamentalCycle o 2)

include hA

/-- `ChernSimons.UniversalData.lineAt` consists of the values at the fundamental cycle `y` of the
elements of the line of the surface, the invariant sections of the integration lines of all
classifying maps, and each of its elements comes from exactly one of them. -/
theorem mem_lineAt_iff_existsUnique {σ : PrincipalBundle.connectionMaps D.connection A → ℂ} :
    σ ∈ D.lineAt A y.chain ↔
      ∃! ρ : PrincipalBundle.connectionMaps D.connection A → SmoothFundamentalCycle o 2 → ℂ,
        ρ ∈ D.line o A ∧ ∀ F, ρ F y = σ F := by
  obtain ⟨u, hu, hu1, huspan⟩ := D.exists_line_generator hA o
  obtain ⟨v, -, hv1, hvspan⟩ := D.exists_lineAt_generator hA y.chainBoundary_eq_zero
  obtain ⟨F₀, hF₀⟩ := D.connectionMaps_nonempty hA
  have hres : ∀ ρ ∈ D.line o A, (fun F => ρ F y) ∈ D.lineAt A y.chain := fun ρ hρ =>
    fun F₀ F₁ K hK h0 h1 k hk hkK => hρ.1 y F₀ F₁ K hK h0 h1 k hk hkK
  refine ⟨fun hσ => ?_, fun ⟨ρ, ⟨hρ, h⟩, _⟩ => (funext h : (fun F => ρ F y) = σ) ▸ hres ρ hρ⟩
  obtain ⟨c, rfl⟩ := hvspan σ hσ
  obtain ⟨d, hd⟩ := hvspan _ (hres u hu)
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := hu1 ⟨F₀, hF₀⟩ y
    rw [show u ⟨F₀, hF₀⟩ y = 0 by simpa using congrFun hd ⟨F₀, hF₀⟩, norm_zero] at this
    exact zero_ne_one this
  have huy : ∀ F, u F y = d * v F := fun F => congrFun hd F
  refine ⟨(c / d) • u, ⟨SMulMemClass.smul_mem (c / d) hu, fun F => ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, huy]
    field_simp
  · rintro ρ ⟨hρ, h⟩
    obtain ⟨a, rfl⟩ := huspan ρ hρ
    have h' := h ⟨F₀, hF₀⟩
    have hv0 : v ⟨F₀, hF₀⟩ ≠ 0 := fun h0 => by
      have := hv1 ⟨F₀, hF₀⟩
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    simp only [Pi.smul_apply, smul_eq_mul, huy, ← mul_assoc] at h'
    rw [eq_div_of_mul_eq hd0 (mul_right_cancel₀ hv0 h')]

/-- `ChernSimons.UniversalData.lineAt` has the Hermitian form of the line of the surface: the
product of two of its elements is that of the invariant sections with these values at `y`. -/
theorem inner_lineAt_eq {ρ σ : D.lineAt A y.chain} {ρ' σ' : D.line o A}
    (hρ : ∀ F, ρ'.1 F y = ρ.1 F) (hσ : ∀ F, σ'.1 F y = σ.1 F) : inner ℂ ρ σ = inner ℂ ρ' σ' := by
  obtain ⟨u, -, hu1, hspan⟩ := D.exists_line_generator hA o
  have hF : Nonempty (PrincipalBundle.connectionMaps D.connection A) :=
    (D.connectionMaps_nonempty hA).to_subtype
  have hy : Nonempty (SmoothFundamentalCycle o 2) := ⟨y⟩
  have h1 : inner ℂ ρ σ = conj (ρ.1 hF.some) * σ.1 hF.some := by
    change conj (someValue _ ℂ ρ.1) * someValue _ ℂ σ.1 = _
    simp [someValue, hF]
  have h2 : inner ℂ ρ' σ' = conj (ρ'.1 hF.some hy.some) * σ'.1 hF.some hy.some := by
    change conj ((someValue _ ℂ ∘ₗ someValue _ _) ρ'.1) *
      (someValue _ ℂ ∘ₗ someValue _ _) σ'.1 = _
    simp [someValue, hF, hy]
  obtain ⟨a, ha⟩ := hspan ρ'.1 ρ'.2
  obtain ⟨b, hb⟩ := hspan σ'.1 σ'.2
  have hval : ∀ z, conj (ρ'.1 hF.some z) * σ'.1 hF.some z = conj a * b := fun z => by
    have hn : conj (u hF.some z) * u hF.some z = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu1]
      simp
    simp only [ha, hb, Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination conj a * b * hn
  rw [h1, h2, ← hρ, ← hσ, hval, hval]

end ChernSimons.UniversalData
