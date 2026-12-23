/-
The gauge action on the blown-up configurations is the one of the spinor bundle.
-/
import Canon.Lemmas.Checks.SeibergWitten.GaugeAction
import Canon.MonopoleFloer.Configuration

/-!
# The gauge action on the blow-up

A point `(a, r, φ)` of the blown-up configuration space of a closed three-manifold stands for a
spin-c connection, a number and a section of the spinor bundle of a spin-c structure.  A map to the
unit circle multiplies the sections and conjugates the connections, and
`MonopoleFloer.BlownUp.gauge` does the same to the triples.

## Main results

* `Checks.SeibergWitten.IsFrameModel.gauge_eq_iff`: in a given frame model.
* `Checks.SeibergWitten.IsSpinorBundle.exists_gauge_eq_iff`: every spinor bundle has one.
-/

open Bundle Set Quaternion Manifold SeibergWitten MonopoleFloer
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SeibergWitten

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S (𝓡 3)]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {c : (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] S x →ₗ[ℂ] S x}

/-- In a frame model of the spinor bundle, the map `γ` to the unit circle carries one triple to
another if and only if it carries the connection and the section of the first to those of the
second, and the numbers agree. -/
theorem IsFrameModel.gauge_eq_iff {u : (x : M) → TangentSpace (𝓡 3) x}
    {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x} (h : IsFrameModel F he c u Φ)
    {cov cov' : ComplexVectorBundle.Connection (𝓡 3) F S} {a a' : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ cov a) (ha' : IsGaugeField he u Φ cov' a') {γ : M → ℂ}
    (hγ : γ ∈ gaugeGroup M) (r r' : ℝ) (φ φ' : M → ℍ[ℝ]) :
    BlownUp.gauge he u γ ⟨a, r, φ⟩ = ⟨a', r', φ'⟩ ↔
      (∀ t : (x : M) → S x, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, F)) ∞ (T% t) → ∀ x v,
        cov'.toFun (γ • t) x v = γ x • cov.toFun t x v) ∧
      r' = r ∧ ∀ x, Φ x (φ' x) = γ x • Φ x (φ x) := by
  have hγ0 : ∀ x, γ x ≠ 0 := fun x => norm_ne_zero_iff.1 (by rw [hγ.2]; exact one_ne_zero)
  have h1 : (∀ t : (x : M) → S x, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, F)) ∞ (T% t) → ∀ x v,
      cov'.toFun (γ • t) x v = γ x • cov.toFun t x v) ↔
      ∀ x i, a x i = a' x i + 2 * ((γ x)⁻¹ * frameDeriv e i γ x).im := by
    rw [← ha'.connection_eq_iff h ha hγ.1 hγ.2]
    refine forall₄_congr fun t _ x v => ?_
    rw [eq_inv_smul_iff₀ (hγ0 x), eq_comm]
  rw [h1]
  constructor
  · intro heq
    refine ⟨fun x i => ?_, (congrArg BlownUp.radius heq).symm, fun x => ?_⟩
    · have h2 := congrFun (congrFun (congrArg BlownUp.form heq) x) i
      exact sub_eq_iff_eq_add.1 h2
    · rw [← h.map_spinorSMul]
      exact congrArg (Φ x) (congrFun (congrArg BlownUp.spinor heq) x).symm
  · rintro ⟨h2, rfl, h3⟩
    refine BlownUp.ext (funext fun x => funext fun i => sub_eq_iff_eq_add.2 (h2 x i)) rfl
      (funext fun x => (Φ x).injective ?_)
    rw [BlownUp.spinor_mk, h3, ← h.map_spinorSMul]
    rfl

/-- **The gauge action on the blow-up.**  On a closed three-manifold with an orthonormal frame the
spinor bundle of every spin-c structure has a frame model, and in it
`MonopoleFloer.BlownUp.gauge` is the action of the gauge group on connections and sections. -/
theorem IsSpinorBundle.exists_gauge_eq_iff [CompactSpace M] [T2Space M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (hc : IsSpinorBundle F g e c) :
    ∃ (u : (x : M) → TangentSpace (𝓡 3) x) (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x),
      IsFrameModel F he c u Φ ∧
      ∀ {cov cov' : ComplexVectorBundle.Connection (𝓡 3) F S} {a a' : M → Fin 3 → ℝ},
        IsGaugeField he u Φ cov a → IsGaugeField he u Φ cov' a' → ∀ γ ∈ gaugeGroup M,
        ∀ (r r' : ℝ) (φ φ' : M → ℍ[ℝ]), BlownUp.gauge he u γ ⟨a, r, φ⟩ = ⟨a', r', φ'⟩ ↔
          (∀ t : (x : M) → S x, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, F)) ∞ (T% t) → ∀ x v,
            cov'.toFun (γ • t) x v = γ x • cov.toFun t x v) ∧
          r' = r ∧ ∀ x, Φ x (φ' x) = γ x • Φ x (φ x) := by
  obtain ⟨u, Φ, h⟩ := hc.exists_isFrameModel he
  exact ⟨u, Φ, h, fun ha ha' _ hγ => h.gauge_eq_iff ha ha' hγ⟩

end Checks.SeibergWitten
