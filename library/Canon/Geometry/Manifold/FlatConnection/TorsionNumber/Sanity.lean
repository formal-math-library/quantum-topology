import Canon.Geometry.Manifold.FlatConnection.TorsionNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace TorsionNumberSanity

/-- A basis `h` of `V` gives a functional on `det V` that is `1` on `det h`. -/
theorem exists_dual_ιMulti_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) :
    ∃ d : Module.Dual ℝ (Module.detLine ℝ V),
      d (exteriorPower.ιMulti ℝ _ h : Module.detLine ℝ V) = 1 :=
  ⟨exteriorPower.alternatingMapLinearEquiv h.det,
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _).trans h.det_self⟩

/-- On a zero space, the wedge of the zero family (the empty wedge) is not zero. -/
theorem ιMulti_zero_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [Subsingleton V] :
    (exteriorPower.ιMulti ℝ _ 0 : Module.detLine ℝ V) ≠ 0 := by
  have h0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
  have : IsEmpty (Fin (Module.finrank ℝ V)) := by rw [h0]; infer_instance
  obtain ⟨d, hd⟩ := exists_dual_ιMulti_eq_one (Module.Basis.empty V : Module.Basis
    (Fin (Module.finrank ℝ V)) ℝ V)
  intro h
  have he : (exteriorPower.ιMulti ℝ _ (Module.Basis.empty V : Module.Basis
      (Fin (Module.finrank ℝ V)) ℝ V) : Module.detLine ℝ V) =
      exteriorPower.ιMulti ℝ _ 0 := by
    congr 1
  have h2 : d (exteriorPower.ιMulti ℝ _ 0 : Module.detLine ℝ V) = 0 := by
    rw [h]
    exact d.map_zero
  rw [he, h2] at hd
  exact zero_ne_one hd

end TorsionNumberSanity

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M]
  {o : HQFT.ManifoldOrientation (𝓡 3) M}
  {A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G}

omit [CompactSpace M] [MeasurableSpace M] in
/-- For `H⁰(M, d_A) = 0` (an irreducible connection) the canonical volume is not zero, so it is
a volume of `det H⁰` in the sense of `IsTorsionSqrtNumber`. -/
theorem trivialVolume_ne_zero [Subsingleton (twistedCohomology I (𝓡 3) A 0)] :
    trivialVolume A ≠ 0 :=
  TorsionNumberSanity.ιMulti_zero_ne_zero

omit [CompactSpace M] [MeasurableSpace M] in
/-- When `H⁰(M, d_A)` has positive finite dimension, the canonical volume is the zero vector: the
wedge of a zero family of positive length. So it is no volume there. -/
theorem trivialVolume_eq_zero_of_finrank_pos
    (h : 0 < Module.finrank ℝ (twistedCohomology I (𝓡 3) A 0)) : trivialVolume A = 0 := by
  have : Nonempty (Fin (Module.finrank ℝ (twistedCohomology I (𝓡 3) A 0))) := ⟨⟨0, h⟩⟩
  exact (exteriorPower.ιMulti ℝ _).map_zero

variable [BoundarylessManifold (𝓡 3) M] {V : ChernSimons.OrientedVolume M o}
  {B : LinearMap.BilinForm ℝ E}

/-- Flatness is asked: a torsion number of `A` exists only for a flat connection `A`. -/
theorem IsTorsionNumber.isFlatConnection {t : ℝ} (h : IsTorsionNumber V B A t) :
    IsSmoothForm (𝓡 3) (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 3)) E (0 : Fin 1) (A x : EuclideanSpace ℝ (Fin 3) →L[ℝ] E)) ∧
      ∀ x v w, curvatureForm I (𝓡 3) A x v w = 0 := by
  obtain ⟨-, r, ⟨-, -, -, σ, f₀, ⟨τ, ρ, ⟨-, -, m, -⟩, -, -⟩, -, -⟩, -⟩ := h
  exact m.isFlatConnection

/-- Freed and Gompf's assumption is asked: `H¹(M, d_A) = 0`. -/
theorem IsTorsionNumber.subsingleton_one {t : ℝ} (h : IsTorsionNumber V B A t) :
    Subsingleton (twistedCohomology I (𝓡 3) A 1) := by
  obtain ⟨-, r, hr, -⟩ := h
  exact hr.1

/-- The form is asked: `B` is invariant, symmetric and non-degenerate. -/
theorem IsTorsionNumber.form {t : ℝ} (h : IsTorsionNumber V B A t) :
    (∀ x y z, B (lieBracketL I G x y) z = -B y (lieBracketL I G x z)) ∧ B.IsSymm ∧
      B.Nondegenerate := by
  obtain ⟨-, r, ⟨-, -, -, σ, f₀, ⟨τ, ρ, -, ⟨hinv, hsymm, hnd, -⟩, -⟩, -, -⟩, -⟩ := h
  exact ⟨hinv, hsymm, hnd⟩

/-- A root against the canonical volume forces `H⁰(M, d_A) = 0`: the duality pinning gives `H⁰`
a basis indexed by `Fin h⁰_A`, and at positive dimension the canonical volume is zero. So the
conjunct `H⁰ = 0` of `IsTorsionNumber` is implied by its root clause. -/
theorem subsingleton_zero_of_isTorsionSqrtNumber {r : ℝ}
    (h : IsTorsionSqrtNumber V B A (trivialVolume A) r) :
    Subsingleton (twistedCohomology I (𝓡 3) A 0) := by
  obtain ⟨-, hv, -, σ, f₀, ⟨τ, ρ, -, ⟨-, -, -, hb, -⟩, -⟩, -, -⟩ := h
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (twistedCohomology I (𝓡 3) A 0)) with h0 | hpos
  · rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    obtain ⟨i⟩ := (hb 0).index_nonempty
    have hi := i.isLt
    omega
  · exact absurd (trivialVolume_eq_zero_of_finrank_pos hpos) hv

/-- The torsion as a number is positive. -/
theorem IsTorsionNumber.pos {t : ℝ} (h : IsTorsionNumber V B A t) : 0 < t := by
  obtain ⟨-, r, hr, rfl⟩ := h
  exact pow_pos hr.2.2.1 2

/-- Non-instance: no `t ≤ 0` is the torsion `τ_M(A)` as a number. -/
theorem not_isTorsionNumber_of_nonpos {t : ℝ} (ht : t ≤ 0) : ¬ IsTorsionNumber V B A t :=
  fun h ↦ absurd h.pos (not_lt.2 ht)

/-- The number is the square of the root: `t` is `τ_M(A)` exactly when `√t` is `τ_M(A)^{1/2}`
against the canonical volume, `H⁰ = 0` and `t > 0`. -/
theorem isTorsionNumber_iff_sqrt {t : ℝ} :
    IsTorsionNumber V B A t ↔ Subsingleton (twistedCohomology I (𝓡 3) A 0) ∧
      IsTorsionSqrtNumber V B A (trivialVolume A) (Real.sqrt t) ∧ 0 < t := by
  constructor
  · intro h
    obtain ⟨h0, r, hr, hrt⟩ := h
    have hr0 : 0 < r := hr.2.2.1
    have hs : Real.sqrt t = r := by
      rw [← hrt, Real.sqrt_sq hr0.le]
    refine ⟨h0, hs ▸ hr, ?_⟩
    rw [← hrt]
    exact pow_pos hr0 2
  · rintro ⟨h0, hr, ht⟩
    exact ⟨h0, Real.sqrt t, hr, Real.sq_sqrt ht.le⟩

/-- `t` is the coordinate of the Poincaré-duality form of a Reidemeister torsion against the
square `ℓ ⊗ ℓ` of the canonical generator `ℓ = trivialVolume A ⊗ f₀` of `det H⁰ ⊗ (det H¹)^*`. -/
theorem IsTorsionNumber.exists_dualForm {t : ℝ} (h : IsTorsionNumber V B A t) :
    ∃ (τ : torsionLine I (𝓡 3) A)
      (f₀ : Module.Dual ℝ (Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1))),
      IsReidemeisterTorsion I (𝓡 3) A τ ∧
      f₀ (exteriorPower.ιMulti ℝ _ 0 : Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1)) = 1 ∧
      IsPoincareDualForm V B A τ (t • (show dualLine I A from
        (show halfLine I A from trivialVolume A ⊗ₜ[ℝ] f₀) ⊗ₜ[ℝ]
          (show halfLine I A from trivialVolume A ⊗ₜ[ℝ] f₀))) := by
  obtain ⟨-, r, ⟨-, -, -, σ, f₀, ⟨τ, ρ, hτ, hρ, hσσ⟩, hf₀, hσ⟩, hrt⟩ := h
  refine ⟨τ, f₀, hτ, hf₀, ?_⟩
  have hρ' : ρ = t • (show dualLine I A from
      (show halfLine I A from trivialVolume A ⊗ₜ[ℝ] f₀) ⊗ₜ[ℝ]
        (show halfLine I A from trivialVolume A ⊗ₜ[ℝ] f₀)) := by
    rw [← hσσ, hσ, ← hrt, sq]
    exact TensorProduct.smul_tmul_smul _ _ _ _
  exact hρ' ▸ hρ

/-- Converse: if the duality form of a Reidemeister torsion is `t • (ℓ ⊗ ℓ)`, `t > 0`, with
`H⁰ = 0` and `H¹ = 0`, then `t` is the torsion as a number. -/
theorem isTorsionNumber_of_dualForm [Subsingleton (twistedCohomology I (𝓡 3) A 0)]
    [Subsingleton (twistedCohomology I (𝓡 3) A 1)]
    {f₀ : Module.Dual ℝ (Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1))}
    (hf₀ : f₀ (exteriorPower.ιMulti ℝ _ 0 : Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1)) = 1)
    {τ : torsionLine I (𝓡 3) A} (hτ : IsReidemeisterTorsion I (𝓡 3) A τ) {t : ℝ} (ht : 0 < t)
    (h : IsPoincareDualForm V B A τ (t • (show dualLine I A from
      (show halfLine I A from trivialVolume A ⊗ₜ[ℝ] f₀) ⊗ₜ[ℝ]
        (show halfLine I A from trivialVolume A ⊗ₜ[ℝ] f₀)))) :
    IsTorsionNumber V B A t := by
  let ℓ : halfLine I A := trivialVolume A ⊗ₜ[ℝ] f₀
  have hσ : (Real.sqrt t • ℓ) ⊗ₜ[ℝ] (Real.sqrt t • ℓ) =
      t • (show dualLine I A from ℓ ⊗ₜ[ℝ] ℓ) := by
    rw [← Real.mul_self_sqrt ht.le]
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg t)]
    exact TensorProduct.smul_tmul_smul _ _ _ _
  have hroot : IsTorsionSquareRoot V B A (Real.sqrt t • ℓ) :=
    ⟨τ, t • (show dualLine I A from ℓ ⊗ₜ[ℝ] ℓ), hτ, h, hσ⟩
  have hnum : IsTorsionSqrtNumber V B A (trivialVolume A) (Real.sqrt t) :=
    ⟨inferInstance, trivialVolume_ne_zero, Real.sqrt_pos.2 ht, Real.sqrt t • ℓ, f₀, hroot, hf₀,
      rfl⟩
  exact ⟨inferInstance, Real.sqrt t, hnum, Real.sq_sqrt ht.le⟩

/-- Non-example: for a connection with `H⁰(M, d_A) ≠ 0` (a reducible one) no real is the torsion
as a number: a volume on `H⁰` would first have to be chosen. -/
theorem not_isTorsionNumber_of_nontrivial [Nontrivial (twistedCohomology I (𝓡 3) A 0)] (t : ℝ) :
    ¬ IsTorsionNumber V B A t := by
  rintro ⟨h0, -⟩
  exact not_subsingleton _ h0

/-- Non-example through the root clause alone: for `H⁰(M, d_A) ≠ 0` no real is a root against
the canonical volume, without the first conjunct of `IsTorsionNumber`. -/
theorem not_isTorsionSqrtNumber_trivialVolume_of_nontrivial
    [Nontrivial (twistedCohomology I (𝓡 3) A 0)] (r : ℝ) :
    ¬ IsTorsionSqrtNumber V B A (trivialVolume A) r := fun h ↦
  not_subsingleton _ (subsingleton_zero_of_isTorsionSqrtNumber h)

end LieGroup
