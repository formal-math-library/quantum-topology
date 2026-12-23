/-
Exactly one smooth Euler structure belongs to the spinor bundle of a spin-c structure.
-/
import Canon.Lemmas.Checks.SeibergWitten.SpinorBundle
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation

/-!
# The smooth Euler structure of a spin-c structure

On a closed three-manifold with an orthonormal frame, the vector fields whose spinor bundle in the
frame model is isomorphic to a given spinor bundle `S` form one class of homologous fields.  So a
spin-c structure has one smooth Euler structure, which is Turaev's correspondence.

## Main results

* `Checks.SeibergWitten.IsFrameModel.exists_conjugating`: the fields of two frame models have
  conjugate directions.
* `Checks.SeibergWitten.IsFrameModel.exists_iff_homologous`: a field has a frame model for the
  same bundle exactly when it is homologous to the first.
* `Checks.SeibergWitten.IsSpinorBundle.existsUnique_smoothEulerStructure`: the class of `S`.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

namespace IsFrameModel

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S]
  {e : Fin 3 → (x : M) → TangentSpace I x} {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {he : IsLocalFrameOn I E ∞ e univ} {u u' : (x : M) → TangentSpace I x}
  {Φ Φ' : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- The maps of a frame model are maps of modules over the quaternions. -/
theorem map_mul_eq (h : IsFrameModel F he c u Φ) (h' : IsFrameModel F he c u' Φ')
    (x : M) (q : ℍ[ℝ]) : Φ x q = Φ' x (q * (Φ' x).symm (Φ x 1)) := by
  have hq : q = q.re • (1 : ℍ[ℝ]) + clifford ![q.imI, q.imJ, q.imK] 1 := by
    ext <;> simp [clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hq' : q * (Φ' x).symm (Φ x 1) = q.re • (Φ' x).symm (Φ x 1) +
      clifford ![q.imI, q.imJ, q.imK] ((Φ' x).symm (Φ x 1)) := by
    conv_lhs => rw [hq]
    simp [clifford, add_mul]
  rw [hq', map_add, map_smul, h'.map_clifford, LinearEquiv.apply_symm_apply, ← h.map_clifford,
    ← map_smul, ← map_add, ← hq]

/-- The fields of two frame models of one spinor bundle have conjugate directions. -/
theorem exists_conjugating (h : IsFrameModel F he c u Φ)
    (h' : IsFrameModel F he c u' Φ') :
    ∃ γ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧ (∀ x, normSq (γ x) = 1) ∧
      ∀ x, imQ (direction he u' x) = star (γ x) * imQ (direction he u x) * γ x := by
  have hγ : ∀ x, Φ' x ((Φ' x).symm (Φ x 1)) = Φ x 1 := fun x => LinearEquiv.apply_symm_apply _ _
  have h1 : ∀ x, normSq ((Φ' x).symm (Φ x 1)) = 1 := fun x => by
    have h2 := congrArg Complex.re (h'.inner_map x ((Φ' x).symm (Φ x 1)) ((Φ' x).symm (Φ x 1)))
    rw [hγ, h.inner_map] at h2
    simpa [spinorInner, normSq_def] using h2.symm
  refine ⟨fun x => (Φ' x).symm (Φ x 1), (h'.contMDiff_iff _).1 ?_, h1, fun x => ?_⟩
  · simpa using (h.contMDiff_iff fun _ => 1).2 contMDiff_const
  · have h2 := h'.map_spinorSMul x Complex.I ((Φ' x).symm (Φ x 1))
    rw [hγ, ← h.map_spinorSMul, h.map_mul_eq h' x (spinorSMul _ _ _)] at h2
    have h3 := (Φ' x).injective h2
    simp only [spinorSMul, Complex.I_re, Complex.I_im, one_smul, one_mul, coe_zero, zero_sub,
      mul_neg, neg_mul, neg_inj] at h3
    rw [mul_assoc, ← h3, ← mul_assoc, star_mul_self, h1, coe_one, one_mul]

/-- A field whose direction is conjugate to the one of a frame model has a frame model too. -/
theorem exists_of_conjugating (h : IsFrameModel F he c u Φ) (hu' : CMDiff ∞ (T% u'))
    (hu'0 : ∀ x, u' x ≠ 0) {γ : M → ℍ[ℝ]} (hγ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ γ)
    (hγ1 : ∀ x, normSq (γ x) = 1)
    (hconj : ∀ x, imQ (direction he u' x) = star (γ x) * imQ (direction he u x) * γ x) :
    ∃ Φ' : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x, IsFrameModel F he c u' Φ' := by
  have hs : ∀ x, star (γ x) * γ x = 1 := fun x => by rw [star_mul_self, hγ1, coe_one]
  have hs' : ∀ x, γ x * star (γ x) = 1 := fun x => by rw [self_mul_star, hγ1, coe_one]
  have hd : ∀ x, direction he u' x = conjVec (γ x) (direction he u x) := direction_eq_conjVec hconj
  obtain ⟨R, hR⟩ : ∃ R : M → ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ], ∀ x q, R x q = q * star (γ x) :=
    ⟨fun x => .ofLinearMap (LinearMap.mulRight ℝ (star (γ x))) (LinearMap.mulRight ℝ (γ x))
      (LinearMap.ext fun q => by simp [mul_assoc, hs']) (LinearMap.ext fun q => by
        simp [mul_assoc, hs]), fun x q => rfl⟩
  refine ⟨fun x => (R x).trans (Φ x), ⟨hu', hu'0, fun x v q => ?_, fun x z q => ?_,
    fun x p q => ?_, fun ψ => ?_⟩⟩ <;> simp only [LinearEquiv.trans_apply, hR]
  · rw [← h.map_clifford, clifford, clifford, mul_assoc]
  · rw [← h.map_spinorSMul, spinorSMul, spinorSMul, hconj]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, hs', mul_one]
    rw [coe_commutes]
  · rw [h.inner_map, hd, ← spinorInner_conjVec_mul (hγ1 x)]
    simp only [mul_assoc, hs, mul_one]
  · refine (h.contMDiff_iff fun x => ψ x * star (γ x)).trans ⟨fun h1 => ?_, fun h1 =>
      contMDiff_quaternion_mul h1 (contMDiff_star_quaternion hγ)⟩
    simpa only [mul_assoc, hs, mul_one] using contMDiff_quaternion_mul h1 hγ

end Conjugation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {c : (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **The fields of a spinor bundle form one class.**  A smooth field without zeros has a frame
model for the same spinor bundle exactly when it is homologous to the first field. -/
theorem exists_iff_homologous {u u' : (x : M) → TangentSpace (𝓡 3) x}
    {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x} (h : IsFrameModel F he c u Φ)
    (hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) M))
    (hu'0 : ∀ x, u' x ≠ 0) :
    (∃ Φ' : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x, IsFrameModel F he c u' Φ') ↔
      SmoothEulerStructure.Homologous (𝓡 3) u u' := by
  refine ⟨fun ⟨Φ', h'⟩ => ?_, fun h' => ?_⟩
  · obtain ⟨γ, hγ, hγ1, hconj⟩ := h.exists_conjugating h'
    exact (homologous_of_conjugation he h.contMDiff_field h.field_ne_zero hu' hu'0 hγ.continuous
      hγ1 hconj).symm
  · obtain ⟨γ, hγ, hγ1, hconj⟩ := exists_conjugating_of_homologous he h.contMDiff_field
      h.field_ne_zero hu' hu'0 h'
    exact h.exists_of_conjugating hu' hu'0 hγ hγ1 hconj

end IsFrameModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S (𝓡 3)]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {c : (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] S x →ₗ[ℂ] S x}

/-- **Turaev's correspondence.**  Exactly one smooth Euler structure belongs to the spinor bundle
of a spin-c structure: the class of the vector fields whose spinor bundle in the frame model is
isomorphic to it. -/
theorem IsSpinorBundle.existsUnique_smoothEulerStructure (hc : IsSpinorBundle F g e c)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃! ε : SmoothEulerStructure (𝓡 3) M, ∀ (u : (x : M) → TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) →
        (SmoothEulerStructure.mk u hu = ε ↔
          ∃ Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x, IsFrameModel F he c u Φ) := by
  obtain ⟨u, Φ, h⟩ := hc.exists_isFrameModel he
  have hu := isRelativeVectorField_of_contMDiff h.contMDiff_field h.field_ne_zero
  refine ⟨.mk u hu, fun u' hu' hs => ?_, fun ε hε => ?_⟩
  · rw [h.exists_iff_homologous hs hu'.2.1, eq_comm]
    exact Quotient.eq
  · exact ((hε u hu h.contMDiff_field).2 ⟨Φ, h⟩).symm

end Checks.SeibergWitten
