/-
Spin-c structures of three-manifolds with an orthonormal frame: their vector fields are those of
the frame model.
-/
import Canon.Lemmas.Checks.SeibergWitten.SpincStructure
import Canon.Lemmas.Checks.SeibergWitten.SpinorClass

/-!
# Spin-c structures of framed three-manifolds

With a positive orthonormal frame the spinor bundle of a spin-c structure satisfies the conditions
of `Checks.SeibergWitten.IsSpinorBundle`.  The vector fields that belong to it are those for which
it is the bundle of the frame model, and two structures with a common field are equivalent.

## Main results

* `Checks.SeibergWitten.SpincStructure.isSpinorBundle`: the conditions.
* `Checks.SeibergWitten.SpincStructure.hasField_iff`: the fields.
* `Checks.SeibergWitten.SpincStructure.isEquivalent_of_isFrameModel`: the equivalence.
* `Checks.SeibergWitten.SpincStructure.isConjugate_of_isFrameModel`: the fields of conjugate
  structures.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten.SpincStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The scalar product of two vectors, in an orthonormal frame. -/
theorem inner_eq_dotProduct (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (x : M) (v w : TangentSpace (𝓡 3) x) :
    g.inner x v w = (fun k => he.coeff k x v) ⬝ᵥ fun k => he.coeff k x w := by
  have hb : ∀ u : TangentSpace (𝓡 3) x, u = ∑ k, he.coeff k x u • e k x := fun u => by
    have hu : ∀ k, he.coeff k x u = (he.toBasisAt (mem_univ x)).repr u k := fun k => by
      simp [IsLocalFrameOn.coeff]
    simp only [hu, ← he.toBasisAt_coe (mem_univ x)]
    exact ((he.toBasisAt (mem_univ x)).sum_repr u).symm
  conv_lhs => rw [hb v, hb w]
  simp [map_sum, hg, dotProduct, mul_comm]

/-- A vector is its length times its direction. -/
theorem eq_smul_direction (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (u : (x : M) → TangentSpace (𝓡 3) x) (x : M) (hx : u x ≠ 0) :
    direction he u x ⬝ᵥ direction he u x = 1 ∧
      u x = √(g.inner x (u x) (u x)) • ∑ k, direction he u x k • e k x := by
  have hr : 0 < g.inner x (u x) (u x) := g.pos x (u x) hx
  have h1 : ∑ j, he.coeff j x (u x) ^ 2 = g.inner x (u x) (u x) := by
    rw [inner_eq_dotProduct he hg, dotProduct]
    exact Finset.sum_congr rfl fun j _ => sq _
  have hd : direction he u x = (√(g.inner x (u x) (u x)))⁻¹ • fun i => he.coeff i x (u x) := by
    rw [direction, h1]
  constructor
  · rw [hd, smul_dotProduct, dotProduct_smul, ← inner_eq_dotProduct he hg, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hr.le, smul_eq_mul, inv_mul_cancel₀ hr.ne']
  · simp only [hd, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hr).ne', one_smul]
    exact he.coeff_sum_eq u (mem_univ x)

/-- The spinors of a spin-c structure, in an orthonormal frame of the given orientation. -/
theorem isSpinorBundle (S : SpincStructure g o)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    IsSpinorBundle (EuclideanSpace ℂ (Fin 2)) g e S.clifford where
  orthonormal := hg
  finrank_eq := by simp
  contMDiff_inner := S.contMDiff_inner
  contMDiff_clifford := S.contMDiff_clifford
  clifford_clifford := S.clifford_clifford
  inner_clifford := S.inner_clifford
  clifford_volume x s := by
    have h := S.clifford_volume x (he.toBasisAt (mem_univ x)) (fun i j => by
      rw [he.toBasisAt_coe, he.toBasisAt_coe, hg]) (ho x) s
    rwa [he.toBasisAt_coe, he.toBasisAt_coe, he.toBasisAt_coe] at h

/-- In the frame model of a field its direction acts on the spinor `1` as `-i`. -/
theorem clifford_frameModel (S : SpincStructure g o) {u : (x : M) → TangentSpace (𝓡 3) x}
    {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S.Spinor x}
    (h : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he S.clifford u Φ) (x : M) :
    S.clifford x (∑ k, direction he u x k • e k x) (Φ x 1) = -Complex.I • Φ x 1 := by
  rw [← h.map_clifford, ← h.map_spinorSMul]
  congr 1
  simp [SeibergWitten.clifford, spinorSMul]

/-- A field belongs to the structure when its direction acts on a spinor field as `-i`. -/
theorem hasField_of_direction (S : SpincStructure g o)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0) {ψ : (x : M) → S.Spinor x}
    (hψ : S.IsSmooth ψ) (h0 : ∀ x, ψ x ≠ 0)
    (h : ∀ x, S.clifford x (∑ k, direction he u x k • e k x) (ψ x) = -Complex.I • ψ x) :
    S.HasField u := by
  refine ⟨ψ, hψ, fun x => ⟨h0 x, ?_⟩⟩
  conv_lhs => rw [(eq_smul_direction he hg u x (hu0 x)).2]
  rw [map_smul, LinearMap.smul_apply, h, ← Complex.coe_smul, smul_smul]
  congr 1
  ring

/-- **The fields of a spin-c structure.**  A smooth vector field without zeros belongs to the
structure when the structure is that of the frame model of the field. -/
theorem hasField_iff (S : SpincStructure g o)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) :
    S.HasField u ↔ ∃ Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S.Spinor x,
      IsFrameModel (EuclideanSpace ℂ (Fin 2)) he S.clifford u Φ := by
  have hS := S.isSpinorBundle he hg ho
  constructor
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨u', Φ, h', hΦ⟩ := hS.exists_isFrameModel_of_section he (S.isSmooth_normalize hψ
      fun x => (h x).1) fun x => by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h x).1)]
    have hd : direction he u' = direction he u := funext fun x => by
      obtain ⟨h0, h5⟩ := h x
      have h3 := (eq_smul_direction he hg u x (hu0 x)).2
      have hr : 0 < √(g.inner x (u x) (u x)) := Real.sqrt_pos.2 (g.pos x (u x) (hu0 x))
      have h4 : S.clifford x (∑ k, direction he u x k • e k x) (Φ x 1) = -Complex.I • Φ x 1 := by
        conv_lhs at h5 => rw [h3]
        rw [map_smul, LinearMap.smul_apply, mul_comm, neg_mul_eq_mul_neg, mul_smul,
          Complex.coe_smul] at h5
        rw [hΦ, ← Complex.coe_smul, map_smul, smul_right_injective _ hr.ne' h5, smul_comm]
      have h6 : ∑ k, direction he u' x k • e k x = ∑ k, direction he u x k • e k x :=
        S.eq_of_clifford_eq (by simp) ((S.clifford_frameModel he h' x).trans h4.symm)
      funext k
      have h7 := congrArg (he.coeff k x) h6
      rwa [he.coeff_sum_smul (mem_univ x) (direction he u' x),
        he.coeff_sum_smul (mem_univ x) (direction he u x)] at h7
    exact ⟨Φ, { h' with
      contMDiff_field := hu
      field_ne_zero := hu0
      map_spinorSMul := fun x z q => by rw [← hd, h'.map_spinorSMul]
      inner_map := fun x p q => by rw [← hd, h'.inner_map] }⟩
  · rintro ⟨Φ, h⟩
    exact S.hasField_of_direction he hg hu0 ((h.contMDiff_iff fun _ => 1).2 contMDiff_const)
      (fun x => by simp) (S.clifford_frameModel he h)

/-- Frame models of two spin-c structures whose complex structures correspond under `σ` give an
isomorphism of the two bundles which is linear over `σ`. -/
theorem exists_isometry_of_isFrameModel {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] {S T : SpincStructure g o} {u v : (x : M) → TangentSpace (𝓡 3) x}
    {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S.Spinor x} {Ψ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] T.Spinor x}
    (h : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he S.clifford u Φ)
    (h' : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he T.clifford v Ψ)
    (hσ : ∀ x z q, spinorSMul (direction he u x) z q = spinorSMul (direction he v x) (σ z) q) :
    ∃ Θ : (x : M) → S.Spinor x ≃ₛₗᵢ[σ] T.Spinor x,
      (∀ x w s, Θ x (S.clifford x w s) = T.clifford x w (Θ x s)) ∧
        ∀ s, S.IsSmooth s ↔ T.IsSmooth fun x => Θ x (s x) := by
  have hz : ∀ x (z : ℂ) s, Ψ x ((Φ x).symm (z • s)) = σ z • Ψ x ((Φ x).symm s) := fun x z s => by
    rw [← h'.map_spinorSMul, ← hσ]
    congr 1
    rw [LinearEquiv.symm_apply_eq, h.map_spinorSMul, LinearEquiv.apply_symm_apply]
  have hn : ∀ x s, ‖Ψ x ((Φ x).symm s)‖ = ‖s‖ := fun x s => by
    have h1 : (⟪Ψ x ((Φ x).symm s), Ψ x ((Φ x).symm s)⟫_ℂ).re = (⟪s, s⟫_ℂ).re := by
      conv_rhs => rw [← (Φ x).apply_symm_apply s]
      rw [h.inner_map, h'.inner_map]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (h1.trans (inner_self_eq_norm_sq (𝕜 := ℂ) s)))
  have hc : ∀ x w s, Ψ x ((Φ x).symm (S.clifford x w s)) = T.clifford x w (Ψ x ((Φ x).symm s)) :=
    fun x w s => by
      obtain ⟨a, rfl⟩ : ∃ a : Fin 3 → ℝ, ∑ k, a k • e k x = w :=
        ⟨fun k => (he.toBasisAt (mem_univ x)).repr w k, by
          simpa using (he.toBasisAt (mem_univ x)).sum_repr w⟩
      rw [← h'.map_clifford]
      congr 1
      rw [LinearEquiv.symm_apply_eq, h.map_clifford, LinearEquiv.apply_symm_apply]
  refine ⟨fun x => ⟨⟨⟨⟨fun s => Ψ x ((Φ x).symm s), fun a b => by simp⟩, fun z s => hz x z s⟩,
    fun s => Φ x ((Ψ x).symm s), fun s => by simp, fun s => by simp⟩, hn x⟩, hc, fun s => ?_⟩
  have h1 := (h.contMDiff_iff fun x => (Φ x).symm (s x)).trans
    (h'.contMDiff_iff fun x => (Φ x).symm (s x)).symm
  simpa [IsSmooth] using h1

/-- Spin-c structures with frame models for one vector field are equivalent. -/
theorem isEquivalent_of_isFrameModel {S T : SpincStructure g o}
    {u : (x : M) → TangentSpace (𝓡 3) x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S.Spinor x}
    {Ψ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] T.Spinor x}
    (h : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he S.clifford u Φ)
    (h' : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he T.clifford u Ψ) : S.IsEquivalent T :=
  exists_isometry_of_isFrameModel he h h' fun _ _ _ => rfl

/-- Spin-c structures with frame models for opposite vector fields are conjugate. -/
theorem isConjugate_of_isFrameModel {S T : SpincStructure g o}
    {u : (x : M) → TangentSpace (𝓡 3) x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S.Spinor x}
    {Ψ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] T.Spinor x}
    (h : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he S.clifford u Φ)
    (h' : IsFrameModel (EuclideanSpace ℂ (Fin 2)) he T.clifford (fun x => -u x) Ψ) :
    S.IsConjugate T :=
  exists_isometry_of_isFrameModel he h h' fun x z q => by
    have hd : direction he (fun x => -u x) x = -direction he u x := by
      simp only [direction, map_neg, neg_sq, ← smul_neg]
      rfl
    have hi : imQ (-direction he u x) = -imQ (direction he u x) := by
      simpa using imQ_smul (-1) (direction he u x)
    simp [spinorSMul, hd, hi]

end Checks.SeibergWitten.SpincStructure
