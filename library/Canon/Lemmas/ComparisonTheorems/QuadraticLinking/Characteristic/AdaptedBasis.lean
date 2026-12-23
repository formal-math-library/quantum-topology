/-
Orthonormal bases of a tangent space adapted to a complex structure which is not orthogonal.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.PositiveFrame

/-!
# Adapted orthonormal bases

Let `J` be a complex structure of an oriented four-dimensional tangent space with an inner product
and let it induce the orientation.  Every non-zero vector is a positive multiple of the first member
of a positive orthonormal basis in which `J` is triangular with positive entries: `J b₀` has a
positive component along `b₁` and none along `b₂` and `b₃`, and `J b₂` has a positive component
along `b₃`.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_adaptedBasis`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

open Manifold.SpincStructureFour.Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M} {x : M}

/-- The linear map `J` is a complex structure which induces the orientation. -/
structure IsPositiveComplex (o : Manifold.Orientation (𝓡 4) M)
    (J : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x) : Prop where
  /-- Its square is `-1`. -/
  sq : ∀ v, J (J v) = -v
  /-- The basis `(a, J a, b, J b)` is positive. -/
  positive : ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x), b 1 = J (b 0) → b 3 = J (b 2) →
    IsPositiveBasis o b

/-- A positive orthonormal basis in which `J` is triangular with positive entries. -/
structure IsAdaptedBasis (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M)
    (J : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)) : Prop where
  /-- It is orthonormal. -/
  ortho : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0
  /-- It is positive. -/
  positive : IsPositiveBasis o b
  /-- The image of the first vector. -/
  map_zero : ∃ α β : ℝ, 0 < β ∧ J (b 0) = α • b 0 + β • b 1
  /-- The image of the third vector. -/
  map_two : ∃ p q r δ : ℝ, 0 < δ ∧ J (b 2) = p • b 0 + q • b 1 + r • b 2 + δ • b 3

/-- **Adapted bases exist.** -/
theorem exists_adaptedBasis {J : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x}
    (hJ : IsPositiveComplex o J) {v : TangentSpace (𝓡 4) x} (hv : v ≠ 0) :
    ∃ b, IsAdaptedBasis g o J b ∧ ∃ ρ : ℝ, 0 < ρ ∧ v = ρ • b 0 := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  have hdim : finrank ℝ (TangentSpace (𝓡 4) x) = 4 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)
  have hpos : ∀ u : TangentSpace (𝓡 4) x, u ≠ 0 → 0 < g.inner x u u := g.pos x
  have hsymm : ∀ u w : TangentSpace (𝓡 4) x, g.inner x u w = g.inner x w u := g.symm x
  -- the unit vector of a vector which is not zero
  have hunit : ∀ u : TangentSpace (𝓡 4) x, u ≠ 0 → ∃ (ρ : ℝ) (e : TangentSpace (𝓡 4) x),
      0 < ρ ∧ g.inner x e e = 1 ∧ u = ρ • e := fun u hu => by
    have h := hpos u hu
    refine ⟨√(g.inner x u u), (√(g.inner x u u))⁻¹ • u, Real.sqrt_pos.2 h, ?_, ?_⟩
    · rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
    · rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
  obtain ⟨ρ, e₀, hρ, h00, rfl⟩ := hunit v hv
  have he₀ : e₀ ≠ 0 := fun h => by simp [h] at h00
  -- the second vector, along the part of `J e₀` orthogonal to `e₀`
  obtain ⟨α, hα⟩ : ∃ α, α = g.inner x e₀ (J e₀) := ⟨_, rfl⟩
  obtain ⟨β, e₁, hβ, h11, hJ0⟩ := hunit (J e₀ - α • e₀) fun h => he₀ <| by
    have h1 : J e₀ = α • e₀ := sub_eq_zero.1 h
    have h2 := hJ.sq e₀
    rw [h1, map_smul, h1, smul_smul, ← add_eq_zero_iff_eq_neg] at h2
    have h3 : (α * α + 1) • e₀ = 0 := by rw [add_smul, one_smul, h2]
    exact (smul_eq_zero.1 h3).resolve_left (by nlinarith [sq_nonneg α])
  replace hJ0 : J e₀ = α • e₀ + β • e₁ := by rw [← hJ0]; abel
  have h01 : g.inner x e₀ e₁ = 0 := by
    have h := congrArg (g.inner x e₀) hJ0
    rw [map_add, map_smul, map_smul, h00, ← hα, smul_eq_mul, smul_eq_mul, mul_one] at h
    exact (mul_eq_zero.1 (by linarith : β * g.inner x e₀ e₁ = 0)).resolve_left hβ.ne'
  -- the third vector, orthogonal to both
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ((g.inner x e₀).toLinearMap).prod
      (g.inner x e₁).toLinearMap) (by rw [hdim]; simp))
  obtain ⟨κ, e₂, hκ, h22, rfl⟩ := hunit w hw0
  have hw' : g.inner x e₀ (κ • e₂) = 0 ∧ g.inner x e₁ (κ • e₂) = 0 := Prod.ext_iff.1 hw
  have h02 : g.inner x e₀ e₂ = 0 := by
    have h := hw'.1
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hκ.ne'
  have h12 : g.inner x e₁ e₂ = 0 := by
    have h := hw'.2
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hκ.ne'
  have h2J0 : g.inner x e₂ (J e₀) = 0 := by
    rw [hJ0, map_add, map_smul, map_smul, hsymm e₂ e₀, hsymm e₂ e₁, h02, h12, smul_zero, smul_zero,
      add_zero]
  have h2J1 : g.inner x e₂ (J e₁) = 0 := by
    have h := congrArg (fun u => g.inner x e₂ (J u)) hJ0
    simp only [hJ.sq, map_add, map_smul, map_neg, hsymm e₂ e₀, h02, h2J0, neg_zero, zero_add,
      smul_eq_mul, mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hβ.ne'
  -- the fourth vector, along the part of `J e₂` orthogonal to the others
  obtain ⟨p, hp⟩ : ∃ p, p = g.inner x e₀ (J e₂) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = g.inner x e₁ (J e₂) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = g.inner x e₂ (J e₂) := ⟨_, rfl⟩
  obtain ⟨δ, e₃, hδ, h33, hJ2⟩ := hunit (J e₂ - (p • e₀ + q • e₁ + r • e₂)) fun h => by
    have h1 := congrArg (fun u => g.inner x e₂ (J u)) (sub_eq_zero.1 h)
    simp only [hJ.sq, map_add, map_smul, map_neg, h2J0, h2J1, h22, ← hr, smul_eq_mul, mul_zero,
      zero_add] at h1
    nlinarith [mul_self_nonneg r]
  replace hJ2 : J e₂ = p • e₀ + q • e₁ + r • e₂ + δ • e₃ := by rw [← hJ2]; abel
  have h03 : g.inner x e₀ e₃ = 0 := by
    have h := congrArg (g.inner x e₀) hJ2
    simp only [map_add, map_smul, h00, h01, h02, ← hp, smul_eq_mul] at h
    exact (mul_eq_zero.1 (by linarith : δ * g.inner x e₀ e₃ = 0)).resolve_left hδ.ne'
  have h13 : g.inner x e₁ e₃ = 0 := by
    have h := congrArg (g.inner x e₁) hJ2
    simp only [map_add, map_smul, hsymm e₁ e₀, h11, h01, h12, ← hq, smul_eq_mul] at h
    exact (mul_eq_zero.1 (by linarith : δ * g.inner x e₁ e₃ = 0)).resolve_left hδ.ne'
  have h23 : g.inner x e₂ e₃ = 0 := by
    have h := congrArg (g.inner x e₂) hJ2
    simp only [map_add, map_smul, hsymm e₂ e₀, hsymm e₂ e₁, h22, h02, h12, ← hr, smul_eq_mul] at h
    exact (mul_eq_zero.1 (by linarith : δ * g.inner x e₂ e₃ = 0)).resolve_left hδ.ne'
  have hortho : ∀ k l, g.inner x (![e₀, e₁, e₂, e₃] k) (![e₀, e₁, e₂, e₃] l) =
      if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [h00, h11, h22, h33, h01, h02, h03, h12, h13, h23, hsymm e₁ e₀, hsymm e₂ e₀, hsymm e₂ e₁,
        hsymm e₃ e₀, hsymm e₃ e₁, hsymm e₃ e₂]
  set b := orthoBasis hortho with hb
  have hb0 : b 0 = e₀ := orthoBasis_apply hortho 0
  have hb1 : b 1 = e₁ := orthoBasis_apply hortho 1
  have hb2 : b 2 = e₂ := orthoBasis_apply hortho 2
  have hb3 : b 3 = e₃ := orthoBasis_apply hortho 3
  have hbo : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0 := fun k l => by
    rw [hb, orthoBasis_apply, orthoBasis_apply, hortho]
  -- the change to `(e₀, J e₀, e₂, J e₂)` is triangular with positive diagonal
  have hdet : b.det ![e₀, J e₀, e₂, J e₂] = β * δ := by
    have hm : b.toMatrix ![e₀, J e₀, e₂, J e₂] =
        !![1, α, 0, p; 0, β, 0, q; 0, 0, 1, r; 0, 0, 0, δ] := by
      ext i j
      rw [Basis.toMatrix_apply, repr_eq_inner hbo]
      fin_cases i <;> fin_cases j <;>
        simp [hb0, hb1, hb2, hb3, hJ0, hJ2, h00, h11, h22, h33, h01, h02, h03, h12, h13, h23,
          hsymm e₁ e₀, hsymm e₂ e₀, hsymm e₂ e₁, hsymm e₃ e₀, hsymm e₃ e₁, hsymm e₃ e₂]
    rw [Basis.det_apply, hm]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hu : IsUnit (b.det ![e₀, J e₀, e₂, J e₂]) := by
    rw [hdet]
    exact (mul_pos hβ hδ).ne'.isUnit
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det b).2 hu
  let c : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x) := Basis.mk hli hsp.ge
  have hc : ⇑c = ![e₀, J e₀, e₂, J e₂] := Basis.coe_mk _ _
  have hcp : IsPositiveBasis o c := hJ.positive c (by simp [hc]) (by simp [hc])
  refine ⟨b, ⟨hbo, (isPositiveBasis_iff hcp).2 ((Basis.orientation_eq_iff_det_pos b c).2 ?_),
    ⟨α, β, hβ, by rw [hb0, hb1, hJ0]⟩, ⟨p, q, r, δ, hδ, by rw [hb0, hb1, hb2, hb3, hJ2]⟩⟩, ρ, hρ,
    by rw [hb0]⟩
  rw [hc, hdet]
  exact mul_pos hβ hδ

end ComparisonTheorems.QuadraticLinking

end
