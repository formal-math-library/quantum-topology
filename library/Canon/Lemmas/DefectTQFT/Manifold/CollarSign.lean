/-
The sign of the differential of a collar over an oriented sheet.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The sign of a collar over a sheet

A linear map `ℝ × ℝ² → ℝ² × ℝ` which sends `(0, w)` to a point over `P w` of the graph of `ℓ`,
and the unit velocity off that graph, carries product orientations to product orientations, the
one of the line reversed when the velocity is below the graph.

## Main results

* `Manifold.carriesOrientation_collar`
-/

open Module

noncomputable section

namespace Manifold

/-- The collar of a graph carries the product orientations by the side from which it starts. -/
theorem carriesOrientation_collar
    {oS oX : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hP : CarriesOrientation oS oX P) (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    {L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ}
    (hw : ∀ w, L (0, w) = (P w, ℓ (P w))) {e : EuclideanSpace ℝ (Fin 1)}
    (he : e = EuclideanSpace.single 0 1) {oR : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
    (hκ : (L (e, 0)).2 - ℓ (L (e, 0)).1 < 0 ∧ oR =
        -((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation ∨
      0 < (L (e, 0)).2 - ℓ (L (e, 0)).1 ∧ oR =
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) :
    CarriesOrientation
      (_root_.Orientation.prod
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation oS)
      (_root_.Orientation.prod oX oR) L := by
  set κ : ℝ := (L (e, 0)).2 - ℓ (L (e, 0)).1
  have hκ0 : κ ≠ 0 := hκ.elim (fun h => h.1.ne) fun h => h.1.ne'
  obtain ⟨A, hA, hAo⟩ := hP
  let toLine : (EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] ℝ :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.equiv (Basis.singleton (Fin 1) ℝ) (Equiv.refl _)
  let scale : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfNeZero ℝ ℝ κ hκ0
  let K : (EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] ℝ := toLine.trans scale
  set α : (EuclideanSpace ℝ (Fin 2)) := κ⁻¹ • (L (e, 0)).1
  let S₁ : ((EuclideanSpace ℝ (Fin 2)) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) × ℝ :=
    LinearEquiv.transvection (f := LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (v := (α, 0)) rfl
  let S₂ : ((EuclideanSpace ℝ (Fin 2)) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) × ℝ :=
    LinearEquiv.transvection (f := ℓ.comp (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))
      (v := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (map_zero ℓ)
  let T : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    (LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))).trans
        ((A.prodCongr K).trans (S₁.trans S₂))
  refine ⟨T, fun ⟨a, w⟩ => ?_, ?_⟩
  · have ha : a = a 0 • e := by
      subst he
      ext j
      rw [Subsingleton.elim j 0]
      simp
    have hline : toLine a = a 0 := by
      conv_lhs => rw [ha, he]
      rw [map_smul]
      show a 0 • toLine (EuclideanSpace.single 0 1) = a 0
      rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis, Basis.equiv_apply]
      simp
    have hsplit : L (a, w) = a 0 • L (e, 0) + (P w, ℓ (P w)) := by
      rw [← hw, ← map_smul, ← map_add]
      congr 1
      exact Prod.ext (by simpa using ha) (by simp)
    rw [hsplit]
    show S₂ (S₁ (A w, κ * toLine a)) = _
    rw [hA, hline]
    have h1 : (κ * a 0) • α = a 0 • (L (e, 0)).1 := by
      rw [show α = κ⁻¹ • (L (e, 0)).1 from rfl, smul_smul, mul_comm κ, mul_assoc,
        mul_inv_cancel₀ hκ0, mul_one]
    have hS₁ : ∀ x : (EuclideanSpace ℝ (Fin 2)) × ℝ, S₁ x = x + x.2 • (α, 0) := fun x =>
      LinearEquiv.transvection.apply _ x
    have hS₂ : ∀ x : EuclideanSpace ℝ (Fin 2) × ℝ,
        S₂ x = x + ℓ x.1 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := fun x =>
      LinearEquiv.transvection.apply _ x
    simp only [hS₁, hS₂, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mul_zero, h1,
      smul_eq_mul, mul_one]
    refine Prod.ext ?_ ?_
    · show P w + a 0 • (L (e, 0)).1 = a 0 • (L (e, 0)).1 + P w
      rw [add_comm]
    · show κ * a 0 + ℓ (P w + a 0 • (L (e, 0)).1) = a 0 * (L (e, 0)).2 + ℓ (P w)
      rw [map_add, map_smul, smul_eq_mul]
      ring
  · show _root_.Orientation.congr T _ = _
    have hK : _root_.Orientation.congr K ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation = oR := by
      rw [_root_.Orientation.congr_trans_apply, _root_.Orientation.congr_basis_orientation]
      have hbase : (((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).map toLine).reindex
            (finCongr toLine.finrank_eq) =
          (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm) := by
        apply Basis.eq_of_apply_eq
        intro j
        simp only [Basis.reindex_apply, Basis.map_apply, toLine, Basis.equiv_apply,
          Equiv.refl_apply, Basis.singleton_apply]
      rw [hbase, _root_.Orientation.congr_apply]
      refine (Orientation.reindex_finCongr_self _ _).trans ?_
      have hs : LinearMap.det (scale : ℝ →ₗ[ℝ] ℝ) = κ := by
        rw [show (scale : ℝ →ₗ[ℝ] ℝ) = κ • LinearMap.id from rfl, LinearMap.det_smul,
          LinearMap.det_id, mul_one, finrank_self, pow_one]
      rcases hκ with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact (_root_.Orientation.map_eq_neg_iff_det_neg _ scale (Fintype.card_fin _)).2 (hs ▸ h)
      · exact (_root_.Orientation.map_eq_iff_det_pos _ scale (Fintype.card_fin _)).2 (hs ▸ h)
    have hA' : _root_.Orientation.congr A oS = oX := hAo
    have hS : ∀ x, _root_.Orientation.congr (S₁.trans S₂) x = x := fun x => by
      rw [_root_.Orientation.congr_apply]
      refine (Orientation.reindex_finCongr_self _ _).trans ?_
      refine (_root_.Orientation.map_eq_iff_det_pos _ (S₁.trans S₂) (Fintype.card_fin _)).2 ?_
      rw [LinearEquiv.coe_trans, LinearMap.det_comp, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det,
        show LinearEquiv.det S₁ = 1 from LinearEquiv.transvection.det_eq_one _,
        show LinearEquiv.det S₂ = 1 from LinearEquiv.transvection.det_eq_one _]
      simp
    rw [_root_.Orientation.congr_trans_apply, _root_.Orientation.congr_trans_apply, hS,
      _root_.Orientation.congr_prodComm_prod_of_even (by simp),
      _root_.Orientation.congr_prodCongr_prod, hA', hK]

end Manifold

end
