import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.Sanity

noncomputable section

open HopfAlgebra TensorProduct ReductivePinningSanity.GL2

namespace ChevalleyInvolutionSanity

variable {k : Type} [CommRing k]

/-- `det⁻¹ · det = 1`. -/
lemma dinv_mul_det : (dinv : GL2 k) * (x 0 0 * x 1 1 - x 0 1 * x 1 0) = 1 := by
  rw [mul_comm]; exact det_mul_dinv

/-- The comorphism of `g ↦ d (gᵀ)⁻¹ d⁻¹` on `k[GL₂]`. -/
def chevAlg : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 1 1 * dinv, x 1 0 * dinv], ![x 0 1 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

/-- `chevAlg` on the coordinates. -/
lemma chevAlg_x (i j : Fin 2) : chevAlg (x i j : GL2 k) =
    ![![x 1 1 * dinv, x 1 0 * dinv], ![x 0 1 * dinv, x 0 0 * dinv]] i j := liftGL2_x _ _ i j

/-- `chevAlg det = det⁻¹`. -/
lemma chevAlg_det : chevAlg (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 k) = dinv := by
  simp only [map_sub, map_mul, chevAlg_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `chevAlg det⁻¹ = det`. -/
lemma chevAlg_dinv : chevAlg (dinv : GL2 k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  have h := congrArg chevAlg (det_mul_dinv (k := k))
  rw [map_mul, chevAlg_det, map_one] at h
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) * h -
    chevAlg (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `chevAlg` is an involution. -/
lemma chevAlg_chevAlg : (chevAlg (k := k)).comp chevAlg = AlgHom.id k _ :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
        chevAlg_x, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, chevAlg_dinv, AlgHom.coe_id,
        id_eq] <;>
      linear_combination (x _ _) * det_mul_dinv (k := k)

/-- `ε(det⁻¹) = 1`. -/
lemma counit_dinv : Bialgebra.counitAlgHom k (GL2 k) dinv = 1 := by
  have h := congrArg (Bialgebra.counitAlgHom k (GL2 k)) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one, counit_x] at h
  simpa only [Bialgebra.counitAlgHom_apply, ↓reduceIte, mul_one, Fin.isValue, zero_ne_one,
    one_ne_zero, mul_zero, sub_zero, one_mul] using h

/-- `Δ det = det ⊗ det`. -/
lemma comul_det : Bialgebra.comulAlgHom k (GL2 k) (x 0 0 * x 1 1 - x 0 1 * x 1 0) =
    iL k (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR k (x 0 0 * x 1 1 - x 0 1 * x 1 0) := by
  simp only [map_mul, map_sub, comul_x, Fin.sum_univ_two, tmul_eq]
  ring

/-- `Δ det⁻¹ = det⁻¹ ⊗ det⁻¹`. -/
lemma comul_dinv : Bialgebra.comulAlgHom k (GL2 k) dinv = iL k dinv * iR k dinv := by
  have h := congrArg (Bialgebra.comulAlgHom k (GL2 k)) (det_mul_dinv (k := k))
  have hL := congrArg (iL k) (det_mul_dinv (k := k))
  have hR := congrArg (iR k) (det_mul_dinv (k := k))
  rw [map_mul, comul_det, map_one] at h
  rw [map_mul, map_one] at hL hR
  calc Bialgebra.comulAlgHom k (GL2 k) dinv
      = Bialgebra.comulAlgHom k (GL2 k) dinv * ((iL k (x 0 0 * x 1 1 - x 0 1 * x 1 0) *
          iL k dinv) * (iR k (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR k dinv)) := by
        rw [hL, hR, mul_one, mul_one]
    _ = (iL k (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR k (x 0 0 * x 1 1 - x 0 1 * x 1 0) *
          Bialgebra.comulAlgHom k (GL2 k) dinv) * (iL k dinv * iR k dinv) := by ring
    _ = iL k dinv * iR k dinv := by rw [h, one_mul]

/-- `chevAlg` commutes with the comultiplication on the coordinates. -/
lemma comul_chevAlg (i j : Fin 2) : Algebra.TensorProduct.map chevAlg chevAlg
    (Bialgebra.comulAlgHom k (GL2 k) (x i j)) = Bialgebra.comulAlgHom k _ (chevAlg (x i j)) := by
  rw [comul_x, chevAlg_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, chevAlg_x] <;>
    simp only [map_mul, comul_x, comul_dinv, Fin.sum_univ_two, tmul_eq] <;>
    ring

/-- The Chevalley involution of `GL₂`, as a bialgebra automorphism of `k[GL₂]`. -/
def chevGL2 : GL2 k ≃ₐc[k] GL2 k :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom chevAlg chevAlg chevAlg_chevAlg chevAlg_chevAlg)
    (algHom_ext fun i j => by
      show Bialgebra.counitAlgHom k (GL2 k) (chevAlg (x i j)) =
        Bialgebra.counitAlgHom k (GL2 k) (x i j)
      fin_cases i <;> fin_cases j <;>
        simp only [chevAlg_x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, counit_x, counit_dinv] <;>
        simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one])
    (algHom_ext fun i j => comul_chevAlg i j)

/-- `chevGL2` is `chevAlg`. -/
lemma chevGL2_apply (h : GL2 k) : chevGL2 h = chevAlg h := rfl

/-- `det⁻¹` restricts to the character `-(e₁ + e₂)` on the torus. -/
lemma torus_dinv : torusAlgHom k (dinv : GL2 k) = AddMonoidAlgebra.single (-(e₁ + e₂)) 1 := by
  have h := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one, torusAlgHom_x, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero] at h
  have h2 : (AddMonoidAlgebra.single e₁ 1 * AddMonoidAlgebra.single e₂ 1 : AddMonoidAlgebra k XG) *
      AddMonoidAlgebra.single (-(e₁ + e₂)) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul,
      add_neg_cancel, AddMonoidAlgebra.one_def]
  linear_combination (AddMonoidAlgebra.single (-(e₁ + e₂)) 1 : AddMonoidAlgebra k XG) * h -
    torusAlgHom k (dinv : GL2 k) * h2

/-- `θ ∘ u_α = u_{-α}`, `u_α(y) = [[1, y], [0, 1]]`. -/
lemma rootHom_comp_chevAlg : (rootHomGL2 k true).comp chevAlg = rootHomGL2 k false :=
  algHom_ext fun i j => by
    have hd := congrArg (rootHomGL2 k true) (det_mul_dinv (k := k))
    simp only [map_mul, map_sub, map_one, rootHomGL2_true_x] at hd
    simp only [Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero, one_mul] at hd
    rw [AlgHom.comp_apply, chevAlg_x, rootHomGL2_false_x]
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, rootHomGL2_true_x, hd, mul_one]

/-- `θ` inverts the diagonal torus. -/
lemma torus_comp_chevAlg : (torusAlgHom k).comp chevAlg =
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id XG) :
      AddMonoidAlgebra k XG →ₐ[k] AddMonoidAlgebra k XG).comp (torusAlgHom k) :=
  algHom_ext fun i j => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, chevAlg_x, torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, torusAlgHom_x, torus_dinv, neg_add_rev, AddMonoidAlgebra.single_mul_single,
        add_neg_cancel_left, add_neg_cancel_comm_assoc, mul_one, zero_mul, map_zero,
        BialgHom.coe_toAlgHom, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.neg_apply,
        AddMonoidHom.id_apply]

section
variable [IsDomain k]

/-- `g ↦ d (gᵀ)⁻¹ d⁻¹` is a Chevalley involution of `GL₂`; on the diagonal torus it is
`t ↦ t⁻¹`. -/
theorem isChevalleyInvolution_gl2 :
    (gl2Split (k := k)).IsChevalleyInvolution chevGL2 where
  involutive h := by
    rw [chevGL2_apply, chevGL2_apply, ← AlgHom.comp_apply, chevAlg_chevAlg, AlgHom.id_apply]
  torus_comp := torus_comp_chevAlg

/-- Non-instance: the identity of `GL₂` is not a Chevalley involution (it does not invert the
torus). -/
theorem not_isChevalleyInvolution_refl_gl2 :
    ¬ (gl2Split (k := k)).IsChevalleyInvolution (BialgEquiv.refl k (GL2 k)) := by
  intro h
  have h1 := congrArg (fun f => f (x 0 0)) h.torus_comp
  change torusAlgHom k (x 0 0) = AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id XG)
    (torusAlgHom k (x 0 0)) at h1
  simp only [torusAlgHom_x, Matrix.cons_val_zero, AddMonoidAlgebra.mapDomainBialgHom_single,
    AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h1
  have hne : (e₁ : XG) ≠ -e₁ := by
    intro he
    have := LinearMap.congr_fun he (1, 0)
    simp only [LinearMap.fst_apply, LinearMap.neg_apply, Int.reduceNeg, reduceCtorEq] at this
  exact hne ((AddMonoidAlgebra.single_left_inj one_ne_zero).mp h1)
end

/-- Comorphism of `g ↦ (gᵀ)⁻¹ = det(g)⁻¹ [[g₁₁, -g₁₀], [-g₀₁, g₀₀]]` on `k[GL₂]`. -/
def tiAlg : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 1 1 * dinv, -(x 1 0 * dinv)], ![-(x 0 1 * dinv), x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

/-- `tiAlg` on the coordinates. -/
lemma tiAlg_x (i j : Fin 2) : tiAlg (x i j : GL2 k) =
    ![![x 1 1 * dinv, -(x 1 0 * dinv)], ![-(x 0 1 * dinv), x 0 0 * dinv]] i j :=
  liftGL2_x _ _ i j

/-- `tiAlg det = det⁻¹`. -/
lemma tiAlg_det : tiAlg (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 k) = dinv := by
  simp only [map_sub, map_mul, tiAlg_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `tiAlg det⁻¹ = det`. -/
lemma tiAlg_dinv : tiAlg (dinv : GL2 k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  have h := congrArg tiAlg (det_mul_dinv (k := k))
  rw [map_mul, tiAlg_det, map_one] at h
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) * h -
    tiAlg (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `tiAlg` is an involution. -/
lemma tiAlg_tiAlg : (tiAlg (k := k)).comp tiAlg = AlgHom.id k _ :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
        tiAlg_x, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_neg, tiAlg_dinv, AlgHom.coe_id, id_eq] <;>
      linear_combination (x _ _) * det_mul_dinv (k := k)

/-- `tiAlg` commutes with the comultiplication on the coordinates. -/
lemma comul_tiAlg (i j : Fin 2) : Algebra.TensorProduct.map tiAlg tiAlg
    (Bialgebra.comulAlgHom k (GL2 k) (x i j)) = Bialgebra.comulAlgHom k _ (tiAlg (x i j)) := by
  rw [comul_x, tiAlg_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, tiAlg_x] <;>
    simp only [map_mul, map_neg, comul_x, comul_dinv, Fin.sum_univ_two, tmul_eq,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg] <;>
    ring

/-- The transpose-inverse automorphism of `GL₂`. -/
def transposeInvGL2 : GL2 k ≃ₐc[k] GL2 k :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom tiAlg tiAlg tiAlg_tiAlg tiAlg_tiAlg)
    (algHom_ext fun i j => by
      show Bialgebra.counitAlgHom k (GL2 k) (tiAlg (x i j)) =
        Bialgebra.counitAlgHom k (GL2 k) (x i j)
      fin_cases i <;> fin_cases j <;>
        simp only [tiAlg_x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_neg, counit_x,
          counit_dinv] <;>
        simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, neg_zero])
    (algHom_ext fun i j => comul_tiAlg i j)

/-- `(gᵀ)⁻¹` inverts the diagonal torus. -/
lemma torus_comp_tiAlg : (torusAlgHom k).comp tiAlg =
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id XG) :
      AddMonoidAlgebra k XG →ₐ[k] AddMonoidAlgebra k XG).comp (torusAlgHom k) :=
  algHom_ext fun i j => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, tiAlg_x, torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, map_neg, torusAlgHom_x, torus_dinv, neg_add_rev,
        AddMonoidAlgebra.single_mul_single, add_neg_cancel_left, add_neg_cancel_comm_assoc,
        mul_one, zero_mul, neg_zero, map_zero, BialgHom.coe_toAlgHom,
        AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.neg_apply,
        AddMonoidHom.id_apply]

/-- Test of rt-def-chevalley-involution-2 (first half, `n = 2`): the transpose-inverse
involution `g ↦ (gᵀ)⁻¹` of `GL₂` is a Chevalley involution for the diagonal torus. -/
theorem isChevalleyInvolution_transposeInv_gl2 [IsDomain k] :
    (gl2Split (k := k)).IsChevalleyInvolution transposeInvGL2 where
  involutive h := by
    show tiAlg (tiAlg h) = h
    rw [← AlgHom.comp_apply, tiAlg_tiAlg, AlgHom.id_apply]
  torus_comp := torus_comp_tiAlg

/-- Inversion `χ ↦ -χ` on the split torus `𝔾_m = Spec k[ℤ]`, as a bialgebra automorphism. -/
def invTorus (k : Type) [CommRing k] : AddMonoidAlgebra k ℤ ≃ₐc[k] AddMonoidAlgebra k ℤ :=
  BialgEquiv.ofBialgHom (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ))
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ))
    (by
      rw [← AddMonoidAlgebra.mapDomainBialgHom_comp]
      convert AddMonoidAlgebra.mapDomainBialgHom_id (R := k) (M := ℤ); ext
      simp only [AddMonoidHom.comp_neg, AddMonoidHom.comp_id, neg_neg, AddMonoidHom.id_apply])
    (by
      rw [← AddMonoidAlgebra.mapDomainBialgHom_comp]
      convert AddMonoidAlgebra.mapDomainBialgHom_id (R := k) (M := ℤ); ext
      simp only [AddMonoidHom.comp_neg, AddMonoidHom.comp_id, neg_neg, AddMonoidHom.id_apply])

/-- Degenerate case: on the torus `𝔾_m` (no roots), inversion is a Chevalley involution. -/
theorem isChevalleyInvolution_splitTorus (k : Type) [CommRing k] :
    (ReductivePinningSanity.splitTorus k).IsChevalleyInvolution (invTorus k) where
  involutive h := by
    show AddMonoidAlgebra.mapDomainBialgHom k _ (AddMonoidAlgebra.mapDomainBialgHom k _ h) = h
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    have : (-AddMonoidHom.id ℤ).comp (-AddMonoidHom.id ℤ) = AddMonoidHom.id ℤ := by
      ext; simp only [AddMonoidHom.comp_neg, AddMonoidHom.comp_id, neg_neg, AddMonoidHom.id_apply]
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl
  torus_comp := rfl

end ChevalleyInvolutionSanity

namespace ChevalleyInvolutionSanity

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X]

/-- Precomposition with a bialgebra map is a group homomorphism on points. -/
def pre (θ : H →ₐc[k] H) (R : Type*) [CommRing R] [Algebra k R] :
    Points k H R →* Points k H R :=
  Units.map
    { toFun := fun f => WithConv.toConv (f.ofConv.comp (θ : H →ₐ[k] H))
      map_one' := WithConv.ofConv_injective <| AlgHom.ext fun h => by
        simp only [AlgHom.convOne_def, AlgHom.coe_comp, BialgHom.coe_toAlgHom,
          Function.comp_apply, Bialgebra.counitAlgHom_apply, CoalgHomClass.counit_comp_apply,
          Algebra.ofId_apply]
      map_mul' := fun f g => WithConv.ofConv_injective <|
        AlgHom.convMul_comp_bialgHom_distrib f g θ }

/-- `pre` on a point given by an algebra map. -/
lemma pre_ofAlgHom (θ : H →ₐc[k] H) {R : Type*} [CommRing R] [Algebra k R]
    (f : H →ₐ[k] R) :
    pre θ R (Points.ofAlgHom k H f) = Points.ofAlgHom k H (f.comp (θ : H →ₐ[k] H)) :=
  Units.ext rfl

/-- `pointsMap` on a point given by an algebra map. -/
lemma pointsMap_ofAlgHom {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (f : H →ₐ[k] R) :
    pointsMap k H φ (Points.ofAlgHom k H f) = Points.ofAlgHom k H (φ.comp f) :=
  Units.ext rfl

/-- The automorphism `χ ↦ -χ` of `k[X][x]` on coefficients. -/
abbrev negPoly : Polynomial (AddMonoidAlgebra k X) →ₐ[k] Polynomial (AddMonoidAlgebra k X) :=
  Polynomial.mapAlgHom (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) :
    AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X)

/-- `χ ↦ -χ` on `Multiplicative X`. -/
abbrev negM : Multiplicative X →* Multiplicative X :=
  AddMonoidHom.toMultiplicative (-AddMonoidHom.id X)

/-- `negPoly` on the universal torus point. -/
lemma negPoly_universal :
    (negPoly (k := k) (X := X) : _ →* _).comp (universalTorusPoint k X) =
      (universalTorusPoint k X).comp negM := by
  ext χ
  simp only [universalTorusPoint, RingHom.toMonoidHom_eq_coe,
    MonoidHom.toAdditiveRight_apply_apply, MonoidHom.coe_comp, MonoidHom.coe_coe,
    Polynomial.coe_mapAlgHom, Function.comp_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
    Polynomial.map_C, RingHom.coe_coe, BialgHom.coe_toAlgHom,
    AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
    toMul_ofMul, AddMonoidHom.coe_toMultiplicative, ofAdd_neg, toAdd_inv]

/-- Lifting `t ∘ negM` after `χ ↦ -χ` lifts `t`. -/
lemma lift_comp_mapDomain {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    (AddMonoidAlgebra.lift k R X (t.comp negM)).comp
      (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) :
        AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X) = AddMonoidAlgebra.lift k R X t := by
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  simp only [AlgHom.coe_comp, BialgHom.coe_toAlgHom, Function.comp_apply,
    AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
    AddMonoidAlgebra.lift_single, ofAdd_neg, MonoidHom.coe_comp,
    AddMonoidHom.coe_toMultiplicative, toAdd_inv, toAdd_ofAdd, neg_neg, one_smul]

/-- An algebra map after a lift is a lift. -/
lemma comp_lift {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (t : Multiplicative X →* R) :
    φ.comp (AddMonoidAlgebra.lift k R X t) = AddMonoidAlgebra.lift k S X ((φ : R →* S).comp t) := by
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  simp only [AlgHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.lift_single, one_smul,
    MonoidHom.coe_comp, MonoidHom.coe_coe]

/-- `rootPoint` of `u ∘ θ` is `pre θ` of `rootPoint u`. -/
lemma rootPoint_comp (θ : H →ₐc[k] H) (u : H →ₐ[k] Polynomial k) {R : Type*} [CommRing R]
    [Algebra k R] (x : R) :
    rootPoint (u.comp (θ : H →ₐ[k] H)) x = pre θ R (rootPoint u x) := by
  rw [rootPoint, rootPoint, pre_ofAlgHom]; rfl

/-- On torus points, `pre θ` is inversion when `θ` inverts the torus. -/
lemma torusPoint_eq_pre (θ : H →ₐc[k] H) (τ : H →ₐ[k] AddMonoidAlgebra k X)
    (h2 : τ.comp (θ : H →ₐ[k] H) =
      (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) :
        AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X).comp τ)
    {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
    torusPoint τ t = pre θ R (torusPoint τ (t.comp negM)) := by
  rw [torusPoint, torusPoint, pre_ofAlgHom, AlgHom.comp_assoc, h2, ← AlgHom.comp_assoc,
    lift_comp_mapDomain]

/-- Base change of a root point. -/
lemma pointsMap_rootPoint {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (u : H →ₐ[k] Polynomial k) (x : R) :
    pointsMap k H φ (rootPoint u x) = rootPoint u (φ x) := by
  rw [rootPoint, rootPoint, pointsMap_ofAlgHom, ← AlgHom.comp_assoc, Polynomial.aeval_algHom]

/-- Base change of a torus point. -/
lemma pointsMap_torusPoint {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (τ : H →ₐ[k] AddMonoidAlgebra k X) (t : Multiplicative X →* R) :
    pointsMap k H φ (torusPoint τ t) = torusPoint τ ((φ : R →* S).comp t) := by
  rw [torusPoint, torusPoint, pointsMap_ofAlgHom, ← AlgHom.comp_assoc, comp_lift]

/-- Characterisation: a Chevalley involution `θ` carries every root subgroup `U_α` onto
`U_{-α}`: if `u` is a root homomorphism for `α`, then `u ∘ θ` is one for `-α`. This holds for
every root, not only the simple ones, and uses only that `θ` inverts `T`. -/
theorem isRootHom_comp {ι Y : Type*} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y} {θ : H ≃ₐc[k] H}
    (hθ : G.IsChevalleyInvolution θ) {α : X}
    {u : H →ₐ[k] Polynomial k} (hu : IsRootHom (G.torus : H →ₐ[k] _) α u) :
    IsRootHom (G.torus : H →ₐ[k] _) (-α) (u.comp (θ : H →ₐ[k] H)) := by
  change IsRootHom _ (-α) (u.comp ((θ : H →ₐc[k] H) : H →ₐ[k] H))
  have h2 : (G.torus : H →ₐ[k] AddMonoidAlgebra k X).comp ((θ : H →ₐc[k] H) : H →ₐ[k] H) =
      _ := hθ.torus_comp
  obtain ⟨hs, hm, ht⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := hs y
    refine ⟨(θ : H ≃ₐ[k] H).symm a, ?_⟩
    show u ((θ : H ≃ₐ[k] H) ((θ : H ≃ₐ[k] H).symm a)) = u a
    rw [AlgEquiv.apply_symm_apply]
  · rw [rootPoint_comp, rootPoint_comp, rootPoint_comp, hm, map_mul]
  · have hT := congrArg (pointsMap k H (negPoly (k := k) (X := X))) ht
    rw [map_mul, map_mul, map_inv, pointsMap_torusPoint, pointsMap_rootPoint,
      pointsMap_rootPoint, map_mul, negPoly_universal] at hT
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_X] at hT
    rw [torusPoint_eq_pre _ _ h2 (universalTorusPoint k X), rootPoint_comp, rootPoint_comp,
      ← map_inv, ← map_mul, ← map_mul, hT]
    congr 2
    congr 1
    simp only [universalTorusPoint, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Function.comp_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
      Polynomial.map_C, RingHom.coe_coe, BialgHom.coe_toAlgHom,
      AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
      ofAdd_neg, toAdd_inv]

end ChevalleyInvolutionSanity

namespace Given_0aa87a6b

namespace GivenExample

def target : Prop :=
    (∃ (k : Type)
      (inst1 : CommRing.{0} k)
      (H : Type)
      (inst3 : CommRing.{0} H)
      (inst4 : HopfAlgebra.{0, 0} k H)
      (ι : Type)
      (X : Type)
      (Y : Type)
      (inst8 : Finite.{1} ι)
      (inst9 : AddCommGroup.{0} X)
      (inst10 : AddCommGroup.{0} Y)
      (inst11 : Module.Finite.{0, 0} Int X)
      (inst12 : Module.Finite.{0, 0} Int Y)
      (G : HopfAlgebra.SplitReductiveGroup.{0, 0, 0, 0, 0} k H ι X Y)
      (θ : BialgEquiv.{0, 0, 0} k H H),
      Nontrivial.{0} k ∧
      Nontrivial.{0} H ∧
      Nontrivial.{0} ι ∧
      Nontrivial.{0} X ∧
      Nontrivial.{0} Y ∧
      HopfAlgebra.SplitReductiveGroup.IsChevalleyInvolution.{0, 0, 0, 0, 0} G θ) ∧
    (∃ (k : Type)
      (inst1 : CommRing.{0} k)
      (H : Type)
      (inst3 : CommRing.{0} H)
      (inst4 : HopfAlgebra.{0, 0} k H)
      (ι : Type)
      (X : Type)
      (Y : Type)
      (inst8 : Finite.{1} ι)
      (inst9 : AddCommGroup.{0} X)
      (inst10 : AddCommGroup.{0} Y)
      (inst11 : Module.Finite.{0, 0} Int X)
      (inst12 : Module.Finite.{0, 0} Int Y)
      (G : HopfAlgebra.SplitReductiveGroup.{0, 0, 0, 0, 0} k H ι X Y)
      (θ : BialgEquiv.{0, 0, 0} k H H),
      Nontrivial.{0} k ∧
      Nontrivial.{0} H ∧
      Nontrivial.{0} ι ∧
      Nontrivial.{0} X ∧
      Nontrivial.{0} Y ∧
      ¬ (HopfAlgebra.SplitReductiveGroup.IsChevalleyInvolution.{0, 0, 0, 0, 0} G θ))

end GivenExample

namespace GivenExample
namespace SL2

open MvPolynomial TensorProduct

universe u

noncomputable section

section Defs
variable (k : Type u) [CommRing k]

/-- The defining relation `ad - bc - 1`. -/
def rel : MvPolynomial (Fin 4) k := X 0 * X 3 - X 1 * X 2 - 1

/-- The coordinate ring of `SL₂`. -/
def H : Type u := MvPolynomial (Fin 4) k ⧸ Ideal.span {rel k}

instance : CommRing (H k) := inferInstanceAs (CommRing (MvPolynomial (Fin 4) k ⧸ Ideal.span {rel k}))
instance : Algebra k (H k) := inferInstanceAs (Algebra k (MvPolynomial (Fin 4) k ⧸ Ideal.span {rel k}))

/-- The quotient map. -/
def mk : MvPolynomial (Fin 4) k →ₐ[k] H k := Ideal.Quotient.mkₐ k (Ideal.span {rel k})

theorem mk_surjective : Function.Surjective (mk k) := Ideal.Quotient.mkₐ_surjective k _

theorem mk_eq_zero_iff (p : MvPolynomial (Fin 4) k) : mk k p = 0 ↔ ∃ q, q * rel k = p := by
  rw [← Ideal.mem_span_singleton']
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The four generators. -/
def ga : H k := mk k (X 0)
/-- The four generators. -/
def gb : H k := mk k (X 1)
/-- The four generators. -/
def gc : H k := mk k (X 2)
/-- The four generators. -/
def gd : H k := mk k (X 3)

theorem gen_rel : ga k * gd k - gb k * gc k = 1 := by
  have h : mk k (rel k) = 0 := (mk_eq_zero_iff k _).mpr ⟨1, one_mul _⟩
  simp only [rel, map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

end Defs

section Lift
variable {k : Type u} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]

/-- The universal property. -/
def lift (x0 x1 x2 x3 : B) (hv : x0 * x3 - x1 * x2 = 1) : H k →ₐ[k] B :=
  Ideal.Quotient.liftₐ (Ideal.span {rel k}) (aeval ![x0, x1, x2, x3]) (by
    intro p hp
    rw [Ideal.mem_span_singleton'] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [rel, hv])

variable (x0 x1 x2 x3 : B) (hv : x0 * x3 - x1 * x2 = 1)

@[simp] theorem lift_ga : lift x0 x1 x2 x3 hv (ga k) = x0 :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
@[simp] theorem lift_gb : lift x0 x1 x2 x3 hv (gb k) = x1 :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
@[simp] theorem lift_gc : lift x0 x1 x2 x3 hv (gc k) = x2 :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
@[simp] theorem lift_gd : lift x0 x1 x2 x3 hv (gd k) = x3 :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)

theorem hom_ext {f g : H k →ₐ[k] B} (h0 : f (ga k) = g (ga k)) (h1 : f (gb k) = g (gb k))
    (h2 : f (gc k) = g (gc k)) (h3 : f (gd k) = g (gd k)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Lift

section Hopf
variable (k : Type u) [CommRing k]

theorem comul_rel :
    (ga k ⊗ₜ[k] ga k + gb k ⊗ₜ[k] gc k) * (gc k ⊗ₜ[k] gb k + gd k ⊗ₜ[k] gd k) -
      (ga k ⊗ₜ[k] gb k + gb k ⊗ₜ[k] gd k) * (gc k ⊗ₜ[k] ga k + gd k ⊗ₜ[k] gc k) = 1 := by
  have h := gen_rel k
  have e : ∀ x y : H k, x ⊗ₜ[k] y = (x ⊗ₜ[k] (1 : H k)) * ((1 : H k) ⊗ₜ[k] y) := by
    intro x y; simp
  have h1 : (ga k ⊗ₜ[k] (1 : H k)) * (gd k ⊗ₜ[k] (1 : H k)) -
      (gb k ⊗ₜ[k] (1 : H k)) * (gc k ⊗ₜ[k] (1 : H k)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← sub_tmul,
      one_mul, h]
    rfl
  have h2 : ((1 : H k) ⊗ₜ[k] ga k) * ((1 : H k) ⊗ₜ[k] gd k) -
      ((1 : H k) ⊗ₜ[k] gb k) * ((1 : H k) ⊗ₜ[k] gc k) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← tmul_sub,
      one_mul, h]
    rfl
  rw [e (ga k) (ga k), e (gb k) (gc k), e (gc k) (gb k), e (gd k) (gd k), e (ga k) (gb k),
    e (gb k) (gd k), e (gc k) (ga k), e (gd k) (gc k)]
  linear_combination (((1 : H k) ⊗ₜ[k] ga k) * ((1 : H k) ⊗ₜ[k] gd k) -
    ((1 : H k) ⊗ₜ[k] gb k) * ((1 : H k) ⊗ₜ[k] gc k)) * h1 + h2

/-- Comultiplication: matrix multiplication. -/
def comulHom : H k →ₐ[k] H k ⊗[k] H k :=
  lift (ga k ⊗ₜ[k] ga k + gb k ⊗ₜ[k] gc k) (ga k ⊗ₜ[k] gb k + gb k ⊗ₜ[k] gd k)
    (gc k ⊗ₜ[k] ga k + gd k ⊗ₜ[k] gc k) (gc k ⊗ₜ[k] gb k + gd k ⊗ₜ[k] gd k) (comul_rel k)

/-- Counit: the identity matrix. -/
def counitHom : H k →ₐ[k] k := lift 1 0 0 1 (by ring)

/-- Antipode: the inverse matrix. -/
def antipodeHom : H k →ₐ[k] H k :=
  lift (gd k) (-gb k) (-gc k) (ga k) (by linear_combination gen_rel k)

@[simp] theorem comulHom_ga : comulHom k (ga k) = ga k ⊗ₜ[k] ga k + gb k ⊗ₜ[k] gc k := lift_ga ..
@[simp] theorem comulHom_gb : comulHom k (gb k) = ga k ⊗ₜ[k] gb k + gb k ⊗ₜ[k] gd k := lift_gb ..
@[simp] theorem comulHom_gc : comulHom k (gc k) = gc k ⊗ₜ[k] ga k + gd k ⊗ₜ[k] gc k := lift_gc ..
@[simp] theorem comulHom_gd : comulHom k (gd k) = gc k ⊗ₜ[k] gb k + gd k ⊗ₜ[k] gd k := lift_gd ..
@[simp] theorem counitHom_ga : counitHom k (ga k) = 1 := lift_ga ..
@[simp] theorem counitHom_gb : counitHom k (gb k) = 0 := lift_gb ..
@[simp] theorem counitHom_gc : counitHom k (gc k) = 0 := lift_gc ..
@[simp] theorem counitHom_gd : counitHom k (gd k) = 1 := lift_gd ..
@[simp] theorem antipodeHom_ga : antipodeHom k (ga k) = gd k := lift_ga ..
@[simp] theorem antipodeHom_gb : antipodeHom k (gb k) = -gb k := lift_gb ..
@[simp] theorem antipodeHom_gc : antipodeHom k (gc k) = -gc k := lift_gc ..
@[simp] theorem antipodeHom_gd : antipodeHom k (gd k) = ga k := lift_gd ..

instance instBialgebra : Bialgebra k (H k) :=
  Bialgebra.ofAlgHom (comulHom k) (counitHom k)
    (by apply hom_ext <;> simp [tmul_add, add_tmul] <;> abel)
    (by apply hom_ext <;> simp)
    (by apply hom_ext <;> simp)

theorem comul_eq (x : H k) : Coalgebra.comul (R := k) x = comulHom k x := rfl
theorem counit_eq (x : H k) : Coalgebra.counit (R := k) x = counitHom k x := rfl

@[simp] theorem comul_ga :
    Coalgebra.comul (R := k) (ga k) = ga k ⊗ₜ[k] ga k + gb k ⊗ₜ[k] gc k := comulHom_ga k
@[simp] theorem comul_gb :
    Coalgebra.comul (R := k) (gb k) = ga k ⊗ₜ[k] gb k + gb k ⊗ₜ[k] gd k := comulHom_gb k
@[simp] theorem comul_gc :
    Coalgebra.comul (R := k) (gc k) = gc k ⊗ₜ[k] ga k + gd k ⊗ₜ[k] gc k := comulHom_gc k
@[simp] theorem comul_gd :
    Coalgebra.comul (R := k) (gd k) = gc k ⊗ₜ[k] gb k + gd k ⊗ₜ[k] gd k := comulHom_gd k
@[simp] theorem counit_ga : Coalgebra.counit (R := k) (ga k) = 1 := counitHom_ga k
@[simp] theorem counit_gb : Coalgebra.counit (R := k) (gb k) = 0 := counitHom_gb k
@[simp] theorem counit_gc : Coalgebra.counit (R := k) (gc k) = 0 := counitHom_gc k
@[simp] theorem counit_gd : Coalgebra.counit (R := k) (gd k) = 1 := counitHom_gd k

theorem antipode_left :
    (Algebra.TensorProduct.lift (antipodeHom k) (AlgHom.id k (H k))
      (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k (H k)) =
    (Algebra.ofId k (H k)).comp (Bialgebra.counitAlgHom k (H k)) := by
  apply hom_ext <;> simp
  · linear_combination gen_rel k
  · ring
  · ring
  · linear_combination gen_rel k

theorem antipode_right :
    (Algebra.TensorProduct.lift (AlgHom.id k (H k)) (antipodeHom k)
      (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k (H k)) =
    (Algebra.ofId k (H k)).comp (Bialgebra.counitAlgHom k (H k)) := by
  apply hom_ext <;> simp
  · linear_combination gen_rel k
  · ring
  · ring
  · linear_combination gen_rel k

instance instHopfAlgebra : HopfAlgebra k (H k) :=
  HopfAlgebra.ofAlgHom (antipodeHom k) (antipode_left k) (antipode_right k)

end Hopf

section Points
open WithConv HopfAlgebra

section General
variable {k : Type*} [CommRing k] {H' : Type*} [CommRing H'] [HopfAlgebra k H']
  {X' : Type*} [AddCommGroup X'] {R : Type*} [CommRing R] [Algebra k R]

theorem ofAlgHom_val (f : H' →ₐ[k] R) : (Points.ofAlgHom k H' f).val = toConv f := rfl

theorem rootPoint_val (u : H' →ₐ[k] Polynomial k) (x : R) :
    (rootPoint u x).val = toConv ((Polynomial.aeval x).comp u) := rfl

theorem torusPoint_val (torus : H' →ₐ[k] AddMonoidAlgebra k X') (t : Multiplicative X' →* R) :
    (torusPoint torus t).val = toConv ((AddMonoidAlgebra.lift k R X' t).comp torus) := rfl

end General

variable {k : Type u} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

theorem conv_ga (f g : WithConv (H k →ₐ[k] R)) :
    (f * g).ofConv (ga k) = f.ofConv (ga k) * g.ofConv (ga k) + f.ofConv (gb k) * g.ofConv (gc k) := by
  rw [AlgHom.convMul_apply]; simp

theorem conv_gb (f g : WithConv (H k →ₐ[k] R)) :
    (f * g).ofConv (gb k) = f.ofConv (ga k) * g.ofConv (gb k) + f.ofConv (gb k) * g.ofConv (gd k) := by
  rw [AlgHom.convMul_apply]; simp

theorem conv_gc (f g : WithConv (H k →ₐ[k] R)) :
    (f * g).ofConv (gc k) = f.ofConv (gc k) * g.ofConv (ga k) + f.ofConv (gd k) * g.ofConv (gc k) := by
  rw [AlgHom.convMul_apply]; simp

theorem conv_gd (f g : WithConv (H k →ₐ[k] R)) :
    (f * g).ofConv (gd k) = f.ofConv (gc k) * g.ofConv (gb k) + f.ofConv (gd k) * g.ofConv (gd k) := by
  rw [AlgHom.convMul_apply]; simp

theorem points_ext {p q : Points k (H k) R}
    (h0 : p.val.ofConv (ga k) = q.val.ofConv (ga k)) (h1 : p.val.ofConv (gb k) = q.val.ofConv (gb k))
    (h2 : p.val.ofConv (gc k) = q.val.ofConv (gc k)) (h3 : p.val.ofConv (gd k) = q.val.ofConv (gd k)) :
    p = q :=
  Units.ext (WithConv.ext (hom_ext h0 h1 h2 h3))

end Points

section Torus
open LaurentPolynomial
variable (k : Type u) [CommRing k]

/-- The torus: diagonal matrices. -/
def torusAlg : H k →ₐ[k] AddMonoidAlgebra k ℤ :=
  lift (T 1) 0 0 (T (-1)) (by rw [← T_add]; simp)

@[simp] theorem torusAlg_ga : torusAlg k (ga k) = T 1 := lift_ga ..
@[simp] theorem torusAlg_gb : torusAlg k (gb k) = 0 := lift_gb ..
@[simp] theorem torusAlg_gc : torusAlg k (gc k) = 0 := lift_gc ..
@[simp] theorem torusAlg_gd : torusAlg k (gd k) = T (-1) := lift_gd ..

/-- The torus as a bialgebra hom. -/
def torus : H k →ₐc[k] AddMonoidAlgebra k ℤ :=
  BialgHom.ofAlgHom (torusAlg k)
    (by apply hom_ext <;> simp)
    (by apply hom_ext <;> simp)

end Torus

section RootHoms
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

theorem torus_toAlgHom : ((torus k : H k →ₐc[k] AddMonoidAlgebra k ℤ) : H k →ₐ[k] AddMonoidAlgebra k ℤ) = torusAlg k := rfl

theorem torus_surjective : Function.Surjective (torus k) := by
  intro p
  induction p using LaurentPolynomial.induction_on with
  | h_C r => exact ⟨algebraMap k (H k) r, AlgHomClass.commutes (torus k) r⟩
  | h_add hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | h_C_mul_T n r h =>
    obtain ⟨x, hx⟩ := h
    refine ⟨x * ga k, ?_⟩
    rw [map_mul, hx]
    change LaurentPolynomial.C r * T n * torusAlg k (ga k) = _
    rw [torusAlg_ga, mul_assoc, ← T_add]
  | h_C_mul_T_Z n r h =>
    obtain ⟨x, hx⟩ := h
    refine ⟨x * gd k, ?_⟩
    rw [map_mul, hx]
    change LaurentPolynomial.C r * T (-n) * torusAlg k (gd k) = _
    rw [torusAlg_gd, mul_assoc, ← T_add, sub_eq_add_neg]

/-- The upper triangular root subgroup. -/
def u0 : H k →ₐ[k] Polynomial k := lift 1 Polynomial.X 0 1 (by ring)
/-- The lower triangular root subgroup. -/
def u1 : H k →ₐ[k] Polynomial k := lift 1 0 Polynomial.X 1 (by ring)

@[simp] theorem u0_ga : u0 k (ga k) = 1 := lift_ga ..
@[simp] theorem u0_gb : u0 k (gb k) = Polynomial.X := lift_gb ..
@[simp] theorem u0_gc : u0 k (gc k) = 0 := lift_gc ..
@[simp] theorem u0_gd : u0 k (gd k) = 1 := lift_gd ..
@[simp] theorem u1_ga : u1 k (ga k) = 1 := lift_ga ..
@[simp] theorem u1_gb : u1 k (gb k) = 0 := lift_gb ..
@[simp] theorem u1_gc : u1 k (gc k) = Polynomial.X := lift_gc ..
@[simp] theorem u1_gd : u1 k (gd k) = 1 := lift_gd ..

theorem u0_surjective : Function.Surjective (u0 k) := by
  intro p
  refine ⟨Polynomial.aeval (gb k) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, u0_gb, Polynomial.aeval_X_left_apply]

theorem u1_surjective : Function.Surjective (u1 k) := by
  intro p
  refine ⟨Polynomial.aeval (gc k) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, u1_gc, Polynomial.aeval_X_left_apply]

variable {k} {R : Type*} [CommRing R] [Algebra k R]

@[simp] theorem rp_u0_ga (x : R) : (rootPoint (u0 k) x).val.ofConv (ga k) = 1 := by
  simp [rootPoint_val]
@[simp] theorem rp_u0_gb (x : R) : (rootPoint (u0 k) x).val.ofConv (gb k) = x := by
  simp [rootPoint_val]
@[simp] theorem rp_u0_gc (x : R) : (rootPoint (u0 k) x).val.ofConv (gc k) = 0 := by
  simp [rootPoint_val]
@[simp] theorem rp_u0_gd (x : R) : (rootPoint (u0 k) x).val.ofConv (gd k) = 1 := by
  simp [rootPoint_val]
@[simp] theorem rp_u1_ga (x : R) : (rootPoint (u1 k) x).val.ofConv (ga k) = 1 := by
  simp [rootPoint_val]
@[simp] theorem rp_u1_gb (x : R) : (rootPoint (u1 k) x).val.ofConv (gb k) = 0 := by
  simp [rootPoint_val]
@[simp] theorem rp_u1_gc (x : R) : (rootPoint (u1 k) x).val.ofConv (gc k) = x := by
  simp [rootPoint_val]
@[simp] theorem rp_u1_gd (x : R) : (rootPoint (u1 k) x).val.ofConv (gd k) = 1 := by
  simp [rootPoint_val]

theorem lift_T (t : Multiplicative ℤ →* R) (n : ℤ) :
    AddMonoidAlgebra.lift k R ℤ t (T n) = t (Multiplicative.ofAdd n) := by
  rw [T, AddMonoidAlgebra.lift_single, one_smul]

@[simp] theorem tp_ga (t : Multiplicative ℤ →* R) :
    (torusPoint (torusAlg k) t).val.ofConv (ga k) = t (Multiplicative.ofAdd 1) := by
  simp [torusPoint_val, lift_T]
@[simp] theorem tp_gb (t : Multiplicative ℤ →* R) :
    (torusPoint (torusAlg k) t).val.ofConv (gb k) = 0 := by
  simp [torusPoint_val]
@[simp] theorem tp_gc (t : Multiplicative ℤ →* R) :
    (torusPoint (torusAlg k) t).val.ofConv (gc k) = 0 := by
  simp [torusPoint_val]
@[simp] theorem tp_gd (t : Multiplicative ℤ →* R) :
    (torusPoint (torusAlg k) t).val.ofConv (gd k) = t (Multiplicative.ofAdd (-1)) := by
  simp [torusPoint_val, lift_T]

end RootHoms

section RootHomLaws
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

theorem u0_add : rootPoint (u0 k) (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
    rootPoint (u0 k) (MvPolynomial.X 0) * rootPoint (u0 k) (MvPolynomial.X 1) := by
  apply points_ext <;> simp [conv_ga, conv_gb, conv_gc, conv_gd]
  ring

theorem u1_add : rootPoint (u1 k) (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
    rootPoint (u1 k) (MvPolynomial.X 0) * rootPoint (u1 k) (MvPolynomial.X 1) := by
  apply points_ext <;> simp [conv_ga, conv_gb, conv_gc, conv_gd]

variable {k} {R : Type*} [CommRing R] [Algebra k R]

theorem ofAdd_mul (t : Multiplicative ℤ →* R) (m n : ℤ) :
    t (Multiplicative.ofAdd m) * t (Multiplicative.ofAdd n) = t (Multiplicative.ofAdd (m + n)) := by
  rw [← map_mul, ← ofAdd_add]

theorem u0_conj (t : Multiplicative ℤ →* R) (x : R) :
    torusPoint (torusAlg k) t * rootPoint (u0 k) x * (torusPoint (torusAlg k) t)⁻¹ =
    rootPoint (u0 k) (t (Multiplicative.ofAdd 2) * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply points_ext <;>
    simp only [Units.val_mul, conv_ga, conv_gb, conv_gc, conv_gd, rp_u0_ga, rp_u0_gb, rp_u0_gc,
      rp_u0_gd, tp_ga, tp_gb, tp_gc, tp_gd, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  have h : t (Multiplicative.ofAdd 2) * t (Multiplicative.ofAdd (-1)) = t (Multiplicative.ofAdd 1) :=
    ofAdd_mul t 2 (-1)
  linear_combination (-x) * h

theorem u1_conj (t : Multiplicative ℤ →* R) (x : R) :
    torusPoint (torusAlg k) t * rootPoint (u1 k) x * (torusPoint (torusAlg k) t)⁻¹ =
    rootPoint (u1 k) (t (Multiplicative.ofAdd (-2)) * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply points_ext <;>
    simp only [Units.val_mul, conv_ga, conv_gb, conv_gc, conv_gd, rp_u1_ga, rp_u1_gb, rp_u1_gc,
      rp_u1_gd, tp_ga, tp_gb, tp_gc, tp_gd, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  have h : t (Multiplicative.ofAdd (-2)) * t (Multiplicative.ofAdd 1) = t (Multiplicative.ofAdd (-1)) :=
    ofAdd_mul t (-2) 1
  linear_combination (-x) * h

theorem coroot0 (x : Rˣ) (t : Multiplicative ℤ →* R) (h1 : t (Multiplicative.ofAdd 1) = x)
    (h2 : t (Multiplicative.ofAdd (-1)) = (↑x⁻¹ : R)) :
    (rootPoint (u0 k) (x : R) * rootPoint (u1 k) (-(↑x⁻¹ : R)) * rootPoint (u0 k) (x : R)) *
      (rootPoint (u0 k) (1 : R) * rootPoint (u1 k) (-1 : R) * rootPoint (u0 k) (1 : R))⁻¹ =
    torusPoint (torusAlg k) t := by
  rw [mul_inv_eq_iff_eq_mul]
  have hx : (x : R) * (↑x⁻¹ : R) = 1 := Units.mul_inv x
  apply points_ext <;>
    simp only [Units.val_mul, conv_ga, conv_gb, conv_gc, conv_gd, rp_u1_ga, rp_u1_gb, rp_u1_gc,
      rp_u1_gd, rp_u0_ga, rp_u0_gb, rp_u0_gc,
      rp_u0_gd, tp_ga, tp_gb, tp_gc, tp_gd, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
      h1, h2]
  · linear_combination (-1 : R) * hx
  · linear_combination (-x : R) * hx
  · ring
  · linear_combination (-1 : R) * hx

theorem coroot1 (x : Rˣ) (t : Multiplicative ℤ →* R) (h1 : t (Multiplicative.ofAdd 1) = (↑x⁻¹ : R))
    (h2 : t (Multiplicative.ofAdd (-1)) = (x : R)) :
    (rootPoint (u1 k) (x : R) * rootPoint (u0 k) (-(↑x⁻¹ : R)) * rootPoint (u1 k) (x : R)) *
      (rootPoint (u1 k) (1 : R) * rootPoint (u0 k) (-1 : R) * rootPoint (u1 k) (1 : R))⁻¹ =
    torusPoint (torusAlg k) t := by
  rw [mul_inv_eq_iff_eq_mul]
  have hx : (x : R) * (↑x⁻¹ : R) = 1 := Units.mul_inv x
  apply points_ext <;>
    simp only [Units.val_mul, conv_ga, conv_gb, conv_gc, conv_gd, rp_u1_ga, rp_u1_gb, rp_u1_gc,
      rp_u1_gd, rp_u0_ga, rp_u0_gb, rp_u0_gc,
      rp_u0_gd, tp_ga, tp_gb, tp_gc, tp_gd, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
      h1, h2]
  · linear_combination (-1 : R) * hx
  · ring
  · linear_combination (-x : R) * hx
  · linear_combination (-1 : R) * hx

end RootHomLaws

section RootDatum

theorem isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := by
    constructor
    · intro x y h
      have := congrArg (fun f : ℤ →ₗ[ℤ] ℤ => f 1) h
      simpa using this
    · intro f
      refine ⟨f 1, ?_⟩
      ext
      simp
  bijective_right := by
    constructor
    · intro x y h
      have := congrArg (fun f : ℤ →ₗ[ℤ] ℤ => f 1) h
      simpa using this
    · intro f
      refine ⟨f 1, ?_⟩
      ext
      simp

/-- The root datum of `SL₂`. -/
def rootDatum : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul
  root := ⟨![2, -2], by decide⟩
  coroot := ⟨![1, -1], by decide⟩
  root_coroot_two := by decide
  reflectionPerm := fun _ => Equiv.swap 0 1
  reflectionPerm_root := by decide
  reflectionPerm_coroot := by decide

theorem root_zero : rootDatum.root 0 = 2 := rfl
theorem root_one : rootDatum.root 1 = -2 := rfl
theorem coroot_zero : rootDatum.coroot 0 = 1 := rfl
theorem coroot_one : rootDatum.coroot 1 = -1 := rfl
theorem reflectionPerm_zero : rootDatum.reflectionPerm 0 0 = 1 := rfl
theorem reflectionPerm_one : rootDatum.reflectionPerm 1 1 = 0 := rfl
theorem coroot'_zero (n : ℤ) : rootDatum.coroot' 0 n = n := mul_one n
theorem coroot'_one (n : ℤ) : rootDatum.coroot' 1 n = -n := by
  change n * (-1) = -n
  ring

/-- The base `{α}`. -/
def base : rootDatum.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by decide)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by decide)
  root_mem_or_neg_mem := by
    intro i
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
  coroot_mem_or_neg_mem := by
    intro i
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)

theorem isPos_zero : base.IsPos 0 := RootPairing.Base.isPos_of_mem_support (by simp [base])

theorem not_isPos_one : ¬ base.IsPos 1 := by
  have h := RootPairing.Base.IsPos.neg_iff_not base 1
  intro h1
  exact h.mp isPos_zero h1

theorem isPos_iff (i : Fin 2) : base.IsPos i ↔ i = 0 := by
  fin_cases i
  · simp [isPos_zero]
  · simp [not_isPos_one]

end RootDatum

section BigCell
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

/-- The two root homomorphisms. -/
def uu : Fin 2 → (H k →ₐ[k] Polynomial k) := ![u0 k, u1 k]

/-- The coordinate ring of the big cell. -/
abbrev A : Type u := MvPolynomial (Fin 2) (AddMonoidAlgebra k ℤ)

/-- The universal torus point of the big cell. -/
def tau : Multiplicative ℤ →* A k :=
  (MvPolynomial.C : AddMonoidAlgebra k ℤ →+* A k).toMonoidHom.comp (AddMonoidAlgebra.of k ℤ)

theorem tau_apply (n : ℤ) : tau k (Multiplicative.ofAdd n) = MvPolynomial.C (T n) := rfl

/-- The big cell map. -/
def bigCell : H k →ₐ[k] A k :=
  bigCellMap (torusAlg k) (uu k) [1] [0]

theorem bigCell_eq : bigCell k = ofConv (rootPoint (u1 k) (MvPolynomial.X 1 : A k) *
    torusPoint (torusAlg k) (tau k) * rootPoint (u0 k) (MvPolynomial.X 0 : A k)).val := by
  simp [bigCell, bigCellMap, uu, tau]

theorem bigCell_gens :
    bigCell k (ga k) = MvPolynomial.C (T 1) ∧
    bigCell k (gb k) = MvPolynomial.C (T 1) * MvPolynomial.X 0 ∧
    bigCell k (gc k) = MvPolynomial.X 1 * MvPolynomial.C (T 1) ∧
    bigCell k (gd k) =
      MvPolynomial.X 1 * MvPolynomial.C (T 1) * MvPolynomial.X 0 + MvPolynomial.C (T (-1)) := by
  rw [bigCell_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_mul, conv_ga, conv_gb, conv_gc, conv_gd, rp_u1_ga, rp_u1_gb, rp_u1_gc,
      rp_u1_gd, rp_u0_ga, rp_u0_gb, rp_u0_gc, rp_u0_gd, tp_ga, tp_gb, tp_gc, tp_gd, mul_one,
      one_mul, mul_zero, zero_mul, add_zero, zero_add, tau_apply]

theorem bigCell_ga : bigCell k (ga k) = MvPolynomial.C (T 1) := (bigCell_gens k).1

theorem bigCell_gb : bigCell k (gb k) = MvPolynomial.C (T 1) * MvPolynomial.X 0 :=
  (bigCell_gens k).2.1

theorem bigCell_gc : bigCell k (gc k) = MvPolynomial.X 1 * MvPolynomial.C (T 1) :=
  (bigCell_gens k).2.2.1

theorem bigCell_gd : bigCell k (gd k) =
    MvPolynomial.X 1 * MvPolynomial.C (T 1) * MvPolynomial.X 0 + MvPolynomial.C (T (-1)) :=
  (bigCell_gens k).2.2.2

end BigCell

section BigCellDense
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

theorem isUnit_bigCell_ga : IsUnit (bigCell k (ga k)) := by
  rw [bigCell_ga]
  refine IsUnit.of_mul_eq_one (MvPolynomial.C (T (-1))) ?_
  rw [← map_mul, ← T_add]
  simp

/-- The elements of the big cell ring that come from `H` up to a power of `a`. -/
def Good (p : A k) : Prop := ∃ (h : H k) (n : ℕ), p * bigCell k (ga k) ^ n = bigCell k h

variable {k}

theorem good_map (h : H k) : Good k (bigCell k h) := ⟨h, 0, by simp⟩

theorem good_one : Good k 1 := by
  simpa using good_map (1 : H k)

theorem good_add {p q : A k} (hp : Good k p) (hq : Good k q) : Good k (p + q) := by
  obtain ⟨h, n, hh⟩ := hp
  obtain ⟨h', n', hh'⟩ := hq
  refine ⟨h * ga k ^ n' + h' * ga k ^ n, n + n', ?_⟩
  simp only [map_add, map_mul, map_pow, ← hh, ← hh']
  ring

theorem good_mul {p q : A k} (hp : Good k p) (hq : Good k q) : Good k (p * q) := by
  obtain ⟨h, n, hh⟩ := hp
  obtain ⟨h', n', hh'⟩ := hq
  refine ⟨h * h', n + n', ?_⟩
  simp only [map_mul, ← hh, ← hh']
  ring

theorem good_pow {p : A k} (hp : Good k p) (n : ℕ) : Good k (p ^ n) := by
  induction n with
  | zero => simpa using good_one
  | succ n ih => rw [pow_succ]; exact good_mul ih hp

theorem good_T_one : Good k (MvPolynomial.C (T 1)) := by
  simpa [bigCell_ga] using good_map (ga k)

theorem good_T_neg_one : Good k (MvPolynomial.C (T (-1))) := by
  refine ⟨1, 1, ?_⟩
  rw [bigCell_ga, pow_one, ← map_mul, ← T_add]
  simp

theorem good_X (i : Fin 2) : Good k (MvPolynomial.X i) := by
  fin_cases i
  · refine ⟨gb k, 1, ?_⟩
    rw [bigCell_ga, bigCell_gb, pow_one, mul_comm]
    rfl
  · refine ⟨gc k, 1, ?_⟩
    rw [bigCell_ga, bigCell_gc, pow_one]
    rfl

theorem good_T (n : ℤ) : Good k (MvPolynomial.C (T n)) := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have := good_pow (good_T_one (k := k)) j
    rwa [← map_pow, T_pow, mul_one] at this
  · have := good_pow (good_T_neg_one (k := k)) j
    rwa [← map_pow, T_pow, mul_neg, mul_one] at this

theorem good_C (q : AddMonoidAlgebra k ℤ) : Good k (MvPolynomial.C q) := by
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact good_add hp hq
  | C_mul_T n r =>
    rw [map_mul]
    refine good_mul ?_ (good_T n)
    have := good_map (algebraMap k (H k) r)
    rwa [AlgHom.commutes] at this

theorem good_all (p : A k) : Good k p := by
  induction p using MvPolynomial.induction_on with
  | C q => exact good_C q
  | add p q hp hq => exact good_add hp hq
  | mul_X p i hp => exact good_mul hp (good_X i)

end BigCellDense

section BigCellInj
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

theorem finSucc_rel : MvPolynomial.finSuccEquiv k 3 (rel k) =
    Polynomial.X * Polynomial.C (MvPolynomial.X 2) -
      Polynomial.C (MvPolynomial.X 0) * Polynomial.C (MvPolynomial.X 1) - 1 := by
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [rel, h1, h2, h3, map_sub, map_sub, map_mul, map_mul, map_one, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ,
    MvPolynomial.finSuccEquiv_X_succ]

theorem ga_mul_cancel [IsDomain k] (h : H k) (hh : h * ga k = 0) : h = 0 := by
  obtain ⟨P, rfl⟩ := mk_surjective k h
  have h1 : mk k (P * MvPolynomial.X 0) = 0 := by rw [map_mul]; exact hh
  obtain ⟨q, hq⟩ := (mk_eq_zero_iff k _).mp h1
  have he : MvPolynomial.finSuccEquiv k 3 q * MvPolynomial.finSuccEquiv k 3 (rel k) =
      MvPolynomial.finSuccEquiv k 3 P * Polynomial.X := by
    rw [← map_mul, hq, map_mul, MvPolynomial.finSuccEquiv_X_zero]
  have hrel0 : (MvPolynomial.finSuccEquiv k 3 (rel k)).coeff 0 =
      -(MvPolynomial.X 0 * MvPolynomial.X 1) - 1 := by
    rw [finSucc_rel]
    simp
  have hne : (MvPolynomial.finSuccEquiv k 3 (rel k)).coeff 0 ≠ 0 := by
    rw [hrel0]
    intro h0
    have := congrArg MvPolynomial.constantCoeff h0
    simp at this
  have h0 : (MvPolynomial.finSuccEquiv k 3 q).coeff 0 *
      (MvPolynomial.finSuccEquiv k 3 (rel k)).coeff 0 = 0 := by
    rw [← Polynomial.mul_coeff_zero, he, Polynomial.coeff_mul_X_zero]
  have hq0 : (MvPolynomial.finSuccEquiv k 3 q).coeff 0 = 0 :=
    (mul_eq_zero.mp h0).resolve_right hne
  obtain ⟨q', hq'⟩ := Polynomial.X_dvd_iff.mpr hq0
  have hP : MvPolynomial.finSuccEquiv k 3 P = q' * MvPolynomial.finSuccEquiv k 3 (rel k) := by
    have hX : (Polynomial.X : Polynomial (MvPolynomial (Fin 3) k)) ≠ 0 := Polynomial.X_ne_zero
    apply mul_right_cancel₀ hX
    rw [← he, hq']
    ring
  refine (mk_eq_zero_iff k P).mpr ⟨(MvPolynomial.finSuccEquiv k 3).symm q', ?_⟩
  apply (MvPolynomial.finSuccEquiv k 3).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hP]

theorem ga_mem_nonZeroDivisors [IsDomain k] : ga k ∈ nonZeroDivisors (H k) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ga_mul_cancel k x (by rw [mul_comm]; exact hx), fun x hx => ga_mul_cancel k x hx⟩

/-- The localization of `H` at `a`. -/
abbrev L : Type u := Localization.Away (ga k)

/-- The inverse of `a`. -/
def invA : L k := IsLocalization.Away.invSelf (ga k)

theorem ga_mul_invA : algebraMap (H k) (L k) (ga k) * invA k = 1 :=
  IsLocalization.Away.mul_invSelf (ga k)

/-- `a` as a unit. -/
def unitA : (L k)ˣ :=
  ⟨algebraMap (H k) (L k) (ga k), invA k, ga_mul_invA k, by rw [mul_comm]; exact ga_mul_invA k⟩

/-- The inverse of the big cell map, on the torus part. -/
def psiT : AddMonoidAlgebra k ℤ →ₐ[k] L k :=
  AddMonoidAlgebra.lift k (L k) ℤ ((Units.coeHom (L k)).comp (zpowersHom (L k)ˣ (unitA k)))

/-- The inverse of the big cell map. -/
def psi : A k →ₐ[k] L k :=
  MvPolynomial.aevalTower (psiT k)
    ![algebraMap (H k) (L k) (gb k) * invA k, algebraMap (H k) (L k) (gc k) * invA k]

theorem psiT_T_one : psiT k (T 1) = algebraMap (H k) (L k) (ga k) := by
  rw [psiT, lift_T]
  simp [unitA]

theorem psiT_T_neg_one : psiT k (T (-1)) = invA k := by
  rw [psiT, lift_T]
  simp [unitA]

theorem psi_comp : (psi k).comp (bigCell k) = IsScalarTower.toAlgHom k (H k) (L k) := by
  have hr := congrArg (algebraMap (H k) (L k)) (gen_rel k)
  simp only [map_sub, map_mul, map_one] at hr
  have hi := ga_mul_invA k
  apply hom_ext
  · simp [bigCell_ga, psi, psiT_T_one]
  · simp [bigCell_gb, psi, psiT_T_one]
    linear_combination (algebraMap (H k) (L k) (gb k)) * hi
  · simp [bigCell_gc, psi, psiT_T_one]
    linear_combination (algebraMap (H k) (L k) (gc k)) * hi
  · simp [bigCell_gd, psi, psiT_T_one, psiT_T_neg_one]
    linear_combination (algebraMap (H k) (L k) (gb k) * algebraMap (H k) (L k) (gc k) * invA k +
      algebraMap (H k) (L k) (gd k)) * hi - invA k * hr

theorem bigCell_injective [IsDomain k] : Function.Injective (bigCell k) := by
  have hinj : Function.Injective (algebraMap (H k) (L k)) :=
    IsLocalization.injective (L k) (M := Submonoid.powers (ga k))
      (Submonoid.powers_le.mpr (ga_mem_nonZeroDivisors k))
  intro x y hxy
  apply hinj
  have h := congrArg (psi k) hxy
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, psi_comp] at h
  exact h

end BigCellInj

section Group
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

theorem cocharacterPoint_apply {X' : Type*} [AddCommGroup X'] {R : Type*} [CommRing R]
    (c : X' →ₗ[ℤ] ℤ) (x : Rˣ) (n : X') :
    cocharacterPoint c x (Multiplicative.ofAdd n) = ((x ^ (c n) : Rˣ) : R) := rfl

theorem isRootHom_u0 :
    IsRootHom ((torus k : H k →ₐc[k] AddMonoidAlgebra k ℤ) : H k →ₐ[k] AddMonoidAlgebra k ℤ)
      (rootDatum.root 0) (uu k 0) :=
  ⟨u0_surjective k, u0_add k, u0_conj _ _⟩

theorem isRootHom_u1 :
    IsRootHom ((torus k : H k →ₐc[k] AddMonoidAlgebra k ℤ) : H k →ₐ[k] AddMonoidAlgebra k ℤ)
      (rootDatum.root 1) (uu k 1) :=
  ⟨u1_surjective k, u1_add k, u1_conj _ _⟩

theorem corootRel0 :
    (rootPoint (uu k 0) (universalUnit k : LaurentPolynomial k) *
        rootPoint (uu k (rootDatum.reflectionPerm 0 0))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (uu k 0) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (uu k 0) (1 : LaurentPolynomial k) *
        rootPoint (uu k (rootDatum.reflectionPerm 0 0)) (-1 : LaurentPolynomial k) *
        rootPoint (uu k 0) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint ((torus k : H k →ₐc[k] AddMonoidAlgebra k ℤ) : H k →ₐ[k] AddMonoidAlgebra k ℤ)
        (cocharacterPoint (rootDatum.coroot' 0) (universalUnit k)) := by
  refine coroot0 (k := k) (universalUnit k) _ ?_ ?_
  · rw [cocharacterPoint_apply, coroot'_zero, zpow_one]
  · rw [cocharacterPoint_apply, coroot'_zero, zpow_neg_one]

theorem corootRel1 :
    (rootPoint (uu k 1) (universalUnit k : LaurentPolynomial k) *
        rootPoint (uu k (rootDatum.reflectionPerm 1 1))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (uu k 1) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (uu k 1) (1 : LaurentPolynomial k) *
        rootPoint (uu k (rootDatum.reflectionPerm 1 1)) (-1 : LaurentPolynomial k) *
        rootPoint (uu k 1) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint ((torus k : H k →ₐc[k] AddMonoidAlgebra k ℤ) : H k →ₐ[k] AddMonoidAlgebra k ℤ)
        (cocharacterPoint (rootDatum.coroot' 1) (universalUnit k)) := by
  refine coroot1 (k := k) (universalUnit k) _ ?_ ?_
  · rw [cocharacterPoint_apply, coroot'_one, zpow_neg_one]
  · rw [cocharacterPoint_apply, coroot'_one, neg_neg, zpow_one]

/-- `SL₂` as a split reductive group. -/
def G [IsDomain k] : SplitReductiveGroup k (H k) (Fin 2) ℤ ℤ where
  rootDatum := rootDatum
  torus := torus k
  torus_surjective := torus_surjective k
  exists_rootHom := by
    refine ⟨uu k, ?_, ?_, base, [1], [0], List.nodup_singleton 1, List.nodup_singleton 0, ?_, ?_,
      bigCell_injective k, ga k, isUnit_bigCell_ga k, good_all⟩
    · intro i
      match i with
      | 0 => exact isRootHom_u0 k
      | 1 => exact isRootHom_u1 k
    · intro i
      match i with
      | 0 => exact corootRel0 k
      | 1 => exact corootRel1 k
    · intro i
      rw [isPos_iff]
      match i with
      | 0 => simp
      | 1 => simp
    · intro i
      rw [isPos_iff]
      simp

end Group

section Chevalley
open LaurentPolynomial WithConv HopfAlgebra
variable (k : Type u) [CommRing k]

/-- The Chevalley involution `g ↦ (gᵀ)⁻¹`, as an algebra map. -/
def thetaAlg : H k →ₐ[k] H k :=
  lift (gd k) (-gc k) (-gb k) (ga k) (by linear_combination gen_rel k)

@[simp] theorem thetaAlg_ga : thetaAlg k (ga k) = gd k := lift_ga ..
@[simp] theorem thetaAlg_gb : thetaAlg k (gb k) = -gc k := lift_gb ..
@[simp] theorem thetaAlg_gc : thetaAlg k (gc k) = -gb k := lift_gc ..
@[simp] theorem thetaAlg_gd : thetaAlg k (gd k) = ga k := lift_gd ..

theorem thetaAlg_comp : (thetaAlg k).comp (thetaAlg k) = AlgHom.id k (H k) := by
  apply hom_ext <;> simp

/-- The Chevalley involution as an algebra equivalence. -/
def thetaEquiv : H k ≃ₐ[k] H k :=
  AlgEquiv.ofAlgHom (thetaAlg k) (thetaAlg k) (thetaAlg_comp k) (thetaAlg_comp k)

theorem thetaEquiv_coe : ((thetaEquiv k : H k ≃ₐ[k] H k) : H k →ₐ[k] H k) = thetaAlg k := rfl

/-- The Chevalley involution. -/
def theta : H k ≃ₐc[k] H k :=
  BialgEquiv.ofAlgEquiv (thetaEquiv k)
    (by
      rw [thetaEquiv_coe]
      apply hom_ext <;> simp)
    (by
      rw [thetaEquiv_coe]
      apply hom_ext <;> simp [neg_tmul, tmul_neg] <;> abel)

theorem theta_apply (h : H k) : theta k h = thetaAlg k h := rfl

theorem mapDomain_T (n : ℤ) :
    AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ) (T n) = T (-n) :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

theorem isChevalley [IsDomain k] : (G k).IsChevalleyInvolution (theta k) where
  involutive := by
    intro h
    rw [theta_apply, theta_apply, ← AlgHom.comp_apply, thetaAlg_comp]
    rfl
  torus_comp := by
    change (torusAlg k).comp (thetaAlg k) =
      (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ) :
        AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k ℤ).comp (torusAlg k)
    apply hom_ext <;>
      simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, thetaAlg_ga,
        thetaAlg_gb, thetaAlg_gc, thetaAlg_gd, torusAlg_ga, torusAlg_gb, torusAlg_gc, torusAlg_gd,
        mapDomain_T, map_neg, map_zero, neg_zero, neg_neg]

theorem T_one_ne [Nontrivial k] : (T 1 : AddMonoidAlgebra k ℤ) ≠ T (-1) := by
  intro h
  have h1 := congrArg (fun p : AddMonoidAlgebra k ℤ => p.coeff 1) h
  simp at h1

theorem not_isChevalley [IsDomain k] :
    ¬ (G k).IsChevalleyInvolution (BialgEquiv.refl k (H k)) := by
  intro h
  have h0 : (torusAlg k).comp (AlgHom.id k (H k)) =
      (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ) :
        AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k ℤ).comp (torusAlg k) := h.torus_comp
  have h1 := congrArg (fun f : H k →ₐ[k] AddMonoidAlgebra k ℤ => f (ga k)) h0
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, torusAlg_ga, mapDomain_T, AlgHom.id_apply] at h1
  exact T_one_ne k h1

end Chevalley

end

end SL2

theorem solution : target :=
  ⟨⟨ℚ, _, SL2.H ℚ, _, _, Fin 2, ℤ, ℤ, _, _, _, _, _, SL2.G ℚ, SL2.theta ℚ,
      inferInstance, Bialgebra.nontrivial ℚ, inferInstance, inferInstance, inferInstance,
      SL2.isChevalley ℚ⟩,
    ⟨ℚ, _, SL2.H ℚ, _, _, Fin 2, ℤ, ℤ, _, _, _, _, _, SL2.G ℚ, BialgEquiv.refl ℚ (SL2.H ℚ),
      inferInstance, Bialgebra.nontrivial ℚ, inferInstance, inferInstance, inferInstance,
      SL2.not_isChevalley ℚ⟩⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for
`IsChevalleyInvolution`. -/
theorem example_IsChevalleyInvolution : (GivenExample.SL2.G ℚ).IsChevalleyInvolution (GivenExample.SL2.theta ℚ) :=
  GivenExample.SL2.isChevalley ℚ

end Given_0aa87a6b

