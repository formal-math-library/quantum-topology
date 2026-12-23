import Canon.Lemmas.FurtherTheory.CharacterVariety.TwistSquare
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionLowest
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonForm

/-!
# The twist of the R-matrix on highest weight vectors

The exchange of the factors after the R-matrix of `Rep_q(G)` is the inverse of Lusztig's braiding
of `q^B`.  Over an integral domain in which `2 ≠ 0` and `q` is not a root of unity its twist is
the inverse of the twist of Lusztig's braiding, since the two agree on lowest weight vectors.  So
the inverse square of the twist is `q^(2 B (λ, λ + 2ρ))` on the highest weight vectors of degree
`λ`.

* `Checks.TwistValue.braidTwist_symm_eq_twist`: the comparison of the twists.
* `Checks.TwistValue.twistSqInv_apply_of_forall_E_eq_zero`: the value on highest weight vectors.
-/

noncomputable section

namespace Checks.TwistValue

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
  FurtherTheory.CharacterVariety

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- The R-matrix on a lowest weight vector and a homogeneous vector. -/
theorem rMatrix_tmul_of_forall_F_eq_zero (V W : FreeLusztigRep G k q) {x y : Λ} {v : V.obj.V}
    {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hF : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0) :
    rMatrix D V W (v ⊗ₜ[k] w) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_F_apply_eq_zero W.obj V.obj
      isQuasiRMatrix_quasiFamily w hv hF, TensorProduct.comm_tmul]

/-- The Drinfeld operator of the R-matrix on a lowest weight vector. -/
theorem drinfeldOperator_apply_of_forall_F_eq_zero (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x)
    (hF : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0) :
    drinfeldOperator D V v = ((D.bicharacter x x : kˣ) : k) • v := by
  have : Module.Finite k V.obj.V := V.property.1
  have : Module.Free k V.obj.V := V.property.2
  refine (Module.evalEquiv k V.obj.V).injective
    (LusztigRep.linearMap_ext (V := V.obj.dual) fun y (f : Module.Dual k V.obj.V) hf => ?_)
  refine (Module.apply_evalEquiv_symm_apply k V.obj.V f _).trans ?_
  have h : rMatrix D V ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩ (v ⊗ₜ[k] f) =
      (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] f) :=
    rMatrix_tmul_of_forall_F_eq_zero D V _ hv hf hF
  refine (congrArg (contractLeft k V.obj.V ∘ₗ (TensorProduct.comm k V.obj.V _).toLinearMap) h).trans
    ((map_smul _ _ _).trans ?_)
  change (((D.bicharacter x y)⁻¹ : kˣ) : k) * f v = f (((D.bicharacter x x : kˣ) : k) • v)
  rw [map_smul, smul_eq_mul]
  by_cases hy : y + x = 0
  · rw [eq_neg_of_add_eq_zero_left hy, RibbonDatum.bicharacter, map_neg, zpow_neg, inv_inv]
    rfl
  · rw [V.obj.apply_eq_zero_of_mem_dualWeight hy hf hv, mul_zero, mul_zero]

/-- The twist of the R-matrix on a lowest weight vector. -/
theorem braidTwist_apply_of_forall_F_eq_zero (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x)
    (hF : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0) :
    ((braidTwist D).hom.app V).hom.1 v =
      (((D.bicharacter x x)⁻¹ * D.bicharacter x G.twoRho : kˣ) : k) • v := by
  obtain ⟨t, ht⟩ : ∃ t : V.obj ⟶ V.obj, t = ((braidTwist D).hom.app V).hom := ⟨_, rfl⟩
  have h := drinfeldOperator_braidTwist D V hv
  rw [← ht] at h ⊢
  rw [drinfeldOperator_apply_of_forall_F_eq_zero D V (t.2.2 x v hv) fun i n hn => by
    rw [← LinearMap.comp_apply, ← t.2.1, LinearMap.comp_apply, hF i n hn, map_zero]] at h
  rw [Units.val_mul, mul_smul, ← h, smul_smul, Units.inv_mul, one_smul]

/-- The function `q^B` is a braiding form. -/
theorem isBraidingForm_bicharacter :
    Uq.IsBraidingForm G q fun x y => D.bicharacter x y :=
  ReductiveDatum.isBraidingForm_zpow D.qRoot_zpow D.form_root D.form_symm

/-- The scalar of the pivotal element, with the trivial sign. -/
theorem pivotUnit_zero_eq (x : Λ) :
    G.pivotUnit q (0 : Λ →+ ZMod 2) x = D.bicharacter x G.twoRho := by
  rw [ReductiveDatum.pivotUnit, ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow D.form_root]
  simp [weightSign, RibbonDatum.bicharacter, ReductiveDatum.twoRho]

variable [IsDomain k] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

include h2 in
/-- The twist of the R-matrix is the inverse of the twist of Lusztig's braiding of `q^B`. -/
theorem braidTwist_symm_eq_twist :
    letI := FreeLusztigRep.braidedCategory hq (isBraidingForm_bicharacter D)
    (braidTwist D).symm = FreeLusztigRep.twist (0 : Λ →+ ZMod 2) fun _ => rfl := by
  let _ := FreeLusztigRep.braidedCategory hq (isBraidingForm_bicharacter D)
  refine Iso.ext (NatTrans.ext (funext fun V => ?_))
  have hid : (FreeLusztigRep.twist (k := k) (q := q) (0 : Λ →+ ZMod 2) fun _ => rfl).hom.app V ≫
      (braidTwist D).hom.app V = 𝟙 V := by
    have : FaithfulSMul k (AlgebraicClosure (FractionRing k)) :=
      FaithfulSMul.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
    have : Module.Flat k (AlgebraicClosure (FractionRing k)) :=
      Module.Flat.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
    have : Module.Finite k V.obj.V := V.property.1
    have : Module.Free k V.obj.V := V.property.2
    have hqL := FreeLusztigRep.algebraicClosure_pow_ne_one hq
    obtain ⟨u, hu⟩ := G.isFiniteType.exists_isLongestWord
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext_of_forall_F_apply_eq_zero
      (L := AlgebraicClosure (FractionRing k)) rfl hqL
      (FreeLusztigRep.algebraicClosure_two_ne_zero h2) fun y g hg hF => ?_)
    have h₁ := LusztigRep.apply_eq_smul_of_forall_F_apply_eq_zero
      (L := AlgebraicClosure (FractionRing k)) rfl hqL V.obj hu
      ((FreeLusztigRep.twist (k := k) (q := q) (0 : Λ →+ ZMod 2) fun _ => rfl).hom.app V).hom
      (fun x => ((G.pivotUnit q (0 : Λ →+ ZMod 2) x * D.bicharacter x x : kˣ) : k))
      (fun x v hv hE => FreeLusztigRep.twist_braidedCategory_hom_app_apply hq
        (isBraidingForm_bicharacter D) 0 (fun _ => rfl) V hv hE) hg hF
    have h₂ := braidTwist_apply_of_forall_F_eq_zero D V hg fun i n hn =>
      V.obj.rho_F_apply_eq_zero_of_one (L := AlgebraicClosure (FractionRing k)) rfl hqL (hF i) hn
    refine (congrArg ((braidTwist D).hom.app V).hom.1 h₁).trans ((map_smul _ _ _).trans ?_)
    rw [h₂, smul_smul, ← Units.val_mul, G.pivotUnit_weightWord q (fun _ => rfl) hu,
      (isBraidingForm_bicharacter D).weightWord, pivotUnit_zero_eq D,
      (isBraidingForm_bicharacter D).neg_left, mul_assoc, mul_inv_cancel_left, inv_mul_cancel,
      Units.val_one, one_smul]
    rfl
  exact ((Iso.comp_hom_eq_id ((braidTwist D).app V)).1 hid).symm

include h2 hq in
/-- **The inverse square of the twist on highest weight vectors** of degree `x` is
`q^(2 B (x, x + 2ρ))`. -/
theorem twistSqInv_apply_of_forall_E_eq_zero (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x)
    (hE : ∀ i, V.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) :
    twistSqInv D V v = ((D.bicharacter x (x + G.twoRho) ^ 2 : kˣ) : k) • v := by
  let _ := FreeLusztigRep.braidedCategory hq (isBraidingForm_bicharacter D)
  have h : ((braidTwist D).inv.app V).hom.1 v =
      ((D.bicharacter x (x + G.twoRho) : kˣ) : k) • v := by
    have h₁ := FreeLusztigRep.twist_braidedCategory_hom_app_apply hq
      (isBraidingForm_bicharacter D) 0 (fun _ => rfl) V hv hE
    rw [← braidTwist_symm_eq_twist D h2 hq, pivotUnit_zero_eq D, mul_comm,
      ← (isBraidingForm_bicharacter D).add_right] at h₁
    exact h₁
  rw [twistSqInv_eq]
  refine (congrArg ((braidTwist D).inv.app V).hom.1 h).trans ((map_smul _ _ _).trans ?_)
  rw [h, smul_smul, ← Units.val_mul, sq]

end Checks.TwistValue
