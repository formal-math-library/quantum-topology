/-
The R-matrix against objects invariant under the small quantum group.
-/
import Canon.ChainFactorization.RMatrix
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.SmallQuasiR
import Canon.Lemmas.QuantumGroup.SmallFrobenius.OrderRelations
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.QuantumGroup.FrobeniusBraiding

/-!
# The R-matrix is trivial against invariants of the small quantum group

Let `ℓ` be the order of `q` and let the `ℓ`-th power of the chosen root of `q` be `1`.  If all
vectors of an object `V` are invariant under the small quantum group, then the R-matrix of `V`
with every object, in either order, is the identity, and so are its inverse and the inverse
square of the twist of `V`.

* `ChainFactorization.rMatrix_eq_one_left`, `ChainFactorization.rMatrix_eq_one_right`,
  `ChainFactorization.rMatrixInv_eq_one_left`, `ChainFactorization.rMatrixInv_eq_one_right`,
  `ChainFactorization.rMatrixOp_eq_one_left`, `ChainFactorization.rMatrixOp_eq_one_right`,
  `ChainFactorization.twistSqInv_eq_one`.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The representation on an object invariant under the small quantum group kills it. -/
theorem killsSmall_of_smallInvariants (hq : G.IsFrobeniusOrder q) {V : LusztigRep G ℂ q}
    (hV : V.smallInvariants = ⊤) : RestrictedUq.KillsSmall V.ρ (orderOf q) :=
  have h : ∀ _v : V.V, _ := fun v => V.mem_smallInvariants.1 (hV ▸ Submodule.mem_top (x := v))
  ⟨hq.one_lt, hq.odd, hq.isPrimitiveRoot_pow_d, fun i => LinearMap.ext fun v => (h v).1 i,
    fun i => LinearMap.ext fun v => (h v).2.1 i, fun μ => LinearMap.ext fun v => (h v).2.2 μ⟩

/-- The components of positive degree of the quasi-R-matrix vanish on a tensor product with a
factor invariant under the small quantum group. -/
theorem flipAction_quasiFamily_eq_zero (hq : G.IsFrobeniusOrder q) {V W : LusztigRep G ℂ q}
    (h : V.smallInvariants = ⊤ ∨ W.smallInvariants = ⊤) {ν : I →₀ ℤ} (hν : ν ≠ 0) :
    LusztigRep.flipAction V W (quasiFamily G q ν) = 0 := by
  classical
  have hmap : Algebra.TensorProduct.map
      (W.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q))
      (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)) (quasiFamily G q ν) = 0 := by
    rcases h with h | h
    · exact isQuasiRMatrix_map_right_eq_zero _ G.isFiniteType hq.one_lt hq.odd
        hq.isPrimitiveRoot_pow_d (fun i n hn => by
          rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_E,
            (killsSmall_of_smallInvariants hq h).map_E_of_not_dvd i hn]) _
        isQuasiRMatrix_quasiFamily hν
    · exact isQuasiRMatrix_map_left_eq_zero _ G.isFiniteType hq.one_lt hq.odd
        hq.isPrimitiveRoot_pow_d (fun i n hn => by
          rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_F,
            (killsSmall_of_smallInvariants hq h).map_F_of_not_dvd i hn]) _
        isQuasiRMatrix_quasiFamily hν
  have hcomm : ∀ {A B A' B' : Type _} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
      [Semiring A'] [Algebra ℂ A'] [Semiring B'] [Algebra ℂ B'] (a : A →ₐ[ℂ] A') (b : B →ₐ[ℂ] B')
      (t : A ⊗[ℂ] B), Algebra.TensorProduct.map b a (Algebra.TensorProduct.comm ℂ A B t) =
        Algebra.TensorProduct.comm ℂ A' B' (Algebra.TensorProduct.map a b t) := by
    intro A B A' B' _ _ _ _ _ _ _ _ a b t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [LusztigRep.flipAction, AlgHom.comp_apply, AlgHom.comp_apply]
  refine (congrArg Module.endTensorEndAlgHom
    ((hcomm _ _ (quasiFamily G q ν)).trans ?_)).trans (map_zero _)
  rw [hmap, map_zero]

/-- The quasi-R-matrix acts as the identity against invariants of the small quantum group. -/
theorem quasiOperator_eq_one (hq : G.IsFrobeniusOrder q) {V W : FreeLusztigRep G ℂ q}
    (h : V.obj.smallInvariants = ⊤ ∨ W.obj.smallInvariants = ⊤) : quasiOperator V W = 1 := by
  rw [quasiOperator_eq_conj, finsum_eq_single _ 0 fun ν hν =>
    flipAction_quasiFamily_eq_zero hq h.symm hν, isQuasiRMatrix_quasiFamily.zero, map_one, map_one]

variable {D : RibbonDatum G ℂ q}

/-- `q^B` is trivial on the tensors with a factor invariant under the small quantum group. -/
theorem diagonalOperator_bicharacter_eq_one (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {V W : FreeLusztigRep G ℂ q} (h : V.obj.smallInvariants = ⊤ ∨ W.obj.smallInvariants = ⊤) :
    diagonalOperator (fun x y => (D.bicharacter x y)⁻¹) V W = 1 := by
  refine tensor_ext_homogeneous fun x v hv y w hw => ?_
  rw [diagonalOperator_tmul _ V W hv hw, Module.End.one_apply]
  rcases h with h | h
  · rcases eq_or_ne v 0 with rfl | h0
    · rw [TensorProduct.zero_tmul, smul_zero]
    obtain ⟨z, rfl⟩ := LusztigRep.exists_eq_nsmul_of_mem_smallInvariants
      (h ▸ Submodule.mem_top) hv h0
    rw [hD, inv_one, Units.val_one, one_smul]
  · rcases eq_or_ne w 0 with rfl | h0
    · rw [TensorProduct.tmul_zero, smul_zero]
    obtain ⟨z, rfl⟩ := LusztigRep.exists_eq_nsmul_of_mem_smallInvariants
      (h ▸ Submodule.mem_top) hw h0
    rw [RibbonDatum.bicharacter, D.form_symm, ← RibbonDatum.bicharacter, hD, inv_one,
      Units.val_one, one_smul]

variable (hq : G.IsFrobeniusOrder q) (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
  {V : FreeLusztigRep G ℂ q} (hV : V.obj.smallInvariants = ⊤) (W : FreeLusztigRep G ℂ q)
include hq hD hV

/-- The R-matrix is the identity when the first factor is invariant under the small quantum
group. -/
theorem rMatrix_eq_one_left : rMatrix D V W = 1 := by
  rw [rMatrix, quasiOperator_eq_one hq (Or.inl hV),
    diagonalOperator_bicharacter_eq_one hD (Or.inl hV), one_mul]

/-- The R-matrix is the identity when the second factor is invariant under the small quantum
group. -/
theorem rMatrix_eq_one_right : rMatrix D W V = 1 := by
  rw [rMatrix, quasiOperator_eq_one hq (Or.inr hV),
    diagonalOperator_bicharacter_eq_one hD (Or.inr hV), one_mul]

/-- The inverse R-matrix is the identity when the first factor is invariant under the small
quantum group. -/
theorem rMatrixInv_eq_one_left : rMatrixInv D V W = 1 := by
  simpa [rMatrix_eq_one_left hq hD hV W] using rMatrix_mul_rMatrixInv D V W

/-- The inverse R-matrix is the identity when the second factor is invariant under the small
quantum group. -/
theorem rMatrixInv_eq_one_right : rMatrixInv D W V = 1 := by
  simpa [rMatrix_eq_one_right hq hD hV W] using rMatrix_mul_rMatrixInv D W V

/-- The exchanged R-matrix is the identity when the first factor is invariant under the small
quantum group. -/
theorem rMatrixOp_eq_one_left : rMatrixOp D V W = 1 := by
  rw [rMatrixOp, rMatrix_eq_one_right hq hD hV W]
  exact TensorProduct.ext' fun v w => by simp

/-- The exchanged R-matrix is the identity when the second factor is invariant under the small
quantum group. -/
theorem rMatrixOp_eq_one_right : rMatrixOp D W V = 1 := by
  rw [rMatrixOp, rMatrix_eq_one_left hq hD hV W]
  exact TensorProduct.ext' fun v w => by simp

omit W in
/-- The inverse square of the twist of an object invariant under the small quantum group is the
identity. -/
theorem twistSqInv_eq_one_of_bicharacter : twistSqInv D V = 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have hd : drinfeldOperator D V = 1 := by
    unfold drinfeldOperator
    rw [rMatrix_eq_one_left hq hD hV]
    refine LinearMap.ext fun v => (Module.evalEquiv ℂ V.obj.V).injective ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun f => ?_
    simp only [TensorProduct.curry_apply, LinearMap.comp_apply, Module.End.one_apply,
      Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact contractLeft_apply f v
  have hK : (∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : ℂˣ) : ℂ) • V.obj.proj x) = 1 := by
    classical
    obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx => ?_]
    · refine (Finset.sum_congr rfl fun x _ => ?_).trans (V.obj.sum_proj hS)
      refine LinearMap.ext fun u => ?_
      rcases eq_or_ne (V.obj.proj x u) 0 with h0 | h0
      · rw [LinearMap.smul_apply, h0, smul_zero]
      obtain ⟨z, rfl⟩ := LusztigRep.exists_eq_nsmul_of_mem_smallInvariants
        (hV ▸ Submodule.mem_top) (V.obj.proj_mem x u) h0
      rw [LinearMap.smul_apply, hD, inv_one, Units.val_one, one_smul]
    · by_contra hxS
      refine hx ?_
      simp only
      rw [V.obj.linearMap_ext_of_finset (g := 0) hS fun z hz u hu =>
        V.obj.proj_of_mem_of_ne hu fun e => hxS (by rw [← e]; exact hz), smul_zero]
  rw [twistSqInv, hd, hK, mul_one, mul_one]

omit hD hV W in
/-- The same when the root of `q` has `ℓ`-th power one. -/
theorem twistSqInv_eq_one (hr : D.qRoot ^ orderOf q = 1) (hV : V.obj.smallInvariants = ⊤) :
    twistSqInv D V = 1 :=
  twistSqInv_eq_one_of_bicharacter hq (RibbonDatum.bicharacter_nsmul_left hr) hV

end ChainFactorization

end
