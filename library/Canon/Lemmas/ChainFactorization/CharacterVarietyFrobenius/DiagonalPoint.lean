/-
Points of the moduli algebra of a torus with trivial braiding.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.Coefficients
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# Points of the moduli algebra of a torus with trivial braiding

For a torus and data with `q^B = 1` every assignment of a character `u l` of the weight lattice to
each loop, inverse to each other on inverse loops, gives an algebra map to `ℂ` that sends the
matrix of a loop to the diagonal matrix with `u l x` in degree `x`.

* `ChainFactorization.exists_diagonalPoint`: the point.
* `ChainFactorization.flatDatum`, `ChainFactorization.loopValue`: the case of `GL₁`.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra

noncomputable section

namespace ChainFactorization

open ModuliGenerators

section Eval

variable {k A E V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring E] [Algebra k E]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (χ : A →ₐ[k] k)

/-- The value of a matrix at a point. -/
def matrixValue : E ⊗[k] A →ₐ[k] E :=
  (Algebra.TensorProduct.rid k k E).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k E) χ)

theorem matrixValue_tmul (e : E) (a : A) : matrixValue χ (e ⊗ₜ[k] a) = χ a • e := by
  simp [matrixValue]

theorem apply_entriesOf (t : E ⊗[k] A) (ξ : Module.Dual k E) :
    χ (entriesOf t ξ) = ξ (matrixValue χ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul, matrixValue_tmul, mul_comm]
  | add s t hs ht => simp [hs, ht]

theorem matrixValue_sub_one (t : E ⊗[k] A) :
    matrixValue χ (t - 1) = matrixValue χ t - 1 := by
  rw [map_sub, map_one]

theorem matrixValue_mul_sub_one (s t : E ⊗[k] A) :
    matrixValue χ (s * t - 1) = matrixValue χ s * matrixValue χ t - 1 := by
  rw [map_sub, map_one, map_mul]

theorem matrixValue_afterMap (F : V →ₗ[k] W) (t : Module.End k V ⊗[k] A)
    (ξ : Module.Dual k (V →ₗ[k] W)) :
    χ (entriesOf ((LinearMap.llcomp k V V W F).rTensor A t) ξ) = ξ (F ∘ₗ matrixValue χ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp [entriesOf_tmul, matrixValue_tmul, LinearMap.comp_smul, mul_comm]
    rfl
  | add s t hs ht => simp [hs, ht, LinearMap.comp_add]

theorem matrixValue_beforeMap (F : V →ₗ[k] W) (t : Module.End k W ⊗[k] A)
    (ξ : Module.Dual k (V →ₗ[k] W)) :
    χ (entriesOf ((LinearMap.lcomp k W F).rTensor A t) ξ) = ξ (matrixValue χ t ∘ₗ F) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul, matrixValue_tmul, LinearMap.smul_comp, mul_comm]; rfl
  | add s t hs ht => simp [hs, ht, LinearMap.add_comp]

theorem matrixValue_leftFactor (t : Module.End k V ⊗[k] A) :
    matrixValue χ (leftFactor W t) = (matrixValue χ t).rTensor W := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [leftFactor, matrixValue_tmul, LinearMap.rTensor_smul]; rfl
  | add s t hs ht => simp only [map_add, hs, ht, LinearMap.rTensor_add]

theorem matrixValue_rightFactor (t : Module.End k W ⊗[k] A) :
    matrixValue χ (rightFactor V t) = (matrixValue χ t).lTensor V := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [rightFactor, matrixValue_tmul, LinearMap.lTensor_smul]; rfl
  | add s t hs ht => simp only [map_add, hs, ht, LinearMap.lTensor_add]

theorem matrixValue_fusion (X : Module.End k (V ⊗[k] W) ⊗[k] A) (x : Module.End k V ⊗[k] A)
    (y : Module.End k W ⊗[k] A) :
    matrixValue χ (X - 1 * leftFactor W x * 1 * rightFactor V y) =
      matrixValue χ X - (matrixValue χ x).rTensor W * (matrixValue χ y).lTensor V := by
  simp only [one_mul, mul_one, map_sub, map_mul, matrixValue_leftFactor, matrixValue_rightFactor]

theorem matrixValue_exchange (x : Module.End k V ⊗[k] A) (y : Module.End k W ⊗[k] A) :
    matrixValue χ (1 * leftFactor W x * 1 * rightFactor V y -
      rightFactor V y * 1 * leftFactor W x * 1) = 0 := by
  simp only [one_mul, mul_one, map_sub, map_mul, matrixValue_leftFactor, matrixValue_rightFactor]
  exact sub_eq_zero.2 (TensorProduct.ext' fun v w => by simp)

theorem matrixValue_exchange_handle (x : Module.End k V ⊗[k] A) (y : Module.End k W ⊗[k] A) :
    matrixValue χ (leftFactor W x * 1 * rightFactor V y -
      1 * rightFactor V y * 1 * leftFactor W x * 1) = 0 := by
  simpa only [one_mul, mul_one] using matrixValue_exchange χ x y

end Eval

variable {I : Type*} [Fintype I] [IsEmpty I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- A diagonal operator commutes with the action of a torus. -/
theorem comp_degreeScale_of_isEmpty (V : LusztigRep G ℂ q) (c : Λ → ℂ)
    (h : RestrictedUq G.latticeDatum ℂ q) : Commute (V.ρ h) (V.degreeScale c) := by
  have hmem : h ∈ Algebra.adjoin ℂ
      (Set.range (fun p : I × ℕ => RestrictedUq.E G.latticeDatum ℂ q p.1 p.2) ∪
        Set.range (fun p : I × ℕ => RestrictedUq.F G.latticeDatum ℂ q p.1 p.2) ∪
        Set.range (RestrictedUq.K G.latticeDatum ℂ q)) :=
    (RestrictedUq.adjoin_generators G.latticeDatum ℂ q).symm ▸ Algebra.mem_top
  induction hmem using Algebra.adjoin_induction with
  | mem h hh =>
    rcases hh with (⟨⟨i, _⟩, rfl⟩ | ⟨⟨i, _⟩, rfl⟩) | ⟨μ, rfl⟩
    · exact isEmptyElim i
    · exact isEmptyElim i
    · refine V.linearMap_ext fun x v hv => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, V.degreeScale_of_mem _ hv, map_smul,
        V.K_apply μ x v hv, map_smul, V.degreeScale_of_mem _ hv, smul_comm]
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r (V.degreeScale c)
  | add _ _ _ _ h h' => rw [map_add]; exact h.add_left h'
  | mul _ _ _ _ h h' => rw [map_mul]; exact h.mul_left h'

variable (hB : ∀ x y : Λ, D.bicharacter x y = 1)
include hB

/-- Without roots and with `q^B = 1` the R-matrix is the identity. -/
theorem rMatrix_eq_one_of_isEmpty (V W : FreeLusztigRep G ℂ q) : rMatrix D V W = 1 :=
  tensor_ext_homogeneous fun x v hv y w hw => by
    classical
    rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
      quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
      TensorProduct.comm_tmul,
      FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
      LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero W.obj V.obj
        isQuasiRMatrix_quasiFamily hw hv fun i => isEmptyElim i, TensorProduct.comm_tmul, hB]
    simp

omit hB [IsEmpty I] in
/-- The values on the generators. -/
theorem exists_generatorPoint {g : ℕ} (d : ∀ (_ : SurfaceLoop g) (V : FreeLusztigRep G ℂ q),
      Module.End ℂ V.obj.V) :
    ∃ χ : TensorAlgebra ℂ (Space G q g) →ₐ[ℂ] ℂ, ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
      (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      χ (entriesOf (matrix l V) ξ) = ξ (d l V) := by
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  refine ⟨TensorAlgebra.lift ℂ (DFinsupp.lsum ℂ fun j : SurfaceLoop g × FreeLusztigRep G ℂ q =>
    LinearMap.applyₗ (R := ℂ) (d j.1 j.2)), fun l V ξ => ?_⟩
  rw [ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries, LinearMap.comp_apply,
    TensorAlgebra.lift_ι_apply]
  exact DFinsupp.lsum_single (R := ℂ) _ _ _ _

set_option maxHeartbeats 1600000 in
/-- The diagonal values kill the relations. -/
theorem eq_zero_of_relator {g : ℕ} (u : SurfaceLoop g → Λ → ℂˣ)
    (hu : ∀ l x y, u l (x + y) = u l x * u l y) (hinv : ∀ l x, u l.inv x = (u l x)⁻¹)
    (χ : TensorAlgebra ℂ (Space G q g) →ₐ[ℂ] ℂ)
    (hχ : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
      (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      χ (entriesOf (matrix l V) ξ) = ξ (V.obj.degreeScale fun x => (u l x : ℂ)))
    {r : TensorAlgebra ℂ (Space G q g)} (hr : Relator D g r) : χ r = 0 := by
  have hu0 : ∀ l, u l 0 = 1 := fun l =>
    mul_eq_left.1 (by rw [← hu, add_zero] : u l 0 * u l 0 = u l 0)
  have hev : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q),
      matrixValue χ (matrix l V) = V.obj.degreeScale fun x => (u l x : ℂ) := by
    intro l V
    have : Module.Finite ℂ V.obj.V := V.property.1
    refine (Module.evalEquiv ℂ _).injective (LinearMap.ext fun ξ => ?_)
    exact (apply_entriesOf χ (matrix l V) ξ).symm.trans (hχ l V ξ)
  have hR1 : ∀ V W : FreeLusztigRep G ℂ q, rMatrix D V W = 1 ∧ rMatrixOp D V W = 1 := fun V W =>
    ⟨rMatrix_eq_one_of_isEmpty hB V W, by
      rw [rMatrixOp, rMatrix_eq_one_of_isEmpty hB W V]
      exact TensorProduct.ext' fun v w => by simp⟩
  have hone : ∀ {M : Type _} [AddCommGroup M] [Module ℂ M],
      (const g (1 : Module.End ℂ M) :
        Module.End ℂ M ⊗[ℂ] TensorAlgebra ℂ (Space G q g)) = 1 := rfl
  cases hr with
  | unit l hl V hV hV₀ ξ =>
    refine (apply_entriesOf χ _ ξ).trans ((congrArg ξ ?_).trans (map_zero ξ))
    refine (matrixValue_sub_one χ _).trans (sub_eq_zero.2 ((hev l V).trans ?_))
    refine V.obj.linearMap_ext fun x v hv => ?_
    by_cases hx : x = 0
    · rw [V.obj.degreeScale_of_mem _ hv, hx, hu0, Units.val_one, one_smul, Module.End.one_apply]
    · have h0 : v = 0 := by
        rw [← V.obj.proj_of_mem hv]
        exact V.obj.proj_of_mem_of_ne (hV₀.symm ▸ Submodule.mem_top) (Ne.symm hx)
      simp [h0]
  | @naturality l hl V W f ξ =>
    rw [map_sub, LinearMap.sub_apply, map_sub, matrixValue_afterMap, matrixValue_beforeMap,
      hev, hev, sub_eq_zero]
    congr 1
    refine V.obj.linearMap_ext fun x v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, V.obj.degreeScale_of_mem _ hv,
      W.obj.degreeScale_of_mem _ (f.hom.2.2 x v hv), map_smul]
  | fusion l hl V W ξ =>
    refine (apply_entriesOf χ _ ξ).trans ((congrArg ξ ?_).trans (map_zero ξ))
    rw [(hR1 V W).1, Ring.inverse_one, hone]
    refine (matrixValue_fusion χ _ _ _).trans (sub_eq_zero.2 ?_)
    refine (hev l (tensorObj V W)).trans ?_
    rw [hev, hev]
    refine tensor_ext_homogeneous fun x v hv y w hw => ?_
    refine ((LusztigRep.tensorObj V.obj W.obj).degreeScale_of_mem _
      (Submodule.tmul_mem_tensorGrading hv hw)).trans ?_
    change _ = (V.obj.degreeScale fun x => (u l x : ℂ)) v ⊗ₜ[ℂ]
      (W.obj.degreeScale fun x => (u l x : ℂ)) w
    rw [V.obj.degreeScale_of_mem _ hv, W.obj.degreeScale_of_mem _ hw, hu, Units.val_mul,
      TensorProduct.smul_tmul_smul]
    rfl
  | mulInv l V ξ =>
    refine (apply_entriesOf χ _ ξ).trans ((congrArg ξ ?_).trans (map_zero ξ))
    refine (matrixValue_mul_sub_one χ _ _).trans (sub_eq_zero.2 ?_)
    rw [hev, hev]
    refine V.obj.linearMap_ext fun x v hv => ?_
    rw [Module.End.mul_apply, V.obj.degreeScale_of_mem _ hv, map_smul,
      V.obj.degreeScale_of_mem _ hv, hinv, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul, Module.End.one_apply]
  | handle i V W ξ =>
    refine (apply_entriesOf χ _ ξ).trans ((congrArg ξ ?_).trans (map_zero ξ))
    rw [(hR1 V W).1, (hR1 V W).2, hone]
    exact matrixValue_exchange_handle χ _ _
  | handles l m hl hm h V W ξ =>
    refine (apply_entriesOf χ _ ξ).trans ((congrArg ξ ?_).trans (map_zero ξ))
    rw [(hR1 V W).1, Ring.inverse_one, hone]
    exact matrixValue_exchange χ _ _


set_option maxHeartbeats 1600000 in
/-- **The diagonal points.** -/
theorem exists_diagonalPoint {g : ℕ} (u : SurfaceLoop g → Λ → ℂˣ)
    (hu : ∀ l x y, u l (x + y) = u l x * u l y) (hinv : ∀ l x, u l.inv x = (u l x)⁻¹) :
    ∃ χ : moduliAlgebra D g →ₐ[ℂ] ℂ, ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
      (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      χ (entriesOf (loopMatrix D g l V) ξ) = ξ (V.obj.degreeScale fun x => (u l x : ℂ)) := by
  classical
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  let d : ∀ (_ : SurfaceLoop g) (V : FreeLusztigRep G ℂ q), Module.End ℂ V.obj.V :=
    fun l V => V.obj.degreeScale fun x => (u l x : ℂ)
  obtain ⟨χ, hχ⟩ := exists_generatorPoint (G := G) (q := q) d
  have hrel := fun r => eq_zero_of_relator hB u hu hinv χ hχ (r := r)
  -- the point is invariant
  have hgen : ∀ h (e : Space G q g), χ (TensorAlgebra.ι ℂ (ModuliGenerators.action G q g h e)) =
      counit (R := ℂ) h * χ (TensorAlgebra.ι ℂ e) := fun h e => by
    induction e using DFinsupp.induction with
    | h0 => simp
    | ha j ξ f _ _ hf =>
      obtain ⟨l, V⟩ := j
      have hval : ∀ η, χ (TensorAlgebra.ι ℂ (DFinsupp.single (l, V) η)) = η (d l V) := fun η => by
        rw [← hχ l V η, ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries]
        rfl
      have hd : conjMap V.obj.ρ h (d l V) = counit (R := ℂ) h • d l V := by
        rw [conjMap_apply _ _ _ _ (ℛ ℂ h).eq]
        simp only [d, mul_assoc, ← (comp_degreeScale_of_isEmpty V.obj _ _).eq]
        simp only [← mul_assoc, ← map_mul]
        rw [← Finset.sum_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit,
          AlgHom.commutes, ← Algebra.smul_def]
      rw [map_add, map_add, map_add, ModuliGenerators.action, entryAction_single, hval,
        coadjointAction_apply, hd, map_smul, smul_eq_mul, map_add, map_add, hval, mul_add]
      exact congrArg (_ + ·) hf
  have hact : ∀ (t : TensorAlgebra ℂ (Space G q g)) (h : RestrictedUq G.latticeDatum ℂ q),
      χ (tensorAct (ModuliGenerators.action G q g) h t) = counit (R := ℂ) h * χ t := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap c => intro h; rw [tensorAct_algebraMap, map_smul, smul_eq_mul]
    | ι e => intro h; rw [tensorAct_ι]; exact hgen h e
    | mul a b ha hb =>
      intro h
      rw [tensorAct_mul _ _ _ _ (ℛ ℂ h).eq, map_sum]
      simp only [map_mul, ha, hb]
      have := congrArg (counit (R := ℂ)) (sum_counit_smul (ℛ ℂ h))
      rw [map_sum] at this
      simp only [map_smul, smul_eq_mul] at this
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    | add a b ha hb => intro h; simp only [map_add, ha, hb, mul_add]
  refine ⟨RingQuot.liftAlgHom ℂ ⟨χ, ?_⟩, fun l V ξ => ?_⟩
  · rintro _ _ ⟨rfl, r, hr, h, rfl⟩
    rw [hact, hrel r hr, mul_zero, map_zero]
  · rw [loopMatrix, entriesOf_map]
    exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (hχ l V ξ)

omit hB

open QuantumGroup.ReductiveDatum in
/-- The data of the trivial braiding of `GL₁` at `q`. -/
def flatDatum (q : ℂˣ) : RibbonDatum (torus ℤ) ℂ q where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := 0
  form_symm _ _ := rfl
  form_root _ i := i.elim0
  qRoot := q
  qRoot_zpow := zpow_one q
  parity := 0
  parity_root i := i.elim0

theorem bicharacter_flatDatum (q : ℂˣ) (x y : ℤ) : (flatDatum q).bicharacter x y = 1 := by
  simp [RibbonDatum.bicharacter, flatDatum]

/-- The values `2` of the first loop and `3` of the second, as characters of `ℤ`. -/
def loopValue {g : ℕ} : SurfaceLoop g → ℤ → ℂˣ
  | .a _, x => Units.mk0 2 two_ne_zero ^ x
  | .b _, x => Units.mk0 3 three_ne_zero ^ x
  | .aInv _, x => (Units.mk0 2 two_ne_zero ^ x)⁻¹
  | .bInv _, x => (Units.mk0 3 three_ne_zero ^ x)⁻¹

theorem loopValue_add {g : ℕ} (l : SurfaceLoop g) (x y : ℤ) :
    loopValue l (x + y) = loopValue l x * loopValue l y := by
  cases l <;> simp [loopValue, zpow_add, mul_comm]

theorem loopValue_inv {g : ℕ} (l : SurfaceLoop g) (x : ℤ) :
    loopValue l.inv x = (loopValue l x)⁻¹ := by
  cases l <;> simp [loopValue, SurfaceLoop.inv]

end ChainFactorization

end
