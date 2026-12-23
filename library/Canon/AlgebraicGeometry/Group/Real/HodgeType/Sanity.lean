import Canon.AlgebraicGeometry.Group.Real.HodgeType
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.Algebra.DualNumber

noncomputable section

open HopfAlgebra AddMonoidAlgebra Complex

namespace HodgeTypeSanity

section Torus

variable {k X : Type*} [CommRing k] [AddCommGroup X]

/-- `τ_T` on a basis vector: `single χ a ↦ single (-χ) a`. -/
lemma torusInversion_single (x : X) (a : k) :
    torusInversion k X (single x a) = single (-x) a := by
  simp [torusInversion, domCongrBialgEquiv]

/-- Agreement: `τ_T` is Mathlib's antipode of the Hopf algebra `k[X]` (the comorphism of the group
inversion of `T`). -/
theorem torusInversion_eq_antipode (f : AddMonoidAlgebra k X) :
    torusInversion k X f = HopfAlgebra.antipode k f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single x a => rw [torusInversion_single, antipode_single, CommSemiring.antipode_eq_id]; rfl

/-- On points `g ∈ T(k)` (`k`-algebra maps `k[X] → k`), `τ_T` is inversion: for every
character `χ`, `χ(τ_T g) · χ(g) = 1`. -/
theorem point_torusInversion_mul (g : AddMonoidAlgebra k X →ₐ[k] k) (x : X) :
    g (torusInversion k X (single x 1)) * g (single x 1) = 1 := by
  rw [torusInversion_single, ← map_mul, single_mul_single, neg_add_cancel, one_mul, ← one_def,
    map_one]

end Torus

section Compact

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- The trivial action of `ℂ^×` on `G` (all of `H` has weight `0`). -/
def trivialGmAction : GmAction H where
  act _ := BialgEquiv.refl ℂ H
  act_one _ := rfl
  act_mul _ _ _ := rfl
  exists_sum_weight h := by
    refine ⟨Finsupp.single 0 h, Finsupp.sum_single_index rfl, fun n z => ?_⟩
    show Finsupp.single (0 : ℤ) h n = (z : ℂ) ^ n • Finsupp.single (0 : ℤ) h n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zpow_zero, one_smul]
    · simp [Ne.symm hn]

/-- The Hodge-type structure of a compact real group: the trivial action, `C = 1`. -/
def trivialHodgeTypeStructure (σ : RealStructure H) (hσ : IsCompactRealForm (σ : H → H)) :
    σ.HodgeTypeStructure where
  toGmAction := trivialGmAction
  act_comm _ _ _ := rfl
  isCartanInvolution :=
    { involutive := fun _ => rfl
      comm := fun _ => rfl
      isCompactRealForm := hσ }

/-- Test (Simpson, Lemma 4.4.7): a compact real algebraic group is of Hodge type. -/
theorem isHodgeType_of_isCompactRealForm (σ : RealStructure H)
    (hσ : IsCompactRealForm (σ : H → H)) : σ.IsHodgeType :=
  ⟨trivialHodgeTypeStructure σ hσ⟩

/-- Degenerate case: a compact real group (`W/K` a point) is of Hermitian type: the trivial action
has only the Lie weight `0`. -/
theorem isHermitianType_of_isCompactRealForm (σ : RealStructure H)
    (hσ : IsCompactRealForm (σ : H → H)) : σ.IsHermitianType := by
  refine ⟨trivialHodgeTypeStructure σ hσ, fun D _ n h hn hw => ?_⟩
  have h2' : h = (2 : ℂ) ^ n • h := hw (Units.mk0 2 two_ne_zero)
  have hne : (2 : ℂ) ^ n ≠ 1 := by
    intro h1
    have h1' : (2 : ℝ) ^ n = 1 :=
      Complex.ofReal_injective (by rw [Complex.ofReal_zpow, Complex.ofReal_one]; exact h1)
    rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h1'
    rw [h1', abs_zero] at hn
    norm_num at hn
  have hz : ((2 : ℂ) ^ n - 1) • h = 0 := by rw [sub_smul, one_smul, ← h2', sub_self]
  rw [(smul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 hne), map_zero]

end Compact

section GroupAlgebra

variable {A : Type} [AddCommGroup A]

/-- The ring map `Σ a_x x ↦ Σ conj(a_x) f(x)` on `ℂ[A]`. -/
def conjMapRingHom (f : A →+ A) : AddMonoidAlgebra ℂ A →+* AddMonoidAlgebra ℂ A :=
  (mapDomainRingHom ℂ f).comp (mapRingHom A (starRingEnd ℂ))

/-- `σ_f` on a basis vector. -/
lemma conjMapRingHom_single (f : A →+ A) (x : A) (a : ℂ) :
    conjMapRingHom f (single x a) = single (f x) (starRingEnd ℂ a) := by
  simp [conjMapRingHom]

/-- `σ_f` as an antilinear map. -/
def conjMapₛₗ (f : A →+ A) : AddMonoidAlgebra ℂ A →ₛₗ[starRingEnd ℂ] AddMonoidAlgebra ℂ A where
  toFun := conjMapRingHom f
  map_add' := map_add _
  map_smul' c h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | single m r => simp [conjMapRingHom_single, smul_single]

/-- `σ_f` on a basis vector. -/
@[simp] lemma conjMapₛₗ_single (f : A →+ A) (x : A) (a : ℂ) :
    conjMapₛₗ f (single x a) = single (f x) (starRingEnd ℂ a) := conjMapRingHom_single f x a

/-- The real structure `σ_f` on `ℂ[A]`, for an involutive `f`. -/
def conjMap (f : A →+ A) (hf : ∀ x, f (f x) = x) : RealStructure (AddMonoidAlgebra ℂ A) where
  toSemilinearMap := conjMapₛₗ f
  map_one := map_one (conjMapRingHom f)
  map_mul := map_mul (conjMapRingHom f)
  involutive h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [hf]
  comul_apply h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [comul_single, CommSemiring.comul_apply]
  counit_apply h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [CommSemiring.counit_apply]

end GroupAlgebra

/-- `𝔾_m = Spec ℂ[ℤ]`. -/
abbrev Gm := AddMonoidAlgebra ℂ ℤ

/-- The split real structure `t ↦ t̄` on `𝔾_m` (real form `ℝ^×`). -/
def splitGm : RealStructure Gm := conjMap (AddMonoidHom.id _) fun _ => rfl

/-- `σ_id` on a basis vector of `ℂ[ℤ]`. -/
@[simp] lemma splitGm_single (x : ℤ) (a : ℂ) :
    splitGm (single x a) = single x (starRingEnd ℂ a) := conjMapRingHom_single _ x a

/-- The point `t ↦ r` of `𝔾_m`, `r ∈ ℝ^×`. -/
def pointReal (r : ℝ) (hr : r ≠ 0) : Gm →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 (r : ℂ) (by exact_mod_cast hr))))

/-- `pointReal r` on a basis vector. -/
lemma pointReal_single (r : ℝ) (hr : r ≠ 0) (m : ℤ) (a : ℂ) :
    pointReal r hr (single m a) = a * (r : ℂ) ^ m := by
  rw [pointReal, lift_single]
  simp

/-- Real points of `𝔾_m` for `t ↦ t̄`: every `r ∈ ℝ^×`. -/
lemma pointReal_mem (r : ℝ) (hr : r ≠ 0) : pointReal r hr ∈ realPoints (splitGm : Gm → Gm) := by
  simp only [realPoints, Set.mem_ofPred_eq]
  intro h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
    rw [splitGm_single, pointReal_single, pointReal_single, map_mul, map_zpow₀,
      Complex.conj_ofReal]

/-- The split form `ℝ^×` of `𝔾_m` is not compact. -/
lemma not_isCompactRealForm_splitGm : ¬ IsCompactRealForm (splitGm : Gm → Gm) := by
  unfold IsCompactRealForm IsCompactRealLocus
  rintro ⟨hK, -⟩
  obtain ⟨C, hC⟩ :=
    (hK.image (continuous_apply (single (1 : ℤ) (1 : ℂ)))).isBounded.subset_closedBall 0
  have hn : (0 : ℝ) < ⌈C⌉₊ + 1 := by positivity
  have hmem := hC (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (pointReal_mem _ hn.ne')))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  simp only [pointReal_single, one_mul, zpow_one] at hmem
  rw [Complex.norm_real, Real.norm_of_nonneg hn.le] at hmem
  linarith [Nat.le_ceil C]

/-- `i ∈ ℂ^×`. -/
def unitI : ℂˣ := Units.mk0 I I_ne_zero

/-- `i² = -1` in `ℂ^×`. -/
lemma unitI_mul_self : unitI * unitI = -1 := Units.ext (by simp [unitI])

/-- An endomorphism of `ℤ` is multiplication by its value at `1`. -/
lemma addMonoidHom_int (f : ℤ →+ ℤ) (n : ℤ) : f n = n * f 1 := by
  simpa [zsmul_eq_mul] using map_zsmul f n 1

/-- A bialgebra automorphism of `ℂ[ℤ]` moves basis vectors by an endomorphism of `ℤ`. -/
lemma bialgEquiv_single (e : Gm ≃ₐc[ℂ] Gm) (n : ℤ) (a : ℂ) :
    e (single n a) = single (mapDomainOfBialgHom (e : Gm →ₐc[ℂ] Gm) n) a :=
  (single_mapDomainOfBialgHom (e : Gm →ₐc[ℂ] Gm) n a).symm

/-- For any action of `ℂ^×` on `𝔾_m` whose `C` is an involution, `C = 1`: `C = φ_i²` and `φ_i` is
`t ↦ tᶜ`, so `C` is `t ↦ t^{c²}` with `c⁴ = 1`. -/
lemma act_neg_one_eq (A : GmAction Gm) (hinv : ∀ h, A.act (-1) (A.act (-1) h) = h) (h : Gm) :
    A.act (-1) h = h := by
  obtain ⟨c, hc⟩ : ∃ c, c = mapDomainOfBialgHom (A.act unitI : Gm →ₐc[ℂ] Gm) 1 := ⟨_, rfl⟩
  have hJ : ∀ n a, A.act unitI (single n a) = single (n * c) a := by
    intro n a; rw [bialgEquiv_single, addMonoidHom_int, ← hc]
  have hN : ∀ n a, A.act (-1) (single n a) = single (n * (c * c)) a := by
    intro n a; rw [← unitI_mul_self, A.act_mul, hJ, hJ, mul_assoc]
  have h1 := hinv (single 1 1)
  rw [hN, hN] at h1
  have h2 : 1 * (c * c) * (c * c) = 1 := single_left_injective (one_ne_zero (α := ℂ)) h1
  have hk : 0 ≤ c * c := mul_self_nonneg c
  have h3 : (c * c - 1) * (c * c + 1) = 0 := by linear_combination h2
  have hcc : c * c = 1 := by
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single m a => rw [hN, hcc, mul_one]

/-- Non-instance: the split torus `ℝ^×` is not of Hodge type (its centre is not compact), though
`t ↦ t⁻¹` is a Cartan involution of it: no action of `ℂ^×` has it as the image of `-1`. -/
theorem not_isHodgeType_splitGm : ¬ splitGm.IsHodgeType := by
  rintro ⟨S⟩
  have hid : ∀ h, S.act (-1) h = h :=
    act_neg_one_eq S.toGmAction S.isCartanInvolution.involutive
  have hc := S.isCartanInvolution.isCompactRealForm
  have heq : (fun h => S.act (-1) (splitGm h)) = (splitGm : Gm → Gm) := funext fun h => hid _
  rw [heq] at hc
  exact not_isCompactRealForm_splitGm hc

/-- Non-instance: the split torus `ℝ^×` is not of Hermitian type. -/
theorem not_isHermitianType_splitGm : ¬ splitGm.IsHermitianType :=
  fun ⟨S, _⟩ => not_isHodgeType_splitGm ⟨S⟩

section GL2

open TensorProduct ReductivePinningSanity.GL2

/-- The weight-`n` space `{h | ∀ z, φ_z^* h = zⁿ h}` of a family `z ↦ φ_z^*`. -/
def weightSpace {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (act : ℂˣ → H ≃ₐc[ℂ] H) (n : ℤ) :
    Submodule ℂ H where
  carrier := {h | ∀ z : ℂˣ, act z h = ((z : ℂ) ^ n) • h}
  add_mem' ha hb z := by rw [map_add, ha z, hb z, smul_add]
  zero_mem' z := by rw [map_zero, smul_zero]
  smul_mem' c h hh z := by rw [map_smul, hh z, smul_comm]

/-- Weights add under multiplication. -/
lemma mul_mem_weightSpace {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (act : ℂˣ → H ≃ₐc[ℂ] H)
    {m n : ℤ} {a b : H} (ha : a ∈ weightSpace act m) (hb : b ∈ weightSpace act n) :
    a * b ∈ weightSpace act (m + n) := fun z => by
  rw [map_mul, ha z, hb z, smul_mul_smul_comm, zpow_add₀ (Units.ne_zero z)]

/-- The sum of the weight spaces is closed under multiplication. -/
lemma mul_mem_iSup_weightSpace {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (act : ℂˣ → H ≃ₐc[ℂ] H) {a b : H} (ha : a ∈ ⨆ n, weightSpace act n)
    (hb : b ∈ ⨆ n, weightSpace act n) : a * b ∈ ⨆ n, weightSpace act n := by
  induction ha using Submodule.iSup_induction' with
  | mem m a ha =>
    induction hb using Submodule.iSup_induction' with
    | mem n b hb => exact Submodule.mem_iSup_of_mem (m + n) (mul_mem_weightSpace act ha hb)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy

/-- `k[GL₂]` is generated as an algebra by the `x_{ij}` and `det⁻¹`. -/
lemma subalgebra_eq_top_of_mem (S : Subalgebra ℂ (GL2 ℂ)) (hx : ∀ i j, x i j ∈ S)
    (hd : dinv ∈ S) : S = ⊤ := by
  have hP : ∀ p : MvPolynomial (Fin 2 × Fin 2) ℂ, algebraMap _ (GL2 ℂ) p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p ij hp => rw [map_mul]; exact S.mul_mem hp (hx ij.1 ij.2)
  refine eq_top_iff.2 fun h _ => ?_
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (det ℂ) h
  have : h = algebraMap _ _ a * dinv ^ n := by
    rw [← ha, mul_assoc, ← mul_pow, dinv, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  rw [this]
  exact S.mul_mem (hP a) (S.pow_mem hd n)

/-- The counit of `k[GL₂]` on `x_{ij}`, in `Coalgebra.counit` form. -/
@[simp] lemma counit_x' (i j : Fin 2) :
    Coalgebra.counit (R := ℂ) (x i j : GL2 ℂ) = if i = j then 1 else 0 :=
  counit_x i j

/-- The comultiplication of `k[GL₂]` on `x_{ij}`, in `Coalgebra.comul` form. -/
@[simp] lemma comul_x' (i j : Fin 2) :
    Coalgebra.comul (R := ℂ) (x i j : GL2 ℂ) = ∑ l, x i l ⊗ₜ x l j :=
  comul_x i j

/-- The comorphism of conjugation by `diag(t, 1)`: `x₀₁ ↦ t x₀₁`, `x₁₀ ↦ t⁻¹ x₁₀`, with `x₀₀`,
`x₁₁` fixed. -/
def conjDiagAlgHom (t : ℂˣ) : GL2 ℂ →ₐ[ℂ] GL2 ℂ :=
  liftGL2 ![![x 0 0, (t : ℂ) • x 0 1], ![((t⁻¹ : ℂˣ) : ℂ) • x 1 0, x 1 1]]
    (IsUnit.of_mul_eq_one dinv (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_mul_smul_comm, Units.mul_inv,
        one_smul]
      exact det_mul_dinv))

/-- Conjugation by `diag(t, 1)` on the coordinates. -/
lemma conjDiagAlgHom_x (t : ℂˣ) (i j : Fin 2) : conjDiagAlgHom t (x i j) =
    ![![x 0 0, (t : ℂ) • x 0 1], ![((t⁻¹ : ℂˣ) : ℂ) • x 1 0, x 1 1]] i j :=
  liftGL2_x _ _ i j

/-- `diag(s, 1) diag(t, 1) = diag(st, 1)`, on comorphisms. -/
lemma conjDiagAlgHom_comp (s t : ℂˣ) :
    (conjDiagAlgHom s).comp (conjDiagAlgHom t) = conjDiagAlgHom (s * t) :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [conjDiagAlgHom_x, smul_smul, mul_comm]

/-- Conjugation by the identity. -/
lemma conjDiagAlgHom_one : conjDiagAlgHom 1 = AlgHom.id ℂ (GL2 ℂ) :=
  algHom_ext fun i j => by fin_cases i <;> fin_cases j <;> simp [conjDiagAlgHom_x]

/-- Conjugation by `diag(t, 1)` fixes `det⁻¹`. -/
lemma conjDiagAlgHom_dinv (t : ℂˣ) : conjDiagAlgHom t dinv = dinv := by
  have h1 := det_mul_dinv (k := ℂ)
  have h2 := congrArg (conjDiagAlgHom t) h1
  simp only [map_mul, map_sub, map_one, conjDiagAlgHom_x, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_mul_smul_comm, Units.mul_inv, one_smul] at h2
  linear_combination (-(conjDiagAlgHom t dinv)) * h1 + dinv * h2

/-- Conjugation by `diag(t, 1)` as a bialgebra map. -/
def conjDiagBialgHom (t : ℂˣ) : GL2 ℂ →ₐc[ℂ] GL2 ℂ :=
  BialgHom.ofAlgHom (conjDiagAlgHom t)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, conjDiagAlgHom_x]
      fin_cases i <;> fin_cases j <;> simp)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, conjDiagAlgHom_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, conjDiagAlgHom_x, tmul_smul, smul_tmul', smul_add, smul_smul])

/-- Conjugation by `diag(t, 1)` as a bialgebra automorphism of `k[GL₂]`. -/
def conjDiagEquiv (t : ℂˣ) : GL2 ℂ ≃ₐc[ℂ] GL2 ℂ :=
  BialgEquiv.ofBialgHom (conjDiagBialgHom t) (conjDiagBialgHom t⁻¹)
    (BialgHom.ext fun h => by
      show ((conjDiagAlgHom t).comp (conjDiagAlgHom t⁻¹)) h = h
      rw [conjDiagAlgHom_comp, mul_inv_cancel, conjDiagAlgHom_one, AlgHom.id_apply])
    (BialgHom.ext fun h => by
      show ((conjDiagAlgHom t⁻¹).comp (conjDiagAlgHom t)) h = h
      rw [conjDiagAlgHom_comp, inv_mul_cancel, conjDiagAlgHom_one, AlgHom.id_apply])

/-- `conjDiagEquiv t` applies `conjDiagAlgHom t`. -/
lemma conjDiagEquiv_apply (t : ℂˣ) (h : GL2 ℂ) : conjDiagEquiv t h = conjDiagAlgHom t h := rfl

/-- The coordinates of `GL₂` are weight vectors for `z ↦ conjugation by diag(zᵐ, 1)`:
`x₀₁` of weight `m`, `x₁₀` of weight `-m`, `x₀₀`, `x₁₁`, `det⁻¹` of weight `0`. -/
lemma conjDiag_weight (m : ℤ) (z : ℂˣ) (i j : Fin 2) :
    conjDiagEquiv (z ^ m) (x i j) = ((z : ℂ) ^ (![![0, m], ![-m, 0]] i j)) • x i j := by
  rw [conjDiagEquiv_apply, conjDiagAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp [zpow_neg]

/-- The action of `ℂ^×` on `GL₂` by conjugation by `diag(zᵐ, 1)` (`m = 1`: the Hodge cocharacter
of `SL₂(ℝ)`-type, Lie weights `-1, 0, 1`; `m = 2`: Lie weights `-2, 0, 2`). -/
def conjDiagGmAction (m : ℤ) : GmAction (GL2 ℂ) where
  act z := conjDiagEquiv (z ^ m)
  act_one h := by rw [one_zpow, conjDiagEquiv_apply, conjDiagAlgHom_one, AlgHom.id_apply]
  act_mul z w h := by
    rw [conjDiagEquiv_apply, conjDiagEquiv_apply, conjDiagEquiv_apply, mul_zpow,
      ← conjDiagAlgHom_comp, AlgHom.comp_apply]
  exists_sum_weight h := by
    let act : ℂˣ → GL2 ℂ ≃ₐc[ℂ] GL2 ℂ := fun z => conjDiagEquiv (z ^ m)
    have h1 : (1 : GL2 ℂ) ∈ ⨆ n, weightSpace act n :=
      Submodule.mem_iSup_of_mem 0 fun z => by rw [map_one, zpow_zero, one_smul]
    have htop := subalgebra_eq_top_of_mem
      ((⨆ n, weightSpace act n).toSubalgebra h1 fun _ _ => mul_mem_iSup_weightSpace act)
      (fun i j => Submodule.mem_iSup_of_mem _ (conjDiag_weight m · i j))
      (Submodule.mem_iSup_of_mem 0 fun z => by
        rw [conjDiagEquiv_apply, conjDiagAlgHom_dinv, zpow_zero, one_smul])
    have hh : h ∈ ⨆ n, weightSpace act n := by
      have : h ∈ (⊤ : Subalgebra ℂ (GL2 ℂ)) := Algebra.mem_top
      rw [← htop] at this
      exact this
    obtain ⟨v, hv, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ h).1 hh
    exact ⟨v, hsum, fun n => hv n⟩

/-- `D : H → ℂ` is a derivation at the identity (the counit), i.e. a vector of `Lie(G)`. -/
def IsDerivAtOne {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (D : H →ₗ[ℂ] ℂ) : Prop :=
  ∀ a b, D (a * b) = Coalgebra.counit (R := ℂ) a * D b + Coalgebra.counit (R := ℂ) b * D a

/-- A derivation at the identity kills `1`. -/
lemma IsDerivAtOne.map_one {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {D : H →ₗ[ℂ] ℂ}
    (hD : IsDerivAtOne D) : D 1 = 0 := by
  have := hD 1 1
  rw [mul_one, Bialgebra.counit_one, one_mul] at this
  linear_combination -this

/-- Two derivations at the identity of `GL₂` agreeing on the `x_{ij}` are equal. -/
lemma isDerivAtOne_ext {D D' : GL2 ℂ →ₗ[ℂ] ℂ} (hD : IsDerivAtOne D) (hD' : IsDerivAtOne D')
    (h : ∀ i j, D (x i j) = D' (x i j)) : D = D' := by
  let S := (LinearMap.eqLocus D D').toSubalgebra (by
      show D 1 = D' 1; rw [hD.map_one, hD'.map_one])
    (fun a b (ha : D a = D' a) (hb : D b = D' b) => by
      show D (a * b) = D' (a * b); rw [hD, hD', ha, hb])
  have hx : ∀ i j, x i j ∈ S := h
  have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 ∈ S :=
    S.sub_mem (S.mul_mem (hx 0 0) (hx 1 1)) (S.mul_mem (hx 0 1) (hx 1 0))
  have hε : Coalgebra.counit (R := ℂ) (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 ℂ) = 1 := by
    show Bialgebra.counitAlgHom ℂ (GL2 ℂ) _ = 1
    simp only [map_sub, map_mul, counit_x]
    norm_num
  have hd : dinv ∈ S := by
    have h1 := hD (x 0 0 * x 1 1 - x 0 1 * x 1 0) dinv
    have h2 := hD' (x 0 0 * x 1 1 - x 0 1 * x 1 0) dinv
    have h3 : D _ = D' _ := hdet
    rw [det_mul_dinv, hD.map_one, hε] at h1
    rw [det_mul_dinv, hD'.map_one, hε] at h2
    show D dinv = D' dinv
    linear_combination h2 - h1 - Coalgebra.counit (R := ℂ) (dinv : GL2 ℂ) * h3
  have htop := subalgebra_eq_top_of_mem S hx hd
  ext g
  have : g ∈ S := htop ▸ Algebra.mem_top
  exact this

/-- The tangent vector `v ∈ 𝔤𝔩₂` as the point `1 + ε v` of `GL₂` over the dual numbers. -/
def tangentPoint (v : Fin 2 → Fin 2 → ℂ) : GL2 ℂ →ₐ[ℂ] DualNumber ℂ :=
  liftGL2 (fun i j => (if i = j then 1 else 0) + v i j • DualNumber.eps)
    (by simp [TrivSqZeroExt.isUnit_iff_isUnit_fst])

/-- The derivation at the identity given by `v ∈ 𝔤𝔩₂`: the `ε`-component of `1 + ε v`. -/
def tangentDeriv (v : Fin 2 → Fin 2 → ℂ) : GL2 ℂ →ₗ[ℂ] ℂ :=
  (TrivSqZeroExt.sndHom ℂ ℂ).comp (tangentPoint v).toLinearMap

/-- `1 + ε v` lies over the identity: its `ε⁰`-component is the counit. -/
lemma tangentPoint_fst (v : Fin 2 → Fin 2 → ℂ) (h : GL2 ℂ) :
    (tangentPoint v h).fst = Coalgebra.counit (R := ℂ) h := by
  have : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (tangentPoint v) = Bialgebra.counitAlgHom ℂ _ :=
    algHom_ext fun i j => by
      rw [AlgHom.comp_apply, tangentPoint, liftGL2_x, counit_x]
      split_ifs <;> simp
  exact congrArg (· h) this

/-- `∂/∂v` on the coordinates: `x_{ij} ↦ v_{ij}`. -/
lemma tangentDeriv_x (v : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) : tangentDeriv v (x i j) = v i j := by
  simp only [tangentDeriv, tangentPoint, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, liftGL2_x, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_add]
  split_ifs <;> simp

/-- `∂/∂v` is a derivation at the identity. -/
lemma isDerivAtOne_tangentDeriv (v : Fin 2 → Fin 2 → ℂ) : IsDerivAtOne (tangentDeriv v) := by
  intro a b
  simp only [tangentDeriv, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    TrivSqZeroExt.sndHom_apply, map_mul, TrivSqZeroExt.snd_mul, tangentPoint_fst, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- Derivations at the identity add. -/
lemma IsDerivAtOne.add {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {D D' : H →ₗ[ℂ] ℂ}
    (hD : IsDerivAtOne D) (hD' : IsDerivAtOne D') : IsDerivAtOne (D + D') := fun a b => by
  simp only [LinearMap.add_apply, hD a b, hD' a b]; ring

/-- Derivations at the identity are closed under scalars. -/
lemma IsDerivAtOne.smul {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {D : H →ₗ[ℂ] ℂ}
    (hD : IsDerivAtOne D) (c : ℂ) : IsDerivAtOne (c • D) := fun a b => by
  simp only [LinearMap.smul_apply, hD a b, smul_eq_mul]; ring

/-- Precomposing with a bialgebra automorphism keeps a derivation at the identity. -/
lemma IsDerivAtOne.comp {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {D : H →ₗ[ℂ] ℂ}
    (hD : IsDerivAtOne D) (e : H ≃ₐc[ℂ] H) :
    IsDerivAtOne (D.comp (e : H →ₗ[ℂ] H)) := fun a b => by
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [show ((e : H →ₗ[ℂ] H) (a * b)) = e a * e b from map_mul e a b, hD,
    CoalgHomClass.counit_comp_apply e a, CoalgHomClass.counit_comp_apply e b]
  rfl

/-- `∂/∂v` transforms by `w^j` under conjugation by `diag(wᵐ, 1)` when `v` lives in weight `j`. -/
lemma tangentDeriv_conjDiag (m j : ℤ) (v : Fin 2 → Fin 2 → ℂ)
    (hv : ∀ i k, v i k = 0 ∨ ![![0, m], ![-m, 0]] i k = j) (w : ℂˣ) (h : GL2 ℂ) :
    tangentDeriv v (conjDiagEquiv (w ^ m) h) = (w : ℂ) ^ j * tangentDeriv v h := by
  have := isDerivAtOne_ext ((isDerivAtOne_tangentDeriv v).comp (conjDiagEquiv (w ^ m)))
    ((isDerivAtOne_tangentDeriv v).smul ((w : ℂ) ^ j)) fun i k => by
      show tangentDeriv v (conjDiagEquiv (w ^ m) (x i k)) = (w : ℂ) ^ j * tangentDeriv v (x i k)
      rw [conjDiag_weight, map_smul, tangentDeriv_x, smul_eq_mul]
      rcases hv i k with h0 | h0 <;> simp [h0]
  exact LinearMap.congr_fun this h

/-- `2ⁿ = 2ʲ` in `ℂ` only for `n = j`. -/
lemma two_zpow_ne {n j : ℤ} (h : n ≠ j) : (2 : ℂ) ^ n ≠ (2 : ℂ) ^ j := by
  intro h'
  have : (2 : ℝ) ^ n = (2 : ℝ) ^ j := Complex.ofReal_injective (by push_cast; exact h')
  exact h (zpow_right_injective₀ (by norm_num) (by norm_num) this)

/-- Non-instance: conjugation by `diag(z², 1)` has the Lie weight `2` (on the root vector
`[[0, 1], [0, 0]]`): `∂/∂x₀₁`, the `ε`-component of `x ↦ [[1, ε], [0, 1]]`, does not vanish on
`x₀₁`, of weight `2`. -/
theorem not_hasLieWeightsLeOne_conjDiagGmAction_two :
    ¬ (conjDiagGmAction 2).HasLieWeightsLeOne := by
  intro hA
  have h := hA (tangentDeriv ![![0, 1], ![0, 0]]) (isDerivAtOne_tangentDeriv _) 2 (x 0 1)
    (by norm_num) (fun z => conjDiag_weight 2 z 0 1)
  rw [tangentDeriv_x] at h
  simp at h

/-- Positive case with nonzero weights: conjugation by `diag(z, 1)` (the Hodge structure of
`SL₂(ℝ)`-type) has Lie weights `-1, 0, 1`. Every derivation at the identity is the sum of
derivations of weights `0`, `1`, `-1`, each of which kills the coordinates of other weights. -/
theorem hasLieWeightsLeOne_conjDiagGmAction_one : (conjDiagGmAction 1).HasLieWeightsLeOne := by
  intro D hD n h hn hw
  have hsum : D = tangentDeriv ![![D (x 0 0), 0], ![0, D (x 1 1)]] +
      tangentDeriv ![![0, D (x 0 1)], ![0, 0]] + tangentDeriv ![![0, 0], ![D (x 1 0), 0]] :=
    isDerivAtOne_ext hD (((isDerivAtOne_tangentDeriv _).add (isDerivAtOne_tangentDeriv _)).add
      (isDerivAtOne_tangentDeriv _)) fun i j => by
        fin_cases i <;> fin_cases j <;> simp [tangentDeriv_x]
  have key : ∀ (v : Fin 2 → Fin 2 → ℂ) (j : ℤ),
      (∀ i k, v i k = 0 ∨ ![![0, (1 : ℤ)], ![-1, 0]] i k = j) → n ≠ j → tangentDeriv v h = 0 := by
    intro v j hv hj
    have h1 := tangentDeriv_conjDiag 1 j v hv (Units.mk0 2 two_ne_zero) h
    have h2 : conjDiagEquiv (Units.mk0 2 two_ne_zero ^ (1 : ℤ)) h = (2 : ℂ) ^ n • h :=
      hw (Units.mk0 2 two_ne_zero)
    rw [h2, map_smul, smul_eq_mul, Units.val_mk0] at h1
    have h3 : ((2 : ℂ) ^ n - 2 ^ j) * tangentDeriv v h = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (two_zpow_ne hj))
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hn1 : n ≠ 1 := by rintro rfl; norm_num at hn
  have hn2 : n ≠ -1 := by rintro rfl; norm_num at hn
  rw [hsum, LinearMap.add_apply, LinearMap.add_apply,
    key _ 0 (fun i k => by fin_cases i <;> fin_cases k <;> simp) hn0,
    key _ 1 (fun i k => by fin_cases i <;> fin_cases k <;> simp) hn1,
    key _ (-1) (fun i k => by fin_cases i <;> fin_cases k <;> simp) hn2, add_zero, add_zero]

/-- Non-instance (algebraicity of `GmAction`): conjugation by `diag(z̄, 1)` is a homomorphism from
`ℂ^×` into the bialgebra automorphisms of `k[GL₂]`, but not an algebraic action. `∂/∂x₀₁`
transforms by `z̄`, so it kills every weight vector (`zⁿ ≠ z̄` at `z = 2` for `n ≠ 1`, at `z = i`
for `n = 1`), hence `x₀₁`, on which it is `1`. -/
theorem not_exists_gmAction_conjDiag_conj : ¬ ∃ A : GmAction (GL2 ℂ),
    ∀ z, A.act z = conjDiagEquiv (Units.map (starRingEnd ℂ).toMonoidHom z) := by
  rintro ⟨A, hA⟩
  set D := tangentDeriv ![![0, 1], ![0, 0]]
  have hD : ∀ (z : ℂˣ) h, D (A.act z h) = starRingEnd ℂ z * D h := fun z h => by
    have := tangentDeriv_conjDiag 1 1 ![![0, 1], ![0, 0]]
      (fun i k => by fin_cases i <;> fin_cases k <;> simp)
      (Units.map (starRingEnd ℂ).toMonoidHom z) h
    rw [zpow_one, Units.coe_map, zpow_one] at this
    rw [hA, this]
    rfl
  have hw : ∀ (n : ℤ) h, (∀ z : ℂˣ, A.act z h = ((z : ℂ) ^ n) • h) → D h = 0 := by
    intro n h hh
    have key : ∀ z : ℂˣ, ((z : ℂ) ^ n - starRingEnd ℂ z) * D h = 0 := fun z => by
      have := hD z h
      rw [hh z, map_smul, smul_eq_mul] at this
      linear_combination this
    by_cases hn : n = 1
    · subst hn
      have := key (Units.mk0 I I_ne_zero)
      simp only [Units.val_mk0, zpow_one, conj_I, sub_neg_eq_add] at this
      exact (mul_eq_zero.1 this).resolve_left (by
        rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)
    · have := key (Units.mk0 2 two_ne_zero)
      simp only [Units.val_mk0, map_ofNat] at this
      refine (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ?_)
      simpa using two_zpow_ne (j := 1) hn
  obtain ⟨v, hsum, hv⟩ := A.exists_sum_weight (x 0 1)
  have h0 : D (x 0 1) = 0 := by
    rw [← hsum, map_finsuppSum]
    exact Finset.sum_eq_zero fun n _ => hw n (v n) (hv n)
  rw [tangentDeriv_x] at h0
  simp at h0

end GL2

end HodgeTypeSanity
