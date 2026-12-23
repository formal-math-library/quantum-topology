import Canon.AlgebraicGeometry.HodgeStructure.DeligneTorus
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section

open CategoryTheory TensorProduct

namespace HodgeStructure.Sanity

section General

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- Complex conjugation on `V(ℂ)` is conjugate-linear. -/
theorem complexConj_smul (c : ℂ) (x : ℂ ⊗[R] V) :
    complexConj R V (c • x) = starRingEnd ℂ c • complexConj R V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    simp [TensorProduct.complexConj, TensorProduct.smul_tmul', AlgEquiv.restrictScalars_apply,
      Complex.conjAe_coe]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Complex conjugation on `V(ℂ)` is an involution. -/
theorem complexConj_complexConj (x : ℂ ⊗[R] V) : complexConj R V (complexConj R V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Complex conjugation fixes the real points `1 ⊗ v`. -/
theorem complexConj_one_tmul (v : V) : complexConj R V ((1 : ℂ) ⊗ₜ v) = (1 : ℂ) ⊗ₜ v := by
  simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe]

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}` (Deligne's normalisation, with the minus signs). -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- `μ_h(z)` acts on `V^{p,q}` by `z^{-p}`. -/
theorem hodgeCocharacter_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeCocharacter z : Module.End ℂ (ℂ ⊗[R] V)) x = ((z : ℂ) ^ (-p)) • x := by
  rw [show h.hodgeCocharacter z = h.hodgeActionC (z, 1) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  simp

/-- `h(z)` commutes with complex conjugation on `V(ℂ)`: it is defined over `ℝ`. -/
theorem hodgeAction_complexConj (h : HodgeStructure R V) (z : ℂˣ) (x : ℂ ⊗[R] V) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) (complexConj R V x) =
      complexConj R V ((h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x) := by
  have hx : x ∈ ⨆ pq, h.component pq := by
    rw [h.isInternal.submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction h.component (motive := fun x =>
      (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) (complexConj R V x) =
        complexConj R V ((h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x)) hx
    (fun pq x hx => ?_) (by simp) fun x y hx hy => by simp only [map_add, hx, hy]
  obtain ⟨p, q⟩ := pq
  rw [hodgeAction_apply_of_mem h z (h.conj_mem p q x hx), hodgeAction_apply_of_mem h z hx,
    complexConj_smul]
  congr 1
  simp [map_zpow₀, mul_comm]

/-- The trivial Hodge structure of weight `0` corresponds to the trivial homomorphism `h`. -/
theorem pureOfType_zero_hodgeAction (z : ℂˣ) (x : ℂ ⊗[R] V) :
    ((HodgeStructure.pureOfType R V 0).hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x = x := by
  rw [hodgeAction_apply_of_mem _ z (p := 0) (q := 0)
    (by simp [HodgeStructure.pureOfType])]
  simp

/-- On the Tate structure `R(m)`, `h(z)` is multiplication by `(z z̄)^m`. -/
theorem tate_hodgeAction (m : ℤ) (z : ℂˣ) (x : ℂ ⊗[R] HodgeStructure.tateSpace R m) :
    ((HodgeStructure.tate R m).hodgeAction z :
        Module.End ℂ (ℂ ⊗[R] HodgeStructure.tateSpace R m)) x =
      (((z : ℂ) * starRingEnd ℂ z) ^ m) • x := by
  rw [hodgeAction_apply_of_mem _ z (p := -m) (q := -m)
    (by simp [HodgeStructure.tate, HodgeStructure.pureOfType]), neg_neg, mul_zpow]

/-- The Tate structure `R(m)` is pure of weight `-2m`. -/
theorem tate_isOfWeight (m : ℤ) : (HodgeStructure.tate R m).IsOfWeight (-2 * m) := by
  refine eq_top_iff.2 fun v _ => ?_
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem]
  refine Submodule.mem_iSup_of_mem (-m, -m)
    (Submodule.mem_iSup_of_mem (show -m + -m = -2 * m by ring) ?_)
  simp [HodgeStructure.tate, HodgeStructure.pureOfType]

omit [Algebra R ℝ] [IsScalarTower R ℝ ℂ] in
/-- `2πi` lies in `R(1)`. -/
theorem two_pi_I_mem_tateSpace_one :
    2 * (Real.pi : ℂ) * Complex.I ∈ HodgeStructure.tateSpace R 1 := by
  rw [HodgeStructure.tateSpace, zpow_one]
  exact Submodule.mem_span_singleton_self _

omit [Algebra R ℝ] [IsScalarTower R ℝ ℂ] in
/-- Multiplication carries `R(m) × R(n)` into `R(m + n)` (the map `R(m) ⊗ R(n) → R(m + n)`). -/
theorem mul_mem_tateSpace {m n : ℤ} {x y : ℂ} (hx : x ∈ HodgeStructure.tateSpace R m)
    (hy : y ∈ HodgeStructure.tateSpace R n) :
    x * y ∈ HodgeStructure.tateSpace R (m + n) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine Submodule.mem_span_singleton.2 ⟨a * b, ?_⟩
  have h0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [Algebra.smul_def, map_mul, zpow_add₀ h0]
  ring

end General

/-- `ℚ(0)` is pure of weight `0`. -/
theorem tate_rat_zero_isOfWeight_zero : (HodgeStructure.tate ℚ 0).IsOfWeight 0 := by
  simpa using tate_isOfWeight (R := ℚ) 0

/-- `1 ⊗ 1 ≠ 0` in `ℂ ⊗_ℝ ℝ`. -/
theorem one_tmul_one_ne_zero : (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) ≠ 0 := by
  intro h0
  have := congrArg (TensorProduct.rid ℝ ℂ) h0
  simp at this

/-- No Hodge decomposition of `ℝ` is pure of type `(1, 0)`: `V^{0,1}` must be conjugate to it. -/
theorem not_exists_pure_type_one_zero :
    ¬ ∃ h : HodgeStructure ℝ ℝ, h.component (1, 0) = ⊤ := by
  rintro ⟨h, h10⟩
  have hx : (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) ∈ h.component (1, 0) := by rw [h10]; exact Submodule.mem_top
  have hc := h.conj_mem 1 0 _ hx
  rw [complexConj_one_tmul] at hc
  have hdisj : Disjoint (h.component (0, 1)) (h.component (1, 0)) :=
    h.isInternal.submodule_iSupIndep.pairwiseDisjoint (show ((0 : ℤ), (1 : ℤ)) ≠ (1, 0) by simp)
  rw [h10, disjoint_top] at hdisj
  rw [hdisj, Submodule.mem_bot] at hc
  exact one_tmul_one_ne_zero hc

/-- The type of the structure on `ℝ` purely of type `(k, k)` is `{(k, k)}`. -/
theorem type_pureOfType (k : ℤ) : (HodgeStructure.pureOfType ℝ ℝ k).type = {(k, k)} := by
  ext pq
  by_cases hpq : pq = (k, k)
  · subst hpq
    simp [HodgeStructure.type, HodgeStructure.pureOfType]
  · simp [HodgeStructure.type, HodgeStructure.pureOfType, hpq]

/-- The trivial structure of weight `0` on `ℝ` is not of weight `1`. -/
theorem pureOfType_zero_not_isOfWeight_one :
    ¬ (HodgeStructure.pureOfType ℝ ℝ 0).IsOfWeight 1 := by
  intro hw
  have hw' : (HodgeStructure.pureOfType ℝ ℝ 0).weightComponent 1 = ⊤ := hw
  have h1 : (1 : ℝ) ∈ (HodgeStructure.pureOfType ℝ ℝ 0).weightComponent 1 := by
    rw [hw']; exact Submodule.mem_top
  have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1),
      (HodgeStructure.pureOfType ℝ ℝ 0).component pq) = ⊥ := by
    refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
    have hne : pq ≠ (0, 0) := by rintro rfl; simp at hpq
    simp [HodgeStructure.pureOfType, hne]
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
    Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at h1
  exact one_tmul_one_ne_zero h1

/-- `𝕊(ℝ) = ℂˣ`. -/
theorem deligneTorus_real_points :
    Nonempty (AlgebraicTorus.deligneTorus.obj (CommAlgCat.of ℝ ℝ) ≃* ℂˣ) :=
  ⟨Units.mapEquiv (Algebra.TensorProduct.rid ℝ ℝ ℂ).toRingEquiv.toMulEquiv⟩

/-- `w(ℝ) : ℝˣ → 𝕊(ℝ) = ℂˣ` is `r ↦ r⁻¹`. -/
theorem deligneTorusWeight_real (r : ℝˣ) :
    Algebra.TensorProduct.rid ℝ ℝ ℂ (Units.val (α := ℂ ⊗[ℝ] ℝ)
      ((AlgebraicTorus.deligneTorusWeight.app (CommAlgCat.of ℝ ℝ)).hom
        (Units.map (Algebra.TensorProduct.includeLeft : ℝ →ₐ[ℝ] ℝ ⊗[ℝ] ℝ).toRingHom.toMonoidHom
          r))) = ((r : ℝ) : ℂ)⁻¹ := by
  have hw : Units.val (α := ℂ ⊗[ℝ] ℝ)
      ((AlgebraicTorus.deligneTorusWeight.app (CommAlgCat.of ℝ ℝ)).hom
        (Units.map (Algebra.TensorProduct.includeLeft : ℝ →ₐ[ℝ] ℝ ⊗[ℝ] ℝ).toRingHom.toMonoidHom
          r)) =
      Units.val (Units.map
        (Algebra.TensorProduct.map (Algebra.ofId ℝ ℂ) (AlgHom.id ℝ ℝ)).toRingHom.toMonoidHom
        (Units.map (Algebra.TensorProduct.includeLeft : ℝ →ₐ[ℝ] ℝ ⊗[ℝ] ℝ).toRingHom.toMonoidHom
          r))⁻¹ :=
    rfl
  rw [hw, map_units_inv]
  simp

/-- The `2`-tensor `(x, y) ↦ xy` on `ℝ`. -/
abbrev mulTensor : MultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ := MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ

/-- Scalar multiplication by `2` does not fix the tensor `xy` (it scales it by `4`). -/
theorem two_not_mem_tensorStabilizer :
    Units.map (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ))).toMonoidHom (Units.mk0 (2 : ℝ) two_ne_zero)
      ∉ LinearMap.GeneralLinearGroup.tensorStabilizer {⟨2, mulTensor⟩} ℝ := by
  intro hg
  let τ : MultilinearMap ℝ (fun _ : Fin 2 => ℝ ⊗[ℝ] ℝ) ℝ :=
    (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap
      fun _ => (TensorProduct.rid ℝ ℝ).toLinearMap
  have hτ : ∀ v : Fin 2 → ℝ, τ (fun i => (1 : ℝ) ⊗ₜ v i) = algebraMap ℝ ℝ (mulTensor v) := by
    intro v; simp [τ, mulTensor]
  have := hg ⟨2, mulTensor⟩ rfl τ hτ (fun _ => (1 : ℝ) ⊗ₜ (1 : ℝ))
  norm_num [τ, Module.algebraMap_end_apply, Fin.prod_univ_two] at this

/-- On the structure purely of type `(k, k)` every tensor, e.g. `x₁⋯x_r`, is a Hodge tensor. -/
theorem pureOfType_isHodgeTensor (k : ℤ) (r : ℕ) :
    (HodgeStructure.pureOfType ℝ ℝ k).IsHodgeTensor
      (MultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ) := by
  refine ⟨(MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap
    fun _ => (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap, fun v => ?_,
    fun pq x hx hne => ?_⟩
  · simp
  · obtain ⟨i, hi⟩ : ∃ i, pq i ≠ (k, k) := by
      by_contra hall
      simp only [not_exists, ne_eq, not_not] at hall
      exact hne (by simp [hall])
    have hxi : x i = 0 := by simpa [HodgeStructure.pureOfType, hi] using hx i
    exact MultilinearMap.map_coord_zero _ i hxi

/-- Every element of `ℂ ⊗_ℝ ℝ` is `a ⊗ 1`. -/
theorem eq_tmul_one (x : ℂ ⊗[ℝ] ℝ) : x = TensorProduct.rid ℝ ℂ x ⊗ₜ (1 : ℝ) := by
  conv_lhs => rw [← (TensorProduct.rid ℝ ℂ).symm_apply_apply x, TensorProduct.rid_symm_apply]

/-- The form `(x, y) ↦ xy` on `ℝ`. -/
abbrev mulForm : LinearMap.BilinForm ℝ ℝ := LinearMap.mul ℝ ℝ

/-- The complexified form `(x, y) ↦ xy` is `(a ⊗ 1, b ⊗ 1) ↦ ab`. -/
theorem mulForm_baseChange_apply (x y : ℂ ⊗[ℝ] ℝ) :
    mulForm.baseChange ℂ x y = TensorProduct.rid ℝ ℂ x * TensorProduct.rid ℝ ℂ y := by
  conv_lhs => rw [eq_tmul_one x, eq_tmul_one y]
  simp

/-- Conjugation on `ℂ ⊗_ℝ ℝ = ℂ` is complex conjugation. -/
theorem rid_complexConj (x : ℂ ⊗[ℝ] ℝ) :
    TensorProduct.rid ℝ ℂ (complexConj ℝ ℝ x) = starRingEnd ℂ (TensorProduct.rid ℝ ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z r =>
    simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe,
      Complex.real_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The trivial structure of weight `0` on `ℝ` is polarized by `(x, y) ↦ xy` in every weight. -/
theorem pureOfType_zero_isPolarizable : (HodgeStructure.pureOfType ℝ ℝ 0).IsPolarizable := by
  intro n
  refine ⟨mulForm, ?_⟩
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    by_cases h1 : p = 0 ∧ q = 0
    · by_cases h2 : p' = 0 ∧ q' = 0
      · obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact absurd rfl hne
      · have : y = 0 := by simpa [HodgeStructure.pureOfType, h2] using hy
        simp [this]
    · have : x = 0 := by simpa [HodgeStructure.pureOfType, h1] using hx
      simp [this]
  · intro x _ y _
    rw [pureOfType_zero_hodgeAction, pureOfType_zero_hodgeAction, mulForm_baseChange_apply,
      mulForm_baseChange_apply, mul_comm]
  · intro x _ hconj hx0
    rw [pureOfType_zero_hodgeAction, mulForm_baseChange_apply]
    have hx := eq_tmul_one x
    set a := TensorProduct.rid ℝ ℂ x with ha
    have hconj' : starRingEnd ℂ a = a := by rw [ha, ← rid_complexConj, hconj]
    have ha0 : a ≠ 0 := fun h0 => hx0 (by rw [hx, h0, TensorProduct.zero_tmul])
    have hre := Complex.conj_eq_iff_re.1 hconj'
    have hr : a.re ≠ 0 := fun h0 => ha0 (by rw [← hre, h0, Complex.ofReal_zero])
    rw [← hre]
    exact ⟨by simp, by simpa using mul_self_pos.2 hr⟩

/-- `-xy` is not a polarization of the trivial structure of weight `0` on `ℝ` (wrong sign). -/
theorem pureOfType_zero_not_isPolarization_neg :
    ¬ (HodgeStructure.pureOfType ℝ ℝ 0).IsPolarization 0 (-mulForm) := by
  intro hpol
  dsimp only [HodgeStructure.IsPolarization] at hpol
  have hmem : (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0),
      (HodgeStructure.pureOfType ℝ ℝ 0).component pq :=
    Submodule.mem_iSup_of_mem (0, 0)
      (Submodule.mem_iSup_of_mem (by simp) (by simp [HodgeStructure.pureOfType]))
  have := (hpol.2.2 _ hmem (complexConj_one_tmul 1) one_tmul_one_ne_zero).2
  rw [pureOfType_zero_hodgeAction] at this
  norm_num [mulForm] at this

/-- `GL(W)_∅ = GL(W)`: the empty set of tensors imposes no condition. -/
theorem tensorStabilizer_empty {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W]
    (A : Type*) [CommRing A] [Algebra k A] :
    LinearMap.GeneralLinearGroup.tensorStabilizer (k := k) (W := W) ∅ A = ⊤ :=
  eq_top_iff.2 fun _ _ _ ht => absurd ht (Set.notMem_empty _)

/-- `GL(ℝ)_{xy} = O(xy) = {±1}`: the stabiliser of the form `xy` on `ℝ` (Milne's `O(t)` example). -/
theorem mem_tensorStabilizer_mulTensor_iff (g : LinearMap.GeneralLinearGroup ℝ (ℝ ⊗[ℝ] ℝ)) :
    g ∈ LinearMap.GeneralLinearGroup.tensorStabilizer {⟨2, mulTensor⟩} ℝ ↔
      (g : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) = 1 ∨ (g : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) = -1 := by
  constructor
  · intro hg
    let τ : MultilinearMap ℝ (fun _ : Fin 2 => ℝ ⊗[ℝ] ℝ) ℝ :=
      (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap
        fun _ => (TensorProduct.rid ℝ ℝ).toLinearMap
    have hτ : ∀ v : Fin 2 → ℝ, τ (fun i => (1 : ℝ) ⊗ₜ v i) = algebraMap ℝ ℝ (mulTensor v) := by
      intro v; simp [τ, mulTensor]
    set c := TensorProduct.rid ℝ ℝ ((g : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) ((1 : ℝ) ⊗ₜ (1 : ℝ)))
    have hc : c = 1 ∨ c = -1 := by
      have := hg ⟨2, mulTensor⟩ rfl τ hτ (fun _ => (1 : ℝ) ⊗ₜ (1 : ℝ))
      simpa [τ, Fin.prod_univ_two, c] using this
    have hgx : ∀ x, (g : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) x = c • x := by
      intro x
      have hx : x = TensorProduct.rid ℝ ℝ x • ((1 : ℝ) ⊗ₜ (1 : ℝ)) := by
        apply (TensorProduct.rid ℝ ℝ).injective; simp
      have h1 : (g : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) ((1 : ℝ) ⊗ₜ (1 : ℝ)) = c • ((1 : ℝ) ⊗ₜ (1 : ℝ)) := by
        apply (TensorProduct.rid ℝ ℝ).injective; simp [c]
      rw [hx, map_smul, h1, smul_comm]
    rcases hc with h | h
    · exact Or.inl (LinearMap.ext fun x => by simp [hgx, h])
    · exact Or.inr (LinearMap.ext fun x => by rw [hgx, h]; exact neg_one_smul ℝ x)
  · rintro (h | h) t ht τ _ x
    · simp [h]
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      simpa [h] using τ.map_smul_univ (fun _ => (-1 : ℝ)) x

/-- `a ⊗ b ↦ a b̄` on `ℂ ⊗_ℝ ℂ`; its kernel is `V^{-1,0}`. -/
def conjMulMap : ℂ ⊗[ℝ] ℂ →ₗ[ℂ] ℂ :=
  (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) Complex.conjAe.toAlgHom
    fun _ _ => Commute.all _ _).toLinearMap

/-- `a ⊗ b ↦ a b` on `ℂ ⊗_ℝ ℂ`; its kernel is `V^{0,-1}`. -/
def mulMap : ℂ ⊗[ℝ] ℂ →ₗ[ℂ] ℂ :=
  (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (AlgHom.id ℝ ℂ)
    fun _ _ => Commute.all _ _).toLinearMap

theorem conjMulMap_tmul (a b : ℂ) : conjMulMap (a ⊗ₜ b) = a * starRingEnd ℂ b := by
  simp [conjMulMap]

theorem mulMap_tmul (a b : ℂ) : mulMap (a ⊗ₜ b) = a * b := by
  simp [mulMap]

/-- `x ↦ (a b̄, a b)` is injective on `ℂ ⊗_ℝ ℂ`. -/
theorem eq_of_conjMulMap_mulMap {x y : ℂ ⊗[ℝ] ℂ} (h1 : conjMulMap x = conjMulMap y)
    (h2 : mulMap x = mulMap y) : x = y := by
  rw [← sub_eq_zero]
  have hd1 : conjMulMap (x - y) = 0 := by rw [map_sub, h1, sub_self]
  have hd2 : mulMap (x - y) = 0 := by rw [map_sub, h2, sub_self]
  set d := x - y
  set b := Algebra.TensorProduct.basis ℂ Complex.basisOneI
  have hrep : d = b.repr d 0 • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) + b.repr d 1 • ((1 : ℂ) ⊗ₜ Complex.I) := by
    conv_lhs => rw [← b.sum_repr d]
    simp [b, Fin.sum_univ_two, Algebra.TensorProduct.basis_apply, Complex.coe_basisOneI]
  generalize b.repr d 0 = c₀ at hrep
  generalize b.repr d 1 = c₁ at hrep
  rw [hrep] at hd1 hd2 ⊢
  simp only [map_add, map_smul, conjMulMap_tmul, mulMap_tmul, smul_eq_mul] at hd1 hd2
  simp only [map_one, one_mul, mul_one, Complex.conj_I] at hd1 hd2
  have hc₀ : c₀ = 0 := by linear_combination (hd1 + hd2) / 2
  have hc₁ : c₁ * Complex.I = 0 := by linear_combination (hd2 - hd1) / 2
  simp [hc₀, (mul_eq_zero.1 hc₁).resolve_right Complex.I_ne_zero]

/-- `e₁ = 1 ⊗ 1 - i ⊗ i`, spanning `V^{-1,0}`. -/
def e₁ : ℂ ⊗[ℝ] ℂ := (1 : ℂ) ⊗ₜ (1 : ℂ) - Complex.I ⊗ₜ Complex.I

/-- `e₂ = 1 ⊗ 1 + i ⊗ i`, spanning `V^{0,-1}`. -/
def e₂ : ℂ ⊗[ℝ] ℂ := (1 : ℂ) ⊗ₜ (1 : ℂ) + Complex.I ⊗ₜ Complex.I

theorem conjMulMap_e₁ : conjMulMap e₁ = 0 := by simp [e₁, conjMulMap_tmul]
theorem mulMap_e₁ : mulMap e₁ = 2 := by norm_num [e₁, mulMap_tmul]
theorem conjMulMap_e₂ : conjMulMap e₂ = 2 := by norm_num [e₂, conjMulMap_tmul]
theorem mulMap_e₂ : mulMap e₂ = 0 := by simp [e₂, mulMap_tmul]

/-- `x = (x_{ab}/2) e₁ + (x_{ab̄}/2) e₂`. -/
theorem eq_smul_e₁_add_smul_e₂ (x : ℂ ⊗[ℝ] ℂ) :
    x = (mulMap x / 2) • e₁ + (conjMulMap x / 2) • e₂ := by
  apply eq_of_conjMulMap_mulMap <;>
    simp [conjMulMap_e₁, conjMulMap_e₂, mulMap_e₁, mulMap_e₂]

theorem conjMulMap_complexConj (x : ℂ ⊗[ℝ] ℂ) :
    conjMulMap (complexConj ℝ ℂ x) = starRingEnd ℂ (mulMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe,
      conjMulMap_tmul, mulMap_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mulMap_complexConj (x : ℂ ⊗[ℝ] ℂ) :
    mulMap (complexConj ℝ ℂ x) = starRingEnd ℂ (conjMulMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe,
      conjMulMap_tmul, mulMap_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem disjoint_ker_conjMulMap_ker_mulMap :
    Disjoint (LinearMap.ker conjMulMap) (LinearMap.ker mulMap) :=
  Submodule.disjoint_def.2 fun x h1 h2 =>
    eq_of_conjMulMap_mulMap (by rw [map_zero]; exact h1) (by rw [map_zero]; exact h2)

/-- The Hodge structure on `V = ℂ` of type `{(-1,0),(0,-1)}`: `V^{-1,0}`, `V^{0,-1}` are the kernels
of `a ⊗ b ↦ a b̄` and `a ⊗ b ↦ a b` (Milne, Example 2.8: `h(z)` is multiplication by `z`). -/
def complexStructure : HodgeStructure ℝ ℂ where
  component pq := if pq = (-1, 0) then LinearMap.ker conjMulMap
    else if pq = (0, -1) then LinearMap.ker mulMap else ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 fun x _ => ?_⟩
    · by_cases h1 : i = (-1, 0)
      · subst h1
        refine disjoint_ker_conjMulMap_ker_mulMap.mono (by simp) (iSup₂_le fun j hj => ?_)
        dsimp only
        split_ifs <;> first | exact le_rfl | exact bot_le | exact absurd ‹_› hj
      · by_cases h2 : i = (0, -1)
        · subst h2
          refine disjoint_ker_conjMulMap_ker_mulMap.symm.mono (by simp) (iSup₂_le fun j hj => ?_)
          dsimp only
          split_ifs <;> first | exact le_rfl | exact bot_le
        · simp [h1, h2]
    · rw [eq_smul_e₁_add_smul_e₂ x]
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem (-1, 0) (by simp [conjMulMap_e₁]))
        (Submodule.mem_iSup_of_mem (0, -1) (by simp [mulMap_e₂]))
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = (-1, 0)
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simpa [mulMap_complexConj] using hx
    · by_cases h2 : (p, q) = (0, -1)
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        simpa [conjMulMap_complexConj] using hx
      · have hx0 : x = 0 := by
          rwa [if_neg h1, if_neg h2, Submodule.mem_bot] at hx
        simp [hx0]

theorem mem_complexStructure_neg_one_zero {x : ℂ ⊗[ℝ] ℂ} :
    x ∈ complexStructure.component (-1, 0) ↔ conjMulMap x = 0 := by
  simp [complexStructure]

theorem mem_complexStructure_zero_neg_one {x : ℂ ⊗[ℝ] ℂ} :
    x ∈ complexStructure.component (0, -1) ↔ mulMap x = 0 := by
  simp [complexStructure]

/-- An element of `V^{p,q}` lies in `V^{-1,0}`, in `V^{0,-1}`, or is `0`. -/
theorem complexStructure_mem_cases {pq : ℤ × ℤ} {x : ℂ ⊗[ℝ] ℂ}
    (hx : x ∈ complexStructure.component pq) :
    (pq = (-1, 0) ∧ conjMulMap x = 0) ∨ (pq = (0, -1) ∧ mulMap x = 0) ∨ x = 0 := by
  by_cases h1 : pq = (-1, 0)
  · subst h1; exact Or.inl ⟨rfl, mem_complexStructure_neg_one_zero.1 hx⟩
  by_cases h2 : pq = (0, -1)
  · subst h2; exact Or.inr (Or.inl ⟨rfl, mem_complexStructure_zero_neg_one.1 hx⟩)
  exact Or.inr (Or.inr (by simpa [complexStructure, h1, h2] using hx))

/-- The type of the structure on `ℂ` is `{(-1,0),(0,-1)}`. -/
theorem complexStructure_type : complexStructure.type = {(-1, 0), (0, -1)} := by
  ext pq
  simp only [HodgeStructure.type, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Submodule.ne_bot_iff]
  by_cases h1 : pq = (-1, 0)
  · subst h1
    refine iff_of_true ⟨e₁, mem_complexStructure_neg_one_zero.2 conjMulMap_e₁, fun h => ?_⟩
      (Or.inl rfl)
    simpa [h] using mulMap_e₁
  by_cases h2 : pq = (0, -1)
  · subst h2
    refine iff_of_true ⟨e₂, mem_complexStructure_zero_neg_one.2 mulMap_e₂, fun h => ?_⟩
      (Or.inr rfl)
    simpa [h] using conjMulMap_e₂
  refine iff_of_false ?_ (by simp [h1, h2])
  rintro ⟨x, hx, hx0⟩
  exact hx0 (by simpa [complexStructure, h1, h2] using hx)

theorem mulMap_hodgeAction (z : ℂˣ) (x : ℂ ⊗[ℝ] ℂ) :
    mulMap ((complexStructure.hodgeAction z : Module.End ℂ (ℂ ⊗[ℝ] ℂ)) x) = z * mulMap x := by
  have h₁ : (mulMap x / 2) • e₁ ∈ complexStructure.component (-1, 0) :=
    mem_complexStructure_neg_one_zero.2 (by simp [conjMulMap_e₁])
  have h₂ : (conjMulMap x / 2) • e₂ ∈ complexStructure.component (0, -1) :=
    mem_complexStructure_zero_neg_one.2 (by simp [mulMap_e₂])
  conv_lhs => rw [eq_smul_e₁_add_smul_e₂ x]
  rw [map_add, hodgeAction_apply_of_mem _ z h₁, hodgeAction_apply_of_mem _ z h₂]
  simp [mulMap_e₁, mulMap_e₂]

theorem conjMulMap_hodgeAction (z : ℂˣ) (x : ℂ ⊗[ℝ] ℂ) :
    conjMulMap ((complexStructure.hodgeAction z : Module.End ℂ (ℂ ⊗[ℝ] ℂ)) x) =
      starRingEnd ℂ z * conjMulMap x := by
  have h₁ : (mulMap x / 2) • e₁ ∈ complexStructure.component (-1, 0) :=
    mem_complexStructure_neg_one_zero.2 (by simp [conjMulMap_e₁])
  have h₂ : (conjMulMap x / 2) • e₂ ∈ complexStructure.component (0, -1) :=
    mem_complexStructure_zero_neg_one.2 (by simp [mulMap_e₂])
  conv_lhs => rw [eq_smul_e₁_add_smul_e₂ x]
  rw [map_add, hodgeAction_apply_of_mem _ z h₁, hodgeAction_apply_of_mem _ z h₂]
  simp [conjMulMap_e₁, conjMulMap_e₂]

/-- Milne, Example 2.8: for the complex structure on `V = ℂ`, `h(z)` is multiplication by `z`,
`h(z)(1 ⊗ v) = 1 ⊗ zv`. -/
theorem complexStructure_hodgeAction_one_tmul (z : ℂˣ) (v : ℂ) :
    (complexStructure.hodgeAction z : Module.End ℂ (ℂ ⊗[ℝ] ℂ)) ((1 : ℂ) ⊗ₜ v) =
      (1 : ℂ) ⊗ₜ ((z : ℂ) * v) := by
  apply eq_of_conjMulMap_mulMap
  · rw [conjMulMap_hodgeAction]; simp [conjMulMap_tmul]
  · rw [mulMap_hodgeAction]; simp [mulMap_tmul]

/-- A `2`-linear map on `M` read as a bilinear map (a proof device). -/
def pairBilin {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : MultilinearMap ℂ (fun _ : Fin 2 => M) ℂ) : M →ₗ[ℂ] M →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun a b => τ ![a, b])
    (fun a a' b => by
      convert τ.map_update_add ![0, b] 0 a a' using 3 <;> funext i <;> fin_cases i <;> rfl)
    (fun c a b => by
      convert τ.map_update_smul ![0, b] 0 c a using 3 <;> funext i <;> fin_cases i <;> rfl)
    (fun a b b' => by
      convert τ.map_update_add ![a, 0] 1 b b' using 3 <;> funext i <;> fin_cases i <;> rfl)
    (fun c a b => by
      convert τ.map_update_smul ![a, 0] 1 c b using 3 <;> funext i <;> fin_cases i <;> rfl)

theorem pairBilin_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : MultilinearMap ℂ (fun _ : Fin 2 => M) ℂ) (a b : M) : pairBilin τ a b = τ ![a, b] :=
  rfl

/-- The real `2`-tensor `(u, v) ↦ Re(ū v)` on `ℂ`. -/
def reConjMulTensor : MultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap (fun _ => Complex.reLm) +
    (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap (fun _ => Complex.imLm)

theorem reConjMulTensor_apply (v : Fin 2 → ℂ) :
    reConjMulTensor v = (starRingEnd ℂ (v 0) * v 1).re := by
  simp [reConjMulTensor, Fin.prod_univ_two]

/-- The real `2`-tensor `(u, v) ↦ Re(u v)` on `ℂ`. -/
def reMulTensor : MultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap (fun _ => Complex.reLm) -
    (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap (fun _ => Complex.imLm)

theorem reMulTensor_apply (v : Fin 2 → ℂ) : reMulTensor v = (v 0 * v 1).re := by
  simp [reMulTensor, Fin.prod_univ_two]

/-- `(u, v) ↦ Re(ū v)` is a Hodge tensor of the complex structure on `ℂ` (it is `h(z)`-invariant
up to `|z|²`, i.e. of type `(-1,-1)`; Milne, Example 2.11). -/
theorem complexStructure_isHodgeTensor_reConjMul :
    complexStructure.IsHodgeTensor reConjMulTensor := by
  refine ⟨(1 / 2 : ℂ) • ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
      ![conjMulMap, mulMap] + (MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
      ![mulMap, conjMulMap]), fun v => ?_, fun pq x hx hne => ?_⟩
  · simp only [reConjMulTensor_apply, Complex.coe_algebraMap, Complex.re_eq_add_conj]
    simp [Fin.prod_univ_two, conjMulMap_tmul, mulMap_tmul]
    ring
  · have key := fun i => complexStructure_mem_cases (hx i)
    simp only [Fin.sum_univ_two] at hne
    rcases key 0 with ⟨h0, c0⟩ | ⟨h0, c0⟩ | c0 <;>
      rcases key 1 with ⟨h1, c1⟩ | ⟨h1, c1⟩ | c1 <;>
      simp_all [Fin.prod_univ_two]

/-- `(u, v) ↦ Re(u v)` is not a Hodge tensor of the complex structure on `ℂ`: its extension does
not vanish on `V^{-1,0} × V^{-1,0}` (it takes the value `2` at `(e₁, e₁)`). -/
theorem complexStructure_not_isHodgeTensor_reMul :
    ¬ complexStructure.IsHodgeTensor reMulTensor := by
  rintro ⟨τ, hτ, hvan⟩
  have h0 := hvan (fun _ => (-1, 0)) ![e₁, e₁]
    (fun i => by fin_cases i <;> exact mem_complexStructure_neg_one_zero.2 conjMulMap_e₁)
    (by simp)
  have hB : ∀ u v : ℂ, pairBilin τ ((1 : ℂ) ⊗ₜ u) ((1 : ℂ) ⊗ₜ v) = ((u * v).re : ℂ) := by
    intro u v
    have := hτ ![u, v]
    rw [reMulTensor_apply] at this
    rw [pairBilin_apply, ← Complex.coe_algebraMap]
    convert this using 2
    all_goals first | rfl | (funext i; fin_cases i <;> rfl)
  have he : e₁ = (1 : ℂ) ⊗ₜ (1 : ℂ) - Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] Complex.I) := by
    simp [e₁, TensorProduct.smul_tmul']
  rw [← pairBilin_apply, he] at h0
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hB] at h0
  norm_num at h0

/-- The form `ψ(x, y) = Im(x̄ y)` on `ℂ` (as an `ℝ`-vector space). -/
def imConjMulForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun x y => (starRingEnd ℂ x * y).im) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp [Complex.real_smul, mul_assoc]) (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [Complex.real_smul, mul_left_comm])

theorem baseChange_neg_apply (B : LinearMap.BilinForm ℝ ℂ) (x y : ℂ ⊗[ℝ] ℂ) :
    (-B).baseChange ℂ x y = -(B.baseChange ℂ x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', neg_add]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', neg_add]
    | tmul b v => simp [neg_smul]

/-- `ψ_ℂ(x, y) = (x_{ab̄} y_{ab} - x_{ab} y_{ab̄}) / 2i` for `ψ(x, y) = Im(x̄ y)`. -/
theorem imConjMulForm_baseChange (x y : ℂ ⊗[ℝ] ℂ) :
    imConjMulForm.baseChange ℂ x y =
      (conjMulMap x * mulMap y - mulMap x * conjMulMap y) / (2 * Complex.I) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']; ring
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']; ring
    | tmul b v =>
      rw [LinearMap.BilinForm.baseChange_tmul, Complex.real_smul]
      simp only [imConjMulForm, LinearMap.mk₂_apply, Complex.im_eq_sub_conj, conjMulMap_tmul,
        mulMap_tmul, map_mul, Complex.conj_conj]
      ring

/-- Every element of `ℂ ⊗_ℝ ℂ` lies in the weight `-1` part `V^{-1,0} ⊕ V^{0,-1}`. -/
theorem mem_complexStructure_weight (x : ℂ ⊗[ℝ] ℂ) :
    x ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = -1), complexStructure.component pq := by
  rw [eq_smul_e₁_add_smul_e₂ x]
  exact Submodule.add_mem _
    (Submodule.mem_iSup_of_mem (-1, 0) (Submodule.mem_iSup_of_mem (by norm_num)
      (mem_complexStructure_neg_one_zero.2 (by simp [conjMulMap_e₁]))))
    (Submodule.mem_iSup_of_mem (0, -1) (Submodule.mem_iSup_of_mem (by norm_num)
      (mem_complexStructure_zero_neg_one.2 (by simp [mulMap_e₂]))))

/-- `ψ_ℂ(x, Cx) = |x_{ab}|²` on the real points, `C = h(i)` the Weil operator. -/
theorem imConjMulForm_weil_of_conj {x : ℂ ⊗[ℝ] ℂ} (hx : complexConj ℝ ℂ x = x) :
    imConjMulForm.baseChange ℂ x
      ((complexStructure.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
        Module.End ℂ (ℂ ⊗[ℝ] ℂ)) x) = (Complex.normSq (mulMap x) : ℂ) := by
  have hc : conjMulMap x = starRingEnd ℂ (mulMap x) := by
    conv_lhs => rw [← hx]
    exact conjMulMap_complexConj x
  rw [imConjMulForm_baseChange, mulMap_hodgeAction, conjMulMap_hodgeAction, hc,
    Complex.normSq_eq_conj_mul_self]
  field_simp [Complex.I_ne_zero]
  simp only [Units.val_mk0, Complex.conj_I]
  ring

/-- `ψ(x, y) = Im(x̄ y)` polarizes the complex structure on `ℂ` (weight `-1`, `C = h(i)` is
multiplication by `i`): Milne's sign convention for the Weil operator. -/
theorem complexStructure_isPolarization_imConjMul :
    complexStructure.IsPolarization (-1) imConjMulForm := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rw [imConjMulForm_baseChange]
    rcases complexStructure_mem_cases hx with ⟨h0, c0⟩ | ⟨h0, c0⟩ | c0 <;>
      rcases complexStructure_mem_cases hy with ⟨h1, c1⟩ | ⟨h1, c1⟩ | c1 <;>
      simp_all
  · intro x _ y _
    rw [imConjMulForm_baseChange, imConjMulForm_baseChange, mulMap_hodgeAction,
      conjMulMap_hodgeAction, mulMap_hodgeAction, conjMulMap_hodgeAction]
    simp only [Units.val_mk0, Complex.conj_I]
    ring
  · intro x _ hconj hx0
    rw [imConjMulForm_weil_of_conj hconj]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, Complex.normSq_pos]
    intro hm
    refine hx0 (eq_of_conjMulMap_mulMap ?_ (by rw [hm, map_zero]))
    rw [map_zero, ← hconj, conjMulMap_complexConj, hm, map_zero]

/-- `-ψ` does not polarize the complex structure on `ℂ`: `-ψ_ℂ(1 ⊗ 1, C(1 ⊗ 1)) = -1 < 0`. -/
theorem complexStructure_not_isPolarization_neg_imConjMul :
    ¬ complexStructure.IsPolarization (-1) (-imConjMulForm) := by
  intro hpol
  dsimp only [HodgeStructure.IsPolarization] at hpol
  have := (hpol.2.2 _ (mem_complexStructure_weight ((1 : ℂ) ⊗ₜ 1)) (complexConj_one_tmul 1)
    (by intro h; simpa [mulMap_tmul] using congrArg mulMap h)).2
  rw [baseChange_neg_apply, imConjMulForm_weil_of_conj (complexConj_one_tmul 1)] at this
  norm_num [mulMap_tmul] at this

end HodgeStructure.Sanity
