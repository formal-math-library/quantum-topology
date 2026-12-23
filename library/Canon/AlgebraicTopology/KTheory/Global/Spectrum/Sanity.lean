import Canon.AlgebraicTopology.KTheory.Global.Spectrum
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Canon.Models.FockSpaceReal

open OnePoint
open scoped TensorProduct ZeroAtInfty

noncomputable section

namespace KTheoryGlobalSpectrumSanity

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The vacuum `1 ∈ H_V` is a unit vector. -/
theorem inner_vacuum (H : SymmetricAlgebra.HilbertCompletion V) :
    inner ℂ (H.emb 1) (H.emb 1) = 1 := by
  simpa using H.inner_pow 0 0 0 0

/-- `p₀ x = ⟨1, x⟩·1`. -/
theorem vacuumProjection_apply (H : SymmetricAlgebra.HilbertCompletion V) (x : H.carrier) :
    H.vacuumProjection x = inner ℂ (H.emb 1) x • H.emb 1 := by
  simp only [SymmetricAlgebra.HilbertCompletion.vacuumProjection,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- `1 ⊗ p₀ ≠ 0` in `Cl(V) ⊗ B(H_V)`. -/
theorem one_tmul_vacuumProjection_ne_zero (H : SymmetricAlgebra.HilbertCompletion V) :
    (1 : ComplexCliffordAlgebra V) ⊗ₜ[ℂ] H.vacuumProjection ≠ 0 := by
  have hp : H.vacuumProjection ≠ 0 := fun h0 => by
    have h := congrArg (fun T : H.carrier →L[ℂ] H.carrier => inner ℂ (H.emb 1) (T (H.emb 1))) h0
    simp only [vacuumProjection_apply, inner_smul_right, inner_vacuum, mul_one,
      zero_apply, inner_zero_right, one_ne_zero] at h
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have : Nontrivial (ComplexCliffordAlgebra V) := ⟨⟨1, 0, by
    rw [Algebra.TensorProduct.one_def, Ne, Module.FaithfullyFlat.one_tmul_eq_zero_iff]
    exact one_ne_zero⟩⟩
  rw [Ne, Module.FaithfullyFlat.one_tmul_eq_zero_iff]
  exact hp

/-- `r(t) = 2i/(t - i)`. -/
theorem cayley_apply (t : ℝ) :
    ZeroAtInftyContinuousMap.cayleyGenerator t = 2 * Complex.I / (t - Complex.I) := rfl

/-- `r(t) ≠ 0`. -/
theorem cayley_ne_zero (t : ℝ) : ZeroAtInftyContinuousMap.cayleyGenerator t ≠ 0 := by
  rw [cayley_apply]
  refine div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) fun h => ?_
  simpa using congrArg Complex.im h

/-- `r(-1) ≠ r(1)`: `r` is not even. -/
theorem cayley_neg_one_ne :
    ZeroAtInftyContinuousMap.cayleyGenerator (-1) ≠ ZeroAtInftyContinuousMap.cayleyGenerator 1 := by
  rw [cayley_apply, cayley_apply]
  intro h
  have h1 : ((-1 : ℝ) : ℂ) - Complex.I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  have h2 : ((1 : ℝ) : ℂ) - Complex.I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  rw [div_eq_div_iff h1 h2] at h
  have h3 := congrArg Complex.im h
  norm_num [Complex.mul_im, Complex.mul_re] at h3

open Classical in
/-- The configuration `[ℂ·e; k]`: the line `ℂ·e` labelled by `k ≠ k₀`, `0` elsewhere. -/
def singleLine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type*} {k₀ : K}
    (e : E) (k : K) (hk : k ≠ k₀) : OrthogonalConfiguration E K k₀ where
  space a := if a = k then ℂ ∙ e else ⊥
  space_basepoint := if_neg hk.symm
  pairwise_isOrtho a b hab := by
    dsimp only
    split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    all_goals first | exact Submodule.isOrtho_bot_left | exact Submodule.isOrtho_bot_right
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ e)
    (iSup_le fun a => by split_ifs; exacts [le_rfl, bot_le])

/-- `[ℂ·e; k]` carries `ℂ·e` at `k`. -/
theorem singleLine_space_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Type*} {k₀ : K} (e : E) (k : K) (hk : k ≠ k₀) : (singleLine e k hk).space k = ℂ ∙ e :=
  if_pos rfl

/-- `[ℂ·e; k]` carries `0` away from `k`. -/
theorem singleLine_space_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Type*} {k₀ : K} (e : E) (k : K) (hk : k ≠ k₀) {a : K} (ha : a ≠ k) :
    (singleLine e k hk).space a = ⊥ :=
  if_neg ha

/-- The projection of a configuration onto `E_a`, characterised by its value and orthogonality. -/
theorem projection_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Type*}
    {a₀ : A} (C : OrthogonalConfiguration E A a₀) (a : A) {x y : E} (hy : y ∈ C.space a)
    (ho : ∀ w ∈ C.space a, inner ℂ (x - y) w = 0) : C.projection a x = y := by
  have := C.finiteDimensional_iSup
  have : FiniteDimensional ℂ (C.space a) := Submodule.finiteDimensional_of_le (le_iSup C.space a)
  have := FiniteDimensional.complete ℂ (C.space a)
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy ho

/-- (6.4.11) sends `p₀ ⊗ p₀` to `p₀`. -/
theorem kuMultiplicationIso_κ_vacuum {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) :
    M.κ HV.vacuumProjection HW.vacuumProjection = HU.vacuumProjection := by
  have he : M.u (HV.emb 1 ⊗ₜ HW.emb 1) = HU.emb 1 := by simpa using M.u_pow 0 0 0 0
  have key : ∀ t, M.κ HV.vacuumProjection HW.vacuumProjection (M.u t) =
      HU.vacuumProjection (M.u t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      have hi : inner ℂ (HU.emb 1) (M.u (x ⊗ₜ y)) =
          inner ℂ (HV.emb 1) x * inner ℂ (HW.emb 1) y := by
        rw [← he, LinearIsometry.inner_map_map, TensorProduct.inner_tmul]
      rw [M.κ_u]
      simp only [vacuumProjection_apply]
      rw [hi, TensorProduct.smul_tmul_smul, map_smul, he]
    | add s t hs ht => simp only [map_add, hs, ht]
  ext z
  exact congrFun (M.denseRange_u.equalizer
    (M.κ HV.vacuumProjection HW.vacuumProjection).continuous HU.vacuumProjection.continuous
    (funext key)) z

/-- (6.4.12) sends `(1 ⊗ p₀) ⊗ (1 ⊗ p₀)` to `1 ⊗ p₀`: the unit points multiply to the unit point. -/
theorem kuMultiplicationIso_mulMap_unit {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) :
    M.mulMap (((1 : ComplexCliffordAlgebra V) ⊗ₜ[ℂ] HV.vacuumProjection) ⊗ₜ[ℂ]
      ((1 : ComplexCliffordAlgebra W) ⊗ₜ[ℂ] HW.vacuumProjection)) =
      (1 : ComplexCliffordAlgebra U) ⊗ₜ[ℂ] HU.vacuumProjection := by
  simp only [KUMultiplicationIso.mulMap, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, map_one, LinearMap.mul'_apply, mul_one, TensorProduct.lift.tmul,
    kuMultiplicationIso_κ_vacuum]

/-- The ungraded `*`-homomorphism `f ↦ f(1)·(1 ⊗ p₀)` is not a point of `KU(V)`. -/
theorem kuLevel_not_ungraded (H : SymmetricAlgebra.HilbertCompletion V) (x : KULevel H) :
    ¬ ∀ f : C₀(ℝ, ℂ), x.toStarHom f =
      f 1 • ((1 : ComplexCliffordAlgebra V) ⊗ₜ[ℂ] H.vacuumProjection) := by
  intro h
  have hg := x.map_grading ZeroAtInftyContinuousMap.cayleyGenerator
  rw [h, h] at hg
  simp only [map_smul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at hg
  have h0 : (ZeroAtInftyContinuousMap.cayleyGenerator (-1) -
      ZeroAtInftyContinuousMap.cayleyGenerator 1) •
      ((1 : ComplexCliffordAlgebra V) ⊗ₜ[ℂ] H.vacuumProjection) = 0 :=
    (sub_smul (ZeroAtInftyContinuousMap.cayleyGenerator (-1))
      (ZeroAtInftyContinuousMap.cayleyGenerator 1)
      ((1 : ComplexCliffordAlgebra V) ⊗ₜ[ℂ] H.vacuumProjection)).trans (sub_eq_zero.2 hg)
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact cayley_neg_one_ne (sub_eq_zero.1 h1)
  · exact one_tmul_vacuumProjection_ne_zero H h1

/-- `j` sends the empty configuration (basepoint of `ku(V)`) to `0` (basepoint of `KU(V)`). -/
theorem toKU_empty [FiniteDimensional ℝ V] (H : SymmetricAlgebra.HilbertCompletion V)
    (f : C₀(ℝ, ℂ)) :
    (OrthogonalConfiguration.empty :
      OrthogonalConfiguration H.carrier (OnePoint V) ∞).toKU.toStarHom f = 0 := by
  have hp : ∀ a, (OrthogonalConfiguration.empty :
      OrthogonalConfiguration H.carrier (OnePoint V) ∞).projection a = 0 :=
    fun a => ContinuousLinearMap.ext fun x =>
      projection_eq _ a (Submodule.zero_mem _) fun w hw => by
        rw [(Submodule.mem_bot ℂ).1 hw, inner_zero_right]
  show ∑ᶠ v : V, _ = 0
  simp only [hp, TensorProduct.tmul_zero, finsum_zero]

/-- `j ∘ η_ku = η_KU`: `j[ℂ·1; v] = (f ↦ f[v] ⊗ p₀)`. -/
theorem toKU_singleLine [FiniteDimensional ℝ V] (H : SymmetricAlgebra.HilbertCompletion V)
    (v : V) (f : C₀(ℝ, ℂ)) :
    (singleLine (H.emb 1) (v : OnePoint V) (coe_ne_infty v)).toKU.toStarHom f =
      ComplexCliffordAlgebra.functionalCalculus V v f ⊗ₜ H.vacuumProjection := by
  have hv := inner_vacuum H
  show ∑ᶠ w : V, _ = _
  rw [finsum_eq_single _ v]
  · congr 1
    ext x
    refine projection_eq _ _ ?_ fun w hw => ?_
    · rw [vacuumProjection_apply, singleLine_space_self]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [singleLine_space_self] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [vacuumProjection_apply, inner_smul_right, inner_sub_left, inner_smul_left, hv,
        inner_conj_symm, mul_one, sub_self, mul_zero]
  · intro w hw
    have hp : (singleLine (H.emb 1) (v : OnePoint V) (coe_ne_infty v)).projection
        (w : OnePoint V) = 0 :=
      ContinuousLinearMap.ext fun x => projection_eq _ _ (Submodule.zero_mem _) fun u hu => by
        rw [singleLine_space_of_ne _ _ _ fun h => hw (OnePoint.coe_injective h)] at hu
        rw [(Submodule.mem_bot ℂ).1 hu, inner_zero_right]
    rw [hp, TensorProduct.tmul_zero]

/-- The point `η(0) = j[ℂ·1; 0] = (f ↦ f(0)·(1 ⊗ p₀))` of `KU(0) = KULevel H_0`: the unit point of
the witness file, restated here through `toKU`. -/
def kuZeroUnit (H : SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin 0))) : KULevel H :=
  (singleLine (H.emb 1) ((0 : EuclideanSpace ℝ (Fin 0)) : OnePoint _) (coe_ne_infty 0)).toKU

/-- Remark 6.4.15: `KU(0) = KULevel H_0` has the two distinct points `0` and
`f ↦ f(0)·(1 ⊗ p₀)`. -/
theorem kuLevel_zero_two_points
    (H : SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin 0))) :
    (∀ f : C₀(ℝ, ℂ), (kuZeroUnit H).toStarHom f =
      f 0 • ((1 : ComplexCliffordAlgebra (EuclideanSpace ℝ (Fin 0))) ⊗ₜ[ℂ] H.vacuumProjection)) ∧
    kuZeroUnit H ≠ 0 := by
  have hv : ∀ f : C₀(ℝ, ℂ), (kuZeroUnit H).toStarHom f =
      f 0 • ((1 : ComplexCliffordAlgebra (EuclideanSpace ℝ (Fin 0))) ⊗ₜ[ℂ] H.vacuumProjection) :=
    fun f => by
      rw [kuZeroUnit, toKU_singleLine, TensorProduct.smul_tmul']
      congr 1
      have hfc : ComplexCliffordAlgebra.functionalCalculus (EuclideanSpace ℝ (Fin 0))
          (0 : EuclideanSpace ℝ (Fin 0)) f =
          ((f ‖(0 : EuclideanSpace ℝ (Fin 0))‖ + f (-‖(0 : EuclideanSpace ℝ (Fin 0))‖)) / 2) • 1 +
          ((f ‖(0 : EuclideanSpace ℝ (Fin 0))‖ - f (-‖(0 : EuclideanSpace ℝ (Fin 0))‖)) / 2) •
            ComplexCliffordAlgebra.ι _ (‖(0 : EuclideanSpace ℝ (Fin 0))‖⁻¹ •
              (0 : EuclideanSpace ℝ (Fin 0))) := rfl
      rw [hfc, norm_zero, neg_zero, sub_self, zero_div, zero_smul, add_zero, add_self_div_two]
  refine ⟨hv, fun h => ?_⟩
  have hu := hv ZeroAtInftyContinuousMap.cayleyGenerator
  have h0 : (0 : KULevel H).toStarHom ZeroAtInftyContinuousMap.cayleyGenerator = 0 := rfl
  rw [h, h0] at hu
  rcases smul_eq_zero.1 hu.symm with h1 | h1
  · exact cayley_ne_zero 0 h1
  · exact one_tmul_vacuumProjection_ne_zero _ h1

/-- The augmentation `Sym(0) → ℂ`, `ι ↦ 0`. -/
abbrev zeroAug : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 0)) →ₐ[ℂ] ℂ :=
  SymmetricAlgebra.lift 0

/-- `H_0 = ℂ`: the Hilbert completion of `Sym(0) = ℂ` (augmentation `ι ↦ 0`), `O(0)` trivial. -/
def zeroFock : SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin 0)) where
  carrier := ℂ
  emb := zeroAug.toLinearMap
  denseRange := Function.Surjective.denseRange fun c =>
    ⟨algebraMap ℂ _ c, zeroAug.commutes c⟩
  inner_pow v w n m := by
    have hv : v = 0 := PiLp.ext fun i => i.elim0
    subst hv
    simp only [AlgHom.toLinearMap_apply, map_pow, SymmetricAlgebra.lift_ι_apply,
      LinearMap.zero_apply, inner_zero_left, Complex.ofReal_zero]
    rcases n with _ | n <;> rcases m with _ | m <;> simp [inner]
  act := 1
  act_pow g v n := by
    rw [show g v = v from PiLp.ext fun i => i.elim0]
    rfl

/-- Every `ℂ`-linear `a : ℂ → ℂ` is multiplication by `a 1`. -/
theorem clm_complex_apply (a : ℂ →L[ℂ] ℂ) (z : ℂ) : a z = z * a 1 := by
  conv_lhs => rw [← mul_one z]
  rw [← smul_eq_mul, map_smul, smul_eq_mul]

/-- `(a b)(x y) = (a x)(b y)` on `ℂ`. -/
theorem lid_mul_tmul (a b : ℂ →L[ℂ] ℂ) (x y : ℂ) :
    (a * b) (TensorProduct.lid ℂ ℂ (x ⊗ₜ y)) = TensorProduct.lid ℂ ℂ (a x ⊗ₜ b y) := by
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, smul_eq_mul, smul_eq_mul, clm_complex_apply b,
    clm_complex_apply a, clm_complex_apply a x, clm_complex_apply b y]
  ring

/-- The degenerate `(6.4.10)–(6.4.11)`: `0 ⊕ 0 = 0`, `u : ℂ ⊗ ℂ ≅ ℂ`, `κ(a, b) = ab`. -/
def kuMulIsoZero : KUMultiplicationIso zeroFock zeroFock zeroFock where
  inl := LinearIsometry.id
  inr := LinearIsometry.id
  inner_inl_inr v w := by
    rw [show v = 0 from PiLp.ext fun i => i.elim0, map_zero, inner_zero_left]
  exists_add x := ⟨x, 0, by rw [map_zero, add_zero]; rfl⟩
  u := (TensorProduct.lidIsometry ℂ ℂ).toLinearIsometry
  denseRange_u := (TensorProduct.lidIsometry ℂ ℂ).surjective.denseRange
  u_pow v w n m := by
    show TensorProduct.lid ℂ ℂ (zeroAug (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n) ⊗ₜ
        zeroAug (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w) ^ m)) =
      zeroAug (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n *
        SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w) ^ m)
    rw [TensorProduct.lid_tmul, map_mul, smul_eq_mul]
  κ := LinearMap.mk₂ ℂ (fun a b => a * b) (fun a a' b => add_mul a a' b)
    (fun c a b => ContinuousLinearMap.ext fun x => rfl) (fun a b b' => mul_add a b b')
    (fun c a b => ContinuousLinearMap.ext fun x => by
      show a (c • b x) = c • a (b x)
      rw [map_smul])
  κ_u a b x y := lid_mul_tmul a b x y

end KTheoryGlobalSpectrumSanity

namespace KTheoryGlobalSpectrumSanity

open FockSpaceReal ZeroAtInftyContinuousMap

section UnitPoint

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `p₀` is idempotent. -/
theorem vacuumProjection_mul_self (H : SymmetricAlgebra.HilbertCompletion V) :
    H.vacuumProjection * H.vacuumProjection = H.vacuumProjection := by
  ext x
  show H.vacuumProjection (H.vacuumProjection x) = H.vacuumProjection x
  simp only [vacuumProjection_apply, inner_smul_right,
    inner_vacuum, mul_one]

/-- `p₀` is self-adjoint. -/
theorem star_vacuumProjection (H : SymmetricAlgebra.HilbertCompletion V) :
    star H.vacuumProjection = H.vacuumProjection := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [vacuumProjection_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- `p₀` is compact: it is rank one. -/
theorem vacuumProjection_mem_compact (H : SymmetricAlgebra.HilbertCompletion V) :
    H.vacuumProjection ∈ ContinuousLinearMap.compactStarSubalgebra H.carrier :=
  NonUnitalStarSubalgebra.le_topologicalClosure _
    (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(H.emb 1, H.emb 1), rfl⟩)

/-- The `*`-homomorphism `f ↦ f[v] ⊗ p₀`. -/
def unitStarHom (H : SymmetricAlgebra.HilbertCompletion V) (v : V) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] ComplexCliffordAlgebra V ⊗[ℂ] (H.carrier →L[ℂ] H.carrier) where
  toFun f := ComplexCliffordAlgebra.functionalCalculus V v f ⊗ₜ H.vacuumProjection
  map_smul' c f := by
    rw [map_smul, TensorProduct.smul_tmul', MonoidHom.id_apply]
  map_zero' := by rw [map_zero, TensorProduct.zero_tmul]
  map_add' f g := by rw [map_add, TensorProduct.add_tmul]
  map_mul' f g := by
    rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, vacuumProjection_mul_self]
  map_star' f := by
    rw [map_star, TensorProduct.star_tmul, star_vacuumProjection]

/-- The point `η(v) = (f ↦ f[v] ⊗ p₀)` of `KU(V)`. -/
def unitPoint (H : SymmetricAlgebra.HilbertCompletion V) (v : V) : KULevel H where
  toStarHom := unitStarHom H v
  map_grading f := by
    show _ ⊗ₜ _ = Algebra.TensorProduct.map _ _ (_ ⊗ₜ _)
    rw [Algebra.TensorProduct.map_tmul, functionalCalculus_grading, AlgHom.id_apply]
  mem_compact f := Submodule.subset_span
    (Set.mem_image2_of_mem (Set.mem_univ _) (vacuumProjection_mem_compact H))

end UnitPoint

/-- The point `η(1) = (f ↦ f[1] ⊗ p₀)` of `KU(ℝ) = C*_gr(s, Cl(ℝ) ⊗ K_ℝ)`, on the Fock space
`H_ℝ = ℓ²(ℕ, ℂ)` (`xⁿ ↦ √n!·eₙ`): the value at `1 ∈ S^ℝ` of the unit map `η_ℝ`.
See more: Schwede, Global homotopy theory, §6.4, Construction 6.4.9, printed p. 669, pdf p. 686,
where the unit map is defined; here it is `unitPoint fockReal` evaluated at `1`. -/
def etaOne : KULevel fockReal := unitPoint fockReal 1

/-- Identification only, not evidence (the first half is `rfl`, the second a fact about
`functionalCalculus`): `η(1)` sends `f` to `f[1] ⊗ p₀`, and
`f[1] = ((f(1) + f(-1))/2)·1 + ((f(1) - f(-1))/2)·[1]`. -/
theorem etaOne_apply (f : C₀(ℝ, ℂ)) :
    etaOne.toStarHom f = ComplexCliffordAlgebra.functionalCalculus ℝ 1 f ⊗ₜ
      fockReal.vacuumProjection ∧
    ComplexCliffordAlgebra.functionalCalculus ℝ 1 f =
      ((f 1 + f (-1)) / 2) • 1 + ((f 1 - f (-1)) / 2) • ComplexCliffordAlgebra.ι ℝ 1 :=
  ⟨rfl, functionalCalculus_one f⟩

/-- `η(1) ≠ 0`: on the even function `g(t) = r(t) r(-t)` (`r = cayleyGenerator`) it is
`g(1)·(1 ⊗ p₀) ≠ 0`, so the point is not the basepoint, which the source takes to be `0`
(printed p. 668, pdf p. 685). -/
theorem etaOne_ne_zero : etaOne ≠ 0 := by
  intro h
  have hg : ∀ t, (cayleyGenerator * negGrading cayleyGenerator) t =
      cayleyGenerator t * cayleyGenerator (-t) := fun t => rfl
  have h1 : etaOne.toStarHom (cayleyGenerator * negGrading cayleyGenerator) = 0 := by
    rw [h]; rfl
  have h2 : etaOne.toStarHom (cayleyGenerator * negGrading cayleyGenerator) =
      (cayleyGenerator 1 * cayleyGenerator (-1)) •
        ((1 : ComplexCliffordAlgebra ℝ) ⊗ₜ[ℂ] fockReal.vacuumProjection) := by
    show ComplexCliffordAlgebra.functionalCalculus ℝ 1 _ ⊗ₜ _ = _
    rw [TensorProduct.smul_tmul']
    congr 1
    show (((cayleyGenerator * negGrading cayleyGenerator) ‖(1 : ℝ)‖ +
        (cayleyGenerator * negGrading cayleyGenerator) (-‖(1 : ℝ)‖)) / 2) • 1 +
      (((cayleyGenerator * negGrading cayleyGenerator) ‖(1 : ℝ)‖ -
        (cayleyGenerator * negGrading cayleyGenerator) (-‖(1 : ℝ)‖)) / 2) •
          ComplexCliffordAlgebra.ι ℝ (‖(1 : ℝ)‖⁻¹ • (1 : ℝ)) = _
    rw [hg, hg, norm_one, neg_neg, mul_comm (cayleyGenerator (-1)) (cayleyGenerator 1), sub_self,
      zero_div, zero_smul, add_zero, add_self_div_two]
  rw [h2] at h1
  rcases smul_eq_zero.1 h1 with h3 | h3
  · exact mul_ne_zero (cayley_ne_zero 1) (cayley_ne_zero (-1)) h3
  · exact one_tmul_vacuumProjection_ne_zero fockReal h3

/-- The grading clause is in earnest at `η(1)`: the point is not even, since on `r` twice its odd
part, `(r(1) - r(-1))·[1] ⊗ p₀`, is not zero (`[1]² = 1` in `Cl(ℝ)`). -/
theorem etaOne_not_even :
    etaOne.toStarHom (negGrading cayleyGenerator) ≠ etaOne.toStarHom cayleyGenerator := by
  intro h
  have h1 : (cayleyGenerator 1 - cayleyGenerator (-1)) •
      (ComplexCliffordAlgebra.ι ℝ 1 ⊗ₜ[ℂ] fockReal.vacuumProjection) = 0 := by
    rw [TensorProduct.smul_tmul', ← functionalCalculus_one_sub_negGrading,
      TensorProduct.sub_tmul]
    exact sub_eq_zero.2 h.symm
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact cayley_neg_one_ne (sub_eq_zero.1 h2).symm
  · apply one_tmul_vacuumProjection_ne_zero fockReal
    have := congrArg (LinearMap.mulLeft ℂ (ComplexCliffordAlgebra.ι ℝ 1 ⊗ₜ[ℂ]
      (1 : fockReal.carrier →L[ℂ] fockReal.carrier))) h2
    rw [map_zero, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, ι_one_mul_self,
      one_mul] at this
    exact this

/-- The degenerate point on record: `kuZeroUnit` of `KU(0)`, `f ↦ f(0)·(1 ⊗ p₀)`, is even, as
every point of `KU(0)` must be (`Cl(0) = ℂ` carries the trivial grading, so the grading clause
collapses there); `η(1)` is not even (`etaOne_not_even`). -/
theorem kuZeroUnit_even (H : SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin 0)))
    (f : C₀(ℝ, ℂ)) : (kuZeroUnit H).toStarHom (negGrading f) = (kuZeroUnit H).toStarHom f := by
  rw [(kuLevel_zero_two_points H).1, (kuLevel_zero_two_points H).1]
  show f (-0) • _ = _
  rw [neg_zero]

section MulIso

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- (6.4.10) is multiplicative: `κ(a a', b b') = κ(a, b) κ(a', b')`. -/
theorem kuMultiplicationIso_κ_mul {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) (a a' : HV.carrier →L[ℂ] HV.carrier)
    (b b' : HW.carrier →L[ℂ] HW.carrier) :
    M.κ (a * a') (b * b') = M.κ a b * M.κ a' b' := by
  have key : ∀ t, M.κ (a * a') (b * b') (M.u t) = (M.κ a b * M.κ a' b') (M.u t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      show M.κ (a * a') (b * b') (M.u (x ⊗ₜ y)) = M.κ a b (M.κ a' b' (M.u (x ⊗ₜ y)))
      rw [M.κ_u, M.κ_u, M.κ_u]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  ext z
  exact congrFun (M.denseRange_u.equalizer (M.κ (a * a') (b * b')).continuous
    (M.κ a b * M.κ a' b').continuous (funext key)) z

end MulIso

/-- The data `u`, `κ` underlying (6.4.10)–(6.4.12) for the orthogonal sum `ℝ ⊕ ℝ = ℝ²` on the
Fock spaces `H_ℝ = ℓ²(ℕ, ℂ)` and `H_{ℝ²} = ℓ²(ℕ, ℓ²(ℕ, ℂ))`: `inl`, `inr` the two coordinate
lines, `u(x ⊗ y) = (i ↦ xᵢ y)`, so `xⁿ ⊗ yᵐ ↦ xⁿyᵐ`, and `κ(a, b) = a ⊗ b`.
See more: Schwede, Global homotopy theory, §6.4, Construction 6.4.9, eqs. (6.4.10)–(6.4.12),
printed p. 668, pdf p. 685, where `u` is an isometry with dense image and `κ` an injective
algebra homomorphism; here `κ` is defined on all bounded operators. The source treats general
`V`, `W`; the case `ℝ ⊕ ℝ` and the `ℓ²` coordinates are chosen here. -/
def kuMulIsoRealReal : KUMultiplicationIso fockReal fockReal fockR2 where
  inl := inclR2 0
  inr := inclR2 1
  inner_inl_inr := inner_inclR2
  exists_add := exists_inclR2_add
  u := u2
  denseRange_u := denseRange_u2
  u_pow := u2_pow
  κ := kappa2
  κ_u := kappa2_u2

/-- Identification: `u` sends `e₁ ⊗ e₁` (the vectors `x`, `y`) to `xy = E(1, 1) ≠ 0`. -/
theorem kuMulIsoRealReal_u_xy :
    kuMulIsoRealReal.u (lp.single 2 1 1 ⊗ₜ lp.single 2 1 1) = basis2 1 1 ∧ basis2 1 1 ≠ 0 :=
  u2_single_one_one

/-- Two general laws (`kuMultiplicationIso_κ_mul`, `kuMultiplicationIso_κ_vacuum`; true of every
`M`, `kuMulIsoZero` included) read at the term: `κ` is multiplicative on pairs, and (6.4.11)
"sends p0 ⊗ p0 to p0" (printed p. 669, pdf p. 686). The source calls (6.4.10) an
"injective homomorphism of C-algebras" (printed p. 668, pdf p. 685); injectivity and compact
values are not proved here. -/
theorem kuMulIsoRealReal_first :
    (∀ (a a' b b' : fockReal.carrier →L[ℂ] fockReal.carrier),
      kuMulIsoRealReal.κ (a * a') (b * b') = kuMulIsoRealReal.κ a b * kuMulIsoRealReal.κ a' b') ∧
    kuMulIsoRealReal.κ fockReal.vacuumProjection fockReal.vacuumProjection =
      fockR2.vacuumProjection :=
  ⟨kuMultiplicationIso_κ_mul kuMulIsoRealReal, kuMultiplicationIso_κ_vacuum kuMulIsoRealReal⟩

/-- Index spaces against the degenerate term on record `kuMulIsoZero` (`0 ⊕ 0 = 0`, whose summand
inclusions are zero): this separates the index spaces only (any isometry out of `ℝ` passes); the
separation at the data is `kuMulIsoRealReal_u_xy`, `kuMulIsoRealReal_separation` and
`kuMulIsoRealReal_κ_not_comm`. -/
theorem kuMulIsoRealReal_inr_ne_zero :
    kuMulIsoRealReal.inr 1 ≠ 0 ∧ ∀ w, kuMulIsoZero.inr w = 0 := by
  refine ⟨fun h => ?_, fun w => PiLp.ext fun i => i.elim0⟩
  have := kuMulIsoRealReal.inr.norm_map 1
  rw [h, norm_zero, norm_one] at this
  exact zero_ne_one this

/-- The unit vector `eᵢ` of `H_ℝ = ℓ²(ℕ, ℂ)`. -/
def eR (i : ℕ) : fockReal.carrier := lp.single 2 i 1

/-- The vacuum of `H_ℝ = ℓ²(ℕ, ℂ)` is the unit vector `e₀`. -/
theorem fockReal_emb_one : fockReal.emb 1 = eR 0 := by
  have h := fockEmb_pow 0 0
  rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul] at h
  exact h

/-- The unit vectors `eᵢ` of `H_ℝ` are orthonormal. -/
theorem inner_eR (i j : ℕ) : inner ℂ (eR i) (eR j) = if j = i then 1 else 0 := by
  show inner ℂ (lp.single 2 i 1 : L2) (lp.single 2 j 1 : L2) = _
  rw [lp.inner_single_left, lp.single_apply]
  split_ifs with h
  · rw [h, Pi.single_eq_same, RCLike.inner_apply, map_one, one_mul]
  · rw [Pi.single_eq_of_ne (Ne.symm h), inner_zero_right]

/-- `p₀ eᵢ` on `H_ℝ`: `e₀` for `i = 0`, and `0` otherwise. -/
theorem vacuumProjection_eR (i : ℕ) :
    fockReal.vacuumProjection (eR i) = if i = 0 then eR 0 else 0 := by
  rw [vacuumProjection_apply, fockReal_emb_one, inner_eR]
  split_ifs <;> simp only [one_smul, zero_smul]

/-- The projection `q` of `H_ℝ` on the line `ℂ·e₁`. -/
def projE1 : fockReal.carrier →L[ℂ] fockReal.carrier := (innerSL ℂ (eR 1)).smulRight (eR 1)

/-- `q eᵢ`: `e₁` for `i = 1`, and `0` otherwise. -/
theorem projE1_eR (i : ℕ) : projE1 (eR i) = if i = 1 then eR 1 else 0 := by
  rw [projE1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_eR]
  split_ifs <;> simp only [one_smul, zero_smul]

/-- On `H_0 = ℂ` the vacuum projection `p₀` is the identity. -/
theorem zeroFock_vacuumProjection_apply (z : zeroFock.carrier) :
    zeroFock.vacuumProjection z = z := by
  rw [vacuumProjection_apply]
  show inner ℂ (zeroAug 1) (show ℂ from z) • zeroAug 1 = (show ℂ from z)
  simp only [map_one, mul_one, smul_eq_mul]
  exact (RCLike.inner_apply (1 : ℂ) (show ℂ from z)).trans (by rw [map_one]; exact mul_one _)

/-- Separation: at `ℝ ⊕ ℝ`, `κ(p₀, p₀)` kills the non-zero vector `xy = E(1, 1)`; at the
degenerate `kuMulIsoZero`, `κ(p₀, p₀)` is injective (`p₀ = 1` on `H_0 = ℂ`). -/
theorem kuMulIsoRealReal_separation :
    kuMulIsoRealReal.κ fockReal.vacuumProjection fockReal.vacuumProjection (basis2 1 1) = 0 ∧
    basis2 1 1 ≠ 0 ∧
    Function.Injective (kuMulIsoZero.κ zeroFock.vacuumProjection zeroFock.vacuumProjection) := by
  refine ⟨?_, kuMulIsoRealReal_u_xy.2, fun x y hxy => ?_⟩
  · have hx : basis2 1 1 = kuMulIsoRealReal.u (eR 1 ⊗ₜ eR 1) := kuMulIsoRealReal_u_xy.1.symm
    rw [hx, kuMulIsoRealReal.κ_u, vacuumProjection_eR, if_neg one_ne_zero,
      TensorProduct.zero_tmul, map_zero]
  · have hx : zeroFock.vacuumProjection (zeroFock.vacuumProjection x) =
        zeroFock.vacuumProjection (zeroFock.vacuumProjection y) := hxy
    rwa [zeroFock_vacuumProjection_apply, zeroFock_vacuumProjection_apply,
      zeroFock_vacuumProjection_apply, zeroFock_vacuumProjection_apply] at hx

/-- `ℂ`-linear maps `ℂ → ℂ` commute. -/
theorem clm_complex_mul_comm (a b : ℂ →L[ℂ] ℂ) : a * b = b * a := by
  ext
  show a (b 1) = b (a 1)
  rw [clm_complex_apply a (b 1), clm_complex_apply b (a 1)]
  ring

/-- Separation through `κ` (the first half uses only `κ_u` and `u` isometric, so it holds of every
term of this type): on `B(H_ℝ)`, `κ(p₀, q) ≠ κ(q, p₀)` for `q` the projection on
`e₁` (tested on `u(e₀ ⊗ e₁)`), while on `B(H_0) = ℂ` every `κ(a, b) = ab` is symmetric. -/
theorem kuMulIsoRealReal_κ_not_comm :
    (∃ a b, kuMulIsoRealReal.κ a b ≠ kuMulIsoRealReal.κ b a) ∧
    ∀ a b, kuMulIsoZero.κ a b = kuMulIsoZero.κ b a := by
  refine ⟨⟨fockReal.vacuumProjection, projE1, fun h => ?_⟩, fun a b => ?_⟩
  · have h1 := congrArg (fun T : fockR2.carrier →L[ℂ] fockR2.carrier =>
      T (kuMulIsoRealReal.u (eR 0 ⊗ₜ eR 1))) h
    simp only [kuMulIsoRealReal.κ_u, vacuumProjection_eR, projE1_eR, one_ne_zero, zero_ne_one,
      if_true, if_false, TensorProduct.zero_tmul, map_zero] at h1
    have h2 := kuMulIsoRealReal.u.inner_map_map (eR 0 ⊗ₜ eR 1) (eR 0 ⊗ₜ eR 1)
    rw [h1, inner_zero_left, TensorProduct.inner_tmul, inner_eR, inner_eR, if_pos rfl,
      if_pos rfl, one_mul] at h2
    exact zero_ne_one h2
  · show a * b = b * a
    exact clm_complex_mul_comm a b

/-- The identity `η(1) = j[ℂ·1; 1]` stated in Schwede, Construction 6.4.13, printed p. 670,
pdf p. 687: `etaOne` agrees with the image in `KU` of the single line `ℂ·1` at the point `1`. -/
theorem etaOne_eq_toKU : etaOne.toStarHom =
    (singleLine (fockReal.emb 1) ((1 : ℝ) : OnePoint ℝ) (coe_ne_infty 1)).toKU.toStarHom :=
  NonUnitalStarAlgHom.ext fun f => (toKU_singleLine fockReal 1 f).symm

end KTheoryGlobalSpectrumSanity

namespace KTheoryGlobalSpectrumSanity

section KappaLaws

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `κ` on rank-one operators:
`κ(⟨x, ·⟩ x', ⟨y, ·⟩ y') = ⟨u(x ⊗ y), ·⟩ u(x' ⊗ y')`, for every term `M`; this is the step on
generators in the construction of `κ`.
Catalogue: ht-con-isomorphisms-underlying-the-ku-multiplication. -/
theorem kuMultiplicationIso_κ_rankOne {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) (x x' : HV.carrier) (y y' : HW.carrier) :
    M.κ ((innerSL ℂ x).smulRight x') ((innerSL ℂ y).smulRight y') =
      (innerSL ℂ (M.u (x ⊗ₜ y))).smulRight (M.u (x' ⊗ₜ y')) := by
  have key : ∀ t, M.κ ((innerSL ℂ x).smulRight x') ((innerSL ℂ y).smulRight y') (M.u t) =
      (innerSL ℂ (M.u (x ⊗ₜ y))).smulRight (M.u (x' ⊗ₜ y')) (M.u t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z w =>
      rw [M.κ_u]
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [LinearIsometry.inner_map_map, TensorProduct.inner_tmul, TensorProduct.smul_tmul_smul,
        map_smul]
    | add s t hs ht => simp only [map_add, hs, ht]
  ext z
  exact congrFun (M.denseRange_u.equalizer
    (M.κ ((innerSL ℂ x).smulRight x') ((innerSL ℂ y).smulRight y')).continuous
    ((innerSL ℂ (M.u (x ⊗ₜ y))).smulRight (M.u (x' ⊗ₜ y'))).continuous (funext key)) z

/-- `κ` sends a pair of rank-one generators of `K_V`,
`K_W` into `K_U`, for every term `M` (the generators only: the closure step is
`kuMultiplicationIso_κ_mem_compact` below).
Catalogue: ht-con-isomorphisms-underlying-the-ku-multiplication. -/
theorem kuMultiplicationIso_κ_rankOne_mem_compact {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) (x x' : HV.carrier) (y y' : HW.carrier) :
    M.κ ((innerSL ℂ x).smulRight x') ((innerSL ℂ y).smulRight y') ∈
      ContinuousLinearMap.compactStarSubalgebra HU.carrier := by
  rw [kuMultiplicationIso_κ_rankOne]
  exact NonUnitalStarSubalgebra.le_topologicalClosure _
    (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(M.u (x ⊗ₜ y), M.u (x' ⊗ₜ y')), rfl⟩)

/-- `κ` is determined by `u`: two terms with the same isometry `u` have the same `κ` (the `κ`
half of the uniqueness of the structure; the uniqueness of `u` given `inl`, `inr` is not
proved here).
Catalogue: ht-con-isomorphisms-underlying-the-ku-multiplication. -/
theorem kuMultiplicationIso_κ_eq_of_u {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M M' : KUMultiplicationIso HV HW HU) (h : M.u = M'.u) : M.κ = M'.κ := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  have key : ∀ t, M.κ a b (M.u t) = M'.κ a b (M.u t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rw [M.κ_u, h, M'.κ_u]
    | add s t hs ht => simp only [map_add, hs, ht]
  ext z
  exact congrFun (M.denseRange_u.equalizer (M.κ a b).continuous (M'.κ a b).continuous
    (funext key)) z

/-- `κ` is compatible with adjoints:
`κ(a*, b*) = κ(a, b)*`, for every term `M` and all bounded `a`, `b`.
Catalogue: ht-con-isomorphisms-underlying-the-ku-multiplication. -/
theorem kuMultiplicationIso_κ_star {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) (a : HV.carrier →L[ℂ] HV.carrier)
    (b : HW.carrier →L[ℂ] HW.carrier) :
    M.κ (star a) (star b) = star (M.κ a b) := by
  have hu : ∀ (a : HV.carrier →L[ℂ] HV.carrier) (b : HW.carrier →L[ℂ] HW.carrier) t,
      M.κ a b (M.u t) = M.u (TensorProduct.map (a : HV.carrier →ₗ[ℂ] HV.carrier)
        (b : HW.carrier →ₗ[ℂ] HW.carrier) t) := by
    intro a b t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rw [M.κ_u, TensorProduct.map_tmul]; rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  have hadj : ∀ s t, inner ℂ (TensorProduct.map ((star a : HV.carrier →L[ℂ] HV.carrier) :
      HV.carrier →ₗ[ℂ] HV.carrier) ((star b : HW.carrier →L[ℂ] HW.carrier) :
      HW.carrier →ₗ[ℂ] HW.carrier) s) t = inner ℂ s (TensorProduct.map
        (a : HV.carrier →ₗ[ℂ] HV.carrier) (b : HW.carrier →ₗ[ℂ] HW.carrier) t) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, inner_zero_left]
    | tmul x y =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, inner_zero_right]
      | tmul z w =>
        simp only [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, TensorProduct.inner_tmul]
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      | add t t' ht ht' => simp only [map_add, inner_add_right, ht, ht']
    | add s s' hs hs' => simp only [map_add, inner_add_left, hs, hs']
  have h1 : ∀ s y, inner ℂ (M.κ (star a) (star b) (M.u s)) y = inner ℂ (M.u s) (M.κ a b y) := by
    intro s y
    refine M.denseRange_u.induction_on (p := fun y =>
      inner ℂ (M.κ (star a) (star b) (M.u s)) y = inner ℂ (M.u s) (M.κ a b y)) y
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (M.κ a b).continuous)) fun t => ?_
    rw [hu, hu, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, hadj]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
  exact M.denseRange_u.induction_on (p := fun x =>
    inner ℂ (M.κ (star a) (star b) x) y = inner ℂ x (M.κ a b y)) x
    (isClosed_eq ((M.κ (star a) (star b)).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) fun s => h1 s y

/-- `κ` sends `K_V × K_W` into `K_U`: for compact `a`,
`b`, `κ(a, b)` is compact, for every term `M` (the condition a KU multiplication built from
`mulMap` needs to meet `KULevel.mem_compact`).
Catalogue: ht-con-isomorphisms-underlying-the-ku-multiplication. -/
theorem kuMultiplicationIso_κ_mem_compact {HV : SymmetricAlgebra.HilbertCompletion V}
    {HW : SymmetricAlgebra.HilbertCompletion W} {HU : SymmetricAlgebra.HilbertCompletion U}
    (M : KUMultiplicationIso HV HW HU) {a : HV.carrier →L[ℂ] HV.carrier}
    (ha : a ∈ ContinuousLinearMap.compactStarSubalgebra HV.carrier)
    {b : HW.carrier →L[ℂ] HW.carrier}
    (hb : b ∈ ContinuousLinearMap.compactStarSubalgebra HW.carrier) :
    M.κ a b ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier := by
  have hbound : ∀ (a : HV.carrier →L[ℂ] HV.carrier) (b : HW.carrier →L[ℂ] HW.carrier),
      ‖M.κ a b‖ ≤ ‖a‖ * ‖b‖ := by
    intro a b
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun z => ?_
    refine M.denseRange_u.induction_on (p := fun z => ‖M.κ a b z‖ ≤ ‖a‖ * ‖b‖ * ‖z‖) z
      (isClosed_le (M.κ a b).continuous.norm (continuous_const.mul continuous_norm))
      fun t => ?_
    have hκ : M.κ a b (M.u t) = M.u (TensorProduct.mapL a b t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x y => rw [M.κ_u, TensorProduct.mapL_tmul]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [hκ, LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact (TensorProduct.mapL a b).le_of_opNorm_le (TensorProduct.norm_mapL_le a b) t
  have hcontL : ∀ b : HW.carrier →L[ℂ] HW.carrier, Continuous fun a => M.κ a b := fun b =>
    ((M.κ.flip b).mkContinuous ‖b‖ fun a => (hbound a b).trans_eq (mul_comm _ _)).continuous
  have hcontR : ∀ a : HV.carrier →L[ℂ] HV.carrier, Continuous fun b => M.κ a b := fun a =>
    ((M.κ a).mkContinuous ‖a‖ fun b => hbound a b).continuous
  have hideal : ∀ k ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier,
      ∀ T : HU.carrier →L[ℂ] HU.carrier,
      T * k ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier ∧
        k * T ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier := by
    have hadj : ∀ k ∈ NonUnitalStarAlgebra.adjoin ℂ (Set.range fun p : HU.carrier × HU.carrier =>
        (innerSL ℂ p.1).smulRight p.2), ∀ T : HU.carrier →L[ℂ] HU.carrier,
        T * k ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier ∧
          k * T ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier := by
      intro k hk
      induction hk using NonUnitalStarAlgebra.adjoin_induction with
      | mem k hk =>
        obtain ⟨⟨p, q⟩, rfl⟩ := hk
        intro T
        refine ⟨?_, ?_⟩
        · have e : T * (innerSL ℂ p).smulRight q = (innerSL ℂ p).smulRight (T q) :=
            ContinuousLinearMap.ext fun z => by
              simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.smulRight_apply, map_smul]
          rw [e]
          exact NonUnitalStarSubalgebra.le_topologicalClosure _
            (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(p, T q), rfl⟩)
        · have e : (innerSL ℂ p).smulRight q * T =
              (innerSL ℂ (ContinuousLinearMap.adjoint T p)).smulRight q :=
            ContinuousLinearMap.ext fun z => by
              simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
                ContinuousLinearMap.adjoint_inner_left]
          rw [e]
          exact NonUnitalStarSubalgebra.le_topologicalClosure _
            (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(ContinuousLinearMap.adjoint T p, q), rfl⟩)
      | add k k' _ _ hk hk' =>
        intro T
        rw [mul_add, add_mul]
        exact ⟨add_mem (hk T).1 (hk' T).1, add_mem (hk T).2 (hk' T).2⟩
      | zero =>
        intro T
        rw [mul_zero, zero_mul]
        exact ⟨zero_mem _, zero_mem _⟩
      | mul k k' hk₀ hk₀' hk hk' =>
        intro T
        rw [← mul_assoc T k k', mul_assoc k k' T]
        exact ⟨mul_mem (hk T).1 (NonUnitalStarSubalgebra.le_topologicalClosure _ hk₀'),
          mul_mem (NonUnitalStarSubalgebra.le_topologicalClosure _ hk₀) (hk' T).2⟩
      | smul c k _ hk =>
        intro T
        rw [mul_smul_comm, smul_mul_assoc]
        exact ⟨SMulMemClass.smul_mem c (hk T).1, SMulMemClass.smul_mem c (hk T).2⟩
      | star k _ hk =>
        intro T
        have e1 : T * star k = star (k * star T) := by rw [star_mul, star_star]
        have e2 : star k * T = star (star T * k) := by rw [star_mul, star_star]
        rw [e1, e2]
        exact ⟨star_mem (hk (star T)).2, star_mem (hk (star T)).1⟩
    intro k hk T
    refine ⟨(NonUnitalStarSubalgebra.isClosed_topologicalClosure _).closure_subset
      (map_mem_closure (f := fun k' => T * k') (continuous_const.mul continuous_id) hk
        fun k' hk' => (hadj k' hk' T).1),
      (NonUnitalStarSubalgebra.isClosed_topologicalClosure _).closure_subset
      (map_mem_closure (f := fun k' => k' * T) (continuous_id.mul continuous_const) hk
        fun k' hk' => (hadj k' hk' T).2)⟩
  have hstar : ∀ x x' : HV.carrier,
      (innerSL ℂ x).smulRight x' = star ((innerSL ℂ x').smulRight x) := by
    intro x x'
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    ring
  have h1 : ∀ b ∈ NonUnitalStarAlgebra.adjoin ℂ (Set.range fun p : HW.carrier × HW.carrier =>
      (innerSL ℂ p.1).smulRight p.2), ∀ x x' : HV.carrier,
      M.κ ((innerSL ℂ x).smulRight x') b ∈
        ContinuousLinearMap.compactStarSubalgebra HU.carrier := by
    intro b hb
    induction hb using NonUnitalStarAlgebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨⟨y, y'⟩, rfl⟩ := hb
      exact fun x x' => kuMultiplicationIso_κ_rankOne_mem_compact M x x' y y'
    | add b b' _ _ hb hb' =>
      intro x x'
      rw [map_add]
      exact add_mem (hb x x') (hb' x x')
    | zero =>
      intro x x'
      rw [map_zero]
      exact zero_mem _
    | mul b b' _ _ _ hb' =>
      intro x x'
      rw [← one_mul ((innerSL ℂ x).smulRight x'), kuMultiplicationIso_κ_mul]
      exact (hideal _ (hb' x x') _).1
    | smul c b _ hb =>
      intro x x'
      rw [map_smul]
      exact SMulMemClass.smul_mem c (hb x x')
    | star b _ hb =>
      intro x x'
      rw [hstar x x', kuMultiplicationIso_κ_star]
      exact star_mem (hb x' x)
  have h2 : ∀ b ∈ ContinuousLinearMap.compactStarSubalgebra HW.carrier, ∀ x x' : HV.carrier,
      M.κ ((innerSL ℂ x).smulRight x') b ∈
        ContinuousLinearMap.compactStarSubalgebra HU.carrier := fun b hb x x' =>
    (NonUnitalStarSubalgebra.isClosed_topologicalClosure _).closure_subset
      (map_mem_closure (hcontR _) hb fun b hb => h1 b hb x x')
  have h3 : ∀ a ∈ NonUnitalStarAlgebra.adjoin ℂ (Set.range fun p : HV.carrier × HV.carrier =>
      (innerSL ℂ p.1).smulRight p.2), ∀ b ∈ ContinuousLinearMap.compactStarSubalgebra HW.carrier,
      M.κ a b ∈ ContinuousLinearMap.compactStarSubalgebra HU.carrier := by
    intro a ha
    induction ha using NonUnitalStarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨⟨x, x'⟩, rfl⟩ := ha
      exact fun b hb => h2 b hb x x'
    | add a a' _ _ ha ha' =>
      intro b hb
      rw [map_add, LinearMap.add_apply]
      exact add_mem (ha b hb) (ha' b hb)
    | zero =>
      intro b _
      rw [map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | mul a a' _ _ _ ha' =>
      intro b hb
      rw [← one_mul b, kuMultiplicationIso_κ_mul]
      exact (hideal _ (ha' b hb) _).1
    | smul c a _ ha =>
      intro b hb
      rw [map_smul, LinearMap.smul_apply]
      exact SMulMemClass.smul_mem c (ha b hb)
    | star a _ ha =>
      intro b hb
      rw [← star_star b, kuMultiplicationIso_κ_star]
      exact star_mem (ha (star b) (star_mem hb))
  exact (NonUnitalStarSubalgebra.isClosed_topologicalClosure _).closure_subset
    (map_mem_closure (f := fun a' => M.κ a' b) (hcontL b) ha fun a' ha' => h3 a' ha' b hb)

end KappaLaws

end KTheoryGlobalSpectrumSanity

