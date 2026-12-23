import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Resolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Tensor products with modules induced along a differential frame

A module over a ring with a frame is induced from a module over the functions if it is freely the
sum of monomials applied to it, on the right or on the left. Transfer modules in coordinates are of
these kinds. With a right module induced from `C` the tensor product over the operators is
`C ⊗ -`, with a left one induced from `Q` it is `- ⊗ Q`. Hence a resolution of a module `N` flat
over the functions stays exact after tensoring with an induced right module, and so does a
resolution of an induced left module after tensoring with a right module flat over the functions.

## Main results

* `DifferentialFrame.IsInducedRight.tensorEquiv`: `T ⊗_D N = C ⊗_R N`.
* `DifferentialFrame.IsInducedRight.exact_map`: no higher Tor with modules flat over functions.
* `DifferentialFrame.IsInducedLeft.isGood`, `DifferentialFrame.IsGood.exact_map`: no higher Tor
  with right modules flat over functions.
-/

noncomputable section

open TensorProduct

universe u

namespace Module.Flat

variable {R : Type u} [CommRing R] (C : Type*) [AddCommGroup C] [Module R C]

/-- An exact sequence of flat modules ending in a surjection stays exact after tensoring with any
module. -/
theorem exact_lTensor_of_forall_exact (M : ℕ → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, Module.Flat R (M i)] (d : ∀ i, M (i + 1) →ₗ[R] M i)
    (h0 : Function.Surjective (d 0)) (h : ∀ i, Function.Exact (d (i + 1)) (d i)) (i : ℕ) :
    Function.Exact ((d (i + 1)).lTensor C) ((d i).lTensor C) := by
  have hflat : ∀ i, Module.Flat R (LinearMap.range (d i)) := by
    intro i
    induction i with
    | zero =>
      rw [LinearMap.range_eq_top.2 h0]
      exact Module.Flat.of_linearEquiv Submodule.topEquiv
    | succ i ih =>
      rw [← (h i).linearMap_ker_eq, ← LinearMap.ker_rangeRestrict]
      exact ker_of_surjective (d i).rangeRestrict (d i).surjective_rangeRestrict
  have hsub : Function.Injective ((LinearMap.range (d i)).subtype.lTensor C) := by
    match i with
    | 0 =>
      let e : LinearMap.range (d 0) ≃ₗ[R] M 0 := LinearEquiv.ofBijective
        (LinearMap.range (d 0)).subtype ⟨Subtype.val_injective, fun x =>
          ⟨⟨x, h0 x⟩, rfl⟩⟩
      exact (LinearEquiv.lTensor C e).injective
    | i + 1 =>
      exact LinearMap.lTensor_injective_of_exact_of_flat (d i).rangeRestrict
        (d i).surjective_rangeRestrict _ (Submodule.injective_subtype _)
        (fun x => by
          rw [← Subtype.coe_inj (a := (d i).rangeRestrict x)]
          simpa using h i x) C
  have hd : d i = (LinearMap.range (d i)).subtype ∘ₗ (d i).rangeRestrict := rfl
  rw [hd, LinearMap.lTensor_comp, LinearMap.coe_comp]
  have hex : Function.Exact (d (i + 1)) (d i).rangeRestrict := fun x => by
    rw [← h i x, ← Subtype.coe_inj]
    rfl
  exact (_root_.lTensor_exact C hex (d i).surjective_rangeRestrict).comp_injective _ hsub
    (map_zero _)

end Module.Flat

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {C : Type*} [AddCommGroup C] [Module R C] {T : Type*} [AddCommGroup T] [Module Dᵐᵒᵖ T]

/-- A right module over the operators is induced from `C` along `ι` if it is freely the sum of the
`ι c ∂^α`. -/
structure IsInducedRight (ι : C →+ T) : Prop where
  map_smul : ∀ (r : R) (c : C), ι (r • c) = MulOpposite.op (Φ.coeff r) • ι c
  bijective : Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
    (DistribSMul.toAddMonoidHom T (MulOpposite.op (Φ.opMonomial α))).comp ι)

namespace IsInducedRight

variable {Φ} {ι : C →+ T} (hT : Φ.IsInducedRight ι) {N : Type*} [AddCommGroup N] [Module D N]

include hT in
/-- The elements `ι c ∂^α` generate. -/
theorem induction_on {motive : T → Prop} (zero : motive 0)
    (add : ∀ t t', motive t → motive t' → motive (t + t'))
    (mono : ∀ c α, motive (MulOpposite.op (Φ.opMonomial α) • ι c)) (t : T) :
    motive t := by
  obtain ⟨x, rfl⟩ := hT.bijective.2 t
  induction x using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single α c => simpa using mono c α

variable [Module R N] (hN : ∀ (r : R) (x : N), Φ.coeff r • x = r • x)

/-- The pairing `(c ∂^α, x) ↦ c ⊗ ∂^α x`. -/
def pairing : T →+ N →+ C ⊗[R] N :=
  (Finsupp.liftAddHom fun α : Fin n →₀ ℕ => AddMonoidHom.mk'
    (fun c : C => (TensorProduct.mk R C N c).toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom N (Φ.opMonomial α)))
    fun c c' => AddMonoidHom.ext fun x => by simp).comp
    (AddEquiv.ofBijective _ hT.bijective).symm.toAddMonoidHom

theorem pairing_mono (c : C) (α : Fin n →₀ ℕ) (x : N) :
    hT.pairing (MulOpposite.op (Φ.opMonomial α) • ι c) x = c ⊗ₜ[R] (Φ.opMonomial α • x) := by
  have h : (AddEquiv.ofBijective _ hT.bijective).symm (MulOpposite.op (Φ.opMonomial α) • ι c) =
      Finsupp.single α c := by
    rw [AddEquiv.symm_apply_eq]
    simp
  simp [pairing, h]

include hN in
/-- The pairing carries an operator from a generator to the module. -/
theorem pairing_gen (c : C) (P : D) (x : N) :
    hT.pairing (MulOpposite.op P • ι c) x = c ⊗ₜ[R] (P • x) := by
  induction P using Φ.operator_induction with
  | add P Q hP hQ =>
    rw [MulOpposite.op_add, add_smul, map_add, AddMonoidHom.add_apply, hP, hQ, add_smul, tmul_add]
  | mono a α =>
    rw [MulOpposite.op_mul, mul_smul, mul_smul, ← hT.map_smul, hT.pairing_mono, hN, smul_tmul]

include hN in
/-- **The pairing is balanced.** -/
theorem pairing_op_smul (t : T) (P : D) (x : N) :
    hT.pairing (MulOpposite.op P • t) x = hT.pairing t (P • x) := by
  induction t using hT.induction_on with
  | zero => simp
  | add s t hs ht => simp [smul_add, hs, ht]
  | mono c α => rw [← mul_smul, ← MulOpposite.op_mul, hT.pairing_gen hN, hT.pairing_mono, mul_smul]

/-- **Tensoring with an induced right module** is tensoring with its generating module. -/
def tensorEquiv : BalancedTensorProduct D T N ≃+ C ⊗[R] N :=
  AddMonoidHom.toAddEquiv
    (BalancedTensorProduct.lift hT.pairing (hT.pairing_op_smul hN))
    (liftAddHom ((BalancedTensorProduct.tmulHom D T N).comp ι) fun r c x => by
      simp only [AddMonoidHom.comp_apply, hT.map_smul, BalancedTensorProduct.tmulHom_balanced,
        hN])
    (BalancedTensorProduct.addHom_ext fun t x => by
      induction t using hT.induction_on with
      | zero => simp
      | add s t hs ht => simp_all
      | mono c α =>
        rw [AddMonoidHom.comp_apply, BalancedTensorProduct.lift_tmulHom, hT.pairing_mono,
          BalancedTensorProduct.tmulHom_balanced]
        rfl)
    (AddMonoidHom.ext fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp_all
      | tmul c x =>
        have h := hT.pairing_gen hN c 1 x
        rw [MulOpposite.op_one, one_smul, one_smul] at h
        simpa using h)

/-- The equivalence on elementary tensors. -/
theorem tensorEquiv_tmul (t : T) (x : N) :
    hT.tensorEquiv hN (BalancedTensorProduct.tmulHom D T N t x) = hT.pairing t x :=
  rfl

/-- The equivalence is natural in the left module. -/
theorem tensorEquiv_map {N' : Type*} [AddCommGroup N'] [Module D N'] [Module R N']
    (hN' : ∀ (r : R) (x : N'), Φ.coeff r • x = r • x) (g : N →ₗ[D] N') (g' : N →ₗ[R] N')
    (hg : ∀ x, g' x = g x) (z : BalancedTensorProduct D T N) :
    hT.tensorEquiv hN' (BalancedTensorProduct.map LinearMap.id g z) =
      g'.lTensor C (hT.tensorEquiv hN z) := by
  induction z using BalancedTensorProduct.tmul_induction with
  | zero => simp
  | add a b ha hb => simp_all
  | tmul t x =>
    simp only [BalancedTensorProduct.map_tmulHom, tensorEquiv_tmul, LinearMap.id_coe, id_eq]
    induction t using hT.induction_on with
    | zero => simp
    | add s t hs ht => simp [hs, ht]
    | mono c α => simp [hT.pairing_mono, hg, g.map_smul]

end IsInducedRight

section FlatFunctions

/-- The functions acting on a right module. -/
def coeffOp : R →+* Dᵐᵒᵖ :=
  Φ.coeff.toOpposite fun a b => by
    show Φ.coeff a * Φ.coeff b = Φ.coeff b * Φ.coeff a
    rw [← map_mul, mul_comm a b, map_mul]

/-- A left module is flat over the functions. -/
def IsFlatLeft (N : Type u) [AddCommGroup N] [Module D N] : Prop :=
  letI := Module.compHom N Φ.coeff
  Module.Flat R N

/-- A right module is flat over the functions. -/
def IsFlatRight (M : Type u) [AddCommGroup M] [Module Dᵐᵒᵖ M] : Prop :=
  letI := Module.compHom M Φ.coeffOp
  Module.Flat R M

variable {M M' : Type u} [AddCommGroup M] [AddCommGroup M']

/-- A module free on the monomials from the left is flat over the functions. -/
theorem isFlatLeft_of_bijective [Module D M] {κ : Type u} (b : κ → M)
    (h : Function.Bijective (Finsupp.liftAddHom fun i =>
      (AddMonoidHom.flip (AddMonoidHom.mk' (fun r : R => DistribSMul.toAddMonoidHom M (Φ.coeff r))
        fun r r' => AddMonoidHom.ext fun m => by simp [add_smul])) (b i))) :
    Φ.IsFlatLeft M := by
  let _ := Module.compHom M Φ.coeff
  refine Module.Flat.of_linearEquiv (LinearEquiv.ofBijective
    (Finsupp.linearCombination R b) ?_).symm
  convert h using 1
  funext c
  simp [Finsupp.linearCombination_apply, Finsupp.liftAddHom_apply]
  rfl

/-- The operators are free over the functions acting from the left. -/
theorem isFlatLeft_self : Φ.IsFlatLeft D := by
  let _ : Module R D := Module.compHom D Φ.coeff
  exact Module.Flat.of_linearEquiv (M := MvPolynomial (Fin n) R) (LinearEquiv.symm
    ((Φ.nf : MvPolynomial (Fin n) R ≃+ D).toLinearEquiv fun r s => by
      change Φ.nf (r • s) = Φ.coeff r * Φ.nf s
      rw [← MvPolynomial.C_mul', nf_C_mul]))

/-- The operators are free over the functions acting from the right. -/
theorem isFlatRight_op : Φ.IsFlatRight Dᵐᵒᵖ := by
  let _ := Module.compHom Dᵐᵒᵖ Φ.coeffOp
  have : Module.Free R Φ.RightModule := Module.Free.of_basis Φ.rightBasis
  let e : Dᵐᵒᵖ ≃ₗ[R] Φ.RightModule :=
    { toFun := fun P => Φ.toRight P.unop
      invFun := fun P => MulOpposite.op (Φ.toRight.symm P)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Flat.of_linearEquiv e

variable {Φ} in
/-- Sums of copies of a flat left module are flat. -/
theorem IsFlatLeft.finsupp [Module D M] (h : Φ.IsFlatLeft M) (κ : Type u) :
    Φ.IsFlatLeft (κ →₀ M) := by
  let _ := Module.compHom M Φ.coeff
  have : Module.Flat R M := h
  let _ := Module.compHom (κ →₀ M) Φ.coeff
  classical
  let e : (κ →₀ M) ≃ₗ[R] Π₀ _ : κ, M :=
    (finsuppAddEquivDFinsupp (ι := κ) (M := M)).toLinearEquiv fun r c => DFinsupp.ext fun i => rfl
  have : Module.Flat R (Π₀ _ : κ, M) := Module.Flat.dfinsupp_iff.2 fun _ => inferInstance
  exact Module.Flat.of_linearEquiv e

variable {Φ} in
/-- Sums of copies of a flat right module are flat. -/
theorem IsFlatRight.finsupp [Module Dᵐᵒᵖ M] (h : Φ.IsFlatRight M) (κ : Type u) :
    Φ.IsFlatRight (κ →₀ M) := by
  let _ := Module.compHom M Φ.coeffOp
  have : Module.Flat R M := h
  let _ := Module.compHom (κ →₀ M) Φ.coeffOp
  classical
  let e : (κ →₀ M) ≃ₗ[R] Π₀ _ : κ, M :=
    (finsuppAddEquivDFinsupp (ι := κ) (M := M)).toLinearEquiv fun r c => DFinsupp.ext fun i => rfl
  have : Module.Flat R (Π₀ _ : κ, M) := Module.Flat.dfinsupp_iff.2 fun _ => inferInstance
  exact Module.Flat.of_linearEquiv e

variable {Φ} in
/-- The kernel of a surjection between flat right modules is flat. -/
theorem IsFlatRight.ker [Module Dᵐᵒᵖ M] [Module Dᵐᵒᵖ M'] (hM : Φ.IsFlatRight M)
    (hM' : Φ.IsFlatRight M') (f : M →ₗ[Dᵐᵒᵖ] M') (hf : Function.Surjective f) :
    Φ.IsFlatRight (LinearMap.ker f) := by
  let _ := Module.compHom M Φ.coeffOp
  let _ := Module.compHom M' Φ.coeffOp
  let _ := Module.compHom (LinearMap.ker f) Φ.coeffOp
  have : Module.Flat R M := hM
  have : Module.Flat R M' := hM'
  let g : M →ₗ[R] M' :=
    { toFun := f, map_add' := map_add f, map_smul' := fun r m => f.map_smul _ m }
  have : Module.Flat R (LinearMap.ker g) := Module.Flat.ker_of_surjective g hf
  let e : LinearMap.ker f ≃ₗ[R] LinearMap.ker g :=
    { toFun := fun x => ⟨x, LinearMap.mem_ker.1 x.2⟩
      invFun := fun x => ⟨x, LinearMap.mem_ker.1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Flat.of_linearEquiv e

variable {Φ} in
/-- A retract of a flat left module is flat. -/
theorem IsFlatLeft.of_retract [Module D M] [Module D M'] (h : Φ.IsFlatLeft M) (i : M' →ₗ[D] M)
    (r : M →ₗ[D] M') (hri : r ∘ₗ i = LinearMap.id) : Φ.IsFlatLeft M' := by
  let _ := Module.compHom M Φ.coeff
  let _ := Module.compHom M' Φ.coeff
  have : Module.Flat R M := h
  exact Module.Flat.of_retract
    { toFun := i, map_add' := map_add i, map_smul' := fun a m => i.map_smul _ m }
    { toFun := r, map_add' := map_add r, map_smul' := fun a m => r.map_smul _ m }
    (LinearMap.ext fun m => LinearMap.congr_fun hri m)

/-- A projective module is flat over the functions. -/
theorem isFlatLeft_of_projective [Module D M] [Module.Projective D M] : Φ.IsFlatLeft M := by
  obtain ⟨r, hr⟩ := Module.projective_def'.1 (inferInstance : Module.Projective D M)
  exact (Φ.isFlatLeft_self.finsupp M).of_retract r (Finsupp.linearCombination D id) hr

end FlatFunctions

variable {Φ}

section Exact

variable {C T : Type u} [AddCommGroup C] [Module R C] [AddCommGroup T] [Module Dᵐᵒᵖ T] {ι : C →+ T}

/-- **No higher Tor between an induced right module and a module flat over the functions.** An
exact sequence of such modules ending in a surjection stays exact after tensoring. -/
theorem IsInducedRight.exact_map (hT : Φ.IsInducedRight ι) (M : ℕ → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module D (M i)] (hflat : ∀ i, Φ.IsFlatLeft (M i))
    (d : ∀ i, M (i + 1) →ₗ[D] M i) (h0 : Function.Surjective (d 0))
    (h : ∀ i, Function.Exact (d (i + 1)) (d i)) (i : ℕ) :
    Function.Exact (BalancedTensorProduct.map (LinearMap.id : T →ₗ[Dᵐᵒᵖ] T) (d (i + 1)))
      (BalancedTensorProduct.map LinearMap.id (d i)) := by
  let _ := fun i => Module.compHom (M i) Φ.coeff
  have : ∀ i, Module.Flat R (M i) := hflat
  let d' : ∀ i, M (i + 1) →ₗ[R] M i := fun i =>
    { toFun := d i, map_add' := map_add (d i), map_smul' := fun r m => (d i).map_smul _ m }
  have hN : ∀ i (r : R) (x : M i), Φ.coeff r • x = r • x := fun _ _ _ => rfl
  have key := Module.Flat.exact_lTensor_of_forall_exact C M d' h0 h i
  have e : ∀ i z, hT.tensorEquiv (hN i) (BalancedTensorProduct.map LinearMap.id (d i) z) =
      (d' i).lTensor C (hT.tensorEquiv (hN (i + 1)) z) := fun i z =>
    hT.tensorEquiv_map (hN (i + 1)) (hN i) (d i) (d' i) (fun _ => rfl) z
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := (key (hT.tensorEquiv (hN (i + 1)) z)).1 (by rw [← e, hz, map_zero])
    refine ⟨(hT.tensorEquiv (hN (i + 1 + 1))).symm y, (hT.tensorEquiv (hN (i + 1))).injective ?_⟩
    rw [e, AddEquiv.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    refine (hT.tensorEquiv (hN i)).injective ?_
    rw [e, e, key.apply_apply_eq_zero, map_zero]

end Exact

section Good

/-- Tensoring with `N` keeps an injection of right modules flat over the functions with flat
cokernel injective. -/
def IsGood (Φ : DifferentialFrame R D n) (N : Type u) [AddCommGroup N] [Module D N] : Prop :=
  ∀ (L F T : Type u) [AddCommGroup L] [Module Dᵐᵒᵖ L] [AddCommGroup F] [Module Dᵐᵒᵖ F]
    [AddCommGroup T] [Module Dᵐᵒᵖ T] (f : L →ₗ[Dᵐᵒᵖ] F) (g : F →ₗ[Dᵐᵒᵖ] T),
    Φ.IsFlatRight L → Φ.IsFlatRight F → Φ.IsFlatRight T →
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    Function.Injective (BalancedTensorProduct.map f (LinearMap.id : N →ₗ[D] N))

variable {K P N : Type u} [AddCommGroup K] [Module D K] [AddCommGroup P] [Module D P]
  [AddCommGroup N] [Module D N]

/-- The case of a presentation of the right module by a cover that keeps the injection. -/
theorem IsGood.injective_map_of_cover (hN : Φ.IsGood N) {L F T : Type u} [AddCommGroup L]
    [Module Dᵐᵒᵖ L] [AddCommGroup F] [Module Dᵐᵒᵖ F] [AddCommGroup T] [Module Dᵐᵒᵖ T]
    (hL : Φ.IsFlatRight L) (hF : Φ.IsFlatRight F) (hT : Φ.IsFlatRight T) {f : L →ₗ[Dᵐᵒᵖ] F}
    {g : F →ₗ[Dᵐᵒᵖ] T} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {i : K →ₗ[D] P} {p : P →ₗ[D] N} (hip : Function.Exact i p)
    (hp : Function.Surjective p)
    (hcover : Function.Injective (BalancedTensorProduct.map (LinearMap.id : F →ₗ[Dᵐᵒᵖ] F) i)) :
    Function.Injective (BalancedTensorProduct.map (LinearMap.id : T →ₗ[Dᵐᵒᵖ] T) i) :=
  BalancedTensorProduct.injective_map_of_presentation hfg hg hip hp hcover
    (hN L F T f g hL hF hT hf hfg hg)

/-- Tensoring with a right module flat over the functions keeps the kernel of a surjection onto a
good module. -/
theorem IsGood.injective_map (hN : Φ.IsGood N) {T : Type u} [AddCommGroup T] [Module Dᵐᵒᵖ T]
    (hT : Φ.IsFlatRight T) {i : K →ₗ[D] P} {p : P →ₗ[D] N} (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) :
    Function.Injective (BalancedTensorProduct.map (LinearMap.id : T →ₗ[Dᵐᵒᵖ] T) i) := by
  let ψ : (T →₀ Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] T := Finsupp.linearCombination Dᵐᵒᵖ id
  have hψ : Function.Surjective ψ := Finsupp.linearCombination_id_surjective Dᵐᵒᵖ T
  have hF : Φ.IsFlatRight (T →₀ Dᵐᵒᵖ) := Φ.isFlatRight_op.finsupp T
  exact hN.injective_map_of_cover (L := LinearMap.ker ψ) (f := (LinearMap.ker ψ).subtype)
    (hF.ker hT ψ hψ) hF hT Subtype.val_injective (LinearMap.exact_subtype_ker_map ψ) hψ hip hp
    (BalancedTensorProduct.injective_map_of_free_left T hi)

/-- The kernel of a surjection of good modules is good. -/
theorem IsGood.ker (hN : Φ.IsGood N) (hP : Φ.IsGood P) {i : K →ₗ[D] P} {p : P →ₗ[D] N}
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) :
    Φ.IsGood K := by
  intro L F T _ _ _ _ _ _ f g hL hF hT hf hfg hg
  have h := (hP L F T f g hL hF hT hf hfg hg).comp (hN.injective_map hL hi hip hp)
  intro a b hab
  refine h ?_
  have := congrArg (BalancedTensorProduct.map (LinearMap.id : F →ₗ[Dᵐᵒᵖ] F) i) hab
  simpa [BalancedTensorProduct.map_map] using this

/-- Goodness passes along isomorphisms. -/
theorem IsGood.of_linearEquiv (hP : Φ.IsGood P) (e : K ≃ₗ[D] P) : Φ.IsGood K := by
  intro L F T _ _ _ _ _ _ f g hL hF hT hf hfg hg a b hab
  have h := hP L F T f g hL hF hT hf hfg hg
    (a₁ := BalancedTensorProduct.map LinearMap.id e.toLinearMap a)
    (a₂ := BalancedTensorProduct.map LinearMap.id e.toLinearMap b) (by
      have h1 := congrArg (BalancedTensorProduct.map (LinearMap.id : F →ₗ[Dᵐᵒᵖ] F)
        e.toLinearMap) hab
      simpa only [BalancedTensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id] using h1)
  have h2 := congrArg (BalancedTensorProduct.map (LinearMap.id : L →ₗ[Dᵐᵒᵖ] L)
    e.symm.toLinearMap) h
  rwa [BalancedTensorProduct.map_map, BalancedTensorProduct.map_map, LinearMap.id_comp,
    LinearEquiv.symm_comp, BalancedTensorProduct.map_id, BalancedTensorProduct.map_id] at h2

/-- Projective modules are good. -/
theorem isGood_of_projective [Module.Projective D N] : Φ.IsGood N := by
  intro L F T _ _ _ _ _ _ f g _ _ _ hf _ _
  obtain ⟨r, hr⟩ := Module.projective_def'.1 (inferInstance : Module.Projective D N)
  intro a b hab
  have h := congrArg (BalancedTensorProduct.map (LinearMap.id : F →ₗ[Dᵐᵒᵖ] F) r) hab
  rw [BalancedTensorProduct.map_map, BalancedTensorProduct.map_map] at h
  have h' : BalancedTensorProduct.map (LinearMap.id : L →ₗ[Dᵐᵒᵖ] L) r a =
      BalancedTensorProduct.map LinearMap.id r b := by
    refine BalancedTensorProduct.injective_map_of_free_right N hf ?_
    rw [BalancedTensorProduct.map_map, BalancedTensorProduct.map_map]
    simpa using h
  have := congrArg (BalancedTensorProduct.map (LinearMap.id : L →ₗ[Dᵐᵒᵖ] L)
    (Finsupp.linearCombination D id)) h'
  simpa [BalancedTensorProduct.map_map, hr, BalancedTensorProduct.map_id] using this

/-- **No higher Tor between a right module flat over the functions and a good module.** An exact
sequence of good modules ending in a surjection stays exact after tensoring. -/
theorem IsGood.exact_map (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module D (M i)]
    (hgood : ∀ i, Φ.IsGood (M i)) (d : ∀ i, M (i + 1) →ₗ[D] M i)
    (h0 : Function.Surjective (d 0)) (h : ∀ i, Function.Exact (d (i + 1)) (d i))
    {T : Type u} [AddCommGroup T] [Module Dᵐᵒᵖ T] (hT : Φ.IsFlatRight T) (i : ℕ) :
    Function.Exact (BalancedTensorProduct.map (LinearMap.id : T →ₗ[Dᵐᵒᵖ] T) (d (i + 1)))
      (BalancedTensorProduct.map LinearMap.id (d i)) := by
  have hrange : ∀ i, Φ.IsGood (LinearMap.range (d i)) ∧ Function.Injective
      (BalancedTensorProduct.map (LinearMap.id : T →ₗ[Dᵐᵒᵖ] T)
        (LinearMap.range (d i)).subtype) := by
    intro i
    induction i with
    | zero =>
      let e : LinearMap.range (d 0) ≃ₗ[D] M 0 :=
        LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 h0)
      refine ⟨(hgood 0).of_linearEquiv e, fun a b hab => ?_⟩
      have he : e.symm.toLinearMap ∘ₗ (LinearMap.range (d 0)).subtype = LinearMap.id :=
        LinearMap.ext fun x => e.symm_apply_apply x
      have h3 := congrArg (BalancedTensorProduct.map (LinearMap.id : T →ₗ[Dᵐᵒᵖ] T)
        e.symm.toLinearMap) hab
      rwa [BalancedTensorProduct.map_map, BalancedTensorProduct.map_map, he, LinearMap.id_comp,
        BalancedTensorProduct.map_id, BalancedTensorProduct.map_id] at h3
    | succ i ih =>
      have hex : Function.Exact (LinearMap.range (d (i + 1))).subtype (d i).rangeRestrict :=
        fun x => by
          rw [← Subtype.coe_inj (a := (d i).rangeRestrict x)]
          simpa using h i x
      exact ⟨ih.1.ker (hgood (i + 1)) (Submodule.injective_subtype _) hex
          (d i).surjective_rangeRestrict,
        ih.1.injective_map hT (Submodule.injective_subtype _) hex
          (d i).surjective_rangeRestrict⟩
  have hex : Function.Exact (d (i + 1)) (d i).rangeRestrict := fun x => by
    rw [← h i x, ← Subtype.coe_inj]
    rfl
  have h1 := (BalancedTensorProduct.exact_map_right (M := T) hex
    (d i).surjective_rangeRestrict).comp_injective _ (hrange i).2 (map_zero _)
  intro z
  refine Iff.trans ?_ (h1 z)
  rw [Function.comp_apply, BalancedTensorProduct.map_map]
  exact Iff.rfl

end Good

section InducedLeft

variable {Q N : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module D N]

/-- A left module over the operators is induced from `Q` along `j` if it is freely the sum of the
`∂^α j q`. -/
structure IsInducedLeft (Φ : DifferentialFrame R D n) (j : Q →+ N) : Prop where
  map_smul : ∀ (r : R) (q : Q), j (r • q) = Φ.coeff r • j q
  bijective : Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
    (DistribSMul.toAddMonoidHom N (Φ.opMonomial α)).comp j)

namespace IsInducedLeft

variable {j : Q →+ N} (hN : Φ.IsInducedLeft j) {T : Type u} [AddCommGroup T] [Module Dᵐᵒᵖ T]
  [Module R T] (hT : ∀ (r : R) (t : T), MulOpposite.op (Φ.coeff r) • t = r • t)

include hN in
/-- The elements `∂^α j q` generate. -/
theorem induction_on {motive : N → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mono : ∀ q α, motive (Φ.opMonomial α • j q)) (x : N) : motive x := by
  obtain ⟨c, rfl⟩ := hN.bijective.2 x
  induction c using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single α q => simpa using mono q α

/-- The pairing `(t, ∂^α q) ↦ t ∂^α ⊗ q`. -/
def pairing : T →+ N →+ T ⊗[R] Q :=
  AddMonoidHom.flip <| (Finsupp.liftAddHom fun α : Fin n →₀ ℕ => AddMonoidHom.mk'
    (fun q : Q => ((TensorProduct.mk R T Q).flip q).toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom T (MulOpposite.op (Φ.opMonomial α))))
    fun q q' => AddMonoidHom.ext fun t => by simp).comp
    (AddEquiv.ofBijective _ hN.bijective).symm.toAddMonoidHom

theorem pairing_mono (t : T) (q : Q) (α : Fin n →₀ ℕ) :
    hN.pairing t (Φ.opMonomial α • j q) = (MulOpposite.op (Φ.opMonomial α) • t) ⊗ₜ[R] q := by
  have h : (AddEquiv.ofBijective _ hN.bijective).symm (Φ.opMonomial α • j q) =
      Finsupp.single α q := by
    rw [AddEquiv.symm_apply_eq]
    simp
  simp [pairing, h]

include hT in
/-- The pairing carries an operator from a generator to the right module. -/
theorem pairing_gen (t : T) (P : D) (q : Q) :
    hN.pairing t (P • j q) = (MulOpposite.op P • t) ⊗ₜ[R] q := by
  obtain ⟨s, rfl⟩ := Φ.rightNormalForm_bijective.2 P
  induction s using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [rightNormalForm_monomial, mul_smul, ← hN.map_smul, hN.pairing_mono, MulOpposite.op_mul,
      mul_smul, hT]
    exact (smul_tmul c _ _).symm
  | add a b ha hb =>
    rw [map_add, add_smul, map_add, ha, hb, MulOpposite.op_add, add_smul, add_tmul]

include hT in
/-- The pairing is balanced. -/
theorem pairing_op_smul (t : T) (P : D) (x : N) :
    hN.pairing (MulOpposite.op P • t) x = hN.pairing t (P • x) := by
  induction x using hN.induction_on with
  | zero => simp
  | add a b ha hb => simp [smul_add, ha, hb]
  | mono q α => rw [← mul_smul P, hN.pairing_gen hT, hN.pairing_gen hT, ← mul_smul,
      MulOpposite.op_mul]

/-- **Tensoring with an induced left module** is tensoring with its generating module. -/
def tensorEquiv : BalancedTensorProduct D T N ≃+ T ⊗[R] Q :=
  AddMonoidHom.toAddEquiv
    (BalancedTensorProduct.lift hN.pairing (hN.pairing_op_smul hT))
    (liftAddHom ((BalancedTensorProduct.tmulHom D T N).compl₂ j) fun r t q => by
      show BalancedTensorProduct.tmulHom D T N (r • t) (j q) =
        BalancedTensorProduct.tmulHom D T N t (j (r • q))
      rw [hN.map_smul, ← hT, BalancedTensorProduct.tmulHom_balanced])
    (BalancedTensorProduct.addHom_ext fun t x => by
      induction x using hN.induction_on with
      | zero => simp
      | add a b ha hb => simp_all
      | mono q α =>
        rw [AddMonoidHom.comp_apply, BalancedTensorProduct.lift_tmulHom, hN.pairing_mono]
        exact BalancedTensorProduct.tmulHom_balanced t _ _)
    (AddMonoidHom.ext fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp_all
      | tmul t q =>
        have h := hN.pairing_gen hT t 1 q
        rw [MulOpposite.op_one, one_smul, one_smul] at h
        simpa using h)

end IsInducedLeft

/-- Induced left modules are good. -/
theorem IsInducedLeft.isGood {j : Q →+ N} (hN : Φ.IsInducedLeft j) : Φ.IsGood N := by
  intro L F T _ _ _ _ _ _ f g _ _ hT hf hfg hg
  let _ := Module.compHom L Φ.coeffOp
  let _ := Module.compHom F Φ.coeffOp
  let _ := Module.compHom T Φ.coeffOp
  have : Module.Flat R T := hT
  let f' : L →ₗ[R] F :=
    { toFun := f, map_add' := map_add f, map_smul' := fun r m => f.map_smul _ m }
  let g' : F →ₗ[R] T :=
    { toFun := g, map_add' := map_add g, map_smul' := fun r m => g.map_smul _ m }
  have hinj : Function.Injective (f'.rTensor Q) := by
    have h := LinearMap.lTensor_injective_of_exact_of_flat g' hg f' hf hfg Q
    rw [← LinearMap.comm_comp_lTensor_comp_comm_eq, LinearMap.coe_comp, LinearMap.coe_comp]
    exact ((TensorProduct.comm R Q F).injective.comp h).comp (TensorProduct.comm R L Q).injective
  have hFc : ∀ (r : R) (x : F), MulOpposite.op (Φ.coeff r) • x = r • x := fun _ _ => rfl
  have hLc : ∀ (r : R) (x : L), MulOpposite.op (Φ.coeff r) • x = r • x := fun _ _ => rfl
  have e : ∀ z, hN.tensorEquiv hFc (BalancedTensorProduct.map f LinearMap.id z) =
      f'.rTensor Q (hN.tensorEquiv hLc z) := by
    intro z
    induction z using BalancedTensorProduct.tmul_induction with
    | zero => simp
    | add a b ha hb => simp_all
    | tmul t x =>
      show hN.pairing (f t) x = f'.rTensor Q (hN.pairing t x)
      induction x using hN.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | mono q α =>
        rw [hN.pairing_mono, hN.pairing_mono, LinearMap.rTensor_tmul]
        exact congrArg (· ⊗ₜ[R] q) (f.map_smul _ t).symm
  intro a b hab
  refine (hN.tensorEquiv hLc).injective (hinj ?_)
  rw [← e, ← e, hab]

end InducedLeft

end DifferentialFrame
