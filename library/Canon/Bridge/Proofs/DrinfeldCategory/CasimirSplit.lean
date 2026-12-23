import Canon.Bridge.Proofs.DrinfeldCategory.FormUnique
import Canon.Bridge.Proofs.DrinfeldCategory.GroupMatch
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lie.Casimir
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.CasimirTensor

/-!
# The Casimir tensor of a reductive Lie algebra in terms of Serre's

The Casimir tensor of an invariant form on the Lie algebra of a reductive group is the image of
that of Serre's Lie algebra plus a tensor in the torus, which takes on two weights the value of
the part of the form that vanishes on the roots.

## Main definitions

* `Bridge.FormalRep.IsGroupMatch.torusTensor`: the tensor of a function of two basic weights.

## Main results

* `Bridge.FormalRep.IsGroupMatch.exists_casimir_split`
-/

noncomputable section

open LinearAlgebraicGroup

open scoped TensorProduct Matrix.Norms.L2Operator

namespace Bridge.FormalRep

open Canon.SerreAlgebra (genE genF genH)
open Canon.WeightRepresentation (formWeight centralForm)

attribute [local instance 100] LieRing.ofAssociativeRing

section Contract

variable {g : Type*} [AddCommGroup g] [Module ℂ g]

/-- The contraction of the second factor of a tensor with a form. -/
def contractSnd (κ : LinearMap.BilinForm ℂ g) : g ⊗[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] g :=
  TensorProduct.lift ((LinearMap.smulRightₗ).flip.compl₂ κ)

/-- The contraction of a simple tensor. -/
@[simp]
theorem contractSnd_tmul (κ : LinearMap.BilinForm ℂ g) (a b x : g) :
    contractSnd κ (a ⊗ₜ b) x = κ b x • a := by
  simp [contractSnd]

variable [FiniteDimensional ℂ g]

/-- The contraction with a non-degenerate form determines a tensor. -/
theorem contractSnd_injective {κ : LinearMap.BilinForm ℂ g} (hκ : Function.Bijective κ) :
    Function.Injective (contractSnd κ) := by
  let e : g ⊗[ℂ] g ≃ₗ[ℂ] (g →ₗ[ℂ] g) :=
    ((LinearEquiv.lTensor g (LinearEquiv.ofBijective κ hκ)).trans
      (TensorProduct.comm ℂ g (Module.Dual ℂ g))).trans (dualTensorHomEquiv ℂ g g)
  have he : contractSnd κ = e.toLinearMap := TensorProduct.ext' fun a b => LinearMap.ext fun x =>
    by simp [e]
  rw [he]
  exact e.injective

/-- The contraction of the Casimir tensor of a symmetric form is the identity. -/
theorem contractSnd_casimirTensor {κ : LinearMap.BilinForm ℂ g} (hκ : Function.Bijective κ)
    (hs : κ.IsSymm) : contractSnd κ (LieAlgebra.casimirTensor κ) = LinearMap.id := by
  rw [← LieAlgebra.comm_casimirTensor_of_isSymm κ hs, LieAlgebra.casimirTensor, dif_pos hκ]
  have key : ∀ c : Module.Dual ℂ g ⊗[ℂ] g, contractSnd κ (TensorProduct.comm ℂ g g
      (LinearMap.rTensor g (LinearEquiv.ofBijective κ hκ).symm.toLinearMap c)) =
      dualTensorHom ℂ g g c := fun c => by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul ξ y =>
      refine LinearMap.ext fun x => ?_
      have e : κ ((LinearEquiv.ofBijective κ hκ).symm ξ) = ξ :=
        (LinearEquiv.ofBijective κ hκ).apply_symm_apply ξ
      simp [e]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [key]
  exact (dualTensorHomEquiv ℂ g g).apply_symm_apply LinearMap.id

end Contract

/-- A biadditive function is determined by its values on basic weights. -/
theorem sum_repr_mul {ι : Type} [Fintype ι] {Y : Type} [AddCommGroup Y] (b : Module.Basis ι ℤ Y)
    {c : Y → Y → ℂ} (hl : ∀ μ μ' ν, c (μ + μ') ν = c μ ν + c μ' ν) (μ ν : Y) :
    ∑ l, (b.repr μ l : ℂ) * c (b l) ν = c μ ν := by
  have e := map_sum (AddMonoidHom.mk' (fun μ => c μ ν) fun μ μ' => hl μ μ' ν)
    (fun l => b.repr μ l • b l) Finset.univ
  rw [b.sum_repr] at e
  simp only [map_zsmul] at e
  simpa [zsmul_eq_mul] using e.symm

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [DecidableEq I]
  {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {R : Canon.RootDatum D Y} {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ}
  {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)} {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : IsGroupMatch G T κ R B φ Ψ)

namespace IsGroupMatch

include h

/-- The form restricted to the torus. -/
theorem dualForm_apply (x : lieSubalgebra G T) (ξ : Module.Dual ℂ (lieSubalgebra G T)) :
    (lieSubalgebra G T).dualForm κ ξ (κ.compl₁₂
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) x) = ξ x := by
  unfold LieSubalgebra.dualForm LinearMap.BilinForm.dualForm
  rw [dif_pos h.bijective_torus]
  set e := LinearEquiv.ofBijective (κ.compl₁₂
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)) h.bijective_torus
  have he : e (e.symm ξ) = ξ := e.apply_symm_apply ξ
  rw [LinearMap.compl₁₂_apply, show κ.compl₁₂
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) x = e x from rfl]
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun he x

/-- The form on the lattice is symmetric. -/
theorem form_symm (μ ν : Y) : B μ ν = B ν μ := by
  rw [h.form, h.form]
  unfold LieSubalgebra.dualForm LinearMap.BilinForm.dualForm
  rw [dif_pos h.bijective_torus]
  exact h.symm.eq _ _

variable {ι : Type} (b : Module.Basis ι ℤ Y)

/-- A basis of the lattice gives a basis of the linear forms. -/
theorem linearIndependent_basis : LinearIndependent ℂ fun l => φ (b l) := by
  have hinj : Function.Injective (φ.toIntLinearMap.liftBaseChange ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => h.form_injective ?_
    rw [map_zero]
    refine LinearMap.ext fun μ => ?_
    have key : ∀ w, B.liftBaseChange ℂ w μ =
        (lieSubalgebra G T).dualForm κ (φ.toIntLinearMap.liftBaseChange ℂ w) (φ μ) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c ν => simp [h.form]
      | add u w hu hw => simp [hu, hw]
    simp [key, hv]
  have := ((b.baseChange ℂ).linearIndependent).map' _ (LinearMap.ker_eq_bot.2 hinj)
  simpa [Function.comp_def] using this

/-- The basis of linear forms of a basis of the lattice. -/
def weightBasis : Module.Basis ι ℂ (Module.Dual ℂ (lieSubalgebra G T)) :=
  Module.Basis.mk (h.linearIndependent_basis b) (by
    rw [← h.span_range]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, rfl⟩
    have e := b.linearCombination_repr μ
    rw [← e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

/-- The vectors of the torus dual to a basis of the lattice. -/
def dualVector (l : ι) : lieSubalgebra G T :=
  (Module.evalEquiv ℂ (lieSubalgebra G T)).symm ((h.weightBasis b).coord l)

/-- A linear form has at a dual vector its coordinate. -/
theorem apply_dualVector (ξ : Module.Dual ℂ (lieSubalgebra G T)) (l : ι) :
    ξ (h.dualVector b l) = (h.weightBasis b).repr ξ l :=
  Module.apply_evalEquiv_symm_apply _ _ ξ _

/-- A weight has at a dual vector its coordinate. -/
theorem weight_dualVector (μ : Y) (l : ι) :
    φ μ (h.dualVector b l) = (b.repr μ l : ℂ) := by
  classical
  conv_lhs => rw [← b.linearCombination_repr μ]
  rw [h.apply_dualVector b, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  simp only [map_zsmul, Finsupp.smul_apply]
  rw [Finset.sum_eq_single l]
  · rw [show φ (b l) = h.weightBasis b l by rw [weightBasis, Module.Basis.mk_apply]]
    simp
  · intro m _ hm
    rw [show φ (b m) = h.weightBasis b m by rw [weightBasis, Module.Basis.mk_apply]]
    simp [hm.symm]
  · intro hl
    simp [Finsupp.notMem_support_iff.1 hl]

variable [Fintype ι]

/-- The tensor in the torus that takes given values on pairs of basic weights. -/
def torusTensor (c : Y → Y → ℂ) : lieAlgebra G ⊗[ℂ] lieAlgebra G :=
  ∑ l, ∑ m, c (b l) (b m) •
    ((h.dualVector b l : lieAlgebra G) ⊗ₜ[ℂ] (h.dualVector b m : lieAlgebra G))

variable [Fintype I] [Module.Free ℤ Y] (hD : D.IsFiniteType)

omit [Fintype ι] [Fintype I] [Module.Free ℤ Y] in
/-- An element of the torus killed by the roots is central and is orthogonal to the image of
Serre's algebra. -/
theorem form_eq_zero_of_roots (x : lieSubalgebra G T) (hx : ∀ i, φ (R.root i) x = 0)
    (a : D.lieAlgebra ℂ) : κ (Ψ a) (x : lieAlgebra G) = 0 := by
  have hc : ∀ a, ⁅(x : lieAlgebra G), Ψ a⁆ = 0 := by
    let C : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
      { LinearMap.ker (LieAlgebra.ad ℂ (lieAlgebra G) (x : lieAlgebra G) ∘ₗ Ψ.toLinearMap) with
        lie_mem' := fun {a b} (ha : ⁅(x : lieAlgebra G), Ψ a⁆ = 0)
          (hb : ⁅(x : lieAlgebra G), Ψ b⁆ = 0) => show ⁅(x : lieAlgebra G), Ψ ⁅a, b⁆⁆ = 0 by
            rw [LieHom.map_lie, leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero] }
    exact fun a => Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) C
      (fun i => show ⁅(x : lieAlgebra G), Ψ _⁆ = 0 by rw [h.lie_genE, hx, zero_smul])
      (fun i => show ⁅(x : lieAlgebra G), Ψ _⁆ = 0 by rw [h.lie_genF, hx, zero_smul, neg_zero]) a
  let K : Submodule ℂ (D.lieAlgebra ℂ) :=
    LinearMap.ker (κ.flip (x : lieAlgebra G) ∘ₗ Ψ.toLinearMap)
  have hbr : ∀ a b : D.lieAlgebra ℂ, ⁅a, b⁆ ∈ K := fun a b => by
    change κ (Ψ ⁅a, b⁆) (x : lieAlgebra G) = 0
    rw [LieHom.map_lie, h.invariant, ← lie_skew, hc, neg_zero, map_zero, neg_zero]
  have hs := Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)
  refine Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a)
    { K with lie_mem' := fun {a b} _ _ => hbr a b } (fun i => ?_) (fun i => ?_) a
  · have e := hbr (genH ℂ (Matrix.of D.a) i) (genE ℂ (Matrix.of D.a) i)
    rw [hs.lie_H_E, Matrix.of_apply, D.a_self, ← Int.cast_smul_eq_zsmul ℂ,
      Submodule.smul_mem_iff K (by norm_num : ((2 : ℤ) : ℂ) ≠ 0)] at e
    exact e
  · have e := hbr (genH ℂ (Matrix.of D.a) i) (genF ℂ (Matrix.of D.a) i)
    rw [hs.lie_H_F, Matrix.of_apply, D.a_self, Submodule.neg_mem_iff,
      ← Int.cast_smul_eq_zsmul ℂ,
      Submodule.smul_mem_iff K (by norm_num : ((2 : ℤ) : ℂ) ≠ 0)] at e
    exact e

omit [Fintype ι] [Fintype I] [Module.Free ℤ Y] in
/-- The pairing of a coroot with the torus is a multiple of the root. -/
theorem form_coroot (i : I) (x : lieSubalgebra G T) :
    κ (Ψ (genH ℂ (Matrix.of D.a) i)) (x : lieAlgebra G) =
      κ (Ψ (genE ℂ (Matrix.of D.a) i)) (Ψ (genF ℂ (Matrix.of D.a) i)) * φ (R.root i) x := by
  rw [← (Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_self i,
    LieHom.map_lie, h.invariant, ← lie_skew (Ψ _), h.lie_genE, map_neg, map_smul,
    smul_eq_mul, neg_neg, h.symm.eq (Ψ _) (Ψ _)]
  ring

omit [Fintype ι] [Fintype I] [Module.Free ℤ Y] in
/-- The form on the pairs `(e i, f i)` is that fixed by the form on the lattice. -/
theorem form_genE_genF (i : I) :
    κ (Ψ (genE ℂ (Matrix.of D.a) i)) (Ψ (genF ℂ (Matrix.of D.a) i)) = formWeight R B i := by
  have e : κ.compl₁₂ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      ⟨_, h.genH_mem i⟩ = κ (Ψ (genE ℂ (Matrix.of D.a) i)) (Ψ (genF ℂ (Matrix.of D.a) i)) •
        φ (R.root i) := LinearMap.ext fun x => by
    simpa using h.form_coroot i x
  have e2 := h.dualForm_apply ⟨_, h.genH_mem i⟩ (φ (R.root i))
  rw [e, map_smul, smul_eq_mul, ← h.form, h.apply_genH, R.coroot_root, D.a_self] at e2
  rw [formWeight, eq_div_iff (Canon.WeightRepresentation.form_root_ne_zero B h.form_injective
    h.form_reflection i)]
  exact_mod_cast e2

include hD in
/-- **The splitting of the Casimir tensor.** -/
theorem exists_casimir_split {s : ℂ} (hs0 : s ≠ 0) :
    ∃ t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ,
      (∀ (V W : Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ))
        (Ω : Module.End (PowerSeries ℂ) (V.space ⊗[PowerSeries ℂ] W.space)),
          Canon.WeightRepresentation.IsCasimirTensorAction (s • B) V W Ω →
            Ω = Canon.WeightRepresentation.pairAction V W t +
              Canon.WeightRepresentation.pairWeightScalar V W
                fun μ ν => PowerSeries.C (centralForm R hD (s • B) μ ν)) ∧
      s • LieAlgebra.casimirTensor κ = TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap t +
        h.torusTensor b (centralForm R hD (s • B)) := by
  classical
  have hsB : ∀ μ ν, (s • B) μ ν = (s • B) ν μ := fun μ ν => by simp [h.form_symm μ ν]
  have hinj : Function.Injective ((s • B).liftBaseChange ℂ) := by
    have : (s • B).liftBaseChange ℂ = s • B.liftBaseChange ℂ :=
      TensorProduct.AlgebraTensorModule.ext fun c μ => LinearMap.ext fun ν => by
        simp
    rw [this]
    intro u v e
    exact h.form_injective (smul_right_injective _ hs0 e)
  have hi : ∀ i μ ν, (s • B) (R.reflection i μ) (R.reflection i ν) = (s • B) μ ν :=
    fun i μ ν => by simp [h.form_reflection i μ ν]
  obtain ⟨B', t, hsymm, hinv, hw, htc, -, -, hΩ⟩ :=
    Canon.WeightRepresentation.exists_casimirTensor_pairAction hD hsB hinj hi
  refine ⟨t, hΩ, contractSnd_injective h.bijective ?_⟩
  rw [map_smul, contractSnd_casimirTensor h.bijective h.symm]
  set C := centralForm R hD (s • B)
  have hCl : ∀ μ μ' ν, C (μ + μ') ν = C μ ν + C μ' ν :=
    Canon.WeightRepresentation.centralForm_add hD (s • B)
  have hCs : ∀ μ ν, C μ ν = C ν μ :=
    Canon.WeightRepresentation.centralForm_symm hD hsB hinj hi
  -- the form pulled back along `Ψ`
  have hκΨ : ∀ a a', κ (Ψ a) (Ψ a') = s * B' a a' := fun a a' => by
    have e : κ.compl₁₂ Ψ.toLinearMap Ψ.toLinearMap = s • B' := by
      refine form_ext_gen hD (fun x y => h.symm.eq _ _) (fun x y z => ?_)
        (fun x y => by simp [hsymm x y]) (fun x y z => by simp [hinv]) fun i => ?_
      · simp only [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieHom.map_lie]
        rw [← lie_skew (Ψ x) (Ψ y), map_neg, LinearMap.neg_apply, h.invariant, neg_neg]
      · change κ (Ψ _) (Ψ _) = s * B' _ _
        rw [h.form_genE_genF i, hw, formWeight, formWeight]
        simp
        field_simp
    exact LinearMap.congr_fun₂ e a a'
  have hmap : ∀ (u : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) y,
      contractSnd κ (TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap u) (Ψ y) =
        s • Ψ (TensorProduct.rid ℂ _ (LinearMap.lTensor _ (B'.flip y) u)) := fun u y => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp [hκΨ, smul_smul]
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', smul_add]
  have hmap0 : ∀ (u : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) (x : lieSubalgebra G T),
      (∀ i, φ (R.root i) x = 0) →
        contractSnd κ (TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap u) (x : lieAlgebra G) = 0 :=
    fun u x hx => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a a' => simp [h.form_eq_zero_of_roots x hx a']
      | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', add_zero]
  -- the part in the torus
  set Z : ι → lieSubalgebra G T := fun l => ∑ m, C (b l) (b m) • h.dualVector b m with hZ
  have hZ0 : ∀ l i, φ (R.root i) (Z l) = 0 := fun l i => by
    simp only [hZ, map_sum, map_smul, smul_eq_mul, h.weight_dualVector b]
    rw [Finset.sum_congr rfl fun m _ => show C (b l) (b m) * (b.repr (R.root i) m : ℂ) =
      (b.repr (R.root i) m : ℂ) * C (b m) (b l) by rw [hCs, mul_comm],
      sum_repr_mul b (fun μ μ' ν => hCl μ μ' ν)]
    exact Canon.WeightRepresentation.centralForm_root hD hi i _
  have htorus : ∀ A, contractSnd κ (h.torusTensor b C) A =
      ∑ l, κ (Z l : lieAlgebra G) A • (h.dualVector b l : lieAlgebra G) := fun A => by
    simp only [torusTensor, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      contractSnd_tmul, smul_smul, ← Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp [hZ, map_sum, LinearMap.sum_apply]
  have hT : ∀ x : lieSubalgebra G T, (∀ i, φ (R.root i) x = 0) →
      ∑ l, κ (Z l : lieAlgebra G) (x : lieAlgebra G) • h.dualVector b l = s • x := fun x hx => by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => ?_)
    suffices he : ξ (∑ l, κ (Z l : lieAlgebra G) (x : lieAlgebra G) • h.dualVector b l) =
        ξ (s • x) by rw [map_sub, he, sub_self]
    have hξ : ξ ∈ Submodule.span ℂ (Set.range φ) := h.span_range ▸ Submodule.mem_top
    induction hξ using Submodule.span_induction with
    | zero => simp
    | add ξ ξ' _ _ e e' => simp only [LinearMap.add_apply, e, e']
    | smul r ξ _ e => simp only [LinearMap.smul_apply, e]
    | mem ξ hξ =>
      obtain ⟨μ, rfl⟩ := hξ
      set ξx := κ.compl₁₂ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) x with hξx
      have hexp : ξx = ∑ m, κ (h.dualVector b m : lieAlgebra G) (x : lieAlgebra G) • φ (b m) := by
        conv_lhs => rw [← (h.weightBasis b).sum_repr ξx]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← h.apply_dualVector b, weightBasis, Module.Basis.mk_apply]
        congr 1
        exact h.symm.eq _ _
      have h1 : ∑ m, κ (h.dualVector b m : lieAlgebra G) (x : lieAlgebra G) * B μ (b m) =
          φ μ x := by
        rw [← h.dualForm_apply x (φ μ), ← hξx, hexp, map_sum]
        simp [h.form]
      have h2 : ∀ j, ∑ m, κ (h.dualVector b m : lieAlgebra G) (x : lieAlgebra G) *
          (R.coroot j (b m) : ℂ) = 0 := fun j => by
        have e := LinearMap.congr_fun hexp ⟨_, h.genH_mem j⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h.apply_genH] at e
        rw [← e, hξx]
        exact (h.symm.eq _ _).trans (h.form_eq_zero_of_roots x hx _)
      have h3 : ∀ l, κ (Z l : lieAlgebra G) (x : lieAlgebra G) =
          ∑ m, C (b l) (b m) * κ (h.dualVector b m : lieAlgebra G) (x : lieAlgebra G) := fun l => by
        simp [hZ, map_sum, LinearMap.sum_apply]
      simp only [map_sum, map_smul, smul_eq_mul, h.weight_dualVector b, h3, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ m, ∑ l, C (b l) (b m) * κ (h.dualVector b m : lieAlgebra G) (x : lieAlgebra G) *
            (b.repr μ l : ℂ) =
          ∑ m, κ (h.dualVector b m : lieAlgebra G) (x : lieAlgebra G) * C μ (b m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← sum_repr_mul b hCl μ (b m), Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
        _ = s * φ μ x := by
            have eC : ∀ ν, C μ ν = s * B μ ν - ∑ j,
                Canon.WeightRepresentation.rootCoefficient R hD μ j / formWeight R (s • B) j *
                  (R.coroot j ν : ℂ) := fun ν => by
              simp only [C, centralForm, LinearMap.smul_apply, smul_eq_mul]
              congr 1
              exact Finset.sum_congr rfl fun j _ => by ring
            simp only [eC, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm _ s]
            rw [← Finset.mul_sum, h1, Finset.sum_comm]
            simp only [mul_left_comm _ (_ / _), ← Finset.mul_sum, h2, mul_zero,
              Finset.sum_const_zero, sub_zero]
  -- the two parts together
  refine LinearMap.ext fun A => ?_
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_add, LinearMap.add_apply]
  obtain ⟨a, x, rfl⟩ := h.exists_add A
  obtain ⟨c, hc⟩ := Canon.SerreAlgebra.exists_vecMul_cartan (K := ℂ) hD fun i => φ (R.root i) x
  set x' := x - ∑ j, c j • (⟨_, h.genH_mem j⟩ : lieSubalgebra G T) with hx'
  have hx0 : ∀ i, φ (R.root i) x' = 0 := fun i => by
    simp only [hx', map_sub, map_sum, map_smul, h.apply_genH, R.coroot_root, smul_eq_mul, hc,
      sub_self]
  have hsplit : Ψ a + (x : lieAlgebra G) =
      Ψ (a + ∑ j, c j • genH ℂ (Matrix.of D.a) j) + (x' : lieAlgebra G) := by
    simp [hx', map_sum]
  rw [hsplit, map_add (contractSnd κ _), map_add (contractSnd κ _), hmap, htc, hmap0 _ _ hx0,
    htorus, htorus, smul_add]
  have hZΨ : ∀ l y, κ (Z l : lieAlgebra G) (Ψ y) = 0 := fun l y =>
    (h.symm.eq _ _).trans (h.form_eq_zero_of_roots (Z l) (hZ0 l) y)
  simp only [hZΨ, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  rw [show s • (x' : lieAlgebra G) = ((s • x' : lieSubalgebra G T) : lieAlgebra G) from rfl,
    ← hT x' hx0]
  simp

end IsGroupMatch

end Bridge.FormalRep

end
