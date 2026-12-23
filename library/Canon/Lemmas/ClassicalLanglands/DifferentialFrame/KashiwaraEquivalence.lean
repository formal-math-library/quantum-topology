/-
The functors of Kashiwara's equivalence for a slice of a differential frame.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Kashiwara
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SupportTorsion
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The functors of Kashiwara's equivalence

For a slice of a frame, taking the common kernel of the functions cutting it out is fully faithful
on the modules killed by powers of these functions, keeps simplicity, and is essentially
surjective: a module `N` over the operators of the slice is the kernel of
`S.Pushforward N = D ⊗[R] N / (P ∂ᵢ ⊗ u - P ⊗ ∂ᵢ u)`, the `i` running over the derivations along
the slice.

## Main results

* `DifferentialFrame.Slice.homEquiv`: maps of supported modules are those of the kernels.
* `DifferentialFrame.Slice.isSimpleModule_iff`
* `DifferentialFrame.Slice.unitEquiv`: the kernel of the pushforward of `N` is `N`.
* `DifferentialFrame.Slice.exists_isTorsion_kernel_equiv`: essential surjectivity.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u v u' v' w w'

namespace DifferentialFrame

section Generators

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {M : Type w} [AddCommGroup M] [Module D M] {M' : Type w'} [AddCommGroup M'] [Module D M']

/-- An additive map commuting with functions and the operators of the frame commutes with `D`. -/
theorem map_smul_of_generators (f : M →+ M') (hc : ∀ a m, f (Φ.coeff a • m) = Φ.coeff a • f m)
    (ho : ∀ i m, f (Φ.op i • m) = Φ.op i • f m) (P : D) (m : M) : f (P • m) = P • f m :=
  Φ.smul_mem_of_forall (N := ((AddMonoidHom.id M).prod f).range)
    (fun a x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨Φ.coeff a • y, Prod.ext rfl (hc a y)⟩)
    (fun i x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨Φ.op i • y, Prod.ext rfl (ho i y)⟩)
    P (m := (m, f m)) ⟨m, rfl⟩ |>.elim fun y hy => by
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hy
      exact h

end Generators

namespace Slice

section Hom

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {R₀ : Type u'} {D₀ : Type v'}
  [CommRing R₀] [Ring D₀] {r s : ℕ} {Φ : DifferentialFrame R D (r + s)}
  {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)
  {M : Type w} [AddCommGroup M] [Module D M] {M' : Type w'} [AddCommGroup M'] [Module D M']

/-- A map of modules on the kernels. -/
def restrictHom (f : M →ₗ[D] M') : S.kernel M →ₗ[D₀] S.kernel M' :=
  let g : S.kernel M →+ S.kernel M' := AddMonoidHom.mk'
    (fun u => ⟨f u, fun j => by rw [← map_smul, u.2 j, map_zero]⟩)
    fun a b => Subtype.ext (map_add f (a : M) b)
  { g with
    map_smul' := Φ₀.map_smul_of_generators g
      (fun a u => by
        obtain ⟨a, rfl⟩ := S.proj_surjective a
        refine Subtype.ext ?_
        show f ((Φ₀.coeff (S.proj a) • u : S.kernel M) : M) = _
        rw [coe_coeff_smul, coe_coeff_smul, map_smul]
        rfl)
      fun i u => Subtype.ext <| by
        show f ((Φ₀.op i • u : S.kernel M) : M) = _
        rw [coe_op_smul, coe_op_smul, map_smul]
        rfl }

@[simp]
theorem coe_restrictHom (f : M →ₗ[D] M') (u : S.kernel M) :
    ((S.restrictHom f u : S.kernel M') : M') = f u :=
  rfl

variable [Module ℚ M] {S} (h : S.IsTorsion M)

/-- The additive extension of a map of kernels. -/
def extendAddHom (g : S.kernel M →ₗ[D₀] S.kernel M') : M →+ M' :=
  (S.sum M').comp ((Finsupp.mapRange.addMonoidHom g.toAddMonoidHom).comp
    (S.components h).toAddMonoidHom)

theorem extendAddHom_normalOp_smul (g : S.kernel M →ₗ[D₀] S.kernel M') (a : Fin s →₀ ℕ)
    (u : S.kernel M) :
    extendAddHom h g (S.normalOp a • (u : M)) = S.normalOp a • ((g u : S.kernel M') : M') := by
  simp [extendAddHom, components_normalOp_smul]

theorem extendAddHom_op_natAdd (g : S.kernel M →ₗ[D₀] S.kernel M') (j : Fin s) (m : M) :
    extendAddHom h g (Φ.op (Fin.natAdd r j) • m) =
      Φ.op (Fin.natAdd r j) • extendAddHom h g m := by
  obtain ⟨v, rfl⟩ := (S.components h).symm.surjective m
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single a u =>
    show extendAddHom h g (_ • S.sum M (Finsupp.single a u)) = _ • extendAddHom h g (S.sum M _)
    rw [sum_single, ← mul_smul, ← normalOp_single_add, extendAddHom_normalOp_smul,
      extendAddHom_normalOp_smul, normalOp_single_add, mul_smul]

theorem extendAddHom_op (g : S.kernel M →ₗ[D₀] S.kernel M') (i : Fin (r + s)) (m : M) :
    extendAddHom h g (Φ.op i • m) = Φ.op i • extendAddHom h g m := by
  induction i using Fin.addCases with
  | right j => exact extendAddHom_op_natAdd h g j m
  | left i =>
    obtain ⟨v, rfl⟩ := (S.components h).symm.surjective m
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | single a u =>
      show extendAddHom h g (_ • S.sum M (Finsupp.single a u)) = _ • extendAddHom h g (S.sum M _)
      rw [sum_single, ← mul_smul, op_castAdd_mul_normalOp, mul_smul, ← coe_op_smul,
        extendAddHom_normalOp_smul, extendAddHom_normalOp_smul, map_smul, coe_op_smul,
        ← mul_smul, ← mul_smul, op_castAdd_mul_normalOp]

theorem extendAddHom_coeff (g : S.kernel M →ₗ[D₀] S.kernel M') (f : R) (m : M) :
    extendAddHom h g (Φ.coeff f • m) = Φ.coeff f • extendAddHom h g m := by
  have key : ∀ (d : ℕ) (a : Fin s →₀ ℕ), a.degree = d → ∀ (f : R) (u : S.kernel M),
      extendAddHom h g (Φ.coeff f • S.normalOp a • (u : M)) =
        Φ.coeff f • S.normalOp a • ((g u : S.kernel M') : M') := by
    intro d
    induction d with
    | zero =>
      intro a ha f u
      rw [(Finsupp.degree_eq_zero_iff a).1 ha, normalOp_zero, one_smul, one_smul,
        ← coe_coeff_smul S f u, ← one_smul D ((Φ₀.coeff (S.proj f) • u : S.kernel M) : M),
        ← normalOp_zero S, extendAddHom_normalOp_smul, map_smul, normalOp_zero, one_smul,
        coe_coeff_smul]
    | succ d ih =>
      intro a ha f u
      obtain ⟨β, j, rfl⟩ := exists_eq_add_single (α := a) (by rintro rfl; simp at ha)
      rw [map_add, Finsupp.degree_single] at ha
      have hfj : Φ.coeff f * Φ.op (Fin.natAdd r j) = Φ.op (Fin.natAdd r j) * Φ.coeff f -
          Φ.coeff (Φ.der (Fin.natAdd r j) f) := by
        rw [Φ.op_coeff, add_sub_cancel_right]
      rw [normalOp_single_add, mul_smul, ← mul_smul (Φ.coeff f), hfj, sub_smul, mul_smul, map_sub,
        extendAddHom_op_natAdd, ih β (by omega), ih β (by omega), ← mul_smul, ← sub_smul, ← hfj,
        ← mul_smul (Φ.coeff f), ← mul_smul, mul_assoc]
  obtain ⟨v, rfl⟩ := (S.components h).symm.surjective m
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single a u =>
    show extendAddHom h g (_ • S.sum M (Finsupp.single a u)) = _ • extendAddHom h g (S.sum M _)
    rw [sum_single, key _ a rfl, extendAddHom_normalOp_smul]

/-- The extension of a map of kernels. -/
def extendHom (g : S.kernel M →ₗ[D₀] S.kernel M') : M →ₗ[D] M' where
  __ := extendAddHom h g
  map_smul' := Φ.map_smul_of_generators _ (extendAddHom_coeff h g) (extendAddHom_op h g)

/-- **Full faithfulness**: maps out of a supported module are the maps of the kernels. -/
def homEquiv : (M →ₗ[D] M') ≃ (S.kernel M →ₗ[D₀] S.kernel M') where
  toFun := S.restrictHom
  invFun := extendHom h
  left_inv f := LinearMap.ext fun m => by
    obtain ⟨v, rfl⟩ := (S.components h).symm.surjective m
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single a u =>
      show extendAddHom h (S.restrictHom f) (S.sum M (Finsupp.single a u)) =
        f (S.sum M (Finsupp.single a u))
      rw [sum_single, extendAddHom_normalOp_smul, coe_restrictHom, map_smul]
  right_inv g := LinearMap.ext fun u => Subtype.ext <| by
    show extendAddHom h g (u : M) = _
    have := extendAddHom_normalOp_smul h g 0 u
    rwa [normalOp_zero, one_smul, one_smul] at this

variable [Algebra ℚ R]

include h in
/-- A supported module is simple exactly when its kernel is. -/
theorem isSimpleModule_iff : IsSimpleModule D M ↔ IsSimpleModule D₀ (S.kernel M) := by
  rw [_root_.isSimpleModule_iff, _root_.isSimpleModule_iff]
  exact (submoduleOrderIso h).isSimpleOrder_iff

end Hom

section Pushforward

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)
  (N : Type u) [AddCommGroup N] [Module D₀ N]

variable [Module R N]

/-- The relations `∂ᵢ ⊗ u = 1 ⊗ ∂ᵢ u` along the slice. -/
def relations (_S : Φ.Slice Φ₀) : Submodule D (Φ.Induced (N)) :=
  Submodule.span D (Set.range fun x : Fin r × N =>
    Φ.toRight (Φ.op (Fin.castAdd s x.1)) ⊗ₜ[R] x.2 - Φ.toRight 1 ⊗ₜ[R] (Φ₀.op x.1 • x.2))

/-- The pushforward of a module along a slice. -/
abbrev Pushforward : Type u := Φ.Induced (N) ⧸ S.relations N

variable {N}

/-- The canonical map to the pushforward. -/
def unit : N →+ S.Pushforward N :=
  (S.relations N).mkQ.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun u : N => Φ.toRight 1 ⊗ₜ[R] u) fun u v => tmul_add _ u v)

theorem mk_tmul (P : D) (u : N) :
    Submodule.Quotient.mk (p := S.relations N) (Φ.toRight P ⊗ₜ[R] u) = P • S.unit u := by
  show _ = P • Submodule.Quotient.mk (Φ.toRight 1 ⊗ₜ[R] u)
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
  congr 2
  exact (mul_one P).symm

variable (hR : ∀ (f : R) (u : N), f • u = Φ₀.coeff (S.proj f) • u)

include hR in
theorem coeff_smul_unit (f : R) (u : N) :
    Φ.coeff f • S.unit u = S.unit (Φ₀.coeff (S.proj f) • u) := by
  rw [← mk_tmul S (Φ.coeff f) u]
  rw [← hR f u]
  show _ = Submodule.Quotient.mk (Φ.toRight 1 ⊗ₜ[R] (f • u))
  rw [← TensorProduct.smul_tmul, Φ.smul_toRight, one_mul]

theorem op_smul_unit (i : Fin r) (u : N) :
    Φ.op (Fin.castAdd s i) • S.unit u = S.unit (Φ₀.op i • u) := by
  rw [← mk_tmul S (Φ.op (Fin.castAdd s i)) u]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(i, u), rfl⟩)

include hR in
theorem unit_mem_kernel (u : N) : S.unit u ∈ S.kernel (S.Pushforward N) := fun j => by
  have h0 : S.proj (S.coord j) = 0 := by
    rw [← RingHom.mem_ker, S.ker_proj]
    exact Ideal.subset_span ⟨j, rfl⟩
  rw [S.coeff_smul_unit hR, h0, map_zero, zero_smul, map_zero]

theorem span_range_unit : Submodule.span D (Set.range (S.unit (N := N))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero]; exact zero_mem _
  | tmul P u =>
    obtain ⟨P, rfl⟩ := Φ.toRight.surjective P
    rw [mk_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  | add a b ha hb => rw [Submodule.Quotient.mk_add]; exact add_mem (ha trivial) (hb trivial)

/-- A module generated by elements killed by powers of the functions cutting out the slice is
killed by them. -/
theorem isTorsion_of_span_eq_top {M : Type w} [AddCommGroup M] [Module D M] {T : Set M}
    (hT : Submodule.span D T = ⊤) (hpow : ∀ t ∈ T, ∀ j, ∃ p : ℕ, Φ.coeff (S.coord j ^ p) • t = 0) :
    S.IsTorsion M :=
  fun m j => Φ.exists_pow_smul_eq_zero_of_span hT (S.coord j) (fun t ht => hpow t ht j) m

include hR in
theorem isTorsion_pushforward : S.IsTorsion (S.Pushforward N) :=
  S.isTorsion_of_span_eq_top S.span_range_unit fun _ ⟨u, hu⟩ j =>
    ⟨1, by rw [pow_one, ← hu]; exact S.unit_mem_kernel hR u j⟩

/-- The exponent along the slice of a monomial. -/
def tangentExponent (_S : Φ.Slice Φ₀) (α : Fin (r + s) →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => α (Fin.castAdd s i)

variable (N) in
/-- A left inverse to `unit` on `D ⊗ N`. -/
def retraction : Φ.Induced N →+ N :=
  letI := Classical.propDecidable
  (Finsupp.liftAddHom fun α => if (∀ j, α (Fin.natAdd r j) = 0) then
      DistribSMul.toAddMonoidHom N (Φ₀.opMonomial (S.tangentExponent α)) else 0).comp
    (AddMonoidHom.mk' (TensorProduct.equivFinsuppOfBasisLeft Φ.rightBasis) (map_add _))

include hR in
open scoped Classical in
theorem retraction_opMonomial_tmul (α : Fin (r + s) →₀ ℕ) (f : R) (u : N) :
    S.retraction N (Φ.toRight (Φ.opMonomial α * Φ.coeff f) ⊗ₜ[R] u) =
      if (∀ j, α (Fin.natAdd r j) = 0) then
        Φ₀.opMonomial (S.tangentExponent α) • Φ₀.coeff (S.proj f) • (u : N) else 0 := by
  rw [← hR f u, ← Φ.smul_toRight, ← Φ.rightBasis_apply]
  simp only [retraction, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
  simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapRange_single]
  rw [Finsupp.liftAddHom_apply_single]
  split_ifs
  · rfl
  · rfl

theorem tangentExponent_add (α : Fin (r + s) →₀ ℕ) (i : Fin r) :
    S.tangentExponent (α + Finsupp.single (Fin.castAdd s i) 1) =
      Finsupp.single i 1 + S.tangentExponent α := by
  classical
  ext l
  simp [tangentExponent, Finsupp.single_apply, add_comm]

include hR in
theorem retraction_smul_relation (P : D) (i : Fin r) (u : N) :
    S.retraction N (P • (Φ.toRight (Φ.op (Fin.castAdd s i)) ⊗ₜ[R] u -
      Φ.toRight 1 ⊗ₜ[R] (Φ₀.op i • u))) = 0 := by
  classical
  obtain ⟨q, rfl⟩ := Φ.rightNormalForm_bijective.2 P
  induction q using MvPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_zero]
  | monomial α g =>
    have hmul : ∀ Q : D, Φ.rightNormalForm (monomial α g) • Φ.toRight Q =
        Φ.toRight (Φ.opMonomial α * Φ.coeff g * Q) := fun Q => by
      rw [rightNormalForm_monomial]; rfl
    have hcomm : Φ.opMonomial α * Φ.coeff g * Φ.op (Fin.castAdd s i) =
        Φ.opMonomial (α + Finsupp.single (Fin.castAdd s i) 1) * Φ.coeff g -
          Φ.opMonomial α * Φ.coeff (Φ.der (Fin.castAdd s i) g) := by
      rw [opMonomial_add, opMonomial_single, mul_assoc _ (Φ.op _) _, Φ.op_coeff, mul_add,
        add_sub_cancel_right, mul_assoc]
    have hnat : ∀ j, (α + Finsupp.single (Fin.castAdd s i) 1 : Fin (r + s) →₀ ℕ)
        (Fin.natAdd r j) = α (Fin.natAdd r j) := fun j => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', hmul, hmul, mul_one, hcomm]
    rw [show Φ.toRight (Φ.opMonomial (α + Finsupp.single (Fin.castAdd s i) 1) * Φ.coeff g -
        Φ.opMonomial α * Φ.coeff (Φ.der (Fin.castAdd s i) g)) =
      Φ.toRight (Φ.opMonomial (α + Finsupp.single (Fin.castAdd s i) 1) * Φ.coeff g) -
        Φ.toRight (Φ.opMonomial α * Φ.coeff (Φ.der (Fin.castAdd s i) g)) from rfl,
      TensorProduct.sub_tmul, map_sub, map_sub, S.retraction_opMonomial_tmul hR, S.retraction_opMonomial_tmul hR,
      S.retraction_opMonomial_tmul hR]
    simp only [hnat]
    split_ifs
    · rw [tangentExponent_add, S.proj_der, add_comm (Finsupp.single i 1), opMonomial_add,
        opMonomial_single, mul_smul, ← smul_sub, ← smul_sub, ← mul_smul (Φ₀.op i), Φ₀.op_coeff,
        add_smul, mul_smul, add_sub_cancel_right, sub_self, smul_zero]
    · simp

include hR in
theorem retraction_eq_zero_of_mem {x : Φ.Induced (N)} (hx : x ∈ S.relations N) :
    ∀ P : D, S.retraction N (P • x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, u⟩, rfl⟩ := hx
    exact fun P => S.retraction_smul_relation hR P i u
  | zero => exact fun P => by rw [smul_zero, map_zero]
  | add x y _ _ hx hy => exact fun P => by rw [smul_add, map_add, hx P, hy P, add_zero]
  | smul Q x _ hx => exact fun P => by rw [← mul_smul]; exact hx _

include hR in
theorem retraction_tmul_one (u : N) : S.retraction N (Φ.toRight 1 ⊗ₜ[R] u) = u := by
  classical
  have h := S.retraction_opMonomial_tmul hR 0 1 u
  rw [opMonomial_zero, map_one, mul_one, if_pos fun j : Fin s => Finsupp.zero_apply] at h
  rw [h, show S.tangentExponent (0 : Fin (r + s) →₀ ℕ) = 0 by ext l; rfl, opMonomial_zero,
    map_one, map_one, one_smul, one_smul]

include hR in
theorem unit_injective : Function.Injective (S.unit (N := N)) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h := S.retraction_eq_zero_of_mem hR ((Submodule.Quotient.mk_eq_zero _).1 hu) 1
  rw [one_smul] at h
  exact (S.retraction_tmul_one hR u).symm.trans h

/-- The canonical map into the kernel of the pushforward. -/
def unitHom : N →ₗ[D₀] S.kernel (S.Pushforward N) :=
  let g : N →+ S.kernel (S.Pushforward N) := S.unit.codRestrict _ (S.unit_mem_kernel hR)
  { g with
    map_smul' := Φ₀.map_smul_of_generators g
      (fun a u => by
        obtain ⟨a, rfl⟩ := S.proj_surjective a
        refine Subtype.ext ?_
        rw [coe_coeff_smul]
        exact (S.coeff_smul_unit hR a u).symm)
      fun i u => Subtype.ext <| by
        rw [coe_op_smul]
        exact (S.op_smul_unit i u).symm }

theorem unitHom_surjective [Algebra ℚ R] [Module ℚ (S.Pushforward N)] :
    Function.Surjective (S.unitHom hR) := by
  rw [← LinearMap.range_eq_top]
  have h := S.isTorsion_pushforward hR
  rw [← restrict_expand h (LinearMap.range (S.unitHom hR))]
  have htop : expand h (LinearMap.range (S.unitHom hR)) = ⊤ := by
    rw [eq_top_iff, ← S.span_range_unit, Submodule.span_le]
    rintro _ ⟨u, rfl⟩ a
    classical
    rw [show S.unit u = ((S.unitHom hR u : S.kernel (S.Pushforward N)) : S.Pushforward N) from rfl,
      components_coe, Finsupp.single_apply]
    split_ifs
    exacts [⟨u, rfl⟩, zero_mem _]
  rw [htop]
  exact Submodule.eq_top_iff'.2 fun u => trivial

/-- **Essential surjectivity**: the kernel of the pushforward is the module. -/
def unitEquiv [Algebra ℚ R] [Module ℚ (S.Pushforward N)] :
    N ≃ₗ[D₀] S.kernel (S.Pushforward N) :=
  LinearEquiv.ofBijective (S.unitHom hR)
    ⟨fun _ _ h => S.unit_injective hR (congrArg Subtype.val h), S.unitHom_surjective hR⟩

omit [Module R N] in
include S in
variable (N) in
/-- Every module over the operators of the slice is the kernel of a supported module. -/
theorem exists_isTorsion_kernel_equiv [Algebra ℚ R] :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module D M) (_ : Module ℚ M),
      S.IsTorsion M ∧ Nonempty (N ≃ₗ[D₀] S.kernel M) := by
  let _ : Module R N := Module.compHom N (Φ₀.coeff.comp S.proj)
  have hR : ∀ (f : R) (u : N), f • u = Φ₀.coeff (S.proj f) • u := fun _ _ => rfl
  let _ : Module ℚ (S.Pushforward N) :=
    Module.compHom _ (Φ.coeff.comp (algebraMap ℚ R))
  exact ⟨S.Pushforward N, inferInstance, inferInstance, inferInstance,
    S.isTorsion_pushforward hR, ⟨S.unitEquiv hR⟩⟩

end Pushforward

end Slice

end DifferentialFrame
