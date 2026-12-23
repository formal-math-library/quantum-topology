import Canon.Algebra.MonoidAlgebra.GroupRing
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulKashiwara
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Kashiwara's unit on a balanced tensor product

Let a rational vector space `P` carry commuting right actions of a ring `A` and operators of the
Weyl algebra, let every element be killed by powers of the coordinates, and let the common kernel
of the coordinates be free of rank one over `A` on `e`. Then for every left `A`-module `N` the
coordinates on `P ⊗_A N` map the common kernel of those before onto itself and `n ↦ e ⊗ n`
identifies `N` with their common kernel.

## Main results

* `WeylAction.rTensor`: the operators on the tensor product.
* `WeylAction.injective_tmul`, `WeylAction.exists_tmul_eq`: the unit is bijective.
* `WeylAction.exists_rTensor_X_eq`: surjectivity on common kernels.
* `WeylAction.injective_mapRight`: `P` is flat from the right.
-/

noncomputable section

open MulOpposite TensorProduct

universe u v w

namespace BalancedTensorProduct

variable {A : Type u} [Ring A] {P : Type v} [AddCommGroup P] [Module Aᵐᵒᵖ P] {N : Type w}
  [AddCommGroup N] [Module A N]

theorem tmul_smul (p : P) (a : A) (n : N) : tmul A (op a • p) n = tmul A p (a • n) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(p, a, n), rfl⟩)

variable (N) in
/-- The additive map on the tensor product given by an `A`-linear map of the left factor. -/
def mapLeft : Module.End Aᵐᵒᵖ P →+* AddMonoid.End (BalancedTensorProduct A P N) where
  toFun φ := lift ((tmulHom A P N).comp φ.toAddMonoidHom) fun p a n => by
    change tmul A (φ (op a • p)) n = tmul A (φ p) (a • n)
    rw [map_smul, tmul_smul]
  map_one' := addHom_ext fun _ _ => rfl
  map_mul' _ _ := addHom_ext fun _ _ => rfl
  map_zero' := addHom_ext fun _ n => DFunLike.congr_fun ((tmulHom A P N).map_zero) n
  map_add' φ ψ := addHom_ext fun p n =>
    DFunLike.congr_fun ((tmulHom A P N).map_add (φ p) (ψ p)) n

@[simp]
theorem mapLeft_tmul (φ : Module.End Aᵐᵒᵖ P) (p : P) (n : N) :
    mapLeft N φ (tmul A p n) = tmul A (φ p) n :=
  rfl

variable [Module ℚ P]

variable (A P) in
/-- The right action is by linear maps over the rationals. -/
def ratSMul : ℚ →+* Module.End Aᵐᵒᵖ P where
  toFun c :=
    { toFun := fun p => c • p
      map_add' := smul_add c
      map_smul' := fun a p => (map_rat_smul (DistribSMul.toAddMonoidHom P a) c p).symm }
  map_one' := LinearMap.ext fun p => one_smul ℚ p
  map_mul' c c' := LinearMap.ext fun p => mul_smul c c' p
  map_zero' := LinearMap.ext fun p => zero_smul ℚ p
  map_add' c c' := LinearMap.ext fun p => add_smul c c' p

/-- A balanced tensor product with a rational vector space is one. -/
instance : Module ℚ (BalancedTensorProduct A P N) :=
  Module.compHom _ ((mapLeft N).comp (ratSMul A P))

end BalancedTensorProduct

namespace WeylAction

open BalancedTensorProduct (tmul tmulHom mapLeft)

variable {s : ℕ} {A : Type u} [Ring A] {P : Type v} [AddCommGroup P] [Module ℚ P]
  [Module Aᵐᵒᵖ P] (W : WeylAction ℚ s P) (N : Type w) [AddCommGroup N] [Module A N]
  (hX : ∀ i (a : Aᵐᵒᵖ) p, W.X i (a • p) = a • W.X i p)
  (hD : ∀ i (a : Aᵐᵒᵖ) p, W.D i (a • p) = a • W.D i p)

/-- An operator commuting with the right action, on the tensor product. -/
abbrev tensorEnd (φ : Module.End ℚ P) (h : ∀ (a : Aᵐᵒᵖ) p, φ (a • p) = a • φ p) :
    Module.End ℚ (BalancedTensorProduct A P N) :=
  (mapLeft N { toFun := φ, map_add' := φ.map_add, map_smul' := h }).toRatLinearMap

theorem tensorEnd_comm {φ ψ : Module.End ℚ P} (h h') (hc : Commute φ ψ) :
    Commute (tensorEnd (A := A) N φ h) (tensorEnd N ψ h') :=
  LinearMap.toAddMonoidHom_injective <| BalancedTensorProduct.addHom_ext fun p n =>
    congrArg (fun q => tmul A q n) (LinearMap.congr_fun hc p)

/-- The operators acting on the tensor product through the left factor. -/
def rTensor : WeylAction ℚ s (BalancedTensorProduct A P N) where
  X i := tensorEnd N (W.X i) (hX i)
  D i := tensorEnd N (W.D i) (hD i)
  commute_X i j := tensorEnd_comm N _ _ (W.commute_X i j)
  commute_D i j := tensorEnd_comm N _ _ (W.commute_D i j)
  commutator i j := LinearMap.toAddMonoidHom_injective <|
    BalancedTensorProduct.addHom_ext fun p n => by
      change tmul A (W.D i (W.X j p)) n - tmul A (W.X j (W.D i p)) n =
        (if i = j then (1 : Module.End ℚ (BalancedTensorProduct A P N)) else 0) (tmul A p n)
      refine Eq.trans ?_ ((congrArg (fun q => tmul A q n)
        (LinearMap.congr_fun (W.commutator i j) p)).trans ?_)
      · exact (DFunLike.congr_fun ((tmulHom A P N).map_sub _ _) n).symm
      · split
        · rfl
        · exact DFunLike.congr_fun ((tmulHom A P N).map_zero) n

theorem rTensor_X_tmul (i : Fin s) (p : P) (n : N) :
    (W.rTensor N hX hD).X i (tmul A p n) = tmul A (W.X i p) n :=
  rfl

theorem isTorsionX_rTensor (h : W.IsTorsionX) : (W.rTensor N hX hD).IsTorsionX := by
  intro z i
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul p n =>
    obtain ⟨m, hm⟩ := h p i
    have key : ∀ (m : ℕ) (p : P),
        ((W.rTensor N hX hD).X i ^ m) (tmul A p n) = tmul A ((W.X i ^ m) p) n := by
      intro m
      induction m with
      | zero => exact fun p => rfl
      | succ m ih =>
        intro p
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, rTensor_X_tmul, ih]
    exact ⟨m, (key m p).trans ((congrArg (tmul A · n) hm).trans
      (DFunLike.congr_fun ((tmulHom A P N).map_zero) n))⟩
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    refine ⟨p + q, ?_⟩
    rw [map_add, map_add]
    have h₁ : ((W.rTensor N hX hD).X i ^ (p + q)) (Submodule.mkQ _ a) = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply, hp, map_zero]
    have h₂ : ((W.rTensor N hX hD).X i ^ (p + q)) (Submodule.mkQ _ b) = 0 := by
      rw [pow_add, Module.End.mul_apply, hq, map_zero]
    rw [h₁, h₂, add_zero]

/-- **Surjectivity on common kernels** in the tensor product. -/
theorem exists_rTensor_X_eq (h : W.IsTorsionX) (t : Set (Fin s)) {i : Fin s} (hi : i ∉ t)
    {z : BalancedTensorProduct A P N} (hz : ∀ l ∈ t, (W.rTensor N hX hD).X l z = 0) :
    ∃ y, (∀ l ∈ t, (W.rTensor N hX hD).X l y = 0) ∧ (W.rTensor N hX hD).X i y = z :=
  (W.isTorsionX_rTensor N hX hD h).exists_X_apply_eq t hi hz

variable (h : W.IsTorsionX) {e : P} (he : ∀ i, W.X i e = 0)
  (hgen : ∀ p : P, (∀ i, W.X i p = 0) → ∃ a : A, MulOpposite.op a • e = p)
  (hfree : ∀ a : A, MulOpposite.op a • e = 0 → a = 0)

include hD in
theorem dPoly_smul (g : MvPolynomial (Fin s) ℚ) (a : Aᵐᵒᵖ) :
    ∀ p : P, W.dPoly g (a • p) = a • W.dPoly g p := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    intro p
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    exact (map_rat_smul (DistribSMul.toAddMonoidHom P a) c p).symm
  | add p q hp hq => intro x; simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]
  | mul_X p j hp =>
    intro x
    rw [map_mul, dPoly_X, Module.End.mul_apply, Module.End.mul_apply, hD, hp]

theorem rTensor_dPoly_tmul (g : MvPolynomial (Fin s) ℚ) (n : N) :
    ∀ p : P, (W.rTensor N hX hD).dPoly g (tmul A p n) = tmul A (W.dPoly g p) n := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    intro p
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    rfl
  | add p q hp hq =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
    exact (DFunLike.congr_fun ((tmulHom A P N).map_add _ _) n).symm
  | mul_X p j hp =>
    intro x
    rw [map_mul, map_mul, dPoly_X, dPoly_X, Module.End.mul_apply, Module.End.mul_apply]
    exact hp (W.D j x)

include hX hD h he hgen hfree in
/-- The coefficient of `e`: a retraction of `a ↦ e a`, linear over `A`. -/
theorem exists_retraction :
    ∃ π : P →+ A, π e = 1 ∧ ∀ (a : A) p, π (MulOpposite.op a • p) = π p * a := by
  classical
  let E := h.derivationEquiv
  have hker : ∀ u : W.kernelX, ∃! a : A, MulOpposite.op a • e = (u : P) := fun u => by
    obtain ⟨a, ha⟩ := hgen u (W.mem_kernelX.1 u.2)
    refine ⟨a, ha, fun b hb => sub_eq_zero.1 (hfree _ ?_)⟩
    rw [MulOpposite.op_sub, sub_smul, ha, hb, sub_self]
  choose c hc huniq using hker
  let π₀ : W.kernelX →+ A := AddMonoidHom.mk' c fun u v => (huniq _ _ (by
    show MulOpposite.op (c u + c v) • e = ((u + v : W.kernelX) : P)
    rw [MulOpposite.op_add, add_smul, hc, hc]; rfl)).symm
  let π : P →+ A := π₀.comp
    ((Finsupp.applyAddHom (0 : Fin s →₀ ℕ)).comp E.symm.toAddEquiv.toAddMonoidHom)
  refine ⟨π, ?_, fun a p => ?_⟩
  · let u : W.kernelX := ⟨e, W.mem_kernelX.2 he⟩
    have hu : E (Finsupp.single 0 u) = e := by
      rw [IsTorsionX.derivationEquiv_apply, derivationMap_single]
      simp [u]
    change c (E.symm e 0) = 1
    rw [show E.symm e = Finsupp.single 0 u from E.injective (by rw [E.apply_symm_apply, hu]),
      Finsupp.single_eq_same]
    exact (huniq u 1 (show MulOpposite.op (1 : A) • e = e by rw [MulOpposite.op_one, one_smul])).symm
  · obtain ⟨v, rfl⟩ := E.surjective p
    let act : W.kernelX →+ W.kernelX := AddMonoidHom.mk' (fun u => ⟨MulOpposite.op a • (u : P),
      W.mem_kernelX.2 fun i => by rw [hX, W.mem_kernelX.1 u.2, smul_zero]⟩)
      fun u v => Subtype.ext (smul_add (MulOpposite.op a) (u : P) v)
    have hv : MulOpposite.op a • E v = E (v.mapRange act act.map_zero) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw =>
        rw [Finsupp.mapRange_add act.map_add, map_add, map_add, smul_add, hv, hw]
      | single b u =>
        rw [Finsupp.mapRange_single, IsTorsionX.derivationEquiv_apply,
          IsTorsionX.derivationEquiv_apply, derivationMap_single, derivationMap_single]
        exact (dPoly_smul W hD _ _ _).symm
    change c (E.symm (MulOpposite.op a • E v) 0) = c (E.symm (E v) 0) * a
    rw [hv, E.symm_apply_apply, E.symm_apply_apply, Finsupp.mapRange_apply]
    refine (huniq _ _ ?_).symm
    show MulOpposite.op (c (v 0) * a) • e = MulOpposite.op a • ((v 0 : W.kernelX) : P)
    rw [MulOpposite.op_mul, mul_smul, hc]

include hX hD h he hgen hfree in
/-- **Kashiwara's unit is injective.** -/
theorem injective_tmul : Function.Injective fun n : N => tmul A e n := by
  obtain ⟨π, hπ, hπa⟩ := W.exists_retraction hX hD h he hgen hfree
  let r : BalancedTensorProduct A P N →+ N := BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun p => DistribSMul.toAddMonoidHom N (π p)) fun p q =>
      AddMonoidHom.ext fun n => by
        change π (p + q) • n = π p • n + π q • n
        rw [map_add, add_smul])
    fun p a n => by
      change π (MulOpposite.op a • p) • n = π p • a • n
      rw [hπa, mul_smul]
  have hr : ∀ n : N, r (tmul A e n) = n := fun n =>
    (show r (tmul A e n) = π e • n from rfl).trans (by rw [hπ, one_smul])
  exact fun n n' hn => (hr n).symm.trans ((congrArg r hn).trans (hr n'))

/-- The elementary tensors with `e`, in the common kernel of the coordinates. -/
def kernelTmul : N →+ (W.rTensor N hX hD).kernelX :=
  ((tmulHom A P N) e).codRestrict _ fun n => (W.rTensor N hX hD).mem_kernelX.2 fun i => by
    change (W.rTensor N hX hD).X i (tmul A e n) = 0
    rw [rTensor_X_tmul, he]
    exact DFunLike.congr_fun ((tmulHom A P N).map_zero) n

/-- `v ↦ ∑ g(∂) e ⊗ v_g`. -/
def tensorExpansion : ((Fin s →₀ ℕ) →₀ N) →+ BalancedTensorProduct A P N :=
  (W.rTensor N hX hD).derivationMap.toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (W.kernelTmul N hX hD he))

theorem tensorExpansion_single (b : Fin s →₀ ℕ) (n : N) :
    W.tensorExpansion N hX hD he (Finsupp.single b n) =
      tmul A (W.dPoly (MvPolynomial.monomial b 1) e) n := by
  change (W.rTensor N hX hD).derivationMap
    (Finsupp.mapRange _ (map_zero (W.kernelTmul N hX hD he)) (Finsupp.single b n)) = _
  rw [Finsupp.mapRange_single, derivationMap_single]
  exact rTensor_dPoly_tmul W N hX hD _ n e

include h hgen in
theorem tensorExpansion_surjective : Function.Surjective (W.tensorExpansion N hX hD he) := by
  suffices key : ∀ (p : P) (n : N), tmul A p n ∈ (W.tensorExpansion N hX hD he).range by
    intro z
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
    refine AddMonoidHom.mem_range.1 ?_
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul p n => exact key p n
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  intro p n
  obtain ⟨v, rfl⟩ := h.derivationMap_surjective p
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, map_zero]; exact
      (DFunLike.congr_fun ((tmulHom A P N).map_zero) n).symm⟩
  | add v w hv hw =>
    rw [map_add]
    obtain ⟨x, hx⟩ := hv
    obtain ⟨y, hy⟩ := hw
    exact ⟨x + y, by rw [map_add, hx, hy]; exact
      (DFunLike.congr_fun ((tmulHom A P N).map_add _ _) n).symm⟩
  | single b u =>
    obtain ⟨a, ha⟩ := hgen u (W.mem_kernelX.1 u.2)
    refine ⟨Finsupp.single b (a • n), ?_⟩
    rw [tensorExpansion_single, derivationMap_single, ← ha, dPoly_smul W hD,
      BalancedTensorProduct.tmul_smul]

include h hfree hgen in
theorem tensorExpansion_injective : Function.Injective (W.tensorExpansion N hX hD he) :=
  (W.rTensor N hX hD).derivationMap_injective.comp <| Finsupp.mapRange_injective _
    (map_zero _) fun _ _ hn => W.injective_tmul N hX hD h he hgen hfree (congrArg Subtype.val hn)

include h he hgen in
/-- **The common kernel of the coordinates consists of the elementary tensors with `e`.** -/
theorem exists_tmul_eq (z : BalancedTensorProduct A P N)
    (hz : ∀ i, (W.rTensor N hX hD).X i z = 0) : ∃ n : N, tmul A e n = z := by
  let WQ := W.rTensor N hX hD
  obtain ⟨v, hv⟩ := W.tensorExpansion_surjective N hX hD h he hgen z
  refine ⟨v 0, ?_⟩
  have h0 : Finsupp.mapRange.addMonoidHom (W.kernelTmul N hX hD he) v =
      Finsupp.single 0 ⟨z, WQ.mem_kernelX.2 hz⟩ :=
    WQ.derivationMap_injective <| hv.trans (by rw [derivationMap_single]; simp)
  have h0' := congrArg (fun f => ((f 0 : WQ.kernelX) : BalancedTensorProduct A P N)) h0
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
    Finsupp.single_eq_same] at h0'
  exact h0'

include hX hD h he hgen hfree in
/-- **Flatness**: tensoring with `P` keeps injections. -/
theorem injective_mapRight {N' : Type*} [AddCommGroup N'] [Module A N'] (g : N →+ N')
    (hg : Function.Injective g) (G : BalancedTensorProduct A P N →+ BalancedTensorProduct A P N')
    (hG : ∀ p n, G (tmul A p n) = tmul A p (g n)) : Function.Injective G := by
  have key : G.comp (W.tensorExpansion N hX hD he) =
      (W.tensorExpansion N' hX hD he).comp (Finsupp.mapRange.addMonoidHom g) :=
    Finsupp.addHom_ext fun b n => by
      simp only [AddMonoidHom.comp_apply, Finsupp.mapRange.addMonoidHom_apply,
        Finsupp.mapRange_single, tensorExpansion_single, hG]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨v, rfl⟩ := W.tensorExpansion_surjective N hX hD h he hgen z
  have hv := W.tensorExpansion_injective N' hX hD h he hgen hfree
    (((DFunLike.congr_fun key v).symm.trans hz).trans (map_zero _).symm)
  rw [show v = 0 from Finsupp.mapRange_injective g (map_zero g) hg
    (hv.trans Finsupp.mapRange_zero.symm), map_zero]

end WeylAction

end
