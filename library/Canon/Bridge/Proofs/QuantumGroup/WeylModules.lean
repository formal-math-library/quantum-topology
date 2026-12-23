/-
Weyl modules at a value of the parameter in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Lemmas.Tilting.Ribbon.WeylUniversal
import Canon.Lemmas.Tilting.WeylIntegrable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Simple
import Canon.Other.Proofs.QuantumGroup.WeylModule

/-!
# Weyl modules in the two parts of the library

At the indeterminate the annihilator of the generator of the simple module of a dominant highest
weight is the left ideal that defines the highest weight module of the other part of the library, as that
module is simple.  Hence the Weyl modules at a value of the parameter correspond, the highest
weight vectors to each other.

## Main results

* `Tilting.smul_genericVector_eq_zero_iff`: the two annihilators agree.
* `Tilting.exists_weylModuleOtherEquiv`: the isomorphism of Weyl modules.
-/

noncomputable section

open TensorProduct

namespace Tilting

open QuantumGroup
open Canon (LusztigSpecialisation lusztigForm)
open Canon.LusztigSpecialisation (ofForm weylVector)

variable {I : Type} (C : CartanDatum I)

/-- An element of the generic quantum group kills the generator of the simple module of highest
weight `n` exactly when its image lies in the left ideal of the highest weight module of the
other part of the library. -/
theorem smul_genericVector_eq_zero_iff (n : I → ℕ)
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    u • WeylModule.genericVector C (fun i => (n i : ℤ)) = 0 ↔
      Uq.genericEquiv C u ∈ Canon.QuantumGroup.highestWeightIdeal C.toOther n := by
  set v := WeylModule.genericVector C (fun i => (n i : ℤ)) with hv
  let J : Ideal (Canon.GenericQuantumGroup C.toOther) :=
    { carrier := {y | (Uq.genericEquiv C).symm y • v = 0}
      add_mem' := fun {a b} (ha : _ = 0) (hb : _ = 0) =>
        show (Uq.genericEquiv C).symm (a + b) • v = 0 by
          rw [map_add, add_smul, ha, hb, add_zero]
      zero_mem' := show (Uq.genericEquiv C).symm 0 • v = 0 by rw [map_zero, zero_smul]
      smul_mem' := fun a b (hb : _ = 0) =>
        show (Uq.genericEquiv C).symm (a * b) • v = 0 by rw [map_mul, mul_smul, hb, smul_zero] }
  have hle : Canon.QuantumGroup.highestWeightIdeal C.toOther n ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · change (Uq.genericEquiv C).symm (Canon.QuantumGroup.E i) • v = 0
      rw [← Uq.genericEquiv_E, AlgEquiv.symm_apply_apply]
      exact WeylModule.E_smul_genericVector C _ i
    · change (Uq.genericEquiv C).symm (Canon.QuantumGroup.K (Finsupp.single i 1) -
        algebraMap (RatFunc ℚ) _
          (((Canon.qVar ^ C.d i) ^ (n i : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) • v = 0
      rw [map_sub, ← Uq.genericEquiv_K, AlgEquiv.symm_apply_apply, AlgEquiv.commutes, sub_smul,
        algebraMap_smul, hv, WeylModule.K_smul_genericVector, sub_eq_zero,
        show C.weight (fun i => (n i : ℤ)) (Finsupp.single i 1) = (C.d i : ℤ) * n i from
          WeylModule.weight_root C _ i, zpow_mul, zpow_natCast]
      rfl
    · change (Uq.genericEquiv C).symm (Canon.QuantumGroup.F i ^ (n i + 1)) • v = 0
      rw [map_pow, ← Uq.genericEquiv_F, AlgEquiv.symm_apply_apply, hv]
      exact F_pow_smul_simpleVac (q := genericParameter ℚ) (R := RootDatum.rootLattice C)
        (wt := C.weight fun i => (n i : ℤ)) (i := i) (n := n i) (WeylModule.weight_root C _ i)
  have hJ : J ≠ ⊤ := fun h => by
    have h1 : (Uq.genericEquiv C).symm 1 • v = 0 :=
      (h.symm ▸ Submodule.mem_top : (1 : Canon.GenericQuantumGroup C.toOther) ∈ J)
    rw [map_one, one_smul] at h1
    exact simpleVac_ne_zero _ _ _ h1
  have hmax : IsCoatom (Canon.QuantumGroup.highestWeightIdeal C.toOther n) :=
    isSimpleModule_iff_isCoatom.1
      (Canon.QuantumGroup.isSimpleModule_highestWeightModule C.toOther n)
  have heq : J = Canon.QuantumGroup.highestWeightIdeal C.toOther n :=
    (hmax.le_iff.1 hle).resolve_left hJ
  rw [← heq]
  change _ ↔ (Uq.genericEquiv C).symm (Uq.genericEquiv C u) • v = 0
  rw [AlgEquiv.symm_apply_apply]

variable (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ) (n : I → ℕ)

/-- The element of the other part of the library's form that an element of the integral form gives. -/
private abbrev toForm (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    lusztigForm C.toOther :=
  Uq.lusztigFormOtherEquiv C ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩

/-- The generator of the Weyl module is killed by the generators of the ideal of the other
part of the library. -/
private theorem symm_ofForm_smul_highestWeightVector_eq_zero (y : lusztigForm C.toOther)
    (hy : (y : Canon.GenericQuantumGroup C.toOther) ∈
      Canon.QuantumGroup.highestWeightIdeal C.toOther n) :
    (RestrictedUq.otherEquiv C k ζ).symm (ofForm C.toOther ζ y) •
      WeylModule.highestWeightVector C k ζ (fun i => (n i : ℤ)) = 0 := by
  obtain ⟨s, hs, hmem⟩ := Uq.exists_smul_mem_lusztigForm (A₀ := laurentSubalgebra ℤ ℚ)
    (A₁ := genericLaurent ℚ) (Algebra.algebraMapSubmonoid (laurentSubalgebra ℤ ℚ)
      (nonZeroDivisors ℤ)) (exists_mul_mem_range_laurentSubalgebra ℤ ℚ)
    ((Uq.lusztigFormOtherEquiv C).symm y).2
  obtain ⟨m, hm, rfl⟩ := hs
  rw [eq_intCast] at hmem
  have hval : Uq.genericEquiv C ((m : laurentSubalgebra ℤ ℚ) •
        ((Uq.lusztigFormOtherEquiv C).symm y).1) =
          m • (y : Canon.GenericQuantumGroup C.toOther) := by
    rw [Int.cast_smul_eq_zsmul, map_zsmul]
    exact congrArg (m • ·) ((Uq.genericEquiv C).apply_symm_apply _)
  have hform : toForm C ⟨_, hmem⟩ = m • y := Subtype.ext hval
  have h0 : RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ ⟨_, hmem⟩ •
      WeylModule.highestWeightVector C k ζ (fun i => (n i : ℤ)) = 0 := by
    rw [WeylModule.smul_eq_action, WeylModule.action_ofLusztigForm_highestWeightVector]
    have hzero : (⟨_, hmem⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) •
        WeylModule.latticeVector C (fun i => (n i : ℤ)) = 0 := by
      refine Subtype.ext ((smul_genericVector_eq_zero_iff C n _).2 ?_)
      exact (congrArg (· ∈ Canon.QuantumGroup.highestWeightIdeal C.toOther n) hval).mpr
        (zsmul_mem hy m)
    let _ := specializationAlgebra k ζ
    exact (congrArg (fun l => (1 : k) ⊗ₜ[laurentSubalgebra ℤ ℚ] l) hzero).trans
      (TensorProduct.tmul_zero _ _)
  have he : (RestrictedUq.otherEquiv C k ζ).symm (ofForm C.toOther ζ (toForm C ⟨_, hmem⟩)) =
      RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ ⟨_, hmem⟩ := by
    rw [AlgEquiv.symm_apply_eq, RestrictedUq.otherEquiv_ofLusztigForm]
  rw [← he, hform, map_zsmul, map_zsmul, smul_assoc, ← Int.cast_smul_eq_zsmul k] at h0
  exact (smul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hm))

omit [Algebra ℚ k] in
/-- The action of the integral form on the generator of the Weyl module of the other part of the library,
factored through the lattice of this one. -/
private theorem toForm_smul_weylVector_eq {x y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (h : x • WeylModule.latticeVector C (fun i => (n i : ℤ)) =
      y • WeylModule.latticeVector C (fun i => (n i : ℤ))) :
    ofForm C.toOther ζ (toForm C x) • weylVector C.toOther ζ n =
      ofForm C.toOther ζ (toForm C y) • weylVector C.toOther ζ n := by
  have hz : ((x - y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
        WeylModule.genericVector C (fun i => (n i : ℤ)) = 0 := by
    rw [AddSubgroupClass.coe_sub, sub_smul, sub_eq_zero]
    exact congrArg Subtype.val h
  rw [← sub_eq_zero, ← sub_smul, ← map_sub]
  refine Canon.LusztigSpecialisation.ofForm_smul_weylVector_eq_zero ?_
  change Uq.genericEquiv C x.1 - Uq.genericEquiv C y.1 ∈ _
  rw [← map_sub]
  exact (smul_genericVector_eq_zero_iff C n _).1 hz

/-- Scalars of `ℤ[q, q⁻¹]` go to their values at `ζ`. -/
private theorem ofForm_toForm_smul (a : laurentSubalgebra ℤ ℚ)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    ofForm C.toOther ζ (toForm C (a • u)) =
      RestrictedUq.specializationHom k ζ a • ofForm C.toOther ζ (toForm C u) := by
  rw [← RestrictedUq.otherEquiv_ofLusztigForm, ← RestrictedUq.otherEquiv_ofLusztigForm,
    RestrictedUq.ofLusztigForm_smul, map_smul]

/-- Weyl modules at a value of the parameter: a linear bijection that carries the generator to
the generator and the action to the action. -/
theorem exists_weylModuleOtherEquiv :
    ∃ e : WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
        LusztigSpecialisation.WeylModule C.toOther ζ n,
      e (WeylModule.highestWeightVector C k ζ fun i => (n i : ℤ)) = weylVector C.toOther ζ n ∧
      ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w := by
  let _ := specializationAlgebra k ζ
  let _ : Module (laurentSubalgebra ℤ ℚ) (LusztigSpecialisation.WeylModule C.toOther ζ n) :=
    Module.compHom _ (RestrictedUq.specializationHom k ζ)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) k
      (LusztigSpecialisation.WeylModule C.toOther ζ n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  set x : I → ℤ := fun i => (n i : ℤ)
  have hsurj : ∀ l : WeylModule.IntegralForm C x, ∃ u : Uq.lusztigForm ℤ ℚ
      (RootDatum.rootLattice C), u • WeylModule.latticeVector C x = l := fun l =>
    Submodule.mem_span_singleton.1 ((WeylModule.span_genericVector C x).ge (Submodule.mem_top))
  choose sec hsec using hsurj
  let ψ₀ : WeylModule.IntegralForm C x →ₗ[laurentSubalgebra ℤ ℚ]
      LusztigSpecialisation.WeylModule C.toOther ζ n :=
    { toFun := fun l => ofForm C.toOther ζ (toForm C (sec l)) • weylVector C.toOther ζ n
      map_add' := fun l l' => by
        rw [← add_smul, ← map_add]
        refine (toForm_smul_weylVector_eq C k ζ n (y := sec l + sec l')
          (by rw [hsec, add_smul, hsec, hsec])).trans ?_
        exact congrArg (fun z => ofForm C.toOther ζ z • weylVector C.toOther ζ n)
          (Subtype.ext (map_add (Uq.genericEquiv C) _ _))
      map_smul' := fun a l => by
        refine (toForm_smul_weylVector_eq C k ζ n (y := a • sec l)
          (by rw [hsec, smul_assoc, hsec])).trans ?_
        rw [ofForm_toForm_smul, smul_assoc]
        rfl }
  let ψ : WeylModule C k ζ x →ₗ[k] LusztigSpecialisation.WeylModule C.toOther ζ n :=
    (LinearMap.liftBaseChange k ψ₀ :
      k ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x →ₗ[k] _)
  have hgen : ψ (WeylModule.highestWeightVector C k ζ x) = weylVector C.toOther ζ n := by
    refine (LinearMap.liftBaseChange_tmul k ψ₀ 1 (WeylModule.latticeVector C x)).trans ?_
    rw [one_smul]
    refine (toForm_smul_weylVector_eq C k ζ n (y := 1) (by rw [hsec, one_smul])).trans ?_
    rw [show toForm C 1 = 1 from Subtype.ext (map_one (Uq.genericEquiv C)), map_one, one_smul]
  have hψ : ∀ z, ψ (z • WeylModule.highestWeightVector C k ζ x) =
      RestrictedUq.otherEquiv C k ζ z • weylVector C.toOther ζ n := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      change ψ ((0 : RestrictedUq (RootDatum.rootLattice C) k ζ) • _) =
        RestrictedUq.otherEquiv C k ζ 0 • _
      rw [zero_smul, map_zero, map_zero, zero_smul]
    | tmul b u =>
      have e : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u : RestrictedUq (RootDatum.rootLattice C) k ζ) =
          b • RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ u := by
        change b ⊗ₜ[laurentSubalgebra ℤ ℚ] u = b • ((1 : k) ⊗ₜ[laurentSubalgebra ℤ ℚ] u)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, smul_assoc, map_smul ψ, map_smul (RestrictedUq.otherEquiv C k ζ), smul_assoc,
        RestrictedUq.otherEquiv_ofLusztigForm, WeylModule.smul_eq_action,
        WeylModule.action_ofLusztigForm_highestWeightVector]
      refine congrArg (b • ·) ?_
      refine (LinearMap.liftBaseChange_tmul k ψ₀ 1 (u • WeylModule.latticeVector C x)).trans ?_
      rw [one_smul]
      exact toForm_smul_weylVector_eq C k ζ n (hsec _)
    | add a b ha hb =>
      exact (congrArg ψ (add_smul (R := RestrictedUq (RootDatum.rootLattice C) k ζ) a b
        (WeylModule.highestWeightVector C k ζ x))).trans ((map_add ψ _ _).trans
          ((congrArg₂ (· + ·) ha hb).trans ((add_smul _ _ _).symm.trans
            (congrArg (· • weylVector C.toOther ζ n)
              (map_add (RestrictedUq.otherEquiv C k ζ) a b).symm))))
  have hrep : ∀ w, ∃ z : RestrictedUq (RootDatum.rootLattice C) k ζ,
      z • WeylModule.highestWeightVector C k ζ x = w := fun w =>
    Submodule.mem_span_singleton.1
      ((WeylModule.span_highestWeightVector C k ζ x).ge Submodule.mem_top)
  have hsmul : ∀ u w, ψ (u • w) = RestrictedUq.otherEquiv C k ζ u • ψ w := fun u w => by
    obtain ⟨z, rfl⟩ := hrep w
    rw [← mul_smul, hψ, hψ, map_mul, mul_smul]
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun w hw => ?_
    obtain ⟨z, rfl⟩ := hrep w
    rw [hψ, ← Canon.LusztigSpecialisation.WeylModule.mk_eq_smul] at hw
    have hmem := (Submodule.Quotient.mk_eq_zero _).1 hw
    have key : ∀ y ∈ Canon.LusztigSpecialisation.weylIdeal C.toOther ζ n,
        (RestrictedUq.otherEquiv C k ζ).symm y • WeylModule.highestWeightVector C k ζ x = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨y, hy, rfl⟩ := hy
        exact symm_ofForm_smul_highestWeightVector_eq_zero C k ζ n y hy
      | zero => rw [map_zero, zero_smul]
      | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
      | smul a b _ hb =>
        rw [WeylModule.smul_eq_action] at hb ⊢
        rw [smul_eq_mul, map_mul, map_mul, Module.End.mul_apply, hb, map_zero]
    have h := key _ hmem
    rwa [AlgEquiv.symm_apply_apply] at h
  have hsur : Function.Surjective ψ := fun w => by
    obtain ⟨y, rfl⟩ := Canon.LusztigSpecialisation.WeylModule.mk_surjective w
    refine ⟨(RestrictedUq.otherEquiv C k ζ).symm y • WeylModule.highestWeightVector C k ζ x, ?_⟩
    rw [hψ, AlgEquiv.apply_symm_apply, Canon.LusztigSpecialisation.WeylModule.mk_eq_smul]
  exact ⟨LinearEquiv.ofBijective ψ ⟨hinj, hsur⟩, hgen, hsmul⟩

end Tilting
