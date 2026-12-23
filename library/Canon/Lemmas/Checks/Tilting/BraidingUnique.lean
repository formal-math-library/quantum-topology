/-
The braiding of the R-matrix is the only triangular homomorphism of modules.
-/
import Canon.Lemmas.Checks.Tilting.BraidElements
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RibbonExistence

/-!
# The braiding of the R-matrix is characterised by its triangular form

Let `C` be a Cartan datum of finite type, `k` any field and `s` a unit of `k`, roots of unity
included.  For finite-dimensional modules `U`, `V` of type 1 of the restricted quantum group at
`q = s ^ D` the braiding `U ⊗ V → V ⊗ U` is the only homomorphism of modules that sends `u ⊗ v`,
for `u` of weight `a` and `v` of weight `b`, to `q ^ (a, b) v ⊗ u` up to tensors `v' ⊗ u'` with `u'`
of a weight above `a`.

If `c` and `c'` are two such homomorphisms, `n = c⁻¹ c' - 1` is an endomorphism of `U ⊗ V` that
raises the weights of the first factor.  So the homomorphism `U* ⊗ U → V ⊗ V*` that belongs to `n`
is zero but on vectors whose weight is the negative of a non-zero sum of simple roots.  Its image
is a finite-dimensional module without dominant weights, and therefore zero.

## Main results

* `Checks.BraidingUnique.eq_braiding`: the braiding is the only such homomorphism.
* `Checks.BraidingUnique.eq_iff_of_isRibbonStructure`: isomorphisms `X ⊗ Y ≅ Y ⊗ X` of tilting
  modules are the braiding in their ribbon structure exactly when they have this form.
-/

universe v u

namespace Checks.BraidingUnique

open QuantumGroup TensorProduct FurtherTheory.TiltingRibbon
open QuantumGroup.RestrictedUq hiding tensorRep

section NoDominantWeight

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {k : Type*} [Field k]
  {ζ : kˣ} {Z X : Type*} [AddCommGroup Z] [Module k Z] [AddCommGroup X] [Module k X]
  [Module.Finite k X]
  {τ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Z}
  {ξ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X}

include hC in
/-- A combination of simple roots with coefficients `≥ 0` that pairs nonpositively with every simple
coroot is zero. -/
theorem eq_zero_of_toWeight_nonpos {β : I → ℤ} (hβ : 0 ≤ β) (h : ∀ i, C.toWeight β i ≤ 0) :
    β = 0 := by
  by_contra hne
  refine absurd (hC _ hne) (not_lt.2 ?_)
  rw [CartanDatum.rootNorm, CartanDatum.form]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hβ i)
    (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i))

include hC in
/-- A homomorphism to a finite-dimensional module that kills all vectors but those whose weight is
the negative of a non-zero sum of simple roots is zero. -/
theorem eq_zero_of_forall_weightSpace (hτ : IsTypeOne τ) (hξ : IsTypeOne ξ) {φ : Z →ₗ[k] X}
    (hφ : Hopf.IsRepHom τ ξ φ)
    (h : ∀ μ, (∀ β : I → ℤ, 0 ≤ β → β ≠ 0 → μ ≠ -C.toWeight β) → ∀ z ∈ weightSpace τ μ, φ z = 0) :
    φ = 0 := by
  classical
  suffices key : ∀ (n : ℕ) (β : I → ℤ), 0 ≤ β → β ≠ 0 → ∑ i, β i = n →
      ∀ z ∈ weightSpace τ (-C.toWeight β), φ z = 0 by
    refine hτ.ext fun μ z hz => ?_
    rw [LinearMap.zero_apply]
    by_cases hμ : ∀ β : I → ℤ, 0 ≤ β → β ≠ 0 → μ ≠ -C.toWeight β
    · exact h μ hμ z hz
    · push Not at hμ
      obtain ⟨β, hβ, hβ0, rfl⟩ := hμ
      exact key (∑ i, β i).toNat β hβ hβ0
        (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => hβ i)).symm z hz
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ hβ0 hn z hz
    by_contra hne
    have hx : φ z ∈ weightSpace ξ (-C.toWeight β) := map_weightSpace_le hφ _ ⟨z, hz, rfl⟩
    -- the vectors `E_i^(r) (φ z)` vanish
    have hE : ∀ i (r : ℕ), r ≠ 0 →
        ξ (E (RootDatum.rootLattice C) k ζ i r) (φ z) = 0 := by
      intro i r hr
      rw [← hφ.apply]
      have hEz := E_apply_mem_weightSpace_add hz i r
      set μ : I → ℤ := fun l => (-C.toWeight β) l + C.cartan l i * (r : ℤ) with hμ
      by_cases hμ' : ∀ β : I → ℤ, 0 ≤ β → β ≠ 0 → μ ≠ -C.toWeight β
      · exact h μ hμ' _ hEz
      · push Not at hμ'
        obtain ⟨γ, hγ, hγ0, e⟩ := hμ'
        have e' : C.toWeight β = C.toWeight (γ + Pi.single i (r : ℤ)) := by
          rw [C.toWeight_add]
          funext l
          have h1 := congrFun e l
          have h2 : C.toWeight (Pi.single i (r : ℤ)) l = C.cartan l i * (r : ℤ) := by
            rw [CartanDatum.toWeight_apply]
            simp [Pi.single_apply, mul_comm]
          rw [Pi.add_apply, h2]
          simp only [hμ, Pi.neg_apply] at h1
          linarith
        have hβγ := hC.toWeight_injective e'
        have hsum : ∑ l, β l = ∑ l, γ l + r := by
          rw [hβγ]
          simp [Finset.sum_add_distrib]
        refine ih (∑ l, γ l).toNat ?_ γ hγ hγ0
          (Int.toNat_of_nonneg (Finset.sum_nonneg fun l _ => hγ l)).symm _ (e ▸ hEz)
        have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hγ l
        omega
    obtain ⟨N, hN⟩ := Tilting.exists_forall_E_F_apply_eq_zero C ζ hξ (φ z)
    refine hβ0 (eq_zero_of_toWeight_nonpos hC hβ fun i => ?_)
    by_contra hpos
    have h0 := Tilting.F_apply_eq_zero_of_highestWeight hx i (hE i) ⟨N, fun r hr => (hN i r hr).2⟩
      (r := 0) (by
        rw [Pi.neg_apply, Nat.cast_zero]
        omega)
    rw [F_zero, map_one, Module.End.one_apply] at h0
    exact hne h0

end NoDominantWeight

section Transpose

variable {k A U V : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : A →ₐ[k] Module.End k U}
  {σ : A →ₐ[k] Module.End k V}

/-- An endomorphism `n` of a tensor product `U ⊗ V` of representations is the same as a
homomorphism `U* ⊗ U → V ⊗ V*`: it sends `f ⊗ u` to the endomorphism `v ↦ (f ⊗ 1) (n (u ⊗ v))`. -/
theorem exists_isRepHom_dual_tensor {n : U ⊗[k] V →ₗ[k] U ⊗[k] V}
    (hn : Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep ρ σ) n) :
    ∃ φ : Module.Dual k U ⊗[k] U →ₗ[k] V ⊗[k] Module.Dual k V,
      Hopf.IsRepHom (Hopf.tensorRep (Hopf.dualRep ρ) ρ) (Hopf.tensorRep σ (Hopf.dualRep σ)) φ ∧
        ∀ f u v, Hopf.tensorDualHom (φ (f ⊗ₜ[k] u)) v =
          TensorProduct.lid k V (LinearMap.rTensor V f (n (u ⊗ₜ[k] v))) := by
  let m : (Module.Dual k U ⊗[k] U) ⊗[k] V →ₗ[k] V :=
    (TensorProduct.lid k V).toLinearMap ∘ₗ TensorProduct.map (contractLeft k U) LinearMap.id ∘ₗ
      (TensorProduct.assoc k (Module.Dual k U) U V).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id n ∘ₗ
      (TensorProduct.assoc k (Module.Dual k U) U V).toLinearMap
  have hm : Hopf.IsRepHom (Hopf.tensorRep (Hopf.tensorRep (Hopf.dualRep ρ) ρ) σ) σ m :=
    (Hopf.isRepHom_lid σ).comp (((Hopf.isRepHom_contractLeft ρ).tensor (Hopf.IsRepHom.id σ)).comp
      ((Hopf.isRepHom_assoc (Hopf.dualRep ρ) ρ σ).symm.comp
        (((Hopf.IsRepHom.id (Hopf.dualRep ρ)).tensor hn).comp
          (Hopf.isRepHom_assoc (Hopf.dualRep ρ) ρ σ))))
  have hmf (f : Module.Dual k U) (u : U) (v : V) : m ((f ⊗ₜ[k] u) ⊗ₜ[k] v) =
      TensorProduct.lid k V (LinearMap.rTensor V f (n (u ⊗ₜ[k] v))) := by
    simp only [m, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
    induction n (u ⊗ₜ[k] v) using TensorProduct.induction_on with
    | zero => simp
    | tmul u' v' => simp [contractLeft_apply]
    | add z z' hz hz' => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hz, hz', map_add,
        map_add]
  refine ⟨TensorProduct.map m LinearMap.id ∘ₗ
    (TensorProduct.assoc k (Module.Dual k U ⊗[k] U) V (Module.Dual k V)).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (coevaluation k V) ∘ₗ
    (TensorProduct.rid k (Module.Dual k U ⊗[k] U)).symm.toLinearMap, ?_, fun f u v => ?_⟩
  · exact (hm.tensor (Hopf.IsRepHom.id (Hopf.dualRep σ))).comp
      ((Hopf.isRepHom_assoc _ σ (Hopf.dualRep σ)).symm.comp
        (((Hopf.IsRepHom.id _).tensor (Hopf.isRepHom_coevaluation σ)).comp
          (Hopf.isRepHom_rid _).symm))
  · rw [← hmf]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, coevaluation_apply_one, TensorProduct.tmul_sum,
      map_sum, TensorProduct.assoc_symm_tmul, LinearMap.sum_apply, Hopf.tensorDualHom_tmul,
      Module.Basis.coord_apply]
    conv_rhs => rw [← (Module.Basis.ofVectorSpace k V).sum_repr v, TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.tmul_smul, map_smul]

end Transpose

section Raising

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {k : Type*} [Field k]
  {ζ : kˣ} {U V : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
include hC hρ hσ

/-- **An endomorphism of `U ⊗ V` that raises the weights of the first factor is zero.** -/
theorem eq_zero_of_forall_mem_higherPart {n : U ⊗[k] V →ₗ[k] U ⊗[k] V}
    (hn : Hopf.IsRepHom (tensorRep hC ρ σ) (tensorRep hC ρ σ) n)
    (h : ∀ a, ∀ u ∈ weightSpace ρ a, ∀ v, n (u ⊗ₜ[k] v) ∈ higherPart ρ V a) : n = 0 := by
  classical
  let _ := hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  obtain ⟨φ, hφ, hφn⟩ := exists_isRepHom_dual_tensor hn
  -- the values of `φ` on the tensors of weight vectors
  have hφ0 (f : Module.Dual k U) {x a : I → ℤ} {u : U} (hu : u ∈ weightSpace ρ a)
      (hx : ∀ β : I → ℤ, 0 ≤ β → β ≠ 0 → x ≠ a + C.toWeight β) :
      φ ((f ∘ₗ weightProj ρ x) ⊗ₜ[k] u) = 0 := by
    refine Hopf.tensorDualHom_injective (LinearMap.ext fun v => ?_)
    rw [hφn, map_zero, LinearMap.zero_apply]
    refine (LinearEquiv.map_eq_zero_iff _).2 ?_
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.rTensor V (f ∘ₗ weightProj ρ x)))).2 ?_
      (h a u hu v)
    rintro _ ⟨β, u', v', hβ, hβ0, hu', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      hρ.weightProj_apply_eq_ite hu', if_neg (fun e => hx β hβ hβ0 e.symm), map_zero,
      TensorProduct.zero_tmul]
  have hτ := isTypeOne_tensorRep hC (isTypeOne_dualRep hC hρ) hρ
  have h0 : φ = 0 := eq_zero_of_forall_weightSpace hC hτ
      (isTypeOne_tensorRep hC hσ (isTypeOne_dualRep hC hσ)) hφ fun μ hμ z hz => by
    suffices key : ∀ z, φ (weightProj (Hopf.tensorRep (Hopf.dualRep ρ) ρ) μ z) = 0 by
      have h1 := key z
      rwa [hτ.weightProj_apply_eq_ite hz, if_pos rfl] at h1
    clear z hz
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero]
    | tmul f u =>
      refine hρ.induction
        (p := fun u => φ (weightProj (Hopf.tensorRep (Hopf.dualRep ρ) ρ) μ (f ⊗ₜ[k] u)) = 0) ?_
        (fun u u' hu hu' => ?_) (fun a u hu => ?_) u
      · rw [TensorProduct.tmul_zero, map_zero, map_zero]
      · rw [TensorProduct.tmul_add, map_add, map_add, hu, hu', add_zero]
      · obtain ⟨S, hS⟩ := hρ.exists_finset_sum_weightProj_eq_one
        have hf : f = ∑ x ∈ S, f ∘ₗ weightProj ρ x := by
          refine LinearMap.ext fun v => ?_
          rw [LinearMap.sum_apply]
          simp only [LinearMap.comp_apply]
          rw [← map_sum, ← LinearMap.sum_apply, hS, Module.End.one_apply]
        rw [hf, TensorProduct.sum_tmul, map_sum, map_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hτ.weightProj_apply_eq_ite
          (tmul_mem_weightSpace hC (comp_weightProj_mem_weightSpace_dualRep hC hρ f x) hu)]
        split_ifs with e
        · refine hφ0 f hu fun β hβ hβ0 hx => hμ β hβ hβ0 ?_
          rw [← e, hx]
          abel
        · rw [map_zero]
  refine TensorProduct.ext' fun u v => ?_
  have hz (f : Module.Dual k U) :
      TensorProduct.lid k V (LinearMap.rTensor V f (n (u ⊗ₜ[k] v))) = 0 := by
    rw [← hφn, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  have hsum (z : U ⊗[k] V) : ∑ i, Module.finBasis k U i ⊗ₜ[k]
      TensorProduct.lid k V (LinearMap.rTensor V ((Module.finBasis k U).coord i) z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' =>
      conv_rhs => rw [← hz, ← hz']
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.sum_tmul, Module.Basis.coord_apply, Module.Basis.sum_repr]
  rw [← hsum (n (u ⊗ₜ[k] v)), LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hz, TensorProduct.tmul_zero]

end Raising

section Braiding

/-- The part above the weight `a` contains the part above each weight above `a`. -/
theorem higherPart_add_le {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
    {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U} {β : I → ℤ} (hβ : 0 ≤ β)
    (a : I → ℤ) : higherPart ρ V (a + C.toWeight β) ≤ higherPart ρ V a := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, u, v, hγ, hγ0, hu, rfl⟩
  refine tmul_mem_higherPart (add_nonneg hβ hγ)
    (fun h0 => hγ0 ((add_eq_zero_iff_of_nonneg hβ hγ).1 h0).2) ?_ v
  rwa [C.toWeight_add, ← add_assoc]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {k : Type*} [Field k] {s : kˣ} {U V : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I} (hw : C.IsLongestWord w)
include hC hρ hσ hw

/-- The braiding sends `u ⊗ v`, for `u` of weight `a` and `v` of weight `b`, to `q ^ (a, b) v ⊗ u`
up to tensors whose second factor has a weight above `a`. -/
theorem braiding_tmul_sub_mem {a b : I → ℤ} {u : U} (hu : u ∈ weightSpace ρ a) {v : V}
    (hv : v ∈ weightSpace σ b) :
    braiding C s ρ σ w (u ⊗ₜ[k] v) - ((s ^ C.scaledWeightForm a b : kˣ) : k) • (v ⊗ₜ[k] u) ∈
      (higherPart ρ V a).map (TensorProduct.comm k U V).toLinearMap := by
  refine ⟨_, BraidElements.rMatrixAlong_apply_sub_mem hC hρ hσ hw.1 hu hv, ?_⟩
  rw [LinearEquiv.coe_coe, map_sub, map_smul, TensorProduct.comm_tmul, RestrictedUq.braiding,
    rMatrix_eq_rMatrixAlong s ρ σ hw]
  rfl

/-- **The braiding of the R-matrix is characterised by its triangular form**: it is the only
homomorphism of modules `U ⊗ V → V ⊗ U` that sends `u ⊗ v`, for `u` of weight `a` and `v` of weight
`b`, to `q ^ (a, b) v ⊗ u` up to tensors whose second factor has a weight above `a`. -/
theorem eq_braiding {c : U ⊗[k] V →ₗ[k] V ⊗[k] U}
    (hc : Hopf.IsRepHom (tensorRep hC ρ σ) (tensorRep hC σ ρ) c)
    (h : ∀ a b, ∀ u ∈ weightSpace ρ a, ∀ v ∈ weightSpace σ b,
      c (u ⊗ₜ[k] v) - ((s ^ C.scaledWeightForm a b : kˣ) : k) • (v ⊗ₜ[k] u) ∈
        (higherPart ρ V a).map (TensorProduct.comm k U V).toLinearMap) :
    c = braiding C s ρ σ w := by
  let _ := hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) hC
  let e := LinearEquiv.ofBijective (braiding C s ρ σ w) (bijective_braiding C hC s hρ hσ hw)
  have he : Hopf.IsRepHom (tensorRep hC ρ σ) (tensorRep hC σ ρ) e.toLinearMap :=
    isRepHom_braiding C hC s hρ hσ hw
  -- the braiding maps the part above `a` onto itself
  have hmap (a : I → ℤ) : (higherPart ρ V a).map e.toLinearMap =
      (higherPart ρ V a).map (TensorProduct.comm k U V).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
      rintro _ ⟨β, u, v, hβ, hβ0, hu, rfl⟩
      refine hσ.induction (p := fun v => u ⊗ₜ[k] v ∈ ((higherPart ρ V a).map
        (TensorProduct.comm k U V).toLinearMap).comap e.toLinearMap) ?_ (fun v v' hv hv' => ?_)
        (fun b v hv => ?_) v
      · rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hv hv'
      · have h1 := Submodule.map_mono (higherPart_add_le (V := V) (ρ := ρ) hβ a)
          (braiding_tmul_sub_mem hC hρ hσ hw hu hv)
        have h2 := Submodule.mem_map_of_mem (f := (TensorProduct.comm k U V).toLinearMap)
          (Submodule.smul_mem _ ((s ^ C.scaledWeightForm (a + C.toWeight β) b : kˣ) : k)
            (tmul_mem_higherPart hβ hβ0 hu v))
        rw [map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h2
        have h3 := Submodule.add_mem _ h1 h2
        rwa [sub_add_cancel] at h3
    · rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  have hn : e.symm.toLinearMap ∘ₗ c - LinearMap.id = 0 := by
    refine eq_zero_of_forall_mem_higherPart hC hρ hσ (fun x => ?_) fun a u hu v => ?_
    · rw [LinearMap.sub_comp, LinearMap.comp_sub, (he.symm.comp hc) x, LinearMap.id_comp,
        LinearMap.comp_id]
    · refine hσ.induction (p := fun v => e.symm (c (u ⊗ₜ[k] v)) - u ⊗ₜ[k] v ∈ higherPart ρ V a) ?_
        (fun v v' hv hv' => ?_) (fun b v hv => ?_) v
      · rw [TensorProduct.tmul_zero, map_zero, map_zero, sub_zero]
        exact Submodule.zero_mem _
      · rw [TensorProduct.tmul_add, map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ hv hv'
      · have h1 := Submodule.sub_mem _ (h a b u hu v hv) (braiding_tmul_sub_mem hC hρ hσ hw hu hv)
        rw [sub_sub_sub_cancel_right, ← hmap] at h1
        obtain ⟨y, hy, e1⟩ := h1
        have e2 : e.symm (c (u ⊗ₜ[k] v)) - u ⊗ₜ[k] v = y := by
          apply e.injective
          rw [map_sub, LinearEquiv.apply_symm_apply]
          exact e1.symm
        rwa [e2]
  refine LinearMap.ext fun z => ?_
  have h2 := LinearMap.congr_fun hn z
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply,
    sub_eq_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq] at h2
  exact h2

end Braiding

section Ribbon

open Tilting CategoryTheory MonoidalCategory

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [hF : Fact C.IsFiniteType]
  [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))]
  [hH : Fact (H =
    hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) Fact.out)]
  {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))}
  [hT : Fact (T = IsRibbonStructure.tiltingModules C (s ^ C.index))]

/-- **The braiding in the ribbon structure of the tilting modules is characterised by its
triangular form**: it is the only family of isomorphisms `X ⊗ Y ≅ Y ⊗ X` that send `u ⊗ v`, for `u`
of weight `a` and `v` of weight `b`, to `q ^ (a, b) v ⊗ u` up to tensors whose second factor has a
weight above `a`. -/
theorem eq_iff_of_isRibbonStructure {c c' : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory} (h : IsRibbonStructure C s c θ) :
    c' = c ↔ ∀ (X Y : T.FullSubcategory) (a b : I → ℤ),
      ∀ u ∈ weightSpace (IsRibbonStructure.action X.obj) a,
      ∀ v ∈ weightSpace (IsRibbonStructure.action Y.obj) b,
        (c' X Y).hom.hom.1 (u ⊗ₜ[k] v) -
            ((s ^ C.scaledWeightForm a b : kˣ) : k) • (v ⊗ₜ[k] u) ∈
          (higherPart (IsRibbonStructure.action X.obj) Y.obj.V a).map
            (TensorProduct.comm k X.obj.V Y.obj.V).toLinearMap := by
  obtain ⟨w, hw⟩ := hF.out.exists_isLongestWord
  refine ⟨?_, fun h' => ?_⟩
  · rintro rfl X Y a b u hu v hv
    rw [h.hom_val hw X Y]
    exact braiding_tmul_sub_mem hF.out (isTypeOne_action_of_mem _ X.property)
      (isTypeOne_action_of_mem _ Y.property) hw hu hv
  · funext X Y
    refine Iso.ext (ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext ?_))
    refine Eq.trans ?_ (h.hom_val hw X Y).symm
    have hX := isTypeOne_action_of_mem _ X.property
    have hY := isTypeOne_action_of_mem _ Y.property
    have hc := (c' X Y).hom.hom.2
    have hc' := h' X Y
    obtain rfl := hH.out
    exact eq_braiding hF.out hX hY hw hc hc'

end Ribbon

end Checks.BraidingUnique
