import Canon.Bridge.Proofs.Export.FiniteType.StandardCasimir
import Canon.Bridge.Proofs.Export.FiniteType.WeightFormGcd
import Canon.Bridge.Proofs.KZ.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Intertwiner
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.StandardTensor
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexTaylor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence

/-!
# The Drinfeld–Kohno theorem for a semisimple Lie algebra at a complex parameter

A module of the quantum group that carries the weights of a module of the Lie algebra is a quantum
deformation in the sense of the older part of the library. So the monodromy exists, the tensor square of the
module has an R-matrix braiding, and the two are intertwined.

## Main results

* `Export.DrinfeldKohno.exists_monodromy_braiding_intertwiner`
-/

noncomputable section

open scoped TensorProduct
open QuantumGroup Bridge.ComplexDeformation
open Bridge.SimpleLie (datum serreHom serreHom_gen serreHom_surjective serreAction
  serreAction_equivFun)

namespace Export.DrinfeldKohno

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two monodromy representations of the same equations have the same values on the generators. -/
theorem monodromy_σ_eq {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {ħ : ℂ} {t : g ⊗[ℂ] g} {n : ℕ}
    {ρ ρ' : _root_.Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ}
    (h : _root_.KZ.IsMonodromyRep V ħ t n ρ) (h' : _root_.KZ.IsMonodromyRep V ħ t n ρ')
    (i : Fin (n - 1)) :
    (ρ (_root_.Braid.BraidGroup.σ i)).val = (ρ' (_root_.Braid.BraidGroup.σ i)).val := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨G, hG, rfl⟩ := (h.2 i).1 v
  rw [(h.2 i).2 G hG, (h'.2 i).2 G hG]

/-- Independent subspaces containing a family that fills the space are that family. -/
theorem eq_of_le_of_iSupIndep {k M κ : Type*} [Ring k] [AddCommGroup M] [Module k M]
    {A N : κ → Submodule k M} (h : ∀ a, A a ≤ N a) (hA : ⨆ a, A a = ⊤) (hN : iSupIndep N)
    (a : κ) : A a = N a := by
  refine le_antisymm (h a) fun x hx => ?_
  have hle : ⨆ b, A b ≤ A a ⊔ ⨆ (b) (_ : b ≠ a), N b := iSup_le fun b => by
    rcases eq_or_ne b a with rfl | hb
    · exact le_sup_left
    · exact ((h b).trans (le_iSup₂ (f := fun b (_ : b ≠ a) => N b) b hb)).trans le_sup_right
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle (hA ▸ Submodule.mem_top (x := x)))
  have hzN : z ∈ N a := by simpa using (N a).sub_mem hx (h a hy)
  rw [Submodule.disjoint_def.1 (hN a) z hzN hz, add_zero]
  exact hy

variable {ι : Type*} {C : CartanDatum ι}

/-- A vector that is an eigenvector of every `K` of a simple root with the eigenvalue of a weight
has that weight. -/
theorem mem_weightSpace_of_root {k : Type*} [Field k] {q : kˣ} {M : Type*} [AddCommGroup M]
    [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] (x : ι → ℤ) {m : M}
    (h : ∀ i, Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • m =
      (((q ^ C.d i) ^ x i : kˣ) : k) • m) :
    m ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x) := by
  intro γ
  let T : AddSubgroup (ι →₀ ℤ) :=
    { carrier := {γ | Uq.K k q (RootDatum.rootLattice C) γ • m =
        ((q ^ C.weight x γ : kˣ) : k) • m}
      zero_mem' := by simp [Uq.K_zero]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [← Uq.K_mul_K, mul_smul, hb, smul_comm, ha, map_add, zpow_add, Units.val_mul,
          smul_smul, mul_comm]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 := congrArg (Uq.K k q (RootDatum.rootLattice C) (-a) • ·) ha
        simp only [← mul_smul, Uq.K_neg_mul_K, one_smul] at h1
        rw [smul_comm] at h1
        rw [map_neg, zpow_neg]
        conv_rhs => rw [h1]
        rw [smul_smul, Units.inv_mul, one_smul] }
  change γ ∈ T
  induction γ using Finsupp.induction_linear with
  | zero => exact T.zero_mem
  | add a b ha hb => exact T.add_mem ha hb
  | single i z =>
    rw [show Finsupp.single i z = z • Finsupp.single i (1 : ℤ) by simp]
    refine T.zsmul_mem ?_ z
    change _ = _
    refine (h i).trans ?_
    rw [CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]

variable [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V] {ħ : ℂ} {s : ℂˣ}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  [Module (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower ℂ (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- **Drinfeld–Kohno at a complex parameter.** -/
theorem exists_monodromy_braiding_intertwiner (hA : ∀ i j, C.cartan i j = b.A j i)
    (hC : C.IsFiniteType) (hd : Finset.univ.gcd C.d = 1) {B : LinearMap.BilinForm ℂ g}
    (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (hnd : B.Nondegenerate)
    (hB : ∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1)
    (hħ : ∀ r : ℚ, ħ ≠ Real.pi * Complex.I * r)
    (hs : (s : ℂ) = Complex.exp (ħ / (2 * C.index))) {n : ℕ} (hn : 1 ≤ n)
    (χ : V ≃ₗ[ℂ] W)
    (hW : ∀ (x : ι → ℤ) (v : V), (∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v) → ∀ i,
      Uq.K ℂ (s ^ C.index) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • χ v =
        ((((s ^ C.index) ^ C.d i) ^ x i : ℂˣ) : ℂ) • χ v) :
    (∃ ρ : _root_.Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ,
      _root_.KZ.IsMonodromyRep V ħ (LieAlgebra.casimirTensor B) n ρ) ∧
    ∃ c : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W, QuantumGroup.IsRMatrixBraiding C s c ∧
      ∀ ρ : _root_.Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ,
        _root_.KZ.IsMonodromyRep V ħ (LieAlgebra.casimirTensor B) n ρ →
        ∃ u : (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^n W, ∀ i : Fin (n - 1),
          u.toLinearMap ∘ₗ (ρ (_root_.Braid.BraidGroup.σ i)).val =
            _root_.TensorPower.adjacentOperator ℂ W n i c ∘ₗ u.toLinearMap := by
  let e := (Fintype.equivFin ι).symm
  have hD := StandardCasimir.isFiniteType_datum e hC
  have hmatch : IsDatumMatch (datum C e) C e := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hgcd : Finset.univ.gcd (datum C e).d = 1 :=
    Nat.dvd_one.1 (hd ▸ Finset.dvd_gcd fun i _ => by
      conv_rhs => rw [← e.apply_symm_apply i]
      exact Finset.gcd_dvd (f := (datum C e).d) (Finset.mem_univ (e.symm i)))
  obtain ⟨t, ht, htB⟩ := StandardCasimir.exists_isStandardCasimir_map_eq e hA hC hsymm hinv hnd hB
  let := LieRingModule.compLieHom (Fin (Module.finrank ℂ V) → ℂ) (serreAction e hA V)
  let : LieModule ℂ ((datum C e).lieAlgebra ℂ) (Fin (Module.finrank ℂ V) → ℂ) :=
    LieModule.compLieHom _ (serreAction e hA V)
  let ψ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  have hψ : ∀ x v, ψ ⁅serreHom e hA x, v⁆ = ⁅x, ψ v⁆ := fun x v =>
    (serreAction_equivFun e hA V x v).symm
  have := Module.Finite.equiv χ
  have hi : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC).ne'
  have hroot : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1 := fun m hm h0 => by
    have h1 := congrArg Units.val h0
    rw [Units.val_pow_eq_pow_val, Units.val_one, hs, ← Complex.exp_nat_mul,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine hħ (4 * C.index * k / m) ?_
    field_simp at hk
    push_cast
    field_simp
    linear_combination hk
  have hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1 := fun m hm h0 => by
    refine hroot (C.index.natAbs * m)
      (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (C.index_pos hC).ne') hm) ?_
    rw [← zpow_natCast, Nat.cast_mul, Int.natAbs_of_nonneg (C.index_pos hC).le, zpow_mul,
      zpow_natCast]
    exact h0
  have hsD : s ^ C.index = Units.mk0 (Complex.exp (ħ / 2)) (Complex.exp_ne_zero _) := by
    refine Units.ext ?_
    rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, Units.val_mk0]
    congr 1
    field_simp
  -- the weight spaces of `W` are the images of those of `V`
  let P : (Fin (Fintype.card ι) → ℤ) → Submodule ℂ W := fun ν =>
    (Canon.WeightRepresentation.lieWeightSpace (D := datum C e)
      (Fin (Module.finrank ℂ V) → ℂ) ν).map (ψ.symm.trans χ).toLinearMap
  let N : (Fin (Fintype.card ι) → ℤ) → Submodule ℂ W := fun ν =>
    QuantumGroup.weightSpace (s ^ C.index) (RootDatum.rootLattice C) W
      (C.weight (reindexWeight e ν))
  have hP : ∀ ν, P ν ≤ N ν := by
    rintro ν _ ⟨v', hv', rfl⟩
    obtain ⟨v, rfl⟩ := ψ.surjective v'
    refine mem_weightSpace_of_root _ fun j => ?_
    have hwt : ∀ l, ⁅b.h l, v⁆ = (reindexWeight e ν l : ℂ) • v := fun l => by
      obtain ⟨l, rfl⟩ := e.surjective l
      refine ψ.injective ?_
      rw [← (serreHom_gen e hA l).1, hψ, map_smul, reindexWeight_apply, e.symm_apply_apply]
      exact Canon.WeightRepresentation.mem_lieWeightSpace.1 hv' l
    simpa using hW (reindexWeight e ν) v hwt j
  have hPtop : ⨆ ν, P ν = ⊤ := by
    rw [← Submodule.map_iSup, Canon.WeightRepresentation.iSup_lieWeightSpace hD,
      Submodule.map_top, LinearEquiv.range]
  have hN : iSupIndep N :=
    (iSupIndep_weightSpace (R := RootDatum.rootLattice C) (V := W) hq).comp
      (C.weight_injective.comp (reindexWeight e).injective)
  have hPN := eq_of_le_of_iSupIndep hP hPtop hN
  have hWtop : ⨆ x : ι → ℤ, QuantumGroup.weightSpace (s ^ C.index) (RootDatum.rootLattice C) W
      (C.weight x) = ⊤ := top_unique <| hPtop.ge.trans <| iSup_le fun ν =>
    (hP ν).trans <| le_iSup (fun x => QuantumGroup.weightSpace (s ^ C.index)
      (RootDatum.rootLattice C) W (C.weight x)) (reindexWeight e ν)
  have key : ∀ {q : ℂˣ}, s ^ C.index = q →
      ∃ (W₀ : Canon.WeightRepresentation (datum C e).weightLattice q)
        (φ : W ≃ₗ[ℂ] W₀.space),
        Canon.WeightRepresentation.IsQuantumDeformation (Fin (Module.finrank ℂ V) → ℂ) W₀ ∧
        ∀ f : Canon.WeightRepresentation.tensor W₀ W₀ ⟶ Canon.WeightRepresentation.tensor W₀ W₀,
          Canon.WeightRepresentation.IsRMatrixBraiding (fun μ ν => Units.mk0
            (Complex.exp (ħ / 2 * (datum C e).weightForm μ ν)) (Complex.exp_ne_zero _)) f →
          ∃ c : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W, QuantumGroup.IsRMatrixBraiding C s c ∧
            ∀ u, TensorProduct.congr φ φ (c u) = f.toLinearMap (TensorProduct.congr φ φ u) := by
    rintro q rfl
    let W₀ := ofUqModule (D := datum C e) W hq hWtop hmatch
    refine ⟨W₀, coordEquiv W, Canon.WeightRepresentation.isQuantumDeformation_of_finrank hD
      (fun m hm => hq m hm.ne') fun ν => ?_, fun f hf => ?_⟩
    · change Module.finrank ℂ ((N ν).map (coordEquiv W).toLinearMap) = _
      rw [LinearEquiv.finrank_map_eq, ← hPN ν]
      exact LinearEquiv.finrank_map_eq _ _
    · exact exists_isRMatrixBraiding hmatch hD s hroot rfl
        (κ := fun μ ν => Units.mk0 (Complex.exp (ħ / 2 * (datum C e).weightForm μ ν))
          (Complex.exp_ne_zero _)) (fun μ ν => by
          refine Units.ext ?_
          rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, Units.val_mk0]
          have hform := congrArg (Rat.cast : ℚ → ℂ)
            (WeightFormGcd.index_mul_weightForm hmatch hD hgcd μ ν)
          push_cast at hform
          congr 1
          field_simp
          linear_combination ħ * hform)
        (W := W₀) (coordEquiv W)
        (fun i m => (ofUqModule_E_apply W hq hWtop hmatch i m).symm)
        (fun i m => (ofUqModule_F_apply W hq hWtop hmatch i m).symm)
        (fun μ m => mem_ofUqModule_weightSpace W hq hWtop hmatch) f hf
  obtain ⟨W₀, φ, hdef, hbraid⟩ := key hsD
  obtain ⟨br, hbr⟩ := Canon.WeightRepresentation.exists_braidedCategory_exp hD hgcd hħ
  have htq := ht.isQuasitriangularTensor hD
  obtain ⟨ρ₀, hρ₀⟩ := Canon.FiniteType.KZ.exists_isMonodromy
    (V := Fin (Module.finrank ℂ V) → ℂ) htq n ħ
  obtain ⟨u, hu⟩ := Canon.FiniteType.KZ.exists_intertwiner_complex hD hgcd ht hħ hn hρ₀ hdef br hbr
  have htrans := Bridge.KZ.isMonodromyRep_transport (serreHom e hA) ψ.symm
    (fun x v => ψ.injective (by rw [ψ.apply_symm_apply, hψ, ψ.apply_symm_apply]))
    (serreHom_surjective e hA)
    (Bridge.KZ.isMonodromyRep_of_isMonodromy ((Bridge.KZ.isQuasitriangularTensor_iff).1 htq) hρ₀)
  rw [htB] at htrans
  obtain ⟨c, hc, hbraid⟩ := hbraid _ (hbr W₀ W₀)
  refine ⟨⟨_, htrans⟩, c, hc, fun ρ hρ => ?_⟩
  let v := PiTensorProduct.congr fun _ : Fin n => φ.symm
  refine ⟨(Bridge.KZ.tensorPowerCongr n ψ.symm).symm ≪≫ₗ u ≪≫ₗ v, fun i => ?_⟩
  rw [monodromy_σ_eq hρ htrans i]
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [Bridge.TensorPower.adjacentOperator_eq_pairMap i c hne rfl rfl]
  have hmap : TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap ∘ₗ
      (br.braiding W₀ W₀).hom.toLinearMap =
      c ∘ₗ TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap := LinearMap.ext fun z => by
    obtain ⟨z, rfl⟩ := (TensorProduct.congr φ φ).surjective z
    change (TensorProduct.congr φ φ).symm _ = c ((TensorProduct.congr φ φ).symm _)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, hbraid]
  have hnat := Canon.FiniteType.KZ.map_comp_pairMap hmap hne
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (Bridge.KZ.tensorPowerCongr n ψ.symm).surjective x
  have h1 := LinearMap.congr_fun (hu i _ _ hne rfl rfl) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    Units.coe_map, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Bridge.Braid.groupEquiv_σ]
  simp [LinearEquiv.conjAlgEquiv_apply, h1]
  exact LinearMap.congr_fun hnat (u y)

end Export.DrinfeldKohno

end
