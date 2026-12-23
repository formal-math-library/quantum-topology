import Canon.Bridge.Proofs.KZ.Transport
import Canon.Bridge.Proofs.Lie.SerreModule
import Canon.Bridge.Proofs.QuantumGroup.ComplexDeformation.Braiding
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Intertwiner
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.StandardTensor
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexTaylor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence

/-!
# The monodromy and the R-matrix at a complex parameter

For Chevalley generators of a simple Lie algebra with a defining form and a complex number `ħ`
outside `πiℚ` the monodromy of the Knizhnik–Zamolodchikov equations on the powers of a module is
isomorphic to the representation of the braid group by the R-matrix on those of its deformation.

## Main results

* `Bridge.KZ.exists_monodromy_equiv_rMatrix`
-/

open scoped TensorProduct
open QuantumGroup ModuleCat

noncomputable section

namespace Bridge.KZ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An intertwiner of the monodromy on the powers of the module of Serre's Lie algebra with the
R-matrix on the powers of the deformation. -/
theorem exists_deformation_intertwiner {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
    {C : QuantumGroup.CartanDatum ι} {hC : ∀ i j, C.cartan i j = b.A j i} {hd' : ∃ i, C.d i = 1}
    {I : Type} [Fintype I] [DecidableEq I] {D : Canon.CartanDatum I} {e : I ≃ ι}
    (h : ComplexDeformation.IsDatumMatch D C e) (hD : D.IsFiniteType)
    (hd : Finset.univ.gcd D.d = 1) {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : Canon.FiniteType.IsStandardCasimir D t) {V' : Type} [AddCommGroup V'] [Module ℂ V']
    [LieRingModule (D.lieAlgebra ℂ) V'] [LieModule ℂ (D.lieAlgebra ℂ) V'] [FiniteDimensional ℂ V']
    (ψ : V ≃ₗ[ℂ] V') (he : ∀ i v, ψ ⁅b.e (e i), v⁆ = ⁅D.lieE ℂ i, ψ v⁆)
    (hh : ∀ i v, ψ ⁅b.h (e i), v⁆ = ⁅D.lieH ℂ i, ψ v⁆) (ħ : ℂ) (s : ℂˣ)
    (hħ : ∀ r : ℚ, ħ ≠ Real.pi * Complex.I * r)
    (hs : (s : ℂ) = Complex.exp (ħ / (2 * C.index)))
    {ρ : Canon.BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V'))ˣ}
    (hρ : Canon.FiniteType.KZ.IsMonodromy t ħ ρ) :
    ∃ (hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1)
      (c : Module.End ℂ (QuantumGroup.deformation b V C hC hd' (s ^ C.index) hq ⊗[ℂ]
        QuantumGroup.deformation b V C hC hd' (s ^ C.index) hq))
      (u : (⨂[ℂ] _ : Fin n, V') ≃ₗ[ℂ]
        ⨂[ℂ]^n (QuantumGroup.deformation b V C hC hd' (s ^ C.index) hq)),
      QuantumGroup.IsRMatrixBraiding C s c ∧
      ∀ (i : Fin (n - 1)) (p p' : Fin n) (hne : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        u.toLinearMap ∘ₗ (ρ (Canon.BraidGroup.σ i)).val =
          Canon.pairMap c hne ∘ₗ u.toLinearMap := by
  obtain ⟨hq, W, χ, hW, hbraid⟩ := ComplexDeformation.exists_deformation_exp (hC := hC)
    (hd := hd') h hD ψ he hh ħ s hħ hs
  obtain ⟨br, hbr⟩ := Canon.WeightRepresentation.exists_braidedCategory_exp hD hd hħ
  obtain ⟨c, hc, hcf⟩ := hbraid _ (hbr W W)
  obtain ⟨u, hu⟩ := Canon.FiniteType.KZ.exists_intertwiner_complex hD hd ht hħ hn hρ hW br hbr
  refine ⟨hq, c, u ≪≫ₗ PiTensorProduct.congr fun _ => χ.symm, hc, fun i p p' hne hp hp' => ?_⟩
  have hmap : TensorProduct.map χ.symm.toLinearMap χ.symm.toLinearMap ∘ₗ
      (br.braiding W W).hom.toLinearMap =
      c ∘ₗ TensorProduct.map χ.symm.toLinearMap χ.symm.toLinearMap := LinearMap.ext fun z => by
    obtain ⟨z, rfl⟩ := (TensorProduct.congr χ χ).surjective z
    change (TensorProduct.congr χ χ).symm _ = c ((TensorProduct.congr χ χ).symm _)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, hcf]
  have hnat := Canon.FiniteType.KZ.map_comp_pairMap hmap hne
  refine LinearMap.ext fun y => ?_
  have h1 := LinearMap.congr_fun (hu i p p' hne hp hp') y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h1 ⊢
  rw [h1]
  exact LinearMap.congr_fun hnat (u y)

/-- **Drinfeld–Kohno theorem at a complex parameter.** -/
theorem exists_monodromy_equiv_rMatrix {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H)
    (C : QuantumGroup.CartanDatum ι) (B : LinearMap.BilinForm ℂ g)
    (hB : QuantumGroup.IsDefiningForm b C B) (ħ : ℂ) (s : ℂˣ)
    (hħ : ∀ r : ℚ, ħ ≠ Real.pi * Complex.I * r)
    (hs : (s : ℂ) = Complex.exp (ħ / (2 * C.index))) :
    ∃ (hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1)
      (c : Module.End ℂ
        (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq ⊗[ℂ]
          QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)),
      QuantumGroup.IsRMatrixBraiding C s c ∧
      ∃ (ρ : _root_.Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ)
        (ρq : _root_.Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n
          (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)))ˣ)
        (φ : (⨂[ℂ]^n V) ≃ₗ[ℂ]
          ⨂[ℂ]^n (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)),
        _root_.KZ.IsMonodromyRep V ħ (LieAlgebra.casimirTensor B) n ρ ∧
        (∀ i, (ρq (_root_.Braid.BraidGroup.σ i)).val =
          _root_.TensorPower.adjacentOperator ℂ _ n i c) ∧
        ∀ β, φ.toLinearMap ∘ₗ (ρ β).val = (ρq β).val ∘ₗ φ.toLinearMap := by
  let e := (Fintype.equivFin ι).symm
  have hD : (SimpleLie.datum C e).IsFiniteType := SimpleLie.isFiniteType_datum e hB.1
  have hd : Finset.univ.gcd (SimpleLie.datum C e).d = 1 := by
    obtain ⟨i, hi⟩ := hB.2.2.2.2.2.2
    refine Nat.dvd_one.1 ?_
    rw [← hi, ← e.apply_symm_apply i]
    exact Finset.gcd_dvd (f := (SimpleLie.datum C e).d) (Finset.mem_univ (e.symm i))
  have hcas := SimpleLie.exists_isStandardCasimir_map_eq e hB
  obtain ⟨t, hcas'⟩ := hcas
  obtain ⟨ht, htB⟩ := hcas'
  let := LieRingModule.compLieHom (Fin (Module.finrank ℂ V) → ℂ) (SimpleLie.serreAction e hB.1 V)
  let : LieModule ℂ ((SimpleLie.datum C e).lieAlgebra ℂ) (Fin (Module.finrank ℂ V) → ℂ) :=
    LieModule.compLieHom _ (SimpleLie.serreAction e hB.1 V)
  let ψ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  have hψ : ∀ x v, ψ ⁅SimpleLie.serreHom e hB.1 x, v⁆ = ⁅x, ψ v⁆ := fun x v =>
    (SimpleLie.serreAction_equivFun e hB.1 V x v).symm
  have htq := ht.isQuasitriangularTensor hD
  have hmon := Canon.FiniteType.KZ.exists_isMonodromy
    (V := Fin (Module.finrank ℂ V) → ℂ) htq n ħ
  obtain ⟨ρ₀, hρ₀⟩ := hmon
  have hint := exists_deformation_intertwiner (hC := hB.1)
    (hd' := hB.2.2.2.2.2.2) hn (D := SimpleLie.datum C e) (e := e)
    ⟨fun _ _ => rfl, fun _ => rfl⟩ hD hd ht ψ
    (fun i v => (congrArg (fun x => ψ ⁅x, v⁆) (SimpleLie.serreHom_gen e hB.1 i).2.1).symm.trans
      (hψ _ v))
    (fun i v => (congrArg (fun x => ψ ⁅x, v⁆) (SimpleLie.serreHom_gen e hB.1 i).1).symm.trans
      (hψ _ v)) ħ s hħ hs hρ₀
  obtain ⟨hq, hint⟩ := hint
  obtain ⟨c, hint⟩ := hint
  obtain ⟨u, hint⟩ := hint
  obtain ⟨hc, hu⟩ := hint
  have hρ := isMonodromyRep_transport (SimpleLie.serreHom e hB.1) ψ.symm
    (fun x v => ψ.injective (by rw [ψ.apply_symm_apply, hψ, ψ.apply_symm_apply]))
    (SimpleLie.serreHom_surjective e hB.1)
    (isMonodromyRep_of_isMonodromy ((isQuasitriangularTensor_iff).1 htq) hρ₀)
  rw [htB] at hρ
  have hrep := exists_rep_of_intertwiner
    ((Units.map ((tensorPowerCongr n ψ.symm).conjAlgEquiv ℂ).toMonoidHom).comp
      (ρ₀.comp (Bridge.Braid.groupEquiv n).toMonoidHom))
    ((tensorPowerCongr n ψ.symm).symm ≪≫ₗ u) c
    fun i p p' hne hp hp' => LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := (tensorPowerCongr n ψ.symm).surjective x
      have h1 := LinearMap.congr_fun (hu i p p' hne hp hp') y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      simp [LinearEquiv.conjAlgEquiv_apply, Bridge.Braid.groupEquiv_σ, h1]
  obtain ⟨ρq, hrep⟩ := hrep
  exact ⟨hq, c, hc, _, ρq, _, hρ, hrep.1, hrep.2⟩

end Bridge.KZ

end
