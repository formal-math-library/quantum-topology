import Canon.Bridge.Proofs.KZ.Monodromy
import Canon.Bridge.Proofs.KZ.SimpleLie
import Canon.Bridge.Proofs.KZ.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalIntertwiner
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.StandardTensor
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalExistence
import Canon.QuantumGroup.HadicWeightRepBraiding

/-!
# The formal monodromy and the deformations of a module

For a simple Lie algebra with a defining form every module has a deformation to the h-adic
quantum group, and on the tensor powers of every deformation the R-matrix gives a representation
of the braid group that is the formal monodromy of the Knizhnik–Zamolodchikov equations.

## Main results

* `Bridge.KZ.exists_isDeformation`: the deformation.
* `Bridge.KZ.exists_formal_equivalence`: the comparison.
-/

noncomputable section

open LieAlgebra QuantumGroup PowerSeries CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Bridge.KZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [IsSimple ℂ g] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {C : CartanDatum ι} {B : LinearMap.BilinForm ℂ g} (hB : IsDefiningForm b C B)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V]

/-- In bases that correspond the matrix of an intertwined operator is the series of the matrices
of the coefficients. -/
theorem exists_basis_toMatrix_eq {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] (n : ℕ)
    (f : V' ≃ₗ[ℂ] V) {W : Type*} [AddCommGroup W] [Module ℂ⟦X⟧ W]
    (iso : (ℂ⟦X⟧ ⊗[ℂ] (⨂[ℂ]^n V')) ≃ₗ[ℂ⟦X⟧] W) :
    ∃ (m : ℕ) (ε : Module.Basis (Fin m) ℂ (⨂[ℂ]^n V)) (u : Module.Basis (Fin m) ℂ⟦X⟧ W),
      ∀ (A : Module.End ℂ⟦X⟧ (ℂ⟦X⟧ ⊗[ℂ] (⨂[ℂ]^n V'))) (A' : Module.End ℂ⟦X⟧ W),
        iso.toLinearMap ∘ₗ A = A' ∘ₗ iso.toLinearMap → ∀ x y,
          LinearMap.toMatrix u u A' x y = PowerSeries.mk fun j => LinearMap.toMatrix ε ε
            ((tensorPowerCongr n f).conjRingEquiv (PowerSeries.coeff j (coeffSeries V' n A)))
              x y := by
  let ε := Module.finBasis ℂ (⨂[ℂ]^n V)
  let ε' := ε.map (tensorPowerCongr n f).symm
  refine ⟨_, ε, (ε'.baseChange ℂ⟦X⟧).map iso, fun A A' hA x y => ?_⟩
  have key : LinearMap.toMatrix ((ε'.baseChange ℂ⟦X⟧).map iso) ((ε'.baseChange ℂ⟦X⟧).map iso)
      A' x y = LinearMap.toMatrix (ε'.baseChange ℂ⟦X⟧) (ε'.baseChange ℂ⟦X⟧) A x y := by
    simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply]
    have h := LinearMap.congr_fun hA (ε'.baseChange ℂ⟦X⟧ y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [← h, LinearEquiv.symm_apply_apply]
  rw [key, toMatrix_baseChange]
  refine PowerSeries.ext fun j => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp [ε', LinearMap.toMatrix_apply, LinearEquiv.conjRingEquiv]

open SimpleLie

variable [IsCartanForm ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp]

include hB

/-- Every module has a deformation to the h-adic quantum group. -/
theorem exists_isDeformation :
    ∃ (M : HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp)
      (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsDeformation b V π := by
  let e := (Fintype.equivFin ι).symm
  have hD := isFiniteType_datum e hB.1
  obtain ⟨V', _, _, _, _, _, ψ, hψ, -⟩ := exists_isModuleMatch e hB.1 V
  obtain ⟨W, hW⟩ := Canon.WeightRepresentation.exists_isQuantumDeformation_formal V' hD
  have := (isRootMatch e hB).fact_root_mem
  obtain ⟨π, hπ⟩ := (isRootMatch e hB).exists_isDeformation_fromOther hψ hD
    (form_baseSupp hB) W hW
  exact ⟨HadicWeight.withWeights ((isRootMatch e hB).fromOther W) fun _ _ => AddSubgroup.mem_top _,
    π, hπ⟩

/-- **The formal monodromy is the braiding by the R-matrix on every deformation.** -/
theorem exists_formal_equivalence (n : ℕ)
    (M : HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp)
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V) (hπ : M.IsDeformation b V π) :
    ∃ c : HadicWeightRep.Hom (M.tensorObj M) (M.tensorObj M),
      HadicWeightRep.IsRMatrixBraiding c ∧
      ∃ (ρ : _root_.Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ)
        (ρq : _root_.Braid.BraidGroup n →* (Module.End ℂ⟦X⟧ (⨂[ℂ⟦X⟧]^n M.M))ˣ)
        (m : ℕ) (ε : Module.Basis (Fin m) ℂ (⨂[ℂ]^n V))
        (u : Module.Basis (Fin m) ℂ⟦X⟧ (⨂[ℂ⟦X⟧]^n M.M)),
        _root_.KZ.IsFormalMonodromyRep V (casimirTensor B) n ρ ∧
        (∀ i, (ρq (_root_.Braid.BraidGroup.σ i)).val =
          _root_.TensorPower.adjacentOperator ℂ⟦X⟧ M.M n i c.hom) ∧
        ∀ β x y, LinearMap.toMatrix u u (ρq β).val x y =
          PowerSeries.mk fun j =>
            LinearMap.toMatrix ε ε (PowerSeries.coeff j (ρ β).val) x y := by
  let e := (Fintype.equivFin ι).symm
  have hD := isFiniteType_datum e hB.1
  have hg := gcd_datum e hB.2.2.2.2.2.2
  obtain ⟨V', _, _, _, _, _, ψ, hψ, hact⟩ := exists_isModuleMatch e hB.1 V
  refine (exists_isStandardCasimir_map_eq e hB).elim fun t ht' => ?_
  have ht := ht'.1
  have hm := isRootMatch e hB
  have := hm.fact_root_mem
  -- the deformation with its weights in the weight lattice, and the braiding
  have hΛ := mem_range_weightMap e hB.1 hψ M π hπ
  have hW := hm.isQuantumDeformation hψ hD (HadicWeight.withWeights M hΛ) π hπ
  refine (Canon.WeightRepresentation.exists_braidedCategory_formalExp_weightForm hD hg).elim
    fun bb hbb => ?_
  let := bb
  refine (hm.exists_isRMatrixBraiding
    (fun μ ν => by rw [pairing_weightMap e hB hD, HadicWeight.hadicPow_eq]) hbb M hΛ).elim
      fun c hc => ⟨c, hc.2, ?_⟩
  -- the monodromy and the intertwiner
  have htq := ht.isQuasitriangularTensor hD
  refine (Canon.FiniteType.KZ.exists_isFormalMonodromy (V := V') htq n).elim fun ρ₀ hρ₀ => ?_
  refine (Canon.FiniteType.KZ.exists_intertwiner_formal hD hg ht hρ₀ hW hbb).elim
    fun iso hiso => ?_
  let ρ₁ := ρ₀.comp (Bridge.Braid.groupEquiv n).toMonoidHom
  refine (exists_rep_of_intertwiner ρ₁ iso c.hom fun i p p' h hp hp' => by
    change iso.toLinearMap ∘ₗ (ρ₀ (Bridge.Braid.groupEquiv n (_root_.Braid.BraidGroup.σ i))).val = _
    rw [Bridge.Braid.groupEquiv_σ]
    rw [hc.1]
    exact hiso i p p' h hp hp').elim fun ρq hρq => ?_
  have h₁ := isFormalMonodromyRep_of_isFormalMonodromy
    ((isQuasitriangularTensor_iff).1 htq) hρ₀
  have h₂ := isFormalMonodromyRep_transport (serreHom e hB.1) ψ.symm hact
    (serreHom_surjective e hB.1) h₁
  rw [ht'.2] at h₂
  refine (exists_basis_toMatrix_eq n ψ.symm iso).elim fun m hm' => hm'.elim fun ε hε =>
    hε.elim fun u hu => ⟨_, ρq, m, ε, u, h₂, hρq.1, fun β x y => ?_⟩
  rw [hu _ _ (hρq.2 β) x y]
  rfl

end Bridge.KZ
