import Canon.Bridge.Proofs.FockRosly.Braiding
import Canon.Bridge.Proofs.FockRosly.Restored
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.HighestDeformed
import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.RValue

/-!
# The braiding is that of the universal R-matrix

On `v ⊗ w`, with `v` killed by every `E i`, the braiding is the exchange times `q ^ (l, m)`: the
Cartan part of the R-matrix gives the form on the span of the roots and the central twist the
rest. So it is the braiding given by the universal R-matrix.

## Main results

* `Bridge.FockRosly.braidingMap_highest`: the value on highest vectors.
* `Bridge.FockRosly.isRMatrixBraiding`: the braiding is that of the universal R-matrix.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory
open scoped TensorProduct
open CartanMatrix (Generators)

set_option maxSynthPendingDepth 3

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep hadicPow IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing weightSpace mem_weightSpace)
open Canon (adicEval adicEval_apply adicSum adicSum_unique)
open Canon.FiniteType (EnvelopingPower leg)
open Canon.FiniteType.EnvelopingPower (tensorAction_leg_zero tensorAction_leg_one)
open Canon.FormalQuantumGroup
open Canon.FormalQuantumGroup.Classical (serreGen)

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A series each of whose coefficients multiplies a vector by that of `s` multiplies it by
`s`. -/
theorem adicEval_apply_of_coeff {A : Type*} [Ring A] [Algebra ℂ A] {P : Type*} [AddCommGroup P]
    [Module ℂ⟦X⟧ P] [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P]
    (ρ : A →ₐ[ℂ] Module.End ℂ⟦X⟧ P) {u : PowerSeries A} {s : ℂ⟦X⟧} {z : P}
    (h : ∀ N, ρ (coeff N u) z = C (coeff N s) • z) : adicEval ρ u z = s • z := by
  let _ : Module ℂ P := Module.compHom P (C (R := ℂ))
  have : IsScalarTower ℂ ℂ⟦X⟧ P :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  rw [adicEval_apply]
  refine ((Canon.map_adicSum (LinearMap.applyₗ z) _).trans
    (congrArg (adicSum ℂ _) (funext h))).trans (adicSum_unique _ fun N => ?_).symm
  obtain ⟨r, hr⟩ := (PowerSeries.X_pow_dvd_iff (n := N) (φ := s -
    ∑ m ∈ Finset.range N, PowerSeries.X ^ m * C (coeff m s))).2 fun m hm => by
      rw [map_sub, map_sum, Finset.sum_eq_single m, sub_eq_zero]
      · simp
      · intro j _ hj
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
        split_ifs <;> first | rfl | omega
      · simp [hm]
  refine ⟨r • z, ?_⟩
  rw [smul_smul, ← hr, sub_smul, Finset.sum_smul]
  simp only [smul_smul]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι] [Fintype ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)] {D : Canon.CartanDatum ι}
  (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ)) (hD : D.IsFiniteType)
  {R : PowerSeries (⨂[ℂ] _ : Fin 2, Free ι ℂ)}
  (τ : EnvelopingTrivialisation D (scaling B α))

omit [Fintype ι] in
/-- A series in two legs of symbols acts as its image acts through the restored actions. -/
theorem adicEval_pairLegs_restoredAction (M N : HadicWeightRep Λ B α)
    (u : PowerSeries (⨂[ℂ] _ : Fin 2, Free ι ℂ)) :
    adicEval (pairLegs (restoredAction hA τ M) (restoredAction hA τ N))
        (Canon.HAdic.extend (Canon.powerMap τ.series 2) u) =
      adicEval (pairLegs (symbolAction M) (symbolAction N)) u := by
  rw [adicEval_extend]
  congr 2
  refine PiTensorProduct.algHom_ext (Fin.forall_fin_two.2
    ⟨AlgHom.ext fun x => ?_, AlgHom.ext fun x => ?_⟩)
  · simp only [AlgHom.comp_apply, Canon.powerMap, Canon.tensorPowerLift_single, pairLegs_zero]
    rw [← Canon.legSeries, adicEval_pairLegs_legSeries_zero, adicEval_restoredAction_series]
  · simp only [AlgHom.comp_apply, Canon.powerMap, Canon.tensorPowerLift_single, pairLegs_one]
    rw [← Canon.legSeries, adicEval_pairLegs_legSeries_one, adicEval_restoredAction_series]

include hA hD τ in
/-- On `w ⊗ v`, with `v` killed by every `E i`, the R-matrix acts by the exponential of the
Cartan part. -/
theorem adicEval_rMatrix_tmul (hR : IsStandardRMatrix D.a (scaling B α) R)
    (M N : HadicWeightRep Λ B α) {l m : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (hE : ∀ i, M.E i v = 0) {w : N.M}
    (hw : w ∈ weightSpace N.H m) :
    adicEval (pairLegs (symbolAction N) (symbolAction M)) R (w ⊗ₜ v) =
      (hadicPow (B (rootPart B α D m) l) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  let _ : Module ℂ M.M := Module.compHom M.M (C (R := ℂ))
  let _ : Module ℂ N.M := Module.compHom N.M (C (R := ℂ))
  have tM : IsScalarTower ℂ ℂ⟦X⟧ M.M :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  have tN : IsScalarTower ℂ ℂ⟦X⟧ N.M :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  let ρM := (restoredAction hA τ M).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)
  let ρN := (restoredAction hA τ N).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)
  let πM : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M.M :=
    { toFun := fun x => (ρM x).restrictScalars ℂ
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => LinearMap.ext fun v => by
        simp only [map_smul, RingHom.id_apply, Canon.WeightRepresentation.endAlgebra_smul]
        rfl
      map_lie' := fun {x y} => LinearMap.ext fun v => by
        simp [LieHom.map_lie, LieRing.of_associative_ring_bracket] }
  let πN : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ N.M :=
    { toFun := fun x => (ρN x).restrictScalars ℂ
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => LinearMap.ext fun v => by
        simp only [map_smul, RingHom.id_apply, Canon.WeightRepresentation.endAlgebra_smul]
        rfl
      map_lie' := fun {x y} => LinearMap.ext fun v => by
        simp [LieHom.map_lie, LieRing.of_associative_ring_bracket] }
  let _ : LieRingModule (D.lieAlgebra ℂ) M.M := LieRingModule.compLieHom _ πM
  have : LieModule ℂ (D.lieAlgebra ℂ) M.M := LieModule.compLieHom _ πM
  have hσ : LieModule.toEnd ℂ (D.lieAlgebra ℂ) M.M = πM :=
    LieHom.ext fun x => LinearMap.ext fun v => rfl
  have hs : symbolMap τ.equiv = τ.series := AlgHom.ext fun x =>
    (τ.equiv_mk _).trans (Canon.HAdic.extend_apply_C _ _)
  let Q := (gramMatrix D.a (scaling B α))⁻¹
  have hQ : gramMatrix D.a (scaling B α) * Q = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hD (scaling B α))
  let φ : N.M ⊗[ℂ] M.M →ₗ[ℂ] N.M ⊗[ℂ⟦X⟧] M.M :=
    TensorProduct.mapOfCompatibleSMul ℂ⟦X⟧ ℂ ℂ N.M M.M
  let P := pairLegs (restoredAction hA τ N) (restoredAction hA τ M)
  have hφ : ∀ a z, φ (EnvelopingPower.tensorAction πN πM a z) = P a (φ z) := fun a => by
    have ha : a ∈ Algebra.adjoin ℂ
        (Set.range fun p : Fin 2 × D.lieAlgebra ℂ => leg (k := ℂ) p.1 p.2) := by
      rw [Canon.FiniteType.BraidedPair.adjoin_leg]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem _ hp =>
      obtain ⟨⟨i, x⟩, rfl⟩ := hp
      intro z
      refine LinearMap.congr_fun (f := φ ∘ₗ EnvelopingPower.tensorAction πN πM (leg i x))
        (g := (P (leg i x)).restrictScalars ℂ ∘ₗ φ) (TensorProduct.ext' fun a b => ?_) z
      match i with
      | 0 =>
        simp only [φ, LinearMap.comp_apply, tensorAction_leg_zero,
          LinearMap.restrictScalars_apply]
        rw [show P (leg (0 : Fin 2) x) = (ρN x).rTensor M.M from pairLegs_zero _ _ _]
        rfl
      | 1 =>
        simp only [φ, LinearMap.comp_apply, tensorAction_leg_one,
          LinearMap.restrictScalars_apply]
        rw [show P (leg (1 : Fin 2) x) = (ρM x).lTensor N.M from pairLegs_one _ _ _]
        rfl
    | algebraMap r =>
      intro z
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
      exact (algebraMap_smul ℂ⟦X⟧ r (φ z)).symm
    | add a b _ _ ha hb =>
      intro z
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | mul a b _ _ ha hb =>
      intro z
      simp only [map_mul, Module.End.mul_apply, ha, hb]
  rw [← adicEval_pairLegs_restoredAction hA τ N M R]
  refine adicEval_apply_of_coeff _ fun n => ?_
  have h := congrArg φ (tensorAction_coeff_transport_rMatrix (V := M.M) (ρ := πN)
    (lam := fun i => l (coroot B α i)) (v := v) (e := τ.equiv) hD
    (fun i => restoredAction_E_eq_zero hA τ M hD hv hE i)
    (fun i => by
      change restoredAction hA τ M _ v = C (l (coroot B α i)) • v
      exact (LinearMap.congr_fun (restoredAction_H hA τ M i) v).trans (mem_weightSpace.1 hv _))
    (fun i j n => by rw [hs]; exact (τ.coeff_series_weight i j n).1)
    (fun i j n => by rw [hs]; exact (τ.coeff_series_weight i j n).2)
    (fun i => by rw [hs]; exact τ.series_H i)
    (fun z => by rw [hs]; exact τ.equiv_mk z) hR hQ (u := w)
    (ν := fun i => m (coroot B α i))
    (fun i => by
      change restoredAction hA τ N _ w = C (m (coroot B α i)) • w
      exact (LinearMap.congr_fun (restoredAction_H hA τ N i) w).trans (mem_weightSpace.1 hw _)) n)
  rw [hσ, hs, hφ, map_smul, TensorProduct.mapOfCompatibleSMul_tmul] at h
  refine h.trans ?_
  rw [← algebraMap_smul ℂ⟦X⟧]
  congr 1
  show C _ = C (coeff n (rescale (B (rootPart B α D m) l) (exp ℂ)))
  rw [coeff_rescale, coeff_exp, form_rootPart, mul_comm (_ ^ n)]
  norm_num [Q]

include hA hD in
/-- On a highest vector first the braiding is `q ^ (l, m)` times the exchange. -/
theorem braidingMap_highest (hR : IsStandardRMatrix D.a (scaling B α) R)
    (M N : HadicWeightRep Λ B α) {l m : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (hE : ∀ i, M.E i v = 0) {w : N.M}
    (hw : w ∈ weightSpace N.H m) :
    braidingMap D R M N (v ⊗ₜ w) =
      (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  obtain ⟨τ⟩ := nonempty_envelopingTrivialisation (k := ℂ) (d := scaling B α) hD
    (scaling_mul_cartan hA)
  rw [braidingMap_tmul R M N v hw, M.K_apply _ l v hv, TensorProduct.tmul_smul, map_smul,
    adicEval_rMatrix_tmul hA hD τ hR M N hv hE hw, smul_smul, ← Units.val_mul,
    ← QuantumGroup.hadicPow_add]
  congr 3
  rw [pairing, pairing, (IsCartanForm.isSymm (B := B) (α := α)).eq m l, add_self_div_two,
    (IsCartanForm.isSymm (B := B) (α := α)).eq (centralPart B α D m) l, add_self_div_two,
    (IsCartanForm.isSymm (B := B) (α := α)).eq (rootPart B α D m) l, ← map_add, centralPart,
    LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel]

include hA hD in
/-- The braiding is that of the universal R-matrix. -/
theorem isRMatrixBraiding (hR : IsStandardRMatrix D.a (scaling B α) R) :
    let _ := braidedCategory (Λ := Λ) hA hD hR
    ∀ M N : HadicWeightRep Λ B α,
      QuantumGroup.HadicWeightRep.IsRMatrixBraiding (β_ M N).hom := fun M N =>
  ⟨fun _ _ _ _ hv hE hw => braidingMap_highest hA hD hR M N hv hE hw,
    fun i _ _ _ _ k hv hE hw =>
      QuantumGroup.HadicWeightRep.apply_pow_F_tmul_eq_comm_sum M N (braidingMap D R M N) i
        ((braidingMap_comm hA hD hR M N).2.2 i) hv (hE i)
        (fun _ _ hw' => braidingMap_highest hA hD hR M N hv hE hw') k hw⟩

end Bridge.FockRosly

end
