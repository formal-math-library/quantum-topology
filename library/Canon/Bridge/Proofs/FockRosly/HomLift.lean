import Canon.Bridge.Proofs.FockRosly.CentralTwist
import Canon.Bridge.Proofs.FockRosly.InvariantLift
import Canon.Bridge.Proofs.FockRosly.Restored
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightShift
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Lifting morphisms of classical limits

With an isomorphism `U_ħ ≅ U(𝔤)⟦ħ⟧` that is the identity modulo `ħ`, the `E i` and `F i` act as
the `e i` and `f i` modulo `ħ`, and every linear map of weight representations that is a morphism
modulo `ħ` is congruent modulo `ħ` to a morphism.

## Main results

* `Bridge.FockRosly.exists_trivialisation`: the isomorphism.
* `Bridge.FockRosly.exists_hom_lift`: the morphism.
* `Bridge.FockRosly.bijective_of_inverse_mod_X`: a map invertible modulo `ħ` is bijective.
-/

noncomputable section

open PowerSeries CategoryTheory
open CartanMatrix (Generators)

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep IsCartanForm)
open QuantumGroup.HadicWeightRep (weightSpace mem_weightSpace ext_of_iSup_weightSpace)
open Canon (adicEval adicEval_intertwine)
open Canon.FormalQuantumGroup
open Canon.FormalQuantumGroup.Classical (serreGen envelopingEquiv)

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)] {D : Canon.CartanDatum ι}

/-- A series acts as its constant term modulo `ħ`. -/
theorem exists_adicEval_apply_eq {A : Type*} [Ring A] [Algebra ℂ A] {P : Type*} [AddCommGroup P]
    [Module ℂ⟦X⟧ P] [Module.Free ℂ⟦X⟧ P] [Module.Finite ℂ⟦X⟧ P]
    (ρ : A →ₐ[ℂ] Module.End ℂ⟦X⟧ P) (u : PowerSeries A) (v : P) :
    ∃ w : P, adicEval ρ u v = ρ (constantCoeff u) v + (PowerSeries.X : ℂ⟦X⟧) • w := by
  obtain ⟨r, hr⟩ := Canon.adicSum_spec (k := ℂ) (fun m => ρ (PowerSeries.coeff m u)) 1
  refine ⟨r v, ?_⟩
  rw [Canon.adicEval_apply, sub_eq_iff_eq_add.1 hr]
  simp [add_comm]

variable (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ)) (hD : D.IsFiniteType)

include hA hD in
/-- There is an isomorphism that is the identity modulo `ħ`. -/
theorem exists_trivialisation : ∃ τ : EnvelopingTrivialisation D (scaling B α),
    ∀ x, constantCoeff (τ.series x) = envelopingEquiv D ℂ (Classical.mk D.a ℂ x) := by
  obtain ⟨s, e, he, h0, hH, -, -⟩ := exists_envelopingEquiv (k := ℂ) (d := scaling B α) hD
    (scaling_mul_cartan hA)
  exact ⟨⟨s, e, he, hH⟩, h0⟩

variable (τ : EnvelopingTrivialisation D (scaling B α))
  (hτ : ∀ x, constantCoeff (τ.series x) = envelopingEquiv D ℂ (Classical.mk D.a ℂ x))

include hτ in
/-- Modulo `ħ` the operator `E i` is the action of `e i`. -/
theorem exists_E_eq_restoredAction (M : HadicWeightRep Λ B α) (i : ι) (v : M.M) :
    ∃ w : M.M, M.E i v =
      restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.E i))) v +
        (PowerSeries.X : ℂ⟦X⟧) • w := by
  obtain ⟨w, hw⟩ := exists_adicEval_apply_eq (restoredAction hA τ M) (τ.series (freeE i)) v
  refine ⟨w, ?_⟩
  rw [adicEval_restoredAction_series, symbolAction_E, hτ] at hw
  rwa [show Classical.mk D.a ℂ (freeE i) = Classical.E D.a ℂ i from rfl,
    Classical.envelopingEquiv_E] at hw

include hτ in
/-- Modulo `ħ` the operator `F i` is the action of `f i`. -/
theorem exists_F_eq_restoredAction (M : HadicWeightRep Λ B α) (i : ι) (v : M.M) :
    ∃ w : M.M, M.F i v =
      restoredAction hA τ M (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (Generators.F i))) v +
        (PowerSeries.X : ℂ⟦X⟧) • w := by
  obtain ⟨w, hw⟩ := exists_adicEval_apply_eq (restoredAction hA τ M) (τ.series (freeF i)) v
  refine ⟨w, ?_⟩
  rw [adicEval_restoredAction_series, symbolAction_F, hτ] at hw
  rwa [show Classical.mk D.a ℂ (freeF i) = Classical.F D.a ℂ i from rfl,
    Classical.envelopingEquiv_F] at hw

/-- A linear map that preserves the weights modulo `ħ` is congruent to one that preserves them. -/
theorem exists_weight_preserving (M N : HadicWeightRep Λ B α) (f : M.M →ₗ[ℂ⟦X⟧] N.M)
    (hH : ∀ x v, ∃ w : N.M, f (M.H x v) = N.H x (f v) + (PowerSeries.X : ℂ⟦X⟧) • w) :
    ∃ g : M.M →ₗ[ℂ⟦X⟧] N.M, (∀ x, g ∘ₗ M.H x = N.H x ∘ₗ g) ∧
      ∀ v, ∃ w : N.M, g v = f v + (PowerSeries.X : ℂ⟦X⟧) • w := by
  classical
  set S : Submodule ℂ⟦X⟧ N.M :=
    LinearMap.range (LinearMap.lsmul ℂ⟦X⟧ N.M (PowerSeries.X : ℂ⟦X⟧))
  have hS : ∀ x, S ≤ S.comap (N.H x) := by
    rintro x _ ⟨p, rfl⟩
    exact ⟨N.H x p, by simp⟩
  let H' : 𝔥 → Module.End ℂ⟦X⟧ (N.M ⧸ S) := fun x => S.mapQ S (N.H x) (hS x)
  let g : M.M →ₗ[ℂ⟦X⟧] N.M :=
    (DirectSum.toModule ℂ⟦X⟧ _ _ fun μ =>
        (weightSpace N.H μ).projection _ (isCompl_weightSpace N μ) ∘ₗ f ∘ₗ
          (weightSpace M.H μ).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace M.H))
        (isInternal_weightSpace M)).symm.toLinearMap
  have hg : ∀ μ, ∀ v ∈ weightSpace M.H μ,
      g v = (weightSpace N.H μ).projection _ (isCompl_weightSpace N μ) (f v) := fun μ v hv => by
    have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace M.H))
        (isInternal_weightSpace M)).symm v =
        DirectSum.lof ℂ⟦X⟧ _ (fun ν => weightSpace M.H ν) μ ⟨v, hv⟩ := by
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      exact (DirectSum.coeLinearMap_of (weightSpace M.H) μ ⟨v, hv⟩).symm
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof,
      Submodule.subtype_apply]
  have hwt : ∀ μ, ∀ v ∈ weightSpace M.H μ, g v ∈ weightSpace N.H μ := fun μ v hv => by
    rw [hg μ v hv]
    exact Submodule.projection_apply_mem _ _
  refine ⟨g, fun x => ext_of_iSup_weightSpace M.iSup_weightSpace fun μ v hv => ?_, ?_⟩
  · change g (M.H x v) = N.H x (g v)
    rw [mem_weightSpace.1 hv x, map_smul, mem_weightSpace.1 (hwt μ v hv) x]
  have key : S.mkQ ∘ₗ g = S.mkQ ∘ₗ f := by
    refine ext_of_iSup_weightSpace M.iSup_weightSpace fun μ v hv => ?_
    have hfv : S.mkQ (f v) ∈ weightSpace H' μ := mem_weightSpace.2 fun x => by
      obtain ⟨w, hw⟩ := hH x v
      rw [mem_weightSpace.1 hv x, map_smul] at hw
      change S.mkQ (N.H x (f v)) = C (μ x) • S.mkQ (f v)
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hw,
        sub_add_cancel_left]
      exact neg_mem ⟨w, rfl⟩
    have hmap : ∀ ν, ∀ z ∈ weightSpace N.H ν, S.mkQ z ∈ weightSpace H' ν := fun ν z hz =>
      mem_weightSpace.2 fun x => by
        change S.mkQ (N.H x z) = _
        rw [mem_weightSpace.1 hz x, map_smul]
    have hrest : f v - g v ∈ ⨆ ν ≠ μ, weightSpace N.H ν := by
      rw [hg μ v hv, ← Submodule.projection_apply_eq_zero_iff (isCompl_weightSpace N μ), map_sub,
        Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _), sub_self]
    have h1 : S.mkQ (f v - g v) ∈ ⨆ ν ≠ μ, weightSpace H' ν := by
      have hle : (⨆ ν ≠ μ, weightSpace N.H ν).map S.mkQ ≤ ⨆ ν ≠ μ, weightSpace H' ν := by
        simp only [Submodule.map_iSup]
        exact iSup₂_mono fun ν _ => Submodule.map_le_iff_le_comap.2 fun z hz => hmap ν z hz
      exact hle (Submodule.mem_map_of_mem hrest)
    have h2 : S.mkQ (f v - g v) ∈ weightSpace H' μ := by
      rw [map_sub]
      exact sub_mem hfv (hmap μ _ (hwt μ v hv))
    have h0 := Submodule.disjoint_def.1
      (QuantumGroup.HadicWeightRep.iSupIndep_weightSpace H' μ) _ h2 h1
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  intro v
  obtain ⟨w, hw⟩ := (Submodule.Quotient.eq S).1 (LinearMap.congr_fun key v)
  exact ⟨w, by rw [← sub_eq_iff_eq_add', ← hw, LinearMap.lsmul_apply]⟩

variable [Fintype ι]

include hA hD hτ in
/-- **Lifting morphisms.** A linear map that is a morphism modulo `ħ` is congruent modulo `ħ` to
a morphism. -/
theorem exists_hom_lift (M N : HadicWeightRep Λ B α) (f : M.M →ₗ[ℂ⟦X⟧] N.M)
    (hH : ∀ x v, ∃ w : N.M, f (M.H x v) = N.H x (f v) + (PowerSeries.X : ℂ⟦X⟧) • w)
    (hE : ∀ i v, ∃ w : N.M, f (M.E i v) = N.E i (f v) + (PowerSeries.X : ℂ⟦X⟧) • w)
    (hF : ∀ i v, ∃ w : N.M, f (M.F i v) = N.F i (f v) + (PowerSeries.X : ℂ⟦X⟧) • w) :
    ∃ g : M ⟶ N, ∀ v, ∃ w : N.M, g.hom v = f v + (PowerSeries.X : ℂ⟦X⟧) • w := by
  have := Canon.SerreAlgebra.finiteDimensional (k := ℂ) hD
  have := Canon.SerreAlgebra.isKilling (k := ℂ) hD
  obtain ⟨g₀, hg₀H, hg₀⟩ := exists_weight_preserving M N f hH
  set ρM := restoredAction hA τ M
  set ρN := restoredAction hA τ N
  -- the actions agree with the restored ones modulo `ħ`
  let S₀ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :=
    { carrier := {u | ∀ v, ∃ w : N.M, g₀ (ρM u v) = ρN u (g₀ v) + (PowerSeries.X : ℂ⟦X⟧) • w}
      mul_mem' := fun {a b} ha hb v => by
        obtain ⟨w, hw⟩ := ha (ρM b v)
        obtain ⟨w', hw'⟩ := hb v
        exact ⟨w + ρN a w', by
          rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hw, hw', map_add,
            map_smul, smul_add]
          abel⟩
      add_mem' := fun {a b} ha hb v => by
        obtain ⟨w, hw⟩ := ha v
        obtain ⟨w', hw'⟩ := hb v
        exact ⟨w + w', by
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hw, hw',
            smul_add]
          abel⟩
      algebraMap_mem' := fun c v => ⟨0, by
        rw [AlgHom.commutes, AlgHom.commutes, smul_zero, add_zero]
        exact map_smul g₀ (C c) v⟩ }
  have hgen : ∀ (X₁ : Module.End ℂ⟦X⟧ M.M) (X₂ : Module.End ℂ⟦X⟧ N.M) (u : _),
      (∀ v, ∃ w, f (X₁ v) = X₂ (f v) + (PowerSeries.X : ℂ⟦X⟧) • w) →
      (∀ v, ∃ w, X₁ v = ρM u v + (PowerSeries.X : ℂ⟦X⟧) • w) →
      (∀ v, ∃ w, X₂ v = ρN u v + (PowerSeries.X : ℂ⟦X⟧) • w) → u ∈ S₀ := by
    intro X₁ X₂ u h₁ h₂ h₃ v
    obtain ⟨a, ha⟩ := h₁ v
    obtain ⟨b, hb⟩ := h₂ v
    obtain ⟨c, hc⟩ := hg₀ (ρM u v)
    obtain ⟨d, hd⟩ := h₃ (f v)
    obtain ⟨e, he⟩ := hg₀ v
    refine ⟨c + a + d - f b - ρN u e, ?_⟩
    rw [he, map_add, map_smul, hc, eq_sub_iff_add_eq.2 hb.symm, map_sub, map_smul, ha, hd]
    simp only [smul_add, smul_sub]
    abel
  have htop : S₀ = ⊤ := Classical.enveloping_eq_top S₀
    (fun i => hgen (M.E i) (N.E i) _ (hE i) (exists_E_eq_restoredAction hA τ hτ M i)
      (exists_E_eq_restoredAction hA τ hτ N i))
    (fun i => hgen (M.F i) (N.F i) _ (hF i) (exists_F_eq_restoredAction hA τ hτ M i)
      (exists_F_eq_restoredAction hA τ hτ N i))
  -- the maps that commute with the centre, and the adjoint action on them
  let Δ : 𝔥 → Module.End ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M) := fun x =>
    LinearMap.llcomp ℂ⟦X⟧ M.M N.M N.M (N.H x) - LinearMap.lcomp ℂ⟦X⟧ N.M (M.H x)
  let L₀ : Submodule ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M) :=
    ⨅ x ∈ {x : 𝔥 | ∀ i, α i x = 0}, LinearMap.ker (Δ x)
  have hmem : ∀ {l : M.M →ₗ[ℂ⟦X⟧] N.M},
      l ∈ L₀ ↔ ∀ x : 𝔥, (∀ i, α i x = 0) → N.H x ∘ₗ l = l ∘ₗ M.H x := fun {l} => by
    simp [L₀, Δ, Submodule.mem_iInf, sub_eq_zero, LinearMap.llcomp_apply',
      LinearMap.lcomp_apply']
  let ad : D.lieAlgebra ℂ → Module.End ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M) := fun a =>
    LinearMap.llcomp ℂ⟦X⟧ M.M N.M N.M (ρN (UniversalEnvelopingAlgebra.ι ℂ a)) -
      LinearMap.lcomp ℂ⟦X⟧ N.M (ρM (UniversalEnvelopingAlgebra.ι ℂ a))
  have had : ∀ a l v, ad a l v = ρN (UniversalEnvelopingAlgebra.ι ℂ a) (l v) -
      l (ρM (UniversalEnvelopingAlgebra.ι ℂ a) v) := fun a l v => rfl
  have hstab : ∀ a, ∀ l ∈ L₀, ad a l ∈ L₀ := fun a l hl => hmem.2 fun x hx =>
    LinearMap.ext fun v => by
      have hN := LinearMap.congr_fun
        (commute_H_restoredAction hA τ N hx (UniversalEnvelopingAlgebra.ι ℂ a)).eq
      have hM := LinearMap.congr_fun
        (commute_H_restoredAction hA τ M hx (UniversalEnvelopingAlgebra.ι ℂ a)).eq
      simp only [Module.End.mul_apply] at hN hM
      have hl' := fun u => LinearMap.congr_fun (hmem.1 hl x hx) u
      simp only [LinearMap.comp_apply] at hl' ⊢
      rw [had, had, map_sub, hN, hl', hl', hM]
  let act : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ⟦X⟧ L₀ :=
    { toFun := fun a => (ad a).restrict (hstab a)
      map_add' := fun a b => LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun v => by
        simp only [LinearMap.add_apply, LinearMap.coe_restrict_apply, Submodule.coe_add, had,
          map_add]
        abel)
      map_smul' := fun r a => LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun v => by
        simp only [LinearMap.coe_restrict_apply, RingHom.id_apply, had, map_smul,
          Canon.WeightRepresentation.endAlgebra_smul, LinearMap.smul_apply, SetLike.val_smul,
          smul_sub])
      map_lie' := fun {a b} => LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun v => by
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
          LinearMap.coe_restrict_apply, AddSubgroupClass.coe_sub, had, map_sub, restoredAction_lie,
          ρM, ρN]
        abel) }
  have hg₀mem : g₀ ∈ L₀ := hmem.2 fun x _ => (hg₀H x).symm
  have : Module.IsTorsionFree ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M) := inferInstance
  obtain ⟨g, hginv, l, hl⟩ := exists_invariant_lift act (f := ⟨g₀, hg₀mem⟩) fun a => by
    have hv : ∀ v, ∃ w, ad a g₀ v = (PowerSeries.X : ℂ⟦X⟧) • w := fun v => by
      have hu : UniversalEnvelopingAlgebra.ι ℂ a ∈ S₀ := htop ▸ Algebra.mem_top
      obtain ⟨w, hw⟩ := hu v
      exact ⟨-w, by rw [had, hw, sub_add_cancel_left, smul_neg]⟩
    choose w hw using hv
    let l : M.M →ₗ[ℂ⟦X⟧] N.M :=
      { toFun := w
        map_add' := fun u v => smul_right_injective N.M (PowerSeries.X_ne_zero (R := ℂ)) (by
          simp only [smul_add, ← hw, map_add])
        map_smul' := fun r v => smul_right_injective N.M (PowerSeries.X_ne_zero (R := ℂ)) (by
          simp only [RingHom.id_apply, smul_comm _ r, ← hw, map_smul]) }
    refine ⟨⟨l, hmem.2 fun x hx => LinearMap.ext fun v =>
      smul_right_injective N.M (PowerSeries.X_ne_zero (R := ℂ)) ?_⟩,
      Subtype.ext (LinearMap.ext fun v => hw v)⟩
    simp only [l, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul, ← hw]
    exact LinearMap.congr_fun (hmem.1 (hstab a g₀ hg₀mem) x hx) v
  have hU : ∀ u, g.1 ∘ₗ ρM u = ρN u ∘ₗ g.1 := by
    have hI : Canon.WeightRepresentation.intertwiner g.1 ρM ρN = ⊤ := by
      have hι : ∀ a, g.1 ∘ₗ ρM (UniversalEnvelopingAlgebra.ι ℂ a) =
          ρN (UniversalEnvelopingAlgebra.ι ℂ a) ∘ₗ g.1 := fun a => LinearMap.ext fun v => by
        have := LinearMap.congr_fun (congrArg Subtype.val (hginv a)) v
        simp only [LinearMap.coe_restrict_apply, act, LieHom.coe_mk, had, ZeroMemClass.coe_zero,
          LinearMap.zero_apply, sub_eq_zero] at this
        exact this.symm
      exact Classical.enveloping_eq_top _ (fun i => hι _) fun i => hι _
    exact fun u => (hI.symm ▸ Algebra.mem_top : u ∈ Canon.WeightRepresentation.intertwiner g.1
      ρM ρN)
  have hsym : ∀ a, g.1 ∘ₗ symbolAction M a = symbolAction N a ∘ₗ g.1 := fun a => by
    rw [← adicEval_restoredAction_series hA τ M a, ← adicEval_restoredAction_series hA τ N a]
    exact adicEval_intertwine ρM ρN g.1 hU _
  refine ⟨⟨g.1, fun x => ?_, fun i => ?_, fun i => ?_⟩, fun v => ?_⟩
  · obtain ⟨c, hc⟩ := exists_coroot_combination hA hD x
    have hx : x = (x - ∑ i, c i • coroot B α i) + ∑ i, c i • coroot B α i :=
      (sub_add_cancel _ _).symm
    rw [hx, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp,
      (hmem.1 g.2 _ hc), map_sum, map_sum]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, map_smulₛₗ,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := LinearMap.congr_fun (hsym (freeH i)) v
    simp only [symbolAction_H, LinearMap.comp_apply] at this
    rw [this, RingHom.id_apply]
  · simpa only [symbolAction_E] using hsym (freeE i)
  · simpa only [symbolAction_F] using hsym (freeF i)
  · obtain ⟨w, hw⟩ := hg₀ v
    refine ⟨w + l.1 v, ?_⟩
    have := LinearMap.congr_fun (congrArg Subtype.val hl) v
    simp only [AddSubgroupClass.coe_sub, LinearMap.sub_apply, SetLike.val_smul,
      LinearMap.smul_apply, sub_eq_iff_eq_add] at this
    rw [this, hw, smul_add]
    abel

/-- An endomorphism of a finite module over `ℂ⟦X⟧` that is the identity modulo `ħ` is onto. -/
theorem surjective_of_id_mod_X {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    [Module.Finite ℂ⟦X⟧ P] (e : P →ₗ[ℂ⟦X⟧] P)
    (he : ∀ v, ∃ w, e v = v + (PowerSeries.X : ℂ⟦X⟧) • w) : Function.Surjective e := by
  have hI : Ideal.span {(PowerSeries.X : ℂ⟦X⟧)} ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, PowerSeries.maximalIdeal_eq_span_X]
  refine LinearMap.range_eq_top.1 (top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot
    Module.Finite.fg_top hI fun v _ => ?_))
  obtain ⟨w, hw⟩ := he v
  refine Submodule.mem_sup.2 ⟨e v, LinearMap.mem_range_self e v,
    (PowerSeries.X : ℂ⟦X⟧) • -w,
    Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top, ?_⟩
  rw [hw, smul_neg, add_neg_cancel_right]

/-- A linear map between finite free modules over `ℂ⟦X⟧` that has an inverse modulo `ħ` is
bijective. -/
theorem bijective_of_inverse_mod_X {P Q : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    [Module.Finite ℂ⟦X⟧ P] [AddCommGroup Q] [Module ℂ⟦X⟧ Q] [Module.Finite ℂ⟦X⟧ Q]
    (f : P →ₗ[ℂ⟦X⟧] Q) (g : Q →ₗ[ℂ⟦X⟧] P)
    (h₁ : ∀ v, ∃ w, g (f v) = v + (PowerSeries.X : ℂ⟦X⟧) • w)
    (h₂ : ∀ v, ∃ w, f (g v) = v + (PowerSeries.X : ℂ⟦X⟧) • w) : Function.Bijective f := by
  have hgf := surjective_of_id_mod_X (g ∘ₗ f) h₁
  exact ⟨Function.Injective.of_comp
      (OrzechProperty.injective_of_surjective_endomorphism _ hgf),
    Function.Surjective.of_comp (surjective_of_id_mod_X (f ∘ₗ g) h₂)⟩

end Bridge.FockRosly

end
