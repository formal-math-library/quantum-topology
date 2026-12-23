/-
Quantum observables modulo `ħ` and their local constancy on balls.
-/
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.Algebra.Homology.QuasiIsoReduction
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Interaction
import Canon.Lemmas.FieldTheory.LocalConstancy.InducedAction
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation
import Canon.Lemmas.FurtherNotions.ClassicalObservables.LInfinity

/-!
# Reduction of local constancy modulo `ħ`

The observables of a quantisation are a flat deformation of the classical ones.  So they are locally
constant on balls exactly when the classical ones are, and the actions of translations on them are
seen on the classical ones.

## Main results

* `BVTheory.QuantisationOf.IsObservablesAlgebra.isLocallyConstantOnBalls_iff`: local constancy on
  balls.
* `BVTheory.QuantisationOf.IsObservablesAlgebra.exists_isReduction`: the reduction.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace Set FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}

/-- **The quantum observables are locally constant on balls if and only if the classical ones
are**, for each quantisation of an interaction `S`. -/
theorem QuantisationOf.IsObservablesAlgebra.isLocallyConstantOnBalls_iff {S : Jet T.bundle}
    {I : QuantisationOf G S} (hF : I.IsObservablesAlgebra F e mul d)
    (hS : T.IsClassicalInteraction S)
    {F' : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T.bundle} {dcl : Jet T.bundle → Jet T.bundle}
    (hF' : F'.IsAlgebraOfElements e'
      (fun U p => {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O})
      (observableOne T.bundle) observableMul dcl)
    (hdcl : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p O,
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O →
        T.IsDifferentialFor S O (dcl O)) :
    F.IsLocallyConstantOnBalls ↔ F'.IsLocallyConstantOnBalls := by
  obtain ⟨π, hπ⟩ := FurtherTheory.QuantumObservables.flatDeformation hF.toIsAlgebraOfElements
    hF.isObservableOperations.1 hF.isObservableOperations.2 hS
  have hr := hπ.isReductionModHbar
  have hcl' : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p a,
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p (e' U p a) :=
    fun U p a => (hF'.range_eq U p).subset ⟨a, rfl⟩
  choose ρ hρ using fun (U : Opens (EuclideanSpace ℝ (Fin n))) p (a : (F.obj U).X p) =>
    (hF'.range_eq U p).superset ((hr.range_eq U p).subset ⟨a, rfl⟩)
  let r : ∀ U p, (F.obj U).X p →+ (F'.obj U).X p := fun U p =>
    AddMonoidHom.mk' (ρ U p) fun a b => hF'.injective U p (by rw [map_add, hρ, hρ, hρ, map_add])
  have hX : ∀ U p (a : (F.obj U).X p), (PowerSeries.X : PowerSeries ℝ) • a = 0 → a = 0 :=
    fun U p a ha => hF.injective U p <| by
      have h0 : (PowerSeries.X : PowerSeries ℝ) ^ 1 • e U p a = 0 := by
        rw [pow_one, ← map_smul, ha, map_zero]
      rw [map_zero]
      exact funext fun b => (QuantumSeries.X_pow_smul_add 1 b.1 b.2 _).symm.trans (congrFun h0 _)
  have hr0 : ∀ U p a, r U p a = 0 ↔ ∃ b, a = (PowerSeries.X : PowerSeries ℝ) • b := fun U p a => by
    rw [← hr.eq_zero_iff U p a, ← hρ U p a, ← (hF'.injective U p).eq_iff, map_zero]
    rfl
  have hrs : ∀ U p, Function.Surjective (r U p) := fun U p b => by
    obtain ⟨a, ha⟩ := (hr.range_eq U p).superset (hcl' U p b)
    exact ⟨a, hF'.injective U p ((hρ U p a).trans ha)⟩
  have hrd : ∀ U p q a, (F'.obj U).d p q (r U p a) = r U q ((F.obj U).d p q a) := fun U p q a => by
    by_cases hpq : p + 1 = q
    · subst hpq
      have hA := hdcl U p _ (hcl' U p (r U p a))
      rw [← hF'.map_d, show e' U p (r U p a) = π U p a from hρ U p a] at hA
      have hB := hr.map_d U p a
      rw [← show e' U (p + 1) (r U (p + 1) _) = _ from hρ U (p + 1) _] at hB
      exact hF'.injective U _ (funext fun k => ((hcl' U _ _).isDistribution k).ext_testKernel
        ((hcl' U _ _).isDistribution k) ((hcl' U _ _).hasCompactSupportIn k).isCompact_distSupport
        ((hcl' U _ _).hasCompactSupportIn k).isCompact_distSupport
        fun w hw => (hA k w hw).trans (hB k w hw).symm)
    · rw [HomologicalComplex.shape _ _ _ hpq, HomologicalComplex.shape _ _ _ hpq]
      exact (map_zero _).symm
  have hrf : ∀ {U V} (h : U ≤ V) p a, (F'.extend h).f p (r U p a) = r V p ((F.extend h).f p a) :=
    fun h p a => hF'.injective _ _ (by
      rw [hF'.map_extend]
      exact (hρ _ _ _).trans ((hr.map_extend h p a).symm.trans (hρ _ _ _).symm))
  refine forall₄_congr fun c c' s s' => forall₃_congr fun hs hs' hle => ⟨fun _ => ?_, fun _ => ?_⟩
  · exact CochainComplex.quasiIso_of_reduction (φ := F.extend hle) (r _) (r _) (hrs _) (hrs _)
      (hr0 _) (hr0 _) (hX _) (hX _) (hrd _) (hrd _) (hrf hle)
  · exact CochainComplex.quasiIso_of_quasiIso_reduction (φ' := F'.extend hle)
      (hπ.isAdicComplete _) (hπ.isAdicComplete _) (r _) (r _) (hrs _) (hrs _) (hr0 _) (hr0 _)
      (hX _) (hX _) (hrd _) (hrd _) (hrf hle)

/-- **The quantum observables reduce to the classical ones**, for each quantisation of an
interaction `S`; a coefficient of order zero in `ħ` that vanishes at all scales reduces to zero. -/
theorem QuantisationOf.IsObservablesAlgebra.exists_isReduction {S : Jet T.bundle}
    {I : QuantisationOf G S} (hF : I.IsObservablesAlgebra F e mul d)
    (hS : T.IsClassicalInteraction S) :
    ∃ π, IsReduction T.differential F (fun U p =>
        {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
          φ = fun a => ψ (e U p a)}) π ∧
      ∀ U p a k, e U p a (0, k) = 0 → π U p a k = 0 := by
  obtain ⟨π, hπ⟩ := FurtherTheory.QuantumObservables.flatDeformation hF.toIsAlgebraOfElements
    hF.isObservableOperations.1 hF.isObservableOperations.2 hS
  have hr := hπ.isReductionModHbar
  have hmem : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p a, I.IsObservable U p (e U p a).family :=
    fun U p a => (hF.range_eq U p).subset ⟨a, rfl⟩
  have hcl : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p a,
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p (π U p a) :=
    fun U p a => (hr.range_eq U p).subset ⟨a, rfl⟩
  have hlim := fun (U : Opens (EuclideanSpace ℝ (Fin n))) p (O : QuantumSeries G)
    (hO : I.IsObservable U p O.family) => I.exists_isClassicalLimit (fun _ => G.exists_isWithin)
      U.isOpen hO
  have hπe : ∀ U p a, π U p a = I.limitOf (e U p a) := fun U p a =>
    (I.limitOf_eq (hcl U p a) (hr.isClassicalLimit U p a)).symm
  have hd : ∀ U p a, π U (p + 1) ((F.obj U).d p (p + 1) a) = T.differentialWith S (π U p a) :=
    fun U p a => funext fun k =>
      have h := hS.differentialWith_mem U.isOpen (hcl U p a)
      ((hcl U _ _).isDistribution k).ext_testKernel (h.isDistribution k)
        ((hcl U _ _).hasCompactSupportIn k).isCompact_distSupport
        (h.hasCompactSupportIn k).isCompact_distSupport
        fun w hw => (hr.map_d U p a k w hw).trans (T.differentialWith_apply S _ hw.1).symm
  refine ⟨π, ⟨hr.range_eq, fun U p c a => ?_, fun {U V p q} D {a} ha => ?_, fun U p a h0 => ?_,
    hr.map_extend, hr.map_mul, fun p s => ⟨fun O => observableValue univ s (I.limitOf O),
      ⟨?_, ?_, ?_⟩, funext fun a => congrArg _ (hπe ⊤ p a)⟩, fun p B hB hb => ?_⟩,
    fun U p a k h => ?_⟩
  · rw [hr.map_smul, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    rfl
  · obtain ⟨b, rfl⟩ := (hr.eq_zero_iff U p a).1 ha
    exact (hr.eq_zero_iff V q _).2 ⟨D b, D.map_smul _ b⟩
  · rw [hd]
    exact hS.isHamiltonianDifferential.linear_part U.isOpen (hcl U p a) h0
  · exact fun O hO O' hO' => (congrArg _ (I.limitOf_add (U := ⊤) hlim hO hO')).trans
      (observableValue_add isOpen_univ s (I.limitOf_spec (U := ⊤) hlim hO).1
        (I.limitOf_spec (U := ⊤) hlim hO').1)
  · intro c O hO
    have hc : c • O = PowerSeries.C c • O := by
      funext b Φ w
      rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      rfl
    have hl := I.limitOf_smul (U := ⊤) hlim (PowerSeries.C c) hO
    rw [← hc, PowerSeries.constantCoeff_C] at hl
    exact (congrArg _ hl).trans
      (observableValue_smul isOpen_univ s c (I.limitOf_spec (U := ⊤) hlim hO).1)
  · intro B hB hb
    have he : e ⊤ p '' (e ⊤ p ⁻¹' B) = B :=
      image_preimage_eq_of_subset (hB.trans (hF.range_eq ⊤ p).superset)
    obtain ⟨c, hc⟩ := hr.isScalarlyBounded_image ⊤ p (e ⊤ p ⁻¹' B) (he.symm ▸ hb) s
    refine ⟨c, fun O hO => ?_⟩
    obtain ⟨a, ha, rfl⟩ := he.superset hO
    exact (congrArg (|observableValue univ s ·|) (hπe ⊤ p a)).symm.trans_le (hc _ ⟨a, ha, rfl⟩)
  · obtain ⟨A, hA, rfl⟩ := hr.exists_bounded_lift ⊤ p B hB hb
    refine ⟨A, ?_, rfl⟩
    rintro ⟨_, ψ, hψ, rfl⟩
    obtain ⟨c, hc⟩ := hψ.2.2 _ (by rintro _ ⟨a, -, rfl⟩; exact hmem ⊤ p a) hA
    exact ⟨c, fun a ha => hc _ ⟨a, ha, rfl⟩⟩
  · rw [hπe]
    exact I.limitOf_apply_eq_zero hlim (hmem U p a) h

namespace Quantisation

variable (I : Quantisation G)

/-- The quantum observables are locally constant on balls if and only if the classical ones are. -/
theorem isLocallyConstantOnBalls_iff (hF : I.IsObservablesAlgebra F e mul d)
    {F' : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T.bundle} {dcl : Jet T.bundle → Jet T.bundle}
    (hF' : F'.IsAlgebraOfElements e'
      (fun U p => {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O})
      (observableOne T.bundle) observableMul dcl)
    (hdcl : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) p O,
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O →
        T.IsObservableDifferential O (dcl O)) :
    F.IsLocallyConstantOnBalls ↔ F'.IsLocallyConstantOnBalls :=
  (I.isObservablesAlgebra_iff.1 hF).isLocallyConstantOnBalls_iff T.isClassicalInteraction hF' hdcl

end Quantisation

end BVTheory
