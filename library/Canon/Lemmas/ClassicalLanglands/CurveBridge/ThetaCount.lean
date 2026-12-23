import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalRoot
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.General

/-!
# The number of theta characteristics

On a smooth projective connected curve of genus `g` over an algebraically closed field of
characteristic zero the line bundles squaring to the canonical bundle fall into `2 ^ (2g)`
isomorphism classes, one for each half of the canonical class.

## Main results

* `CurveBridge.exists_thetaCharacteristics`, `CurveBridge.exists_thetaCharacteristics_cohomology`.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- **There are `2 ^ (2g)` classes of line bundles squaring to the canonical bundle.** -/
theorem exists_thetaCharacteristics [CharZero k] :
    letI := functionFieldAlgebra f
    ∃ L : Fin (2 ^ (2 * CurveField.genus k X.functionField)) → X.Modules,
      (∀ i, Scheme.Modules.IsLocallyFreeOfRank 1 (L i) ∧
        Nonempty (Scheme.Modules.tensorObj (L i) (L i) ≅ Scheme.canonicalBundle f)) ∧
      (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧
      ∀ M : X.Modules, Scheme.Modules.IsLocallyFreeOfRank 1 M →
        Nonempty (Scheme.Modules.tensorObj M M ≅ Scheme.canonicalBundle f) →
          ∃ i, Nonempty (M ≅ L i) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let K := X.functionField
  obtain ⟨η, hη, ω, hω, hωD⟩ := exists_isDivisorOf_canonicalBundle f
  have hωL := hasLineFrames_canonicalBundle f
  let T := CurveField.halves (CurveField.formDivisor η : CurveField.DivisorClass k K)
  have hcard : Nat.card T = 2 ^ (2 * CurveField.genus k K) :=
    CurveField.natCard_halves_formDivisor hη
  have : Finite T := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ two_ne_zero)
  let e : Fin (2 ^ (2 * CurveField.genus k K)) ≃ T := (Finite.equivFinOfCardEq hcard).symm
  choose D hD using fun i ↦ QuotientAddGroup.mk_surjective (e i).1
  have hlines := fun i ↦ exists_isDivisorOf_divisorFamily f (D i)
  choose hL v hv hvD using hlines
  -- Isomorphic line bundles have linearly equivalent divisors.
  have key : ∀ {M N : X.Modules}, HasLineFrames M → HasLineFrames N → (M ≅ N) →
      ∀ {v : GenericFibre M} {w : GenericFibre N} {A B : Place k K →₀ ℤ}, v ≠ 0 → w ≠ 0 →
      IsDivisorOf f M v A → IsDivisorOf f N w B →
      (A : CurveField.DivisorClass k K) = B := by
    intro M N hM hN φ v w A B hv hw hA hB
    obtain ⟨g, hg⟩ := exists_smul_eq_of_finrank_eq_one hN.finrank_eq_one
      ((fibreEquiv φ).map_ne_zero_iff.2 hv) w
    have hg0 : g ≠ 0 := fun h ↦ hw (by rw [← hg, h, zero_smul])
    have h := (hA.map φ).smul hN ((fibreEquiv φ).map_ne_zero_iff.2 hv) hg0
    rw [hg] at h
    rw [hB.eq hN hw h, QuotientAddGroup.mk_add,
      show ((CurveField.principal g : Place k K →₀ ℤ) : CurveField.DivisorClass k K) = 0 from
        (QuotientAddGroup.eq_zero_iff _).2
          (show CurveField.principal g ∈ CurveField.principalDivisors k K from ⟨g, hg0, rfl⟩),
      zero_add]
  refine ⟨fun i ↦ (divisorFamily f (D i)).sheaf,
    fun i ↦ ⟨(hL i).isLocallyFreeOfRank, ?_⟩, fun i j ⟨φ⟩ ↦ ?_, fun M hM ⟨φ⟩ ↦ ?_⟩
  · obtain ⟨u, hu, huD⟩ := exists_isDivisorOf_tensorObj (hL i) (hL i) (hv i) (hv i) (hvD i) (hvD i)
    refine nonempty_iso_of_divisorClass_eq ((hL i).tensorObj (hL i)) hωL hu hω huD hωD ?_
    rw [QuotientAddGroup.mk_add, hD, ← two_nsmul]
    exact (e i).2
  · refine e.injective (Subtype.ext ?_)
    rw [← hD, ← hD]
    exact key (hL i) (hL j) φ (hv i) (hv j) (hvD i) (hvD j)
  · have hM' := hasLineFrames_of_isLocallyFreeOfRank hM
    obtain ⟨m, hm⟩ : ∃ m : GenericFibre M, m ≠ 0 := by
      have := Module.nontrivial_of_finrank_pos (R := X.functionField) (M := GenericFibre M)
        (by rw [hM'.finrank_eq_one]; exact one_pos)
      exact exists_ne 0
    obtain ⟨A, hA⟩ := exists_isDivisorOf f hM' hm
    obtain ⟨u, hu, huA⟩ := exists_isDivisorOf_tensorObj hM' hM' hm hm hA hA
    have h2 : (A : CurveField.DivisorClass k K) ∈ T := by
      rw [CurveField.mem_halves, two_nsmul, ← QuotientAddGroup.mk_add]
      exact key (hM'.tensorObj hM') hωL φ hu hω huA hωD
    obtain ⟨i, hi⟩ := e.surjective ⟨_, h2⟩
    refine ⟨i, nonempty_iso_of_divisorClass_eq hM' (hL i) hm (hv i) hA (hvD i) ?_⟩
    rw [hD, hi]

/-- The count, with the genus as the dimension of the first cohomology of the structure sheaf. -/
theorem exists_thetaCharacteristics_cohomology [CharZero k] [IsLocallyNoetherian X]
    [NoetherianSpace X] [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] :
    ∃ L : Fin (2 ^ (2 * finrank k
        (Scheme.Modules.cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1))) → X.Modules,
      (∀ i, Scheme.Modules.IsLocallyFreeOfRank 1 (L i) ∧
        Nonempty (Scheme.Modules.tensorObj (L i) (L i) ≅ Scheme.canonicalBundle f)) ∧
      (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧
      ∀ M : X.Modules, Scheme.Modules.IsLocallyFreeOfRank 1 M →
        Nonempty (Scheme.Modules.tensorObj M M ≅ Scheme.canonicalBundle f) →
          ∃ i, Nonempty (M ≅ L i) := by
  rw [show SheafOfModules.unit X.ringCatSheaf = Scheme.Modules.structureModule X from rfl,
    finrank_cohomology_unit_one f]
  exact exists_thetaCharacteristics f

end ClassicalLanglands.CurveBridge
