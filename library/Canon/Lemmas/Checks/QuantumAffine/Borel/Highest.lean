import Canon.Lemmas.QuantumAffine.Borel.Coproduct
import Canon.Lemmas.QuantumAffine.Borel.OneDimensional
import Canon.Lemmas.QuantumAffine.CategoryO.Multiplicity

/-!
# Highest ℓ-weight modules over the Borel algebra

For the Borel algebra of a simple Lie algebra and `q` not a root of unity, the highest ℓ-weight of
a nonzero module is unique, there is exactly one simple module `L(Ψ)` of each highest ℓ-weight `Ψ`,
and the module `L(Ψ)` of a constant ℓ-weight is the line on which the `k_i` act by the constants and
the `e_i`, `0 ≤ i ≤ n`, by zero.

## Main results

* `Checks.QuantumAffine.Borel.eq_of_isHighestLWeight`
* `Checks.QuantumAffine.Borel.exists_isSimpleOfLWeight`
* `Checks.QuantumAffine.Borel.isSimpleOfLWeight_constant_iff`
-/

open QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace Checks.QuantumAffine.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V]
include hC hind hq

/-- **The highest ℓ-weight of a nonzero module is unique.** -/
theorem eq_of_isHighestLWeight [Nontrivial V] {Ψ Φ : I → PowerSeries ℂ}
    (hΨ : Borel.IsHighestLWeight C q V Ψ) (hΦ : Borel.IsHighestLWeight C q V Φ) : Φ = Ψ := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := CategoryO.borelModes hqi hC hind
  have hne : ∀ {v : V}, Submodule.span (borel C q) {v} = ⊤ → v ≠ 0 := by
    rintro v hv rfl
    rw [Submodule.span_zero_singleton] at hv
    exact bot_ne_top hv
  obtain ⟨h0, v, hgen, he, hphi⟩ := hΨ
  obtain ⟨h0', w, hgen', he', hphi'⟩ := hΦ
  have hv : CategoryO.IsHighestVector C q Ψ v := ⟨he, fun i m _ => (hphi i m).2⟩
  have hw : CategoryO.IsHighestVector C q Φ w := ⟨he', fun i m _ => (hphi' i m).2⟩
  let ω : I → ℂˣ := fun i => Units.mk0 _ (h0 i)
  let χ : I → ℂˣ := fun i => Units.mk0 _ (h0' i)
  have hvω := hv.mem_weightSpace hB (ω := ω) fun _ => rfl
  have hwχ := hw.mem_weightSpace hB (ω := χ) fun _ => rfl
  have hbot : ∀ {u : V} {ξ : I → ℂˣ}, u ∈ Borel.weightSpace C q V ξ → u ≠ 0 →
      Borel.weightSpace C q V ξ ≠ ⊥ := fun hu h0 h => h0 ((Submodule.mem_bot ℂ).1 (h ▸ hu))
  obtain ⟨β, hβ⟩ := CategoryO.exists_eq_lowerWeight hB hqi hv hvω hgen (hbot hwχ (hne hgen'))
  obtain ⟨γ, hγ⟩ := CategoryO.exists_eq_lowerWeight hB hqi hw hwχ hgen' (hbot hvω (hne hgen))
  have hsum : β + γ = 0 := CategoryO.lowerWeight_injective hC hqi ω <| by
    rw [CategoryO.lowerWeight_add, ← hβ, CategoryO.lowerWeight_zero]
    exact hγ.symm
  have hβ0 : β = 0 := (add_eq_zero.1 hsum).1
  rw [hβ, hβ0, hv.mem_negWeight hB hC hqi hvω hgen] at hwχ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (CategoryO.negWeight_zero_le v hwχ)
  refine funext fun i => PowerSeries.ext fun m => smul_left_injective ℂ (hne hgen') ?_
  simp only
  rw [← hw.2 i m (hB.phi_mem i m), smul_comm, hv.2, smul_comm]

/-- **For every ℓ-weight `Ψ` there is exactly one simple module of highest ℓ-weight `Ψ`.** -/
theorem exists_isSimpleOfLWeight (Ψ : I → PowerSeries ℂ)
    (hΨ : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0) :
    (∃ L : ModuleCat.{0} (borel C q), Borel.IsSimpleOfLWeight C q L Ψ) ∧
      ∀ L L' : ModuleCat.{0} (borel C q), Borel.IsSimpleOfLWeight C q L Ψ →
        Borel.IsSimpleOfLWeight C q L' Ψ → Nonempty (L ≃ₗ[borel C q] L') := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := CategoryO.borelModes hqi hC hind
  have hvec : ∀ L : ModuleCat.{0} (borel C q), Borel.IsSimpleOfLWeight C q L Ψ →
      ∃ v : L, v ≠ 0 ∧ CategoryO.IsHighestVector C q Ψ v := fun L h =>
    CategoryO.exists_isHighestVector h
  refine ⟨?_, fun L L' h h' => ?_⟩
  · obtain ⟨L, hL, v, h0, hv⟩ :=
      CategoryO.exists_simple_of_twist hB hC hqi hind (Loop.exists_isTwist hC hind hq) Ψ hΨ
    exact ⟨L, CategoryO.isSimpleOfLWeight_of_highest hB hv h0⟩
  · obtain ⟨v, h0, hv⟩ := hvec L h
    obtain ⟨v', h0', hv'⟩ := hvec L' h'
    have := h.1
    have := h'.1
    exact CategoryO.nonempty_linearEquiv_of_simple hB hC hqi hv hv' h0 h0'

/-- **The module `[ω]`** is the line on which the `k_i` act by `ω` and the `e_i`, `0 ≤ i ≤ n`, by
zero. -/
theorem isSimpleOfLWeight_constant_iff {ω : I → ℂˣ} :
    Borel.IsSimpleOfLWeight C q V (Borel.constantLWeight ω) ↔ Module.finrank ℂ V = 1 ∧
      ∀ v : V, (∀ i, Borel.k C q 1 i • v = (ω i : ℂ) • v) ∧ (∀ i, Borel.e C q i • v = 0) ∧
        ∀ l j (h : IsHighestRootPath C l j), CategoryO.eZeroBorel (q := q) h • v = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := CategoryO.borelModes hqi hC hind
  constructor
  · intro h
    have hf := CategoryO.finrank_eq_one_of_isSimpleOfLWeight_constant hC hind hq h
    obtain ⟨hs, -, v, hgen, he, hphi⟩ := h
    have hv : CategoryO.IsHighestVector C q (Borel.constantLWeight ω) v :=
      ⟨he, fun i m _ => (hphi i m).2⟩
    have h0 : v ≠ 0 := by
      rintro rfl
      have := IsSimpleModule.nontrivial (borel C q) V
      rw [Submodule.span_zero_singleton] at hgen
      exact bot_ne_top hgen
    have hk := CategoryO.mem_weightSpace.1 (hv.mem_weightSpace hB (ω := ω)
      fun i => by simp [Borel.constantLWeight])
    refine ⟨hf, fun u => ?_⟩
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hf h0 u
    refine ⟨fun i => by rw [smul_comm, hk, smul_comm], fun i => by rw [smul_comm, he, smul_zero],
      fun l j hlj => ?_⟩
    rw [smul_comm]
    set e₀ := CategoryO.eZeroBorel (q := q) hlj with he₀
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hf h0 (e₀ • v)
    rw [← ha]
    suffices a = 0 by rw [this, zero_smul, smul_zero]
    by_contra ha0
    have hθ : C.toWeight (pathSum l j) = C.toWeight 0 := funext fun i => by
      have h1 : Borel.k C q 1 i * e₀ =
          ((qPow C q i ^ (-C.toWeight (pathSum l j) i) : ℂˣ) : ℂ) • (e₀ * Borel.k C q 1 i) :=
        Subtype.ext <| by
          have h := congrArg (toLoop C q) (k_mul_eZero (C := C) (q := q) l j i)
          rwa [map_mul, map_smul, map_mul] at h
      have hl : Borel.k C q 1 i • e₀ • v = (ω i : ℂ) • a • v := by
        rw [← ha, smul_comm, hk, smul_comm]
      have hr : Borel.k C q 1 i • e₀ • v =
          ((qPow C q i ^ (-C.toWeight (pathSum l j) i) : ℂˣ) : ℂ) • (ω i : ℂ) • a • v := by
        rw [← mul_smul, h1, smul_assoc, mul_smul, hk, smul_comm e₀ (ω i : ℂ) v, ← ha]
      have h1' := smul_left_injective ℂ (smul_ne_zero (ω i).ne_zero (smul_ne_zero ha0 h0))
        ((one_smul ℂ _).trans (hl.symm.trans hr))
      have h0' := injective_zpow_iff_not_isOfFinOrder.2 (hqi i)
        ((zpow_zero _).trans (Units.ext h1'))
      rw [C.toWeight_zero, Pi.zero_apply]
      omega
    have hpath := hC.toWeight_injective hθ
    rw [hlj.2] at hpath
    have := (hC.isGreatest_highestRoot hind).2 (C.single_mem_roots j) j
    rw [hpath] at this
    simp at this
  · rintro ⟨hf, h⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    have hgen : ∀ v : V, v ≠ 0 → Submodule.span (borel C q) {v} = ⊤ := fun v hv => by
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hf hv y
      exact Submodule.smul_of_tower_mem _ c (Submodule.mem_span_singleton_self v)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun x hx y =>
      Submodule.mem_span_singleton.1 ((hgen x hx).symm ▸ Submodule.mem_top)⟩,
      fun i => by simp [Borel.constantLWeight], v, hgen v hv, (h v).2.1, fun i m => ?_⟩
    refine ⟨hB.phi_mem i m, ?_⟩
    rw [CategoryO.coeff_constantLWeight]
    rcases m with - | m
    · rw [if_pos rfl, ← (h v).1 i]
      refine congrArg (fun b : borel C q => b • v) (Subtype.ext ?_)
      show toLoop C q (phi C q 1 i ((0 : ℕ) : ℤ)) = toLoop C q (k C q 1 i)
      rw [Nat.cast_zero, phi_zero]
    · rw [CategoryO.phi_smul_eq_zero hC hind hq (fun i v => (h v).2.1 i),
        if_neg (Nat.succ_ne_zero m), zero_smul]

end Checks.QuantumAffine.Borel
