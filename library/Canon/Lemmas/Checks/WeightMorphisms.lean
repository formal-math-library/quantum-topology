/-
Morphisms of weight modules of the quantum group of a reductive group.
-/
import Canon.Lemmas.Checks.WeightModules
import Canon.Lemmas.Hopf.Representation

/-!
# Morphisms of weight modules

A morphism of `Rep_q(G)` is a linear map that preserves the degrees and commutes with the generators
`E_i^(r)`, `F_i^(r)` and `K_μ` of the integral form.  Over an integral domain, at a parameter `q`
that is not a root of unity, the `K_μ` tell the degrees apart and the divided powers are fractions
of powers, so `E_i`, `F_i` and `K_μ` suffice.

## Main results

* `Checks.WeightModules.exists_hom_iff`
* `Checks.WeightModules.exists_hom_iff_of_not_rootOfUnity`
-/

open QuantumGroup RestrictedUq

universe u

namespace Checks.WeightModules

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {V W : LusztigRep G k q} (f : V.V →ₗ[k] W.V)

/-- **The morphisms of `Rep_q(G)`** are the linear maps that preserve the degrees and commute with
the divided powers of the `E_i` and `F_i` and with the `K_μ`. -/
theorem exists_hom_iff : (∃ g : LusztigRep.category.Hom V W, g.1 = f) ↔
    (∀ x, ∀ v ∈ V.weight x, f v ∈ W.weight x) ∧
      (∀ i r v, f (V.ρ (E G.latticeDatum k q i r) v) = W.ρ (E G.latticeDatum k q i r) (f v) ∧
        f (V.ρ (F G.latticeDatum k q i r) v) = W.ρ (F G.latticeDatum k q i r) (f v)) ∧
      ∀ μ v, f (V.ρ (K G.latticeDatum k q μ) v) = W.ρ (K G.latticeDatum k q μ) (f v) := by
  constructor
  · rintro ⟨g, rfl⟩
    have h a v : g.1 (V.ρ a v) = W.ρ a (g.1 v) := LinearMap.congr_fun (g.2.1 a) v
    exact ⟨g.2.2, fun i r v => ⟨h _ v, h _ v⟩, fun μ v => h _ v⟩
  · rintro ⟨hw, h, hK⟩
    refine ⟨⟨f, Hopf.isRepHom_of_adjoin_eq_top (adjoin_generators G.latticeDatum k q) ?_, hw⟩, rfl⟩
    rintro a ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
    · exact LinearMap.ext fun v => (h p.1 p.2 v).1
    · exact LinearMap.ext fun v => (h p.1 p.2 v).2
    · exact LinearMap.ext fun v => hK μ v

/-- **The morphisms of `Rep_q(G)` away from roots of unity** are the linear maps that commute with
the `E_i`, the `F_i` and the `K_μ`. -/
theorem exists_hom_iff_of_not_rootOfUnity [IsDomain k] [Module.IsTorsionFree k W.V]
    (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) : (∃ g : LusztigRep.category.Hom V W, g.1 = f) ↔
      (∀ i v, f (V.ρ (E G.latticeDatum k q i 1) v) = W.ρ (E G.latticeDatum k q i 1) (f v) ∧
        f (V.ρ (F G.latticeDatum k q i 1) v) = W.ρ (F G.latticeDatum k q i 1) (f v)) ∧
      ∀ μ v, f (V.ρ (K G.latticeDatum k q μ) v) = W.ρ (K G.latticeDatum k q μ) (f v) := by
  rw [exists_hom_iff]
  refine ⟨fun h => ⟨fun i v => h.2.1 i 1 v, h.2.2⟩, fun ⟨h, hK⟩ => ⟨fun x v hv => ?_, ?_, hK⟩⟩
  · refine mem_weight_of_forall_K_apply hq W.ρ W.iSupIndep_weight W.iSup_weight W.K_apply
      fun μ => ?_
    rw [← hK, V.K_apply μ x v hv, map_smul]
  · have hpow a (ha : ∀ v, f (V.ρ a v) = W.ρ a (f v)) (r : ℕ) v :
        f (V.ρ (a ^ r) v) = W.ρ (a ^ r) (f v) := by
      induction r generalizing v with
      | zero => simp
      | succ r ih => simp only [pow_succ, map_mul, Module.End.mul_apply, ih, ha]
    have hr i (r : ℕ) : qFactorial (q ^ G.cartan.d i) r ≠ 0 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [qFactorial_succ]
        exact mul_ne_zero ih (qInt_pow_ne_zero hq (G.cartan.d_pos i).ne' (by omega)).2
    refine fun i r v => ⟨smul_right_injective W.V (hr i r) ?_, smul_right_injective W.V (hr i r) ?_⟩
    · have := hpow _ (fun v => (h i v).1) r v
      rwa [E_one_pow, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul] at this
    · have := hpow _ (fun v => (h i v).2) r v
      rwa [F_one_pow, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul] at this

end Checks.WeightModules
