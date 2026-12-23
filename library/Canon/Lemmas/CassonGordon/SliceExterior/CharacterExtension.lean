/-
Extending a character of prime power order to a cocycle on a larger space.
-/
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Extending characters

Let `j` be a map of `C` into a space `Y` with finitely generated first homology and `ψ` a
character of `H₁ C` with values in `ℤ/l^α` killing what dies in `Y`.  After the inclusion
`ℤ/l^α → ℤ/l^(α+γ)` for a suitable `γ` it extends to `H₁ Y`, as the classes of `C` that are
divisible in `Y` by a high power of `l` are killed by `ψ`; together with an integral class of `Y`
it is then read on cycles by a cocycle.

## Main results

* `Knot.CassonGordon.exists_zmod_extension`: the extension of homomorphisms.
* `Knot.CassonGordon.exists_cocycle_extension`: the cocycle of the extended character.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Function
open Knot.IsZeroSurgeryOfLift (chainClass chainImage)
open SingularHomology (integralH1)

noncomputable section

namespace Knot.CassonGordon

/-- A character with values in `ℤ/l^α` killing the kernel of a map into a finitely generated
group extends along it after the inclusion into some `ℤ/l^(α+γ)`. -/
theorem exists_zmod_extension {C H : Type*} [AddCommGroup C] [AddCommGroup H] [Module.Finite ℤ H]
    (f : C →+ H) {l α : ℕ} [NeZero l] (ψ : C →+ ZMod (l ^ α)) (hψ : ∀ c, f c = 0 → ψ c = 0) :
    ∃ (γ : ℕ) (ι : ZMod (l ^ α) →+ ZMod (l ^ (α + γ))) (Φ : H →+ ZMod (l ^ (α + γ))),
      (∀ x, ι x = ((l ^ γ * x.val : ℕ) : ZMod (l ^ (α + γ)))) ∧ ∀ c, Φ (f c) = ι (ψ c) := by
  classical
  have := isNoetherian_of_isNoetherianRing_of_finite ℤ H
  -- the elements carried into the image by a power of `l` stabilise
  let S := LinearMap.range f.toIntLinearMap
  have hmono : Monotone fun i => S.comap (LinearMap.lsmul ℤ H ((l : ℤ) ^ i)) :=
    monotone_nat_of_le_succ fun i y hy => by
      rw [Submodule.mem_comap, LinearMap.lsmul_apply] at hy ⊢
      rw [pow_succ', mul_smul]
      exact S.smul_mem _ hy
  obtain ⟨γ, hγ⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨_, hmono⟩
  let N := l ^ (α + γ)
  have hN : 0 < N := pow_pos (Nat.pos_of_neZero l) _
  have : NeZero (l ^ α) := ⟨pow_ne_zero _ (NeZero.ne l)⟩
  let ι : ZMod (l ^ α) →+ ZMod N := ZMod.lift (l ^ α) ⟨zmultiplesHom _ ((l ^ γ : ℕ) : ZMod N), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_add]
    exact ZMod.natCast_self _⟩
  have hι : ∀ x, ι x = ((l ^ γ * x.val : ℕ) : ZMod N) := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast, ZMod.lift_coe]
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, mul_comm, ← Nat.cast_mul]
  -- `ℤ/N` is the torsion of order `N` of `ℚ/ℤ`
  let ε : ZMod N →+ AddCircle (1 : ℚ) := ZMod.lift N ⟨zmultiplesHom _ ((1 / N : ℚ) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hN.ne'), AddCircle.coe_period]⟩
  have hε : ∀ k : ℕ, ε (k : ZMod N) = ((k / N : ℚ) : AddCircle (1 : ℚ)) := fun k => by
    rw [← Int.cast_natCast, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul,
      ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
  have : NeZero N := ⟨hN.ne'⟩
  have hεinj : Injective ε := (injective_iff_map_eq_zero ε).2 fun x hx => by
    rw [← ZMod.natCast_zmod_val x, hε, AddCircle.coe_eq_zero_iff] at hx
    obtain ⟨t, ht⟩ := hx
    rw [zsmul_one, eq_div_iff (Nat.cast_ne_zero.2 hN.ne')] at ht
    rw [← ZMod.natCast_zmod_val x]
    have h' : (x.val : ℤ) = t * (N : ℤ) := by exact_mod_cast ht.symm
    rw [← Int.cast_natCast, h', Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
  have hεsurj : ∀ u : AddCircle (1 : ℚ), N • u = 0 → ∃ k, ε k = u := fun u hu => by
    obtain ⟨k, -, rfl⟩ := (AddCircle.nsmul_eq_zero_iff hN).1 hu
    exact ⟨k, by rw [hε, mul_one]⟩
  -- extend on the image together with the multiples of `N`
  let g : C × H →ₗ[ℤ] H := f.toIntLinearMap.coprod (N • LinearMap.id)
  let F : C × H →ₗ[ℤ] AddCircle (1 : ℚ) :=
    ((ε.comp ι).comp ψ).toIntLinearMap.coprod 0
  obtain ⟨Φ₀, hΦ₀⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible _) g F
    fun ⟨c, y⟩ h => by
      have h' : f c + N • y = 0 := h
      have hy : y ∈ S.comap (LinearMap.lsmul ℤ H ((l : ℤ) ^ (α + γ))) := by
        refine ⟨-c, ?_⟩
        change f (-c) = ((l : ℤ) ^ (α + γ)) • y
        rw [map_neg, ← Nat.cast_pow, natCast_zsmul, eq_neg_of_add_eq_zero_left h', neg_neg]
      replace hy : y ∈ S.comap (LinearMap.lsmul ℤ H ((l : ℤ) ^ γ)) :=
        (SetLike.ext_iff.1 (hγ _ (Nat.le_add_left γ α)) y).2 hy
      obtain ⟨c', hc'⟩ := hy
      have hc'' : f c' = (l ^ γ) • y := by
        refine hc'.trans ?_
        rw [LinearMap.lsmul_apply, ← Nat.cast_pow, natCast_zsmul]
      have h0 : ψ (c + (l ^ α) • c') = 0 := hψ _ (by
        rw [map_add, map_nsmul, hc'', ← mul_nsmul', ← pow_add]
        exact h')
      rw [map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero] at h0
      change ε (ι (ψ c)) + 0 = 0
      rw [h0, map_zero, map_zero, add_zero]
  have hf : ∀ c, Φ₀ (f c) = ε (ι (ψ c)) := fun c => by
    have h := LinearMap.congr_fun hΦ₀ (c, 0)
    simpa [g, F] using h
  have htors : ∀ y, N • Φ₀ y = 0 := fun y => by
    have h := LinearMap.congr_fun hΦ₀ (0, y)
    simpa [g, F, map_nsmul] using h
  choose k hk using fun y => hεsurj _ (htors y)
  refine ⟨γ, ι, AddMonoidHom.mk' k fun y y' => hεinj ?_, hι, fun c => hεinj ?_⟩
  · rw [map_add, hk, hk, hk, map_add]
  · rw [← hf]
    exact hk _

variable {Y : Type} [TopologicalSpace Y]

/-- **Extension of a character to a cocycle of prime power order on a larger space.** -/
theorem exists_cocycle_extension {C : Type} [TopologicalSpace C] (j : C(C, Y))
    [Module.Finite ℤ (integralH1 Y)] (e : integralH1 Y →+ ℤ) {l α : ℕ}
    [NeZero l] (ψ : integralH1 C →+ ZMod (l ^ α))
    (hψ : ∀ x, integralH1.map j x = 0 → ψ x = 0) :
    ∃ (γ : ℕ) (ι : ZMod (l ^ α) →+ ZMod (l ^ (α + γ)))
      (a : singularCochain Y (ZMod (l ^ (α + γ)) × ℤ) 1),
      (∀ x, ι x = ((l ^ γ * x.val : ℕ) : ZMod (l ^ (α + γ)))) ∧
      a ∈ singularCocyclesB ℤ Y (ZMod (l ^ (α + γ)) × ℤ) 1 ∧
      (∀ c, singularChainBoundary Y 1 c = 0 →
        (Finsupp.linearCombination ℤ a c).2 = e (chainClass c)) ∧
      ∀ c, singularChainBoundary C 1 c = 0 →
        Finsupp.linearCombination ℤ a (chainImage j c) =
          (ι (ψ (chainClass c)), e (chainClass (chainImage j c))) := by
  have : @Module.Finite ℤ (integralH1 Y) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ (integralH1 Y))
    exact Subsingleton.elim _ _
  obtain ⟨γ, ι, Φ, hι, hΦ⟩ := exists_zmod_extension (integralH1.map j).toAddMonoidHom ψ hψ
  obtain ⟨a, ha, hval⟩ := exists_cocycle_chainClass (Φ.prod e)
  refine ⟨γ, ι, a, hι, ha, fun c hc => by rw [hval c hc, AddMonoidHom.prod_apply], fun c hc => ?_⟩
  have hjc : singularChainBoundary Y 1 (chainImage j c) = 0 := by
    change singularChainBoundary Y 1 (singularChainPush 1 j c) = 0
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  have hmap := map_chainClass_eq j hc
  rw [hval _ hjc, AddMonoidHom.prod_apply, ← hΦ, ← hmap]
  rfl

end Knot.CassonGordon
