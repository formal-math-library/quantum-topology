/-
Invariant pairings of two highest weight modules of affine sl_N.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Intertwiner
import Canon.Lemmas.ConformalBlock.Integrable.HighestVectors
import Canon.Lemmas.ConformalBlock.Sewing.SpecialLinearDual

/-!
# Invariant pairings of two highest weight modules

A pairing of two modules is invariant if the mode `m` on one side is minus the transpose of the
mode `-m` on the other.  It is determined by the form given by a generator of the first.  For
highest weight modules of affine `sl_N` that form is supported on the lowest level of the other,
so is a multiple of the highest vector of the contragredient: the pairings vanish unless the
weights are dual, and then they form a line.

## Main results

* `LieAlgebra.AffineLaurent.invariantPairing_eq_zero`.
* `LieAlgebra.AffineLaurent.exists_invariantPairing`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {M' : Type*} [AddCommGroup M'] [Module ℂ M']
  {ρ : LevelModule hκ hκs (K : ℂ) M} {ρ' : LevelModule hκ hκs (K : ℂ) M'}

/-- An invariant pairing vanishes once it kills a generator. -/
theorem invariantPairing_eq_zero_of_apply_eq_zero (hsm : IsSmoothModule ρ') {v' : M'}
    (hgen : ∀ S : Submodule ℂ M', v' ∈ S → (∀ u, ∀ w ∈ S, ρ'.toLieHom u w ∈ S) → S = ⊤)
    {T : M' →ₗ[ℂ] Module.Dual ℂ M}
    (hT : ∀ m x w' w, T (modeMap ρ' m x w') w = -T w' (modeMap ρ (-m) x w))
    (h : T v' = 0) : T = 0 :=
  LinearMap.ker_eq_top.1 <| hgen _ h fun u _ hw => apply_mem_of_mode_mem hsm
    (fun m x w' hw' => LinearMap.ext fun w => by
      rw [LinearMap.mem_ker] at hw'
      show T (modeMap ρ' m x w') w = 0
      rw [hT, hw', LinearMap.zero_apply, neg_zero]) u hw

variable (ρ ρ') {v : M} {v' : M'}
  (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hv : v ≠ 0)
  (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
    ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
  (hupper : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
    ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
  (hirr : ∀ W : Submodule ℂ M, (∀ u, ∀ w ∈ W, ρ.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤)
  (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)
  (a a' : Fin (n + 1) → ℕ)
  (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
    (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v)
  (hv' : v' ≠ 0)
  (hpos' : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
    ρ'.toLieHom (loop hκ hκs (f ⊗ₜ x)) v' = 0)
  (hupper' : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
    ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v' = 0)
  (hwt' : ∀ i : Fin (n + 1), ρ'.toLieHom
    (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v' = (a' i : ℂ) • v')

include htr hv hpos hupper hirr hnil hwt hpos' hupper' hwt'

/-- The forms given by a highest vector under invariant pairings lie on one line, and vanish
unless the weights are dual. -/
theorem exists_span_invariantPairing :
    ∃ φ₀ : Module.Dual ℂ M, ∀ T : M' →ₗ[ℂ] Module.Dual ℂ M,
      (∀ m x w' w, T (modeMap ρ' m x w') w = -T w' (modeMap ρ (-m) x w)) →
      T v' ∈ Submodule.span ℂ {φ₀} ∧ (T v' ≠ 0 → a' = fun i => a i.rev) := by
  obtain ⟨hρ, G, σ, φ, -, hspan, hσm, hφ, hφpos, hφupper, hφwt, hσirr⟩ :=
    exists_dual_highestWeight_sl ρ htr (level_add_ne_zero K n) hv hpos hupper hirr hnil a hwt
  refine ⟨φ.1, fun T hT => ?_⟩
  have hkill : ∀ m : ℤ, 0 < m → ∀ x, modeMap ρ' m x v' = 0 := fun m hm x =>
    hpos' _ x fun k hk => HahnSeries.coeff_single_of_ne (by omega)
  have hlev : T v' ∈ G.dualLevel 0 := fun d hd w hw => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [G.level_neg d hd, Submodule.mem_bot] at hw
      rw [hw, map_zero]
    · refine ((hspan d hd).trans (iSup₂_le fun k hk => Submodule.map₂_le.2 fun x _ u _ => ?_) :
        G.level d ≤ LinearMap.ker (T v')) hw
      have h := hT k x v' u
      rw [hkill k hk, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at h
      exact h
  set χ : G.boundedDual := ⟨T v', G.dualLevel_le 0 hlev⟩ with hχdef
  have hχ : ∀ m x (c : ℂ), modeMap ρ' m x v' = c • v' → modeMap σ m x χ = c • χ :=
    fun m x c hc => Subtype.ext <| LinearMap.ext fun w => by
      rw [hσm, Submodule.coe_smul, LinearMap.smul_apply, ← hT, hc, map_smul,
        LinearMap.smul_apply]
  have hχ0 : ∀ x (c : ℂ), ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v' = c • v' →
      σ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) χ = c • χ := fun x c hc => by
    rw [← modeMap_zero_apply] at hc ⊢
    exact hχ 0 x c hc
  have hχpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      σ.toLieHom (loop hκ hκs (f ⊗ₜ x)) χ = 0 := fun f x hf => by
    obtain ⟨k₀, hk₀⟩ := isSmoothModule_of_irreducible σ hφ hφpos hσirr χ
    rw [loop_apply_eq_sum σ (fun d hd => hk₀ d x hd) (lo := 1) (hi := k₀)
      (fun k hk => hf k (by omega)) (by omega)]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [hχ k x 0 (by rw [hkill k (by omega), zero_smul]), zero_smul, smul_zero]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 <| mem_span_singleton_of_highest htr hσirr hφ
    hφpos hφupper (fun i => ⟨_, hφwt i⟩) hχpos
    (fun i j h hij => by rw [hχ0 _ 0 (by rw [hupper' i j h hij, zero_smul]), zero_smul])
    fun i => ⟨_, hχ0 _ _ (hwt' i)⟩
  refine ⟨Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩, fun hne => funext fun i => ?_⟩
  have h := hχ0 _ _ (hwt' i)
  rw [← hr, map_smul, hφwt, smul_comm, hr] at h
  exact_mod_cast (smul_left_injective ℂ
    (fun h0 : χ = 0 => hne (congrArg Subtype.val h0)) h).symm

/-- **Modules of weights which are not dual have no invariant pairing.** -/
theorem invariantPairing_eq_zero (hne : a' ≠ fun i => a i.rev)
    (hgen' : ∀ S : Submodule ℂ M', v' ∈ S → (∀ u, ∀ w ∈ S, ρ'.toLieHom u w ∈ S) → S = ⊤)
    {T : M' →ₗ[ℂ] Module.Dual ℂ M}
    (hT : ∀ m x w' w, T (modeMap ρ' m x w') w = -T w' (modeMap ρ (-m) x w)) : T = 0 := by
  obtain ⟨φ₀, h⟩ := exists_span_invariantPairing ρ ρ' htr hv hpos hupper hirr hnil a a' hwt hpos'
    hupper' hwt'
  exact invariantPairing_eq_zero_of_apply_eq_zero (isSmoothModule_of_cyclic hpos' hgen') hgen' hT
    (by_contra fun h0 => hne ((h T hT).2 h0))

include hv' in
/-- **Modules of dual weights have one invariant pairing up to scale.** -/
theorem exists_invariantPairing (heq : a' = fun i => a i.rev)
    (hirr' : ∀ W : Submodule ℂ M', (∀ u, ∀ w ∈ W, ρ'.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ T₀ : M' →ₗ[ℂ] Module.Dual ℂ M, T₀ ≠ 0 ∧
      (∀ m x w' w, T₀ (modeMap ρ' m x w') w = -T₀ w' (modeMap ρ (-m) x w)) ∧
      ∀ T : M' →ₗ[ℂ] Module.Dual ℂ M,
        (∀ m x w' w, T (modeMap ρ' m x w') w = -T w' (modeMap ρ (-m) x w)) →
        ∃ r : ℂ, T = r • T₀ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_span_invariantPairing ρ ρ' htr hv hpos hupper hirr hnil a a' hwt hpos'
    hupper' hwt'
  subst heq
  obtain ⟨hρ, G, e, -, he⟩ := exists_linearEquiv_boundedDual_sl ρ htr (level_add_ne_zero K n) hv
    hpos hupper hirr hnil ρ' a hwt hv' hpos' hupper' hwt' hirr'
  set T₀ := G.boundedDual.subtype ∘ₗ e.toLinearMap
  have hT₀ : T₀ v' ≠ 0 := fun h => hv' (e.map_eq_zero_iff.1 (Subtype.ext h))
  refine ⟨T₀, fun h => hT₀ (by rw [h]; rfl), he, fun T hT => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hφ₀ T hT).1
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.1 (hφ₀ T₀ he).1
  have hc₀0 : c₀ ≠ 0 := fun h => hT₀ (by rw [← hc₀, h, zero_smul])
  have hgen' : ∀ S : Submodule ℂ M', v' ∈ S → (∀ u, ∀ w ∈ S, ρ'.toLieHom u w ∈ S) → S = ⊤ :=
    fun S hS hst => (hirr' S hst).resolve_left fun h => hv' ((Submodule.mem_bot ℂ).1 (h ▸ hS))
  refine ⟨c / c₀, sub_eq_zero.1 <| invariantPairing_eq_zero_of_apply_eq_zero (ρ := ρ)
    (isSmoothModule_of_cyclic hpos' hgen') hgen' (fun m x w' w => ?_) ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hT m x w' w, he m x w' w,
      show ∀ u, T₀ u = (e u : Module.Dual ℂ M) from fun _ => rfl, smul_neg, neg_sub, neg_sub_neg]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, ← hc, ← hc₀, smul_smul, div_mul_cancel₀ _ hc₀0,
      sub_self]

end LieAlgebra.AffineLaurent
