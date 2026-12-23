/-
A cocycle modulo two with compact support in an open set and without products is a coboundary.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.MixedLemmas.Duality.All

/-!
# Duality modulo two on open sets

Let `U` be an open subset of an oriented manifold.  A cocycle modulo two with compact support in `U`
whose product with every cocycle of `U` vanishes on a fundamental chain of the support is the
coboundary of a cochain with compact support in `U`.  This follows from integral duality.  An
integral lift of the cocycle has a cap product with the fundamental chain that is a boundary of `U`
modulo two, and corrections by even cochains with compact support make the lift a cocycle and its
cap product a boundary.

## Main results

* `AlgebraicTopology.ModTwo.exists_boundary_eq_sub_two_smul`: a chain of `U` on which the cocycles
  of `U` modulo two vanish is a boundary of `U` modulo two.
* `AlgebraicTopology.ModTwo.exists_coboundary_of_forall_cup_eq_zero`: duality.
-/

open Set MixedLemmas.Duality

noncomputable section

namespace AlgebraicTopology.ModTwo

variable {M : Type} [TopologicalSpace M]

/-- A chain of the subset `U` on which every cocycle of `U` modulo two vanishes is the sum of the
boundary of a chain of `U` and of twice a chain of `U`. -/
theorem exists_boundary_eq_sub_two_smul {U : Set M} {k : ℕ} {x : singularChain M k}
    (hx : x ∈ singularChainsIn M U k)
    (h : ∀ ψ : singularCochain M (ZMod 2) k,
      IsVanishingOn (singularCoboundary (ZMod 2) M (ZMod 2) k ψ) U →
        Finsupp.linearCombination ℤ ψ x = 0) :
    ∃ f ∈ singularChainsIn M U (k + 1), ∃ e ∈ singularChainsIn M U k,
      singularChainBoundary M (k + 1) f = x - (2 : ℤ) • e := by
  let S : Submodule ℤ (singularChain M k) :=
    boundariesIn U k ⊔ LinearMap.range (LinearMap.lsmul ℤ (singularChain M k) 2)
  have h2 : ∀ y : singularChain M k ⧸ S, 2 • y = 0 := fun y => by
    obtain ⟨c, rfl⟩ := S.mkQ_surjective y
    rw [← map_nsmul]
    refine (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_right ⟨c, ?_⟩)
    exact ofNat_smul_eq_nsmul ℤ 2 c
  let := AddCommGroup.zmodModule h2
  have hx0 : S.mkQ x = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 fun l => by
    have e := h (cochainOfLinearMap (l.toAddMonoidHom.toIntLinearMap ∘ₗ S.mkQ)) fun τ hτ => by
      rw [singularCoboundary_cochainOfLinearMap_apply]
      refine (congrArg l ((Submodule.Quotient.mk_eq_zero S).2 ?_)).trans (map_zero l)
      exact Submodule.mem_sup_left ⟨_, single_mem_singularChainsIn_of_forall_mem _ hτ _, rfl⟩
    rwa [linearCombination_cochainOfLinearMap] at e
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨e, rfl⟩, h⟩ :=
    Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero S).1 hx0)
  refine ⟨f, hf, e, ?_, eq_sub_of_add_eq h⟩
  have he : (2 : ℤ) • e ∈ singularChainsIn M U k := by
    have hfU : singularChainBoundary M (k + 1) f ∈ singularChainsIn M U k :=
      singularChainBoundary_mem hf
    rw [← h] at hx
    exact (Submodule.add_mem_iff_right _ hfU).1 hx
  rw [mem_singularChainsIn_iff] at he ⊢
  exact fun σ hσ => he σ (by simpa using hσ)

variable [T2Space M] {n p q : ℕ} {O : singularChain M n → M → Prop}

/-- The value of `ψ ⌣ φ` on a fundamental chain carried by the open set `U` of a compact set off
which the cocycle `φ` vanishes does not depend on the fundamental chain, if `ψ` is a cocycle on
`U`. -/
theorem linearCombination_cup_eq_of_isOrientedFundamentalChain (hO : IsOrientation O)
    (hpq : p + q = n) {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : singularCochain M (ZMod 2) p}
    (hψ : IsVanishingOn (singularCoboundary (ZMod 2) M (ZMod 2) p ψ) U)
    {φ : singularCochain M (ZMod 2) q} (hφ : singularCoboundary (ZMod 2) M (ZMod 2) q φ = 0)
    (hφK : IsVanishingOn φ Kᶜ) {μ ν : singularChain M n} (hμU : μ ∈ singularChainsIn M U n)
    (hμ : IsOrientedFundamentalChain O K μ) (hνU : ν ∈ singularChainsIn M U n)
    (hν : IsOrientedFundamentalChain O K ν) :
    Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q n ψ φ) μ =
      Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q n ψ φ) ν := by
  obtain ⟨w, hw, u, hu, hwu⟩ := hμ.exists_boundary_eq_of_mem hO hK hU hKU hν hμU hνU
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  have h1 := (hφK.cochainCupAux_right m p n ψ).linearCombination_eq_zero
    (singularChainsIn_mono inter_subset_right n hu)
  have h2 := linearCombination_cochainCupAux_boundary m (show n + 1 = p + q + 1 by omega) ψ φ w
  rw [hφ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero,
    (hψ.cochainCupAux_left m q (n + 1) φ).linearCombination_eq_zero hw] at h2
  change Finsupp.linearCombination ℤ (cochainCupAux m p q n ψ φ)
    (singularChainBoundary M (n + 1) w) = 0 at h2
  rwa [hwu, map_sub, map_sub, h1, sub_zero, sub_eq_zero] at h2

/-- **Duality modulo two** on an open subset `U` of an oriented manifold: a cocycle `φ` with compact
support in `U` whose product with every cocycle of `U` vanishes on a fundamental chain of the
support is the coboundary of a cochain with compact support in `U`. -/
theorem exists_coboundary_of_forall_cup_eq_zero (hO : IsOrientation O) (hpq : p + (q + 1) = n)
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {φ : singularCochain M (ZMod 2) (q + 1)}
    (hφ : singularCoboundary (ZMod 2) M (ZMod 2) (q + 1) φ = 0) (hφK : IsVanishingOn φ Kᶜ)
    {μ : singularChain M n} (hμU : μ ∈ singularChainsIn M U n)
    (hμ : IsOrientedFundamentalChain O K μ)
    (h : ∀ ψ : singularCochain M (ZMod 2) p,
      IsVanishingOn (singularCoboundary (ZMod 2) M (ZMod 2) p ψ) U →
        Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p (q + 1) n ψ φ) μ = 0) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ ∃ η : singularCochain M (ZMod 2) q, IsVanishingOn η Lᶜ ∧
      singularCoboundary (ZMod 2) M (ZMod 2) q η = φ := by
  have hD := hasDuality_of_isOpen hO (by omega) hU
  -- an integral lift and half of its coboundary
  let A : singularCochain M ℤ (q + 1) := fun σ => (φ σ).val
  have hA : (Int.castAddHom (ZMod 2) ∘ A : singularCochain M (ZMod 2) (q + 1)) = φ :=
    funext fun σ => by simp [A]
  have hAK : A ∈ relativeCochains ℤ M ℤ Kᶜ (q + 1) :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by simp [A, hφK σ hσ]
  have hev : ∀ τ, (2 : ℤ) ∣ singularCoboundary ℤ M ℤ (q + 1) A τ := fun τ => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have e := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2)
      (Int.castAddHom (ZMod 2)) A) τ
    rw [hA, hφ] at e
    exact e.symm
  let β : singularCochain M ℤ (q + 2) := fun τ => singularCoboundary ℤ M ℤ (q + 1) A τ / 2
  have hβ : singularCoboundary ℤ M ℤ (q + 1) A = (2 : ℤ) • β :=
    funext fun τ => (Int.mul_ediv_cancel' (hev τ)).symm
  have hβK : β ∈ relativeCocycles ℤ M ℤ Kᶜ (q + 2) := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, ?_⟩
    · simp only [β]
      rw [IsVanishingOn.singularCoboundary ℤ (mem_relativeCochains_iff_forall.1 hAK) τ hτ,
        Int.zero_ediv]
    · have e := singularCoboundary_singularCoboundary (R := ℤ) (X := M) (q + 1) A
      rw [hβ, map_smul] at e
      exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  -- the cap product with a lift is a boundary modulo two
  have hcap : ∀ {B : singularCochain M ℤ (q + 1)} {ν : singularChain M n},
      (Int.castAddHom (ZMod 2) ∘ B : singularCochain M (ZMod 2) (q + 1)) = φ →
      ν ∈ singularChainsIn M U n → IsOrientedFundamentalChain O K ν →
      ∃ f ∈ singularChainsIn M U (p + 1), ∃ e ∈ singularChainsIn M U p,
        singularChainBoundary M (p + 1) f = capChain p (q + 1) n B ν - (2 : ℤ) • e :=
    fun {B ν} hB hνU hν => exists_boundary_eq_sub_two_smul (capChain_mem B hνU) fun ψ hψ => by
      rw [linearCombination_capChain, ← h ψ hψ,
        linearCombination_cup_eq_of_isOrientedFundamentalChain hO hpq hU hK hKU hψ hφ hφK hμU hμ
          hνU hν]
      congr 2
      funext σ
      rw [cochainCupAux_apply, ← hB, zsmul_eq_mul, mul_comm]
      rfl
  -- half of the coboundary of the lift is a coboundary with compact support
  obtain ⟨L, hL, hLU, hβL⟩ : IsCompactCoboundary U β := by
    cases p with
    | zero => exact hD.isCompactCoboundary_of_lt (by omega) hK hKU hβK
    | succ p =>
      obtain ⟨f, hf, e, he, hfe⟩ := hcap hA hμU hμ
      refine hD.isCompactCoboundary (p := p) (by omega) ⟨K, hK, hKU, hβK, μ, hμU, hμ,
        (-1 : ℤ) ^ (p + 1) • e, Submodule.smul_mem _ _ he, ?_⟩
      have h1 := singularChainBoundary_singularChainBoundary p f
      change singularChainBoundary M (p + 1) (singularChainBoundary M (p + 1 + 1) f) = 0 at h1
      rw [hfe, map_sub, singularChainBoundary_capChain p (q + 1) n (by omega),
        capChain_eq_zero_of_mem_relativeCochains hAK hμ.1, hβ, capChain_zsmul_left, map_smul,
        zero_add, smul_comm, ← smul_sub] at h1
      have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left two_ne_zero)
      rw [map_smul, ← h2, smul_smul, ← pow_add, Even.neg_one_pow ⟨p + 1, rfl⟩, one_smul, sub_zero]
  obtain ⟨γ, hγL, hγ⟩ := mem_relativeCoboundaries_succ_iff.1 hβL
  -- the lift becomes a cocycle
  have hB : (Int.castAddHom (ZMod 2) ∘ (A - (2 : ℤ) • γ) :
      singularCochain M (ZMod 2) (q + 1)) = φ := by
    refine funext fun σ => ?_
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [← hA, h2]
  have hBK : A - (2 : ℤ) • γ ∈ relativeCocycles ℤ M ℤ (K ∪ L)ᶜ (q + 1) := by
    refine ⟨Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_), ?_⟩
    · exact relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hAK
    · exact relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_right) _ hγL
    · change singularCoboundary ℤ M ℤ (q + 1) (A - (2 : ℤ) • γ) = 0
      rw [map_sub, map_smul, hβ, hγ, sub_self]
  obtain ⟨ν, hνU, hν⟩ := exists_isOrientedFundamentalChain_mem hO (hK.union hL) hU
    (union_subset hKU hLU)
  obtain ⟨f, hf, e, he, hfe⟩ := hcap hB hνU (hν.mono subset_union_left)
  have he0 : singularChainBoundary M p e = 0 := by
    have h1 : singularChainBoundary M p (singularChainBoundary M (p + 1) f) = 0 :=
      singularChainBoundary_succ_singularChainBoundary p f
    rw [hfe, map_sub, singularChainBoundary_capChain_of_mem_relativeCocycles p (q + 1) n hpq.symm
      hBK hν.1, zero_sub, neg_eq_zero, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  obtain ⟨ζ, hζ⟩ := hD.exists_isDual hpq e he he0
  have hdual : IsDual O U p (q + 1) (A - (2 : ℤ) • γ) ((2 : ℤ) • e) :=
    ⟨K ∪ L, hK.union hL, union_subset hKU hLU, hBK, ν, hνU, hν, f, hf, hfe⟩
  obtain ⟨N, hN, hNU, hN'⟩ := hD.isCompactCoboundary hpq
    (α := A - (2 : ℤ) • γ + -(ζ + ζ)) (by
      convert hdual.add hO hU (hζ.add hO hU hζ hpq).neg hpq using 1
      module)
  obtain ⟨α, hαN, hα⟩ := mem_relativeCoboundaries_succ_iff.1 hN'
  refine ⟨N, hN, hNU, Int.castAddHom (ZMod 2) ∘ α, fun σ hσ => ?_, ?_⟩
  · simp [mem_relativeCochains_iff_forall.1 hαN σ hσ]
  · rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2), hα]
    refine funext fun σ => ?_
    simp [← hB, ← two_mul, show (2 : ZMod 2) = 0 from rfl]

end AlgebraicTopology.ModTwo
