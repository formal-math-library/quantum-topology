/-
Cocycles modulo two of the boundary which extend with their support in an open set.
-/
import Canon.Lemmas.Duality.CocycleExtension
import Canon.Lemmas.Duality.ModTwo.CollarPush
import Canon.Lemmas.Duality.ModTwo.Filling
import Canon.Lemmas.Duality.ModTwo.OpenDuality
import Canon.Lemmas.Duality.Oriented.ConvexChartTop

/-!
# Extension of cocycles over a filling

Let `W` be a compact manifold with boundary `V` and let `U` be an open subset of `W`, which is a
product along a collar.  A cocycle modulo two of `V` with compact support in `U` whose products with
the restrictions of the cocycles of `U` vanish is the restriction of a cocycle of `W` with its
support in `U`.

## Main results

* `AlgebraicTopology.ModTwo.exists_extension`.
-/

open CategoryTheory Opposite Set Topology

noncomputable section

namespace AlgebraicTopology.ModTwo

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

/-- A cochain of a subspace extends without enlarging its support. -/
theorem exists_isVanishingOn_image {N : Type} [TopologicalSpace N] {j : C(N, W)}
    (hj : Function.Injective j) {k : ℕ} (η : singularCochain N (ZMod 2) k) :
    ∃ η', singularCochainMap (ZMod 2) (ZMod 2) k j η' = η ∧
      ∀ K, IsVanishingOn η Kᶜ → IsVanishingOn η' (j '' K)ᶜ := by
  refine ⟨Function.extend (singularSimplexMap k j) η 0,
    funext fun σ => (singularSimplexMap_injective k hj).extend_apply η 0 σ, fun K hK σ hσ => ?_⟩
  by_cases h : ∃ τ, singularSimplexMap k j τ = σ
  · obtain ⟨τ, rfl⟩ := h
    rw [(singularSimplexMap_injective k hj).extend_apply]
    exact hK τ fun t ht => hσ t ⟨_, ht, rfl⟩
  · exact Function.extend_apply' _ _ _ h

variable {i : C(V, W)} {c : C(Ico (0 : ℝ) 1 × V, W)}

/-- A cocycle of the boundary extends to a cochain that is a cocycle outside one height of the
collar. -/
theorem exists_collarCochain [T2Space W] (hc : IsOpenEmbedding c)
    (hci : ∀ v, c (⟨0, left_mem_Ico.2 one_pos⟩, v) = i v) {k : ℕ}
    {β : singularCochain V (ZMod 2) k} (hβ : singularCoboundary (ZMod 2) V (ZMod 2) k β = 0)
    {K : Set V} (hK : IsCompact K) (hβK : IsVanishingOn β Kᶜ) :
    ∃ Ψ : singularCochain W (ZMod 2) k, singularCochainMap (ZMod 2) (ZMod 2) k i Ψ = β ∧
      IsVanishingOn Ψ (c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2} ×ˢ K))ᶜ ∧
      IsVanishingOn (singularCoboundary (ZMod 2) W (ZMod 2) k Ψ)
        (c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) = 1 / 2} ×ˢ K))ᶜ := by
  let N : Set (Ico (0 : ℝ) 1 × V) := {x | (x.1 : ℝ) < 1 / 2}
  have hN : IsOpen N := isOpen_lt (f := fun x : Ico (0 : ℝ) 1 × V => (x.1 : ℝ)) (by fun_prop)
    continuous_const
  let j : C(N, W) := c.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hc.comp hN.isOpenEmbedding_subtypeVal
  let ρ : C(N, V) := ⟨fun x => x.1.2, by fun_prop⟩
  set C := c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2} ×ˢ K)
  have hC : IsClosed C :=
    (((isCompact_setOf_le one_half_lt_one).prod hK).image c.continuous).isClosed
  obtain ⟨χ, hχ, hχK⟩ := exists_isVanishingOn_image hj.injective
    (singularCochainMap (ZMod 2) (ZMod 2) k ρ β)
  replace hχK : IsVanishingOn χ Cᶜ := (hχK (ρ ⁻¹' K) (hβK.singularCochainMap _ ρ)).mono
    (compl_subset_compl.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, ⟨show (x.1.1 : ℝ) ≤ 1 / 2 from le_of_lt x.2, hx⟩, rfl⟩))
  obtain ⟨Ψ, hΨd, hΨj, hΨC⟩ := exists_isVanishingOn_coboundary_union (R := ZMod 2)
    hj.isOpen_range hC.isOpen_compl χ (isVanishingOn_range hj.isEmbedding (by
      rw [singularCochainMap_singularCoboundary, hχ, ← singularCochainMap_singularCoboundary, hβ,
        map_zero])) (hχK.singularCoboundary _)
  refine ⟨Ψ, ?_, ?_, hΨd.mono fun x hx => ?_⟩
  · let s : C(V, N) := ⟨fun v => ⟨(⟨0, left_mem_Ico.2 one_pos⟩, v), by
      change (0 : ℝ) < 1 / 2; norm_num⟩, by fun_prop⟩
    have hs : j.comp s = i := ContinuousMap.ext hci
    have h : singularCochainMap (ZMod 2) (ZMod 2) k j Ψ =
        singularCochainMap (ZMod 2) (ZMod 2) k j χ := by
      rw [← sub_eq_zero, ← map_sub]
      exact funext fun σ => hΨj _ fun t => mem_range_self _
    rw [← hs, singularCochainMap_comp, LinearMap.comp_apply, h, hχ, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    rfl
  · have h := hΨC.add hχK
    rwa [sub_add_cancel] at h
  · by_cases hxC : x ∈ C
    · obtain ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ := hxC
      exact Or.inl ⟨⟨(t, v), lt_of_le_of_ne ht fun h => hx ⟨(t, v), ⟨h, hv⟩, rfl⟩⟩, rfl⟩
    · exact Or.inr hxC

/-- A relative cycle takes on the product of a cocycle of an open set with the coboundary of a
cochain the value of the product on the boundary. -/
theorem exists_linearCombination_eq {n p q : ℕ} (hpq : p + q = n) {w : singularChain W (n + 1)}
    {m : singularChain V n} (hw : singularChainBoundary W (n + 1) w = singularChainPush n i m)
    (hm : singularChainBoundary V n m = 0) {O : singularChain V n → V → Prop}
    (hO : IsOrientation O) (hmO : IsOrientedFundamentalChain O univ m) {U C K : Set W}
    (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U) (hKC : K ⊆ C) (hKi : ∀ v, i v ∉ K)
    {Ψ : singularCochain W (ZMod 2) q} (hΨ : IsVanishingOn Ψ Cᶜ)
    {Ξ : singularCochain W (ZMod 2) p}
    (hΞ : IsVanishingOn (singularCoboundary (ZMod 2) W (ZMod 2) p Ξ) U)
    {Γ : singularCochain W (ZMod 2) (n + 1)}
    (hΓ : singularCoboundary (ZMod 2) W (ZMod 2) (n + 1) Γ = 0) (hΓK : IsVanishingOn Γ Kᶜ)
    (hΓU : IsVanishingOn (Γ - cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p (q + 1) (n + 1) Ξ
      (singularCoboundary (ZMod 2) W (ZMod 2) q Ψ)) U) :
    ∃ m₁ ∈ singularChainsIn V (i ⁻¹' U) n, IsOrientedFundamentalChain O (i ⁻¹' C) m₁ ∧
      Finsupp.linearCombination ℤ Γ w = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q n
          (singularCochainMap (ZMod 2) (ZMod 2) p i Ξ)
          (singularCochainMap (ZMod 2) (ZMod 2) q i Ψ)) m₁ := by
  obtain ⟨m₁, hm₁, m₂, hm₂, e, he, z₁, hz₁, z₂, hz₂, e', he'⟩ := exists_split hw hm hU hC hCU
  refine ⟨m₁, hm₁, (hmO.mono (subset_univ _)).of_homologousRel hO ⟨-e, -m₂,
    Submodule.neg_mem _ hm₂, by rw [map_neg, he]; abel⟩, ?_⟩
  set μ := LinearMap.mul (ZMod 2) (ZMod 2)
  have hz : singularChainBoundary W (n + 1) (z₁ + z₂) = singularChainPush n i (m₁ + m₂) := by
    have h := singularChainBoundary_singularChainBoundary_succ (n + 1) e'
    rw [he', map_sub, map_sub, map_sub, hw, singularChainBoundary_singularChainPush] at h
    change singularChainPush n i m - singularChainPush n i (singularChainBoundary V (n + 1) e) - _
      - _ = 0 at h
    rw [he, ← map_sub, show m - (m - m₁ - m₂) = m₁ + m₂ by abel, sub_sub, sub_eq_zero] at h
    rw [map_add, ← h]
  have h1 : Finsupp.linearCombination ℤ Γ w = Finsupp.linearCombination ℤ Γ z₁ := by
    have h : Finsupp.linearCombination ℤ Γ (singularChainBoundary W (n + 2) e') = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := ZMod 2), hΓ,
        linearCombination_zero_cochain]
    rw [he', map_sub, map_sub, map_sub,
      hΓK.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn_of_forall _ _ hKi e),
      (hΓK.mono (compl_subset_compl.2 hKC)).linearCombination_eq_zero hz₂, sub_zero, sub_zero,
      sub_eq_zero] at h
    exact h
  have h2 := hΓU.linearCombination_eq_zero hz₁
  rw [linearCombination_sub_cochain, sub_eq_zero] at h2
  have h3 : Finsupp.linearCombination ℤ (cochainCupAux μ p (q + 1) (n + 1) Ξ
      (singularCoboundary (ZMod 2) W (ZMod 2) q Ψ)) z₂ = 0 :=
    ((hΨ.singularCoboundary (ZMod 2)).cochainCupAux_right μ p (n + 1) Ξ).linearCombination_eq_zero
      hz₂
  have h4 := linearCombination_cochainCupAux_boundary (R := ZMod 2) μ
    (show n + 1 = p + q + 1 by omega) Ξ Ψ (z₁ + z₂)
  rw [hz, map_add (Finsupp.linearCombination ℤ (cochainCupAux μ (p + 1) q (n + 1) _ Ψ)),
    (hΞ.cochainCupAux_left μ q (n + 1) Ψ).linearCombination_eq_zero hz₁,
    (hΨ.cochainCupAux_right μ (p + 1) (n + 1) _).linearCombination_eq_zero hz₂, zero_add, zero_add,
    map_add (Finsupp.linearCombination ℤ _) z₁, h3, add_zero, ← h2, ← h1] at h4
  change Finsupp.linearCombination ℤ (cochainCupAux μ p q n Ξ Ψ) _ = _ at h4
  rw [← linearCombination_singularCochainMap_eq (R := ZMod 2), singularCochainMap_cochainCupAux,
    map_add, IsVanishingOn.linearCombination_eq_zero (φ := cochainCupAux μ p q n _ _)
    ((hΨ.singularCochainMap (ZMod 2) i).cochainCupAux_right μ p n _) hm₂, add_zero] at h4
  rw [h4]
  rcases neg_one_pow_eq_or ℤ p with h | h <;> simp [h]

/-- **Extension of cocycles over a filling.**  A cocycle of the boundary with its support in an open
set `U`, whose products with the restrictions of the cocycles of `U` are zero, extends with its
support in `U`. -/
theorem exists_extension [CompactSpace V] [T2Space W] {n p q : ℕ} (hpq : p + q = n)
    (hc : IsOpenEmbedding c) (hci : ∀ v, c (⟨0, left_mem_Ico.2 one_pos⟩, v) = i v) {M : Set W}
    (hM : M = (range i)ᶜ) {O : singularChain V n → V → Prop} (hO : IsOrientation O)
    {O' : singularChain M (n + 1) → M → Prop} (hO' : IsOrientation O') {w : singularChain W (n + 1)}
    {m : singularChain V n} (hw : singularChainBoundary W (n + 1) w = singularChainPush n i m)
    (hm : singularChainBoundary V n m = 0) (hmO : IsOrientedFundamentalChain O univ m)
    (hwO : ∀ K : Set M, IsCompact K → ∀ μ, IsOrientedFundamentalChain O' K μ →
      HomologousRel (Subtype.val '' K)ᶜ w
        (singularChainPush (n + 1) ⟨Subtype.val, continuous_subtype_val⟩ μ))
    {U : Set W} (hU : IsOpen U) {S : Set V} (hUS : ∀ t v, c (t, v) ∈ U ↔ v ∈ S) {K : Set V}
    (hK : IsCompact K) (hKS : K ⊆ S) {β : singularCochain V (ZMod 2) q}
    (hβ : singularCoboundary (ZMod 2) V (ZMod 2) q β = 0) (hβK : IsVanishingOn β Kᶜ)
    (h : ∀ Ξ : singularCochain W (ZMod 2) p,
      IsVanishingOn (singularCoboundary (ZMod 2) W (ZMod 2) p Ξ) U → ∀ μ ∈ singularChainsIn V S n,
        IsOrientedFundamentalChain O K μ → Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q n
            (singularCochainMap (ZMod 2) (ZMod 2) p i Ξ) β) μ = 0) :
    ∃ ω : singularCochain W (ZMod 2) q, singularCoboundary (ZMod 2) W (ZMod 2) q ω = 0 ∧
      singularCochainMap (ZMod 2) (ZMod 2) q i ω = β ∧
        ∃ C, IsClosed C ∧ C ⊆ U ∧ IsVanishingOn ω Cᶜ := by
  subst hM hpq
  obtain ⟨Ψ, hΨi, hΨ, hΨd⟩ := exists_collarCochain hc hci hβ hK hβK
  set C := c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2} ×ˢ K) with hCdef
  set K₁ := c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) = 1 / 2} ×ˢ K) with hK₁def
  have hCc : IsCompact C := ((isCompact_setOf_le one_half_lt_one).prod hK).image c.continuous
  have hK₁c : IsCompact K₁ := by
    refine IsCompact.image (IsCompact.prod ?_ hK) c.continuous
    convert isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ : Ico (0 : ℝ) 1))
    ext t
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hCU : C ⊆ U := by
    rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    exact (hUS t v).2 (hKS hv)
  have hKC : K₁ ⊆ C := image_mono (prod_mono (fun t ht => le_of_eq ht) subset_rfl)
  have h0 : ∀ v t v', c (t, v') = i v → (t : ℝ) = 0 ∧ v' = v := fun v t v' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (h.trans (hci v).symm))
    exact ⟨congrArg Subtype.val h1, h2⟩
  have hKi : ∀ v, i v ∉ K₁ := by
    rintro v ⟨⟨t, v'⟩, ⟨ht, -⟩, h⟩
    have h1 := (h0 v t v' h).1
    have h2 : (t : ℝ) = 1 / 2 := ht
    norm_num [h1] at h2
  have hiC : i ⁻¹' C = K := by
    ext v
    constructor
    · rintro ⟨⟨t, v'⟩, ⟨-, hv⟩, h⟩
      exact (h0 v t v' h).2 ▸ hv
    · exact fun hv => ⟨(⟨0, left_mem_Ico.2 one_pos⟩, v),
        ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, hv⟩, hci v⟩
  have hiU : i ⁻¹' U = S := Set.ext fun v => by rw [mem_preimage, ← hci]; exact hUS _ _
  -- the interior
  let j : C(↥(range i)ᶜ, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j :=
    (isCompact_range i.continuous).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hrj : range j = (range i)ᶜ := Subtype.range_val
  have hK₁j : j '' (j ⁻¹' K₁) = K₁ := image_preimage_eq_of_subset fun x hx => by
    rw [hrj]
    rintro ⟨v, rfl⟩
    exact hKi v hx
  have hK₁' : IsCompact (j ⁻¹' K₁) := hj.isInducing.isCompact_iff.2 (by rwa [hK₁j])
  -- the push into the interior
  set A := c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 4} ×ˢ univ)
  have hA : IsClosed A :=
    (((isCompact_setOf_le (by norm_num)).prod isCompact_univ).image c.continuous).isClosed
  obtain ⟨g₀, hg₀, hg₀A⟩ := exists_collarPush hc (a := 1 / 4) (by norm_num)
  have hg₀i : ∀ x, g₀ x ∉ range i := fun x => by
    rintro ⟨v, hv⟩
    by_cases hx : x ∈ A
    · obtain ⟨⟨t, v'⟩, -, rfl⟩ := hx
      have h1 := (h0 _ _ _ ((hg₀ t v').symm.trans hv.symm)).1
      have h2 : (1 / 4 : ℝ) ≤ (max t ⟨1 / 4, by norm_num⟩ : Ico (0 : ℝ) 1) :=
        le_max_right t (⟨1 / 4, by norm_num⟩ : Ico (0 : ℝ) 1)
      norm_num [h1] at h2
    · rw [hg₀A x hx] at hv
      exact hx ⟨(⟨0, left_mem_Ico.2 one_pos⟩, v), ⟨show (0 : ℝ) ≤ 1 / 4 by norm_num, mem_univ v⟩,
        (hci v).trans hv⟩
  let g : C(W, ↥(range i)ᶜ) := ⟨fun x => ⟨g₀ x, hg₀i x⟩, by fun_prop⟩
  have hgU : U ⊆ g ⁻¹' (j ⁻¹' U) := fun x hx => by
    change g₀ x ∈ U
    by_cases hxA : x ∈ A
    · obtain ⟨⟨t, v'⟩, -, rfl⟩ := hxA
      rw [hg₀]
      exact (hUS _ _).2 ((hUS _ _).1 hx)
    · rwa [hg₀A x hxA]
  have hgA : ∀ y : ↥(range i)ᶜ, j y ∉ A → g (j y) = y := fun y hy => Subtype.ext (hg₀A _ hy)
  -- the coboundary is the coboundary of a cochain with compact support in the interior of `U`
  set φ := singularCoboundary (ZMod 2) W (ZMod 2) q Ψ
  set ν := LinearMap.mul (ZMod 2) (ZMod 2)
  have hφ : singularCoboundary (ZMod 2) W (ZMod 2) (q + 1) φ = 0 :=
    singularCoboundary_sq_apply _ _ _ _ Ψ
  have hK₁A : K₁ ⊆ Aᶜ := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩ ⟨⟨t', v'⟩, ⟨ht', -⟩, he⟩
    obtain rfl := (Prod.ext_iff.1 (hc.injective he)).1
    have h1 : (t' : ℝ) = 1 / 2 := ht
    have h2 : (t' : ℝ) ≤ 1 / 4 := ht'
    norm_num [h1] at h2
  obtain ⟨μ, hμU, hμ⟩ := exists_isOrientedFundamentalChain_mem hO' hK₁'
    ((hU.inter hA.isOpen_compl).preimage j.continuous)
    (preimage_mono (subset_inter (hKC.trans hCU) hK₁A))
  obtain ⟨L, hL, hLU, η, hηL, hη⟩ := exists_coboundary_of_forall_cup_eq_zero hO'
    (show p + (q + 1) = p + q + 1 from rfl) (hU.preimage j.continuous) hK₁'
    (preimage_mono (hKC.trans hCU)) (φ := singularCochainMap (ZMod 2) (ZMod 2) (q + 1) j φ)
    (by rw [← singularCochainMap_singularCoboundary, hφ, map_zero])
    (hΨd.singularCochainMap (ZMod 2) j)
    (singularChainsIn_mono (preimage_mono inter_subset_left) _ hμU) hμ fun ψ hψ => by
      set Ξ := singularCochainMap (ZMod 2) (ZMod 2) p g ψ
      have hΞ : IsVanishingOn (singularCoboundary (ZMod 2) W (ZMod 2) p Ξ) U := by
        rw [← singularCochainMap_singularCoboundary]
        exact (hψ.singularCochainMap (ZMod 2) g).mono hgU
      obtain ⟨Γ, hΓ, hΓK, hΓU⟩ := exists_singularCoboundary_eq_zero (R := ZMod 2) hU hK₁c.isClosed
        (hKC.trans hCU) (φ := cochainCupAux ν p (q + 1) (p + (q + 1)) Ξ φ) (by
          rw [singularCoboundary_cochainCupAux, hφ, map_zero, smul_zero, add_zero]
          exact hΞ.cochainCupAux_left _ _ _ _)
        ((hΨd.cochainCupAux_right ν p _ Ξ).mono inter_subset_right)
      obtain ⟨m₁, hm₁, hm₁O, h1⟩ := exists_linearCombination_eq rfl hw hm hO hmO hU hCc.isClosed hCU
        hKC hKi hΨ hΞ hΓ hΓK hΓU
      rw [hΨi, h Ξ hΞ m₁ (hiU ▸ hm₁) (hiC ▸ hm₁O), (hwO _ hK₁' μ hμ).linearCombination_eq
        (R := ZMod 2) (by rwa [show Subtype.val '' (j ⁻¹' K₁) = K₁ from hK₁j]) hΓ] at h1
      have h2 := hΓU.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn (p + q + 1) j
        (fun _ hy => hy.1) hμU)
      have h3 : IsVanishingOn (singularCochainMap (ZMod 2) (ZMod 2) p j Ξ - ψ) (j ⁻¹' (U ∩ Aᶜ)) :=
        fun σ hσ => sub_eq_zero.2 (congrArg ψ (SingularSimplex.ext_toMap fun t => hgA _ (hσ t).2))
      have h4 := (h3.cochainCupAux_left ν (q + 1) (p + q + 1)
        (singularCochainMap (ZMod 2) (ZMod 2) (q + 1) j φ)).linearCombination_eq_zero hμU
      rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at h4
      rw [← h4, ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq]
      rw [linearCombination_sub_cochain, sub_eq_zero] at h2
      exact h2.symm.trans h1
  -- subtract that cochain
  obtain ⟨η₀, hη₀, hη₀L⟩ := exists_isVanishingOn_image hj.injective η
  replace hη₀L := hη₀L L hηL
  have hLc : IsClosed (j '' L ∪ K₁) := ((hL.image j.continuous).union hK₁c).isClosed
  obtain ⟨ω, hω, hωj, hωL⟩ := exists_isVanishingOn_coboundary_union (R := ZMod 2) hj.isOpen_range
    hLc.isOpen_compl (Ψ - η₀) (isVanishingOn_range hj.isEmbedding (by
      rw [singularCochainMap_singularCoboundary, map_sub, map_sub, hη₀, hη,
        singularCochainMap_singularCoboundary, sub_self]))
    (by
      rw [map_sub]
      exact (hΨd.mono (compl_subset_compl.2 subset_union_right)).sub
        ((hη₀L.mono (compl_subset_compl.2 subset_union_left)).singularCoboundary (ZMod 2)))
  have hiL : ∀ v, i v ∈ (j '' L ∪ K₁)ᶜ := by
    rintro v (⟨y, -, hy⟩ | hv)
    · exact y.2 ⟨v, hy.symm⟩
    · exact hKi v hv
  refine ⟨ω, ?_, ?_, C ∪ j '' L, hCc.isClosed.union (hL.image j.continuous).isClosed,
    union_subset hCU (image_subset_iff.2 hLU), ?_⟩
  · rw [← isVanishingOn_univ_iff]
    refine hω.mono fun x _ => ?_
    by_cases hx : x ∈ range i
    · obtain ⟨v, rfl⟩ := hx
      exact Or.inr (hiL v)
    · exact Or.inl (hrj.ge hx)
  · rw [← hΨi, ← sub_eq_zero, ← map_sub]
    have h1 := hωL.sub (hη₀L.mono (compl_subset_compl.2 subset_union_left))
    rw [show ω - (Ψ - η₀) - η₀ = ω - Ψ by abel] at h1
    exact funext fun σ => h1 _ fun t => hiL _
  · have h1 := (hωL.mono (compl_subset_compl.2 (union_subset subset_union_right
      (hKC.trans subset_union_left)))).add ((hΨ.mono (compl_subset_compl.2 subset_union_left)).sub
        (hη₀L.mono (compl_subset_compl.2 subset_union_right)))
    rwa [sub_add_cancel] at h1

end AlgebraicTopology.ModTwo
