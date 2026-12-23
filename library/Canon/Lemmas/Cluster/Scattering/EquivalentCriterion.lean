/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ClusterUnique

/-!
# Equivalent diagrams have the same wall functions at generic points

For consistent diagrams with multipliers the path-ordered products are the transports of the
rescaled wall functions, and across a generic point of a hyperplane the transport is the crossing
of the product of the functions there. So equivalence is equality of these products, as in
Lemma 1.9 of Gross, Hacking, Keel and Kontsevich.

## Main statements

* `Cluster.ScatteringDiagram.isEquivalent_iff_wallFunctionAt`.
-/

noncomputable section

open Matrix Finset Filter Topology

namespace Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [Field k] [CharZero k] {𝔇 𝔇' : ScatteringDiagram B k} {d : ι → ℕ+}

omit [DecidableEq ι] in
/-- The wall functions of the rescaled diagram are the powers of those of the diagram. -/
theorem wallFunctionAt_rescale (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) :
    (𝔇.rescale d).wallFunctionAt n y =
      ratPower (𝔇.wallFunctionAt n y) (rescaleExponent d n) := by
  ext j
  rw [(𝔇.rescale d).coeff_wallFunctionAt hn hy (le_refl (j * n.degree)),
    𝔇.wallProductAt_rescale _ y fun W hW => hy.normal_eq hn W.normal_primitive
      (W.intPairing_eq_zero (mem_wallsAt.1 hW).2.1)]
  refine coeff_ratPower_congr (𝔇.constantCoeff_wallProductAt _ _)
    (𝔇.constantCoeff_wallFunctionAt _ _) _ fun i hi => ?_
  rw [𝔇.coeff_wallFunctionAt hn hy (Nat.mul_le_mul_right _ hi)]

omit [CharZero k] in
/-- Near a generic point of a hyperplane there are two generic points on its two sides. -/
theorem exists_mem_sign {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : intPairing (wallNormal n) x = 0) {V : Set (ι → ℝ)} (hV : IsOpen V) (hxV : x ∈ V)
    {σ : SignType} (hσ : σ ≠ 0) :
    ∃ a ∈ V, IsGenericOn 0 a ∧ SignType.sign (intPairing (wallNormal n) a) = σ := by
  set c : ι → ℝ := Int.cast ∘ wallNormal n
  have hc : 0 < intPairing (wallNormal n) c := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ?_
    exact wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)
      (funext fun i => by simpa [c] using congrFun (dotProduct_self_eq_zero.1 h.symm) i)
  have hlim : Tendsto (fun s : ℝ => x + (s * ((σ : ℤ) : ℝ)) • c) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous fun s : ℝ => x + (s * ((σ : ℤ) : ℝ)) • c := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  set U := V ∩ {w | 0 < ((σ : ℤ) : ℝ) * intPairing (wallNormal n) w}
  obtain ⟨s, hs, hs0⟩ := ((hlim.eventually (hV.mem_nhds hxV)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have hsU : x + (s * ((σ : ℤ) : ℝ)) • c ∈ U := by
    refine ⟨hs, ?_⟩
    rw [Set.mem_ofPred_eq, intPairing_add_right, intPairing_smul_right, hx, zero_add]
    have hσ2 : (0 : ℝ) < ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) := by
      rcases SignType.trichotomy σ with rfl | rfl | rfl <;> simp at hσ ⊢
    nlinarith [mul_pos (mul_pos (Set.mem_Ioi.1 hs0) hσ2) hc]
  obtain ⟨a, ⟨ha, han⟩, hag⟩ := exists_isGenericOn_zero_mem
    (hV.inter (isOpen_lt continuous_const (continuous_const.mul (continuous_intPairing _)))) hsU
  refine ⟨a, ha, hag, ?_⟩
  rw [Set.mem_ofPred_eq] at han
  rcases SignType.trichotomy σ with rfl | rfl | rfl
  · exact sign_eq_neg_one_iff.2 (by simpa using han)
  · exact absurd rfl hσ
  · exact sign_eq_one_iff.2 (by simpa using han)

/-- Equivalent diagrams have the same transports. -/
theorem IsEquivalent.pathTransport_eq (hd : HasMultipliers B d) (hB : ∀ i j : ex, B i j = -B j i)
    (h : 𝔇.IsConsistent d) (h' : 𝔇'.IsConsistent d) (he : 𝔇.IsEquivalent d 𝔇') {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) :
    pathTransport B (1 : kˣ) (𝔇.rescale d).wallFunctionAt a b =
      pathTransport B (1 : kˣ) (𝔇'.rescale d).wallFunctionAt a b := by
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self, pathTransport_self]
  obtain ⟨γ, hγ, rfl, rfl, -⟩ := exists_isGenericPath_segment hne ha hb isOpen_univ
    fun _ _ => Set.mem_univ _
  have hF := (𝔇.rescale d).isConsistentFamily_wallFunctionAt hB (h.isQuantumConsistent_rescale hd)
  have hF' := (𝔇'.rescale d).isConsistentFamily_wallFunctionAt hB
    (h'.isQuantumConsistent_rescale hd)
  funext m
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  obtain ⟨l, hl, -⟩ := hts.exists_isCrossingList hB 𝔇 (1 : kˣ)
  obtain ⟨l', hl', -⟩ := hts.exists_isCrossingList hB 𝔇' (1 : kˣ)
  have htr : ∀ (D : ScatteringDiagram B k) (L : List (ℝ × Wall B k)),
      D.IsCrossingList γ ν.degree L →
      ∀ x ∈ L, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0 := by
    intro D L hL x hx
    obtain ⟨ht0, ht1, hW, -, hmem⟩ := (hL.2.2 x).1 hx
    exact (hγ.isAdmissiblePath D).2.2.2.2.2 _ ⟨ht0.le, ht1.le⟩ _ hW hmem
  have hT : ∀ (D : ScatteringDiagram B k), IsConsistentFamily B 1 (D.rescale d).wallFunctionAt →
      ∀ L, D.IsCrossingList γ ν.degree L → ∀ μ : ι → ℤ,
        MvPowerSeries.coeff ν (pathTransport B (1 : kˣ) (D.rescale d).wallFunctionAt (γ 0) (γ 1) μ) =
          MvPowerSeries.coeff ν
            (pathOrderedProduct 1 γ (L.map fun x => (x.1, x.2.rescale d)) μ) := by
    intro D hD L hL μ
    obtain ⟨U₀, U₁, -, -, hx₀, hx₁, hU⟩ :=
      exists_agreeTo_pathOrderedProduct hB hD (hγ.isAdmissiblePath _) (hL.rescale (d := d))
    exact hU _ hx₀ _ hx₁ ha hb μ ν le_rfl
  rw [hT 𝔇 hF l hl, hT 𝔇' hF' l' hl']
  have hpol : ∀ (D : ScatteringDiagram B k) (L : List (ℝ × Wall B k)),
      D.IsCrossingList γ ν.degree L →
      IsLinePolynomial (pathOrderedProduct 1 γ (L.map fun x => (x.1, x.2.rescale d))) := by
    intro D L hL
    refine isLinePolynomial_pathOrderedProduct γ _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [Wall.rescale_normal]
    exact htr D L hL x hx
  refine IsLinePolynomial.coeff_eq_of_forall_multiple (hpol 𝔇 l hl) (hpol 𝔇' l' hl')
    (Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)) ν (fun μ => ?_) m
  have hμ := isMultiplierExponent_lcm_smul d μ
  rw [← classicalPathOrderedProduct_eq hd γ l (htr 𝔇 l hl) _ hμ,
    ← classicalPathOrderedProduct_eq hd γ l' (htr 𝔇' l' hl') _ hμ]
  exact he γ (hγ.isAdmissiblePath 𝔇) (hγ.isAdmissiblePath 𝔇') ν l l' hl hl' _ hμ

/-- Consistent diagrams with the same multipliers are equivalent exactly when they have the same
products of wall functions at every generic point of every hyperplane. -/
theorem isEquivalent_iff_wallFunctionAt (hd : HasMultipliers B d)
    (hB : ∀ i j : ex, B i j = -B j i) (h : 𝔇.IsConsistent d) (h' : 𝔇'.IsConsistent d) :
    𝔇.IsEquivalent d 𝔇' ↔ ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → 𝔇.wallFunctionAt n y = 𝔇'.wallFunctionAt n y := by
  have hF := (𝔇.rescale d).isConsistentFamily_wallFunctionAt hB (h.isQuantumConsistent_rescale hd)
  have hF' := (𝔇'.rescale d).isConsistentFamily_wallFunctionAt hB
    (h'.isQuantumConsistent_rescale hd)
  constructor
  · intro he n hn y hy
    refine ratPower_injective (normalMultiplier_ne_zero d n) (multiplierLcm_ne_zero d)
      (𝔇.constantCoeff_wallFunctionAt n y) (𝔇'.constantCoeff_wallFunctionAt n y) ?_
    rw [← rescaleExponent, ← wallFunctionAt_rescale 𝔇 d hn hy,
      ← wallFunctionAt_rescale 𝔇' d hn hy]
    ext j
    set N := j * n.degree
    obtain ⟨V, hVo, hVc, hyV, hsub, hin⟩ := (𝔇.rescale d).exists_convex_nhds N y
    obtain ⟨V', hVo', hVc', hyV', hsub', hin'⟩ := (𝔇'.rescale d).exists_convex_nhds N y
    obtain ⟨a, ha, hga, has⟩ :=
      exists_mem_sign hn hy.1 (hVo.inter hVo') ⟨hyV, hyV'⟩ (σ := 1) (by decide)
    obtain ⟨b, hb, hgb, hbs⟩ :=
      exists_mem_sign hn hy.1 (hVo.inter hVo') ⟨hyV, hyV'⟩ (σ := -1) (by decide)
    have hnorm : ∀ D : ScatteringDiagram B k, ∀ W ∈ D.wallsAt N y, W.normal = n :=
      fun D W hW => hy.normal_eq hn W.normal_primitive (W.intPairing_eq_zero (mem_wallsAt.1 hW).2.1)
    have e := agreeTo_pathTransport_cross hB hF (hy.notMem_singularLocus _) hn hy.1 (hnorm _) hVo
      hVc hyV hsub hin (σ := -1) (by decide) ha.1 hb.1 hga hgb (by rw [has, neg_neg]) hbs
    have e' := agreeTo_pathTransport_cross hB hF' (hy.notMem_singularLocus _) hn hy.1 (hnorm _)
      hVo' hVc' hyV' hsub' hin' (σ := -1) (by decide) ha.2 hb.2 hga hgb (by rw [has, neg_neg]) hbs
    obtain ⟨m, hm⟩ := exists_wallHeight_eq_one (ι := ι) hn
    have hN : (j • n).degree ≤ N := by rw [map_nsmul, smul_eq_mul]
    have key : ∀ f : PowerSeries k, PowerSeries.constantCoeff f = 1 →
        MvPowerSeries.coeff (j • n) (wallAutomorphism (1 : kˣ) n f (-1) m) =
          PowerSeries.coeff j f := by
      intro f hf
      rw [wallAutomorphism, coeff_monomialAutomorphism_nsmul 1 (ne_zero_of_gcd_eq_one hn), hm,
        crossingSeries_one_eq_ratPower hf 1 (by decide), one_zpow, Units.val_one, one_mul]
      norm_num
      rw [show ratPower f (1 : ℚ) = f by simpa using ratPower_natCast hf 1]
    rw [(𝔇.rescale d).coeff_wallFunctionAt hn hy (le_refl N),
      (𝔇'.rescale d).coeff_wallFunctionAt hn hy (le_refl N),
      ← key _ ((𝔇.rescale d).constantCoeff_wallProductAt N y),
      ← key _ ((𝔇'.rescale d).constantCoeff_wallProductAt N y), ← e m _ hN, ← e' m _ hN,
      he.pathTransport_eq hd hB h h' hga hgb]
  · intro hw γ hγ hγ' ν l l' hl hl' m hm
    have htr : ∀ (D : ScatteringDiagram B k) (L : List (ℝ × Wall B k)), D.IsAdmissiblePath γ →
        D.IsCrossingList γ ν.degree L →
        ∀ x ∈ L, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0 := by
      intro D L hD hL x hx
      obtain ⟨ht0, ht1, hW, -, hmem⟩ := (hL.2.2 x).1 hx
      exact hD.2.2.2.2.2 _ ⟨ht0.le, ht1.le⟩ _ hW hmem
    rw [classicalPathOrderedProduct_eq hd γ l (htr 𝔇 l hγ hl) m hm,
      classicalPathOrderedProduct_eq hd γ l' (htr 𝔇' l' hγ' hl') m hm]
    obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hU⟩ := exists_agreeTo_pathOrderedProduct hB hF
      ((isAdmissiblePath_rescale_iff 𝔇 d γ).2 hγ) (hl.rescale (d := d))
    obtain ⟨U₀', U₁', hU₀', hU₁', hx₀', hx₁', hU'⟩ := exists_agreeTo_pathOrderedProduct hB hF'
      ((isAdmissiblePath_rescale_iff 𝔇' d γ).2 hγ') (hl'.rescale (d := d))
    obtain ⟨a, ha, hag⟩ := exists_isGenericOn_zero_mem (hU₀.inter hU₀')
      (show γ 0 ∈ U₀ ∩ U₀' from ⟨hx₀, hx₀'⟩)
    obtain ⟨b, hb, hbg⟩ := exists_isGenericOn_zero_mem (hU₁.inter hU₁')
      (show γ 1 ∈ U₁ ∩ U₁' from ⟨hx₁, hx₁'⟩)
    rw [← hU a ha.1 b hb.1 hag hbg m ν le_rfl, ← hU' a ha.2 b hb.2 hag hbg m ν le_rfl,
      hF.pathTransport_congr hF' (fun n hn y hy j => by
        rw [wallFunctionAt_rescale 𝔇 d hn hy, wallFunctionAt_rescale 𝔇' d hn hy, hw n hn y hy])
        hag hbg]

end Cluster.ScatteringDiagram
