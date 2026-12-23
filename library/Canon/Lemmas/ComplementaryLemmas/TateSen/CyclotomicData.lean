import Canon.Lemmas.ComplementaryLemmas.TateSen.CyclotomicGroup

open Filter Topology

namespace ComplementaryLemmas.TateSen

variable {p : ℕ} [hp : Fact p.Prime]

/-- An automorphism of `ℚ_p(μ_{p^∞})`, `p` odd, is transversal to the `n`-th layer as soon as the
closed subgroup it generates contains the automorphisms with cyclotomic character `(1 + p)^{p^m}`,
`m ≥ n`. -/
theorem isTransversal_of_mem_closure (hp2 : p ≠ 2) {n : ℕ} {γ : Gal(CyclotomicTower p/ℚ_[p])}
    (h : ∀ m ≥ n, ∀ g, character p g = onePlus p ^ p ^ m →
      g ∈ closure (Subgroup.zpowers γ : Set Gal(CyclotomicTower p/ℚ_[p]))) :
    IsTransversal p n γ := by
  intro k ζ hζ hζ'
  obtain ⟨m, hm⟩ := exists_isPrimitiveRoot p hζ
  have hnm : n + 1 < m := by
    by_contra hle
    push Not at hle
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hle
    exact hζ' (by rw [hi, pow_add, pow_mul, hm.pow_eq_one, one_pow])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
  obtain ⟨g, hg⟩ := surjective_character p (onePlus p ^ p ^ m)
  obtain ⟨h1, h2⟩ := toZModPow_onePlus_pow p hp2 m
  have hgζ : g ζ ≠ ζ := fun h' => h2 (hg ▸ (apply_eq_self_iff g hm).1 h')
  have hgζp : g (ζ ^ p) = ζ ^ p :=
    (apply_eq_self_iff g (hm.pow (pow_pos hp.out.pos _) (pow_succ' p (m + 1)))).2 (hg.symm ▸ h1)
  have hint : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
  have := IntermediateField.adjoin.finiteDimensional hint
  have hU : {f : Gal(CyclotomicTower p/ℚ_[p]) | g⁻¹ * f ∈
      (IntermediateField.adjoin ℚ_[p] {ζ}).fixingSubgroup} ∈ 𝓝 g := by
    refine IsOpen.mem_nhds ?_ (by simp)
    exact (IntermediateField.fixingSubgroup_isOpen
      (IntermediateField.adjoin ℚ_[p] {ζ})).preimage (continuous_const_mul g⁻¹)
  obtain ⟨f, hf, hf'⟩ := mem_closure_iff_nhds.1 (h m (by omega) g hg) _ hU
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf'
  have hfζ : (γ ^ k) ζ = g ζ := by
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf ζ
      (IntermediateField.mem_adjoin_simple_self _ ζ)
    rw [AlgEquiv.mul_apply] at this
    have h3 := congrArg g this
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h3
  have hfζp : (γ ^ k) (ζ ^ p) = ζ ^ p := by rw [map_pow, hfζ, ← map_pow, hgζp]
  have hstab : ∀ x : CyclotomicTower p, (γ ^ k) x = x ↔ (γ ^ k.natAbs) x = x := by
    intro x
    have e : ∀ f : Gal(CyclotomicTower p/ℚ_[p]), f x = x ↔
        f ∈ MulAction.stabilizer Gal(CyclotomicTower p/ℚ_[p]) x := fun _ => Iff.rfl
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk, zpow_natCast, Int.natAbs_natCast]
    · rw [hk, e, e, zpow_neg, inv_mem_iff, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
  exact ⟨k.natAbs, fun h' => hgζ (hfζ ▸ (hstab ζ).2 h'), (hstab _).1 hfζp⟩

/-- For odd `p` every `p`-adic integer congruent to `1` modulo `p` is a `p`-adic power of
`1 + p`. -/
theorem mem_range_onePlusHom (hp2 : p ≠ 2) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow 1 (u : ℤ_[p]) = 1) : u ∈ Set.range (onePlusHom p) := by
  obtain ⟨γ, hγ⟩ := surjective_character p (onePlus p)
  have htrans : IsTransversal p 0 γ := by
    refine isTransversal_of_mem_closure hp2 fun m _ g hg => subset_closure ?_
    rw [← hγ, ← map_pow] at hg
    rw [injective_character p hg]
    exact pow_mem (Subgroup.mem_zpowers γ) _
  have hγl : ∀ x ∈ layer p (CyclotomicTower p) 0, γ x = x := fun x hx => by
    refine apply_eq_of_mem_layer p (fun ζ hζ => ?_) hx
    have h1 := (toZModPow_onePlus_pow p hp2 0).1
    rw [show onePlus p ^ p ^ 0 = onePlus p by rw [pow_zero, pow_one]] at h1
    rw [character_spec γ hζ, hγ, h1,
      ZMod.val_one'' (by rw [zero_add, pow_one]; exact hp.out.ne_one), pow_one]
  obtain ⟨g, rfl⟩ := surjective_character p u
  have hg : g ∈ closure (Subgroup.zpowers γ : Set Gal(CyclotomicTower p/ℚ_[p])) := by
    let H : ClosedSubgroup Gal(CyclotomicTower p/ℚ_[p]) :=
      ⟨(Subgroup.zpowers γ).topologicalClosure, (Subgroup.zpowers γ).isClosed_topologicalClosure⟩
    have hfix := InfiniteGalois.fixingSubgroup_fixedField H
    have hmem : g ∈ H.1 := by
      rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hγx : γ x = x := (IntermediateField.mem_fixedField_iff _ _).1 hx γ
        (subset_closure (Subgroup.mem_zpowers γ))
      have hx0 : x - normTrace p 0 x = 0 := htrans.eq_zero
        (by rw [map_sub, normTrace_of_mem p (normTrace_mem p 0 x), sub_self])
        (by rw [map_sub, hγx, hγl _ (normTrace_mem p 0 x)])
      have hxl : x ∈ layer p (CyclotomicTower p) 0 := by
        rw [sub_eq_zero.1 hx0]
        exact normTrace_mem p 0 x
      refine apply_eq_of_mem_layer p (fun ζ hζ => ?_) hxl
      rw [character_spec g hζ, hu,
        ZMod.val_one'' (by rw [zero_add, pow_one]; exact hp.out.ne_one), pow_one]
    exact hmem
  have hcl : IsClosed (Set.range (onePlusHom p)) := by
    have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
    exact (isCompact_range (map_continuous (onePlusHom p))).isClosed
  refine hcl.closure_subset_iff.2 ?_ (image_closure_subset_closure_image
    (map_continuous (character p)) (Set.mem_image_of_mem _ hg))
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
  exact ⟨Multiplicative.ofAdd 1 ^ k, by rw [map_zpow, map_zpow, hγ, onePlus]⟩

/-- For odd `p` the `p`-adic powers of `1 + p` form an open subgroup of `ℤ_p^×`. -/
theorem isOpen_range_onePlusHom (hp2 : p ≠ 2) : IsOpen (Set.range (onePlusHom p)) := by
  refine Subgroup.isOpen_of_mem_nhds (onePlusHom p).toMonoidHom.range (g := 1) ?_
  have h : {u : ℤ_[p]ˣ | ‖(u : ℤ_[p]) - 1‖ < 1} ∈ 𝓝 (1 : ℤ_[p]ˣ) :=
    (isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const).mem_nhds
      (by simp)
  refine Filter.mem_of_superset h fun u hu => ?_
  refine mem_range_onePlusHom hp2 ?_
  have hu' : (u : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.2 hu
  rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hu'
  exact hu'

variable (p) in
/-- The topology of `ℤ_p` is the `p`-adic one. -/
theorem isAdic_padicInt : IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hball : ∀ n : ℕ, ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := fun n => by
    ext x
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, mem_closedBall_zero_iff,
      PadicInt.norm_le_pow_iff_mem_span_pow]
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hball]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by linarith) _).ne'
  · obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    exact ⟨n, hball n ▸ (Metric.closedBall_subset_ball hn).trans hs⟩

/-- The first input of the Tate–Sen formalism for the cyclotomic character of `ℚ_p`, `p` odd: the
group `Gal(ℚ_p(μ_{p^∞})/ℚ_p)` with its cyclotomic character, an isomorphism onto `ℤ_p^×`. -/
noncomputable def cyclotomicData (hp2 : p ≠ 2) :
    _root_.TateSen.GroupData p Gal(CyclotomicTower p/ℚ_[p]) ℤ_[p] where
  isAdic := isAdic_padicInt p
  isAdicComplete := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  ψ := character p
  exists_zp := ⟨onePlusHom p, injective_onePlusHom p, fun u _ => surjective_character p u,
    (isOpen_range_onePlusHom hp2).preimage continuous_subtype_val⟩

/-- The cyclotomic character of `ℚ_p(μ_{p^∞})` has trivial kernel. -/
theorem cyclotomicData_H₀ (hp2 : p ≠ 2) : (cyclotomicData hp2).H₀ = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).2 (injective_character p)

/-- `(1 + p)^{p^m} ∈ Γ_n` for `m ≥ n`. -/
theorem onePlus_pow_mem_gammaPow (hp2 : p ≠ 2) {n m : ℕ} (h : n ≤ m) :
    onePlus p ^ p ^ m ∈ (cyclotomicData hp2).gammaPow n := by
  refine ⟨onePlus p ^ p ^ (m - n), ⟨surjective_character p _, ?_⟩, ?_⟩
  · refine ((tendsto_add_atTop_iff_nat (m - n)).2 (tendsto_onePlus_pow p)).congr fun k => ?_
    rw [← pow_mul, ← pow_add, add_comm]
  · simp only
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h]

end ComplementaryLemmas.TateSen
