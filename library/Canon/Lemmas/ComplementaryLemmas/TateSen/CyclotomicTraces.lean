import Canon.Lemmas.ComplementaryLemmas.TateSen.CompletedTrace

open Filter Topology UniformSpace

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime]

/-- Tate's normalized traces for `ℚ_p(μ_{p^∞})`: the layers `ℚ_p(μ_{p^{n+1}})` and the normalized
traces of the completion onto them, for every subgroup `H` (only the trivial one matters, the
cyclotomic character being injective on `Gal(ℚ_p(μ_{p^∞})/ℚ_p)`). -/
noncomputable def tateTraces :
    _root_.TateSen.NormalizedTraces Gal(CyclotomicTower p/ℚ_[p]) ℤ_[p] (CompletedTower p) :=
  ⟨1, fun _ => 0, fun _ n => completedLayer p n, fun _ n => completedTrace p n⟩

variable {p}

/-- Every element is fixed by the trivial subgroup. -/
theorem mem_fixedPoints_of_eq_bot {H : Subgroup Gal(CyclotomicTower p/ℚ_[p])} (hH : H = ⊥)
    (x : CompletedTower p) : x ∈ MulAction.fixedPoints H (CompletedTower p) := by
  subst hH
  rintro ⟨h, hh⟩
  obtain rfl := Subgroup.mem_bot.1 hh
  exact one_smul _ x

/-- Membership in the kernel of Tate's normalized trace, for the trivial subgroup. -/
theorem mem_ker_tateTraces {H : Subgroup Gal(CyclotomicTower p/ℚ_[p])} (hH : H = ⊥) {n : ℕ}
    {x : CompletedTower p} : x ∈ (tateTraces p).ker H n ↔ completedTrace p n x = 0 :=
  and_iff_right (mem_fixedPoints_of_eq_bot hH x)

/-- Tate's normalized traces for `ℚ_p(μ_{p^∞})`, `p` odd, satisfy the second Tate–Sen axiom. -/
theorem tateTraces_isTS2 (hp2 : p ≠ 2) :
    (tateTraces p).IsTS2 (cyclotomicData hp2) (cyclotomicValuedAlgebra p) := by
  have hbot : ∀ H, (cyclotomicData hp2).IsOpenNormal H → H = ⊥ := fun H hH =>
    le_bot_iff.1 (cyclotomicData_H₀ hp2 ▸ hH.1.1)
  refine ⟨⟨one_pos, fun H hH => ⟨fun m _ n _ hmn => ?_, fun x _ C => ?_, fun n _ =>
    ⟨fun x _ => mem_fixedPoints_of_eq_bot (hbot H hH) x, fun x hx => ?_,
      fun _ _ _ _ => ⟨le_rfl, fun _ _ => rfl⟩, fun x _ => ⟨completedTrace_mem p n x, ?_⟩,
      fun a ha => completedTrace_of_mem p ha, fun a ha x _ y _ => ?_⟩⟩⟩,
    fun H hH n _ g x => ⟨?_, fun _ => smul_completedTrace p n g x⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, layer_mono p hmn ha, rfl⟩
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨N, hN⟩ := exists_norm_completedTrace_sub_le p x
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) (-C))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (coe_le_normV_iff p _ C).2 (hN n hn)
  · refine (isClosed_completedLayer p n).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨y, hy, h⟩ := hx k
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    refine ((coe_le_normV_iff p (x - y) k).1 h).trans_lt ?_
    rwa [Real.rpow_neg (by linarith), Real.rpow_natCast, ← inv_pow]
  · refine (normV_le_add_iff p _ _ 1).2 ?_
    rw [Real.rpow_one]
    exact norm_completedTrace_le p n x
  · exact (completedTrace_add p n _ _).trans (by rw [completedTrace_mul p ha]; rfl)
  · have key : ∀ (g : Gal(CyclotomicTower p/ℚ_[p])) (x : CompletedTower p),
        x ∈ completedLayer p n → g • x ∈ completedLayer p n := fun g x hx => by
      have h := completedTrace_mem p n (g • x)
      rwa [← smul_completedTrace, completedTrace_of_mem p hx] at h
    exact ⟨fun h => inv_smul_smul g x ▸ key g⁻¹ _ h, key g x⟩

/-- An open subgroup contains the automorphisms with cyclotomic character `(1 + p)^{p^m}`, `m` large
enough. -/
theorem exists_forall_mem (G : Subgroup Gal(CyclotomicTower p/ℚ_[p]))
    (hG : IsOpen (G : Set Gal(CyclotomicTower p/ℚ_[p]))) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ g, character p g = onePlus p ^ p ^ m → g ∈ G := by
  have hcl : IsClosed (character p '' (G : Set Gal(CyclotomicTower p/ℚ_[p]))ᶜ) :=
    (hG.isClosed_compl.isCompact.image (map_continuous (character p))).isClosed
  have h1 : (1 : ℤ_[p]ˣ) ∉ character p '' (G : Set Gal(CyclotomicTower p/ℚ_[p]))ᶜ := by
    rintro ⟨g, hg, hg1⟩
    rw [← map_one (character p)] at hg1
    exact hg (injective_character p hg1 ▸ one_mem G)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_onePlus_pow p).eventually (hcl.isOpen_compl.mem_nhds h1))
  exact ⟨M, fun m hm g hg => by_contra fun hgG => hM m hm ⟨g, hgG, hg⟩⟩

/-- Tate's normalized traces for `ℚ_p(μ_{p^∞})`, `p` odd, satisfy the third Tate–Sen axiom for those
`γ` that, together with `H = G ∩ H₀`, generate a closed subgroup containing the part of `G` above
`Γ_n`: there `γ - 1` is bijective on the kernel of the normalized trace, with an inverse bounded by
`p²`. -/
theorem tateTraces_ts3 (hp2 : p ≠ 2) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ G : Subgroup Gal(CyclotomicTower p/ℚ_[p]),
      IsOpen (G : Set Gal(CyclotomicTower p/ℚ_[p])) → G.Normal →
        ∃ nG, max ((cyclotomicData hp2).n₁ G)
            ((tateTraces p).threshold (G ⊓ (cyclotomicData hp2).H₀)) ≤ nG ∧
          ∀ n ≥ nG, ∀ γ : Gal(CyclotomicTower p/ℚ_[p]),
            (G : Set Gal(CyclotomicTower p/ℚ_[p])) ∩
                (cyclotomicData hp2).ψ ⁻¹' (cyclotomicData hp2).gammaPow n ⊆
              closure ((Subgroup.zpowers γ ⊔ (G ⊓ (cyclotomicData hp2).H₀) :
                Subgroup Gal(CyclotomicTower p/ℚ_[p])) : Set Gal(CyclotomicTower p/ℚ_[p])) →
            Set.BijOn (fun x => γ • x - x) ((tateTraces p).ker (G ⊓ (cyclotomicData hp2).H₀) n)
                ((tateTraces p).ker (G ⊓ (cyclotomicData hp2).H₀) n) ∧
              ∀ x ∈ (tateTraces p).ker (G ⊓ (cyclotomicData hp2).H₀) n,
                (cyclotomicValuedAlgebra p).v (γ • x - x) ≤
                  (cyclotomicValuedAlgebra p).v x + (c₃ : WithTop ℝ) := by
  refine ⟨2, two_pos, fun G hG _ => ?_⟩
  have hbot : G ⊓ (cyclotomicData hp2).H₀ = ⊥ := by rw [cyclotomicData_H₀, inf_bot_eq]
  obtain ⟨M, hM⟩ := exists_forall_mem G hG
  refine ⟨max ((cyclotomicData hp2).n₁ G) M, max_le (le_max_left _ _) (Nat.zero_le _),
    fun n hn γ hγ => ?_⟩
  rw [hbot, sup_bot_eq] at hγ
  have htrans : IsTransversal p n γ := isTransversal_of_mem_closure hp2 fun m hm g hg =>
    hγ ⟨hM m (((le_max_right _ _).trans hn).trans hm) g hg, by
      change character p g ∈ (cyclotomicData hp2).gammaPow n
      rw [hg]
      exact onePlus_pow_mem_gammaPow hp2 hm⟩
  have hker : ∀ x, x ∈ (tateTraces p).ker (G ⊓ (cyclotomicData hp2).H₀) n ↔
      completedTrace p n x = 0 := fun x => mem_ker_tateTraces hbot
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩, fun x hx => ?_⟩
  · rw [hker] at hx ⊢
    rw [completedTrace_sub, ← smul_completedTrace, hx, smul_zero, sub_zero]
  · rw [hker] at hx hy
    have h0 : completedTrace p n (x - y) = 0 := by rw [completedTrace_sub, hx, hy, sub_zero]
    have h := htrans.norm_le_completed h0
    rw [smul_sub, sub_sub_sub_comm, sub_eq_zero.2 hxy, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))
  · obtain ⟨x, hx, hxy⟩ := htrans.exists_smul_sub_eq ((hker y).1 hy)
    exact ⟨x, (hker x).2 hx, hxy⟩
  · refine (normV_le_add_iff p _ _ 2).2 ?_
    rw [Real.rpow_ofNat, pow_two]
    exact htrans.norm_le_completed ((hker x).1 hx)

/-- The automorphism of `ℚ_p(μ_{p^∞})`, `p` odd, that inverts the roots of unity fixes a non-zero
element `ζ + ζ⁻¹` in the kernel of every normalized trace: `γ - 1` is not injective there. -/
theorem exists_fixed_mem_ker (hp2 : p ≠ 2) {γ : Gal(CyclotomicTower p/ℚ_[p])}
    (hγ : character p γ = -1) (n : ℕ) :
    ∃ x ∈ (tateTraces p).ker ⊥ n, x ≠ 0 ∧ γ • x = x := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot p (CyclotomicTower p) (n + 2)
  have hpn : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
  have hγζ : γ ζ = ζ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [character_spec γ hζ.pow_eq_one, hγ, ← pow_succ, hζ.pow_eq_one_iff_dvd,
      ← ZMod.natCast_eq_zero_iff]
    simp
  have htr : ∀ {η : CyclotomicTower p}, IsPrimitiveRoot η (p ^ (n + 2)) → normTrace p n η = 0 :=
    fun hη => normTrace_of_ne p hη.pow_eq_one (hη.pow_ne_one_of_pos_of_lt
      (pow_ne_zero _ hp.out.ne_zero) (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)))
  refine ⟨((ζ + ζ⁻¹ : CyclotomicTower p) : CompletedTower p), ?_, ?_, ?_⟩
  · rw [mem_ker_tateTraces rfl, completedTrace_coe, map_add, htr hζ, htr hζ.inv, add_zero,
      Completion.coe_zero]
  · intro h
    have h0 : ζ + ζ⁻¹ = 0 := Completion.coe_injective _ (h.trans Completion.coe_zero.symm)
    have h1 : ζ ^ 4 = 1 := by
      have h2 : ζ ^ 2 = -1 := by
        have := congrArg (ζ * ·) h0
        simp only [mul_add, mul_inv_cancel₀ hζ0, mul_zero] at this
        linear_combination this
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
      ring
    have h2 : p ∣ 2 ^ 2 := (dvd_pow_self p (by omega : n + 2 ≠ 0)).trans
      ((hζ.pow_eq_one_iff_dvd 4).1 h1)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h2))
  · rw [smul_coe, map_add, map_inv₀, hγζ, inv_inv, add_comm]

end ComplementaryLemmas.TateSen
