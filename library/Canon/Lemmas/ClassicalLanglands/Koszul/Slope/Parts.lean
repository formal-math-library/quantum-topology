import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Lift

/-!
# The parts of the slope filtration

An element of the slope filtration is a sum of values of many operators, up to an element of lower
degree. So cocycles of the Koszul complex in the slope filtration are coboundaries in it, up to a
bounded shift, if they are so in low degrees of the given filtration.

## Main results

* `Koszul.IsSymbol.exists_forall_slope`: the parts of an element.
* `Koszul.IsSymbol.smul_top_eq_of_slope`: a constant slope filtration.
* `Koszul.IsSymbol.exists_slope_bound`: cocycles.
-/

namespace Koszul

variable {n : ℕ} {P M S G : Type*} [CommRing P] [AddCommGroup M] [Module P M] [CommRing S]
  [AddCommGroup G] [Module S G] {x : Fin n → P} {κ : Fin n → ℕ} {η : Fin n → S}
  {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- **Cocycles in a high power of the ideal** are coboundaries of cochains in a high power. -/
theorem exists_smulDeriv_eq [IsNoetherianRing S] [Module.Finite S G] (η : Fin n → S) :
    ∃ c, ∀ k, ∀ g : Finset (Fin n) → G, smulDeriv η g = 0 →
      (∀ t, g t ∈ Ideal.span (Set.range η) ^ (k + 1 + c) • (⊤ : Submodule S G)) →
      ∃ g', (∀ t, g' t ∈ Ideal.span (Set.range η) ^ k • (⊤ : Submodule S G)) ∧
        smulDeriv η g' = g := by
  set J := Ideal.span (Set.range η)
  obtain ⟨c, hc⟩ := J.exists_pow_inf_eq_pow_smul (LinearMap.ker (smulDeriv (G := G) η))
  refine ⟨c, fun k g hg hgJ => ?_⟩
  have h₁ : g ∈ J ^ (k + 1 + c) • (⊤ : Submodule S (Finset (Fin n) → G)) := by
    rw [← Finset.univ_sum_single g]
    refine sum_mem fun t _ => ?_
    have h₂ := Submodule.mem_map_of_mem (f := LinearMap.single S (fun _ => G) t) (hgJ t)
    rw [Submodule.map_smul''] at h₂
    exact Submodule.smul_mono le_rfl le_top h₂
  have h₂ := (hc (k + 1 + c) (Nat.le_add_left _ _)).le ⟨h₁, hg⟩
  rw [Nat.add_sub_cancel] at h₂
  have h₃ : J ^ (k + 1) • LinearMap.ker (smulDeriv (G := G) η) ≤
      (J ^ k • (⊤ : Submodule S (Finset (Fin n) → G))).map (smulDeriv η) := by
    rw [Submodule.map_smul'', Submodule.map_top, pow_succ, ← smul_eq_mul, Submodule.smul_assoc]
    exact Submodule.smul_mono le_rfl (span_smul_ker_le η)
  obtain ⟨g', hg', rfl⟩ := h₃ (Submodule.smul_mono le_rfl inf_le_right h₂)
  refine ⟨g', fun t => ?_, rfl⟩
  have h₄ := Submodule.mem_map_of_mem (f := LinearMap.proj (R := S) (φ := fun _ => G) t) hg'
  rw [Submodule.map_smul''] at h₄
  exact Submodule.smul_mono le_rfl le_top h₄

/-- The level of the component `t` of a cochain in the slope filtration. -/
abbrev level (κ : Fin n → ℕ) (q : ℕ) (m : ℤ) (t : Finset (Fin n)) : ℤ :=
  m + q * ∑ i ∈ tᶜ, (κ i : ℤ) + tᶜ.card

/-- A bound for the levels of the components. -/
theorem mul_shift_le (κ : Fin n → ℕ) (q : ℕ) (p : ℤ) (t : Finset (Fin n)) :
    q * shift κ p t ≤ q * p + q * ∑ i, (κ i : ℤ) := by
  rw [shift, mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)) (by simp)) _

namespace IsSymbol

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ) {c : ℕ}
  (hc : ∀ r p z, z ∈ powers x κ K r p → z ∈ K (p - 1) → z ∈ powers x κ K (r - c) (p - 1))
include h hc

/-- **The parts of the slope filtration**: an element of degree `p` is a sum of values of operators,
up to elements of lower degree in the slope filtration. -/
theorem exists_forall_slope {q : ℕ} (hq : c ≤ q) {m p : ℤ} {z : M} (hz : z ∈ slope x κ K q m)
    (hz' : z ∈ K p) : ∃ y ∈ powers x κ K (q * p - m).toNat p,
      z - y ∈ slope x κ K q m ∧ z - y ∈ K (p - 1) := by
  let f (p : ℤ) : AddSubgroup M := powers x κ K (q * p - m).toNat p
  let U (P : ℤ) : AddSubgroup M := ⨆ (p) (_ : p ≤ P), f p
  have hf {p P : ℤ} (hp : p ≤ P) : f p ≤ U P := le_iSup₂_of_le p hp le_rfl
  have hU (P : ℤ) : U P ≤ f P ⊔ U (P - 1) := iSup₂_le fun p hp => by
    obtain rfl | h₁ := hp.eq_or_lt
    · exact le_sup_left
    · exact le_sup_of_le_right (hf (Int.le_sub_one_of_lt h₁))
  have hUK (P : ℤ) : U P ≤ K P := iSup₂_le fun p hp => (h.powers_le _ _).trans (h.monotone hp)
  have hU' : Monotone U := fun P P' hP => iSup₂_le fun p hp => hf (hp.trans hP)
  have h₁ (k : ℕ) (hz : z ∈ U (p + k)) : z ∈ U p := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Nat.cast_add_one, ← add_assoc] at hz
      obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 (hU _ hz)
      rw [add_sub_cancel_right] at hw
      refine ih (add_mem ?_ hw)
      have hy' := hc _ _ _ hy (by
        rw [add_sub_cancel_right]
        exact (AddSubgroup.add_mem_cancel_right _ (hUK _ hw)).1 (h.monotone (by lia) hz'))
      rw [add_sub_cancel_right] at hy'
      refine hf le_rfl (h.powers_antitone _ ?_ hy')
      rw [mul_add_one]
      lia
  obtain ⟨P, hP⟩ : ∃ P, z ∈ U P := by
    refine AddSubgroup.iSup_induction f (C := fun z => ∃ P, z ∈ U P) hz
      (fun p z hz => ⟨p, hf le_rfl hz⟩) ⟨0, zero_mem _⟩ ?_
    rintro y z ⟨P, hy⟩ ⟨P', hz⟩
    exact ⟨max P P', add_mem (hU' (le_max_left _ _) hy) (hU' (le_max_right _ _) hz)⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 (hU _ (h₁ (P - p).toNat (hU' (by lia) hP)))
  refine ⟨y, hy, ?_⟩
  rw [add_sub_cancel_left]
  exact ⟨iSup₂_le (fun p _ => le_iSup f p) hw, hUK _ hw⟩

/-- If the slope filtration is constant, the symbols of the operators generate the graded module. -/
theorem smul_top_eq_of_slope {q : ℕ} (hq : c ≤ q) (hM : ∀ m z, z ∈ slope x κ K q m) :
    Ideal.span (Set.range η) • (⊤ : Submodule S G) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g, rfl⟩ := h.isInternal.2 g
  induction g using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of p g =>
    obtain ⟨a, ha, hg⟩ := h.exists_symbol_eq g.2
    obtain ⟨y, hy, -, hay⟩ := h.exists_forall_slope hc hq (hM (q * p - 1) a) ha
    rw [DirectSum.coeAddMonoidHom_of, ← hg, (h.symbol_eq_iff ha (h.powers_le _ _ hy)).2 hay]
    simpa using h.symbol_mem_of_mem_powers hy
  | add y z hy hz => rw [map_add]; exact add_mem (hy trivial) (hz trivial)

/-- A cocycle in the slope filtration has a lower degree, up to a coboundary. -/
theorem exists_slope_sub_mem {c' : ℕ} (hc' : ∀ k, ∀ g : Finset (Fin n) → G, smulDeriv η g = 0 →
      (∀ t, g t ∈ Ideal.span (Set.range η) ^ (k + 1 + c') • (⊤ : Submodule S G)) →
      ∃ g', (∀ t, g' t ∈ Ideal.span (Set.range η) ^ k • (⊤ : Submodule S G)) ∧
        smulDeriv η g' = g) {q : ℕ} (hq : n + c' + c ≤ q) {m p : ℤ} (hp : n + c' < q * p - m)
    {a : Finset (Fin n) → M} (ha : ∀ t, a t ∈ slope x κ K q (level κ q m t))
    (ha' : ∀ t, a t ∈ K (shift κ p t)) (h0 : smulDeriv x a = 0) :
    ∃ b : Finset (Fin n) → M, (∀ t, b t ∈ slope x κ K q (m + (q * ∑ i, (κ i : ℤ) + n + c' + 1))) ∧
      ∀ t, (a - smulDeriv x b) t ∈ slope x κ K q (level κ q m t) ∧
        (a - smulDeriv x b) t ∈ K (shift κ (p - 1) t) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q * p - m = n + c' + 1 + k :=
    ⟨(q * p - m - (n + c' + 1)).toNat, by lia⟩
  have ht (t : Finset (Fin n)) : q * shift κ p t - level κ q m t = n + c' + 1 + k - tᶜ.card := by
    rw [← hk]
    simp only [shift, level]
    ring
  have ht' (t : Finset (Fin n)) : tᶜ.card ≤ n := by simpa using Finset.card_le_univ tᶜ
  choose y hy hay hay' using fun t => h.exists_forall_slope hc (by lia) (ha t) (ha' t)
  simp_rw [ht] at hy
  obtain ⟨g, hg, hga⟩ := hc' k (fun t => σ (shift κ p t) (a t)) (funext fun t => by
      rw [← h.symbol_smulDeriv ha', h0, Pi.zero_apply, Pi.zero_apply,
        h.symbol_eq_zero_iff (zero_mem _)]
      exact zero_mem _) fun t => by
    rw [(h.symbol_eq_iff (ha' t) (h.powers_le _ _ (hy t))).2 (hay' t)]
    refine Submodule.smul_mono (Ideal.pow_le_pow_right ?_) le_rfl
      (h.symbol_mem_of_mem_powers (hy t))
    have := ht' t
    lia
  obtain ⟨b, hb, hab⟩ := h.exists_powers_sub_mem ha' (fun t => (congrFun hga t).symm) hg
  refine ⟨b, fun t => h.mem_slope (hb t) ?_, fun t => ⟨?_, ?_⟩⟩
  · have := mul_shift_le κ q p t
    lia
  · have h₁ : y t - smulDeriv x b t ∈ powers x κ K (k + 1) (shift κ p t) := by
      refine sub_mem (h.powers_antitone _ ?_ (hy t)) ?_
      · have := ht' t
        lia
      · rw [smulDeriv_apply]
        exact sum_mem fun i hi => zsmul_mem (smul_mem_powers (shift_erase κ p hi ▸ hb _)) _
    have h₂ : y t - smulDeriv x b t ∈ K (shift κ p t - 1) := by
      simpa using sub_mem (hab t) (hay' t)
    have h₃ := h.mem_slope (q := q) (m := level κ q m t) (hc _ _ _ h₁ h₂) (by
      rw [mul_sub_one, sub_right_comm, ht]
      lia)
    simpa using add_mem (hay t) h₃
  · rw [shift, sub_add_eq_add_sub]
    exact hab t

/-- **Cocycles in the slope filtration** are coboundaries in it, up to a bounded shift, if they are
so in low degrees of the given filtration. -/
theorem exists_slope_bound [IsNoetherianRing S] [Module.Finite S G]
    (hK : ∃ m₀, ∀ m ≤ m₀, ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (shift κ m t)) →
      smulDeriv x a = 0 → ∃ b : Finset (Fin n) → M, (∀ t, b t ∈ K (shift κ m t)) ∧
        smulDeriv x b = a) :
    ∃ q₀, ∀ q ≥ q₀, ∃ c m₀ : ℤ, ∀ m ≤ m₀, ∀ a : Finset (Fin n) → M,
      (∀ t, a t ∈ slope x κ K q m) → smulDeriv x a = 0 →
        ∃ b : Finset (Fin n) → M, (∀ t, b t ∈ slope x κ K q (m + c)) ∧ smulDeriv x b = a := by
  obtain ⟨c', hc'⟩ := exists_smulDeriv_eq (G := G) η
  obtain ⟨m₀, hm₀⟩ := hK
  refine ⟨n + c' + c + 1, fun q hq => ⟨q * ∑ i, (κ i : ℤ) + n + c' + 1, q * m₀ - n - c',
    fun m hm a ha h0 => ?_⟩⟩
  have h₁ (N : ℕ) (p : ℤ) (hp : q * p - m ≤ n + c' + N) (a : Finset (Fin n) → M)
      (ha : ∀ t, a t ∈ slope x κ K q (level κ q m t)) (ha' : ∀ t, a t ∈ K (shift κ p t))
      (h0 : smulDeriv x a = 0) : ∃ b : Finset (Fin n) → M,
        (∀ t, b t ∈ slope x κ K q (m + (q * ∑ i, (κ i : ℤ) + n + c' + 1))) ∧
          smulDeriv x b = a := by
    induction N generalizing p a with
    | zero =>
      have hp' : p ≤ m₀ := le_of_mul_le_mul_left (a := (q : ℤ)) (by lia) (by lia)
      obtain ⟨b, hb, hba⟩ := hm₀ p hp' a ha' h0
      refine ⟨b, fun t => h.mem_slope ((powers_zero x κ K _).symm ▸ hb t) ?_, hba⟩
      have := mul_shift_le κ q p t
      lia
    | succ N ih =>
      obtain hp' | hp' := le_or_gt (q * p - m) (n + c')
      · exact ih p (by lia) a ha ha' h0
      · obtain ⟨b, hb, hb'⟩ := h.exists_slope_sub_mem hc hc' (by lia) hp' ha ha' h0
        obtain ⟨b', hb'', hba⟩ := ih (p - 1) (by rw [mul_sub_one]; lia) (a - smulDeriv x b)
          (fun t => (hb' t).1) (fun t => (hb' t).2)
          (by rw [map_sub, smulDeriv_smulDeriv, h0, sub_zero])
        exact ⟨b + b', fun t => add_mem (hb t) (hb'' t), by rw [map_add, hba, add_sub_cancel]⟩
  obtain ⟨p, -, hp⟩ := h.exists_forall_mem a 0
  refine h₁ (q * p - m - n - c').toNat p (by lia) a (fun t => h.slope_mono q ?_ (ha t)) hp h0
  have : 0 ≤ q * ∑ i ∈ tᶜ, (κ i : ℤ) :=
    mul_nonneg (by simp) (Finset.sum_nonneg fun _ _ => by simp)
  lia

end IsSymbol

end Koszul
