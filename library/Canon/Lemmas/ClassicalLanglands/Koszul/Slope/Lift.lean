import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Basic
import Canon.Lemmas.ClassicalLanglands.Koszul.Symbol.Final

/-!
# Symbols of powers of operators

The symbols of sums of values of products of `r` operators are the homogeneous elements of the
`r`-th power of the ideal of the symbols of the operators.

## Main results

* `Koszul.IsSymbol.symbol_mem_of_mem_powers`: the symbols lie in the power of the ideal.
* `Koszul.IsSymbol.exists_component_eq_symbol`: the components of the elements of this power are
  symbols.
-/

namespace Koszul

variable {n : ℕ} {P M S G : Type*} [CommRing P] [AddCommGroup M] [Module P M] [CommRing S]
  [AddCommGroup G] [Module S G] {x : Fin n → P} {κ : Fin n → ℕ} {η : Fin n → S}
  {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G} {r r' q : ℕ} {m m' p : ℤ} {z : M}

/-- No operators. -/
theorem powers_zero (x : Fin n → P) (κ : Fin n → ℕ) (K : ℤ → AddSubgroup M) (p : ℤ) :
    powers x κ K 0 p = K p := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) fun z hz =>
    AddSubgroup.subset_closure ⟨0, by simp, z, by simpa using hz, by simp⟩
  rintro _ ⟨b, hb, y, hy, rfl⟩
  have hb' (i) : b i = 0 := Finset.sum_eq_zero_iff.1 hb i (Finset.mem_univ i)
  simpa [hb'] using hy

/-- One more operator in a product. -/
theorem prod_pow_add_single_smul (x : Fin n → P) (b : Fin n → ℕ) (i : Fin n) (y : M) :
    (∏ j, x j ^ (b + Pi.single i 1 : Fin n → ℕ) j) • y = (∏ j, x j ^ b j) • x i • y := by
  have h : ∏ j, x j ^ (Pi.single i 1 : Fin n → ℕ) j = x i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, pow_one]
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib, h, mul_smul]

/-- One more operator in a degree. -/
theorem sum_add_single_mul (κ b : Fin n → ℕ) (i : Fin n) :
    ∑ j, (b + Pi.single i 1 : Fin n → ℕ) j * κ j = ∑ j, b j * κ j + κ i := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

/-- One more operator. -/
theorem smul_mem_powers {i : Fin n} (hz : z ∈ powers x κ K r (p + κ i)) :
    x i • z ∈ powers x κ K (r + 1) p := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨b, hb, y, hy, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨b + Pi.single i 1, ?_, y, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hb]
    · rwa [sum_add_single_mul, Nat.cast_add, add_comm (_ : ℤ) (κ i : ℤ), ← add_assoc]
    · rw [prod_pow_add_single_smul, smul_comm]
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg z _ hz => rw [smul_neg]; exact neg_mem hz

namespace IsSymbol

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

/-- Values of more operators are values of fewer operators. -/
theorem powers_antitone (p : ℤ) : Antitone fun r => powers x κ K r p := by
  refine antitone_nat_of_succ_le fun r => (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨b, hb, y, hy, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    simp [h] at hb
  obtain ⟨b, rfl⟩ : ∃ b' : Fin n → ℕ, b = b' + Pi.single i 1 := by
    refine ⟨fun j => b j - (Pi.single i 1 : Fin n → ℕ) j, funext fun j => ?_⟩
    obtain rfl | hj := eq_or_ne j i
    · simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi)]
    · simp [hj]
  rw [sum_add_single_mul, Nat.cast_add, ← add_assoc] at hy
  refine AddSubgroup.subset_closure ⟨b, ?_, x i • y, h.apply_mem hy, ?_⟩
  · simpa [Finset.sum_add_distrib] using hb
  · rw [prod_pow_add_single_smul]

/-- The products lie in the filtration. -/
theorem powers_le (r : ℕ) (p : ℤ) : powers x κ K r p ≤ K p :=
  powers_zero x κ K p ▸ h.powers_antitone p r.zero_le

/-- The symbol of a sum of values of `r` operators lies in the `r`-th power of their ideal. -/
theorem symbol_mem_of_mem_powers (hz : z ∈ powers x κ K r p) :
    σ p z ∈ Ideal.span (Set.range η) ^ r • (⊤ : Submodule S G) := by
  obtain ⟨F, hF⟩ := h.exists_hom p
  have h₁ : powers x κ K r p ≤ (AddSubgroup.comap F
      (Ideal.span (Set.range η) ^ r • (⊤ : Submodule S G)).toAddSubgroup).map (K p).subtype := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨b, rfl, y, hy, rfl⟩
    rw [Nat.cast_sum] at hy
    obtain ⟨h₁, h₂⟩ := h.prod_smul b Finset.univ hy
    refine ⟨⟨_, h₁⟩, (?_ : F ⟨_, h₁⟩ ∈
      Ideal.span (Set.range η) ^ (∑ i, b i) • (⊤ : Submodule S G)), rfl⟩
    rw [hF, h₂]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  obtain ⟨w, hw, rfl⟩ := h₁ hz
  exact hF w ▸ hw

/-- If the components of the elements of a submodule are symbols of elements of subgroups, then the
components of its multiples by the symbols of operators are symbols of values of these operators. -/
theorem exists_mem_symbol_eq {c : ℤ → G →+ G} (hc : ∀ p i g, c p (η i • g) = η i • c (p + κ i) g)
    {T : Set (Fin n)} {N N' : ℤ → AddSubgroup M} (hN : ∀ p, N p ≤ K p) (hN' : ∀ p, N' p ≤ K p)
    (hT : ∀ p, ∀ i ∈ T, ∀ z ∈ N (p + κ i), x i • z ∈ N' p) {L : Submodule S G}
    (hL : ∀ g ∈ L, ∀ p, ∃ z ∈ N p, σ p z = c p g) {g : G} (hg : g ∈ Ideal.span (η '' T) • L)
    (p : ℤ) : ∃ z ∈ N' p, σ p z = c p g := by
  have hadd {g g' : G} (hg : ∃ z ∈ N' p, σ p z = c p g) (hg' : ∃ z ∈ N' p, σ p z = c p g') :
      ∃ z ∈ N' p, σ p z = c p (g + g') := by
    obtain ⟨z, hz, hzg⟩ := hg
    obtain ⟨z', hz', hzg'⟩ := hg'
    exact ⟨z + z', add_mem hz hz', by
      rw [h.symbol_add (hN' p hz) (hN' p hz'), hzg, hzg', map_add]⟩
  refine Submodule.smul_induction_on hg (fun s hs g hg => ?_) fun g g' => hadd
  induction hs using Submodule.span_induction generalizing g with
  | mem s hs =>
    obtain ⟨i, hi, rfl⟩ := hs
    obtain ⟨z, hz, hzg⟩ := hL g hg (p + κ i)
    exact ⟨x i • z, hT p i hi z hz, by rw [h.symbol_apply (hN _ hz), hzg, hc]⟩
  | zero => exact ⟨0, zero_mem _, by
      rw [zero_smul, map_zero, h.symbol_eq_zero_iff (zero_mem _)]
      exact zero_mem _⟩
  | add s t _ _ hs ht =>
    rw [add_smul]
    exact hadd (hs g hg) (ht g hg)
  | smul a s _ hs =>
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hs _ (Submodule.smul_mem _ a hg)

/-- The components of the elements of the `r`-th power of the ideal are symbols of sums of values of
`r` operators. -/
theorem exists_component_eq_symbol : ∃ c : ℤ → G →+ G, (∀ p, ∀ g ∈ 𝒢 p, c p g = g) ∧
    (∀ p i g, c p (η i • g) = η i • c (p + κ i) g) ∧
      ∀ r, ∀ g ∈ Ideal.span (Set.range η) ^ r • (⊤ : Submodule S G), ∀ p,
        ∃ z ∈ powers x κ K r p, σ p z = c p g := by
  obtain ⟨c, hc, hc', hcη⟩ := h.exists_component
  refine ⟨c, hc', hcη, fun r => ?_⟩
  induction r with
  | zero =>
    intro g _ p
    obtain ⟨z, hz, hzg⟩ := h.exists_symbol_eq (hc p g)
    exact ⟨z, (powers_zero x κ K p).symm ▸ hz, hzg⟩
  | succ r ih =>
    intro g hg
    rw [pow_succ', ← smul_eq_mul, Submodule.smul_assoc, ← Set.image_univ] at hg
    exact h.exists_mem_symbol_eq hcη (h.powers_le r) (h.powers_le (r + 1))
      (fun p i _ z hz => smul_mem_powers hz) (by simpa using ih) hg

/-- The new filtration grows. -/
theorem slope_mono (q : ℕ) : Monotone (slope x κ K q) := fun _ _ hm =>
  iSup_mono fun p => h.powers_antitone p (Int.toNat_le_toNat (sub_le_sub_left hm _))

/-- Sums of values of many operators lie in the slope filtration. -/
theorem mem_slope (hz : z ∈ powers x κ K r p) (hr : q * p - m ≤ r) : z ∈ slope x κ K q m :=
  AddSubgroup.mem_iSup_of_mem p (h.powers_antitone p (Int.toNat_le.2 hr) hz)

/-- The symbol is the class modulo elements of lower degree. -/
theorem symbol_eq_iff {a b : M} (ha : a ∈ K m) (hb : b ∈ K m) :
    σ m a = σ m b ↔ a - b ∈ K (m - 1) := by
  have h₁ := h.symbol_add (sub_mem ha hb) hb
  rw [sub_add_cancel] at h₁
  rw [← h.symbol_eq_zero_iff (sub_mem ha hb), h₁, add_eq_right]

/-- If the symbol of a cochain is the coboundary of one in the `r`-th power of the ideal, then the
coboundary of sums of values of `r` operators lowers the degree. -/
theorem exists_powers_sub_mem {a : Finset (Fin n) → M} (ha : ∀ t, a t ∈ K (shift κ m t))
    {g : Finset (Fin n) → G} (hg : ∀ t, σ (shift κ m t) (a t) = smulDeriv η g t)
    (hgr : ∀ t, g t ∈ Ideal.span (Set.range η) ^ r • (⊤ : Submodule S G)) :
    ∃ b : Finset (Fin n) → M, (∀ t, b t ∈ powers x κ K r (shift κ m t)) ∧
      ∀ t, a t - smulDeriv x b t ∈ K (shift κ m t - 1) := by
  obtain ⟨c, hc, hcη, hcr⟩ := h.exists_component_eq_symbol
  choose b hb hbσ using fun t => hcr r (g t) (hgr t) (shift κ m t)
  have hb' (t) := h.powers_le _ _ (hb t)
  refine ⟨b, hb, fun t => ?_⟩
  have h₁ := h.smulDeriv_mem hb' t
  have h₂ : σ (shift κ m t) (smulDeriv x b t) = σ (shift κ m t) (a t) := by
    rw [h.symbol_smulDeriv hb', ← hc _ _ (h.symbol_mem (ha t)), hg, smulDeriv_apply,
      smulDeriv_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, hcη, hbσ, shift_erase κ m hi]
  exact (h.symbol_eq_iff (ha t) h₁).1 h₂.symm

end IsSymbol

end Koszul
