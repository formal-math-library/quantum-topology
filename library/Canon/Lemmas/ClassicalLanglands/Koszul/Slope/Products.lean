import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Lift

/-!
# Products of operators in the slope filtration

The slope filtration is spanned by the values of products of operators, which are indexed by
multisets here. The partners of the operators and the constants preserve it.

## Main results

* `Koszul.slope_le_of_forall`: the slope filtration is spanned by the values of products.
* `Koszul.IsSymbol.apply_mem_slope`: the partners.
* `Koszul.IsSymbol.prod_smul_mem_sup`: products of operators are rewritten by other ones.
-/

namespace Koszul

variable {n : ℕ} {A P M S G : Type*} [CommRing A] [CommRing P] [CommRing S] [Algebra A S]
  [AddCommGroup M] [Module A M] [Module P M] [AddCommGroup G] [Module S G] {x : Fin n → P}
  {v : Fin n → M →+ M} {κ : Fin n → ℕ} {η θ : Fin n → S} {K : ℤ → AddSubgroup M}
  {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- The image of a multiset that is given by its multiplicities. -/
private theorem map_sum_nsmul {R : Type*} (b : Fin n → ℕ) (f : Fin n → R) :
    (∑ i, b i • ({i} : Multiset (Fin n))).map f = ∑ i, b i • {f i} :=
  (map_sum (Multiset.mapAddMonoidHom f) _ _).trans (Finset.sum_congr rfl fun i _ =>
    (map_nsmul (Multiset.mapAddMonoidHom f) _ _).trans (by simp))

/-- The products of `r` operators. -/
theorem powers_le_of_forall {N : AddSubgroup M} {r : ℕ} {p : ℤ} (hN : ∀ s : Multiset (Fin n),
    s.card = r → ∀ y ∈ K (p + (s.map κ).sum), (s.map x).prod • y ∈ N) : powers x κ K r p ≤ N := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨b, hb, y, hy, rfl⟩
  have h₁ : ((∑ i, b i • ({i} : Multiset (Fin n))).map κ).sum = ∑ i, b i * κ i := by
    simp [map_sum_nsmul, Multiset.sum_sum, Multiset.sum_nsmul]
  have h₂ : ((∑ i, b i • ({i} : Multiset (Fin n))).map x).prod = ∏ i, x i ^ b i := by
    simp [map_sum_nsmul, Multiset.prod_sum, Multiset.prod_nsmul]
  rw [← h₁] at hy
  rw [← h₂]
  exact hN _ (by simp [hb]) y hy

/-- The degree by which a product of operators lowers the slope filtration. -/
abbrev fall (κ : Fin n → ℕ) (q : ℕ) (s : Multiset (Fin n)) : ℤ := q * (s.map κ).sum + s.card

/-- One more operator. -/
theorem fall_cons (κ : Fin n → ℕ) (q : ℕ) (i : Fin n) (s : Multiset (Fin n)) :
    fall κ q (i ::ₘ s) = fall κ q s + (q * κ i + 1) := by
  simp only [fall, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
  push_cast
  ring

/-- Two products of operators. -/
theorem fall_add (κ : Fin n → ℕ) (q : ℕ) (s t : Multiset (Fin n)) :
    fall κ q (s + t) = fall κ q s + fall κ q t := by
  simp only [fall, Multiset.map_add, Multiset.sum_add, Multiset.card_add]
  push_cast
  ring

/-- The slope filtration is spanned by the values of products of operators. -/
theorem slope_le_of_forall {N : AddSubgroup M} {q : ℕ} {m : ℤ}
    (hN : ∀ (s : Multiset (Fin n)) (j : ℤ), q * j - fall κ q s ≤ m →
      ∀ y ∈ K j, (s.map x).prod • y ∈ N) : slope x κ K q m ≤ N :=
  iSup_le fun p => powers_le_of_forall fun s hs y hy => hN s _ (by
    rw [fall, hs, mul_add]
    lia) y hy

/-- The constants commute with products of operators. -/
theorem prod_smul_smul_comm (hx : ∀ i (r : A) (a : M), x i • r • a = r • x i • a)
    (s : Multiset (Fin n)) (a : A) (z : M) :
    (s.map x).prod • a • z = a • (s.map x).prod • z := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih => rw [Multiset.map_cons, Multiset.prod_cons, mul_smul, mul_smul, ih, hx]

namespace IsSymbol

section

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ) {q : ℕ} {m j : ℤ} {z : M}
include h

/-- The given filtration in the slope filtration. -/
theorem mem_slope_of_mem (q : ℕ) (hz : z ∈ K j) : z ∈ slope x κ K q (q * j) :=
  h.mem_slope ((powers_zero x κ K j).symm ▸ hz) (by simp)

/-- An operator lowers the slope filtration. -/
theorem smul_mem_slope (i : Fin n) (hz : z ∈ slope x κ K q m) :
    x i • z ∈ slope x κ K q (m - (q * κ i + 1)) := by
  suffices h₁ : slope x κ K q m ≤
      (slope x κ K q (m - (q * κ i + 1))).comap (DistribSMul.toAddMonoidHom M (x i)) from h₁ hz
  refine iSup_le fun p z hz => h.mem_slope (p := p - κ i) (smul_mem_powers (by simpa using hz)) ?_
  rw [mul_sub]
  push_cast
  lia

/-- A product of operators lowers the slope filtration. -/
theorem prod_smul_mem_slope (s : Multiset (Fin n)) (hz : z ∈ slope x κ K q m) :
    (s.map x).prod • z ∈ slope x κ K q (m - fall κ q s) := by
  induction s using Multiset.induction_on with
  | empty => simpa [fall] using hz
  | cons i s ih =>
    have h₁ := h.smul_mem_slope i ih
    rwa [Multiset.map_cons, Multiset.prod_cons, mul_smul, fall_cons, ← sub_sub]

end

section Partner

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ) (hp : IsPartner A v κ θ K σ)
  (hv : ∀ i j a, x i • v j a = v j (x i • a) + if i = j then a else 0)
  {q : ℕ} {m j : ℤ} {z : M}

include h hv in
/-- The commutator of a partner with a product of operators. -/
theorem prod_smul_sub_mem_slope (q : ℕ) (s : Multiset (Fin n)) (i : Fin n) (hz : z ∈ K j) :
    (s.map x).prod • v i z - v i ((s.map x).prod • z) ∈
      slope x κ K q (q * j - fall κ q s + (q * κ i + 1)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons l s ih =>
    have h₁ := h.smul_mem_slope l ih
    have h₂ := h.prod_smul_mem_slope s (h.mem_slope_of_mem q hz)
    rw [smul_sub, hv] at h₁
    rw [Multiset.map_cons, Multiset.prod_cons, mul_smul, mul_smul, fall_cons]
    split_ifs at h₁ with hl
    · subst hl
      have h₄ := add_mem (h.slope_mono q (b := q * j - (fall κ q s + (q * κ l + 1)) + (q * κ l + 1))
        (by lia) h₁) (h.slope_mono q (by lia) h₂)
      simpa [sub_add_eq_sub_sub] using h₄
    · simpa using h.slope_mono q (by lia) h₁

include h hp hv in
/-- A partner raises the slope filtration. -/
theorem apply_mem_slope (hq : 1 ≤ q) (i : Fin n) (hz : z ∈ slope x κ K q m) :
    v i z ∈ slope x κ K q (m + q * (κ i + 1)) := by
  suffices h₁ : slope x κ K q m ≤ (slope x κ K q (m + q * (κ i + 1))).comap (v i) from h₁ hz
  refine slope_le_of_forall fun s j hj y hy => ?_
  have h₁ := h.prod_smul_mem_slope s (h.mem_slope_of_mem q (hp.apply_mem (i := i) hy))
  have h₂ := h.prod_smul_sub_mem_slope hv q s i hy
  simpa using sub_mem (h.slope_mono q (by lia) h₁) (h.slope_mono q (by lia) h₂)

include h hp in
/-- The constants preserve the slope filtration. -/
theorem smul_mem_slope_of_mem (hx : ∀ i (r : A) (a : M), x i • r • a = r • x i • a) (a : A)
    (hz : z ∈ slope x κ K q m) : a • z ∈ slope x κ K q m := by
  suffices h₁ : slope x κ K q m ≤
      (slope x κ K q m).comap (DistribSMul.toAddMonoidHom M a) from h₁ hz
  refine slope_le_of_forall fun s j hj y hy => ?_
  have h₁ := h.prod_smul_mem_slope s (h.mem_slope_of_mem q (hp.smul_mem a hy))
  rw [prod_smul_smul_comm hx] at h₁
  exact h.slope_mono q hj h₁

end Partner

section Rewrite

variable (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

/-- The symbols of products of operators. -/
theorem symbol_prod_smul (s : Multiset (Fin n)) {p : ℤ} {y : M} (hy : y ∈ K (p + (s.map κ).sum)) :
    (s.map x).prod • y ∈ K p ∧
      σ p ((s.map x).prod • y) = (s.map η).prod • σ (p + (s.map κ).sum) y := by
  induction s using Multiset.induction_on generalizing p with
  | empty => simpa using hy
  | cons i s ih =>
    have h₁ : p + ((i ::ₘ s).map κ).sum = p + κ i + (s.map κ).sum := by
      simp [add_assoc]
    rw [h₁] at hy ⊢
    obtain ⟨h₂, h₃⟩ := ih hy
    rw [Multiset.map_cons, Multiset.prod_cons, mul_smul, Multiset.map_cons, Multiset.prod_cons,
      mul_smul, ← h₃]
    exact ⟨h.apply_mem h₂, h.symbol_apply h₂⟩

/-- **Fewer operators**: products of `r + 1` operators in `H` are sums of products of `r + 1`
operators, one of them not in `H`, up to products of more operators and elements of lower degree. -/
theorem prod_smul_mem_sup {H : Finset (Fin n)} {r : ℕ}
    (hr : Ideal.span (η '' H) ^ (r + 1) ≤ Ideal.span (η '' Hᶜ) * Ideal.span (Set.range η) ^ r ⊔
      Ideal.span (Set.range η) ^ (r + 2) ⊔ Module.annihilator S G) {s : Multiset (Fin n)}
    (hs : ∀ i ∈ s, i ∈ H) (hsr : s.card = r + 1) {p : ℤ} {y : M}
    (hy : y ∈ K (p + (s.map κ).sum)) : (s.map x).prod • y ∈
      AddSubgroup.closure {z | ∃ i ∉ H, ∃ w ∈ powers x κ K r (p + κ i), x i • w = z} ⊔
        powers x κ K (r + 2) p ⊔ K (p - 1) := by
  obtain ⟨h₁, h₂⟩ := h.symbol_prod_smul s hy
  obtain ⟨c, hc, hcη, hcr⟩ := h.exists_component_eq_symbol
  set J := Ideal.span (Set.range η)
  set g := σ (p + (s.map κ).sum) y
  have h₃ : (s.map η).prod ∈ Ideal.span (η '' H) ^ s.card := by
    clear hsr h₁ h₂ hy g
    induction s using Multiset.induction_on with
    | empty => simp
    | cons i s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, hs i (by simp), rfl⟩)
        (ih fun j hj => hs j (by simp [hj]))
  obtain ⟨_, h₄, b, hb, hab⟩ := Submodule.mem_sup.1 (hr (hsr ▸ h₃))
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 h₄
  let V (p : ℤ) := AddSubgroup.closure {z | ∃ i ∉ H, ∃ w ∈ powers x κ K r (p + κ i), x i • w = z}
  have hV (p) : V p ≤ K p := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, -, w, hw, rfl⟩
    exact h.apply_mem (h.powers_le _ _ hw)
  obtain ⟨z₁, hz₁, hz₁g⟩ := h.exists_mem_symbol_eq hcη (T := (H : Set (Fin n))ᶜ) (h.powers_le r) hV
    (fun p i hi z hz => AddSubgroup.subset_closure ⟨i, hi, z, hz, rfl⟩) (hcr r) (g := a₁ • g) (by
      rw [← Submodule.smul_assoc]
      exact Submodule.smul_mem_smul ha₁ trivial) p
  obtain ⟨z₂, hz₂, hz₂g⟩ := hcr (r + 2) (a₂ • g) (Submodule.smul_mem_smul ha₂ trivial) p
  have h₅ : z₁ + z₂ ∈ K p := add_mem (hV _ hz₁) (h.powers_le _ _ hz₂)
  have h₆ : σ p ((s.map x).prod • y) = σ p (z₁ + z₂) := by
    rw [h.symbol_add (hV _ hz₁) (h.powers_le _ _ hz₂), hz₁g, hz₂g, ← hc p _ (h.symbol_mem h₁), h₂,
      ← map_add, ← hab, add_smul, add_smul, Module.mem_annihilator.1 hb, add_zero]
  have h₇ := (h.symbol_eq_iff h₁ h₅).1 h₆
  have h₈ := AddSubgroup.add_mem_sup (AddSubgroup.add_mem_sup hz₁ hz₂) h₇
  rwa [add_sub_cancel] at h₈

end Rewrite

end IsSymbol

end Koszul