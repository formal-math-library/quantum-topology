import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology.Sanity

open CategoryTheory Limits FinInjOmega
noncomputable section
namespace InjectionMonoid.Sanity

/-- `|f| ≥ n` as soon as `f` fixes `{1, …, n}` elementwise. -/
theorem le_fixLength_of_fix {f : InjectionMonoid} {n : ℕ} (h : ∀ i < n, f.1 i = i) :
    (n : ℕ∞) ≤ fixLength f := by
  simp only [fixLength, le_iInf_iff, Nat.cast_le]
  exact fun i hne ↦ Classical.byContradiction fun hlt ↦ hne (h i (by omega))

/-- On `W^(n)`, for any `M`-module `W`, two elements of `M` that agree on `{1, …, n}` act
equally: up to maps fixing `{1, …, n}`, both factor through one injection that interleaves their
values off `{1, …, n}`. -/
theorem apply_eq_of_agree {W : Type*} [AddCommGroup W] {_ : Module ℤ W}
    (ρ : Representation ℤ InjectionMonoid W) {n : ℕ} {x : W} (hx : x ∈ filtration ρ n)
    {f g : InjectionMonoid} (hfg : ∀ i < n, f.1 i = g.1 i) : ρ f x = ρ g x := by
  have hfi : Function.Injective f.1 := f.2
  have hgi : Function.Injective g.1 := g.2
  have unb (h : InjectionMonoid) (B : ℕ) : ∃ j, n ≤ j ∧ B < h.1 j := by
    have hinf : (Set.range fun k ↦ h.1 (n + k)).Infinite :=
      Set.infinite_range_of_injective fun _ _ e ↦
        Nat.add_left_cancel ((show Function.Injective h.1 from h.2) e)
    obtain ⟨_, ⟨k, rfl⟩, hlt⟩ := hinf.exists_gt B
    exact ⟨n + k, Nat.le_add_right n k, hlt⟩
  choose sf hsf using unb f
  choose sg hsg using unb g
  obtain ⟨q, hqs⟩ : ∃ q : ℕ → ℕ, ∀ a, q (a + 1) = g.1 (sg (f.1 (sf (q a)))) :=
    ⟨fun a ↦ Nat.rec 0 (fun _ b ↦ g.1 (sg (f.1 (sf b)))) a, fun _ ↦ rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℕ, ∀ a, v a = f.1 (sf (q a)) := ⟨_, fun _ ↦ rfl⟩
  have hv (a : ℕ) : q a < v a := hvdef a ▸ (hsf (q a)).2
  have qtail (a : ℕ) : q (a + 1) = g.1 (sg (v a)) := by rw [hqs, hvdef]
  have hw (a : ℕ) : v a < q (a + 1) := qtail a ▸ (hsg (v a)).2
  have qmono : StrictMono q := strictMono_nat_of_lt_succ fun a ↦ (hv a).trans (hw a)
  have vmono : StrictMono v := strictMono_nat_of_lt_succ fun a ↦ (hw a).trans (hv (a + 1))
  have vq (a b : ℕ) : v a ≠ q (b + 1) := by
    intro e
    rcases lt_or_ge b a with hab | hab
    · have := qmono.monotone (show b + 1 ≤ a by omega)
      have := hv a
      omega
    · have := qmono.monotone (show a + 1 ≤ b + 1 by omega)
      have := hw a
      omega
  have vtail (a : ℕ) : n ≤ sf (q a) := (hsf (q a)).1
  have wtail (a : ℕ) : n ≤ sg (v a) := (hsg (v a)).1
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ → ℕ, ∀ i, K i = if i < n then f.1 i else
      if (i - n) % 2 = 0 then v ((i - n) / 2) else q ((i - n) / 2 + 1) := ⟨_, fun _ ↦ rfl⟩
  have hK : Function.Injective K := by
    intro i j e
    rw [hKdef, hKdef] at e
    by_cases hi : i < n <;> by_cases hj : j < n
    · rw [if_pos hi, if_pos hj] at e
      exact hfi e
    · rw [if_pos hi, if_neg hj] at e
      exfalso
      split_ifs at e
      · rw [hvdef] at e
        have := hfi e
        have := vtail ((j - n) / 2)
        omega
      · rw [qtail, hfg i hi] at e
        have := hgi e
        have := wtail ((j - n) / 2)
        omega
    · rw [if_neg hi, if_pos hj] at e
      exfalso
      split_ifs at e
      · rw [hvdef] at e
        have := hfi e
        have := vtail ((i - n) / 2)
        omega
      · rw [qtail, hfg j hj] at e
        have := hgi e
        have := wtail ((i - n) / 2)
        omega
    · rw [if_neg hi, if_neg hj] at e
      split_ifs at e
      · have := vmono.injective e
        omega
      · exact absurd e (vq _ _)
      · exact absurd e.symm (vq _ _)
      · have := qmono.injective e
        omega
  have hσ : Function.Injective fun i ↦ if i < n then i else sf (q (i - n)) := by
    intro i j e
    dsimp only at e
    by_cases hi : i < n <;> by_cases hj : j < n
    · rwa [if_pos hi, if_pos hj] at e
    · rw [if_pos hi, if_neg hj] at e
      have := vtail (j - n)
      omega
    · rw [if_neg hi, if_pos hj] at e
      have := vtail (i - n)
      omega
    · rw [if_neg hi, if_neg hj] at e
      have e' : v (i - n) = v (j - n) := by rw [hvdef, hvdef, e]
      have := vmono.injective e'
      omega
  have hτ : Function.Injective fun i ↦ if i < n then i else sg (v (i - n)) := by
    intro i j e
    dsimp only at e
    by_cases hi : i < n <;> by_cases hj : j < n
    · rwa [if_pos hi, if_pos hj] at e
    · rw [if_pos hi, if_neg hj] at e
      have := wtail (j - n)
      omega
    · rw [if_neg hi, if_pos hj] at e
      have := wtail (i - n)
      omega
    · rw [if_neg hi, if_neg hj] at e
      have e' : q (i - n + 1) = q (j - n + 1) := by rw [qtail, qtail, e]
      have := qmono.injective e'
      omega
  have he₀ : Function.Injective fun i ↦ if i < n then i else n + 2 * (i - n) := by
    intro i j e
    dsimp only at e
    split_ifs at e <;> omega
  have he₁ : Function.Injective fun i ↦ if i < n then i else n + 2 * (i - n) + 1 := by
    intro i j e
    dsimp only at e
    split_ifs at e <;> omega
  have key (p u e k : InjectionMonoid) (hu : ∀ i < n, u.1 i = i) (he : ∀ i < n, e.1 i = i)
      (h : ∀ i, p.1 (u.1 i) = k.1 (e.1 i)) : ρ p x = ρ k x := by
    have h1 : ρ u x = x := hx u (le_fixLength_of_fix hu)
    have h2 : ρ e x = x := hx e (le_fixLength_of_fix he)
    have h3 : p * u = k * e := Subtype.ext (funext fun i ↦ h i)
    calc ρ p x = ρ (p * u) x := by rw [map_mul, Module.End.mul_apply, h1]
      _ = ρ (k * e) x := by rw [h3]
      _ = ρ k x := by rw [map_mul, Module.End.mul_apply, h2]
  have hf : ρ f x = ρ ⟨K, hK⟩ x :=
    key f ⟨_, hσ⟩ ⟨_, he₀⟩ ⟨K, hK⟩ (fun _ hi ↦ if_pos hi) (fun _ hi ↦ if_pos hi) fun i ↦ by
      show f.1 (if i < n then i else sf (q (i - n))) = K (if i < n then i else n + 2 * (i - n))
      by_cases hi : i < n
      · rw [if_pos hi, if_pos hi, hKdef, if_pos hi]
      · have h2 : (n + 2 * (i - n) - n) % 2 = 0 := by omega
        have h3 : (n + 2 * (i - n) - n) / 2 = i - n := by omega
        rw [if_neg hi, if_neg hi, hKdef, if_neg (by omega), if_pos h2, h3, hvdef]
  have hg : ρ g x = ρ ⟨K, hK⟩ x :=
    key g ⟨_, hτ⟩ ⟨_, he₁⟩ ⟨K, hK⟩ (fun _ hi ↦ if_pos hi) (fun _ hi ↦ if_pos hi) fun i ↦ by
      show g.1 (if i < n then i else sg (v (i - n))) =
        K (if i < n then i else n + 2 * (i - n) + 1)
      by_cases hi : i < n
      · rw [if_pos hi, if_pos hi, hKdef, if_pos hi, hfg i hi]
      · have h2 : ¬ (n + 2 * (i - n) + 1 - n) % 2 = 0 := by omega
        have h3 : (n + 2 * (i - n) + 1 - n) / 2 = i - n := by omega
        rw [if_neg hi, if_neg hi, hKdef, if_neg (by omega), if_neg h2, h3, qtail]
  rw [hf, hg]

/-- `g` carries `W^(n)` into `W^(m)` for `m = max_{i ≤ n} g(i)`, in any `M`-module `W`. -/
theorem apply_mem_filtration_sup {W : Type*} [AddCommGroup W] {_ : Module ℤ W}
    (ρ : Representation ℤ InjectionMonoid W) {n : ℕ} {x : W} (hx : x ∈ filtration ρ n)
    (g : InjectionMonoid) : ρ g x ∈ filtration ρ ((Finset.range n).sup (g.1 · + 1)) := by
  intro f hf
  simp only [fixLength, le_iInf_iff, Nat.cast_le] at hf
  have hfix : ∀ i < n, (f * g).1 i = g.1 i := fun i hi ↦
    Classical.byContradiction fun hne ↦ by
      have h1 := hf (g.1 i) hne
      have h2 : g.1 i + 1 ≤ (Finset.range n).sup (g.1 · + 1) :=
        Finset.le_sup (f := (g.1 · + 1)) (Finset.mem_range.2 hi)
      omega
  rw [← Module.End.mul_apply, ← map_mul]
  exact apply_eq_of_agree ρ hx hfix

/-- Schwede's defining formula holds for `tameProduct`: its
elements are exactly those of some filtration subgroup `(∏ X_i)^(n)` of the product,
`∏^tame X_i = ⋃_n (∏ X_i)^(n)`.
Catalogue: ht-con-tame-product-of-a-family-of-tame-m-modules. -/
theorem mem_tameProduct_iff {ι : Type*} (X : ι → Rep ℤ InjectionMonoid) (x : ∀ i, X i) :
    x ∈ tameProduct X ↔ ∃ n : ℕ, x ∈ filtration (piRep X).ρ n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ g ↦ ⟨_, apply_mem_filtration_sup (piRep X).ρ hn g⟩⟩
  obtain ⟨n, hn⟩ := h 1
  rw [map_one] at hn
  exact ⟨n, hn⟩

end InjectionMonoid.Sanity
end
