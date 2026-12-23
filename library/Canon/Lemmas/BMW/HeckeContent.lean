/-
Joint eigenvectors of the Jucys–Murphy elements of a module of a Hecke algebra.
-/
import Canon.Lemmas.BMW.ContentSequence
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Joint eigenvectors of Jucys–Murphy elements

Let `g 0, …, g (m - 2)` act on a nonzero space over a field with
the relations of the Hecke algebra, at a parameter `q` that is not a root of unity. The joint
eigenvalues of the elements `J (k + 1) = g k * J k * g k`, `J 0 = 1`, are even powers of `q`, and
their exponents form a content system. Hence, if the last of them is the scalar `q ^ (-2 j)` with
`0 < j`, there is a vector on which `g 0, …, g (j - 1)` are `-q⁻¹`, and one on which `g 0, …, g j`
are, unless `m = j + 1`.

## Main results

* `BMW.IsHeckeAction.contentSystem`.
* `BMW.IsHeckeAction.exists_antisymmetric`.
-/

namespace BMW

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- The operators `g i` with `i + 1 < m` satisfy the relations of the Hecke algebra on `m`
strands. -/
structure IsHeckeAction (q : K) (m : ℕ) (g : ℕ → Module.End K V) : Prop where
  quad : ∀ i, i + 1 < m → g i * g i = (q - q⁻¹) • g i + 1
  braid : ∀ i, i + 2 < m → g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1)
  far : ∀ i l, i + 2 ≤ l → l + 1 < m → g i * g l = g l * g i

/-- The Jucys–Murphy elements of a sequence of operators. -/
def jucysMurphy (g : ℕ → Module.End K V) : ℕ → Module.End K V
  | 0 => 1
  | k + 1 => g k * jucysMurphy g k * g k

/-- The sequence `c` of exponents is realised by a joint eigenvector. -/
def HasContent (q : K) (m : ℕ) (g : ℕ → Module.End K V) (c : ℕ → ℤ) : Prop :=
  ∃ w : V, w ≠ 0 ∧ ∀ k < m, jucysMurphy g k w = (q ^ 2) ^ c k • w

namespace IsHeckeAction

variable {q : K} {m : ℕ} {g : ℕ → Module.End K V}

/-- A generator commutes with the earlier elements that do not meet it. -/
theorem commute_jucysMurphy_lt (hg : IsHeckeAction q m g) :
    ∀ k i, k < i → i + 1 < m → Commute (g i) (jucysMurphy g k)
  | 0, _, _, _ => Commute.one_right _
  | k + 1, i, hki, him => by
    have h : Commute (g i) (g k) := (hg.far k i (by omega) him).symm
    exact (h.mul_right (commute_jucysMurphy_lt hg k i (by omega) him)).mul_right h

/-- Two consecutive elements commute. -/
theorem commute_succ (hg : IsHeckeAction q m g) :
    ∀ k, k + 1 < m → Commute (jucysMurphy g (k + 1)) (jucysMurphy g k)
  | 0, _ => Commute.one_right _
  | k + 1, hk => by
    have hc := (commute_succ hg k (by omega)).eq
    have hJ := (hg.commute_jucysMurphy_lt k (k + 1) k.lt_succ_self hk).eq
    have hb := hg.braid k hk
    set a := g k
    set b := g (k + 1)
    set J := jucysMurphy g k with hJdef
    have e : jucysMurphy g (k + 1) = a * J * a := rfl
    rw [e] at hc
    change b * (a * J * a) * b * (a * J * a) = a * J * a * (b * (a * J * a) * b)
    calc b * (a * J * a) * b * (a * J * a) = b * a * J * (a * b * a) * J * a := by
          simp only [mul_assoc]
      _ = b * a * (J * b) * a * (b * J) * a := by rw [hb]; simp only [mul_assoc]
      _ = b * a * (b * J) * a * (J * b) * a := by rw [hJ]
      _ = (b * a * b) * J * a * J * (b * a) := by simp only [mul_assoc]
      _ = a * b * (a * J * a * J) * (b * a) := by rw [← hb]; simp only [mul_assoc]
      _ = a * b * J * a * J * (a * b * a) := by rw [hc]; simp only [mul_assoc]
      _ = a * (b * J) * a * (J * b) * a * b := by rw [hb]; simp only [mul_assoc]
      _ = a * (J * b) * a * (b * J) * a * b := by rw [hJ]
      _ = a * J * (b * a * b) * J * a * b := by simp only [mul_assoc]
      _ = a * J * a * (b * (a * J * a) * b) := by rw [← hb]; simp only [mul_assoc]

/-- A generator commutes with the later elements that do not end in it. -/
theorem commute_jucysMurphy_gt (hg : IsHeckeAction q m g) :
    ∀ k i, i + 1 < k → k < m → Commute (g i) (jucysMurphy g k)
  | 0, i, h, _ => absurd h (by omega)
  | k + 1, i, hik, hk => by
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ k by omega) with h | h
    · have hf : Commute (g i) (g k) := hg.far i k (by omega) hk
      exact (hf.mul_right (commute_jucysMurphy_gt hg k i h (by omega))).mul_right hf
    subst h
    have hb := hg.braid i hk
    have hJ := (hg.commute_jucysMurphy_lt i (i + 1) i.lt_succ_self hk).eq
    set a := g i
    set b := g (i + 1)
    set J := jucysMurphy g i
    change a * (b * (a * J * a) * b) = b * (a * J * a) * b * a
    calc a * (b * (a * J * a) * b) = a * b * a * J * a * b := by simp only [mul_assoc]
      _ = b * a * (b * J) * a * b := by rw [hb]; simp only [mul_assoc]
      _ = b * a * J * (b * a * b) := by rw [hJ]; simp only [mul_assoc]
      _ = b * (a * J * a) * b * a := by rw [← hb]; simp only [mul_assoc]

/-- Any two elements commute. -/
theorem commute_jucysMurphy (hg : IsHeckeAction q m g) :
    ∀ l k, k ≤ l → l < m → Commute (jucysMurphy g l) (jucysMurphy g k)
  | 0, k, hk, _ => by rw [Nat.le_zero.1 hk]
  | l + 1, k, hk, hl => by
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h' | rfl
      · have hf : Commute (g l) (jucysMurphy g k) := hg.commute_jucysMurphy_lt k l h' hl
        exact (hf.mul_left (commute_jucysMurphy hg l k (by omega) (by omega))).mul_left hf
      · exact hg.commute_succ k hl
    · exact Commute.refl _

variable (hg : IsHeckeAction q m g)
include hg

/-- A generator is injective. -/
theorem eq_zero_of_apply_eq_zero {i : ℕ} (hi : i + 1 < m) {v : V} (h : g i v = 0) : v = 0 := by
  have e := LinearMap.congr_fun (hg.quad i hi) v
  simpa [h] using e.symm

/-- The exchange of two eigenvalues. -/
theorem jucysMurphy_apply_gen {i : ℕ} (hi : i + 1 < m) {w : V} {x y : K}
    (hx : jucysMurphy g i w = x • w) (hy : jucysMurphy g (i + 1) w = y • w) :
    jucysMurphy g i (g i w) = y • g i w - ((q - q⁻¹) * y) • w ∧
      jucysMurphy g (i + 1) (g i w) = x • g i w + ((q - q⁻¹) * y) • w := by
  have hq := hg.quad i hi
  have e : ∀ v, g i (g i v) = (q - q⁻¹) • g i v + v := fun v => LinearMap.congr_fun hq v
  have h1 : jucysMurphy g i (g i w) = y • g i w - ((q - q⁻¹) * y) • w := by
    have h : g i (jucysMurphy g i (g i w)) = y • w := hy
    rw [← sub_eq_zero]
    refine hg.eq_zero_of_apply_eq_zero hi ?_
    rw [map_sub, map_sub, map_smul, map_smul, e, h]
    module
  refine ⟨h1, ?_⟩
  change g i (jucysMurphy g i (g i (g i w))) = _
  rw [e, map_add, map_smul, hx, h1, map_add, map_smul, map_smul, map_sub, map_smul, map_smul, e]
  module

/-- The exchange vector of two different eigenvalues is a joint eigenvector for the exchanged
ones. -/
theorem exchange_vector {i : ℕ} (hi : i + 1 < m) {w : V} {x : ℕ → K}
    (hw : ∀ k < m, jucysMurphy g k w = x k • w) (hne : x i ≠ x (i + 1)) {k : ℕ} (hk : k < m) :
    jucysMurphy g k (g i w - ((q - q⁻¹) * x (i + 1) / (x (i + 1) - x i)) • w) =
      x (Equiv.swap i (i + 1) k) •
        (g i w - ((q - q⁻¹) * x (i + 1) / (x (i + 1) - x i)) • w) := by
  obtain ⟨h1, h2⟩ := hg.jucysMurphy_apply_gen hi (hw i (by omega)) (hw (i + 1) hi)
  have hne' : x (i + 1) - x i ≠ 0 := sub_ne_zero.2 hne.symm
  rw [map_sub, map_smul, hw k hk]
  by_cases hki : k = i
  · subst hki
    rw [h1, Equiv.swap_apply_left]
    match_scalars <;> (field_simp; try ring)
  by_cases hki' : k = i + 1
  · subst hki'
    rw [h2, Equiv.swap_apply_right]
    match_scalars <;> (field_simp; try ring)
  have hc : jucysMurphy g k (g i w) = g i (jucysMurphy g k w) := by
    rcases Nat.lt_or_gt_of_ne hki with h | h
    · exact (LinearMap.congr_fun (hg.commute_jucysMurphy_lt k i h hi).eq w).symm
    · exact (LinearMap.congr_fun (hg.commute_jucysMurphy_gt k i (by omega) hk).eq w).symm
  rw [hc, hw k hk, map_smul, Equiv.swap_apply_of_ne_of_ne hki hki']
  module

variable (hq : q ≠ 0) (hroot : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hq hroot

omit hg in
/-- Even powers of `q` determine their exponents. -/
theorem sq_zpow_injective {a b : ℤ} (h : (q ^ 2) ^ a = (q ^ 2) ^ b) : a = b := by
  by_contra hne
  wlog hlt : b < a generalizing a b
  · exact this h.symm (Ne.symm hne) (by omega)
  have h1 : (q ^ 2) ^ (a - b) = 1 := by
    rw [zpow_sub₀ (pow_ne_zero 2 hq), h, div_self (zpow_ne_zero _ (pow_ne_zero 2 hq))]
  rw [← Int.toNat_of_nonneg (show 0 ≤ a - b by omega), zpow_natCast, ← pow_mul] at h1
  exact hroot _ (by omega) h1

omit hg hq in
/-- `q ^ 2 + 1` does not vanish. -/
theorem sq_add_one_ne_zero : q ^ 2 + 1 ≠ 0 := fun h =>
  hroot 4 (by omega) (by linear_combination (q ^ 2 - 1) * h)

omit hroot in
/-- An eigenvector of a generator has eigenvalue `q` or `-q⁻¹`. -/
theorem eigenvalue_eq {i : ℕ} (hi : i + 1 < m) {w : V} (hw : w ≠ 0) {c : K}
    (h : g i w = c • w) : c = q ∨ c = -q⁻¹ := by
  have e : g i (g i w) = (q - q⁻¹) • g i w + w := LinearMap.congr_fun (hg.quad i hi) w
  rw [h, map_smul, h, smul_smul, smul_smul] at e
  have e' : (c * c - ((q - q⁻¹) * c + 1)) • w = 0 := by
    rw [sub_smul, add_smul, one_smul, e, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · have : (c - q) * (c + q⁻¹) = 0 := by
      field_simp at h0 ⊢
      linear_combination h0
    exact (mul_eq_zero.1 this).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
  · exact absurd h0 hw

omit hroot in
/-- If the exchange vector vanishes, the eigenvalues differ by the factor `q ^ (± 2)`. -/
theorem ratio_of_gen_eq {i : ℕ} (hi : i + 1 < m) {w : V} (hw : w ≠ 0) {x y : K} (hne : x ≠ y)
    (h : g i w = ((q - q⁻¹) * y / (y - x)) • w) :
    y = q ^ 2 * x ∧ (q - q⁻¹) * y / (y - x) = q ∨
      q ^ 2 * y = x ∧ (q - q⁻¹) * y / (y - x) = -q⁻¹ := by
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hne.symm
  rcases hg.eigenvalue_eq hq hi hw h with hc | hc
  · refine Or.inl ⟨?_, hc⟩
    field_simp at hc
    linear_combination -hc
  · refine Or.inr ⟨?_, hc⟩
    field_simp at hc
    linear_combination hc

omit hroot in
/-- The joint eigenvalues are even powers of `q`. -/
theorem exists_zpow : ∀ k < m, ∀ (x : ℕ → K) (w : V), w ≠ 0 →
    (∀ l < m, jucysMurphy g l w = x l • w) → ∃ e : ℤ, x k = (q ^ 2) ^ e := by
  intro k
  induction k with
  | zero =>
    intro hk x w hw h
    refine ⟨0, ?_⟩
    have e : (1 - x 0) • w = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact h 0 hk
    rw [zpow_zero]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hw)).symm
  | succ k ih =>
    intro hk x w hw h
    obtain ⟨e, he⟩ := ih (by omega) x w hw h
    by_cases hne : x k = x (k + 1)
    · exact ⟨e, hne ▸ he⟩
    by_cases hu : g k w - ((q - q⁻¹) * x (k + 1) / (x (k + 1) - x k)) • w = 0
    · have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
      rcases hg.ratio_of_gen_eq hq hk hw hne (sub_eq_zero.1 hu) with ⟨h', -⟩ | ⟨h', -⟩
      · exact ⟨e + 1, by rw [h', he, zpow_add_one₀ hq2, mul_comm]⟩
      · exact ⟨e - 1, by rw [zpow_sub_one₀ hq2, ← he, ← h', mul_comm (q ^ 2),
          mul_inv_cancel_right₀ hq2]⟩
    · obtain ⟨e', he'⟩ :=
        ih (by omega) _ _ hu fun l hl => hg.exchange_vector hk h hne hl
      exact ⟨e', by simpa using he'⟩

/-- The exchange vector shows the exchanged contents, or the contents differ by one. -/
theorem hasContent_swap_or {c : ℕ → ℤ} {i : ℕ} {w : V} (hw : w ≠ 0)
    (h : ∀ k < m, jucysMurphy g k w = (q ^ 2) ^ c k • w) (hi : i + 1 < m)
    (hne : c i ≠ c (i + 1)) :
    HasContent q m g (c ∘ Equiv.swap i (i + 1)) ∨
      ∃ γ, g i w = γ • w ∧ (c (i + 1) = c i + 1 ∧ γ = q ∨ c (i + 1) = c i - 1 ∧ γ = -q⁻¹) := by
  have hx : (q ^ 2) ^ c i ≠ (q ^ 2) ^ c (i + 1) := fun e => hne (sq_zpow_injective hq hroot e)
  by_cases hu : g i w - ((q - q⁻¹) * (q ^ 2) ^ c (i + 1) /
      ((q ^ 2) ^ c (i + 1) - (q ^ 2) ^ c i)) • w = 0
  · refine Or.inr ⟨_, sub_eq_zero.1 hu, ?_⟩
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    rcases hg.ratio_of_gen_eq hq hi hw hx (sub_eq_zero.1 hu) with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl ⟨sq_zpow_injective hq hroot
        (by rw [e, zpow_add_one₀ hq2, mul_comm]), e'⟩
    · exact Or.inr ⟨sq_zpow_injective hq hroot
        (by rw [zpow_sub_one₀ hq2, ← e, mul_comm (q ^ 2), mul_inv_cancel_right₀ hq2]), e'⟩
  · exact Or.inl ⟨_, hu, fun k hk => hg.exchange_vector hi h hx hk⟩

/-- The exponents of the joint eigenvalues form a content system. -/
theorem contentSystem : ContentSystem m (HasContent q m g) where
  first := by
    rintro c ⟨w, hw, h⟩ hm
    have e : ((q ^ 2) ^ c 0 - 1) • w = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; exact (h 0 hm).symm
    exact sq_zpow_injective hq hroot
      ((sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hw)).trans (zpow_zero _).symm)
  second := by
    rintro c ⟨w, hw, h⟩ hm heq
    have e := (hg.jucysMurphy_apply_gen hm (h 0 (by omega)) (h 1 hm)).1
    change g 0 w = _ at e
    have e0 : (q ^ 2) ^ c 0 • w = w := (h 0 (by omega)).symm
    have e1 : ((q ^ 2) ^ c 0 - 1) • w = 0 := by rw [sub_smul, one_smul, e0, sub_self]
    rw [heq, sub_eq_zero.1 ((smul_eq_zero.1 e1).resolve_right hw), one_smul, mul_one,
      eq_sub_iff_add_eq, add_eq_left, smul_eq_zero] at e
    refine hw (e.resolve_left fun h' => hroot 2 (by omega) ?_)
    field_simp at h'
    linear_combination h'
  exchange := by
    rintro c i ⟨w, hw, h⟩ hi habs
    rw [le_abs] at habs
    rcases hg.hasContent_swap_or hq hroot hw h hi (by omega) with hs | ⟨γ, -, hγ⟩
    · exact hs
    · omega
  double := by
    rintro c i ⟨w, hw, h⟩ hi heq habs
    have hne : c i ≠ c (i + 1) := fun e => by simp [e] at habs
    rcases hg.hasContent_swap_or hq hroot hw h (by omega) hne with hs | ⟨γ, hγ, hγ'⟩
    · exact hs
    obtain ⟨hv1, hv2⟩ := hg.jucysMurphy_apply_gen hi (h (i + 1) (by omega)) (h (i + 2) hi)
    have hγ2 : γ * γ = (q - q⁻¹) * γ + 1 := by
      rcases hγ' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> field_simp <;> ring
    rw [← heq] at hv1 hv2
    set x := (q ^ 2) ^ c (i + 1) with hxdef
    set z := (q ^ 2) ^ c i with hzdef
    have hzx : x - z ≠ 0 := sub_ne_zero.2 fun e => hne (sq_zpow_injective hq hroot e).symm
    have hγv : γ = (q - q⁻¹) * x / (x - z) := by
      have hq2 : q ^ 2 - 1 ≠ 0 := fun e => hroot 2 (by omega) (sub_eq_zero.1 e)
      rw [eq_div_iff hzx]
      rcases hγ' with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
        rw [hxdef, hzdef, e] <;>
        [rw [zpow_add_one₀ (pow_ne_zero 2 hq)]; rw [zpow_sub_one₀ (pow_ne_zero 2 hq)]] <;>
        (field_simp; try ring)
    -- the vector with the contents exchanged
    have hA : ∀ k < m, jucysMurphy g k (g i (g (i + 1) w) - γ • g (i + 1) w - w) =
        (q ^ 2) ^ (c ∘ Equiv.swap i (i + 1)) k •
          (g i (g (i + 1) w) - γ • g (i + 1) w - w) := by
      intro k hk
      have hu1 : jucysMurphy g i (g (i + 1) w) = z • g (i + 1) w := by
        have := LinearMap.congr_fun
          (hg.commute_jucysMurphy_lt i (i + 1) i.lt_succ_self hi).eq w
        simpa [h i (by omega)] using this.symm
      have hquad : ∀ v, g i (g i v) = (q - q⁻¹) • g i v + v := fun v =>
        LinearMap.congr_fun (hg.quad i (by omega)) v
      -- the first of the two elements on `g i (g (i + 1) w)`
      have ha : jucysMurphy g i (g i (g (i + 1) w)) =
          x • g i (g (i + 1) w) - ((q - q⁻¹) * x) • g (i + 1) w -
            ((q - q⁻¹) * x) • (γ - (q - q⁻¹)) • w := by
        rw [← sub_eq_zero]
        refine hg.eq_zero_of_apply_eq_zero (i := i) (by omega) ?_
        rw [map_sub, show g i (jucysMurphy g i (g i (g (i + 1) w))) =
          jucysMurphy g (i + 1) (g (i + 1) w) from rfl, hv1]
        simp only [map_sub, map_smul, hquad, hγ]
        match_scalars <;> first
          | ring1
          | linear_combination ((q - q⁻¹) * x) * hγ2
      have hb : jucysMurphy g (i + 1) (g i (g (i + 1) w)) =
          z • g i (g (i + 1) w) + ((q - q⁻¹) * x) • g (i + 1) w -
            ((q - q⁻¹) * ((q - q⁻¹) * x)) • w := by
        change g i (jucysMurphy g i (g i (g i (g (i + 1) w)))) = _
        rw [hquad, map_add, map_smul, ha, hu1]
        simp only [map_sub, map_add, map_smul, hquad, hγ]
        match_scalars <;> first
          | ring1
          | linear_combination ((q - q⁻¹) * ((q - q⁻¹) * x)) * hγ2
          | linear_combination -((q - q⁻¹) * ((q - q⁻¹) * x)) * hγ2
      simp only [map_sub, map_smul, h k hk, Function.comp_apply]
      by_cases h0 : k = i
      · subst h0
        rw [ha, hu1, Equiv.swap_apply_left, ← hxdef, ← hzdef]
        have hs : γ * (x - z) = (q - q⁻¹) * x := by rw [hγv, div_mul_cancel₀ _ hzx]
        match_scalars <;> first
          | ring1
          | linear_combination hs
          | linear_combination -hs
          | linear_combination (γ - (q - q⁻¹)) * hs - (x - z) * hγ2
      by_cases h1 : k = i + 1
      · subst h1
        rw [hb, hv1, Equiv.swap_apply_right, ← hxdef, ← hzdef]
        have hs : γ * (x - z) = (q - q⁻¹) * x := by rw [hγv, div_mul_cancel₀ _ hzx]
        match_scalars <;> first
          | ring1
          | linear_combination hs
          | linear_combination -hs
          | linear_combination (γ - (q - q⁻¹)) * hs - (x - z) * hγ2
          | linear_combination -(γ - (q - q⁻¹)) * hs + (x - z) * hγ2
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      have hc' : ∀ v, jucysMurphy g k (g i v) = g i (jucysMurphy g k v) := fun v => by
        rcases Nat.lt_or_gt_of_ne h0 with h' | h'
        · exact (LinearMap.congr_fun (hg.commute_jucysMurphy_lt k i h' (by omega)).eq v).symm
        · exact (LinearMap.congr_fun (hg.commute_jucysMurphy_gt k i (by omega) hk).eq v).symm
      rw [hc']
      by_cases h2 : k = i + 2
      · subst h2
        rw [hv2, ← heq, ← hxdef, map_add, map_smul, map_smul, hγ]
        module
      have hc'' : jucysMurphy g k (g (i + 1) w) = g (i + 1) (jucysMurphy g k w) := by
        rcases Nat.lt_or_gt_of_ne h1 with h' | h'
        · exact (LinearMap.congr_fun (hg.commute_jucysMurphy_lt k (i + 1) h' hi).eq w).symm
        · exact (LinearMap.congr_fun
            (hg.commute_jucysMurphy_gt k (i + 1) (by omega) hk).eq w).symm
      rw [hc'', h k hk, map_smul, map_smul]
      module
    refine ⟨_, fun hu => ?_, hA⟩
    have hv : g i (g (i + 1) w) = γ • g (i + 1) w + w := by linear_combination (norm := module) hu
    have e : g i (g i (g (i + 1) w)) = (q - q⁻¹) • g i (g (i + 1) w) + g (i + 1) w :=
      LinearMap.congr_fun (hg.quad i (by omega)) _
    rw [hv, map_add, map_smul, hγ, hv] at e
    have e' : (2 * γ - (q - q⁻¹)) • w = 0 := by
      have h0 : (γ * γ) • g (i + 1) w = ((q - q⁻¹) * γ + 1) • g (i + 1) w := by rw [hγ2]
      linear_combination (norm := module) e - h0
    refine hw ((smul_eq_zero.1 e').resolve_left fun h' => sq_add_one_ne_zero hroot ?_)
    rcases hγ' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> field_simp at h' <;>
      [linear_combination h'; linear_combination -h']
  braid := by
    rintro c i ⟨w, hw, h⟩ hi heq habs
    have hne : c i ≠ c (i + 1) := fun e => by simp [e] at habs
    rcases hg.hasContent_swap_or hq hroot hw h (i := i) (by omega) hne with hs | ⟨γ, hγ, hγ'⟩
    · exact Or.inl hs
    rcases hg.hasContent_swap_or hq hroot hw h (i := i + 1) hi
      (fun e => hne (heq.trans e.symm)) with hs | ⟨δ, hδ, hδ'⟩
    · exact Or.inr hs
    exfalso
    have e := LinearMap.congr_fun (hg.braid i hi) w
    simp only [Module.End.mul_apply, hγ, hδ, map_smul, smul_smul] at e
    have e' : (γ * δ * γ - δ * γ * δ) • w = 0 := by
      rw [sub_smul, sub_eq_zero, mul_assoc, mul_assoc δ]; exact e
    have heq' : c (i + 1 + 1) = c i := heq.symm
    have h0 := (smul_eq_zero.1 e').resolve_right hw
    have hq1 := sq_add_one_ne_zero hroot
    rcases hγ' with ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;> rcases hδ' with ⟨e2, rfl⟩ | ⟨e2, rfl⟩ <;>
      first
        | omega
        | (apply hq1; field_simp at h0; linear_combination -h0)
        | (apply hq1; field_simp at h0; linear_combination h0)

omit hroot in
/-- An element has an eigenvector on every subspace that it keeps and on which the earlier ones
are scalars. -/
theorem exists_eigenvector : ∀ k < m, ∀ (x : ℕ → K) (W : Submodule K V),
    (∃ w ∈ W, w ≠ 0) → (∀ w ∈ W, ∀ l < k, jucysMurphy g l w = x l • w) →
      (∀ w ∈ W, jucysMurphy g k w ∈ W) → ∃ μ : K, ∃ w ∈ W, w ≠ 0 ∧ jucysMurphy g k w = μ • w := by
  intro k
  induction k with
  | zero =>
    rintro - x W ⟨w, hw, hw0⟩ - -
    exact ⟨1, w, hw, hw0, (one_smul K w).symm⟩
  | succ k ih =>
    rintro hk x W ⟨w₀, hw₀, hw₀0⟩ hx hW
    have hquad : ∀ v, g k (g k v) = (q - q⁻¹) • g k v + v := fun v =>
      LinearMap.congr_fun (hg.quad k hk) v
    let y := jucysMurphy g (k + 1)
    let φ : V →ₗ[K] V := g k ∘ₗ (x k • LinearMap.id - y) + (q - q⁻¹) • y
    have hexch : ∀ v, jucysMurphy g k (g k v) = g k (y v) - (q - q⁻¹) • y v := fun v => by
      rw [← sub_eq_zero]
      refine hg.eq_zero_of_apply_eq_zero hk ?_
      rw [map_sub, map_sub, map_smul, hquad, show g k (jucysMurphy g k (g k v)) = y v from rfl]
      module
    have hφ : ∀ v ∈ W, jucysMurphy g k (φ v) = φ (y v) := fun v hv => by
      simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, map_add, map_sub, map_smul, hexch,
        hx (y v) (hW v hv) k k.lt_succ_self]
      module
    by_cases hker : ∃ v ∈ W, v ≠ 0 ∧ φ v = 0
    · obtain ⟨v, hv, hv0, e⟩ := hker
      have ey : φ (y v) = 0 := by rw [← hφ v hv, e, map_zero]
      simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul] at e ey
      have e' := congrArg (g k) e
      simp only [map_add, map_sub, map_smul, hquad, map_zero] at e'
      have hg1 : ((q - q⁻¹) * x k) • g k v = y v - x k • v := by
        linear_combination (norm := module) e'
      have e'' := congrArg (g k) ey
      simp only [map_add, map_sub, map_smul, hquad, map_zero] at e''
      have hg2 : ((q - q⁻¹) * x k) • g k (y v) = y (y v) - x k • y v := by
        linear_combination (norm := module) e''
      have hchar : y (y v) - (x k * (q ^ 2 + (q⁻¹) ^ 2)) • y v + (x k * x k) • v = 0 := by
        have hqq : (q - q⁻¹) ^ 2 + 2 = q ^ 2 + (q⁻¹) ^ 2 := by field_simp; ring
        rw [← hqq]
        linear_combination (norm := module) x k • hg1 - hg2 - ((q - q⁻¹) * x k) • e
      let u := y v - (q⁻¹ ^ 2 * x k) • v
      by_cases hu : u = 0
      · exact ⟨_, v, hv, hv0, sub_eq_zero.1 hu⟩
      · refine ⟨q ^ 2 * x k, u, W.sub_mem (hW v hv) (W.smul_mem _ hv), hu, ?_⟩
        have hqq : q ^ 2 * (q⁻¹ ^ 2) = 1 := by field_simp
        change y (y v - _ • v) = _ • (y v - _ • v)
        rw [map_sub, map_smul, smul_sub, smul_smul,
          show q ^ 2 * x k * (q⁻¹ ^ 2 * x k) = x k * x k by linear_combination (x k * x k) * hqq]
        linear_combination (norm := module) hchar
    · push Not at hker
      obtain ⟨μ, _, ⟨v, hv, rfl⟩, h0, hμ⟩ := ih (by omega) x (W.map φ)
        ⟨φ w₀, Submodule.mem_map_of_mem hw₀, hker w₀ hw₀ hw₀0⟩
        (by
          rintro _ ⟨v, hv, rfl⟩ l hl
          have hc : ∀ z, jucysMurphy g l (g k z) = g k (jucysMurphy g l z) := fun z =>
            (LinearMap.congr_fun (hg.commute_jucysMurphy_lt l k hl hk).eq z).symm
          simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, LinearMap.id_apply, map_add, map_sub, map_smul, hc,
            hx v hv l (by omega), hx (y v) (hW v hv) l (by omega)]
          module)
        (by
          rintro _ ⟨v, hv, rfl⟩
          rw [hφ v hv]
          exact Submodule.mem_map_of_mem (hW v hv))
      refine ⟨μ, v, hv, fun e => h0 (by rw [e, map_zero]), ?_⟩
      by_contra hne
      refine hker (y v - μ • v) (W.sub_mem (hW v hv) (W.smul_mem _ hv)) (sub_ne_zero.2 hne) ?_
      rw [map_sub, map_smul, ← hφ v hv, hμ, sub_self]

variable [Nontrivial V]

omit hroot in
/-- There is a joint eigenvector. -/
theorem exists_hasContent : ∃ c, HasContent q m g c := by
  have key : ∀ k ≤ m, ∃ (x : ℕ → K) (w : V), w ≠ 0 ∧ ∀ l < k, jucysMurphy g l w = x l • w := by
    intro k
    induction k with
    | zero =>
      obtain ⟨w, hw⟩ := exists_ne (0 : V)
      exact fun _ => ⟨0, w, hw, fun l hl => absurd hl (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, w, hw, h⟩ := ih (by omega)
      let S : Submodule K V := ⨅ l : Fin k, (jucysMurphy g l).eigenspace (x l)
      have hmem : ∀ v, v ∈ S ↔ ∀ l < k, jucysMurphy g l v = x l • v := fun v => by
        simp [S, Submodule.mem_iInf, Fin.forall_iff]
      have hS : ∀ v ∈ S, jucysMurphy g k v ∈ S := fun v hv => by
        rw [hmem] at hv ⊢
        intro l hl
        have := LinearMap.congr_fun (hg.commute_jucysMurphy k l hl.le (by omega)).eq v
        simp only [Module.End.mul_apply, hv l hl, map_smul] at this
        exact this.symm
      obtain ⟨μ, v, hv, hv0, hμ⟩ := hg.exists_eigenvector hq k (by omega) x S
        ⟨w, (hmem w).2 h, hw⟩ (fun v hv => (hmem v).1 hv) hS
      refine ⟨fun l => if l = k then μ else x l, v, hv0, fun l hl => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hl) with hl' | rfl
      · simpa [hl'.ne] using (hmem v).1 hv l hl'
      · simpa using hμ
  obtain ⟨x, w, hw, h⟩ := key m le_rfl
  choose e he using fun k : Fin m => hg.exists_zpow hq k k.2 x w hw h
  refine ⟨fun k => if hk : k < m then e ⟨k, hk⟩ else 0, w, hw, fun k hk => ?_⟩
  simp only [h k hk, dif_pos hk, ← he ⟨k, hk⟩]

/-- If the last Jucys–Murphy element is `q ^ (-2 j)` with `0 < j`, there are vectors on which the
first generators are `-q⁻¹`. -/
theorem exists_antisymmetric {j : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hlast : ∀ v, jucysMurphy g (m - 1) v = (q ^ 2) ^ (-(j : ℤ)) • v) :
    j < m ∧ (∃ w : V, w ≠ 0 ∧ ∀ i < j, g i w = -q⁻¹ • w) ∧
      (m = j + 1 ∨ j + 1 < m ∧ ∃ w : V, w ≠ 0 ∧ ∀ i < j + 1, g i w = -q⁻¹ • w) := by
  have hP := hg.contentSystem hq hroot
  obtain ⟨c, hc⟩ := hg.exists_hasContent hq
  have hlast' : ∀ c, HasContent q m g c → c (m - 1) = -(j : ℤ) := by
    rintro c ⟨w, hw, h⟩
    have e := (h (m - 1) (by omega)).symm.trans (hlast w)
    exact sq_zpow_injective hq hroot (smul_left_injective K hw e)
  have chain : ∀ l, l < m → ∀ c, HasContent q m g c → (∀ i ≤ l, c i = -(i : ℤ)) →
      ∃ w : V, w ≠ 0 ∧ ∀ i < l, g i w = -q⁻¹ • w := by
    rintro l hlm c ⟨w, hw, h⟩ hch
    refine ⟨w, hw, fun i hi => ?_⟩
    have h1 := hch i hi.le
    have h2 := hch (i + 1) hi
    rcases hg.hasContent_swap_or hq hroot hw h (i := i) (by omega) (by omega) with
      hs | ⟨γ, hγ, hγ'⟩
    · have ha := hP.addable i (by omega) c ⟨w, hw, h⟩
      have hb := hP.addable i (by omega) _ hs
      rw [tally_swap_eq le_rfl, Function.comp_apply, Equiv.swap_apply_left] at hb
      refine absurd ?_ (ha.not_adjacent hb)
      rw [h1, h2]
      push_cast
      simp
    · rcases hγ' with ⟨e, -⟩ | ⟨-, rfl⟩
      · omega
      · exact hγ
  obtain ⟨⟨c₁, hc₁, hjm, hch₁⟩, hor⟩ := hP.exists_chain_of_last hj hm hlast' hc
  refine ⟨hjm, chain j hjm c₁ hc₁ hch₁, hor.imp_right ?_⟩
  rintro ⟨c₂, hc₂, hlt, hch₂⟩
  exact ⟨hlt, chain (j + 1) hlt c₂ hc₂ hch₂⟩

end IsHeckeAction

end BMW
