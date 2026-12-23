/-
Herbrand's theorem on the upper numbering of ramification groups.
-/
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.Quotient
import Mathlib.Data.ENat.BigOperators

/-!
# Herbrand's theorem

Let a finite group `G` act on a discrete valuation ring `B` and map onto a group `G'` that acts on a
discrete valuation ring `C`, such that Artin's function of `G'` is the mean value of Artin's
function of `G` on the cosets of the kernel `H`. Then `φ_G = φ_{G'} ∘ φ_H`, and `G^v` is mapped into
`(G')^v` for every real `v`.
-/

open IsDiscreteValuationRing IsLocalRing Ideal

namespace ComplementaryLemmas.UpperNumbering

section Monotone

variable (B : Type*) {G : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Group G]
  [Finite G] [MulSemiringAction G B]

theorem natCard_ramificationGroup_pos :
    (0 : ℝ) < Nat.card (ramificationGroup G (maximalIdeal B) 0) := Nat.cast_pos.2 Nat.card_pos

omit [Finite G] in
theorem herbrandFun_zero : herbrandFun G (maximalIdeal B) 0 = 0 := intervalIntegral.integral_same

omit [Finite G] in
/-- The ramification groups decrease. -/
theorem lowerRamificationGroup_anti {t t' : ℝ} (h : t ≤ t') :
    lowerRamificationGroup G (maximalIdeal B) t' ≤ lowerRamificationGroup G (maximalIdeal B) t := by
  intro σ hσ
  rw [mem_lowerRamificationGroup_iff, ← ceil_le_iff] at hσ ⊢
  exact le_trans (Nat.cast_le.2 (Nat.ceil_mono (add_le_add_left h 1))) hσ

/-- Herbrand's function is monotone on `[-1, ∞)`. -/
theorem herbrandFun_mono {u u' : ℝ} (hu : -1 ≤ u) (h : u ≤ u') :
    herbrandFun G (maximalIdeal B) u ≤ herbrandFun G (maximalIdeal B) u' := by
  cases nonempty_fintype G
  have h0 := natCard_ramificationGroup_pos (G := G) B
  have h1 : ∑ σ : G, trunc (u + 1) (artinFun B σ) ≤ ∑ σ : G, trunc (u' + 1) (artinFun B σ) :=
    Finset.sum_le_sum fun σ _ => trunc_le_trunc (add_le_add_left h 1) _
  rw [sum_trunc_artinFun B hu, sum_trunc_artinFun B (hu.trans h), mul_le_mul_iff_right₀ h0,
    add_le_add_iff_right] at h1
  exact h1

theorem herbrandFun_neg_one : herbrandFun G (maximalIdeal B) (-1) = -1 := by
  cases nonempty_fintype G
  have h0 := natCard_ramificationGroup_pos (G := G) B
  have h1 := sum_trunc_artinFun (G := G) B le_rfl
  have h2 : ∑ σ : G, trunc (-1 + 1) (artinFun B σ) = 0 := by
    rw [neg_add_cancel]
    exact Finset.sum_eq_zero fun σ _ => le_antisymm (trunc_le _ _) (trunc_nonneg le_rfl _)
  rw [h2, zero_eq_mul, or_iff_right h0.ne'] at h1
  linarith

theorem neg_one_le_herbrandFun {u : ℝ} (hu : -1 ≤ u) : -1 ≤ herbrandFun G (maximalIdeal B) u :=
  (herbrandFun_neg_one B).symm.trans_le (herbrandFun_mono B le_rfl hu)

/-- The infimum in the definition of the inverse of Herbrand's function is attained. -/
theorem herbrandInv_mem (v : ℝ) :
    -1 ≤ herbrandInv G (maximalIdeal B) v ∧
      v ≤ herbrandFun G (maximalIdeal B) (herbrandInv G (maximalIdeal B) v) := by
  cases nonempty_fintype G
  have h0 := natCard_ramificationGroup_pos (G := G) B
  have hset : {u : ℝ | -1 ≤ u ∧ v ≤ herbrandFun G (maximalIdeal B) u} =
      Set.Ici (-1) ∩ {u | Nat.card (ramificationGroup G (maximalIdeal B) 0) * (v + 1) ≤
        ∑ σ : G, trunc (u + 1) (artinFun B σ)} := by
    ext u
    refine and_congr_right fun hu => ?_
    rw [Set.mem_ofPred_eq, sum_trunc_artinFun B hu, mul_le_mul_iff_right₀ h0, add_le_add_iff_right]
  have hc : IsClosed {u : ℝ | -1 ≤ u ∧ v ≤ herbrandFun G (maximalIdeal B) u} := by
    rw [hset]
    exact isClosed_Ici.inter (isClosed_le continuous_const (continuous_finsetSum _ fun σ _ =>
      (continuous_trunc _).comp (continuous_id.add continuous_const)))
  refine hc.csInf_mem ?_ ⟨-1, fun u hu => hu.1⟩
  rw [hset]
  refine ⟨max (-1) (Nat.card (ramificationGroup G (maximalIdeal B) 0) * (v + 1) - 1),
    Set.mem_Ici.2 (le_max_left _ _), ?_⟩
  set r := max (-1) (Nat.card (ramificationGroup G (maximalIdeal B) 0) * (v + 1) - 1) + 1 with hr
  have hr0 : 0 ≤ r := neg_le_iff_add_nonneg.1 (le_max_left _ _)
  calc Nat.card (ramificationGroup G (maximalIdeal B) 0) * (v + 1) ≤ r :=
        sub_le_iff_le_add.1 (le_max_right _ _)
    _ = trunc r (artinFun B (1 : G)) := by rw [artinFun_one, trunc_top]
    _ ≤ ∑ σ : G, trunc r (artinFun B σ) :=
        Finset.single_le_sum (fun σ _ => trunc_nonneg hr0 (artinFun B σ)) (Finset.mem_univ 1)

end Monotone

variable {B C G G' : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C]
  [IsDomain C] [IsDiscreteValuationRing C] [Group G] [Finite G] [Group G'] [MulSemiringAction G B]
  [MulSemiringAction G' C] {f : G →* G'} [Fintype f.ker]

/-- **The sum over a coset.** -/
theorem sum_trunc_coset
    (hmean : ∀ σ : G, (Nat.card (ramificationGroup f.ker (maximalIdeal B) 0) : ℕ∞) *
      artinFun C (f σ) = ∑ τ : f.ker, artinFun B (σ * τ)) {u : ℝ} (hu : -1 ≤ u) (σ : G) :
    ∑ τ : f.ker, trunc (u + 1) (artinFun B (σ * τ)) =
      Nat.card (ramificationGroup f.ker (maximalIdeal B) 0) *
        trunc (herbrandFun f.ker (maximalIdeal B) u + 1) (artinFun C (f σ)) := by
  obtain ⟨τ₀, hτ₀⟩ := Finite.exists_max fun τ : f.ker => artinFun B (σ * τ)
  have hshift {M : Type} [AddCommMonoid M] (F : G → M) :
      ∑ τ : f.ker, F (σ * τ) = ∑ τ : f.ker, F (σ * τ₀ * τ) := by
    refine (Equiv.sum_comp (Equiv.mulLeft τ₀) fun τ : f.ker => F (σ * τ)).symm.trans ?_
    exact Finset.sum_congr rfl fun τ _ => by
      rw [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_assoc]
  have hmin (τ : f.ker) : artinFun B (σ * τ₀ * τ) = min (artinFun B τ) (artinFun B (σ * τ₀)) :=
    artinFun_mul_eq_min (by
      have := hτ₀ (τ₀ * τ)
      rwa [Subgroup.coe_mul, ← mul_assoc] at this)
  have hcard := natCard_ramificationGroup_pos (G := f.ker) B
  have hsum := hmean σ
  rw [hshift] at hsum
  rw [hshift fun g => trunc (u + 1) (artinFun B g)]
  simp only [hmin] at hsum ⊢
  rcases eq_or_ne (artinFun B (σ * τ₀)) ⊤ with h | h
  · have htop : artinFun C (f σ) = ⊤ := by
      by_contra hC
      refine WithTop.mul_ne_top (ENat.natCast_ne_top _) hC (hsum.trans ?_)
      refine ENat.sum_eq_top.2 ⟨1, Finset.mem_univ _, ?_⟩
      rw [h, min_eq_left le_top, artinFun_one]
    rw [htop, trunc_top]
    simp only [h, min_eq_left le_top]
    exact sum_trunc_artinFun (G := f.ker) B hu
  · lift artinFun B (σ * τ₀) to ℕ using h with n
    simp only [trunc_min]
    have hk (τ : f.ker) : ∃ k : ℕ, min (artinFun B τ) n = k ∧ (k : ℝ) = trunc n (artinFun B τ) := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
        (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right (artinFun B τ) n))
      have hkn : (k : ℕ∞) ≤ n := hk.trans_le (min_le_right _ _)
      refine ⟨k, hk.symm, ?_⟩
      rw [← min_self (n : ℝ), ← trunc_min, ← hk, trunc_coe, min_eq_left (by exact_mod_cast hkn)]
    choose k hk hk' using hk
    simp only [hk, ← Nat.cast_sum] at hsum
    have hC : artinFun C (f σ) ≠ ⊤ := by
      intro hC
      rw [hC, ENat.mul_top (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at hsum
      exact ENat.natCast_ne_top _ hsum.symm
    lift artinFun C (f σ) to ℕ using hC with m
    have hn : -1 ≤ (n : ℝ) - 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have hφ := sum_trunc_artinFun (G := f.ker) B hn
    rw [sub_add_cancel, ← Finset.sum_congr rfl fun τ _ => hk' τ, ← Nat.cast_sum,
      ← Nat.cast_injective (R := ℕ∞) ((Nat.cast_mul _ _).trans hsum), Nat.cast_mul,
      mul_right_inj' hcard.ne'] at hφ
    rw [trunc_coe, hφ]
    rcases le_total (u + 1) n with h | h
    · rw [min_eq_left h, min_eq_right (add_le_add_left
        (herbrandFun_mono (G := f.ker) B hu (by linarith)) 1)]
      exact sum_trunc_artinFun (G := f.ker) B hu
    · rw [min_eq_right h, min_eq_left (add_le_add_left
        (herbrandFun_mono (G := f.ker) B hn (by linarith)) 1),
        ← sum_trunc_artinFun (G := f.ker) B hn, sub_add_cancel]

/-- **Herbrand's function of a quotient**: `φ_G = φ_{G'} ∘ φ_H`. -/
theorem herbrandFun_comp [Finite G'] (hf : Function.Surjective f)
    (hmean : ∀ σ : G, (Nat.card (ramificationGroup f.ker (maximalIdeal B) 0) : ℕ∞) *
      artinFun C (f σ) = ∑ τ : f.ker, artinFun B (σ * τ)) {u : ℝ} (hu : -1 ≤ u) :
    herbrandFun G (maximalIdeal B) u =
      herbrandFun G' (maximalIdeal C) (herbrandFun f.ker (maximalIdeal B) u) := by
  cases nonempty_fintype G
  cases nonempty_fintype G'
  choose g hg using hf
  let e : G' × f.ker ≃ G := Equiv.ofBijective (fun p => g p.1 * p.2) ⟨by
    rintro ⟨s, τ⟩ ⟨s', τ'⟩ h
    have h1 := congrArg f h
    simp only [map_mul, hg, show f τ = 1 from τ.2, show f τ' = 1 from τ'.2, mul_one] at h1
    subst h1
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h)), fun σ =>
    ⟨(f σ, ⟨(g (f σ))⁻¹ * σ, by rw [MonoidHom.mem_ker, map_mul, map_inv, hg, inv_mul_cancel]⟩),
      mul_inv_cancel_left _ _⟩⟩
  have key {u : ℝ} (hu : -1 ≤ u) :
      Nat.card (ramificationGroup G (maximalIdeal B) 0) * (herbrandFun G (maximalIdeal B) u + 1) =
        Nat.card (ramificationGroup f.ker (maximalIdeal B) 0) *
          (Nat.card (ramificationGroup G' (maximalIdeal C) 0) *
            (herbrandFun G' (maximalIdeal C) (herbrandFun f.ker (maximalIdeal B) u) + 1)) := by
    rw [← sum_trunc_artinFun B hu, ← sum_trunc_artinFun C (neg_one_le_herbrandFun B hu),
      ← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [← hg s]
    exact sum_trunc_coset hmean hu (g s)
  have h0 := key neg_one_lt_zero.le
  rw [herbrandFun_zero, herbrandFun_zero, herbrandFun_zero, zero_add, mul_one, mul_one] at h0
  have h1 := key hu
  rw [h0, mul_assoc, mul_right_inj' (natCard_ramificationGroup_pos B).ne',
    mul_right_inj' (natCard_ramificationGroup_pos C).ne'] at h1
  exact add_right_cancel h1

omit [Finite G] in
/-- **Herbrand's theorem, lower numbering**: `G_u` is mapped into `(G')_{φ_H(u)}`. -/
theorem map_mem_lowerRamificationGroup [Finite G]
    (hmean : ∀ σ : G, (Nat.card (ramificationGroup f.ker (maximalIdeal B) 0) : ℕ∞) *
      artinFun C (f σ) = ∑ τ : f.ker, artinFun B (σ * τ)) {u : ℝ} (hu : -1 ≤ u) {σ : G}
    (hσ : σ ∈ lowerRamificationGroup G (maximalIdeal B) u) :
    f σ ∈ lowerRamificationGroup G' (maximalIdeal C) (herbrandFun f.ker (maximalIdeal B) u) := by
  rw [mem_lowerRamificationGroup_iff] at hσ ⊢
  refine le_antisymm (trunc_le _ _) ?_
  have hcard := natCard_ramificationGroup_pos (G := f.ker) B
  rw [← mul_le_mul_iff_right₀ hcard, ← sum_trunc_coset hmean hu,
    ← sum_trunc_artinFun (G := f.ker) B hu]
  refine Finset.sum_le_sum fun τ _ => ?_
  calc trunc (u + 1) (artinFun B (τ : G))
      = min (trunc (u + 1) (artinFun B σ)) (trunc (u + 1) (artinFun B (τ : G))) := by
        rw [hσ, min_eq_right (trunc_le _ _)]
    _ = trunc (u + 1) (min (artinFun B σ) (artinFun B (τ : G))) := ((trunc_mono _).map_min).symm
    _ ≤ trunc (u + 1) (artinFun B (σ * τ)) := trunc_mono _ (min_artinFun_le _ _)

/-- **Herbrand's theorem**: the upper numbering is compatible with quotients. -/
theorem map_mem_upperRamificationGroup [Finite G'] (hf : Function.Surjective f)
    (hmean : ∀ σ : G, (Nat.card (ramificationGroup f.ker (maximalIdeal B) 0) : ℕ∞) *
      artinFun C (f σ) = ∑ τ : f.ker, artinFun B (σ * τ)) {v : ℝ} {σ : G}
    (hσ : σ ∈ upperRamificationGroup G (maximalIdeal B) v) :
    f σ ∈ upperRamificationGroup G' (maximalIdeal C) v := by
  cases nonempty_fintype G'
  obtain ⟨hu, hv⟩ := herbrandInv_mem (G := G) B v
  have h1 := map_mem_lowerRamificationGroup hmean hu hσ
  refine lowerRamificationGroup_anti C (csInf_le ⟨-1, fun u hu => hu.1⟩ ?_) h1
  exact ⟨neg_one_le_herbrandFun B hu, hv.trans_eq (herbrandFun_comp hf hmean hu)⟩

end ComplementaryLemmas.UpperNumbering
