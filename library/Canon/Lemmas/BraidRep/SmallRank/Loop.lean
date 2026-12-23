import Canon.Lemmas.BraidRep.SmallRank.TLData
import Canon.Lemmas.TensorCat.Unitary.NormSq

/-!
# The loop value of an object of Temperley–Lieb type in a unitary fusion category

Let `V` be a simple object of a unitary fusion category with an exact pairing with itself, and
let `W 1, …, W (r - 1)` be simple objects, `r ≥ 4`, such that `V ⊗ W z` decomposes into
`W (z - 1)` and `W (z + 1)` (fusion data of Temperley–Lieb type,
`BraidRep.PathBasis.FusionData`).  Then the loop of the pairing is `± 2 cos (π / r)`:
`BraidRep.PathBasis.FusionData.exists_sign_loop`, and for an object of Temperley–Lieb type
`BraidRep.SmallRank.IsTLType.exists_loop`.  This is the hypothesis `hloop` of the path basis
theorem `BraidRep.PathBasis.exists_linearEquiv_comp_tl_of_sign`.  The family may be folded: only
members whose indices have the same parity are required to be without morphisms between them
(`BraidRep.PathBasis.IsParitySimpleFamily`).

## Outline

* With `p z a = x z a * κ z a` the library has `p z (z - 1) + p z (z + 1) = δ` (the loop value)
  and `p z a * p a z = 1` for neighbours; `p 1 0 = 0 = p (r - 1) r`.
* Positivity (`FusionData.exists_pos_mul_x_mul_κ`): at an inner vertex `z` the two fusion trees
  `W z ⟶ V ⊗ W (z ± 1) ⟶ V ⊗ (V ⊗ W z)` are orthogonal for the dagger, their squared norms have
  the same sign (a Hermitian form without isotropic vectors is definite), and the dagger of the
  cup is a multiple of the contraction; so `p z (z + 1) / p z (z - 1)` is a positive real.
* The recursion (`exists_sign_mul_two_cos`): then `δ² > 1`, `δ = s d` with `s = ± 1`, `d > 1`,
  the numbers `s * p z (z + 1)` are positive and satisfy `q 1 = d`, `q (z + 1) = d - 1 / q z`,
  ending with `d * q (r - 2) = 1`; a discrete Sturm comparison with `sin (π j / r)`
  (`chebW_casorati`) gives `d = 2 cos (π / r)` (`eq_two_mul_cos_of_ratios`).
-/

namespace BraidRep.SmallRank

open JonesRep

/-- The value at `d / 2` of the Chebyshev polynomial of the second kind of index `n - 1`: the
solution of `w (n + 2) = d * w (n + 1) - w n` with `w 0 = 0`, `w 1 = 1`. -/
noncomputable def chebW (d : ℝ) (n : ℕ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (d / 2)

/-- The sequence `chebW d` starts at `0`. -/
theorem chebW_zero (d : ℝ) : chebW d 0 = 0 := by simp [chebW]

/-- The second term of the sequence `chebW d` is `1`. -/
theorem chebW_one (d : ℝ) : chebW d 1 = 1 := by simp [chebW]

/-- The three-term recursion of the sequence `chebW d`. -/
theorem chebW_add_two (d : ℝ) (n : ℕ) :
    chebW d (n + 2) = d * chebW d (n + 1) - chebW d n := by
  unfold chebW
  have h := Polynomial.Chebyshev.U_add_two ℝ ((n : ℤ) - 1)
  rw [show ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) - 1 + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) - 1 + 1 by push_cast; ring, h,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  ring

/-- Discrete Sturm comparison of `chebW d` with the weights `sin (π j / r)`. -/
theorem chebW_casorati (r : ℕ) (d : ℝ) (j : ℕ) :
    chebW d (j + 1) * weight r j - chebW d j * weight r (j + 1) =
      (d - 2 * Real.cos (Real.pi / r)) * ∑ i ∈ Finset.range (j + 1), chebW d i * weight r i := by
  induction j with
  | zero => simp [chebW_zero, weight_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, chebW_add_two]
    have h := weight_add r j
    have h' : weight r (j + 1 + 1) =
        2 * Real.cos (Real.pi / r) * weight r (j + 1) - weight r j := by
      rw [show j + 1 + 1 = j + 2 from rfl]; linarith
    rw [h']
    ring

/-- A sequence of positive ratios `q 1 = d`, `q (z + 1) = d - 1 / q z` that reaches `0` exactly
at the step `r - 1` has `d = 2 cos (π / r)`. -/
theorem eq_two_mul_cos_of_ratios {r : ℕ} (hr : 3 ≤ r) {d : ℝ} (q : ℕ → ℝ) (h1 : q 1 = d)
    (hrec : ∀ z, 0 < z → z + 2 < r → q (z + 1) = d - 1 / q z)
    (hpos : ∀ z, 0 < z → z + 1 < r → 0 < q z) (hend : d * q (r - 2) = 1) :
    d = 2 * Real.cos (Real.pi / r) := by
  have key : ∀ z, 0 < z → z + 1 < r → 0 < chebW d z ∧ chebW d (z + 1) = q z * chebW d z := by
    intro z
    induction z with
    | zero => intro h; omega
    | succ z ih =>
      intro _ hz
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · refine ⟨by rw [chebW_one]; norm_num, ?_⟩
        rw [show 0 + 1 + 1 = 0 + 2 from rfl, chebW_add_two, chebW_zero, zero_add, chebW_one, h1]
        ring
      · obtain ⟨hw, hq⟩ := ih hz0 (by omega)
        have hqz := hpos z hz0 (by omega)
        refine ⟨by rw [hq]; positivity, ?_⟩
        rw [show z + 1 + 1 = z + 2 from rfl, chebW_add_two, hrec z hz0 (by omega), hq]
        field_simp
  obtain ⟨hw2, hq2⟩ := key (r - 2) (by omega) (by omega)
  have hr1 : r - 2 + 1 = r - 1 := by omega
  rw [hr1] at hq2
  have hwr : chebW d r = 0 := by
    have : r = (r - 2) + 2 := by omega
    rw [this, chebW_add_two, hr1, hq2]
    linear_combination chebW d (r - 2) * hend
  have hcas := chebW_casorati r d (r - 1)
  have hr2 : r - 1 + 1 = r := by omega
  rw [hr2, hwr, weight_self, zero_mul, mul_zero, sub_zero] at hcas
  have hsum : 0 < ∑ i ∈ Finset.range r, chebW d i * weight r i := by
    have hnn : ∀ i ∈ Finset.range r, 0 ≤ chebW d i * weight r i := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [chebW_zero, zero_mul]
      · have hwi : 0 < chebW d i := by
          by_cases hi2 : i + 1 < r
          · exact (key i hi0 hi2).1
          · have : i = r - 1 := by omega
            rw [this, hq2]
            exact mul_pos (hpos (r - 2) (by omega) (by omega)) hw2
        exact (mul_pos hwi (weight_pos (by omega) hi')).le
    have h1mem : 1 ∈ Finset.range r := Finset.mem_range.2 (by omega)
    have hlt : 0 < chebW d 1 * weight r 1 := by
      rw [chebW_one, one_mul]
      exact weight_pos (by omega) (by omega)
    exact lt_of_lt_of_le hlt (Finset.single_le_sum hnn h1mem)
  have := mul_eq_zero.1 hcas.symm
  rcases this with h | h
  · linarith
  · exact absurd h hsum.ne'

/-- Complex numbers `pd z`, `pu z` (`0 < z < r`) with `pd z + pu z = δ`, `pu z * pd (z + 1) = 1`,
`pd 1 = 0 = pu (r - 1)` and `pu z` a positive multiple of `pd z` in between force
`δ = ± 2 cos (π / r)`. -/
theorem exists_sign_mul_two_cos {r : ℕ} (hr : 4 ≤ r) {δ : ℂ} (pu pd : ℕ → ℂ) (hd1 : pd 1 = 0)
    (hur : pu (r - 1) = 0) (hadd : ∀ z, 0 < z → z < r → pd z + pu z = δ)
    (hmul : ∀ z, 0 < z → z + 1 < r → pu z * pd (z + 1) = 1)
    (hpos : ∀ z, 1 < z → z + 1 < r → ∃ t : ℝ, 0 < t ∧ pu z = t * pd z) :
    ∃ s : ℂ, s * s = 1 ∧ δ = s * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
  have hu1 : pu 1 = δ := by
    have := hadd 1 (by omega) (by omega)
    rw [hd1, zero_add] at this
    exact this
  -- `δ ^ 2 = 1 + t` with `t > 0`
  obtain ⟨t, ht, hpt⟩ := hpos 2 (by omega) (by omega)
  have hm1 := hmul 1 (by omega) (by omega)
  rw [hu1] at hm1
  have ha2 := hadd 2 (by omega) (by omega)
  rw [hpt] at ha2
  have hδ2 : δ * δ = ((1 + t : ℝ) : ℂ) := by
    push_cast
    linear_combination (-δ) * ha2 + (1 + (t : ℂ)) * hm1
  set d : ℝ := Real.sqrt (1 + t) with hd
  have hdpos : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hdd : d * d = 1 + t := Real.mul_self_sqrt (by linarith)
  have hfac : (δ - (d : ℂ)) * (δ + (d : ℂ)) = 0 := by
    have : ((d * d : ℝ) : ℂ) = ((1 + t : ℝ) : ℂ) := by rw [hdd]
    push_cast at this hδ2
    linear_combination hδ2 - this
  obtain ⟨s, hs, hδs⟩ : ∃ s : ℂ, s * s = 1 ∧ δ = s * (d : ℂ) := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact ⟨1, by norm_num, by linear_combination h⟩
    · exact ⟨-1, by norm_num, by linear_combination h⟩
  have hs0 : s ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact zero_ne_one hs
  -- all `pu z` are `s` times a positive real
  have key : ∀ z, 0 < z → z + 1 < r → ∃ q : ℝ, 0 < q ∧ pu z = s * (q : ℂ) := by
    intro z
    induction z with
    | zero => intro h; omega
    | succ z ih =>
      intro _ hz
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · exact ⟨d, hdpos, by rw [zero_add, hu1, hδs]⟩
      · obtain ⟨q, hq, hpq⟩ := ih hz0 (by omega)
        obtain ⟨t', ht', hpt'⟩ := hpos (z + 1) (by omega) hz
        have hm := hmul z hz0 (by omega)
        rw [hpq] at hm
        have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
        refine ⟨t' / q, div_pos ht' hq, ?_⟩
        rw [hpt']
        push_cast
        field_simp
        linear_combination (t' : ℂ) * s * hm - (t' : ℂ) * (q : ℂ) * pd (z + 1) * hs
  choose! q hq hpq using key
  have hq1 : q 1 = d := by
    have h := hpq 1 (by omega) (by omega)
    rw [hu1, hδs] at h
    exact_mod_cast (mul_left_cancel₀ hs0 h).symm
  have hd2 : d = 2 * Real.cos (Real.pi / r) := by
    refine eq_two_mul_cos_of_ratios (by omega) q hq1 ?_ (fun z hz0 hz => hq z hz0 hz) ?_
    · intro z hz0 hz
      have hqz := hq z hz0 (by omega)
      have hq0 : (q z : ℂ) ≠ 0 := by exact_mod_cast hqz.ne'
      have hm := hmul z hz0 (by omega)
      rw [hpq z hz0 (by omega)] at hm
      have ha := hadd (z + 1) (by omega) (by omega)
      rw [hpq (z + 1) (by omega) (by omega), hδs] at ha
      have h3 : ((q (z + 1) : ℝ) : ℂ) = ((d - 1 / q z : ℝ) : ℂ) := by
        push_cast
        field_simp
        have e1 : s * (s * (q z : ℂ) * pd (z + 1)) = s := by rw [hm, mul_one]
        have e2 : pd (z + 1) * (q z : ℂ) = s := by
          linear_combination e1 - pd (z + 1) * (q z : ℂ) * hs
        have e3 : s * (pd (z + 1) + s * (q (z + 1) : ℂ)) = s * (s * (d : ℂ)) := by rw [ha]
        linear_combination (q z : ℂ) * e3 +
          (-(q z : ℂ) * (q (z + 1) : ℂ) + (q z : ℂ) * (d : ℂ)) * hs
          - s * e2 - hs
      exact_mod_cast h3
    · have hqz := hq (r - 2) (by omega) (by omega)
      have hm := hmul (r - 2) (by omega) (by omega)
      rw [hpq (r - 2) (by omega) (by omega)] at hm
      have hr1 : r - 2 + 1 = r - 1 := by omega
      rw [hr1] at hm
      have ha := hadd (r - 1) (by omega) (by omega)
      rw [hur, add_zero, hδs] at ha
      rw [ha] at hm
      have h3 : ((d * q (r - 2) : ℝ) : ℂ) = 1 := by
        push_cast
        linear_combination hm - (d : ℂ) * (q (r - 2) : ℂ) * hs
      exact_mod_cast h3
  exact ⟨s, hs, by rw [hδs, hd2]⟩

end BraidRep.SmallRank

namespace BraidRep.PathBasis

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

universe v u

section Counit

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- Every morphism `V ⊗ V ⟶ 𝟙` is a multiple of the counit of an exact pairing of `V` with
itself, when the endomorphisms of `V` are scalars. -/
theorem exists_smul_counit [MonoidalPreadditive C] [MonoidalLinear ℂ C] {V : C}
    [ExactPairing V V] (hV : ∀ f : V ⟶ V, ∃ c : ℂ, f = c • 𝟙 V) (g : V ⊗ V ⟶ 𝟙_ C) :
    ∃ c : ℂ, g = c • ε_ V V := by
  obtain ⟨c, hc⟩ := hV (bend V g ≫ (ρ_ V).hom)
  refine ⟨c, ?_⟩
  have h1 : bend V g = c • (ρ_ V).inv := by
    rw [← cancel_mono (ρ_ V).hom, hc, Linear.smul_comp, Iso.inv_hom_id]
  have h2 : unbend V (ρ_ V).inv = ε_ V V := by
    simp [unbend_def, unitors_equal]
  rw [← unbend_bend V g, h1, unbend_smul, h2]

end Counit

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

namespace FusionData

variable {r : ℕ} {W : ℕ → C} {V : C} [ExactPairing V V]

/-- Positivity of the ratio of the two diagonal coefficients at an inner vertex of the line, in
a unitary fusion category: the two fusion trees `W z ⟶ V ⊗ W (z ± 1) ⟶ V ⊗ (V ⊗ W z)` are
orthogonal for the dagger, their squared norms have the same sign, and the dagger of the cup is
a multiple of the contraction. -/
theorem exists_pos_mul_x_mul_κ [Simple V] (hW : ∀ ℓ, 0 < ℓ → ℓ < r → Simple (W ℓ))
    (S : IsParitySimpleFamily r W) (D : FusionData r W V) {z : ℕ} (hz1 : 1 < z) (hzr : z + 1 < r) :
    ∃ t : ℝ, 0 < t ∧
      D.x z (z + 1) * D.κ z (z + 1) = (t : ℂ) * (D.x z (z - 1) * D.κ z (z - 1)) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hz0 : 0 < z := by omega
  have hzr' : z < r := by omega
  have : Simple (W z) := hW z hz0 hzr'
  have hid : 𝟙 (W z) ≠ 0 := S.id_ne_zero z hz0 hzr'
  have hva : Valid r z (z - 1) := ⟨hz0, hzr', by omega, by omega, Or.inl (by omega)⟩
  have hvb : Valid r z (z + 1) := ⟨hz0, hzr', by omega, hzr, Or.inr rfl⟩
  -- the two fusion trees and the contraction
  let u : ℕ → (W z ⟶ V ⊗ (V ⊗ W z)) := fun a => D.inc a z ≫ V ◁ D.inc z a
  let con : V ⊗ (V ⊗ W z) ⟶ W z := (α_ V V (W z)).inv ≫ ε_ V V ▷ W z ≫ (λ_ (W z)).hom
  have hucon : ∀ a, u a ≫ con = D.κ z a • 𝟙 (W z) := fun a => by
    show (D.inc a z ≫ V ◁ D.inc z a) ≫ (α_ V V (W z)).inv ≫ ε_ V V ▷ W z ≫ (λ_ (W z)).hom = _
    rw [comp_whiskerLeft_contract, D.inc_comp_unbend S hz0 hzr']
  -- the dagger of the cup is a multiple of the contraction
  obtain ⟨e, he⟩ := exists_smul_counit (V := V)
    (fun f => by
      obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ V) f
      exact ⟨c, hc.symm⟩) (dagger (η_ V V))
  have hcup : dagger (bend V (𝟙 (V ⊗ W z))) = e • con := by
    rw [bend_def, MonoidalCategory.whiskerLeft_id, Category.comp_id, dagger_comp, dagger_comp,
      IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_leftUnitor_inv, he]
    show ((α_ V V (W z)).inv ≫ (e • ε_ V V) ▷ W z) ≫ (λ_ (W z)).hom =
      e • ((α_ V V (W z)).inv ≫ ε_ V V ▷ W z ≫ (λ_ (W z)).hom)
    simp
  -- orthogonality of the two trees
  have horth : ∀ a b, 0 < a → a < r → 0 < b → b < r → a ≠ b → a % 2 = b % 2 →
      u a ≫ dagger (u b) = 0 := by
    intro a b ha0 har hb0 hbr hab hpar
    show (D.inc a z ≫ V ◁ D.inc z a) ≫ dagger (D.inc b z ≫ V ◁ D.inc z b) = 0
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc,
      ← Category.assoc (V ◁ D.inc z a), ← MonoidalCategory.whiskerLeft_comp,
      S.hom_eq_zero a b ha0 har hb0 hbr hab hpar (D.inc z a ≫ dagger (D.inc z b))]
    simp
  have hnorm : ∀ a, u a ≫ dagger (u a) = (daggerNormSq (u a) : ℂ) • 𝟙 (W z) := fun a =>
    comp_dagger_self_eq_daggerNormSq_smul (u a)
  -- the trees are not zero
  have hune : ∀ a, Valid r z a → u a ≠ 0 := by
    intro a ha h0
    have h1 := hucon a
    rw [h0, Limits.zero_comp] at h1
    have h2 : (0 : ℂ) • 𝟙 (W z) = D.κ z a • 𝟙 (W z) := by rw [zero_smul]; exact h1
    exact D.κ_ne_zero S ha (smul_id_inj hid h2).symm
  -- the expansion of the dagger of the cup
  have hexp : dagger (bend V (𝟙 (V ⊗ W z))) =
      starRingEnd ℂ (D.x z (z - 1)) • dagger (u (z - 1)) +
        starRingEnd ℂ (D.x z (z + 1)) • dagger (u (z + 1)) := by
    rw [D.cup_eq S hz0 hzr', map_add, dagger_smul, dagger_smul]
  -- the two evaluations of `u a ≫ (cup)†`
  have hA : e * D.κ z (z - 1) =
      starRingEnd ℂ (D.x z (z - 1)) * (daggerNormSq (u (z - 1)) : ℂ) := by
    have h1 : u (z - 1) ≫ dagger (bend V (𝟙 (V ⊗ W z))) = (e * D.κ z (z - 1)) • 𝟙 (W z) := by
      rw [hcup, Linear.comp_smul, hucon, smul_smul]
    rw [hexp, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, hnorm,
      horth (z - 1) (z + 1) (by omega) (by omega) (by omega) hzr (by omega) (by omega), smul_zero,
      add_zero,
      smul_smul] at h1
    exact (smul_id_inj hid h1).symm
  have hB : e * D.κ z (z + 1) =
      starRingEnd ℂ (D.x z (z + 1)) * (daggerNormSq (u (z + 1)) : ℂ) := by
    have h1 : u (z + 1) ≫ dagger (bend V (𝟙 (V ⊗ W z))) = (e * D.κ z (z + 1)) • 𝟙 (W z) := by
      rw [hcup, Linear.comp_smul, hucon, smul_smul]
    rw [hexp, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, hnorm,
      horth (z + 1) (z - 1) (by omega) hzr (by omega) (by omega) (by omega) (by omega), smul_zero,
      zero_add,
      smul_smul] at h1
    exact (smul_id_inj hid h1).symm
  -- signs
  have hNN := daggerNormSq_mul_pos (hune (z - 1) hva) (hune (z + 1) hvb)
  have hNa : daggerNormSq (u (z - 1)) ≠ 0 := fun h => by
    rw [h, zero_mul] at hNN; exact lt_irrefl _ hNN
  have hNb : daggerNormSq (u (z + 1)) ≠ 0 := fun h => by
    rw [h, mul_zero] at hNN; exact lt_irrefl _ hNN
  have hxa : D.x z (z - 1) ≠ 0 := fun h => by
    have := D.x_mul_κ S hva
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hxb : D.x z (z + 1) ≠ 0 := fun h => by
    have := D.x_mul_κ S hvb
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have he0 : e ≠ 0 := fun h => by
    rw [h, zero_mul] at hA
    have h2 : starRingEnd ℂ (D.x z (z - 1)) ≠ 0 := by
      simpa using hxa
    exact mul_ne_zero h2 (by exact_mod_cast hNa) hA.symm
  have hna : 0 < Complex.normSq (D.x z (z - 1)) := Complex.normSq_pos.2 hxa
  have hnb : 0 < Complex.normSq (D.x z (z + 1)) := Complex.normSq_pos.2 hxb
  have hquot : 0 < daggerNormSq (u (z + 1)) / daggerNormSq (u (z - 1)) := by
    have : daggerNormSq (u (z + 1)) / daggerNormSq (u (z - 1)) =
        daggerNormSq (u (z - 1)) * daggerNormSq (u (z + 1)) / daggerNormSq (u (z - 1)) ^ 2 := by
      field_simp
    rw [this]
    exact div_pos hNN (by positivity)
  refine ⟨Complex.normSq (D.x z (z + 1)) / Complex.normSq (D.x z (z - 1)) *
    (daggerNormSq (u (z + 1)) / daggerNormSq (u (z - 1))), by positivity, ?_⟩
  have hA' : e * (D.x z (z - 1) * D.κ z (z - 1)) =
      (Complex.normSq (D.x z (z - 1)) : ℂ) * (daggerNormSq (u (z - 1)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination D.x z (z - 1) * hA
  have hB' : e * (D.x z (z + 1) * D.κ z (z + 1)) =
      (Complex.normSq (D.x z (z + 1)) : ℂ) * (daggerNormSq (u (z + 1)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination D.x z (z + 1) * hB
  have hna' : (Complex.normSq (D.x z (z - 1)) : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
  have hNa' : (daggerNormSq (u (z - 1)) : ℂ) ≠ 0 := by exact_mod_cast hNa
  apply mul_left_cancel₀ he0
  rw [hB']
  push_cast
  field_simp
  linear_combination (-(Complex.normSq (D.x z (z + 1)) : ℂ) * (daggerNormSq (u (z + 1)) : ℂ)) * hA'

/-- **The loop value of an object of Temperley–Lieb type.**  In a unitary fusion category let
`V` be a simple object with an exact pairing with itself and let `W 1, …, W (r - 1)`, `r ≥ 4`,
be simple objects, without nonzero morphisms between different ones, with fusion data
`V ⊗ W z = W (z - 1) ⊕ W (z + 1)`.  Then the loop of the pairing is `σ * 2 cos (π / r)` for a
sign `σ`. -/
theorem exists_sign_loop [Simple V] (hr : 4 ≤ r) (hW : ∀ ℓ, 0 < ℓ → ℓ < r → Simple (W ℓ))
    (S : IsParitySimpleFamily r W) (D : FusionData r W V) :
    ∃ σ : ℂ, σ * σ = 1 ∧
      η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  obtain ⟨δ, hδ⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) (η_ V V ≫ ε_ V V)
  have hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C) := hδ.symm
  have hd1 : D.x 1 (1 - 1) * D.κ 1 (1 - 1) = 0 := by
    rw [D.κ_eq_zero S (by omega) (by omega) (fun h => by have := h.2.2.1; omega), mul_zero]
  have hur : D.x (r - 1) (r - 1 + 1) * D.κ (r - 1) (r - 1 + 1) = 0 := by
    rw [D.κ_eq_zero S (by omega) (by omega) (fun h => by have := h.2.2.2.1; omega), mul_zero]
  have hadd : ∀ z, 0 < z → z < r →
      D.x z (z - 1) * D.κ z (z - 1) + D.x z (z + 1) * D.κ z (z + 1) = δ :=
    fun z hz0 hzr => D.x_mul_κ_add S hloop hz0 hzr
  have hmul : ∀ z, 0 < z → z + 1 < r →
      D.x z (z + 1) * D.κ z (z + 1) * (D.x (z + 1) (z + 1 - 1) * D.κ (z + 1) (z + 1 - 1)) = 1 := by
    intro z hz0 hzr
    have hv : Valid r z (z + 1) := ⟨hz0, by omega, by omega, hzr, Or.inr rfl⟩
    have e1 := D.x_mul_κ S hv
    have e2 := D.x_mul_κ S hv.symm
    rw [Nat.add_sub_cancel]
    linear_combination (D.x (z + 1) z * D.κ z (z + 1)) * e1 + e2
  have hpos : ∀ z, 1 < z → z + 1 < r → ∃ t : ℝ, 0 < t ∧
      D.x z (z + 1) * D.κ z (z + 1) = (t : ℂ) * (D.x z (z - 1) * D.κ z (z - 1)) :=
    fun z hz1 hzr => D.exists_pos_mul_x_mul_κ hW S hz1 hzr
  obtain ⟨s, hs, hδs⟩ := BraidRep.SmallRank.exists_sign_mul_two_cos hr (δ := δ)
    (fun z => D.x z (z + 1) * D.κ z (z + 1)) (fun z => D.x z (z - 1) * D.κ z (z - 1)) hd1 hur
    hadd hmul hpos
  exact ⟨s, hs, by rw [hloop, hδs]⟩

end FusionData

end BraidRep.PathBasis

namespace BraidRep.SmallRank

open CategoryTheory MonoidalCategory TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {r : ℕ} {V : C} {W : ℕ → C}

/-- The family of an object of Temperley–Lieb type in a fusion category over `ℂ`: the members
are not zero, their endomorphisms are scalars and there are no nonzero morphisms between two
different members whose indices have the same parity. -/
theorem IsTLType.isParitySimpleFamily (h : IsTLType r V W) :
    PathBasis.IsParitySimpleFamily r W :=
  have := IsLocallyFinite.hasKernels ℂ C
  ⟨fun _ h0 hl f => h.end_eq ℂ h0 hl f, fun _ h0 hl => h.id_ne_zero h0 hl,
    fun _ _ h0 hl h0' hl' hne hpar f => h.hom_eq_zero h0 hl h0' hl' hpar hne f⟩

/-- **The loop value of an object of Temperley–Lieb type** at `r ≥ 4` in a unitary fusion
category: for every exact pairing of the object with itself the loop is `σ * 2 cos (π / r)` with
a sign `σ`. -/
theorem IsTLType.exists_loop [DaggerCategory C] [IsUnitaryFusion C] (h : IsTLType r V W)
    (hr : 4 ≤ r) [ExactPairing V V] :
    ∃ σ : ℂ, σ * σ = 1 ∧
      η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C) := by
  have := h.simple_gen (by omega)
  obtain ⟨D⟩ := h.nonempty_fusionData
  exact D.exists_sign_loop hr h.simple h.isParitySimpleFamily

end BraidRep.SmallRank
