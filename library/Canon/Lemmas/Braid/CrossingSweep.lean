/-
The holonomy of the roots along the two sides of the model path of polynomials.
-/
import Canon.Lemmas.Braid.CrossingPath
import Canon.Lemmas.Braid.ConfLoop.HolonomyClose
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.AngularPath

/-!
# Sweeping along the two sides of the crossing path

Let the coefficients of a family of monic polynomials follow the model path
`Braid.CrossingPath.coeffPath` closely, with a parameter that passes the double roots in the upper
or in the lower half-plane. The roots follow the word `T j` between the double roots; at a double
root the pair does not change its slots on the upper side, and makes the generator `σ (i j)` on
the lower side.

## Main results

* `Braid.CrossingPath.holonomy_word`: over the interval of a word the holonomy is the word.
* `Braid.CrossingPath.holonomy_event_upper`, `Braid.CrossingPath.holonomy_event_lower`: over the
  interval of an event it is `1` on the upper and the generator on the lower side.
* `Braid.CrossingPath.exists_holonomy_chain`: the holonomy of the whole side.
-/

open Set
open scoped ComplexConjugate

namespace Complex

/-- In the open right half-plane the real part of the square root dominates a small multiple of
its norm. -/
theorem mul_norm_sqrt_lt_re {z : ℂ} (hz : 0 < z.re) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 16) :
    η * ‖z.sqrt‖ < z.sqrt.re := by
  refine lt_of_pow_lt_pow_left₀ 2 (sqrt_re_nonneg z) ?_
  rw [mul_pow, norm_sqrt_sq, sqrt_re_sq]
  have h : η ^ 2 * ‖z‖ ≤ (1 / 16) ^ 2 * ‖z‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη hη1 2) (norm_nonneg z)
  linarith [re_le_norm z]

end Complex

namespace Braid.CrossingPath

open Complex (I sqrt)

variable {N k : ℕ}

/-! ### Roots near a configuration -/

/-- Coefficients close to those of `ρ` have roots close to `ρ`. -/
theorem exists_norm_sub_le_of_near {n : ℕ} {c U ρ : Fin n → ℂ} (hU : MonicRoots.IsRoots c U)
    {R η : ℝ} (hR : 1 ≤ R) (hρ : ∀ a, ‖ρ a‖ ≤ R) (hη : 0 ≤ η)
    (hc : (∑ l, ‖c l - coeffs ρ l‖) * R ^ n < η ^ n) (a : Fin n) : ∃ b, ‖U b - ρ a‖ ≤ η := by
  have h := MonicRoots.norm_eval_sub_eval_le c (coeffs ρ) hR (hρ a)
  rw [(isRoots_coeffs ρ).eval_apply a, sub_zero] at h
  obtain ⟨b, hb⟩ := hU.exists_norm_sub_lt hη (h.trans_lt hc)
  exact ⟨b, by rw [norm_sub_rev]; exact hb.le⟩

/-- The roots of the slots and of the strands of a word are bounded by the number of strands. -/
theorem norm_wordConf_le (T : List (Fin (N + 1 - 1) × Bool)) (t₀ t : ℝ) (a : Fin (N + 1)) :
    ‖wordConf T t₀ t a‖ ≤ (N : ℝ) + 1 := by
  rw [wordConf, toRoot, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj]
  set p := strand T a ((t - t₀) * (T.length + 1))
  have h1 := strand_re_mem T a ((t - t₀) * (T.length + 1))
  have h2 := strand_abs_im_le T a ((t - t₀) * (T.length + 1))
  push_cast at h1
  linarith [Complex.norm_le_abs_re_add_abs_im p, abs_of_nonneg h1.1]

/-- The roots of a configuration with one pair are bounded by the number of strands. -/
theorem norm_pairConf_le (i : Fin N) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) (a : Fin (N + 1)) :
    ‖pairConf i v a‖ ≤ (N : ℝ) + 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have ha : ((a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hc : ‖-I * (((i : ℕ) : ℂ) + 1 / 2)‖ = (i : ℕ) + 1 / 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul,
      show ((i : ℕ) : ℂ) + 1 / 2 = (((i : ℕ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold pairConf
  split_ifs
  · linarith [norm_add_le (-I * (((i : ℕ) : ℂ) + 1 / 2)) v]
  · linarith [norm_sub_le (-I * (((i : ℕ) : ℂ) + 1 / 2)) v]
  · simp only [slotRoot, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
    linarith

/-- Outside the pair, a later slot is lower by at least one in the imaginary part. -/
theorem pairConf_im_add_one_le (i : Fin N) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) {a b : Fin (N + 1)}
    (hab : a < b) (hne : ¬(a = i.castSucc ∧ b = i.succ)) :
    (pairConf i v b).im + 1 ≤ (pairConf i v a).im := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
  have hab' : (a : ℕ) + 1 ≤ (b : ℕ) := hab
  have him : ∀ c : Fin (N + 1), (pairConf i v c).im =
      if c = i.castSucc then -((i : ℕ) + 1 / 2 : ℝ) + v.im
      else if c = i.succ then -((i : ℕ) + 1 / 2 : ℝ) - v.im else -((c : ℕ) : ℝ) := fun c => by
    unfold pairConf
    split_ifs <;> simp [slotRoot]
  rw [him, him]
  have hne' : ¬((a : ℕ) = i ∧ (b : ℕ) = i + 1) := fun h =>
    hne ⟨Fin.ext h.1, Fin.ext h.2⟩
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs with hb1 hb2 ha1 ha2 ha1 ha2 ha1 ha2
  all_goals
    first
      | omega
      | (have : ((a : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (a : ℕ) + 1 ≤ i by omega)
         linarith)
      | (have : ((i : ℕ) : ℝ) + 2 ≤ (b : ℕ) := by exact_mod_cast (show (i : ℕ) + 2 ≤ b by omega)
         linarith)
      | (have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab'
         linarith)

/-- The radius of the disc of a root near a configuration with one pair: `ηp` for the pair and
`η` for the other roots. -/
noncomputable def discRadius (i : Fin N) (η ηp : ℝ) (a : Fin (N + 1)) : ℝ :=
  if a = i.castSucc ∨ a = i.succ then ηp else η

/-- Roots near a pair with offsets `±v` when the polynomial is small there relative to `‖v‖²`. -/
theorem exists_norm_sub_le_pair {c U : Fin (N + 1) → ℂ} (hU : MonicRoots.IsRoots c U) (i : Fin N)
    {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) (hv0 : v ≠ 0) {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hε : ε < η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1))
    (hc : ∀ a, ‖MonicRoots.eval c (pairConf i v a)‖ ≤ ε * ‖v‖ ^ 2) (a : Fin (N + 1)) :
    ∃ b, ‖U b - pairConf i v a‖ ≤ discRadius i η (η * ‖v‖) a := by
  classical
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hvpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) _
  have hεv : ∀ a, ‖MonicRoots.eval c (pairConf i v a)‖ <
      η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) * ‖v‖ ^ 2 := fun a =>
    (hc a).trans_lt (mul_lt_mul_of_pos_right hε hvpos)
  have hsmall : η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) * ‖v‖ ^ 2 ≤ η ^ (N + 1) :=
    calc η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) * ‖v‖ ^ 2 ≤ η ^ (N + 1) * 1 * 1 :=
          mul_le_mul (mul_le_mul (pow_le_pow_of_le_one hη.le (by linarith) (Nat.le_add_right _ _))
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by positivity)) hv2
            (by positivity) (by positivity)
      _ = η ^ (N + 1) := by ring
  have hout : ∀ a, ∃ b, ‖pairConf i v a - U b‖ < η := fun a =>
    hU.exists_norm_sub_lt hη.le ((hεv a).trans_le hsmall)
  by_cases ha : a = i.castSucc ∨ a = i.succ
  swap
  · obtain ⟨b, hb⟩ := hout a
    exact ⟨b, by rw [discRadius, if_neg ha, norm_sub_rev]; exact hb.le⟩
  choose g hg using hout
  set s := ((Finset.univ : Finset (Fin (N + 1))).erase i.castSucc).erase i.succ with hs
  -- outside the pair the roots are far from each other and from the pair
  have hfar : ∀ p q, p ≠ q → ¬((p = i.castSucc ∨ p = i.succ) ∧ (q = i.castSucc ∨ q = i.succ)) →
      1 ≤ ‖pairConf i v p - pairConf i v q‖ := fun p q hpq hn => by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, le_abs]
    rcases lt_or_gt_of_ne hpq with h | h
    · exact Or.inl (le_sub_iff_add_le'.2 (pairConf_im_add_one_le i hv h fun e =>
        hn ⟨Or.inl e.1, Or.inr e.2⟩))
    · have := pairConf_im_add_one_le i hv h fun e => hn ⟨Or.inr e.2, Or.inl e.1⟩
      exact Or.inr (by linarith)
  have hmem : ∀ q, q ∈ s ↔ ¬(q = i.castSucc ∨ q = i.succ) := fun q => by
    simp only [hs, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hinj : InjOn g s := fun p hp q hq hpq => by
    by_contra hne'
    have h := hfar p q hne' fun h => (hmem p).1 hp h.1
    have e1 := hg p
    have e2 := hg q
    rw [hpq] at e1
    rw [norm_sub_rev] at e2
    linarith [norm_sub_le_norm_sub_add_norm_sub (pairConf i v p) (U (g q)) (pairConf i v q)]
  set t := s.image g
  have ht : t.card = N - 1 := by
    rw [Finset.card_image_of_injOn hinj, hs, Finset.card_erase_of_mem (by simp [hne]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hN : 1 ≤ N := i.pos
  have htc : tᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, ht]; omega
  have hlow : (3 / 4 : ℝ) ^ (N + 1) ≤ ∏ b ∈ t, ‖pairConf i v a - U b‖ := by
    refine le_trans (pow_le_pow_of_le_one (n := N + 1) (m := N - 1) (by norm_num) (by norm_num)
      (by omega)) ?_
    rw [← ht, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun b hb => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    have hq' := (hmem q).1 hq
    have h := hfar a q (fun e => hq' (e ▸ ha)) fun h => hq' h.2
    have e2 := hg q
    rw [norm_sub_rev] at e2
    linarith [norm_sub_le_norm_sub_add_norm_sub (pairConf i v a) (U (g q)) (pairConf i v q)]
  have hprod : (∏ b ∈ tᶜ, ‖pairConf i v a - U b‖) * ∏ b ∈ t, ‖pairConf i v a - U b‖ <
      (η * ‖v‖) ^ tᶜ.card * (3 / 4) ^ (N + 1) := by
    rw [Finset.prod_compl_mul_prod, ← norm_prod, ← hU, htc]
    refine (hεv a).trans_le ?_
    calc η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1) * ‖v‖ ^ 2
        ≤ η ^ 2 * (3 / 4) ^ (N + 1) * ‖v‖ ^ 2 := by
          gcongr ?_ * _ * _
          exact pow_le_pow_of_le_one hη.le (by linarith) (by omega)
      _ = (η * ‖v‖) ^ 2 * (3 / 4) ^ (N + 1) := by ring
  obtain ⟨b, -, hb⟩ := MonicRoots.exists_norm_sub_lt_of_prod_lt (U := U)
    (mul_nonneg hη.le (norm_nonneg v)) (s := tᶜ)
    (lt_of_mul_lt_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlow
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_lt hprod) (by positivity))
  exact ⟨b, by rw [discRadius, if_pos ha, norm_sub_rev]; exact hb.le⟩

/-! ### The holonomy of a pair -/

/-- The discs around a configuration with one pair are disjoint. -/
theorem discRadius_add_lt (i : Fin N) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) {η ηp : ℝ} (hη : η ≤ 1 / 16)
    (hηp : ηp ≤ η) (hvp : ηp < ‖v‖) {a b : Fin (N + 1)} (hab : a ≠ b) :
    discRadius i η ηp a + discRadius i η ηp b < ‖pairConf i v a - pairConf i v b‖ := by
  have hle : ∀ c, discRadius i η ηp c ≤ η := fun c => by unfold discRadius; split_ifs <;> linarith
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  wlog hlt : a < b generalizing a b
  · have := this (Ne.symm hab) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
    rwa [add_comm, norm_sub_rev] at this
  by_cases hc : a = i.castSucc ∧ b = i.succ
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [discRadius, pairConf, true_or, or_true, if_true, hne, if_false]
    rw [add_sub_sub_cancel, ← two_mul v, norm_mul, Complex.norm_ofNat]
    linarith
  · have h := pairConf_im_add_one_le i hv hlt hc
    have h' := Complex.abs_im_le_norm (pairConf i v a - pairConf i v b)
    rw [Complex.sub_im] at h'
    linarith [hle a, hle b, le_abs_self ((pairConf i v a).im - (pairConf i v b).im)]

/-- The data of `n` continuous roots near a continuous configuration with one pair. -/
structure NearPair (i : Fin N) (U : Fin (N + 1) → ℝ → ℂ) (s₀ s₁ : ℝ) (v : ℝ → ℂ) (η : ℝ)
    (ηp : ℝ → ℝ) : Prop where
  le : s₀ ≤ s₁
  continuousOn_roots : ∀ b, ContinuousOn (U b) (Icc s₀ s₁)
  continuousOn_offset : ContinuousOn v (Icc s₀ s₁)
  continuousOn_radius : ContinuousOn ηp (Icc s₀ s₁)
  norm_offset_le : ∀ s ∈ Icc s₀ s₁, ‖v s‖ ≤ 1 / 2
  small : η ≤ 1 / 16
  radius_le : ∀ s ∈ Icc s₀ s₁, ηp s ≤ η
  near : ∀ s ∈ Icc s₀ s₁, ∀ a, ∃ b, ‖U b s - pairConf i (v s) a‖ ≤ discRadius i η (ηp s) a

/-- The numbering of the roots by the slots of the configuration with one pair. -/
theorem NearPair.exists_equiv {i : Fin N} {U : Fin (N + 1) → ℝ → ℂ} {s₀ s₁ : ℝ} {v : ℝ → ℂ}
    {η : ℝ} {ηp : ℝ → ℝ} (h : NearPair i U s₀ s₁ v η ηp)
    (hvp : ∀ s ∈ Icc s₀ s₁, ηp s < ‖v s‖) :
    ∃ e : Fin (N + 1) ≃ Fin (N + 1), ∀ s ∈ Icc s₀ s₁,
      (∀ a, ‖U (e a) s - pairConf i (v s) a‖ ≤ discRadius i η (ηp s) a) ∧
        ∀ a b, a < b → ¬(a = i.castSucc ∧ b = i.succ) → (U (e b) s).im < (U (e a) s).im := by
  have hρ : ∀ a, ContinuousOn (fun s => pairConf i (v s) a) (Icc s₀ s₁) := fun a => by
    unfold pairConf
    split_ifs
    exacts [continuousOn_const.add h.continuousOn_offset,
      continuousOn_const.sub h.continuousOn_offset, continuousOn_const]
  have hdc : ∀ a, ContinuousOn (fun s => discRadius i η (ηp s) a) (Icc s₀ s₁) := fun a => by
    unfold discRadius
    split_ifs
    exacts [h.continuousOn_radius, continuousOn_const]
  obtain ⟨e, he⟩ := MonicRoots.exists_equiv_of_disc_on (S := Icc s₀ s₁) isPreconnected_Icc
    (ρ := fun a s => pairConf i (v s) a) (d := fun a s => discRadius i η (ηp s) a)
    h.continuousOn_roots hρ hdc
    (fun s hs a b hab => discRadius_add_lt i (h.norm_offset_le s hs) h.small (h.radius_le s hs)
      (hvp s hs) hab) h.near
  refine ⟨e, fun s hs => ⟨he s hs, fun a b hab hne => ?_⟩⟩
  have hle : ∀ c, discRadius i η (ηp s) c ≤ η := fun c => by
    have := h.radius_le s hs
    unfold discRadius; split_ifs <;> linarith
  have h1 := abs_le.1 ((Complex.abs_im_le_norm _).trans ((he s hs a).trans (hle a)))
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans ((he s hs b).trans (hle b)))
  rw [Complex.sub_im] at h1 h2
  linarith [pairConf_im_add_one_le i (h.norm_offset_le s hs) hab hne, h.small]

/-- The imaginary and real parts of the roots of the pair. -/
theorem pair_parts {i : Fin N} {U : Fin (N + 1) → ℝ → ℂ} {v : ℂ} {η ηp s : ℝ}
    {e : Fin (N + 1) ≃ Fin (N + 1)}
    (he : ∀ a, ‖U (e a) s - pairConf i v a‖ ≤ discRadius i η ηp a) :
    (|(U (e i.castSucc) s).im - (-((i : ℕ) + 1 / 2) + v.im)| ≤ ηp ∧
        |(U (e i.succ) s).im - (-((i : ℕ) + 1 / 2) - v.im)| ≤ ηp) ∧
      |(U (e i.castSucc) s).re - v.re| ≤ ηp ∧ |(U (e i.succ) s).re + v.re| ≤ ηp := by
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have h1 := he i.castSucc
  have h2 := he i.succ
  simp only [discRadius, pairConf, true_or, or_true, if_true, hne, if_false] at h1 h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using (Complex.abs_im_le_norm _).trans h1
  · simpa using (Complex.abs_im_le_norm _).trans h2
  · simpa using (Complex.abs_re_le_norm _).trans h1
  · simpa using (Complex.abs_re_le_norm _).trans h2

/-- **A pair whose offset stays in the upper half-plane keeps its slots.** -/
theorem NearPair.holonomy_one {i : Fin N} {U : Fin (N + 1) → ℝ → ℂ} {s₀ s₁ : ℝ} {v : ℝ → ℂ}
    {η : ℝ} {ηp : ℝ → ℝ} (h : NearPair i U s₀ s₁ v η ηp)
    (him : ∀ s ∈ Icc s₀ s₁, ηp s < (v s).im) (R₀ : ℝ) :
    Holonomy (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁ 1 := by
  obtain ⟨e, he⟩ := h.exists_equiv fun s hs =>
    (him s hs).trans_le (((le_abs_self _).trans (Complex.abs_im_le_norm _)))
  refine Holonomy.of_ne _ h.le
    (fun b => continuousOn_const.add (Complex.continuous_im.comp_continuousOn
      (h.continuousOn_roots b))) fun s hs => ?_
  obtain ⟨hd, hord⟩ := he s hs
  obtain ⟨⟨h1, h2⟩, -⟩ := pair_parts hd
  have hlt : ∀ a b, a < b → (U (e b) s).im < (U (e a) s).im := fun a b hab => by
    by_cases hc : a = i.castSucc ∧ b = i.succ
    · obtain ⟨rfl, rfl⟩ := hc
      linarith [abs_le.1 h1, abs_le.1 h2, him s hs]
    · exact hord a b hab hc
  intro b b' hbb
  obtain ⟨a, rfl⟩ := e.surjective b
  obtain ⟨a', rfl⟩ := e.surjective b'
  rcases lt_or_gt_of_ne (fun he' : a = a' => hbb (congrArg e he')) with hh | hh
  · exact fun he' => (hlt _ _ hh).ne' (add_left_cancel he')
  · exact fun he' => (hlt _ _ hh).ne (add_left_cancel he')

/-- **A pair whose offset stays in the right half-plane and rises from the lower to the upper
half-plane makes a generator.** -/
theorem NearPair.holonomy_σ {i : Fin N} {U : Fin (N + 1) → ℝ → ℂ} {s₀ s₁ : ℝ} {v : ℝ → ℂ}
    {η : ℝ} {ηp : ℝ → ℝ} (h : NearPair i U s₀ s₁ v η ηp)
    (hre : ∀ s ∈ Icc s₀ s₁, ηp s < (v s).re) (h₀ : ηp s₀ < -(v s₀).im) (h₁ : ηp s₁ < (v s₁).im)
    (R₀ : ℝ) :
    Holonomy (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁
      (BraidGroup.σ (n := N + 1) i) := by
  obtain ⟨e, he⟩ := h.exists_equiv fun s hs =>
    (hre s hs).trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  set S : Equiv.Perm (Fin (N + 1)) := slotSwap (N := N + 1) i with hS
  set E : Fin (N + 1) ≃ Fin (N + 1) := e.symm.trans S with hE
  have hSc : S i.castSucc = i.succ := by rw [hS, slotSwap]; exact Equiv.swap_apply_left _ _
  have hSs : S i.succ = i.castSucc := by rw [hS, slotSwap]; exact Equiv.swap_apply_right _ _
  have hSne : ∀ a, a ≠ i.castSucc → a ≠ i.succ → S a = a := fun a h1 h2 => by
    rw [hS, slotSwap]; exact Equiv.swap_apply_of_ne_of_ne h1 h2
  -- the slots on the lower side keep the order outside the pair
  have hkeep : ∀ a b, S a < S b → ¬(S a = i.castSucc ∧ S b = i.succ) →
      a < b ∧ ¬(a = i.castSucc ∧ b = i.succ) := by
    intro a b hab hne
    rcases eq_or_ne a i.castSucc with rfl | ha <;> rcases eq_or_ne b i.castSucc with rfl | hb
    · exact absurd hab (lt_irrefl _)
    · rcases eq_or_ne b i.succ with rfl | hb'
      · rw [hSc, hSs] at hab
        exact absurd hab (Fin.castSucc_lt_succ (i := i)).not_gt
      · rw [hSc, hSne b hb hb'] at hab
        exact ⟨(Fin.castSucc_lt_succ (i := i)).trans hab, fun e => hb' e.2⟩
    · rcases eq_or_ne a i.succ with rfl | ha'
      · exact absurd ⟨hSs, hSc⟩ hne
      · rw [hSc, hSne a ha ha', Fin.lt_def, Fin.val_succ] at hab
        refine ⟨Fin.lt_def.2 ?_, fun e => ha e.1⟩
        have := Fin.val_ne_of_ne ha
        simp only [Fin.val_castSucc] at this ⊢
        omega
    · rcases eq_or_ne a i.succ with rfl | ha' <;> rcases eq_or_ne b i.succ with rfl | hb'
      · exact absurd hab (lt_irrefl _)
      · rw [hSs, hSne b hb hb', Fin.lt_def, Fin.val_castSucc] at hab
        refine ⟨Fin.lt_def.2 ?_, fun e => hb' e.2⟩
        have := Fin.val_ne_of_ne hb'
        simp only [Fin.val_succ] at this ⊢
        omega
      · rw [hSs, hSne a ha ha'] at hab
        exact ⟨hab.trans (Fin.castSucc_lt_succ (i := i)), fun e => ha e.1⟩
      · rw [hSne a ha ha', hSne b hb hb'] at hab
        exact ⟨hab, fun e => ha e.1⟩
  have hout : ∀ s ∈ Icc s₀ s₁, ∀ b b', E b < E b' → ¬(E b = i.castSucc ∧ E b' = i.succ) →
      (U b' s).im < (U b s).im := by
    intro s hs b b' hbb hne
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨a', rfl⟩ := e.surjective b'
    simp only [hE, Equiv.trans_apply, Equiv.symm_apply_apply] at hbb hne
    obtain ⟨h1, h2⟩ := hkeep a a' hbb hne
    exact (he s hs).2 a a' h1 h2
  have hlow : ∀ b, E b = i.castSucc → b = e i.succ := fun b hb => by
    rw [hE, Equiv.trans_apply, ← hSs] at hb
    rw [← S.injective hb, Equiv.apply_symm_apply]
  have hhigh : ∀ b, E b = i.succ → b = e i.castSucc := fun b hb => by
    rw [hE, Equiv.trans_apply, ← hSc] at hb
    rw [← S.injective hb, Equiv.apply_symm_apply]
  have hz : ∀ s ∈ Icc s₀ s₁, (U (e i.succ) s).re < (U (e i.castSucc) s).re := fun s hs => by
    obtain ⟨-, h1, h2⟩ := pair_parts (he s hs).1
    linarith [abs_le.1 h1, abs_le.1 h2, hre s hs]
  have hcross : CrossOn (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) E
      ((i, true) : Fin (N + 1 - 1) × Bool) s₀ s₁ := fun s hs =>
    ⟨fun b b' hbb hne => add_lt_add_right (hout s hs b b' hbb fun h =>
      hne ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩) R₀,
      fun b b' hb hb' => by
        rw [hlow b (Fin.ext hb), hhigh b' (Fin.ext hb')]
        exact hz s hs⟩
  have hstart : ∀ b b', E b < E b' → R₀ + (U b' s₀).im < R₀ + (U b s₀).im := by
    intro b b' hbb
    refine add_lt_add_right ?_ R₀
    by_cases hc : E b = i.castSucc ∧ E b' = i.succ
    · rw [hlow b hc.1, hhigh b' hc.2]
      obtain ⟨⟨h1, h2⟩, -⟩ := pair_parts (he s₀ ⟨le_rfl, h.le⟩).1
      linarith [abs_le.1 h1, abs_le.1 h2]
    · exact hout s₀ ⟨le_rfl, h.le⟩ b b' hbb hc
  have hend : ∀ b b', (E.trans S) b < (E.trans S) b' →
      R₀ + (U b' s₁).im < R₀ + (U b s₁).im := by
    intro b b' hbb
    refine add_lt_add_right ?_ R₀
    have hEE : E.trans S = e.symm := by
      ext c
      simp only [hE, Equiv.trans_apply, hS, slotSwap]
      rw [Equiv.swap_apply_self]
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨a', rfl⟩ := e.surjective b'
    rw [hEE, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hbb
    by_cases hc : a = i.castSucc ∧ a' = i.succ
    · obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨⟨h1, h2⟩, -⟩ := pair_parts (he s₁ ⟨h.le, le_rfl⟩).1
      linarith [abs_le.1 h1, abs_le.1 h2]
    · exact (he s₁ ⟨h.le, le_rfl⟩).2 a a' hbb hc
  have hval := (transport_of_cross (r := fun b => R₀ + (U b s₀).im) (z := fun b => (U b s₀).re)
    (r' := fun b => R₀ + (U b s₁).im) (z' := fun b => (U b s₁).re) (e := E) i hstart hend).1
  have hpiece := Holonomy.piece h.le hcross.patternOn
  have hzs : (U (E.symm i.castSucc) s₀).re < (U (E.symm i.succ) s₀).re := by
    rw [hlow _ (E.apply_symm_apply _), hhigh _ (E.apply_symm_apply _)]
    exact hz s₀ ⟨le_rfl, h.le⟩
  rwa [show transportAt (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁ =
    BraidGroup.σ (n := N + 1) i from hval hzs] at hpiece

/-! ### The pieces of a side -/

/-- The roots follow the coefficients `c`, which follow the model path closely; near the double
roots they follow the affine rule at the complex time `ξ`. -/
structure IsSweep (i : Fin k → Fin N) (T : ℕ → List (Fin (N + 1 - 1) × Bool))
    (U : Fin (N + 1) → ℝ → ℂ) (c : ℝ → Fin (N + 1) → ℂ) (X : ℝ → ℝ) (ξ : ℝ → ℂ) (η ε : ℝ) :
    Prop where
  continuous_roots : ∀ b, Continuous (U b)
  continuous_X : Continuous X
  monotone_X : Monotone X
  continuous_ξ : Continuous ξ
  η_pos : 0 < η
  η_le : η ≤ 1 / 16
  ε_lt : ε < η ^ (N + 1 + 2) * (3 / 4) ^ (N + 1)
  isRoots : ∀ s ∈ Icc 0 Real.pi, MonicRoots.IsRoots (c s) fun b => U b s
  ξ_near : ∀ s ∈ Icc 0 Real.pi, ‖ξ s - X s‖ ≤ 1 / 64
  near : ∀ s ∈ Icc 0 Real.pi,
    (∑ l, ‖c s l - coeffPath i T (X s) l‖) * ((N : ℝ) + 1) ^ (N + 1) < η ^ (N + 1)
  linear : ∀ (j : Fin k), ∀ s ∈ Icc 0 Real.pi, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8 →
    (∑ l, ‖c s l - (coeffs (pairConf (i j) 0) l +
      (ξ s - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)) * slope (i j) l)‖) * ((N : ℝ) + 1) ^ (N + 1) ≤
        ε * ‖ξ s - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)‖

variable {i : Fin k → Fin N} {T : ℕ → List (Fin (N + 1 - 1) × Bool)} {U : Fin (N + 1) → ℝ → ℂ}
  {c : ℝ → Fin (N + 1) → ℂ} {X : ℝ → ℝ} {ξ : ℝ → ℂ} {η ε : ℝ}

/-- Between a double root and the end of its interval the pair keeps its slots. -/
theorem IsSweep.holonomy_flank (h : IsSweep i T U c X ξ η ε) (hη : η < 1 / 6) (R₀ : ℝ)
    (j : Fin k) {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ s₁) (hs₁ : s₁ ≤ Real.pi)
    (hX : ∀ s ∈ Icc s₀ s₁, X s ∈ Icc (2 * (j : ℕ) + 1 : ℝ) (2 * (j : ℕ) + 2) ∧
      1 / 8 ≤ |X s - (2 * (j : ℕ) + 3 / 2)|) :
    Holonomy (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁ 1 := by
  set v := fun s => offset (X s - (2 * (j : ℕ) + 3 / 2))
  have hv : ∀ s, ‖v s‖ ≤ 1 / 2 := fun s => by
    nlinarith [norm_offset_sq_le (X s - (2 * (j : ℕ) + 3 / 2)), norm_nonneg (v s)]
  refine NearPair.holonomy_one (i := i j) (v := v) (η := η) (ηp := fun _ => η)
    ⟨hs, fun b => (h.continuous_roots b).continuousOn,
      (continuous_offset.comp (h.continuous_X.sub continuous_const)).continuousOn,
      continuousOn_const, fun s _ => hv s, h.η_le, fun _ _ => le_rfl, fun s hsI a => ?_⟩
    (fun s hsI => hη.trans_le (offset_im_ge (hX s hsI).2)) R₀
  have hsπ : s ∈ Icc 0 Real.pi := ⟨hs₀.trans hsI.1, hsI.2.trans hs₁⟩
  have hc := h.near s hsπ
  rw [coeffPath_eq_event i T j (hX s hsI).1] at hc
  obtain ⟨b, hb⟩ := exists_norm_sub_le_of_near (h.isRoots s hsπ) (by simp)
    (norm_pairConf_le (i j) (hv s)) h.η_pos.le hc a
  exact ⟨b, hb.trans (by unfold discRadius; split_ifs <;> rfl)⟩

/-- The roots near a double root follow the pair with the offsets `±v`, `v² = I ζ`. -/
theorem IsSweep.nearPair_center (h : IsSweep i T U c X ξ η ε) (j : Fin k) {s₀ s₁ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ s₁) (hs₁ : s₁ ≤ Real.pi)
    (hX : ∀ s ∈ Icc s₀ s₁, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8) {v : ℝ → ℂ}
    (hv : ContinuousOn v (Icc s₀ s₁))
    (hv2 : ∀ s ∈ Icc s₀ s₁, v s * v s = I * (ξ s - ((2 * (j : ℕ) + 3 / 2 : ℝ) : ℂ)))
    (hv0 : ∀ s ∈ Icc s₀ s₁, v s ≠ 0) :
    NearPair (i j) U s₀ s₁ v η fun s => η * ‖v s‖ := by
  have hsπ : ∀ s ∈ Icc s₀ s₁, s ∈ Icc 0 Real.pi := fun s hsI =>
    ⟨hs₀.trans hsI.1, hsI.2.trans hs₁⟩
  set t₀ : ℝ := 2 * (j : ℕ) + 3 / 2
  have hnorm : ∀ s ∈ Icc s₀ s₁, ‖v s‖ ^ 2 = ‖ξ s - t₀‖ := fun s hsI => by
    rw [sq, ← norm_mul, hv2 s hsI, norm_mul, Complex.norm_I, one_mul]
  have hhalf : ∀ s ∈ Icc s₀ s₁, ‖v s‖ ≤ 1 / 2 := fun s hsI => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (ξ s) (X s : ℂ) (t₀ : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    nlinarith [hnorm s hsI, h.ξ_near s (hsπ s hsI), hX s hsI, norm_nonneg (v s)]
  refine ⟨hs, fun b => (h.continuous_roots b).continuousOn, hv, continuousOn_const.mul hv.norm,
    hhalf, h.η_le, fun s hsI => mul_le_of_le_one_right h.η_pos.le (by linarith [hhalf s hsI]),
    fun s hsI a => exists_norm_sub_le_pair (h.isRoots s (hsπ s hsI)) (i j) (hhalf s hsI)
      (hv0 s hsI) h.η_pos h.η_le h.ε_lt (fun a' => ?_) a⟩
  have hb := MonicRoots.norm_eval_sub_eval_le (c s) (coeffs (pairConf (i j) (v s)))
    (show (1 : ℝ) ≤ (N : ℝ) + 1 by simp) (norm_pairConf_le (i j) (hhalf s hsI) a')
  rw [(isRoots_coeffs _).eval_apply a', sub_zero] at hb
  refine hb.trans ?_
  rw [hnorm s hsI]
  simp only [coeffs_pairConf_eq_affine (i j) (hv2 s hsI)]
  exact h.linear j s (hsπ s hsI) (hX s hsI)

/-- The interval of an event, cut at the ends of the linear rule. -/
theorem IsSweep.exists_cuts (h : IsSweep i T U c X ξ η ε) (j : Fin k) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (h₀ : X s₀ = 2 * (j : ℕ) + 1) (h₁ : X s₁ = 2 * (j : ℕ) + 2) :
    ∃ u₀ u₁, s₀ ≤ u₀ ∧ u₀ ≤ u₁ ∧ u₁ ≤ s₁ ∧ X u₀ - (2 * (j : ℕ) + 3 / 2) = -(1 / 8) ∧
      X u₁ - (2 * (j : ℕ) + 3 / 2) = 1 / 8 ∧
      (∀ s ∈ Icc s₀ u₀, X s ∈ Icc (2 * (j : ℕ) + 1 : ℝ) (2 * (j : ℕ) + 2) ∧
        1 / 8 ≤ |X s - (2 * (j : ℕ) + 3 / 2)|) ∧
      (∀ s ∈ Icc u₀ u₁, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8) ∧
      ∀ s ∈ Icc u₁ s₁, X s ∈ Icc (2 * (j : ℕ) + 1 : ℝ) (2 * (j : ℕ) + 2) ∧
        1 / 8 ≤ |X s - (2 * (j : ℕ) + 3 / 2)| := by
  obtain ⟨u₀, hu₀, he₀⟩ := intermediate_value_Icc hs h.continuous_X.continuousOn
    (show (2 * (j : ℕ) + 3 / 2 - 1 / 8 : ℝ) ∈ Icc (X s₀) (X s₁) from ⟨by linarith, by linarith⟩)
  obtain ⟨u₁, hu₁, he₁⟩ := intermediate_value_Icc hu₀.2 h.continuous_X.continuousOn
    (show (2 * (j : ℕ) + 3 / 2 + 1 / 8 : ℝ) ∈ Icc (X u₀) (X s₁) from ⟨by linarith, by linarith⟩)
  have hm := h.monotone_X
  refine ⟨u₀, u₁, hu₀.1, hu₁.1, hu₁.2, by linarith, by linarith, fun s hsI => ?_, fun s hsI => ?_,
    fun s hsI => ?_⟩
  · have a1 := hm hsI.1
    have a2 := hm hsI.2
    exact ⟨⟨by linarith, by linarith⟩, le_abs.2 (Or.inr (by linarith))⟩
  · have a1 := hm hsI.1
    have a2 := hm hsI.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a1 := hm hsI.1
    have a2 := hm hsI.2
    exact ⟨⟨by linarith, by linarith⟩, le_abs.2 (Or.inl (by linarith))⟩

/-- **On the upper side an event changes no slot.** -/
theorem IsSweep.holonomy_event_upper (h : IsSweep i T U c X ξ η ε) (R₀ : ℝ) (j : Fin k)
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ s₁) (hs₁ : s₁ ≤ Real.pi)
    (h₀ : X s₀ = 2 * (j : ℕ) + 1) (h₁ : X s₁ = 2 * (j : ℕ) + 2)
    (him : ∀ s ∈ Icc 0 Real.pi, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8 → 0 < (ξ s).im) :
    Holonomy (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁ 1 := by
  obtain ⟨u₀, u₁, l₀, l₁, l₂, -, -, hL, hC, hR⟩ := h.exists_cuts j hs h₀ h₁
  have hη : η < 1 / 6 := by linarith [h.η_le]
  set t₀ : ℝ := 2 * (j : ℕ) + 3 / 2
  set w : ℝ → ℂ := fun s => -I * (ξ s - t₀) with hw
  have hwre : ∀ s ∈ Icc u₀ u₁, 0 < (w s).re := fun s hsI => by
    have := him s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩ (hC s hsI)
    simp [hw, this]
  have hNP := h.nearPair_center j (v := fun s => I * sqrt (w s)) (by linarith) l₁
    (by linarith) hC ?_ ?_ ?_
  · have hmid := hNP.holonomy_one (fun s hsI => ?_) R₀
    · have := ((h.holonomy_flank hη R₀ j hs₀ l₀ (by linarith) hL).trans hmid).trans
        (h.holonomy_flank hη R₀ j (by linarith) l₂ hs₁ hR)
      simpa using this
    · rw [Complex.I_mul_im, norm_mul, Complex.norm_I, one_mul]
      exact Complex.mul_norm_sqrt_lt_re (hwre s hsI) h.η_pos.le h.η_le
  · refine continuousOn_const.mul fun s hsI => ?_
    exact ((Complex.continuousAt_sqrt (Or.inl (hwre s hsI).le)).comp
      (continuous_const.mul (h.continuous_ξ.sub continuous_const)).continuousAt).continuousWithinAt
  · intro s _
    rw [mul_mul_mul_comm, Complex.I_mul_I, Complex.sqrt_mul_self, hw]
    ring
  · intro s hsI h0
    have h3 := congrArg (fun z => z * z) h0
    simp only [mul_zero] at h3
    rw [mul_mul_mul_comm, Complex.I_mul_I, Complex.sqrt_mul_self] at h3
    have := hwre s hsI
    rw [show w s = 0 by linear_combination -h3] at this
    simp at this

/-- **On the lower side an event is a generator.** -/
theorem IsSweep.holonomy_event_lower (h : IsSweep i T U c X ξ η ε) (R₀ : ℝ) (j : Fin k)
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ s₁) (hs₁ : s₁ ≤ Real.pi)
    (h₀ : X s₀ = 2 * (j : ℕ) + 1) (h₁ : X s₁ = 2 * (j : ℕ) + 2)
    (him : ∀ s ∈ Icc 0 Real.pi, |X s - (2 * (j : ℕ) + 3 / 2)| ≤ 1 / 8 → (ξ s).im < 0) :
    Holonomy (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁
      (BraidGroup.σ (n := N + 1) (i j)) := by
  obtain ⟨u₀, u₁, l₀, l₁, l₂, e₀, e₁, hL, hC, hR⟩ := h.exists_cuts j hs h₀ h₁
  have hη : η < 1 / 6 := by linarith [h.η_le]
  set t₀ : ℝ := 2 * (j : ℕ) + 3 / 2
  set w : ℝ → ℂ := fun s => I * (ξ s - t₀) with hw
  have hwre : ∀ s ∈ Icc u₀ u₁, 0 < (w s).re := fun s hsI => by
    have := him s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩ (hC s hsI)
    simp [hw, this]
  have hNP := h.nearPair_center j (v := fun s => sqrt (w s)) (by linarith) l₁
    (by linarith) hC ?_ (fun s _ => Complex.sqrt_mul_self _) ?_
  · have hnorm : ∀ s ∈ Icc u₀ u₁, 0 < ‖sqrt (w s)‖ := fun s hsI => by
      have h3 := Complex.norm_sqrt_sq (w s)
      nlinarith [Complex.re_le_norm (w s), hwre s hsI, norm_nonneg (sqrt (w s))]
    have hre : ∀ s ∈ Icc u₀ u₁, η * ‖sqrt (w s)‖ < (sqrt (w s)).re := fun s hsI =>
      Complex.mul_norm_sqrt_lt_re (hwre s hsI) h.η_pos.le h.η_le
    have hend : ∀ s ∈ Icc u₀ u₁, |X s - t₀| = 1 / 8 →
        η * ‖sqrt (w s)‖ < |(sqrt (w s)).im| ∧
          0 < (X s - t₀) * (sqrt (w s)).im := fun s hsI habs => by
      have hsπ : s ∈ Icc 0 Real.pi := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      have hd := h.ξ_near s hsπ
      have d1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hd)
      have d2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hd)
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] at d1 d2
      have hwim : (w s).im = (ξ s).re - t₀ := by simp [hw]
      have hwre' : (w s).re = -(ξ s).im := by simp [hw]
      have hprod := Complex.two_mul_re_mul_im_sqrt (w s)
      have him2 := Complex.sqrt_im_sq (w s)
      have hn : ‖sqrt (w s)‖ ≤ 1 / 2 := hNP.norm_offset_le s hsI
      have hre0 := hre s hsI
      have hbig : 3 / 64 ≤ (sqrt (w s)).im ^ 2 := by
        have h6 := Complex.abs_im_le_norm (w s)
        rw [hwim] at h6
        rcases abs_eq (show (0 : ℝ) ≤ 1 / 8 by norm_num) |>.1 habs with hh | hh
        · linarith [le_abs_self ((ξ s).re - t₀)]
        · linarith [neg_le_abs ((ξ s).re - t₀)]
      refine ⟨?_, ?_⟩
      · have h5 : η * ‖sqrt (w s)‖ ≤ 1 / 32 := by nlinarith [h.η_le, h.η_pos, hnorm s hsI]
        nlinarith [sq_abs (sqrt (w s)).im, abs_nonneg (sqrt (w s)).im]
      · have hre1 : 0 < (sqrt (w s)).re :=
          lt_of_le_of_lt (mul_nonneg h.η_pos.le (norm_nonneg _)) hre0
        rw [hwim] at hprod
        rcases abs_eq (show (0 : ℝ) ≤ 1 / 8 by norm_num) |>.1 habs with hh | hh
        · rw [hh]
          have : 0 < (sqrt (w s)).im := by nlinarith
          positivity
        · rw [hh]
          have : (sqrt (w s)).im < 0 := by nlinarith
          nlinarith
    have hmid := hNP.holonomy_σ hre ?_ ?_ R₀
    · have := ((h.holonomy_flank hη R₀ j hs₀ l₀ (by linarith) hL).trans hmid).trans
        (h.holonomy_flank hη R₀ j (by linarith) l₂ hs₁ hR)
      simpa using this
    · obtain ⟨a1, a2⟩ := hend u₀ ⟨le_rfl, l₁⟩ (by rw [e₀]; norm_num)
      rw [e₀] at a2
      rwa [abs_of_neg (by linarith)] at a1
    · obtain ⟨a1, a2⟩ := hend u₁ ⟨l₁, le_rfl⟩ (by rw [e₁]; norm_num)
      rw [e₁] at a2
      rwa [abs_of_pos (by linarith)] at a1
  · exact fun s hsI => ((Complex.continuousAt_sqrt (Or.inl (hwre s hsI).le)).comp
      (continuous_const.mul (h.continuous_ξ.sub continuous_const)).continuousAt).continuousWithinAt
  · intro s hsI h0
    have h3 := congrArg (fun z => z * z) h0
    simp only [mul_zero, Complex.sqrt_mul_self] at h3
    have := hwre s hsI
    rw [h3] at this
    simp at this

/-- The real and the imaginary part of the root of a point of a picture. -/
theorem toRoot_parts (p : ℂ) : (toRoot p).im = -p.re ∧ (toRoot p).re = -p.im := by
  simp [toRoot]

/-- **Over the interval of a word the roots make the braid of the word.** -/
theorem IsSweep.holonomy_word (h : IsSweep i T U c X ξ η ε) (R₀ : ℝ) {j : ℕ} (hj : j ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hηδ : 8 * η ≤ δ)
    (hsep : ∀ t ∈ Icc (2 * j : ℝ) (2 * j + 1), ∀ a b, a ≠ b →
      δ ≤ ‖wordConf (T j) (2 * j) t a - wordConf (T j) (2 * j) t b‖)
    {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ s₁) (hs₁ : s₁ ≤ Real.pi)
    (h₀ : X s₀ = 2 * j) (h₁ : X s₁ = 2 * j + 1) :
    Holonomy (fun b s => R₀ + (U b s).im) (fun b s => (U b s).re) s₀ s₁
      (BraidGroup.mk (N + 1) (FreeGroup.mk (T j))) := by
  set ρ : Fin (N + 1) → ℝ → ℂ := fun a s => wordConf (T j) (2 * j) (X s) a with hρ
  have hmem : ∀ s ∈ Icc s₀ s₁, X s ∈ Icc (2 * j : ℝ) (2 * j + 1) := fun s hsI =>
    ⟨by rw [← h₀]; exact h.monotone_X hsI.1, by rw [← h₁]; exact h.monotone_X hsI.2⟩
  have hρc : ∀ a, Continuous (ρ a) := fun a =>
    continuous_const.mul (Complex.continuous_conj.comp ((contDiff_strand _ a).continuous.comp
      ((h.continuous_X.sub continuous_const).mul continuous_const)))
  obtain ⟨e, he⟩ := MonicRoots.exists_equiv_of_disc_on (S := Icc s₀ s₁) isPreconnected_Icc
    (ρ := ρ) (d := fun _ _ => η) (fun b => (h.continuous_roots b).continuousOn)
    (fun a => (hρc a).continuousOn) (fun _ => continuousOn_const)
    (fun s hsI a b hab => by linarith [hsep _ (hmem s hsI) a b hab, h.η_pos])
    (fun s hsI a => by
      have hsπ : s ∈ Icc 0 Real.pi := ⟨hs₀.trans hsI.1, hsI.2.trans hs₁⟩
      have hc := h.near s hsπ
      rw [coeffPath_eq_word i T hj (hmem s hsI)] at hc
      exact exists_norm_sub_le_of_near (h.isRoots s hsπ) (by simp)
        (norm_wordConf_le _ _ _) h.η_pos.le hc a)
  -- the strands of the word read it
  have hlen : (0 : ℝ) < (T j).length + 1 := by positivity
  have hread : ReadsOn (fun a t => R₀ + (wordConf (T j) (2 * j) t a).im)
      (fun a t => (wordConf (T j) (2 * j) t a).re) (T j) (Equiv.refl _) (2 * j : ℝ)
      (2 * j + 1) := by
    refine readsOn_of_strand R₀ (one_div_pos.2 hlen) _ _ (by linarith) ?_ ?_ ?_
    · rw [one_div_mul_eq_div, add_le_add_iff_left, div_le_one hlen]
      linarith
    all_goals
      intro t _ a
      simp only [wordConf, (toRoot_parts _).1, (toRoot_parts _).2, Equiv.refl_apply,
        div_div_eq_mul_div, div_one]
      try ring
  have hbase : Holonomy (fun a s => R₀ + (ρ a s).im) (fun a s => (ρ a s).re) s₀ s₁
      (BraidGroup.mk (N + 1) (FreeGroup.mk (T j))) :=
    hread.holonomy.comp_monotone h.continuous_X h.monotone_X hs h₀ h₁
  -- at both ends the strands are in slots
  have hends : ∀ s, s = s₀ ∨ s = s₁ → ∀ a b, a ≠ b → 1 ≤ |(ρ a s).im - (ρ b s).im| := by
    intro s hs' a b hab
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (N + 1)), ∀ a, (ρ a s).im = -((π a : ℕ) : ℝ) := by
      rcases hs' with rfl | rfl
      · refine ⟨1, fun a => ?_⟩
        simp only [hρ, wordConf, (toRoot_parts _).1, h₀, sub_self, zero_mul, strand_zero]
        simp
      · refine ⟨strandPerm (T j), fun a => ?_⟩
        simp only [hρ, wordConf, (toRoot_parts _).1, h₁, add_sub_cancel_left, one_mul]
        rw [strand_of_length_le (T j) a (by linarith)]
        simp
    rw [hπ, hπ, neg_sub_neg]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (π.injective.ne hab)) with hh | hh <;> rw [le_abs]
    · exact Or.inl (by rw [le_sub_iff_add_le']; exact_mod_cast hh)
    · exact Or.inr (by rw [neg_sub, le_sub_iff_add_le']; exact_mod_cast hh)
  have hclose := Holonomy.eq_of_close (r' := fun a s => R₀ + (U (e a) s).im)
    (z' := fun a s => (U (e a) s).re) (δ := δ / 2) hs (half_pos hδ)
    (fun a => (continuous_const.add (Complex.continuous_im.comp (hρc a))).continuousOn)
    (fun a => (Complex.continuous_re.comp (hρc a)).continuousOn)
    (fun s hsI a b hab => ?_) (fun a b hab => ?_) (fun a b hab => ?_)
    (fun s hsI a => ?_) (fun s hsI a => ?_) hbase
  · simpa using hclose.relabel e.symm
  · have h1 := (hsep _ (hmem s hsI) a b hab).trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re, Complex.sub_im] at h1
    simp only [hρ, Function.comp_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    linarith [hcon.1, hcon.2]
  · simp only [Function.comp_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    linarith [hends s₀ (Or.inl rfl) a b hab]
  · simp only [Function.comp_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    linarith [hends s₁ (Or.inr rfl) a b hab]
  · simp only [Function.comp_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    have := (Complex.abs_im_le_norm _).trans (he s hsI a)
    rw [Complex.sub_im] at this
    linarith
  · have := (Complex.abs_re_le_norm _).trans (he s hsI a)
    rw [Complex.sub_re] at this
    simp only [Function.comp_apply]
    linarith

/-- **The holonomy of a side.** If over the interval of the word `j` it is `g j` and over that of
the event `j` it is `G j`, then over the whole side it is their product in this order. -/
theorem exists_holonomy_chain {r z : Fin (N + 1) → ℝ → ℝ} {X : ℝ → ℝ} (hX : Continuous X)
    (hπ : 0 ≤ Real.pi) (h₀ : X 0 = 0) (h₁ : X Real.pi = 2 * k + 1) (g G : ℕ → BraidGroup (N + 1))
    (hstart : Holonomy r z 0 0 1)
    (hg : ∀ j ≤ k, ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi → X a = 2 * j → X b = 2 * j + 1 →
      Holonomy r z a b (g j))
    (hG : ∀ j < k, ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi → X a = 2 * j + 1 → X b = 2 * j + 2 →
      Holonomy r z a b (G j)) :
    Holonomy r z 0 Real.pi (((List.range k).map fun j => g j * G j).prod * g k) := by
  have key : ∀ j ≤ k, ∃ s ∈ Icc 0 Real.pi, X s = 2 * j ∧
      Holonomy r z 0 s (((List.range j).map fun j => g j * G j).prod) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, ⟨le_rfl, hπ⟩, by simpa using h₀, by simpa using hstart⟩
    | succ j ih =>
      intro hj
      have hjk : j < k := hj
      have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      obtain ⟨s, hs, hXs, hhol⟩ := ih hjk.le
      obtain ⟨a, ha, hXa⟩ := intermediate_value_Icc hs.2 hX.continuousOn
        (show (2 * j + 1 : ℝ) ∈ Icc (X s) (X Real.pi) from ⟨by linarith, by linarith⟩)
      obtain ⟨b, hb, hXb⟩ := intermediate_value_Icc ha.2 hX.continuousOn
        (show (2 * j + 2 : ℝ) ∈ Icc (X a) (X Real.pi) from ⟨by linarith, by linarith⟩)
      have hb0 : 0 ≤ b := (hs.1.trans ha.1).trans hb.1
      refine ⟨b, ⟨hb0, hb.2⟩, by rw [hXb]; push_cast; ring, ?_⟩
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← mul_assoc]
      exact (hhol.trans (hg j hjk.le s a hs.1 ha.1 ha.2 hXs hXa)).trans
        (hG j hjk a b (hs.1.trans ha.1) hb.1 hb.2 hXa hXb)
  obtain ⟨s, hs, hXs, hhol⟩ := key k le_rfl
  exact hhol.trans (hg k le_rfl s Real.pi hs.1 hs.2 le_rfl hXs h₁)

end Braid.CrossingPath
