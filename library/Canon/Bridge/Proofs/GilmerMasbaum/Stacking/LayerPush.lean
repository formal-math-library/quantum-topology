/-
Pushing the upper sheet of a layered link along the first axis.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.Layered
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing the upper sheet

An increasing change of the places, applied to the upper sheet of a layered link by a share
depending on the level that vanishes where the sheets are no longer at their full heights, is an
isotopy.  A share is chosen that is straight near one level, where one moved leg crosses a given
line once.

## Main definitions

* `Canon.BHMVPlanar.IsShuffle`: a permutation increasing on both blocks;
* `Canon.BHMVPlanar.shiftMap`: the places changed by a share of an increasing change.

## Main results

* `Canon.BHMVPlanar.exists_share`, `Canon.BHMVPlanar.IsUpright.exists_pushed`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space)

/-- A permutation of two blocks that keeps the order within each. -/
def IsShuffle {n n' : ℕ} (e : Equiv.Perm (Fin (n + n'))) : Prop :=
  StrictMono (fun i => e (Fin.castAdd n' i)) ∧ StrictMono fun i => e (Fin.natAdd n i)

/-- Exchanging a neighbouring pair of places from different blocks keeps a shuffle one. -/
lemma IsShuffle.swap {n n' : ℕ} {e : Equiv.Perm (Fin (n + n'))} (he : IsShuffle e)
    {k k' : Fin (n + n')} (hk : (k' : ℕ) = k + 1) {i : Fin n'} {j : Fin n}
    (hi : e (Fin.natAdd n i) = k) (hj : e (Fin.castAdd n' j) = k') :
    IsShuffle (Equiv.swap k k' * e) := by
  have hne : ∀ (i₀ : Fin n) (j₀ : Fin n'), Fin.castAdd n' i₀ ≠ Fin.natAdd n j₀ := fun i₀ j₀ h => by
    have := congrArg Fin.val h
    simp at this
    omega
  constructor <;> intro a c hac <;> simp only [Equiv.Perm.mul_apply]
  · have h := he.1 hac
    simp only [Fin.lt_def] at h ⊢
    have ha : e (Fin.castAdd n' a) ≠ k := fun h' => hne _ _ (e.injective (h'.trans hi.symm))
    have hc : e (Fin.castAdd n' c) ≠ k := fun h' => hne _ _ (e.injective (h'.trans hi.symm))
    have := Fin.val_ne_of_ne ha
    have := Fin.val_ne_of_ne hc
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def, if_neg ha, if_neg hc]
    split_ifs with e₁ e₂ e₂ <;> (try simp only [Fin.ext_iff] at *) <;> omega
  · have h := he.2 hac
    simp only [Fin.lt_def] at h ⊢
    have ha : e (Fin.natAdd n a) ≠ k' := fun h' => hne _ _ (e.injective (hj.trans h'.symm))
    have hc : e (Fin.natAdd n c) ≠ k' := fun h' => hne _ _ (e.injective (hj.trans h'.symm))
    have := Fin.val_ne_of_ne ha
    have := Fin.val_ne_of_ne hc
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def, if_neg ha, if_neg hc]
    split_ifs with e₁ e₂ e₂ <;> (try simp only [Fin.ext_iff] at *) <;> omega

/-- A share from one to zero over a short range of levels, straight near one level, where it takes
a given value. -/
theorem exists_share {A B v : ℝ} (hAB : A < B) (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ (y₀ r s : ℝ) (ρ : ℝ → ℝ), 0 < r ∧ 0 < s ∧ A < y₀ - 4 * r ∧ y₀ + 4 * r < B ∧
      ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ y₀ - 2 * r, ρ t = 1) ∧
      (∀ t, y₀ + 2 * r ≤ t → ρ t = 0) ∧ (∀ t, |t - y₀| ≤ r → ρ t = v - s * (t - y₀)) ∧
      (∀ t < y₀, v < ρ t) ∧ ∀ t, y₀ < t → ρ t < v := by
  set y₀ := (A + B) / 2 with hy₀
  set r := (B - A) / 10 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  set s := min v (1 - v) / (3 * r) with hs_def
  have hm : 0 < min v (1 - v) := lt_min hv.1 (sub_pos.2 hv.2)
  have hs : 0 < s := div_pos hm (by linarith)
  have hs3 : s * (3 * r) = min v (1 - v) := div_mul_cancel₀ _ (by linarith : (3 * r) ≠ 0)
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((4 * r ^ 2 - (t - y₀) ^ 2) / (3 * r ^ 2))
    with hχ_def
  set τ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - y₀ + r) / (2 * r)) with hτ_def
  have hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχ₁ : ∀ t, |t - y₀| ≤ r → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (t - y₀), abs_nonneg (t - y₀)])
  have hχ₀ : ∀ t, 2 * r ≤ |t - y₀| → χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [div_nonpos_iff]
    exact .inr ⟨by nlinarith [sq_abs (t - y₀), abs_nonneg (t - y₀)], by positivity⟩)
  have hτ₁ : ∀ t ≤ y₀ - r, τ t = 1 := fun t ht => by
    simp only [hτ_def]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_iff.2 (.inr ⟨by linarith, by linarith⟩)), sub_zero]
  have hτ₀ : ∀ t, y₀ + r ≤ t → τ t = 0 := fun t ht => by
    simp only [hτ_def]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
      sub_self]
  refine ⟨y₀, r, s, fun t => χ t * (v - s * (t - y₀)) + (1 - χ t) * τ t, hr, hs,
    by rw [hy₀, hr_def]; linarith, by rw [hy₀, hr_def]; linarith, ?_, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
    have ht : ContDiff ℝ ∞ τ := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact (hc.mul (by fun_prop)).add ((contDiff_const.sub hc).mul ht)
  · rcases le_or_gt (2 * r) |t - y₀| with h | h
    · simp [hχ₀ t h, hτ t]
    · have h' : |s * (t - y₀)| ≤ min v (1 - v) := by
        rw [abs_mul, abs_of_pos hs, ← hs3]
        exact mul_le_mul_of_nonneg_left (by linarith) hs.le
      obtain ⟨a, c⟩ := abs_le.1 h'
      simpa using convex_Icc (0 : ℝ) 1 (show v - s * (t - y₀) ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [min_le_left v (1 - v)], by linarith [min_le_right v (1 - v)]⟩) (hτ t)
        (hχ t).1 (sub_nonneg.2 (hχ t).2) (by ring)
  · simp only
    rw [hχ₀ t (le_abs.2 (.inr (by linarith))), hτ₁ t (by linarith)]; ring
  · simp only
    rw [hχ₀ t (le_abs.2 (.inl (by linarith))), hτ₀ t (by linarith)]; ring
  · simp only
    rw [hχ₁ t ht]; ring
  · show v < χ t * (v - s * (t - y₀)) + (1 - χ t) * τ t
    have h₁ : 0 < -(s * (t - y₀)) := neg_pos.2 (mul_neg_of_pos_of_neg hs (by linarith))
    rcases le_or_gt t (y₀ - r) with h | h
    · rw [hτ₁ t h]
      rcases (hχ t).1.eq_or_lt with hc | hc
      · rw [← hc]; linarith [hv.2]
      · nlinarith [mul_pos hc h₁, (hχ t).2, hv.2]
    · rw [hχ₁ t (abs_le.2 ⟨by linarith, by linarith⟩)]
      linarith
  · show χ t * (v - s * (t - y₀)) + (1 - χ t) * τ t < v
    have h₁ : 0 < s * (t - y₀) := mul_pos hs (by linarith)
    rcases le_or_gt (y₀ + r) t with h | h
    · rw [hτ₀ t h]
      rcases (hχ t).1.eq_or_lt with hc | hc
      · rw [← hc]; linarith [hv.1]
      · nlinarith [mul_pos hc h₁, (hχ t).2, hv.1]
    · rw [hχ₁ t (abs_le.2 ⟨by linarith, by linarith⟩)]
      linarith

/-- The places changed by a share depending on the level of an increasing change. -/
def shiftMap (ρ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + ρ p.2 * (η p.1 - p.1), p.2)

variable {g : ℕ} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {μ : ℝ → ℝ}
  {U₁ U₂ M : Set (ℝ × ℝ)}

/-- **The push.** The upper sheet of an upright link may be shifted where both sheets keep their
full heights, as long as the shifted places stay in the handlebody below its holes. -/
theorem IsUpright.exists_pushed
    (hL : IsUpright L (lifted (sheetHeight 1 μ) U₁ ∪ lifted (sheetHeight (-1) μ) U₂ ∪
      lifted (fun _ => 1 / 2) M))
    {ρ η : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ t, ρ t ∈ Icc (0 : ℝ) 1)
    (hη : ContDiff ℝ ∞ η) (hη' : ∀ t, 0 < deriv η t) (hμ : ∀ t, ρ t ≠ 0 → μ t = 1)
    (hlow : ∀ t, ρ t ≠ 0 → t < -1) (hM : ∀ p ∈ M, ρ p.2 = 0)
    (hU : ∀ p ∈ U₁, ρ p.2 ≠ 0 →
      -(3 / 2) ≤ p.2 ∧ p.1 ∈ Ioo (0 : ℝ) (3 * g + 6 / 5) ∧ η p.1 ∈ Ioo (0 : ℝ) (3 * g + 6 / 5)) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      IsUpright L' (lifted (sheetHeight 1 μ) (shiftMap ρ η '' U₁) ∪
        lifted (sheetHeight (-1) μ) U₂ ∪ lifted (fun _ => 1 / 2) M) := by
  set σ : ℝ → ℝ := fun z => Real.smoothTransition (8 * (z - 1 / 2) + 1 / 2) with hσ_def
  have hσ : ∀ z, σ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ₁ : σ (9 / 16) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hσ₀ : σ (7 / 16) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  set F : ℝ → Space → Space := fun s q =>
    !₂[q 0 + s * ρ (q 1) * σ (q 2) * (η (q 0) - q 0), q 1, q 2] with hF_def
  have hFc : ContDiff ℝ ∞ fun p : ℝ × Space => F p.1 p.2 := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × Space => p.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(hc 0).add (((contDiff_fst.mul (hρ.comp (hc 1))).mul (hσc.comp (hc 2))).mul
      ((hη.comp (hc 0)).sub (hc 0))), hc 1, hc 2]
  -- the points of the link where the share is not zero
  have hkey : ∀ q ∈ lifted (sheetHeight 1 μ) U₁ ∪ lifted (sheetHeight (-1) μ) U₂ ∪
      lifted (fun _ => 1 / 2) M, ρ (q 1) ≠ 0 →
      ((q 0, q 1) ∈ U₁ ∧ q 2 = 9 / 16) ∨ q 2 = 7 / 16 := by
    rintro q ((hq | hq) | hq) hne <;> obtain ⟨hq, hq2⟩ := mem_lifted.1 hq
    · exact .inl ⟨hq, hq2.trans (sheetHeight_one_of_eq_one (hμ _ hne))⟩
    · exact .inr (hq2.trans (sheetHeight_neg_one_of_eq_one (hμ _ hne)))
    · exact absurd (hM _ hq) hne
  obtain ⟨L', hiso, hL'⟩ : ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      L.IsIsotopic L' ∧ IsUpright L' (F 1 '' (lifted (sheetHeight 1 μ) U₁ ∪
        lifted (sheetHeight (-1) μ) U₂ ∪ lifted (fun _ => 1 / 2) M)) := by
    refine hL.exists_moved hFc (fun q _ => ?_) (fun s hs p _ q _ e => ?_) (fun s hs q hq => ?_) ?_
    · ext i
      fin_cases i <;> simp [F]
    · have e0 := congrArg (fun v : Space => v 0) e
      have e1 := congrArg (fun v : Space => v 1) e
      have e2 := congrArg (fun v : Space => v 2) e
      simp [F] at e0 e1 e2
      rw [e1, e2] at e0
      set c := s * ρ (q 1) * σ (q 2)
      have hc : c ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (mul_nonneg hs.1 (hρ' _).1) (hσ _).1,
        mul_le_one₀ (mul_le_one₀ hs.2 (hρ' _).1 (hρ' _).2) (hσ _).1 (hσ _).2⟩
      have hm : StrictMono fun x => x + c * (η x - x) := fun x x' hx => by
        have := strictMono_of_deriv_pos hη' hx
        rcases hc.2.eq_or_lt with h | h
        · simp only [h]; linarith
        · nlinarith [mul_le_mul_of_nonneg_left this.le hc.1]
      ext i
      fin_cases i
      exacts [hm.injective e0, e1, e2]
    · obtain ⟨h₁, h₂⟩ := mem_union_singleton.1 (hL.subset_handlebody hq)
      by_cases hne : ρ (q 1) = 0
      · rw [show F s q = q by ext i; fin_cases i <;> simp [F, hne]]
        exact hL.subset_handlebody hq
      rcases hkey q hq hne with ⟨hp, -⟩ | hp
      · obtain ⟨hy, hx, hx'⟩ := hU _ hp hne
        have hy' := hlow _ hne
        refine mem_union_singleton.2 ⟨mem_planarRegion_of_clear ?_ ?_ (.inr ?_), by simpa [F] using h₂⟩
        · have hc : s * ρ (q 1) * σ (q 2) ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg (mul_nonneg hs.1 (hρ' _).1) (hσ _).1,
              mul_le_one₀ (mul_le_one₀ hs.2 (hρ' _).1 (hρ' _).2) (hσ _).1 (hσ _).2⟩
          simpa [F] using (convex_Ioo (0 : ℝ) (3 * g + 6 / 5)).add_smul_sub_mem hx hx' hc
        · simp only [hF_def]
          exact abs_le.2 ⟨by simpa using hy, by simp; linarith⟩
        · exact lt_abs.2 (.inr (by simp [F]; linarith))
      · rw [show F s q = q by ext i; fin_cases i <;> simp [F, hp, hσ₀]]
        exact hL.subset_handlebody hq
    · intro s hs q hq v h0 h1
      have hd : HasFDerivAt (F s) (fderiv ℝ (F s) q) q :=
        ((hFc.comp (contDiff_prodMk_right s)).differentiable (by simp) q).hasFDerivAt
      have hp : ∀ i : Fin 3, HasFDerivAt (fun w : Space => w i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) q := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have e1 : v 1 = 0 := (DFunLike.congr_fun
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp q hd).unique
          ((hp 1).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [F]))) v).symm.trans
        h1
      refine ⟨?_, e1⟩
      have hρd : HasFDerivAt (fun w : Space => ρ (w 1))
          (deriv ρ (q 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) q :=
        (hρ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q (hp 1)
      have hσd : HasFDerivAt (fun w : Space => σ (w 2))
          (deriv σ (q 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) q :=
        (hσc.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q (hp 2)
      have hηd : HasFDerivAt (fun w : Space => η (w 0))
          (deriv η (q 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) q :=
        (hη.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q (hp 0)
      have h : HasFDerivAt (fun w : Space => w 0 + s * ρ (w 1) * σ (w 2) * (η (w 0) - w 0)) _ q :=
        (hp 0).add (((hρd.const_mul s).mul hσd).mul (hηd.sub (hp 0)))
      have e0 := (DFunLike.congr_fun
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp q hd).unique
          (h.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [F]))) v).symm.trans h0
      simp [e1] at e0
      have hz : ρ (q 1) = 0 ∨ deriv σ (q 2) = 0 := by
        by_cases hne : ρ (q 1) = 0
        · exact .inl hne
        right
        rcases hkey q hq hne with ⟨-, h2⟩ | h2 <;> rw [h2]
        · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => ?_)
          rw [hσ₁]; exact (hσ x).2
        · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
          rw [hσ₀]; exact (hσ x).1
      have hpos : 0 < 1 + s * ρ (q 1) * σ (q 2) * (deriv η (q 0) - 1) := by
        have hc : s * ρ (q 1) * σ (q 2) ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ hs.2 (hρ' _).1 (hρ' _).2) (hσ _).1 (hσ _).2
        have hc₀ : 0 ≤ s * ρ (q 1) * σ (q 2) :=
          mul_nonneg (mul_nonneg hs.1 (hρ' _).1) (hσ _).1
        rcases hc₀.eq_or_lt with hc' | hc'
        · rw [← hc']; norm_num
        · nlinarith [mul_pos hc' (hη' (q 0))]
      refine (mul_eq_zero.1 (show (1 + s * ρ (q 1) * σ (q 2) * (deriv η (q 0) - 1)) * v 0 = 0
        from ?_)).resolve_left hpos.ne'
      rcases hz with hz | hz <;> simp only [hz] at e0 ⊢ <;> ring_nf at e0 ⊢ <;> linarith
  refine ⟨L', hiso, hL'.trans (congrArg _ ?_)⟩
  have himg : ∀ (h : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (Ψ : ℝ × ℝ → ℝ × ℝ),
      (∀ p ∈ U, Ψ p = (p.1 + ρ p.2 * σ (h p) * (η p.1 - p.1), p.2) ∧ h (Ψ p) = h p) →
      F 1 '' lifted h U = lifted h (Ψ '' U) := fun h U Ψ hΨ => by
    rw [lifted, lifted, image_image, image_image]
    refine image_congr fun p hp => ?_
    obtain ⟨e, e'⟩ := hΨ p hp
    rw [e'] ; rw [e]
    simp [F]
  have e₁ := himg (sheetHeight 1 μ) U₁ (shiftMap ρ η) fun p _ => ⟨by
    rcases eq_or_ne (ρ p.2) 0 with h | h
    · simp [shiftMap, h]
    · rw [sheetHeight_one_of_eq_one (hμ _ h), hσ₁, mul_one, shiftMap], rfl⟩
  have e₂ := himg (sheetHeight (-1) μ) U₂ id fun p _ => ⟨by
    rcases eq_or_ne (ρ p.2) 0 with h | h
    · simp [h]
    · rw [sheetHeight_neg_one_of_eq_one (hμ _ h), hσ₀]; simp, rfl⟩
  have e₃ := himg (fun _ => 1 / 2) M id fun p hp => ⟨by simp [hM p hp], rfl⟩
  rw [image_union, image_union, e₁, e₂, e₃, image_id, image_id]

end Canon.BHMVPlanar

end
