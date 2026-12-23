/-
Shears of the plane which move finitely many vertical or horizontal lines.
-/
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shears which move lines

A supported family of the line moves the points of an interval; run at a speed which depends on
the other coordinate it is a supported family of a rectangle of the plane which keeps every line
of the one direction and shifts the lines of the other.  Any increasing finite sequence in an
interval is moved to any other, so the positions of finitely many straight segments of the two
directions are normalised.

## Main results

* `FloerAnalysis.Link.exists_supportedFamily_monotone`: increasing sequences are moved.
* `FloerAnalysis.Link.exists_supportedFamily_fst`: the shear along the first coordinate.
* `FloerAnalysis.Link.exists_supportedFamily_snd`: the shear along the second coordinate.
-/

open Set Function Complex
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Manifold (IsSupportedFamily)

/-- Every stage of a supported family of the line is increasing. -/
theorem strictMono_supportedFamily {O : Set ℝ} {Θ : ℝ → ℝ → ℝ} (h : IsSupportedFamily O Θ)
    (t : ℝ) : StrictMono (Θ t) := by
  obtain ⟨-, -, -, C, hC, -, hid⟩ := id h
  rcases (h.contDiff t).continuous.strictMono_of_inj (h.bijective t).1 with hm | hm
  · exact hm
  obtain ⟨b, hb⟩ := hC.bddAbove
  have h1 : ∀ x, b < x → Θ t x = x := fun x hx => hid t x fun hxC => (hb hxC).not_gt hx
  have h2 := hm (show b + 1 < b + 2 by linarith)
  rw [h1 _ (by linarith), h1 _ (by linarith)] at h2
  linarith

/-- **An increasing sequence of an interval is moved to any other** by a family supported in the
interval. -/
theorem exists_supportedFamily_monotone {n : ℕ} {l r : ℝ} {p q : Fin n → ℝ} (hp : StrictMono p)
    (hq : StrictMono q) (hpI : ∀ i, p i ∈ Ioo l r) (hqI : ∀ i, q i ∈ Ioo l r) :
    ∃ Θ, IsSupportedFamily (Ioo l r) Θ ∧ ∀ i, Θ 1 (p i) = q i := by
  induction n generalizing l r with
  | zero => exact ⟨_, IsSupportedFamily.refl _, fun i => i.elim0⟩
  | succ n ih =>
    -- the greatest is moved up first, then the others are moved below it, then it goes down
    set m := max (p (Fin.last n)) (q (Fin.last n))
    have hm : m ∈ Ioo l r := max_rec' (fun x => x ∈ Ioo l r) (hpI _) (hqI _)
    obtain ⟨lp, hlp, hlp', hlast⟩ : ∃ lp, l ≤ lp ∧ lp < p (Fin.last n) ∧
        ∀ i : Fin n, p i.castSucc ≤ lp := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨l, le_rfl, (hpI _).1, fun i => i.elim0⟩
      · refine ⟨p (Fin.castSucc ⟨n - 1, Nat.sub_lt hn one_pos⟩), (hpI _).1.le,
          hp (Fin.castSucc_lt_last _), fun i => hp.monotone ?_⟩
        have := i.isLt
        exact Fin.mk_le_mk.2 (by simp only; omega)
    obtain ⟨lq, hlq, hlq', hlastq⟩ : ∃ lq, l ≤ lq ∧ lq < q (Fin.last n) ∧
        ∀ i : Fin n, q i.castSucc ≤ lq := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨l, le_rfl, (hqI _).1, fun i => i.elim0⟩
      · refine ⟨q (Fin.castSucc ⟨n - 1, Nat.sub_lt hn one_pos⟩), (hqI _).1.le,
          hq (Fin.castSucc_lt_last _), fun i => hq.monotone ?_⟩
        have := i.isLt
        exact Fin.mk_le_mk.2 (by simp only; omega)
    obtain ⟨A, hA, hA1⟩ := Manifold.exists_isSupportedFamily_apply_eq (U := Ioo lp r) isOpen_Ioo
      isPreconnected_Ioo (x := p (Fin.last n)) (y := m) ⟨hlp', (hpI _).2⟩
      ⟨hlp'.trans_le (le_max_left _ _), hm.2⟩
    obtain ⟨B, hB, hB1⟩ := ih (l := l) (r := m) (hp.comp Fin.strictMono_castSucc)
      (hq.comp Fin.strictMono_castSucc)
      (fun i => ⟨(hpI _).1, (hlast i).trans_lt (hlp'.trans_le (le_max_left _ _))⟩)
      (fun i => ⟨(hqI _).1, (hlastq i).trans_lt (hlq'.trans_le (le_max_right _ _))⟩)
    obtain ⟨C, hC, hC1⟩ := Manifold.exists_isSupportedFamily_apply_eq (U := Ioo lq r) isOpen_Ioo
      isPreconnected_Ioo (x := m) (y := q (Fin.last n)) ⟨hlq'.trans_le (le_max_right _ _), hm.2⟩
      ⟨hlq', (hqI _).2⟩
    refine ⟨fun t x => C t (B t (A t x)),
      (hC.mono (Ioo_subset_Ioo hlq le_rfl)).comp
        ((hB.mono (Ioo_subset_Ioo le_rfl hm.2.le)).comp (hA.mono (Ioo_subset_Ioo hlp le_rfl))),
      fun i => ?_⟩
    show C 1 (B 1 (A 1 (p i))) = q i
    induction i using Fin.lastCases with
    | last =>
      rw [hA1, hB.eq_of_notMem 1 fun h => lt_irrefl _ h.2, hC1]
    | cast i =>
      have e : B 1 (p i.castSucc) = q i.castSucc := hB1 i
      rw [hA.eq_of_notMem 1 fun h => (hlast i).not_gt h.1, e,
        hC.eq_of_notMem 1 fun h => (hlastq i).not_gt h.1]

/-- A smooth function of a real variable which is one on a closed interval and zero off a compact
part of an open one. -/
theorem exists_plateau {c c' d' d : ℝ} (hc : c < c') (hd : d' < d) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ v ∈ Icc c' d', χ v = 1) ∧
      ∃ K, IsCompact K ∧ K ⊆ Ioo c d ∧ ∀ v ∉ K, χ v = 0 := by
  set η := min (c' - c) (d - d') / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min (sub_pos.2 hc) (sub_pos.2 hd))
  have h1 : η < c' - c := by
    have := min_le_left (c' - c) (d - d')
    rw [hη]; linarith
  have h2 : η < d - d' := by
    have := min_le_right (c' - c) (d - d')
    rw [hη]; linarith
  let f : ℝ → ℝ := fun v => Real.smoothTransition ((v - c') / η + 1) *
    Real.smoothTransition ((d' - v) / η + 1)
  refine ⟨f, ?_, fun v hv => ?_, Icc (c' - η) (d' + η), isCompact_Icc,
    Icc_subset_Ioo (by linarith) (by linarith), fun v hv => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · have e1 : 1 ≤ (v - c') / η + 1 := le_add_of_nonneg_left (div_nonneg (sub_nonneg.2 hv.1) hη0.le)
    have e2 : 1 ≤ (d' - v) / η + 1 := le_add_of_nonneg_left (div_nonneg (sub_nonneg.2 hv.2) hη0.le)
    simp only [f, Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2,
      mul_one]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv | hv
    · have e : (v - c') / η + 1 ≤ 0 := by
        rw [← le_sub_iff_add_le, zero_sub, div_le_iff₀ hη0]; linarith
      simp only [f, Real.smoothTransition.zero_of_nonpos e, zero_mul]
    · have e : (d' - v) / η + 1 ≤ 0 := by
        rw [← le_sub_iff_add_le, zero_sub, div_le_iff₀ hη0]; linarith
      simp only [f, Real.smoothTransition.zero_of_nonpos e, mul_zero]

/-- The open rectangle with the given sides. -/
def openRect (l r c d : ℝ) : Set ℂ := re ⁻¹' Ioo l r ∩ im ⁻¹' Ioo c d

/-- **A shear along the first coordinate.**  A supported family of an interval is spread over a
rectangle: it is the family itself on a band of heights and moves points along horizontal lines
only, in their order. -/
theorem exists_supportedFamily_fst {l r c c' d' d : ℝ} {θ : ℝ → ℝ → ℝ}
    (hθ : IsSupportedFamily (Ioo l r) θ) (hc : c < c') (hd : d' < d) :
    ∃ Θ, IsSupportedFamily (openRect l r c d) Θ ∧ (∀ t z, (Θ t z).im = z.im) ∧
      (∀ t v, StrictMono fun u => (Θ t ⟨u, v⟩).re) ∧
      ∀ t u, ∀ v ∈ Icc c' d', Θ t ⟨u, v⟩ = ⟨θ t u, v⟩ := by
  obtain ⟨χ, hχ, hχ1, K', hK', hK'I, hχ0⟩ := exists_plateau hc hd
  obtain ⟨h1, h2, ⟨θ', h3, h4⟩, C, hC, hCI, hid⟩ := id hθ
  let Θ : ℝ → ℂ → ℂ := fun t z => ⟨θ (t * χ z.im) z.re, z.im⟩
  have hsm : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry f) →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => (⟨f (p.1 * χ p.2.im) p.2.re, p.2.im⟩ : ℂ) := fun f hf =>
    equivRealProdCLM.symm.contDiff.comp
      ((hf.comp ((contDiff_fst.mul (hχ.comp (imCLM.contDiff.comp contDiff_snd))).prodMk
        (reCLM.contDiff.comp contDiff_snd))).prodMk (imCLM.contDiff.comp contDiff_snd))
  refine ⟨Θ, ⟨hsm θ h1, fun z => ?_, ⟨fun t z => ⟨θ' (t * χ z.im) z.re, z.im⟩, hsm θ' h3,
      fun t z => ?_⟩, equivRealProdCLM.symm '' (C ×ˢ K'),
      (hC.prod hK').image equivRealProdCLM.symm.continuous, ?_, fun t z hz => ?_⟩,
    fun _ _ => rfl, fun t v => by exact strictMono_supportedFamily hθ (t * χ v), fun t u v hv => ?_⟩
  · exact Complex.ext (by simp [Θ, h2]) rfl
  · exact ⟨Complex.ext (h4 _ _).1 rfl, Complex.ext (h4 _ _).2 rfl⟩
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨by simpa using hCI hu, by simpa using hK'I hv⟩
  · refine Complex.ext ?_ rfl
    show θ (t * χ z.im) z.re = z.re
    by_cases hu : z.re ∈ C
    · have hv : z.im ∉ K' := fun hv => hz ⟨(z.re, z.im), ⟨hu, hv⟩, by
        apply Complex.ext <;> simp⟩
      rw [hχ0 _ hv, mul_zero, h2]
    · exact hid _ _ hu
  · simp [Θ, hχ1 v hv]

/-- **A shear along the second coordinate.** -/
theorem exists_supportedFamily_snd {l l' r' r c d : ℝ} {θ : ℝ → ℝ → ℝ}
    (hθ : IsSupportedFamily (Ioo c d) θ) (hl : l < l') (hr : r' < r) :
    ∃ Θ, IsSupportedFamily (openRect l r c d) Θ ∧ (∀ t z, (Θ t z).re = z.re) ∧
      (∀ t u, StrictMono fun v => (Θ t ⟨u, v⟩).im) ∧
      ∀ t v, ∀ u ∈ Icc l' r', Θ t ⟨u, v⟩ = ⟨u, θ t v⟩ := by
  obtain ⟨Θ, hΘ, h1, h2, h3⟩ := exists_supportedFamily_fst hθ hl hr
  obtain ⟨a, b, ⟨Θ', a', b'⟩, C, hC, hCO, hid⟩ := hΘ
  let σ : ℂ → ℂ := fun z => ⟨z.im, z.re⟩
  have hσσ : ∀ z, σ (σ z) = z := fun z => rfl
  have hσ : ContDiff ℝ ∞ σ :=
    equivRealProdCLM.symm.contDiff.comp (imCLM.contDiff.prodMk reCLM.contDiff)
  refine ⟨fun t z => σ (Θ t (σ z)), ⟨hσ.comp (a.comp (contDiff_fst.prodMk
      (hσ.comp contDiff_snd))), fun z => by simp only [b, hσσ],
      ⟨fun t z => σ (Θ' t (σ z)), hσ.comp (a'.comp (contDiff_fst.prodMk
        (hσ.comp contDiff_snd))), fun t z => by simp only [hσσ, (b' t _).1, (b' t _).2, and_self]⟩,
      σ '' C, hC.image hσ.continuous, ?_, fun t z hz => ?_⟩,
    fun t z => h1 t (σ z), fun t u => h2 t u, fun t v u hu => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hCO hz).2, (hCO hz).1⟩
  · show σ (Θ t (σ z)) = z
    rw [hid t (σ z) fun h => hz ⟨σ z, h, hσσ z⟩, hσσ]
  · show σ (Θ t ⟨v, u⟩) = _
    rw [h3 t v u hu]

end FloerAnalysis.Link

end
