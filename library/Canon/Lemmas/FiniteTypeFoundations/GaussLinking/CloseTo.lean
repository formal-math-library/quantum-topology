import Canon.Lemmas.Analysis.GaussLinking.ArcClosure
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# Arcs closed along other arcs

An arc `γ` is closed by an arc `W`: the closed curve runs along `γ`, moves straight to `W`, runs
back along it and moves straight to the start. Closing by the translate of `γ` gives
`GaussLinking.closeUp`. When the ends of `γ` lie on one horizontal plane, closing by a translate in
the direction of the second coordinate or by a lifted segment above the ends links the same curves,
provided that these do not reach into the part of space swept in between.

## Main results

* `GaussLinking.closeUp_ne_closeUp`: two arcs closed on opposite sides do not meet.
* `GaussLinking.gaussLinking_closeUp_eq_closeTo`: the change of the closing arc.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace GaussLinking

/-- The closed curve of period `1` which runs along `γ`, moves straight to `W`, runs back along
`W` and moves straight to the start of `γ`. -/
def closeTo (W γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  γ (closeParam t) + closeOffset t • (W (closeParam t) - γ (closeParam t))

/-- Closing by a translate is closing up. -/
theorem closeTo_translate (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) :
    closeTo (fun p => γ p + (0, d, 0)) γ = closeUp d γ := by
  funext t
  simp [closeTo, closeUp, mul_comm]

/-- The closed curve has period `1`. -/
theorem closeTo_periodic (W γ : ℝ → ℝ × ℝ × ℝ) : Periodic (closeTo W γ) 1 := by
  intro t
  simp only [closeTo, closeParam_periodic t, closeOffset_periodic t]

/-- The closed curves of a family are as smooth as it. -/
theorem contDiff_closeTo_family {n : ℕ∞} {W γ : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hW : ContDiff ℝ n fun p : ℝ × ℝ => W p.1 p.2) (hγ : ContDiff ℝ n fun p : ℝ × ℝ => γ p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × ℝ => closeTo (W p.1) (γ p.1) p.2 := by
  have hP : ContDiff ℝ n fun p : ℝ × ℝ => (p.1, closeParam p.2) :=
    contDiff_fst.prodMk ((contDiff_closeParam.of_le (by exact_mod_cast le_top)).comp contDiff_snd)
  exact (hγ.comp hP).add
    (((contDiff_closeOffset.of_le (by exact_mod_cast le_top)).comp contDiff_snd).smul
      ((hW.comp hP).sub (hγ.comp hP)))

/-- The closed curve is as smooth as the two arcs. -/
theorem contDiff_closeTo {n : ℕ∞} {W γ : ℝ → ℝ × ℝ × ℝ} (hW : ContDiff ℝ n W)
    (hγ : ContDiff ℝ n γ) : ContDiff ℝ n (closeTo W γ) :=
  have hP : ContDiff ℝ n closeParam := contDiff_closeParam.of_le (by exact_mod_cast le_top)
  (hγ.comp hP).add
    ((contDiff_closeOffset.of_le (by exact_mod_cast le_top)).smul ((hW.comp hP).sub (hγ.comp hP)))

/-- **Closed on opposite sides.** Let two disjoint arcs lie in the slab `|y| < 1` between two
horizontal planes, where the first one has its ends, and on these planes let the first have
`y ≤ 0` and the second `y ≥ 0`. Closed up on their sides they do not meet. -/
theorem closeUp_ne_closeUp {γ δ : ℝ → ℝ × ℝ × ℝ} {h : ℝ}
    (hγy : ∀ p ∈ Icc (0 : ℝ) 1, |(γ p).2.1| < 1) (hδy : ∀ p ∈ Icc (0 : ℝ) 1, |(δ p).2.1| < 1)
    (hγ : ∀ e : ℝ, e = 0 ∨ e = 1 → (γ e).2.2 = 0 ∨ (γ e).2.2 = h)
    (hδ : ∀ e : ℝ, e = 0 ∨ e = 1 → (δ e).2.2 = 0 ∨ (δ e).2.2 = h)
    (hγf : ∀ p ∈ Icc (0 : ℝ) 1, (γ p).2.2 = 0 ∨ (γ p).2.2 = h → (γ p).2.1 ≤ 0)
    (hδf : ∀ p ∈ Icc (0 : ℝ) 1, (δ p).2.2 = 0 ∨ (δ p).2.2 = h → 0 ≤ (δ p).2.1)
    (hne : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, γ p ≠ δ q) (u v : ℝ) :
    closeUp (-3) γ u ≠ closeUp 3 δ v := by
  intro he
  set p := closeParam u
  set q := closeParam v
  have hp := closeParam_mem_Icc u
  have hq := closeParam_mem_Icc v
  have ou := closeOffset_mem_Icc u
  have ov := closeOffset_mem_Icc v
  have yp := abs_lt.1 (hγy p hp)
  have yq := abs_lt.1 (hδy q hq)
  have e1 : (γ p).1 = (δ q).1 := by simpa [closeUp_fst] using congrArg Prod.fst he
  have e2 : (γ p).2.1 - 3 * closeOffset u = (δ q).2.1 + 3 * closeOffset v := by
    have := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) he
    simp only [closeUp_snd_fst] at this
    linarith
  have e3 : (γ p).2.2 = (δ q).2.2 := by
    simpa [closeUp_snd_snd] using congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) he
  have hflat : (γ p).2.2 = 0 ∨ (γ p).2.2 = h → closeOffset u = 0 ∧ closeOffset v = 0 := fun hf => by
    have h1 := hγf p hp hf
    have h2 := hδf q hq (e3 ▸ hf)
    exact ⟨by linarith [ou.1, ov.1], by linarith [ou.1, ov.1]⟩
  have hu0 : closeOffset u = 0 := by
    rcases closeOffset_or_closeParam u with h0 | h1 | h0' | h1'
    · exact h0
    · rw [h1] at e2; linarith [ov.1]
    · exact (hflat (hγ p (Or.inl h0'))).1
    · exact (hflat (hγ p (Or.inr h1'))).1
  have hv0 : closeOffset v = 0 := by
    rcases closeOffset_or_closeParam v with h0 | h1 | h0' | h1'
    · exact h0
    · rw [h1] at e2; linarith [ou.1]
    · exact (hflat (e3 ▸ hδ q (Or.inl h0'))).2
    · exact (hflat (e3 ▸ hδ q (Or.inr h1'))).2
  refine hne p hp q hq (Prod.ext e1 (Prod.ext ?_ e3))
  rw [hu0, hv0] at e2
  linarith

/-- **Change of the closing arc.** Let the ends of the arc `γ` lie at the height `z₀`, on the side
`σ y ≥ 0`. A closed curve `c` with `σ y < 1`, which on the side `σ y > 0` is off that height and
stays on the other side of it from the height `z₀ + l`, and which misses both `γ` and the closing
of `γ` by the segment lifted by `l`, links the two closings of `γ` alike. -/
theorem gaussLinking_closeUp_eq_closeTo {γ c : ℝ → ℝ × ℝ × ℝ} {σ z₀ l : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hγ : ContDiff ℝ 2 γ) (hc : ContDiff ℝ 2 c) (hper : Periodic c 1)
    (hγy : ∀ p ∈ Icc (0 : ℝ) 1, |(γ p).2.1| < 2)
    (hy : ∀ e : ℝ, e = 0 ∨ e = 1 → 0 ≤ σ * (γ e).2.1)
    (hz : ∀ e : ℝ, e = 0 ∨ e = 1 → (γ e).2.2 = z₀)
    (hcy : ∀ s, σ * (c s).2.1 < 1)
    (hside : ∀ s, 0 < σ * (c s).2.1 → l * ((c s).2.2 - z₀) ≤ 0 ∧ (c s).2.2 ≠ z₀)
    (hne : ∀ p ∈ Icc (0 : ℝ) 1, ∀ s, γ p ≠ c s)
    (hfin : ∀ s t, closeTo (fun p => (1 - p) • γ 0 + p • γ 1 + (0, 0, l)) γ t ≠ c s) :
    gaussLinking 1 (closeUp (3 * σ) γ) c =
      gaussLinking 1 (closeTo (fun p => (1 - p) • γ 0 + p • γ 1 + (0, 0, l)) γ) c := by
  set W₀ : ℝ → ℝ × ℝ × ℝ := fun p => γ p + (0, 3 * σ, 0) with hW₀
  set W₁ : ℝ → ℝ × ℝ × ℝ := fun p => (1 - p) • γ 0 + p • γ 1 + (0, 3 * σ, 0) with hW₁
  set W₂ : ℝ → ℝ × ℝ × ℝ := fun p => (1 - p) • γ 0 + p • γ 1 + (0, 0, l) with hW₂
  have hseg : ContDiff ℝ 2 fun p : ℝ => (1 - p) • γ 0 + p • γ 1 := by fun_prop
  have step : ∀ W W' : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 2 W → ContDiff ℝ 2 W' →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, closeOffset t ∈ Ioc (0 : ℝ) 1 →
        (closeOffset t = 1 ∨ closeParam t = 0 ∨ closeParam t = 1) →
          ∀ s, closeTo (fun x => (1 - u) • W x + u • W' x) γ t ≠ c s) →
      gaussLinking 1 (closeTo W γ) c = gaussLinking 1 (closeTo W' γ) c := by
    intro W W' hW hW' hav
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => closeTo (fun x => (1 - p.1) • W x + p.1 • W' x) γ p.2 :=
      contDiff_closeTo_family (n := 2) (W := fun u x => (1 - u) • W x + u • W' x) (γ := fun _ => γ)
        (((contDiff_const.sub contDiff_fst).smul (hW.comp contDiff_snd)).add
          (contDiff_fst.smul (hW'.comp contDiff_snd))) (hγ.comp contDiff_snd)
    have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
      (c₁ := fun u => closeTo (fun x => (1 - u) • W x + u • W' x) γ) (c₂ := fun _ => c) h1
      (hc.comp contDiff_snd) (fun u s => closeTo_periodic _ _ s) (fun _ t => hper t) (u := 0)
      (u' := 1) fun u hu s t => by
        rw [uIcc_of_le zero_le_one] at hu
        rcases eq_or_ne (closeOffset s) 0 with h | h
        · simpa [closeTo, h] using hne _ (closeParam_mem_Icc s) t
        · exact hav u hu s ⟨(closeOffset_mem_Icc s).1.lt_of_ne' h, (closeOffset_mem_Icc s).2⟩
            ((closeOffset_or_closeParam s).resolve_left h) t
    simpa using key
  have hyp : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ σ * ((1 - p) * (γ 0).2.1 + p * (γ 1).2.1) := fun p hp => by
    nlinarith [hy 0 (Or.inl rfl), hy 1 (Or.inr rfl), hp.1, hp.2]
  have hlz : ∀ p ∈ Icc (0 : ℝ) 1, (1 - p) * (γ 0).2.2 + p * (γ 1).2.2 = z₀ := fun p _ => by
    rw [hz 0 (Or.inl rfl), hz 1 (Or.inr rfl)]
    ring
  rw [← closeTo_translate]
  refine (step W₀ W₁ (hγ.add contDiff_const) (hseg.add contDiff_const) ?_).trans
    (step W₁ W₂ (hseg.add contDiff_const) (hseg.add contDiff_const) ?_)
  · intro u hu t ho hpo s he
    rw [closeTo] at he
    have hp := closeParam_mem_Icc t
    generalize closeParam t = p at he hp hpo
    generalize closeOffset t = o at he ho hpo
    have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) he
    have e3 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) he
    simp only [hW₀, hW₁, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, add_zero] at e2 e3
    rcases hpo with rfl | hend
    · have h1 := abs_lt.1 (hγy p hp)
      have h2 := hcy s
      have h3 := mul_nonneg hu.1 (hyp p hp)
      have hcy' : σ * (c s).2.1 = (1 - u) * (σ * (γ p).2.1) +
          u * (σ * ((1 - p) * (γ 0).2.1 + p * (γ 1).2.1)) + 3 * (σ * σ) := by
        linear_combination -σ * e2
      have h4 : -2 ≤ σ * (γ p).2.1 ∧ σ * σ = 1 := by
        rcases hσ with rfl | rfl <;> constructor <;> linarith
      rw [h4.2] at hcy'
      nlinarith [mul_le_mul_of_nonneg_left h4.1 (sub_nonneg.2 hu.2), hu.1]
    · have hp2 : (1 - p) * (γ 0).2.1 + p * (γ 1).2.1 = (γ p).2.1 := by
        rcases hend with rfl | rfl <;> simp
      have hp3 : (1 - p) * (γ 0).2.2 + p * (γ 1).2.2 = (γ p).2.2 := by
        rcases hend with rfl | rfl <;> simp
      rw [hp2] at e2
      rw [hp3] at e3
      have hcy' : (c s).2.1 = (γ p).2.1 + 3 * o * σ := by linear_combination -e2
      have hpos : 0 < σ * (c s).2.1 := by
        rw [hcy']
        rcases hσ with rfl | rfl <;> nlinarith [hy p hend, ho.1]
      refine (hside s hpos).2 ?_
      rw [← hz p hend]
      linear_combination -e3
  · intro u hu t ho hpo s he
    rcases eq_or_ne u 1 with rfl | hu1
    · exact hfin s t (by simpa [closeTo] using he)
    rw [closeTo] at he
    have hp := closeParam_mem_Icc t
    generalize closeParam t = p at he hp hpo
    generalize closeOffset t = o at he ho hpo
    have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) he
    have e3 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) he
    simp only [hW₁, hW₂, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, add_zero] at e2 e3
    have hu2 : u < 1 := lt_of_le_of_ne hu.2 hu1
    obtain ⟨hcy', hzc⟩ : (c s).2.1 = (1 - p) * (γ 0).2.1 + p * (γ 1).2.1 + o * (1 - u) * (3 * σ) ∧
        (c s).2.2 = z₀ + o * u * l := by
      rw [hlz p hp] at e3
      rcases hpo with rfl | hend
      · exact ⟨by linear_combination -e2, by linear_combination -e3⟩
      · have hp2 : (1 - p) * (γ 0).2.1 + p * (γ 1).2.1 = (γ p).2.1 := by
          rcases hend with rfl | rfl <;> simp
        rw [hz p hend] at e3
        rw [hp2] at e2 ⊢
        exact ⟨by linear_combination -e2, by linear_combination -e3⟩
    have hpos : 0 < σ * (c s).2.1 := by
      rw [hcy']
      rcases hσ with rfl | rfl <;> nlinarith [hyp p hp, mul_pos ho.1 (sub_pos.2 hu2)]
    obtain ⟨h1, h2⟩ := hside s hpos
    refine h2 ?_
    have : o * u * (l * l) ≤ 0 := by rw [hzc] at h1; nlinarith
    have hl : o * u * l = 0 := by
      rcases eq_or_ne l 0 with rfl | hl
      · ring
      · have : 0 < l * l := mul_self_pos.2 hl
        have : o * u ≤ 0 := by nlinarith
        have : o * u = 0 := le_antisymm this (mul_nonneg ho.1.le hu.1)
        rw [this, zero_mul]
    rw [hzc, hl, add_zero]

end GaussLinking
