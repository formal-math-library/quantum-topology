/-
The loop over a band is a commutator of the meridian of the core and a pushed-off core.
-/
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.FundamentalGroup.ConjLoop

/-!
# Loops over a band

In `ℝ × ℂ`, periodic of period one in the first variable, remove the core `w = 0` and the half
strips of width `e` over it at the positions `c + ℤ`, vertical in the imaginary direction.  The
loop that goes round a strip at a height `h` is the commutator of a circle round the core and a
period below the core, both carried to it by whiskers: both factors are lines of a punctured
torus, the product of the line and a circle round the core, and the loop goes round the puncture.

## Main results

* `DiscEmbedding.exists_whisker_band`: the loop over the band is the commutator.
-/

open Set Metric Function Complex
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath fundamentalGroupMulEquivOfPath_trans
  fundamentalGroupMulEquivOfPath_congr fundamentalGroupMulEquivOfPath_refl)
open scoped unitInterval commutatorElement

noncomputable section

namespace DiscEmbedding

/-- The core with the half strips of width `e` over it at the positions `c + ℤ`. -/
def bandSet (c e : ℝ) : Set (ℝ × ℂ) :=
  {p | p.2.re = 0 ∧ (p.2.im = 0 ∨ (0 ≤ p.2.im ∧ ∃ n : ℤ, |p.1 - c - n| ≤ e / 2))}

variable {X : Type*} [TopologicalSpace X] {f : ℝ × ℂ → X} {c e : ℝ}

/-- Shifting by a period keeps the removed set. -/
theorem mem_bandSet_add_iff {p : ℝ × ℂ} (n : ℤ) :
    (p.1 + n, p.2) ∈ bandSet c e ↔ p ∈ bandSet c e := by
  refine and_congr_right fun _ => or_congr_right (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - n, by push_cast; convert hk using 2; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + n, by push_cast; convert hk using 2; ring⟩

omit [TopologicalSpace X] in
/-- A function of period one off the removed set has every integer as a period there. -/
theorem apply_add_int (hper : ∀ p ∉ bandSet c e, f (p.1 + 1, p.2) = f p) {p : ℝ × ℂ}
    (hp : p ∉ bandSet c e) (n : ℤ) : f (p.1 + n, p.2) = f p := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := hper (p.1 + (k : ℤ), p.2) (mt (mem_bandSet_add_iff (p := p) (k : ℤ)).1 hp)
    dsimp only at h
    rw [← ih, ← h]
    push_cast
    ring_nf
  | pred k ih =>
    have h := hper (p.1 + (-(k : ℤ) - 1 : ℤ), p.2) (mt (mem_bandSet_add_iff (p := p) _).1 hp)
    dsimp only at h
    rw [← ih, ← h]
    push_cast
    ring_nf

/-- Loops read along one period in a convex set are homotopic after moving the base point. -/
theorem exists_whisker_mk_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {g : E → X} (hK : Convex ℝ K)
    (hg : ContinuousOn g K) {l : E} (hl : ∀ x ∈ K, x + l ∈ K) (hper : ∀ x ∈ K, g (x + l) = g x)
    {p q : E} (hp : p ∈ K) (hq : q ∈ K) {x y : X} {γ : Path x x} {γ' : Path y y}
    (hγ : ∀ t : I, γ t = g (p + (t : ℝ) • l)) (hγ' : ∀ t : I, γ' t = g (q + (t : ℝ) • l)) :
    ∃ w : Path x y, fromPath (Path.Homotopic.Quotient.mk γ) =
      fundamentalGroupMulEquivOfPath w.symm (fromPath (Path.Homotopic.Quotient.mk γ')) := by
  have hx : g p = x := by simpa using (hγ 0).symm
  have hy : g q = y := by simpa using (hγ' 0).symm
  obtain ⟨w, -, hw⟩ := exists_whisker_of_convex hK hg hp (hl p hp) hq (hl q hq)
    (fun z hz _ => hper z hz) (γ := γ.cast hx hx) (γ' := γ'.cast hy hy)
    (fun t => by rw [Path.cast_coe, hγ]) (fun t => by rw [Path.cast_coe, hγ'])
  subst hx hy
  refine ⟨w, ?_⟩
  rw [← FundamentalGroup.mk_trans_trans_symm]
  exact congrArg fromPath (Quotient.sound hw)

/-- **The loop over a band is a commutator.**  Let `f` be continuous with period one off the core
and the strips of width `e`, `0 ≤ e < 1/2`.  The circle `μ` of radius `r` round a strip,
`e/2 < r < 1/2`, at the height `h > 0`, is the commutator of conjugates of the inverses of a
period `v` below the core and of a circle `a` of any radius round the core, halfway between the
strips. -/
theorem exists_whisker_band (he₀ : 0 ≤ e) (he : e < 1 / 2) (hf : ContinuousOn f (bandSet c e)ᶜ)
    (hper : ∀ p ∉ bandSet c e, f (p.1 + 1, p.2) = f p)
    {r h : ℝ} (hr : e / 2 < r) (hr' : r < 1 / 2) (hh : 0 < h)
    {x : X} {μ : Path x x}
    (hμ : ∀ t : I, μ t = f (c + r * Real.cos (2 * Real.pi * t),
      ⟨r * Real.sin (2 * Real.pi * t), h⟩))
    {ρ θ : ℝ} (hρ : 0 < ρ) {xa : X} {a : Path xa xa}
    (ha : ∀ t : I, a t = f (c + 1 / 2, polarPoint (ρ, θ + t)))
    {y₀ : ℝ} {w₁ : ℂ} (hw₁ : w₁.im < 0) {xv : X} {v : Path xv xv}
    (hv : ∀ t : I, v t = f (y₀ + t, w₁)) :
    ∃ (wv : Path x xv) (wa : Path x xa), fromPath (Path.Homotopic.Quotient.mk μ) =
      ⁅(fromPath (Path.Homotopic.Quotient.mk ((wv.trans v).trans wv.symm)))⁻¹,
        (fromPath (Path.Homotopic.Quotient.mk ((wa.trans a).trans wa.symm)))⁻¹⁆ := by
  -- the punctured plane as a torus round the core
  set W : ℝ → ℂ := fun y => ((h : ℂ) * Complex.I) * circlePoint y with hW
  set G : ℂ → X := fun z => f (c + z.re, W z.im) with hGdef
  have hWre : ∀ y, (W y).re = -(h * Real.sin (2 * Real.pi * y)) := fun y => by
    simp [hW, circlePoint_eq, -ofReal_cos, -ofReal_sin]
  have hWim : ∀ y, (W y).im = h * Real.cos (2 * Real.pi * y) := fun y => by
    simp [hW, circlePoint_eq, -ofReal_cos, -ofReal_sin]
  have hWint : ∀ (y : ℝ) (n : ℤ), W (y + n) = W y := fun y n => by
    simp [hW, circlePoint_add, (circlePoint_eq_one_iff (θ := (n : ℝ))).2 ⟨n, rfl⟩]
  have hoff : ∀ z ∈ puncturedPlane (1 / 4), (c + z.re, W z.im) ∉ bandSet c e := by
    rintro z hz ⟨h1, h2⟩
    have hsin : Real.sin (2 * Real.pi * z.im) = 0 := by
      have h3 := hWre z.im
      dsimp only at h1
      rw [h1, eq_comm, neg_eq_zero, mul_eq_zero] at h3
      exact h3.resolve_left hh.ne'
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * z.im)
    have hcos : Real.cos (2 * Real.pi * z.im) ≠ 0 := fun h0 => by
      rw [hsin, h0] at hsq
      norm_num at hsq
    obtain ⟨hpos, n, hn⟩ := h2.resolve_left (by
      dsimp only
      rw [hWim]
      exact mul_ne_zero hh.ne' hcos)
    have hcos1 : Real.cos (2 * Real.pi * z.im) = 1 := by
      dsimp only at hpos
      rw [hWim] at hpos
      rcases sq_eq_one_iff.1 (show Real.cos (2 * Real.pi * z.im) ^ 2 = 1 by
        rw [← hsq, hsin]; ring) with h3 | h3
      · exact h3
      · nlinarith
    obtain ⟨m, hm⟩ := circlePoint_eq_one_iff.1 (show circlePoint z.im = 1 by
      rw [circlePoint_eq, hsin, hcos1]; simp)
    have hn' : |z.re - n| ≤ e / 2 := by simpa using hn
    have hbound := hz ((n : ℂ) + (m : ℂ) * Complex.I)
      (mem_gaussLattice.2 ⟨⟨n, by simp⟩, m, by simp⟩)
    have heq : z - ((n : ℂ) + (m : ℂ) * Complex.I) = ((z.re - n : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hm])
    rw [heq, norm_real, Real.norm_eq_abs] at hbound
    linarith
  have hG : ContinuousOn G (puncturedPlane (1 / 4)) :=
    hf.comp (Continuous.continuousOn (by rw [hW]; unfold circlePoint; fun_prop)) hoff
  have hGper : ∀ z ∈ puncturedPlane (1 / 4), ∀ l ∈ gaussLattice, G (z + l) = G z := by
    intro z hz l hl
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    show f (c + (z + l).re, W (z + l).im) = f (c + z.re, W z.im)
    rw [add_re, add_im, hm, hn, hWint, ← add_assoc]
    exact apply_add_int hper (hoff z hz) m
  -- its two lines and the circle round the puncture
  set c₀ : ℂ := -(1 + Complex.I) / 2 with hc₀
  have hline : ∀ s t : ℝ, (s = 0 ∨ t = 0) → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      c₀ + (s : ℂ) + (t : ℂ) * Complex.I ∈ puncturedPlane (1 / 4) := by
    intro s t hst hs ht
    refine mem_puncturedPlane le_rfl ?_ ?_
    · rcases hst with rfl | rfl
      · refine le_trans ?_ (abs_re_le_norm _)
        norm_num [hc₀]
      · refine le_trans ?_ (abs_im_le_norm _)
        norm_num [hc₀]
    · rw [norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rcases hst with rfl | rfl <;> simp [hc₀] <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hcont : ∀ (φ : I → ℂ), Continuous φ → (∀ t, φ t ∈ puncturedPlane (1 / 4)) →
      Continuous fun t => G (φ t) := fun φ hφ hmem => hG.comp_continuous hφ hmem
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hcW : c₀ ∈ puncturedPlane (1 / 4) := by simpa using hline 0 0 (Or.inl rfl) h0 h0
  let u : Path (G c₀) (G c₀) :=
    ⟨⟨fun t => G (c₀ + ((t : ℝ) : ℂ)), hcont _ (by fun_prop) fun t => by
        simpa using hline t 0 (Or.inr rfl) t.2 h0⟩, by simp,
      by simpa using hGper c₀ hcW 1 (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩)⟩
  let v' : Path (G c₀) (G c₀) :=
    ⟨⟨fun t => G (c₀ + ((t : ℝ) : ℂ) * Complex.I), hcont _ (by fun_prop) fun t => by
        simpa using hline 0 t (Or.inl rfl) h0 t.2⟩, by simp,
      by simpa using hGper c₀ hcW Complex.I (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩)⟩
  have hcircmem : ∀ t : ℝ, ((1 / 4 : ℝ) : ℂ) * circlePoint t ∈ puncturedPlane (1 / 4) :=
    fun t => mem_puncturedPlane le_rfl (by simp [norm_circlePoint])
      (by simp [norm_circlePoint]; norm_num)
  let circ : Path (G ((1 / 4 : ℝ) : ℂ)) (G ((1 / 4 : ℝ) : ℂ)) :=
    ⟨⟨fun t => G (((1 / 4 : ℝ) : ℂ) * circlePoint t), hcont _
      (by unfold circlePoint; fun_prop) fun t => hcircmem t⟩, by simp [circlePoint],
      by simp [(circlePoint_eq_one_iff (θ := (1 : ℝ))).2 ⟨1, by simp⟩]⟩
  obtain ⟨w, hw⟩ := exists_whisker_puncture (by norm_num) le_rfl hG hGper hc₀ (u := u) (v := v')
    (fun t => rfl) (fun t => rfl) (circ := circ) (fun t => rfl)
  -- `u` is the period below the core
  obtain ⟨q, hq⟩ : ∃ q : Path (G c₀) xv, fromPath (Path.Homotopic.Quotient.mk u) =
      fundamentalGroupMulEquivOfPath q.symm (fromPath (Path.Homotopic.Quotient.mk v)) := by
    refine exists_whisker_mk_eq (K := {p : ℝ × ℂ | p.2.im < 0}) (g := f) (l := ((1 : ℝ), (0 : ℂ)))
      (p := (c + c₀.re, W c₀.im)) (q := (y₀, w₁))
      (convex_halfSpace_lt (f := fun p : ℝ × ℂ => p.2.im) ⟨fun _ _ => rfl, fun _ _ => by simp⟩ 0)
      (hf.mono fun p hp hb => by
        rcases hb.2 with h1 | ⟨h1, -⟩ <;> linarith [hp.out])
      (fun p hp => by simpa using hp.out)
      (fun p hp => ?_) ?_ hw₁ (fun t => ?_) fun t => ?_
    · have hb : p ∉ bandSet c e := fun hb => by
        rcases hb.2 with h1 | ⟨h1, -⟩ <;> linarith [hp.out]
      simpa [Prod.add_def] using hper p hb
    · show (W c₀.im).im < 0
      rw [hWim, show c₀.im = -(1 / 2) by norm_num [hc₀],
        show 2 * Real.pi * -(1 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      linarith
    · show G (c₀ + ((t : ℝ) : ℂ)) = _
      simp [hGdef, add_assoc]
    · simpa using hv t
  -- `v'` is the circle round the core
  obtain ⟨s, hs⟩ : ∃ s : Path (G c₀) xa, fromPath (Path.Homotopic.Quotient.mk v') =
      fundamentalGroupMulEquivOfPath s.symm (fromPath (Path.Homotopic.Quotient.mk a)) := by
    have hmid : ∀ z : ℝ × ℝ, 0 < z.1 → (c + 1 / 2, polarPoint z) ∉ bandSet c e := by
      rintro z hz ⟨h1, h2 | ⟨-, n, hn⟩⟩
      · have h3 : polarPoint z = 0 := Complex.ext h1 h2
        rw [polarPoint, mul_eq_zero] at h3
        exact h3.elim (fun h4 => hz.ne' (ofReal_eq_zero.1 h4)) (circlePoint_ne_zero _)
      · have hn' : |(1 / 2 : ℝ) - n| ≤ e / 2 := by simpa using hn
        rw [abs_le] at hn'
        rcases le_or_gt n 0 with h3 | h3
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast h3
          linarith
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h3
          linarith
    refine exists_whisker_mk_eq (K := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
      (g := fun z => f (c + 1 / 2, polarPoint z)) (l := ((0 : ℝ), (1 : ℝ)))
      (p := (h, -(1 / 4))) (q := (ρ, θ)) ((convex_Ioi 0).prod convex_univ)
      (hf.comp (Continuous.continuousOn (by unfold polarPoint circlePoint; fun_prop))
        fun z hz => hmid z hz.1)
      (fun z hz => ⟨by simpa using hz.1, trivial⟩) (fun z _ => ?_) ⟨hh, trivial⟩ ⟨hρ, trivial⟩
      (fun t => ?_) fun t => ?_
    · simp [polarPoint, circlePoint_add, (circlePoint_eq_one_iff (θ := (1 : ℝ))).2 ⟨1, by simp⟩]
    · show f (c + (c₀ + ((t : ℝ) : ℂ) * Complex.I).re, W (c₀ + ((t : ℝ) : ℂ) * Complex.I).im) = _
      have hp : W (c₀ + ((t : ℝ) : ℂ) * Complex.I).im =
          polarPoint ((h, -(1 / 4)) + (t : ℝ) • ((0 : ℝ), (1 : ℝ))) := by
        have hI : Complex.I = circlePoint (1 / 4) := circlePoint_quarter.symm
        simp only [hW, polarPoint]
        conv_lhs => rw [mul_assoc, hI, ← circlePoint_add]
        congr 1
        · simp
        · congr 1
          rw [← hI]
          simp [hc₀]
          ring
      rw [hp, ← apply_add_int hper (hmid ((h, -(1 / 4)) + (t : ℝ) • ((0 : ℝ), (1 : ℝ)))
        (by simpa using hh)) (-1)]
      congr 2
      simp [hc₀]
      ring
    · simpa [polarPoint] using ha t
  -- the circle round the puncture is the loop over the band, reversed
  obtain ⟨p, hp⟩ : ∃ p : Path (G ((1 / 4 : ℝ) : ℂ)) x,
      fromPath (Path.Homotopic.Quotient.mk circ) =
        fundamentalGroupMulEquivOfPath p.symm (fromPath (Path.Homotopic.Quotient.mk μ.symm)) := by
    set Y : ℝ × ℝ → ℝ × ℂ := fun z =>
      (c + ((1 - z.1) / 4 + z.1 * r) * Real.cos (2 * Real.pi * z.2),
      ((1 - z.1 : ℝ) : ℂ) * W (Real.sin (2 * Real.pi * z.2) / 4) +
        ((z.1 : ℝ) : ℂ) * ⟨-(r * Real.sin (2 * Real.pi * z.2)), h⟩) with hY
    have hYoff : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Y z ∉ bandSet c e := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, -⟩ ⟨h1, h2⟩
      set S := Real.sin (2 * Real.pi * t) with hσ
      have hσ1 := Real.abs_sin_le_one (2 * Real.pi * t)
      rw [← hσ, abs_le] at hσ1
      have hre : (1 - s) * (h * Real.sin (2 * Real.pi * (S / 4))) + s * (r * S) = 0 := by
        have h3 : (Y (s, t)).2.re = 0 := h1
        simp [hY, hWre, ← hσ] at h3
        linarith
      have hσ0 : S = 0 := by
        by_contra hne
        have hr0 : 0 < r := by linarith
        have hpos : 0 < S * ((1 - s) * (h * Real.sin (2 * Real.pi * (S / 4))) + s * (r * S)) := by
          have hss : 0 < S * Real.sin (2 * Real.pi * (S / 4)) := by
            rcases lt_or_gt_of_ne hne with h3 | h3
            · exact mul_pos_of_neg_of_neg h3
                (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
                  (by nlinarith [Real.pi_pos]))
            · exact mul_pos h3 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
                (by nlinarith [Real.pi_pos]))
          have h4 : 0 < S * S := mul_self_pos.2 hne
          rcases eq_or_lt_of_le hs0 with rfl | hs
          · nlinarith [mul_pos hh hss]
          · nlinarith [mul_pos hs (mul_pos hr0 h4),
              mul_nonneg (sub_nonneg.2 hs1) (mul_pos hh hss).le]
        rw [hre, mul_zero] at hpos
        exact lt_irrefl _ hpos
      have him : (Y (s, t)).2.im = h := by
        simp [hY, hWim, ← hσ, hσ0]
        ring
      obtain ⟨-, n, hn⟩ := h2.resolve_left (by rw [him]; exact hh.ne')
      have hcos : |Real.cos (2 * Real.pi * t)| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow,
          ← Real.sin_sq_add_cos_sq (2 * Real.pi * t), ← hσ, hσ0]
        ring
      set R := (1 - s) / 4 + s * r with hR
      have hR1 : e / 2 < R := by
        rcases le_or_gt r (1 / 4) with h3 | h3 <;> nlinarith
      have hR2 : R < 1 / 2 := by
        rcases le_or_gt r (1 / 4) with h3 | h3 <;> nlinarith
      have hn' : |R * Real.cos (2 * Real.pi * t) - n| ≤ e / 2 := by simpa [hY, ← hR] using hn
      rw [abs_le] at hn'
      rcases abs_eq (zero_le_one' ℝ) |>.1 hcos with h3 | h3 <;> rw [h3] at hn'
      · rcases le_or_gt n 0 with h4 | h4
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast h4
          linarith
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h4
          linarith
      · rcases lt_or_ge n 0 with h4 | h4
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h4
          linarith
        · have : (0 : ℝ) ≤ n := by exact_mod_cast h4
          linarith
    refine exists_whisker_mk_eq (K := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (g := f ∘ Y)
      (l := ((0 : ℝ), (1 : ℝ))) (p := (0, 0)) (q := (1, 0)) ((convex_Icc 0 1).prod convex_univ)
      (hf.comp (Continuous.continuousOn (by
        rw [hY, hW]
        simp only [← Complex.re_add_im (Complex.mk _ _)]
        unfold circlePoint
        fun_prop)) hYoff)
      (fun z hz => ⟨by simpa using hz.1, trivial⟩) (fun z _ => ?_) ⟨h0, trivial⟩
      ⟨right_mem_Icc.2 zero_le_one, trivial⟩ (fun t => ?_) fun t => ?_
    · simp [hY, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · show f (c + (((1 / 4 : ℝ) : ℂ) * circlePoint t).re, W (((1 / 4 : ℝ) : ℂ) * circlePoint t).im)
        = _
      simp [hY, circlePoint_eq, -ofReal_cos, -ofReal_sin, div_eq_inv_mul]
    · rw [Path.symm_apply, comp_apply, hμ]
      simp [hY, mul_sub, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  -- collect
  set P := w.trans p with hP
  refine ⟨P.symm.trans q, P.symm.trans s, ?_⟩
  have hback : ∀ {y : X} (k : Path (G c₀) y) (γ : Path y y),
      fundamentalGroupMulEquivOfPath (P.symm.trans k).symm
          (fromPath (Path.Homotopic.Quotient.mk γ)) =
        fundamentalGroupMulEquivOfPath P (fundamentalGroupMulEquivOfPath k.symm
          (fromPath (Path.Homotopic.Quotient.mk γ))) := fun k γ => by
    rw [Path.trans_symm, Path.symm_symm, fundamentalGroupMulEquivOfPath_trans]
  rw [FundamentalGroup.mk_trans_trans_symm, FundamentalGroup.mk_trans_trans_symm, hback, hback,
    ← hq, ← hs, ← map_inv, ← map_inv, ← map_commutatorElement]
  set U := fromPath (Path.Homotopic.Quotient.mk u)
  set A := fromPath (Path.Homotopic.Quotient.mk v')
  have hloop : fromPath (Path.Homotopic.Quotient.mk ((w.trans circ).trans w.symm)) =
      A⁻¹ * U⁻¹ * (A * U) :=
    (congrArg fromPath (Quotient.sound hw)).symm.trans rfl
  have hkey : ⁅U⁻¹, A⁻¹⁆ = fundamentalGroupMulEquivOfPath P.symm
      (fromPath (Path.Homotopic.Quotient.mk μ)) := by
    have h1 : fromPath (Path.Homotopic.Quotient.mk μ.symm) =
        (fromPath (Path.Homotopic.Quotient.mk μ))⁻¹ := rfl
    rw [FundamentalGroup.mk_trans_trans_symm, hp, ← fundamentalGroupMulEquivOfPath_trans,
      ← Path.trans_symm, ← hP, h1, map_inv] at hloop
    refine inv_injective (Eq.trans ?_ hloop.symm)
    rw [commutatorElement_def]
    group
  rw [hkey, ← fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_congr
    (show (P.symm.trans P).Homotopic (Path.refl x) from ⟨(Path.Homotopy.reflSymmTrans P).symm⟩),
    fundamentalGroupMulEquivOfPath_refl]

end DiscEmbedding
