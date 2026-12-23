/-
The arcs of a band sum of two smooth loops, in a chart of the band.
-/
import Canon.Bridge.Proofs.Kirby.BandFrame
import Canon.Lemmas.ContinuousLog.Square
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment

/-!
# The arcs of a band sum in a chart of the band

Let the loop `C` be a band sum of the disjoint loops `γ` and `β` along an embedded square, in the
directions of both.  In a positive chart in which `γ` runs up the side `x = -1` of the square,
`β` runs down the side `x = 1`, as two disjoint arcs that join opposite corners of a rectangle
cross.  The loop `C` runs along `γ` outside its side, crosses the square to the bottom of the
other side, runs along `β` and crosses the square back.

## Main results

* `Kirby.exists_eq_of_opposite_corners`: paths between opposite corners of a rectangle cross.
* `Kirby.BandCurves.exists_arcs`: the chart and the four arcs.
-/

noncomputable section

open Set Filter Function Canon
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two paths in the rectangle `|y| ≤ 2` from `(-1, -2)` to `(1, 2)` and from `(1, -2)` to
`(-1, 2)` meet. -/
theorem exists_eq_of_opposite_corners {p₁ p₂ q₁ q₂ : ℝ → ℝ} (hp₁ : ContinuousOn p₁ (Icc 0 1))
    (hp₂ : ContinuousOn p₂ (Icc 0 1)) (hq₁ : ContinuousOn q₁ (Icc 0 1))
    (hq₂ : ContinuousOn q₂ (Icc 0 1)) (hp : ∀ s ∈ Icc (0 : ℝ) 1, |p₂ s| ≤ 2)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, |q₂ s| ≤ 2) (p0 : p₁ 0 = -1 ∧ p₂ 0 = -2)
    (p1 : p₁ 1 = 1 ∧ p₂ 1 = 2) (q0 : q₁ 0 = 1 ∧ q₂ 0 = -2) (q1 : q₁ 1 = -1 ∧ q₂ 1 = 2) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, p₁ s = q₁ r ∧ p₂ s = q₂ r := by
  by_contra hne
  push Not at hne
  -- the two edge paths from `(0, 0)` to `(1, 1)` and the segments between them
  set S : ℝ × ℝ → ℝ := fun z => (1 - z.2) * min (2 * z.1) 1 + z.2 * max (2 * z.1 - 1) 0
  set R : ℝ × ℝ → ℝ := fun z => (1 - z.2) * max (2 * z.1 - 1) 0 + z.2 * min (2 * z.1) 1
  set f : ℝ × ℝ → ℂ := fun z =>
    Complex.equivRealProdCLM.symm (p₂ (S z) - q₂ (R z), p₁ (S z) - q₁ (R z))
  have hI : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, S z ∈ Icc (0 : ℝ) 1 ∧ R z ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨t, u⟩ ⟨⟨t0, t1⟩, u0, u1⟩
    have a0 : 0 ≤ min (2 * t) 1 := le_min (by linarith) zero_le_one
    have a1 : min (2 * t) 1 ≤ 1 := min_le_right _ _
    have b0 : 0 ≤ max (2 * t - 1) 0 := le_max_right _ _
    have b1 : max (2 * t - 1) 0 ≤ 1 := max_le (by linarith) zero_le_one
    simp only [S, R, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hS : Continuous S := by fun_prop
  have hR : Continuous R := by fun_prop
  have hre : ∀ z, (f z).re = p₂ (S z) - q₂ (R z) ∧ (f z).im = p₁ (S z) - q₁ (R z) := fun z => by
    simp [f]
  have hslit : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (0 ≤ (f z).re → f z ∈ Complex.slitPlane) ∧ ((f z).re ≤ 0 → -f z ∈ Complex.slitPlane) := by
    intro z hz
    obtain ⟨hs, hr⟩ := hI z hz
    have key : (f z).re ≠ 0 ∨ (f z).im ≠ 0 := by
      by_contra h
      push Not at h
      rw [(hre z).1, (hre z).2] at h
      exact hne _ hs _ hr (by linarith [h.2]) (by linarith [h.1])
    constructor <;> intro h <;> rw [Complex.mem_slitPlane_iff]
    · rcases key with k | k
      · exact .inl (lt_of_le_of_ne h (Ne.symm k))
      · exact .inr k
    · rcases key with k | k
      · exact .inl (by simp only [Complex.neg_re]; exact neg_pos.2 (lt_of_le_of_ne h k))
      · exact .inr (by simpa using k)
  obtain ⟨z, hz, h0⟩ := ContinuousLog.exists_eq_zero_of_square (f := f)
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (ContinuousOn.prodMk
      ((hp₂.comp hS.continuousOn fun z hz => (hI z hz).1).sub
        (hq₂.comp hR.continuousOn fun z hz => (hI z hz).2))
      ((hp₁.comp hS.continuousOn fun z hz => (hI z hz).1).sub
        (hq₁.comp hR.continuousOn fun z hz => (hI z hz).2))))
    (fun u _ => by simp [f, S, R]) (fun u _ => by simp [f, S, R]; norm_num)
    (fun t ht => by
      refine (hslit (t, 1) ⟨ht, by simp⟩).2 ?_
      obtain ⟨hs, hr⟩ := hI (t, 1) ⟨ht, by simp⟩
      rw [(hre _).1]
      rcases le_total t (1 / 2) with h | h
      · rw [show S (t, 1) = 0 by simp [S]; linarith, p0.2]
        linarith [(abs_le.1 (hq _ hr)).1]
      · rw [show R (t, 1) = 1 by simp [R]; linarith, q1.2]
        linarith [(abs_le.1 (hp _ hs)).2])
    (fun t ht => by
      refine (hslit (t, 0) ⟨ht, by simp⟩).1 ?_
      obtain ⟨hs, hr⟩ := hI (t, 0) ⟨ht, by simp⟩
      rw [(hre _).1]
      rcases le_total t (1 / 2) with h | h
      · rw [show R (t, 0) = 0 by simp [R]; linarith, q0.2]
        linarith [(abs_le.1 (hp _ hs)).1]
      · rw [show S (t, 0) = 1 by simp [S]; linarith, p1.2]
        linarith [(abs_le.1 (hq _ hr)).2])
    (by
      rw [(hre _).2, (hre _).2]
      norm_num [S, R, p0.1, q0.1, p1.1, q1.1])
  obtain ⟨hs, hr⟩ := hI z hz
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  rw [(hre z).1, Complex.zero_re] at h1
  rw [(hre z).2, Complex.zero_im] at h2
  exact hne _ hs _ hr (by linarith) (by linarith)

/-- The loop `C` is a band sum of the disjoint loops `γ` and `β` along the square `b`, in the
directions of both. -/
structure BandCurves (γ β C : ℝ → EuclideanSpace ℝ (Fin 3))
    (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  left : IsEmbeddedLoop γ
  right : IsEmbeddedLoop β
  sum : IsEmbeddedLoop C
  smooth : ContDiff ℝ ∞ b
  injOn : InjOn b (Icc 0 1)
  injective_fderiv : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ b p)
  mem_left : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range γ ↔ p.1 = 0
  mem_right : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range β ↔ p.1 = 1
  ne : ∀ s t, γ s ≠ β t
  sum_subset : ∀ θ, C θ ∈ range γ ∪ b '' Icc 0 1 ∪ range β
  left_subset : ∀ t, γ t ∉ b '' {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1} → γ t ∈ range C
  right_subset : ∀ t, β t ∉ b '' {p | p.1 = 1 ∧ p.2 ∈ Ioo 0 1} → β t ∈ range C
  left_codirected : ∀ s t, C s = γ t → ∃ c : ℝ, 0 < c ∧ deriv C s = c • deriv γ t
  right_codirected : ∀ s t, C s = β t → ∃ c : ℝ, 0 < c ∧ deriv C s = c • deriv β t

/-- A monotone parameter of a closed curve along a part that the other one follows in its
direction increases. -/
theorem deriv_pos_of_codirected {C γ : ℝ → E3} (hC : IsEmbeddedLoop C) (hγ : IsEmbeddedLoop γ)
    (hco : ∀ s t, C s = γ t → ∃ c : ℝ, 0 < c ∧ deriv C s = c • deriv γ t) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hsign : (∀ u, 0 < deriv ρ u) ∨ ∀ u, deriv ρ u < 0) {p q : ℝ}
    (hpq : p < q) (h : ∀ u ∈ Icc p q, C (ρ u) = γ u) : ∀ u, 0 < deriv ρ u := by
  refine hsign.resolve_right fun hneg => ?_
  obtain ⟨u, hu⟩ := exists_between hpq
  have hev : (fun u => C (ρ u)) =ᶠ[𝓝 u] γ := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact h v (Ioo_subset_Icc_self hv)
  have hd : deriv (fun u => C (ρ u)) u = deriv ρ u • deriv C (ρ u) :=
    ((hC.smooth.differentiable (by simp) _).hasDerivAt.scomp u
      (hρ.differentiable (by simp) u).hasDerivAt).deriv
  rw [hev.deriv_eq] at hd
  obtain ⟨c, hc, hcd⟩ := hco _ _ (h u ⟨hu.1.le, hu.2.le⟩)
  rw [hcd, smul_smul] at hd
  have e : (deriv ρ u * c - 1) • deriv γ u = 0 := by rw [sub_smul, one_smul, ← hd, sub_self]
  nlinarith [(smul_eq_zero.1 e).resolve_right (hγ.deriv_ne_zero u),
      mul_neg_of_neg_of_pos (hneg u) hc]

/-- **The arcs of a band sum.** -/
theorem BandCurves.exists_arcs {γ β C : ℝ → E3} {b : ℝ × ℝ → E3} (hB : BandCurves γ β C b) :
    ∃ (φ : E3 → E3) (τa τb ρa ρb : ℝ → ℝ),
      IsBandChart φ ∧ (∀ q, 0 < (coordMatrix (fderiv ℝ φ q)).det) ∧
      (∀ z, z ∈ b '' Icc 0 1 ↔ ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 2 ∧ φ !₂[x, y, 0] = z) ∧
      (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ !₂[x, y, 0] ∈ range γ → x = -1) ∧
      (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ !₂[x, y, 0] ∈ range β → x = 1) ∧
      ContDiff ℝ ∞ τa ∧ (∀ y, 0 < deriv τa y) ∧
      (∀ y ∈ Icc (-2 : ℝ) 2, γ (τa y) = φ !₂[-1, y, 0]) ∧ τa 2 < τa (-2) + 1 ∧
      ContDiff ℝ ∞ τb ∧ (∀ y, deriv τb y < 0) ∧
      (∀ y ∈ Icc (-2 : ℝ) 2, β (τb y) = φ !₂[1, y, 0]) ∧ τb (-2) < τb 2 + 1 ∧
      ContDiff ℝ ∞ ρa ∧ (∀ u, 0 < deriv ρa u) ∧
      (∀ u ∈ Icc (τa 2) (τa (-2) + 1), C (ρa u) = γ u) ∧
      ContDiff ℝ ∞ ρb ∧ (∀ u, 0 < deriv ρb u) ∧
      (∀ u ∈ Icc (τb (-2)) (τb 2 + 1), C (ρb u) = β u) ∧
      ρa (τa (-2) + 1) < ρb (τb (-2)) ∧ ρb (τb 2 + 1) < ρa (τa 2) + 1 ∧
      ∀ θ ∈ Icc (ρa (τa (-2) + 1)) (ρb (τb (-2))) ∪ Icc (ρb (τb 2 + 1)) (ρa (τa 2) + 1),
        C θ ∈ b '' Icc 0 1 := by
  have hγ := hB.left
  have hβ := hB.right
  have hC := hB.sum
  -- the two edges in a direction of the second parameter
  have hedge : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ y ∈ Icc (-2 : ℝ) 2,
      ((x, (2 + σ * y) / 4) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
    intro x hx σ hσ y hy
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    rcases hσ with rfl | rfl <;>
      refine ⟨⟨hx.1, ?_⟩, hx.2, ?_⟩ <;> linarith [hy.1, hy.2]
  have hparam : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → ∀ {δ : ℝ → E3}, IsEmbeddedLoop δ →
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range δ ↔ p.1 = x) →
      ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ((∀ u, 0 < deriv τ u) ∨ ∀ u, deriv τ u < 0) ∧
        (∀ u ∈ Icc (-2 : ℝ) 2, δ (τ u) = b (x, (2 + u) / 4)) ∧ |τ 2 - τ (-2)| < 1 := by
    intro x hx δ hδ hmem
    have hm : ∀ u ∈ Icc (-2 : ℝ) 2, ((x, (2 + u) / 4) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
      fun u hu => by simpa using hedge hx (.inl rfl) u hu
    have hl : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ((x, (2 + u) / 4) : ℝ × ℝ)) (0, 1 / 4) u := fun u =>
      (hasDerivAt_const u x).prodMk (((hasDerivAt_id' u).const_add 2).div_const 4)
    refine exists_param_of_mem_range hδ.smooth hδ.periodic hδ.deriv_ne_zero hδ.eq_imp
      (σ := fun u : ℝ => b (x, (2 + u) / 4))
      (hB.smooth.comp (contDiff_const.prodMk ((contDiff_const.add contDiff_id).div_const _)))
      (by norm_num : (-2 : ℝ) < 2) (fun u hu => ?_) (fun u hu v hv e => ?_)
      fun u hu => (hmem _ (hm u hu)).2 rfl
    · show deriv (b ∘ fun u : ℝ => ((x, (2 + u) / 4) : ℝ × ℝ)) u ≠ 0
      rw [((hB.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (hl u)).deriv]
      intro h0
      simpa using congrArg Prod.snd
        (hB.injective_fderiv _ (hm u hu) (h0.trans (map_zero _).symm))
    · simpa using congrArg Prod.snd (hB.injOn (hm u hu) (hm v hv) e)
  obtain ⟨τ₀, hτ₀, hsign₀, e₀, len₀⟩ :=
    hparam (left_mem_Icc.2 zero_le_one) hγ hB.mem_left
  obtain ⟨τ₁, hτ₁, hsign₁, e₁, len₁⟩ :=
    hparam (right_mem_Icc.2 zero_le_one) hβ hB.mem_right
  -- choose the direction in which `γ` runs up
  obtain ⟨σ, hσ, hup⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y, 0 < σ * deriv τ₀ (σ * y) := by
    rcases hsign₀ with h | h
    · exact ⟨1, .inl rfl, fun y => by simpa using h _⟩
    · exact ⟨-1, .inr rfl, fun y => by simpa using h _⟩
  obtain ⟨φ, hφ, hφpos, hφb⟩ := exists_bandFrame hB.smooth hB.injOn hB.injective_fderiv hσ
  have hσy : ∀ y ∈ Icc (-2 : ℝ) 2, σ * y ∈ Icc (-2 : ℝ) 2 := fun y hy => by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hy.1, hy.2]
  set τa : ℝ → ℝ := fun y => τ₀ (σ * y)
  set τb : ℝ → ℝ := fun y => τ₁ (σ * y)
  have hda : ∀ y, deriv τa y = σ * deriv τ₀ (σ * y) := fun y => by
    simp only [τa, deriv_comp_mul_left, smul_eq_mul]
  have hdb : ∀ y, deriv τb y = σ * deriv τ₁ (σ * y) := fun y => by
    simp only [τb, deriv_comp_mul_left, smul_eq_mul]
  have sτa : ContDiff ℝ ∞ τa := hτ₀.comp (contDiff_const.mul contDiff_id)
  have sτb : ContDiff ℝ ∞ τb := hτ₁.comp (contDiff_const.mul contDiff_id)
  have pa : ∀ y ∈ Icc (-2 : ℝ) 2, γ (τa y) = φ !₂[-1, y, 0] := fun y hy => by
    rw [hφb (-1) y (by norm_num) (abs_le.2 hy), e₀ _ (hσy y hy)]
    norm_num
  have pb : ∀ y ∈ Icc (-2 : ℝ) 2, β (τb y) = φ !₂[1, y, 0] := fun y hy => by
    rw [hφb 1 y (by norm_num) (abs_le.2 hy), e₁ _ (hσy y hy)]
    norm_num
  have hdapos : ∀ y, 0 < deriv τa y := fun y => hda y ▸ hup y
  have ma : StrictMono τa := strictMono_of_deriv_pos hdapos
  have hla : τa 2 < τa (-2) + 1 := by
    have h := abs_lt.1 len₀
    simp only [τa]
    rcases hσ with rfl | rfl <;> norm_num <;> linarith
  have hlb : |τb 2 - τb (-2)| < 1 := by
    simp only [τb]
    rcases hσ with rfl | rfl
    · simpa using len₁
    · rw [abs_sub_comm]; simpa using len₁
  -- the square of the chart
  have hsq : ∀ z, z ∈ b '' Icc 0 1 ↔ ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 2 ∧ φ !₂[x, y, 0] = z := by
    refine fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨p, r⟩, hp, rfl⟩
      simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
        at hp
      refine ⟨2 * p - 1, σ * (4 * r - 2), abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_le]
        constructor <;> linarith
      · rw [hφb _ _ (abs_le.2 ⟨by linarith, by linarith⟩)]
        · congr 1
          rcases hσ with rfl | rfl <;> ext <;> simp
        · rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, abs_le]
          constructor <;> linarith
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨x0, x1⟩ := abs_le.1 hx
      exact ⟨_, hedge ⟨by linarith, by linarith⟩ hσ y (abs_le.1 hy), (hφb x y hx hy).symm⟩
  have hsideγ : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ !₂[x, y, 0] ∈ range γ → x = -1 := by
    intro x y hx hy h
    obtain ⟨x0, x1⟩ := abs_le.1 hx
    rw [hφb x y hx hy] at h
    have := (hB.mem_left _ (hedge ⟨by linarith, by linarith⟩ hσ y (abs_le.1 hy))).1 h
    linarith
  have hsideβ : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ !₂[x, y, 0] ∈ range β → x = 1 := by
    intro x y hx hy h
    obtain ⟨x0, x1⟩ := abs_le.1 hx
    rw [hφb x y hx hy] at h
    have := (hB.mem_right _ (hedge ⟨by linarith, by linarith⟩ hσ y (abs_le.1 hy))).1 h
    linarith
  -- the parameters of `C` along the outer arcs
  have houter : ∀ {δ : ℝ → E3}, IsEmbeddedLoop δ → ∀ {p q : ℝ}, p < q → q < p + 1 →
      (∀ u ∈ Icc p q, δ u ∈ range C) →
      (∀ s t, C s = δ t → ∃ c : ℝ, 0 < c ∧ deriv C s = c • deriv δ t) →
      ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ u, 0 < deriv ρ u) ∧
        (∀ u ∈ Icc p q, C (ρ u) = δ u) ∧ ρ q < ρ p + 1 := by
    intro δ hδ p q hpq hqp hmem hco
    obtain ⟨ρ, hρ, hs, e, hl⟩ := exists_param_of_mem_range hC.smooth hC.periodic hC.deriv_ne_zero
      hC.eq_imp hδ.smooth hpq (fun u _ => hδ.deriv_ne_zero u) (fun u hu v hv e => by
        obtain ⟨k, hk⟩ := hδ.eq_imp u v e
        have h1 : (-1 : ℝ) < k := by linarith [hu.2, hv.1]
        have h2 : (k : ℝ) < 1 := by linarith [hu.1, hv.2]
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        rw [hk, show k = 0 by omega]
        simp) hmem
    exact ⟨ρ, hρ, deriv_pos_of_codirected hC hδ hco hρ hs hpq e, e,
      by linarith [(abs_lt.1 hl).2]⟩
  have hoff : ∀ {δ : ℝ → E3} {τ : ℝ → ℝ} {x : ℝ}, IsEmbeddedLoop δ →
      (∀ y ∈ Icc (-2 : ℝ) 2, δ (τ y) = φ !₂[2 * x - 1, y, 0]) → x ∈ Icc (0 : ℝ) 1 → ∀ u,
      δ u ∈ b '' {p | p.1 = x ∧ p.2 ∈ Ioo 0 1} →
      ∃ (n : ℤ) (y : ℝ), y ∈ Ioo (-2 : ℝ) 2 ∧ u = τ y + n := by
    rintro δ τ x hδ hτ hx u ⟨⟨p, r⟩, ⟨rfl, hr⟩, e⟩
    set y := σ * (4 * r - 2)
    have hy : y ∈ Ioo (-2 : ℝ) 2 := by
      rcases hσ with rfl | rfl <;> simp only [y] <;> constructor <;>
        linarith [hr.1, hr.2]
    have e' : δ (τ y) = δ u := by
      rw [hτ y (Ioo_subset_Icc_self hy), hφb _ _ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (abs_le.2 (Ioo_subset_Icc_self hy)), ← e]
      congr 1
      rcases hσ with rfl | rfl <;> ext <;> simp [y]
    obtain ⟨n, hn⟩ := hδ.eq_imp _ _ e'
    exact ⟨n, y, hy, hn⟩
  have hγout : ∀ u ∈ Icc (τa 2) (τa (-2) + 1), γ u ∈ range C := fun u hu => by
    refine hB.left_subset u fun h => ?_
    obtain ⟨n, y, hy, rfl⟩ := hoff (τ := τa) hγ (fun y hy => by rw [pa y hy]; norm_num)
      (left_mem_Icc.2 zero_le_one) u h
    have h1 : (0 : ℝ) < n := by linarith [hu.1, ma hy.2]
    have h2 : (n : ℝ) < 1 := by linarith [hu.2, ma hy.1]
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  obtain ⟨ρa, hρa, dρa, eρa, lρa⟩ := houter hγ hla
    (by linarith [ma (show (-2 : ℝ) < 2 by norm_num)]) hγout hB.left_codirected
  -- the outer arc of `β`, from the lower to the higher parameter
  obtain ⟨p, q, hpq, hqp, hβrange, hends, hβside⟩ : ∃ p q, p < q ∧ q < p + 1 ∧
      (∀ u ∈ Icc p q, β u ∈ range C) ∧
      ((p = τb (-2) ∧ q = τb 2 + 1 ∧ ∀ y, deriv τb y < 0) ∨
        (p = τb 2 ∧ q = τb (-2) + 1 ∧ ∀ y, 0 < deriv τb y)) ∧
      ∀ y ∈ Icc (-2 : ℝ) 2, ∃ n : ℤ, τb y + n ∈ Icc q (p + 1) := by
    have hs : (∀ y, deriv τb y < 0) ∨ ∀ y, 0 < deriv τb y := by
      rcases hsign₁ with h | h <;> rcases hσ with rfl | rfl
      · exact .inr fun y => by rw [hdb]; simpa using h _
      · exact .inl fun y => by rw [hdb]; simpa using h _
      · exact .inl fun y => by rw [hdb]; simpa using h _
      · exact .inr fun y => by rw [hdb]; simpa using h _
    have hback : ∀ {p q : ℝ},
        (∀ y ∈ Ioo (-2 : ℝ) 2, τb y + 1 ∈ Ioo q (p + 1)) → ∀ u ∈ Icc p q, β u ∈ range C := by
      intro p q hin u hu
      refine hB.right_subset u fun h => ?_
      obtain ⟨n, y, hy, rfl⟩ := hoff (τ := τb) hβ (fun y hy => by rw [pb y hy]; norm_num)
        (right_mem_Icc.2 zero_le_one) u h
      obtain ⟨a0, a1⟩ := hin y hy
      have h1 : (0 : ℝ) < n := by linarith [hu.1]
      have h2 : (n : ℝ) < 1 := by linarith [hu.2]
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < 1 := by exact_mod_cast h2
      omega
    obtain ⟨l0, l1⟩ := abs_lt.1 hlb
    rcases hs with h | h
    · have m := strictAnti_of_deriv_neg h
      refine ⟨τb (-2), τb 2 + 1, by linarith, by linarith [m (show (-2 : ℝ) < 2 by norm_num)],
        hback fun y hy => ⟨by linarith [m hy.2], by linarith [m hy.1]⟩,
        .inl ⟨rfl, rfl, h⟩, fun y hy => ⟨1, ?_⟩⟩
      push_cast
      exact ⟨by linarith [m.antitone hy.2], by linarith [m.antitone hy.1]⟩
    · have m := strictMono_of_deriv_pos h
      refine ⟨τb 2, τb (-2) + 1, by linarith, by linarith [m (show (-2 : ℝ) < 2 by norm_num)],
        hback fun y hy => ⟨by linarith [m hy.1], by linarith [m hy.2]⟩,
        .inr ⟨rfl, rfl, h⟩, fun y hy => ⟨1, ?_⟩⟩
      push_cast
      exact ⟨by linarith [m.monotone hy.1], by linarith [m.monotone hy.2]⟩
  obtain ⟨ρb₀, hρb₀, dρb₀, eρb₀, lρb₀⟩ := houter hβ hpq hqp hβrange hB.right_codirected
  -- shift it to follow the arc of `γ`
  set P := ρa (τa 2)
  set Q := ρa (τa (-2) + 1)
  have hPQ : P < Q := strictMono_of_deriv_pos dρa hla
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ρb₀ p + n ∈ Ico P (P + 1) :=
    ⟨-⌊ρb₀ p - P⌋, by push_cast; constructor <;>
      linarith [Int.floor_le (ρb₀ p - P), Int.lt_floor_add_one (ρb₀ p - P)]⟩
  set ρb : ℝ → ℝ := fun u => ρb₀ u + n
  have hρb : ContDiff ℝ ∞ ρb := hρb₀.add contDiff_const
  have dρb : ∀ u, 0 < deriv ρb u := fun u => by rw [deriv_add_const]; exact dρb₀ u
  have mb : StrictMono ρb := strictMono_of_deriv_pos dρb
  have eρb : ∀ u ∈ Icc p q, C (ρb u) = β u := fun u hu => by
    rw [← eρb₀ u hu]
    simpa [ρb] using hC.periodic.int_mul n (ρb₀ u)
  have hmeet : ∀ u ∈ Icc (τa 2) (τa (-2) + 1), ∀ v ∈ Icc p q, ∀ k : ℤ, ρa u + k ≠ ρb v := by
    intro u hu v hv k e
    refine hB.ne u v ?_
    rw [← eρa u hu, ← eρb v hv, ← e]
    simpa using (hC.periodic.int_mul k (ρa u)).symm
  have hQp : Q < ρb p := by
    by_contra h
    push Not at h
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc hla.le hρa.continuous.continuousOn
      (show ρb p ∈ Icc P Q from ⟨hn.1, h⟩)
    exact hmeet u hu p (left_mem_Icc.2 hpq.le) 0 (by simpa using e)
  have hqP : ρb q < P + 1 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc hpq.le hρb.continuous.continuousOn
      (show P + 1 ∈ Icc (ρb p) (ρb q) from ⟨hn.2.le, h⟩)
    exact hmeet (τa 2) (left_mem_Icc.2 hla.le) v hv 1 (by push_cast; exact e.symm)
  -- between the outer arcs `C` stays in the square
  have hgap : ∀ θ ∈ Icc Q (ρb p) ∪ Icc (ρb q) (P + 1), C θ ∈ b '' Icc 0 1 := by
    intro θ hθ
    have hinγ : ∀ u, u ∈ Icc (τa (-2) + 1) (τa 2 + 1) → γ u ∈ b '' Icc 0 1 := fun u hu => by
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
        sτa.continuous.continuousOn (show u - 1 ∈ Icc (τa (-2)) (τa 2) from
          ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      rw [← hγ.periodic.sub_eq u, ← e, pa y hy]
      exact (hsq _).2 ⟨_, y, by norm_num, abs_le.2 hy, rfl⟩
    have hinβ : ∀ u, u ∈ Icc q (p + 1) → β u ∈ b '' Icc 0 1 := fun u hu => by
      obtain ⟨y, hy, n', hn'⟩ : ∃ y ∈ Icc (-2 : ℝ) 2, ∃ n' : ℤ, τb y + n' = u := by
        rcases hends with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · obtain ⟨y, hy, e⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 2)
            sτb.continuous.continuousOn (show u - 1 ∈ Icc (τb 2) (τb (-2)) from
              ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          exact ⟨y, hy, 1, by push_cast; linarith⟩
        · obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
            sτb.continuous.continuousOn (show u - 1 ∈ Icc (τb (-2)) (τb 2) from
              ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          exact ⟨y, hy, 1, by push_cast; linarith⟩
      rw [← hn', show β (τb y + n') = β (τb y) by simpa using hβ.periodic.int_mul n' (τb y),
        pb y hy]
      exact (hsq _).2 ⟨_, y, by norm_num, abs_le.2 hy, rfl⟩
    -- a point of `γ` or `β` off the edge has its parameter in an outer arc
    rcases hB.sum_subset θ with (⟨u, hu⟩ | h) | ⟨v, hv⟩
    · obtain ⟨u', ⟨u0, u1⟩, e⟩ := hγ.periodic.exists_mem_Ico one_pos u (τa 2)
      rw [e] at hu
      rcases le_or_gt u' (τa (-2) + 1) with h | h
      · obtain ⟨k, hk⟩ := hC.eq_imp θ (ρa u') (hu.symm.trans (eρa u' ⟨u0, h⟩).symm)
        have m := (strictMono_of_deriv_pos dρa).monotone
        have a0 : P ≤ ρa u' := m u0
        have a1 : ρa u' ≤ Q := m h
        have hb : θ ∈ Icc Q (P + 1) := by
          rcases hθ with hθ | hθ <;>
            constructor <;> linarith [hθ.1, hθ.2, mb.monotone hpq.le]
        have k0 : (-1 : ℝ) ≤ k := by linarith [hb.2]
        have k1 : (k : ℝ) ≤ 0 := by linarith [hb.1]
        have k0' : (-1 : ℤ) ≤ k := by exact_mod_cast k0
        have k1' : k ≤ 0 := by exact_mod_cast k1
        rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl <;> push_cast at hk
        · have : u' = τa 2 := (strictMono_of_deriv_pos dρa).injective
            (show ρa u' = P by linarith [hb.2])
          rw [← hu, this, ← hγ.periodic (τa 2)]
          exact hinγ _ ⟨by linarith [ma (show (-2 : ℝ) < 2 by norm_num)], le_rfl⟩
        · have : u' = τa (-2) + 1 := (strictMono_of_deriv_pos dρa).injective
            (show ρa u' = Q by linarith [hb.1])
          rw [← hu, this]
          exact hinγ _ ⟨le_rfl, by linarith [ma (show (-2 : ℝ) < 2 by norm_num)]⟩
      · rw [← hu]
        exact hinγ u' ⟨h.le, by linarith⟩
    · exact h
    · obtain ⟨v', ⟨v0, v1⟩, e⟩ := hβ.periodic.exists_mem_Ico one_pos v p
      rw [e] at hv
      rcases le_or_gt v' q with h | h
      · obtain ⟨k, hk⟩ := hC.eq_imp θ (ρb v') (hv.symm.trans (eρb v' ⟨v0, h⟩).symm)
        have a0 : ρb p ≤ ρb v' := mb.monotone v0
        have a1 : ρb v' ≤ ρb q := mb.monotone h
        rcases hθ with hθ | hθ
        · have k0 : (-1 : ℝ) < k := by linarith [hθ.2]
          have k1 : (k : ℝ) < 1 := by linarith [hθ.1, hqP]
          have k0' : (-1 : ℤ) < k := by exact_mod_cast k0
          have k1' : k < 1 := by exact_mod_cast k1
          rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
          rw [← hv, mb.injective (le_antisymm (hk ▸ hθ.2) a0 : ρb v' = ρb p)]
          rw [← hβ.periodic p]
          exact hinβ _ ⟨hqp.le, le_rfl⟩
        · have k0 : (-1 : ℝ) < k := by linarith [hθ.2, hQp]
          have k1 : (k : ℝ) < 1 := by linarith [hθ.1]
          have k0' : (-1 : ℤ) < k := by exact_mod_cast k0
          have k1' : k < 1 := by exact_mod_cast k1
          rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
          rw [← hv, mb.injective (le_antisymm a1 (hk ▸ hθ.1) : ρb v' = ρb q)]
          exact hinβ _ ⟨le_rfl, hqp.le⟩
      · rw [← hv]
        exact hinβ v' ⟨h.le, v1.le⟩
  -- `β` runs down, since otherwise the two arcs across the square cross
  rcases hends with ⟨rfl, rfl, hneg⟩ | ⟨hp', hq', -⟩
  · exact ⟨φ, τa, τb, ρa, ρb, hφ, hφpos, hsq, hsideγ, hsideβ, sτa, hdapos, pa, hla, sτb, hneg, pb,
      by linarith, hρa, dρa, eρa, hρb, dρb, eρb, hQp, hqP, hgap⟩
  exfalso
  have e₁ : C Q = φ !₂[-1, -2, 0] := by
    rw [eρa _ (right_mem_Icc.2 hla.le), hγ.periodic, pa _ (by norm_num)]
  have e₂ : C (ρb p) = φ !₂[1, 2, 0] := by
    rw [eρb _ (left_mem_Icc.2 hpq.le), hp', pb _ (by norm_num)]
  have e₃ : C (ρb q) = φ !₂[1, -2, 0] := by
    rw [eρb _ (right_mem_Icc.2 hpq.le), hq', hβ.periodic, pb _ (by norm_num)]
  have e₄ : C (P + 1) = φ !₂[-1, 2, 0] := by
    rw [hC.periodic, eρa _ (left_mem_Icc.2 hla.le), pa _ (by norm_num)]
  set A : ℝ → ℝ := fun s => Q + s * (ρb p - Q)
  set B : ℝ → ℝ := fun s => ρb q + s * (P + 1 - ρb q)
  have hA : ∀ s ∈ Icc (0 : ℝ) 1, A s ∈ Icc Q (ρb p) := fun s hs =>
    ⟨by simp only [A]; nlinarith [hs.1], by simp only [A]; nlinarith [hs.2]⟩
  have hB' : ∀ s ∈ Icc (0 : ℝ) 1, B s ∈ Icc (ρb q) (P + 1) := fun s hs =>
    ⟨by simp only [B]; nlinarith [hs.1], by simp only [B]; nlinarith [hs.2]⟩
  set co : Fin 3 → ℝ → ℝ := fun k θ => Function.invFun φ (C θ) k
  have hco : ∀ k, ∀ θ ∈ Icc Q (ρb p) ∪ Icc (ρb q) (P + 1), ContinuousAt (co k) θ := fun k θ hθ => by
    obtain ⟨x, y, -, -, e⟩ := (hsq _).1 (hgap θ hθ)
    have hi := hφ.continuous_invFun !₂[x, y, 0]
    rw [e] at hi
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp
      (hi.comp hC.smooth.continuous.continuousAt)
  have hpt : ∀ {θ x y : ℝ}, C θ = φ !₂[x, y, 0] → co 0 θ = x ∧ co 1 θ = y := fun {θ x y} e => by
    simp [co, e, leftInverse_invFun hφ.injective _]
  have hbd : ∀ θ ∈ Icc Q (ρb p) ∪ Icc (ρb q) (P + 1), |co 1 θ| ≤ 2 := fun θ hθ => by
    obtain ⟨x, y, -, hy, e⟩ := (hsq _).1 (hgap θ hθ)
    rw [(hpt e.symm).2]
    exact hy
  have hA0 : A 0 = Q := by simp [A]
  have hA1 : A 1 = ρb p := by simp [A]
  have hB0 : B 0 = ρb q := by simp [B]
  have hB1 : B 1 = P + 1 := by simp [B]
  have hcA : ∀ k, ContinuousOn (fun s => co k (A s)) (Icc 0 1) := fun k s hs =>
    ((hco k _ (.inl (hA s hs))).comp (f := A) (by fun_prop)).continuousWithinAt
  have hcB : ∀ k, ContinuousOn (fun s => co k (B s)) (Icc 0 1) := fun k s hs =>
    ((hco k _ (.inr (hB' s hs))).comp (f := B) (by fun_prop)).continuousWithinAt
  obtain ⟨s, hs, r, hr, h0, h1⟩ := exists_eq_of_opposite_corners (hcA 0) (hcA 1) (hcB 0) (hcB 1)
    (fun s hs => hbd _ (.inl (hA s hs))) (fun s hs => hbd _ (.inr (hB' s hs)))
    (by simpa only [hA0] using hpt e₁) (by simpa only [hA1] using hpt e₂)
    (by simpa only [hB0] using hpt e₃) (by simpa only [hB1] using hpt e₄)
  obtain ⟨x, y, -, -, ex⟩ := (hsq _).1 (hgap _ (.inl (hA s hs)))
  obtain ⟨x', y', -, -, ex'⟩ := (hsq _).1 (hgap _ (.inr (hB' r hr)))
  rw [(hpt ex.symm).1, (hpt ex'.symm).1] at h0
  rw [(hpt ex.symm).2, (hpt ex'.symm).2] at h1
  subst h0 h1
  obtain ⟨k, hk⟩ := hC.eq_imp _ _ (ex.symm.trans ex')
  obtain ⟨a0, a1⟩ := hA s hs
  obtain ⟨b0, b1⟩ := hB' r hr
  have hlt := mb hpq
  have k0 : (0 : ℝ) < k := by linarith
  have k1 : (k : ℝ) < 1 := by linarith
  have k0' : (0 : ℤ) < k := by exact_mod_cast k0
  have k1' : k < 1 := by exact_mod_cast k1
  omega

end Kirby
