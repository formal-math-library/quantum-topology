/-
Surgery in a band turns no framing by a whole turn.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Hooks
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Reading
import Canon.Lemmas.FurtherTheory.RealisedLinking
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheLinking

/-!
# The turns of the framing in a band

Surgery along a connected clasper with nodes keeps the linking matrix, whose diagonal consists of
the framing numbers.  In the band of hooks each strand belongs to a hook of its own, so the curve
of each changes only by a homotopy of embedded arcs and its framing number changes by the turns of
the framing on this strand.  So there are none.

## Main results

* `FiniteTypeFoundations.IsPresentedClass.exists_isLinkingMatrix_framingNumber`.
* `FiniteTypeFoundations.turn_eq_zero`.
-/

open Set Filter Topology Matrix TangleB GaussLinking
open Canon.BraidWord (Layer strand)
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- Without circles the diagonal of the linking matrix consists of the framing numbers. -/
theorem IsPresentedClass.exists_isLinkingMatrix_framingNumber {g f : ℕ}
    {S : FramedTangleB (g + f) 0} {x : CobordismClass g f} (hx : IsPresentedClass S x) :
    ∃ (M : Cobordism g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ), Quot.mk _ M = x ∧
      M.IsLinkingMatrix L ∧ ∀ a, (L a a : ℝ) = S.framingNumber (finSumFinEquiv a) := by
  obtain ⟨B, -, hB, -⟩ := id hx
  obtain ⟨w, hw⟩ := NonAssocWord.exists_length_eq g
  obtain ⟨v, hv⟩ := NonAssocWord.exists_length_eq f
  obtain ⟨D, hD, -, -⟩ := QTangleDecomposition.exists_presents_boundary hB w v hw hv
  obtain ⟨U, C, -, hW⟩ := hD.exists_linkingMatrix hB (Lk := 0)
    ⟨1, one_pos, fun _ _ i => i.elim0⟩
  obtain ⟨M, hMx, hM⟩ := hx.exists_isLinkingMatrix (L := U) hD
    fun a b => by simpa using hW (.inl a) (.inl b)
  refine ⟨M, U, hMx, hM, fun a => ?_⟩
  rw [hD.framingNumber_eq_writhe]
  have e := hW (.inl a) (.inl a)
  simp only [if_true, Matrix.fromBlocks_apply₁₁, one_mul] at e
  simp [e]

/-- Surgery along connected claspers with nodes keeps the framing numbers. -/
theorem framingNumber_eq_of_isYkSurgery {g f N : ℕ} {S S' : FramedTangleB (g + f) 0}
    {M M' : Cobordism g f} (hS : IsPresentedClass S (Quot.mk _ M))
    (hS' : IsPresentedClass S' (Quot.mk _ M')) (h : M.IsYkSurgery N M') (a : ArcIndex g f) :
    S'.framingNumber (finSumFinEquiv a) = S.framingNumber (finSumFinEquiv a) := by
  obtain ⟨A, L, hA, hL, hLS⟩ := hS.exists_isLinkingMatrix_framingNumber
  obtain ⟨A', L', hA', hL', hLS'⟩ := hS'.exists_isLinkingMatrix_framingNumber
  have hY : YkEquivalent N (Quot.mk _ A : CobordismClass g f) (Quot.mk _ A') := by
    rw [hA, hA']
    exact Relation.EqvGen.rel _ _ ⟨M, M', rfl, rfl, h⟩
  rw [← hLS, ← hLS', Cobordism.IsLinkingMatrix.eq_of_forall_param_eq_zero hL hL' fun c =>
    (hY.param_eq_zero_iff c).1]

/-- The height of a point of a hook in the coordinates of the band. -/
def bandHeight (t : ℝ) : ℝ := (3 * t * (1 - t) - 9 / 16) / (1 / 20 / 4)

/-- The parameter in the band, continued by three. -/
def bandParameter (t : ℝ) : ℝ :=
  (1 - smoothTransition (20 * t - 7)) * bandHeight t + 3 * smoothTransition (20 * t - 7)

theorem bandParameter_cases {t : ℝ} :
    (4 < 20 * t ∧ 20 * t < 6 ∧ |3 * t * (1 - t) - 9 / 16| < 1 / 20 ∧
        bandParameter t = bandHeight t) ∨
      ((t ≤ 1 / 2 → 1 / 20 ≤ |3 * t * (1 - t) - 9 / 16|) ∧
        (bandParameter t ≤ -1 ∨ 2 ≤ bandParameter t)) := by
  have h0 := smoothTransition.nonneg (20 * t - 7)
  have h1 := smoothTransition.le_one (20 * t - 7)
  by_cases hb : t ≤ 1 / 2 ∧ |3 * t * (1 - t) - 9 / 16| < 1 / 20
  · obtain ⟨ha, ha'⟩ := band_of_hook hb.1 hb.2
    refine Or.inl ⟨ha, ha', hb.2, ?_⟩
    rw [bandParameter, smoothTransition.zero_of_nonpos (by linarith)]
    ring
  refine Or.inr ⟨fun h => not_lt.1 fun h' => hb ⟨h, h'⟩, ?_⟩
  rcases le_or_gt (20 * t) 7 with ht | ht
  · rw [bandParameter, smoothTransition.zero_of_nonpos (x := 20 * t - 7) (by linarith)]
    have hz := not_lt.1 fun h' => hb ⟨by linarith, h'⟩
    simp only [bandHeight]
    rcases le_abs'.1 hz with h | h
    · left
      rw [sub_zero, one_mul, mul_zero, add_zero, div_le_iff₀ (by norm_num)]
      linarith
    · right
      rw [sub_zero, one_mul, mul_zero, add_zero, le_div_iff₀ (by norm_num)]
      linarith
  · right
    rw [bandParameter]
    rcases le_or_gt 8 (20 * t) with h8 | h8
    · rw [smoothTransition.one_of_one_le (x := 20 * t - 7) (by linarith)]
      norm_num
    · have hb2 : 2 ≤ bandHeight t := by
        rw [bandHeight, le_div_iff₀ (by norm_num)]
        nlinarith
      nlinarith

/-- **No framing is turned.**  If surgery with nodes along a clasper in the band of the hooks
carries the rising legs onto the strands of a braid word, framed by angles, then these make no
whole turns. -/
theorem turn_eq_zero {n N : ℕ} {w : Canon.BraidWord n}
    {σ θ : Fin n → ℝ → ℝ} {τ : Fin n → ℤ}
    (hσ : ∀ p, IsIncrDiffeo (σ p) ∧ (∀ z ∉ Ioo (-1 : ℝ) 2, σ p z = z) ∧ ContDiff ℝ ∞ (θ p) ∧
      (∀ z ≤ -1, θ p z = 0) ∧ ∀ z ≥ 2, θ p z = τ p * (2 * Real.pi))
    {S' : FramedTangleB (0 + n) 0} {Φ E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {M M' : Cobordism 0 n} {a : ℝ} (ha : a = 1 / 2 * ((n : ℝ) + 1))
    (hA : ∀ i t, S'.arc i t = Φ ((hookTangle n).arc i t) ∧
      S'.arcFrame i t = (hookTangle n).arcFrame i t + E ((hookTangle n).arc i t))
    (hout : ∀ q, chartCoord a (1 / 2) (9 / 16) (1 / 20 / 4) q ∉ window n → Φ q = q ∧ E q = 0)
    (hline : ∀ (p : Fin n) (z : ℝ),
      Φ (chartPoint a (1 / 2) (9 / 16) (1 / 20 / 4) !₂[(p : ℝ) + 1, 0, z]) =
          chartPoint a (1 / 2) (9 / 16) (1 / 20 / 4) (strand w p (σ p z)) ∧
        E (chartPoint a (1 / 2) (9 / 16) (1 / 20 / 4) !₂[(p : ℝ) + 1, 0, z]) =
          (Real.sin (θ p z), 1 - Real.cos (θ p z), 0))
    (hM : IsPresentedClass (g := 0) (hookTangle n) (Quot.mk _ M))
    (hM' : IsPresentedClass (g := 0) S' (Quot.mk _ M')) (hY : M.IsYkSurgery N M') (p : Fin n) :
    τ p = 0 := by
  set δ : ℝ := 1 / 20 / 4 with hδdef
  have hδ : 0 < δ := by norm_num [δ]
  set i : Fin (0 + n) := finSumFinEquiv (Sum.inr p : Fin 0 ⊕ Fin n) with hidef
  have hi : (i : ℕ) = p := by simp [i]
  have hTarc : ∀ t, (hookTangle n).arc i t = hook n p t := fun t => by
    show hook n i t = _
    rw [hi]
  have hA' : ∀ t, S'.arc i t = Φ (hook n p t) ∧
      S'.arcFrame i t = (0, -1, 0) + E (hook n p t) := fun t => by
    rw [← hTarc]
    exact hA i t
  obtain ⟨hσd, hσout, hθc, hθ0, hθ2⟩ := hσ p
  let ϑ : ℝ → ℝ := fun t => θ p (bandParameter t)
  have hst : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (20 * t - 7) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have hϑ : ContDiff ℝ ∞ ϑ := hθc.comp
    (((contDiff_const.sub hst).mul (show ContDiff ℝ ∞ bandHeight by
      unfold bandHeight; fun_prop)).add (contDiff_const.mul hst))
  have hϑflat : ∀ t, (bandParameter t ≤ -1 ∨ 2 ≤ bandParameter t) →
      Real.sin (ϑ t) = 0 ∧ Real.cos (ϑ t) = 1 := by
    rintro t (h | h)
    · simp [ϑ, hθ0 _ h]
    · simp only [ϑ, hθ2 _ h, Real.cos_int_mul_two_pi, and_true]
      exact Real.sin_periodic.int_mul (τ p) |>.eq.trans Real.sin_zero
  -- away from the band nothing moves
  have hfix : ∀ t, (t ≤ 1 / 2 → 1 / 20 ≤ |3 * t * (1 - t) - 9 / 16|) →
      chartCoord a (1 / 2) (9 / 16) δ (hook n p t) ∉ closedWindow n := by
    rintro t ht ⟨hx, -, hz⟩
    have hz' : ((3 * t * (1 - t)) - 9 / 16) / δ ∈ Icc (-1 : ℝ) 2 := by
      simpa [chartCoord, hook] using hz
    rw [mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at hz'
    have hb : |3 * t * (1 - t) - 9 / 16| < 1 / 20 := by
      rw [abs_lt]
      constructor <;> norm_num [δ] at hz' <;> linarith [hz'.1, hz'.2]
    rcases le_or_gt t (1 / 2) with h | h
    · linarith [ht h]
    obtain ⟨b0, b1⟩ := band_of_hook (t := 1 - t) (by linarith) (by
      rwa [sub_sub_cancel, show 3 * (1 - t) * t = 3 * t * (1 - t) by ring])
    have e := (hook_band (n := n) (i := (p : ℕ)) b0.le b1.le).2
    rw [sub_sub_cancel] at e
    have hx' : 0 ≤ ((((p : ℕ) : ℝ) + 1) / 2 - a) / (1 / 2) := by
      simpa [chartCoord, e] using hx.1
    rw [le_div_iff₀ (by norm_num)] at hx'
    have : ((p : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast p.2
    linarith
  let γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun v t => (1 - v) • hook n p t + v • S'.arc i t
  let ν : ℝ → ℝ → ℝ × ℝ × ℝ := fun v t => Real.cos (ϑ t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
    Real.sin (ϑ t) • (((1 - v) * (3 * (1 - 2 * t)) + v, 0, 0) : ℝ × ℝ × ℝ)
  -- outside the band
  have hB : ∀ t, (t ≤ 1 / 2 → 1 / 20 ≤ |3 * t * (1 - t) - 9 / 16|) →
      (bandParameter t ≤ -1 ∨ 2 ≤ bandParameter t) → ∀ v, γ v t = hook n p t ∧
        S'.arc i t = hook n p t ∧ ν v t = (0, -1, 0) ∧ S'.arcFrame i t = (0, -1, 0) := by
    intro t ht hP v
    obtain ⟨e1, e2⟩ := hout _ fun h => hfix t ht (window_subset_closedWindow n h)
    obtain ⟨f1, f2⟩ := hA' t
    rw [e1] at f1
    rw [e2, add_zero] at f2
    refine ⟨?_, f1, ?_, f2⟩
    · show (1 - v) • hook n p t + v • S'.arc i t = _
      rw [f1, ← add_smul, sub_add_cancel, one_smul]
    · simp [ν, (hϑflat t hP).1, (hϑflat t hP).2]
  -- in the band
  have hBand : ∀ t, 4 < 20 * t → 20 * t < 6 → ∀ v,
      γ v t = (a + 1 / 2 * ((1 - v) * ((p : ℝ) + 1) + v * strand w p (σ p (bandHeight t)) 0),
        1 / 2 * (v * strand w p (σ p (bandHeight t)) 1),
        9 / 16 + δ * ((1 - v) * bandHeight t + v * σ p (bandHeight t))) ∧
      S'.arcFrame i t = (Real.sin (θ p (bandHeight t)), -Real.cos (θ p (bandHeight t)), 0) := by
    intro t t0 t1 v
    have hz : 9 / 16 + δ * bandHeight t = 3 * t * (1 - t) := by
      rw [bandHeight, mul_div_cancel₀ _ hδ.ne']
      ring
    have e0 : hook n p t =
        chartPoint a (1 / 2) (9 / 16) δ !₂[(p : ℝ) + 1, 0, bandHeight t] := by
      rw [(hook_band t0.le t1.le).1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [chartPoint, ha]
        ring
      · simp [chartPoint]
      · simp only [chartPoint]
        simp
        linarith
    obtain ⟨f1, f2⟩ := hA' t
    rw [e0, (hline p _).1] at f1
    rw [e0, (hline p _).2] at f2
    refine ⟨?_, by rw [f2]; simp [sub_eq_add_neg]⟩
    show (1 - v) • hook n p t + v • S'.arc i t = _
    rw [f1, e0]
    simp [chartPoint, strand]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have hsin : ∀ t, 4 < 20 * t → 20 * t < 6 → |3 * t * (1 - t) - 9 / 16| < 1 / 20 →
      ϑ t = θ p (bandHeight t) := fun t t0 t1 _ => by
    simp only [ϑ, bandParameter]
    rw [smoothTransition.zero_of_nonpos (x := 20 * t - 7) (by linarith)]
    ring_nf
  have hγc : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).smul ((contDiff_hook n p).comp contDiff_snd)).add
      (contDiff_fst.smul ((S'.arc_contDiff i).comp contDiff_snd))
  have hνc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2 :=
    ((Real.contDiff_cos.comp (hϑ.comp contDiff_snd)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (hϑ.comp contDiff_snd)).smul
        (((((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul
          (contDiff_const.sub (contDiff_const.mul contDiff_snd)))).add contDiff_fst)).prodMk
            contDiff_const))
  have hγ1 : ∀ t, γ 1 t = S'.arc i t := fun t => by simp [γ]
  have hν1 : ∀ t, ν 1 t = S'.arcFrame i t := fun t => by
    rcases bandParameter_cases (t := t) with ⟨t0, t1, hb, -⟩ | ⟨ht, hP⟩
    · rw [(hBand t t0 t1 1).2]
      simp [ν, hsin t t0 t1 hb]
    · obtain ⟨-, -, e1, e2⟩ := hB t ht hP 1
      rw [e1, e2]
  have hbox : ∀ (v : ℝ), v ∈ Icc (0 : ℝ) 1 → ∀ y,
      1 ≤ (1 - v) * ((p : ℝ) + 1) + v * strand w p y 0 ∧
        |1 / 2 * (v * strand w p y 1)| < 1 := by
    intro v hv y
    obtain ⟨⟨b1, -⟩, b3⟩ := layer_mem w p (w.length * (1 - y))
    rw [Layer.x_ofWord] at b1
    rw [Layer.y_ofWord] at b3
    simp only [strand]
    obtain ⟨v0, v1⟩ := hv
    have := (p : ℕ).cast_nonneg (α := ℝ)
    constructor
    · simp
      nlinarith
    · simp
      rw [abs_of_nonneg v0]
      nlinarith [abs_nonneg (Canon.BraidWord.strandY w p (w.length * (1 - y)))]
  have hσI : ∀ z, bandHeight z ∈ Ioo (-4 : ℝ) 4 → σ p (bandHeight z) ∈ Ioo (-4 : ℝ) 4 := by
    intro z hz
    have h4 : σ p (-4) = -4 := hσout _ fun h => by linarith [h.1]
    have h4' : σ p 4 = 4 := hσout _ fun h => by linarith [h.2]
    exact ⟨h4 ▸ hσd.strictMono hz.1, h4' ▸ hσd.strictMono hz.2⟩
  have hheight : ∀ t, |3 * t * (1 - t) - 9 / 16| < 1 / 20 →
      bandHeight t ∈ Ioo (-4 : ℝ) 4 := fun t hb => by
    obtain ⟨b0, b1⟩ := abs_lt.1 hb
    rw [bandHeight, mem_Ioo, lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith
  have hframed : ∀ v ∈ Icc (0 : ℝ) 1, IsFramedArc (γ v) (ν v) := by
    intro v hv
    have hcases : ∀ t, (4 < 20 * t ∧ 20 * t < 6 ∧ |3 * t * (1 - t) - 9 / 16| < 1 / 20 ∧
        |(γ v t).2.2 - 9 / 16| < 1 / 20 ∧ a + 1 / 2 ≤ (γ v t).1 ∧ |(γ v t).2.1| < 1) ∨
        ((t ≤ 1 / 2 → 1 / 20 ≤ |3 * t * (1 - t) - 9 / 16|) ∧ γ v t = hook n p t) := by
      intro t
      rcases bandParameter_cases (t := t) with ⟨t0, t1, hb, -⟩ | ⟨ht, hP⟩
      · refine Or.inl ⟨t0, t1, hb, ?_⟩
        rw [(hBand t t0 t1 v).1]
        obtain ⟨hx, hy⟩ := hbox v hv (σ p (bandHeight t))
        obtain ⟨z0, z1⟩ := hheight t hb
        obtain ⟨s0, s1⟩ := hσI t (hheight t hb)
        obtain ⟨v0, v1⟩ := hv
        refine ⟨?_, by linarith, hy⟩
        rw [show 9 / 16 + δ * ((1 - v) * bandHeight t + v * σ p (bandHeight t)) - 9 / 16 =
          δ * ((1 - v) * bandHeight t + v * σ p (bandHeight t)) by ring, abs_mul, abs_of_pos hδ]
        have : |(1 - v) * bandHeight t + v * σ p (bandHeight t)| < 4 := by
          rw [abs_lt]
          rcases v0.lt_or_eq with h | rfl
          · constructor <;> nlinarith [mul_lt_mul_of_pos_left s0 h, mul_lt_mul_of_pos_left s1 h,
              mul_le_mul_of_nonneg_left z0.le (sub_nonneg.2 v1),
              mul_le_mul_of_nonneg_left z1.le (sub_nonneg.2 v1)]
          · simpa using And.intro z0 z1
        calc δ * _ < δ * 4 := mul_lt_mul_of_pos_left this hδ
          _ = 1 / 20 := by norm_num [δ]
      · exact Or.inr ⟨ht, (hB t ht hP v).1⟩
    have hinj : InjOn (γ v) (Icc 0 1) := by
      intro t _ u _ e
      have hmix : ∀ t u, (4 < 20 * t ∧ 20 * t < 6 ∧ |3 * t * (1 - t) - 9 / 16| < 1 / 20 ∧
          |(γ v t).2.2 - 9 / 16| < 1 / 20 ∧ a + 1 / 2 ≤ (γ v t).1 ∧ |(γ v t).2.1| < 1) →
          (u ≤ 1 / 2 → 1 / 20 ≤ |3 * u * (1 - u) - 9 / 16|) → γ v t ≠ hook n p u := by
        rintro t u ⟨-, -, -, hz, hx, -⟩ hu e'
        rw [e'] at hz hx
        rcases le_or_gt u (1 / 2) with h | h
        · exact absurd hz (not_lt.2 (by simpa [hook] using hu h))
        · obtain ⟨b0, b1⟩ := band_of_hook (t := 1 - u) (by linarith) (by
            rw [sub_sub_cancel, show 3 * (1 - u) * u = 3 * u * (1 - u) by ring]
            simpa [hook] using hz)
          have e'' := (hook_band (n := n) (i := (p : ℕ)) b0.le b1.le).2
          rw [sub_sub_cancel] at e''
          rw [e''] at hx
          have : ((p : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast p.2
          simp only at hx
          linarith
      rcases hcases t with hc | ⟨hu, ec⟩ <;> rcases hcases u with hd | ⟨hu', ed⟩
      · have e3 := congrArg (fun q => q.2.2) e
        rw [(hBand t hc.1 hc.2.1 v).1, (hBand u hd.1 hd.2.1 v).1] at e3
        simp only [add_right_inj, mul_right_inj' hδ.ne'] at e3
        have hmono : StrictMono fun y => (1 - v) * y + v * σ p y := fun y y' hy => by
          have hs := hσd.strictMono hy
          rcases hv.1.lt_or_eq with h | h
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy.le (by linarith [hv.2]))
              (mul_lt_mul_of_pos_left hs h)
          · subst h
            simpa using hy
        have e4 := hmono.injective e3
        rw [bandHeight, bandHeight, div_left_inj' hδ.ne', sub_left_inj] at e4
        have : (t - u) * (1 - t - u) = 0 := by linear_combination (1 / 3 : ℝ) * e4
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith [hc.2.1, hd.2.1]
      · exact absurd (e.trans ed) (hmix t u hc hu')
      · exact absurd (e.symm.trans ec) (hmix u t hd hu)
      · exact (hook_injective p.2 p.2 (ec.symm.trans (e.trans ed))).2
    have hvel : ∀ t, (deriv (γ v) t = deriv (hook n p) t ∧ ν v t = (0, -1, 0)) ∨
        ((deriv (γ v) t).2.2 ≠ 0 ∧ (ν v t).2.2 = 0 ∧ ν v t ≠ 0) := by
      intro t
      rcases bandParameter_cases (t := t) with ⟨t0, t1, hb, -⟩ | ⟨ht, hP⟩
      · right
        obtain ⟨-, -, dz⟩ := hasDerivAt_coords
          ((hγc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
        have hh : HasDerivAt bandHeight (3 * (1 - 2 * t) / δ) t :=
          ((((hasDerivAt_id' t).const_mul 3).mul
            ((hasDerivAt_id' t).const_sub 1)).sub_const (9 / 16)).div_const δ |>.congr_deriv
              (by ring)
        have hev : (fun u => (γ v u).2.2) =ᶠ[𝓝 t] fun u =>
            9 / 16 + δ * ((1 - v) * bandHeight u + v * σ p (bandHeight u)) := by
          filter_upwards [Ioo_mem_nhds (show 1 / 5 < t by linarith)
            (show t < 3 / 10 by linarith)] with u hu
          rw [(hBand u (by linarith [hu.1]) (by linarith [hu.2]) v).1]
        simp only [Function.comp_def, id] at dz
        have hz := dz.unique ((((hh.const_mul (1 - v)).add
          ((((hσd.contDiff.differentiable (by simp) _).hasDerivAt).comp t hh).const_mul
            v)).const_mul δ |>.const_add (9 / 16)).congr_of_eventuallyEq hev)
        refine ⟨?_, by simp [ν], fun h0 => ?_⟩
        · rw [hz]
          have hd := hσd.deriv_pos (bandHeight t)
          have h6 : 0 < 3 * (1 - 2 * t) / δ := div_pos (by linarith) hδ
          have : 0 < (1 - v) + v * deriv (σ p) (bandHeight t) := by
            rcases hv.1.lt_or_eq with h | h
            · linarith [mul_pos h hd, hv.2]
            · subst h; norm_num
          refine mul_ne_zero hδ.ne' (ne_of_gt ?_)
          calc (0 : ℝ) < (3 * (1 - 2 * t) / δ) *
                ((1 - v) + v * deriv (σ p) (bandHeight t)) := mul_pos h6 this
            _ = _ := by ring
        · have h1 := congrArg Prod.fst h0
          have h2 := congrArg (fun q => q.2.1) h0
          simp [ν] at h1 h2
          rcases h1 with h1 | h1
          · have := Real.sin_sq_add_cos_sq (ϑ t)
            rw [h1, h2] at this
            norm_num at this
          · nlinarith [hv.1, hv.2]
      · refine Or.inl ⟨?_, (hB t ht hP v).2.2.1⟩
        have hev : γ v =ᶠ[𝓝 t] hook n p := by
          filter_upwards [((contDiff_chartCoord.continuous.comp
            (contDiff_hook n p).continuous).continuousAt).preimage_mem_nhds
              ((isClosed_closedWindow n).isOpen_compl.mem_nhds (hfix t ht))] with u hu
          show (1 - v) • hook n p u + v • S'.arc i u = _
          rw [(hA' u).1, (hout _ fun h => hu (window_subset_closedWindow n h)).1, ← add_smul,
            sub_add_cancel, one_smul]
        rw [hev.deriv_eq]
    have hends : ∀ e : ℝ, e = 0 ∨ e = 1 → γ v e = hook n p e ∧ ν v e = (0, -1, 0) := by
      intro e he
      rcases bandParameter_cases (t := e) with ⟨t0, t1, -⟩ | ⟨ht, hP⟩
      · rcases he with rfl | rfl <;> linarith
      · exact ⟨(hB e ht hP v).1, (hB e ht hP v).2.2.1⟩
    have hsnd : ∀ e : ℝ, e = 0 ∨ e = 1 → (γ v e).2.1 = 0 ∧ (γ v e).2.2 = 0 := fun e he => by
      rw [(hends e he).1]
      rcases he with rfl | rfl
      · rw [(hook_end (by norm_num)).1]; simp
      · rw [show (1 : ℝ) = 1 - 0 by norm_num, (hook_end (by norm_num)).2]; simp
    refine ⟨hinj, fun t _ => ?_, (hends 0 (Or.inl rfl)).2, (hends 1 (Or.inr rfl)).2,
      (hsnd 0 (Or.inl rfl)).1, (hsnd 1 (Or.inr rfl)).1, fun t _ => ?_, fun t ht e he e1 e2 => ?_⟩
    · rcases hvel t with ⟨e1, e2⟩ | ⟨d2, n2, n0⟩
      · rw [e1, e2]
        refine (LinearIndependent.pair_iff' fun h => ?_).2
          fun r h => deriv_hook_ne_smul n p t r h.symm
        exact (deriv_hook n p t).2 (by rw [h]; rfl) (by rw [h]; rfl)
      · refine (LinearIndependent.pair_iff' fun h => d2 (by rw [h]; rfl)).2 fun r h => ?_
        have h2 := congrArg (fun q => q.2.2) h
        simp only [Prod.smul_snd, smul_eq_mul, n2] at h2
        rw [(mul_eq_zero.1 h2).resolve_right d2, zero_smul] at h
        exact n0 h.symm
    · rcases hcases t with ⟨-, -, -, -, -, hy⟩ | ⟨-, e⟩
      · exact hy
      · rw [e]
        exact (hook_mem p.2).2.2
    · rcases hcases t with ⟨-, -, -, hz, -, -⟩ | ⟨-, ec⟩
      · rw [e2, (hsnd e he).2] at hz
        norm_num at hz
      · rw [ec, (hends e he).1] at e1 e2
        refine (hookTangle n).isFramedArc i |>.eq_of_line t ht e he ?_ ?_ <;>
          simp only [hTarc]
        · exact e1
        · exact e2
  -- the turned hook
  have hint : ∀ x : ℝ, (bandParameter x ≤ -1 ∨ 2 ≤ bandParameter x) →
      ∃ k : ℤ, ϑ x = k * (2 * Real.pi) := by
    rintro x (h | h)
    · exact ⟨0, by simp [ϑ, hθ0 _ h]⟩
    · exact ⟨τ p, hθ2 _ h⟩
  have hb0 : bandParameter 0 ≤ -1 := by
    rw [bandParameter, smoothTransition.zero_of_nonpos (by norm_num), bandHeight]
    norm_num
  have hb1 : 2 ≤ bandParameter 1 := by
    rw [bandParameter, smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  let T := (hookTangle n).turn (fun _ => ϑ) (fun j => j.elim0) (fun _ => hϑ) (fun j => j.elim0)
    (fun _ => hint 0 (Or.inl hb0)) (fun _ => hint 1 (Or.inr hb1)) fun j => j.elim0
  have key := FramedTangleB.framingNumber_eq_of_arc_family (T := T) (T' := S') (i := i) (i' := i)
    (γ := γ) (ν := ν) (hγc.of_le (by exact_mod_cast le_top))
    (hνc.of_le (by exact_mod_cast le_top)) hframed
    (fun t _ => by show (1 - 0 : ℝ) • hook n p t + (0 : ℝ) • _ = _; rw [← hTarc]; simp [T,
      FramedTangleB.turn_toTangle])
    (fun t _ => ?_) (fun t _ => hγ1 t) (fun t _ => hν1 t)
  · rw [framingNumber_eq_of_isYkSurgery hM hM' hY (Sum.inr p),
      FramedTangleB.framingNumber_turn] at key
    have hθ1 : ϑ 1 - ϑ 0 = τ p * (2 * Real.pi) := by
      simp [ϑ, hθ0 _ hb0, hθ2 _ hb1]
    rw [hθ1, mul_div_assoc, div_self (by positivity), mul_one] at key
    have : (τ p : ℝ) = 0 := by linarith
    exact_mod_cast this
  · show ν 0 t = T.arcFrame i t
    rw [FramedTangleB.turn_arcFrame]
    show _ = Real.cos (ϑ t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
      Real.sin (ϑ t) • TangleB.cross (deriv ((hookTangle n).arc i) t) (0, -1, 0)
    rcases bandParameter_cases (t := t) with ⟨t0, t1, -⟩ | ⟨-, hP⟩
    · rw [show (hookTangle n).arc i = hook n p from funext hTarc, (deriv_hook_band t0 t1).1]
      simp [ν, TangleB.cross]
    · simp [ν, (hϑflat t hP).1]

end FiniteTypeFoundations

end
