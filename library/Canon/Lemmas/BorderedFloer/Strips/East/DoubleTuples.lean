/-
The tuples of a curve with a double sheet and their limits.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSheetLog
import Canon.Lemmas.BorderedFloer.Strips.East.LimitSheets

/-!
# Tuples with a double sheet

Where a simple curve consists of sheets and one double sheet, its tautological map is the tuple of
the values on the sheets and at the two corresponding parameters of the double sheet.  If such
curves converge and the branch value runs to the centre, along a subsequence the two values
converge jointly on a semicircle to two entries of the limit tuple.

## Main results

* `BorderedFloer.Strips.East.IsDoubleSheet.mk_tuple`: the tuple.
* `BorderedFloer.Strips.East.exists_subseq_double`: the two limiting entries.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The corresponding parameter stays in the closed upper half-plane. -/
theorem neg_div_im_nonneg {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (-(s : ℂ) / z).im := by
  simp [Complex.div_im, neg_div]
  exact div_nonneg (mul_nonneg hs hz) (Complex.normSq_nonneg _)

namespace IsDoubleSheet

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {t R p q : ℝ} {τ : ℂ → X}

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The corresponding parameter is a parameter, with the same image. -/
theorem neg_div_mem (hτ : IsDoubleSheet Pm Pp v t R p q τ) {z : ℂ} (hz : z ∈ doubleDomain p q R) :
    -((p * q : ℝ) : ℂ) / z ∈ doubleDomain p q R ∧
      doubleCover p q (-((p * q : ℝ) : ℂ) / z) = doubleCover p q z := by
  have hpq := mul_pos hτ.pos.1 hτ.pos.2
  refine ⟨⟨div_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hpq.ne')) hz.1,
    neg_div_im_nonneg hpq.le hz.2.1, ?_⟩, doubleCover_swap hpq.ne' hz.1⟩
  rw [doubleCover_swap hpq.ne' hz.1]
  exact hz.2.2

/-- **The tuple of a curve with a double sheet.** -/
theorem mk_tuple (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H Pm Pp u v w) (hR : R ≤ 1) {σ : Fin (H.genus - 2) → ℂ → X}
    (hσ : ∀ i, IsSheet Pm Pp v t R (σ i))
    (hinj : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => σ i ζ)
    (hsep : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ z ∈ doubleDomain p q R, ∀ i,
      σ i ζ ≠ τ z)
    (hall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pm ∪ Pp → v a = eastPoint t ζ →
      (∃ z ∈ doubleDomain p q R, doubleCover p q z = ζ ∧ τ z = a) ∨ ∃ i, σ i ζ = a)
    (e : Fin (H.genus - 2) ⊕ Fin 2 ≃ Fin H.genus) :
    EqOn (fun z => SymmetricProductSpace.mk fun i => Sum.elim
        (fun j => u (σ j (doubleCover p q z))) ![u (τ z),
          u (τ (-((p * q : ℝ) : ℂ) / z))] (e.symm i))
      (fun z => atPoint H w (eastPoint t (doubleCover p q z))) (doubleDomain p q R) := by
  classical
  obtain ⟨hp, hq⟩ := hτ.pos
  set O : Set ℂ := {z | z ≠ 0} ∩ doubleCover p q ⁻¹' ball (0 : ℂ) R with hO
  have hdc : ContinuousOn (doubleCover p q) {z | z ≠ 0} :=
    fun z hz => (hasDerivAt_doubleCover hz).continuousAt.continuousWithinAt
  have hOo : IsOpen O := hdc.isOpen_inter_preimage isOpen_ne isOpen_ball
  have hdom : doubleDomain p q R = O ∩ {z | 0 ≤ z.im} := by
    ext z
    simp only [doubleDomain, O, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    tauto
  have himg : MapsTo (doubleCover p q) (doubleDomain p q R)
      (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) :=
    fun z hz => ⟨hz.2.2, doubleCover_im_nonneg hp.le hq.le hz.2.1⟩
  have hre : MapsTo (eastPoint t) (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im})
      {z | z.re ∈ Icc (0 : ℝ) 1} := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR) hζ.2
  obtain ⟨B, hB, hfib⟩ := hT
  set Bad : Set ℂ := O ∩ (doubleCover p q ⁻¹'
    ((fun ζ => ((eastPoint t ζ).re, (eastPoint t ζ).im)) ⁻¹' B) ∪
      {z | z * z = -((p * q : ℝ) : ℂ)})
  have hBad : Bad.Finite := by
    have hfin : ∀ a, (O ∩ doubleCover p q ⁻¹' {a}).Finite := fun a => by
      rcases (O ∩ doubleCover p q ⁻¹' {a}).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀, he⟩
      · rw [h0]; exact finite_empty
      refine ((finite_singleton z₀).insert (-((p * q : ℝ) : ℂ) / z₀)).subset fun z hz => ?_
      rcases (doubleCover_eq_iff hz.1.1 hz₀.1).1
        (show doubleCover p q z = doubleCover p q z₀ from hz.2.trans he.symm) with e' | e'
      · exact Or.inr e'
      · exact Or.inl (by rw [eq_div_iff hz₀.1]; exact e')
    refine ((((hB.preimage (f := fun ζ => ((eastPoint t ζ).re, (eastPoint t ζ).im))
      fun a _ b _ e => eastPoint_injective t (Complex.ext (Prod.ext_iff.1 e).1
        (Prod.ext_iff.1 e).2))).biUnion fun a _ => hfin a).union
      (((finite_singleton (((√(p * q) : ℝ) : ℂ) * Complex.I)).insert
        (-((√(p * q) : ℝ) : ℂ) * Complex.I)))).subset ?_
    rintro z ⟨hz, hz' | hz'⟩
    · exact Or.inl (mem_biUnion hz' ⟨hz, rfl⟩)
    · right
      have hfac : (z - ((√(p * q) : ℝ) : ℂ) * Complex.I) *
          (z + ((√(p * q) : ℝ) : ℂ) * Complex.I) = 0 := by
        have hsq : ((√(p * q) : ℝ) : ℂ) * √(p * q) = ((p * q : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hp hq).le]
        have hzz : z * z = -((p * q : ℝ) : ℂ) := hz'
        linear_combination hzz -
          ((√(p * q) : ℝ) : ℂ) ^ 2 * Complex.I_sq + hsq
      rcases mul_eq_zero.1 hfac with e' | e'
      · exact Or.inr (sub_eq_zero.1 e')
      · exact Or.inl (by rw [eq_neg_of_add_eq_zero_left e', neg_mul])
  have hcσ : ∀ j, ContinuousOn (fun z => u (σ j (doubleCover p q z))) (doubleDomain p q R) :=
    fun j => h.continuous.1.comp_continuousOn ((hσ j).continuousOn.comp
      (hdc.mono fun z hz => hz.1) himg)
  refine EqOn.of_subset_closure (s := (O ∩ {z : ℂ | 0 < z.im}) \ Bad) ?_ ?_ ?_
    (fun z hz => hdom ▸ ⟨hz.1.1, show (0 : ℝ) ≤ z.im from (show 0 < z.im from hz.1.2).le⟩) ?_
  · intro z ⟨⟨hzO, hzi⟩, hzB⟩
    have hzD : z ∈ doubleDomain p q R := hdom ▸ ⟨hzO, show (0 : ℝ) ≤ z.im from le_of_lt hzi⟩
    obtain ⟨hz'D, hz'c⟩ := hτ.neg_div_mem hzD
    set ζ := doubleCover p q z
    have hζ := himg hzD
    have hne : z ≠ -((p * q : ℝ) : ℂ) / z := fun e' => hzB ⟨hzO, Or.inr (by
      show z * z = _
      rwa [eq_div_iff hzD.1] at e')⟩
    have hζB : ((eastPoint t ζ).re, (eastPoint t ζ).im) ∉ B := fun h' => hzB ⟨hzO, Or.inl h'⟩
    obtain ⟨s, hs, hsw⟩ := hfib _ hζB ⟨by
        simp only [eastPoint_re]
        linarith [(le_abs_self ζ.im).trans (Complex.abs_im_le_norm ζ), mem_ball_zero_iff.1 hζ.1],
      by simp only [eastPoint_re]; linarith [doubleCover_im_pos hp.le hq.le hzi]⟩
    set F : Fin H.genus → X :=
      fun i => Sum.elim (fun j => σ j ζ) ![τ z, τ (-((p * q : ℝ) : ℂ) / z)] (e.symm i) with hF
    have hFinj : Function.Injective F := by
      refine Function.Injective.comp ?_ e.symm.injective
      refine (hinj ζ hζ).sumElim ?_ fun j b => ?_
      · intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd (hτ.injOn hzD hz'D (by simpa using hab)) hne
        · exact absurd (hτ.injOn hz'D hzD (by simpa using hab)).symm hne
        · rfl
      · fin_cases b
        exacts [hsep ζ hζ z hzD j, hsep ζ hζ _ hz'D j]
    have himage : s = Finset.univ.image F := by
      ext a
      simp only [hs, Complex.re_add_im, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hall ζ hζ a h1 h2 with ⟨z₁, hz₁, hc₁, rfl⟩ | ⟨j, rfl⟩
        · rcases (doubleCover_eq_iff hz₁.1 hzD.1).1 hc₁ with rfl | e'
          · exact ⟨e (Sum.inr 0), by simp [F]⟩
          · refine ⟨e (Sum.inr 1), ?_⟩
            rw [show z₁ = -((p * q : ℝ) : ℂ) / z by rw [eq_div_iff hzD.1]; exact e']
            simp [F]
        · exact ⟨e (Sum.inl j), by simp [F]⟩
      · rintro ⟨i, rfl⟩
        simp only [F]
        rcases e.symm i with j | b
        · exact (hσ j).lifts ζ hζ
        · fin_cases b
          · exact hτ.lifts z hzD
          · obtain ⟨h1, h2⟩ := hτ.lifts _ hz'D
            exact ⟨h1, h2.trans (by rw [hz'c])⟩
    refine SymmetricProductSpace.ext ?_
    rw [show SymmetricProductSpace.points (atPoint H w (eastPoint t ζ)) = s.val.map u from hsw,
      himage, Finset.image_val_of_injOn hFinj.injOn, Multiset.map_map,
      SymmetricProductSpace.points_mk, Fin.univ_val_map]
    refine congrArg (fun f : Fin H.genus → H.Surface => (List.ofFn f : Multiset H.Surface))
      (funext fun i => ?_)
    simp only [Function.comp_apply, F]
    rcases e.symm i with j | b
    · rfl
    · fin_cases b <;> rfl
  · refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    rcases e.symm i with j | b
    · exact hcσ j
    · fin_cases b
      · exact h.continuous.1.comp_continuousOn hτ.continuousOn
      · exact h.continuous.1.comp_continuousOn (hτ.continuousOn.comp
          (continuousOn_const.div continuousOn_id fun z hz => hz.1)
          fun z hz => (hτ.neg_div_mem hz).1)
  · exact (continuousOn_atPoint w).comp ((continuous_eastPoint t).comp_continuousOn
      (hdc.mono fun z hz => hz.1)) (hre.comp himg)
  · rw [hdom]
    intro z hz
    have h1 : z ∈ closure (O ∩ {z : ℂ | 0 < z.im}) :=
      hOo.inter_closure ⟨hz.1, by rw [Complex.closure_setOfPred_lt_im]; exact hz.2⟩
    exact closure_minimal (((dense_univ.sdiff_finite hBad).open_subset_closure_inter
      (hOo.inter (isOpen_lt continuous_const Complex.continuous_im))).trans
        (closure_mono fun b (hb : b ∈ O ∩ {w : ℂ | 0 < w.im} ∩ (univ \ Bad)) =>
          show b ∈ (O ∩ {w : ℂ | 0 < w.im}) \ Bad from ⟨hb.1, hb.2.2⟩)) isClosed_closure h1

end IsDoubleSheet

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {J : H.StructureFamily}
  {x y : ℕ → H.Generator} {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : ∀ n, Set (X n)} {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}

/-- **The limiting entries of a double sheet on a semicircle.** -/
theorem exists_subseq_double {M : ℕ}
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}
    (h : IsLimitMap H J M w W B)
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H (Pm n) (Pp n) (u n) (v n) (w n)) (hg : 2 ≤ H.genus) {t R r : ℝ}
    (hr : 0 < r) (hR : R ≤ 1) (hrR : 3 * r ≤ R) {p q : ℕ → ℝ} {τ : ∀ n, ℂ → X n}
    {σ : ∀ n, Fin (H.genus - 2) → ℂ → X n} (hpq : ∀ n, p n < r ∧ q n < r)
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hτ : ∀ n, IsDoubleSheet (Pm n) (Pp n) (v n) t R (p n) (q n) (τ n))
    (hσ : ∀ n i, IsSheet (Pm n) (Pp n) (v n) t R (σ n i))
    (hinj : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => σ n i ζ)
    (hsep : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ z ∈ doubleDomain (p n) (q n) R,
      ∀ i, σ n i ζ ≠ τ n z)
    (hall : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pm n ∪ Pp n →
      v n a = eastPoint t ζ → (∃ z ∈ doubleDomain (p n) (q n) R,
        doubleCover (p n) (q n) z = ζ ∧ τ n z = a) ∨ ∃ i, σ n i ζ = a) :
    ∃ (φ : ℕ → ℕ) (U₁ U₂ : ℂ → H.Surface), StrictMono φ ∧
      ContinuousOn U₁ (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      ContinuousOn U₂ (sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      (∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im},
        U₁ z ∈ SymmetricProductSpace.points (W ((eastPoint t z).re, (eastPoint t z).im)) ∧
        U₂ z ∈ SymmetricProductSpace.points (W ((eastPoint t z).re, (eastPoint t z).im))) ∧
      ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im},
        Tendsto (fun a : ℕ × ℂ => u (φ a.1) (τ (φ a.1) a.2))
          (atTop ×ˢ 𝓝[sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}] z) (𝓝 (U₁ z)) ∧
        Tendsto (fun a : ℕ × ℂ => u (φ a.1)
            (τ (φ a.1) (-((p (φ a.1) * q (φ a.1) : ℝ) : ℂ) / a.2)))
          (atTop ×ˢ 𝓝[sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}] z) (𝓝 (U₂ z)) := by
  classical
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hSdef
  obtain ⟨N, eN, -, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  let : MetricSpace H.Surface := (hemb.isEmbedding).comapMetricSpace eN
  set e : Fin (H.genus - 2) ⊕ Fin 2 ≃ Fin H.genus := finSumFinEquiv.trans (finCongr (by omega))
  -- the semicircle as a segment
  set A : Set ℝ := Icc 0 π
  have : LocallyPathConnectedSpace A := (convex_Icc (0 : ℝ) π).locallyPathConnectedSpace
  have : Nonempty A := ⟨⟨0, left_mem_Icc.2 Real.pi_pos.le⟩⟩
  set c : ℝ → ℂ := fun s => (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)
  have hcc : Continuous c := by fun_prop
  have hcS : ∀ s ∈ A, c s ∈ S := fun s hs => by
    refine ⟨by simp [c, abs_of_pos hr], show (0 : ℝ) ≤ _ from ?_⟩
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)
  have hcinv : ∀ z ∈ S, (SectorPuncture.upperLog z).im ∈ A ∧
      c (SectorPuncture.upperLog z).im = z := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rwa [mem_sphere_zero_iff_norm.1 hz.1])
    refine ⟨SectorPuncture.upperLog_im_mem hz.2, ?_⟩
    conv_rhs => rw [← SectorPuncture.exp_upperLog hz0, ← Complex.re_add_im (SectorPuncture.upperLog z)]
    rw [Complex.exp_add, ← Complex.ofReal_exp, SectorPuncture.upperLog_re,
      mem_sphere_zero_iff_norm.1 hz.1, Real.exp_log hr]
  have hdom : ∀ n, S ⊆ doubleDomain (p n) (q n) R := fun n z hz => by
    obtain ⟨hp0, hq0⟩ := (hτ n).pos
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz.1
    refine ⟨norm_pos_iff.1 (hzn ▸ hr), hz.2, ?_⟩
    rw [mem_ball_zero_iff, doubleCover]
    have h1 : ‖((p n * q n : ℝ) : ℂ) / z‖ < r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hp0 hq0).le, hzn,
        div_lt_iff₀ hr]
      exact mul_lt_mul'' (hpq n).1 (hpq n).2 hp0.le hq0.le
    have h2 := norm_sub_le (z + ((q n - p n : ℝ) : ℂ)) (((p n * q n : ℝ) : ℂ) / z)
    have h3 := norm_add_le z ((q n - p n : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 : |q n - p n| < r := abs_sub_lt_iff.2 ⟨by linarith [(hpq n).2], by linarith [(hpq n).1]⟩
    linarith
  set Tn : ℕ → A → Fin H.genus → H.Surface := fun n s i => Sum.elim
    (fun j => u n (σ n j (doubleCover (p n) (q n) (c s))))
    ![u n (τ n (c s)), u n (τ n (-((p n * q n : ℝ) : ℂ) / c s))] (e.symm i) with hTn
  have hcA : ∀ n, MapsTo c A (doubleDomain (p n) (q n) R) := fun n s hs => hdom n (hcS s hs)
  have hdcA : ∀ n, ContinuousOn (fun s => doubleCover (p n) (q n) (c s)) A := fun n s hs =>
    ((hasDerivAt_doubleCover (hcA n hs).1).continuousAt.comp hcc.continuousAt).continuousWithinAt
  have himg : ∀ n, MapsTo (fun s => doubleCover (p n) (q n) (c s)) A
      (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) := fun n s hs =>
    ⟨(hcA n hs).2.2, doubleCover_im_nonneg (hτ n).pos.1.le (hτ n).pos.2.le (hcA n hs).2.1⟩
  have hTc : ∀ n, Continuous (Tn n) := fun n => continuous_pi fun i => by
    simp only [Tn]
    rcases e.symm i with j | b
    · exact (hc n).continuous.1.comp (((hσ n j).continuousOn.comp (hdcA n) (himg n)).domRestrict)
    · fin_cases b
      · exact (hc n).continuous.1.comp
          (((hτ n).continuousOn.comp hcc.continuousOn (hcA n)).domRestrict)
      · exact (hc n).continuous.1.comp (((hτ n).continuousOn.comp
          (continuousOn_const.div hcc.continuousOn fun s hs => (hcA n hs).1)
            fun s hs => ((hτ n).neg_div_mem (hcA n hs)).1).domRestrict)
  have hlim : ∀ s : A, Tendsto (fun a : ℕ × A => SymmetricProductSpace.mk (Tn a.1 a.2))
      (atTop ×ˢ 𝓝 s) (𝓝 (W ((eastPoint t (c s)).re, (eastPoint t (c s)).im))) := fun s => by
    have hre : ∀ n, ∀ s' : A,
        (eastPoint t (doubleCover (p n) (q n) (c s'))).re ∈ Icc (0 : ℝ) 1 := fun n s' =>
      eastPoint_mem_strip t ((mem_ball_zero_iff.1 (himg n s'.2).1).le.trans hR) (himg n s'.2).2
    have hs0 : c s ≠ 0 := (hcA 0 s.2).1
    have h1 : Tendsto (fun a : ℕ × A => doubleCover (p a.1) (q a.1) (c a.2)) (atTop ×ˢ 𝓝 s)
        (𝓝 (c s)) := by
      have hcs : Tendsto (fun a : ℕ × A => c a.2) (atTop ×ˢ 𝓝 s) (𝓝 (c s)) :=
        ((hcc.comp continuous_subtype_val).tendsto s).comp tendsto_snd
      have hp' := ((Complex.continuous_ofReal.tendsto 0).comp hp).comp
        (tendsto_fst (g := 𝓝 s))
      have hq' := ((Complex.continuous_ofReal.tendsto 0).comp hq).comp
        (tendsto_fst (g := 𝓝 s))
      have h2 := (hcs.add (hq'.sub hp')).sub ((hp'.mul hq').div hcs hs0)
      simp only [Complex.ofReal_zero, sub_zero, add_zero, mul_zero, zero_div] at h2
      refine h2.congr fun a => ?_
      simp [doubleCover]
    have h2 : Tendsto (fun a : ℕ × A => (a.1, eastPoint t (doubleCover (p a.1) (q a.1) (c a.2))))
        (atTop ×ˢ 𝓝 s) (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] (eastPoint t (c s))) :=
      tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨((continuous_eastPoint t).tendsto _).comp h1,
        Eventually.of_forall fun a => hre a.1 a.2⟩)
    have hre0 : (eastPoint t (c s)).re ∈ Icc (0 : ℝ) 1 := eastPoint_mem_strip t
      (by rw [mem_sphere_zero_iff_norm.1 (hcS s s.2).1]; linarith) (hcS s s.2).2
    exact ((h.tendsto_atPoint hre0).comp h2).congr fun a =>
      ((hτ a.1).mk_tuple (hc a.1) (hT a.1) hR (hσ a.1) (hinj a.1) (hsep a.1) (hall a.1) e
        (hcA a.1 a.2.2)).symm
  obtain ⟨φ, T₀, hφ, hT₀, hmk₀, hlim₀⟩ :=
    SymmetricProductSpace.exists_subseq_tendsto_ordering hTc hlim
  set arc : ℂ → A := fun z => if hz : (SectorPuncture.upperLog z).im ∈ A then ⟨_, hz⟩
    else Classical.arbitrary A
  have harc : ∀ z ∈ S, (arc z : ℝ) = (SectorPuncture.upperLog z).im ∧ c (arc z) =
    z := fun z hz => by
    simp only [arc, dif_pos (hcinv z hz).1, (hcinv z hz).2, and_self]
  have harcc : ∀ z ∈ S, Tendsto arc (𝓝[S] z) (𝓝 (arc z)) := fun z hz => by
    rw [tendsto_subtype_rng, (harc z hz).1]
    have hca : ContinuousAt (fun a => (SectorPuncture.upperLog a).im) z :=
      Complex.continuous_im.continuousAt.comp
        (SectorPuncture.differentiableAt_upperLog hz.2 (hdom 0 hz).1).continuousAt
    refine (hca.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha using (harc a ha).1.symm
  refine ⟨φ, fun z => T₀ (arc z) (e (Sum.inr 0)), fun z => T₀ (arc z) (e (Sum.inr 1)), hφ,
    fun z hz => (((continuous_apply _).comp hT₀).tendsto _).comp (harcc z hz),
    fun z hz => (((continuous_apply _).comp hT₀).tendsto _).comp (harcc z hz),
    fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : W ((eastPoint t z).re, (eastPoint t z).im) =
        SymmetricProductSpace.mk (T₀ (arc z)) := by
      rw [hmk₀, (harc z hz).2]
    rw [h1]
    exact ⟨SymmetricProductSpace.mem_points_mk.2 ⟨_, rfl⟩,
      SymmetricProductSpace.mem_points_mk.2 ⟨_, rfl⟩⟩
  · have h1 := (hlim₀ (arc z)).comp (tendsto_fst.prodMk ((harcc z hz).comp tendsto_snd) :
      Tendsto (fun a : ℕ × ℂ => (a.1, arc a.2)) (atTop ×ˢ 𝓝[S] z) (atTop ×ˢ 𝓝 (arc z)))
    have hev : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[S] z, c (arc a.2) = a.2 :=
      (Eventually.prod_inr (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[S] z, a ∈ S) _).mono
        fun a ha => (harc _ ha).2
    constructor
    · refine (((continuous_apply (e (Sum.inr 0))).tendsto _).comp h1).congr' ?_
      filter_upwards [hev] with a ha
      simp [Tn, ha]
    · refine (((continuous_apply (e (Sum.inr 1))).tendsto _).comp h1).congr' ?_
      filter_upwards [hev] with a ha
      simp [Tn, ha]

end BorderedFloer.Strips.East
