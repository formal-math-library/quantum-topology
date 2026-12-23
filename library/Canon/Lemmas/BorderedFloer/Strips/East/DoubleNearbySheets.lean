/-
The sheets of late curves where a branch value runs into a level.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSurface
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTuples
import Canon.Lemmas.BorderedFloer.Strips.East.NearbyIndex
import Canon.Lemmas.BorderedFloer.Strips.East.SheetChords
import Canon.Lemmas.BorderedFloer.Strips.Source.LevelHeights

/-!
# The sheets at a merged level

Let late curves near an embedded curve have near one height their punctures at that height moved a
little and one simple branch value tending to the point at that height.  Then they consist over a
half disc there of a double sheet and sheets that follow those of the curve, all but two; if two
punctures of the curve have chords that the late curves do not have at this height, these are
the two, and the double sheet can be oriented so that its outer root follows the first.

## Main results

* `BorderedFloer.Strips.East.IsDoubleSheet.swap`: the other orientation.
* `BorderedFloer.Strips.East.IsSheet.translate`: a sheet read at a nearby height.
* `BorderedFloer.Strips.IsEmbeddedApproximationOn.exists_merged_sheets`: the sheets.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] {Pm Pp : Set X} {v : X → ℂ} {t R p q : ℝ}

/-- **The other orientation of a double sheet.** -/
theorem IsDoubleSheet.swap {τ : ℂ → X} (hτ : IsDoubleSheet Pm Pp v t R p q τ) :
    IsDoubleSheet Pm Pp v t R p q (fun z => τ (-((p * q : ℝ) : ℂ) / z)) := by
  have hpq : ((p * q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos hτ.pos.1 hτ.pos.2).ne'
  have hinv : ∀ z : ℂ, z ≠ 0 →
      -((p * q : ℝ) : ℂ) / (-((p * q : ℝ) : ℂ) / z) = z := fun z hz => by
    field_simp
  refine ⟨hτ.pos, hτ.continuousOn.comp
    (continuousOn_const.div continuousOn_id fun z hz => hz.1)
    fun z hz => (hτ.neg_div_mem hz).1, fun z hz z' hz' e => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have e' := hτ.injOn (hτ.neg_div_mem hz).1 (hτ.neg_div_mem hz').1 e
    rw [← hinv z hz.1, e', hinv z' hz'.1]
  · obtain ⟨hmem, he⟩ := hτ.neg_div_mem hz
    exact he ▸ hτ.lifts _ hmem
  · filter_upwards [hτ.isolated _ (hτ.neg_div_mem hz).1] with a ha ζ hζ hv
    obtain ⟨z', hz', he, ha'⟩ := ha ζ hζ hv
    obtain ⟨hmem, he'⟩ := hτ.neg_div_mem hz'
    exact ⟨_, hmem, he'.trans he, by rw [hinv z' hz'.1, ha']⟩

/-- The other orientation exchanges the roots. -/
theorem neg_div_sheetRoot (hp : 0 < p) (hq : 0 < q) {w : ℂ} (hpw : p < ‖w‖ / 8)
    (hqw : q < ‖w‖ / 8) (b : Bool) :
    -((p * q : ℝ) : ℂ) / sheetRoot p q b w = sheetRoot p q (!b) w := by
  have hne := outerRoot_ne_zero (p := p) (q := q) (w := w) (by rwa [abs_of_pos hp])
    (by rwa [abs_of_pos hq])
  have hpq : ((p * q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hp hq).ne'
  cases b <;> simp only [sheetRoot, Bool.false_eq_true, if_false, if_true, Bool.not_false,
    Bool.not_true]
  field_simp

/-- A sheet at a nearby height is one at the height. -/
theorem IsSheet.translate {δ r : ℝ} {σ : ℂ → X} (hσ : IsSheet Pm Pp v (t + δ) R σ)
    (hr : r + |δ| ≤ R) : IsSheet Pm Pp v t r (fun ζ => σ (ζ - δ)) := by
  have hmem : MapsTo (fun ζ : ℂ => ζ - δ) (ball (0 : ℂ) r ∩ {ζ | 0 ≤ ζ.im})
      (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) := fun ζ hζ => by
    refine ⟨mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt ?_),
      show (0 : ℝ) ≤ (ζ - δ).im by simpa using hζ.2⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [mem_ball_zero_iff.1 hζ.1]
  have hpt : ∀ ζ : ℂ, eastPoint (t + δ) (ζ - δ) = eastPoint t ζ := fun ζ => by
    simp only [eastPoint]
    push_cast
    ring
  refine ⟨hσ.continuousOn.comp (by fun_prop) hmem, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · rw [← hpt ζ]
    exact hσ.lifts _ (hmem hζ)
  · filter_upwards [hσ.isolated _ (hmem hζ)] with q hq ζ' hζ' hv
    exact hq _ (hmem hζ') (by rw [hpt, hv])

/-- The completed projection is injective near a point of a sheet. -/
theorem IsSheet.isSimplePoint [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {E : Set X}
    {u : X → H.Surface} {σ : ℂ → X} (hσ : IsSheet Pm Pp v t R σ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) :
    DiscBranchedCover.IsSimplePoint (StripCover.completion v Pm Pp) (σ ζ) := by
  have := h.source.1
  have := h.source.2
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  refine ⟨σ '' Dsc ∩ (Pm ∪ Pp)ᶜ, inter_mem ?_
    (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds (hσ.lifts ζ hζ).1), ?_⟩
  · have := hσ.image_mem_nhds h.toIsCurveData hζ (univ_mem (f := 𝓝 ζ))
    rwa [univ_inter] at this
  · rintro _ ⟨⟨a, ha, rfl⟩, haP⟩ _ ⟨⟨b, hb, rfl⟩, hbP⟩ hab
    rw [StripCover.IsStripMap.completion_of_notMem haP,
      StripCover.IsStripMap.completion_of_notMem hbP] at hab
    have h1 := StripCover.toDisc_inj (h.isStripMap.strip _ haP) (h.isStripMap.strip _ hbP) hab
    rw [(hσ.lifts a ha).2, (hσ.lifts b hb).2] at h1
    rw [eastPoint_injective t h1]

end BorderedFloer.Strips.East

namespace BorderedFloer.Strips

open East

/-- Events along a filter cut down in the first coordinate. -/
private theorem eventually_prod_inf_iff {α β : Type*} {F : Filter α} {G : Filter β} {S : Set α}
    {P : α × β → Prop} :
    (∀ᶠ a in (F ⊓ 𝓟 S) ×ˢ G, P a) ↔ ∀ᶠ a in F ×ˢ G, a.1 ∈ S → P a := by
  rw [show (F ⊓ 𝓟 S) ×ˢ G = (F ×ˢ G) ⊓ 𝓟 (Prod.fst ⁻¹' S) by
    simp [Filter.prod_eq_inf, comap_principal, inf_right_comm], eventually_inf_principal]
  rfl

namespace IsEmbeddedApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The sheets at the merged level.** -/
theorem exists_merged_sheets
    (hA : IsEmbeddedApproximationOn H O J (fun _ => J) x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En
      un vn)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (D : DeformationData v ι κ) {bb : ℕ → D.Parameter} (hbb : Tendsto bb atTop (𝓝 0))
    {t R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, StripCover.toDisc (eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X} (hS : ∀ i, IsSheet Pm Pp v t R (S i))
    (hSi : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ)
    (hSall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp →
      v q = eastPoint t ζ → ∃ i, S i ζ = q)
    (hSE : ∀ i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, S i ζ ∈ E → ζ = 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hdef : ∀ᶠ n in atTop, ∀ i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      D.deform (bb n) (S i ζ) = eastPoint (t + δ n) ζ)
    {b : ℕ → ℂ} (hb : Tendsto b atTop (𝓝 0))
    (hlate : ∀ᶠ n in atTop, 0 < (b n).im ∧
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t + δ n) (b n)}.ncard + 1 = H.genus ∧
      ∀ ζ : ℂ, ‖ζ‖ < R → 0 ≤ ζ.im → ζ ≠ b n →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t + δ n) ζ}.ncard = H.genus)
    (hheight : ∀ᶠ n in atTop, ∀ q ∈ En n, |(vn n q).im - t| < R →
      vn n q = 1 + (t + δ n : ℝ) * Complex.I)
    {π : Bool → Fin H.genus} (hπ : π true ≠ π false)
    (hfresh : ∀ l, ∃ c, S (π l) 0 ∈ E ∧ H.HasChord u (S (π l) 0) c ∧
      ∀ᶠ n in atTop, ∀ q ∈ En n, vn n q = 1 + (t + δ n : ℝ) * Complex.I →
        ¬ H.HasChord (un n) q c) :
    ∃ (p q : ℕ → ℝ) (τ : ∀ n, ℂ → Xn n) (σ : ∀ n, Fin H.genus → ℂ → Xn n),
      Tendsto p atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, IsDoubleSheet (Pmn n) (Ppn n) (vn n) (t + δ n) R (p n) (q n) (τ n) ∧
        (∀ i ∉ range π, IsSheet (Pmn n) (Ppn n) (vn n) (t + δ n) R (σ n i)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
          InjOn (fun i => σ n i ζ) (range π)ᶜ) ∧
        (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ z ∈ doubleDomain (p n) (q n) R,
          ∀ i ∉ range π, σ n i ζ ≠ τ n z) ∧
        ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pmn n ∪ Ppn n →
          vn n a = eastPoint (t + δ n) ζ →
            (∃ z ∈ doubleDomain (p n) (q n) R, doubleCover (p n) (q n) z = ζ ∧ τ n z = a) ∨
              ∃ i ∉ range π, σ n i ζ = a) ∧
      (∀ i ∉ range π, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (σ a.1 i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S i ζ)))) ∧
      ∀ l, ∀ ζ ∈ (ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}) \ {0},
        Tendsto (fun a : ℕ × ℂ => un a.1 (τ a.1 (sheetRoot (p a.1) (q a.1) l a.2)))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S (π l) ζ))) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hsc := hA.curve
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
  -- the double sheet and the others
  set P : ∀ n, ℝ → ℝ → (ℂ → Xn n) → (Fin (H.genus - 2) → ℂ → Xn n) → Prop := fun n p q τ σ =>
    b n = ⟨q - p, 2 * √(p * q)⟩ ∧ IsDoubleSheet (Pmn n) (Ppn n) (vn n) (t + δ n) R p q τ ∧
      (∀ j, IsSheet (Pmn n) (Ppn n) (vn n) (t + δ n) R (σ j)) ∧
      (∀ ζ ∈ Dsc, Function.Injective fun j => σ j ζ) ∧
      (∀ ζ ∈ Dsc, ∀ z ∈ doubleDomain p q R, ∀ j, σ j ζ ≠ τ z) ∧
      ∀ ζ ∈ Dsc, ∀ a, a ∉ Pmn n ∪ Ppn n → vn n a = eastPoint (t + δ n) ζ →
        (∃ z ∈ doubleDomain p q R, doubleCover p q z = ζ ∧ τ z = a) ∨ ∃ j, σ j ζ = a
  have hex : ∀ᶠ n in atTop, ∃ p q τ σ, P n p q τ σ := by
    filter_upwards [hlate, hb.eventually (ball_mem_nhds (0 : ℂ) hR)] with n ⟨hi, h1, hfull⟩ hbn
    exact exists_double_sheet (hA.curves n) hR1 hbn hi
      (fun ζ hζ => hfull ζ (mem_ball_zero_iff.1 hζ.1) hζ.2) h1
  have hne : ∀ n, Nonempty (Xn n) := fun n => hA.nonempty_source n (S (π true) 0)
  choose! p q τ₀ σ₀ hP using fun n (h : ∃ p q τ σ, P n p q τ σ) => h
  have hP' : ∀ᶠ n in atTop, P n (p n) (q n) (τ₀ n) (σ₀ n) := hex.mono hP
  have hpqb : ∀ᶠ n in atTop, 0 < p n ∧ 0 < q n ∧ p n + q n = ‖b n‖ :=
    hP'.mono fun n ⟨hbpq, hτ, _⟩ => ⟨hτ.pos.1, hτ.pos.2, by
      rw [hbpq, Complex.norm_def, Complex.normSq_mk,
        show (q n - p n) * (q n - p n) + 2 * √(p n * q n) * (2 * √(p n * q n)) =
          (p n + q n) * (p n + q n) by
          linear_combination 4 * Real.mul_self_sqrt (mul_pos hτ.pos.1 hτ.pos.2).le,
        Real.sqrt_mul_self (add_pos hτ.pos.1 hτ.pos.2).le]⟩
  have hb0 := tendsto_zero_iff_norm_tendsto_zero.1 hb
  have hp : Tendsto p atTop (𝓝 0) :=
    squeeze_zero' (hpqb.mono fun n h =>
      h.1.le) (hpqb.mono fun n h => by linarith [h.2.1, h.2.2]) hb0
  have hq : Tendsto q atTop (𝓝 0) :=
    squeeze_zero' (hpqb.mono fun n h =>
      h.2.1.le) (hpqb.mono fun n h => by linarith [h.1, h.2.2]) hb0
  have hsmall : ∀ ρ > 0, ∀ᶠ n in atTop, p n < ρ / 8 ∧ q n < ρ / 8 := fun ρ hρ =>
    (hp.eventually (gt_mem_nhds (by linarith))).and (hq.eventually (gt_mem_nhds (by linarith)))
  -- the roots are parameters of the double sheet
  have hroot : ∀ n, P n (p n) (q n) (τ₀ n) (σ₀ n) → ∀ ζ ∈ Dsc, p n < ‖ζ‖ / 8 → q n < ‖ζ‖ / 8 →
      ∀ l, sheetRoot (p n) (q n) l ζ ∈ doubleDomain (p n) (q n) R ∧
        doubleCover (p n) (q n) (sheetRoot (p n) (q n) l ζ) = ζ := fun n hn ζ hζ h1 h2 l => by
    obtain ⟨hi, hne', he, -⟩ := sheetRoot_spec hn.2.1.pos.1 hn.2.1.pos.2 h1 h2 hζ.2 l
    exact ⟨⟨hne', hi, by rw [he]; exact hζ.1⟩, he⟩
  -- the sections and their indices
  set γ : Fin (H.genus - 2) ⊕ Bool → ∀ n, ℂ → Xn n := fun a n ζ =>
    a.elim (fun j => σ₀ n j ζ) fun l => τ₀ n (sheetRoot (p n) (q n) l ζ)
  have hγ : ∀ a, ∀ L : Set ℂ, IsCompact L → L ⊆ Dsc \ {0} → ∀ᶠ n in atTop,
      ContinuousOn (γ a n) L ∧ ∀ ζ ∈ L,
        γ a n ζ ∉ Pmn n ∪ Ppn n ∧ vn n (γ a n ζ) = eastPoint (t + δ n) ζ := by
    intro a L hL hsub
    obtain ⟨ρ, hρ, hρL⟩ : ∃ ρ > 0, ∀ ζ ∈ L, ρ ≤ ‖ζ‖ := by
      rcases L.eq_empty_or_nonempty with rfl | hne'
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨ζ, hζ, hmin⟩ := hL.exists_isMinOn hne' continuous_norm.continuousOn
        exact ⟨‖ζ‖, norm_pos_iff.2 (hsub hζ).2, fun z hz => hmin hz⟩
    filter_upwards [hP', hsmall ρ hρ] with n hn ⟨hpn, hqn⟩
    have hbound : ∀ ζ ∈ L, p n < ‖ζ‖ / 8 ∧ q n < ‖ζ‖ / 8 := fun ζ hζ =>
      ⟨by linarith [hρL ζ hζ], by linarith [hρL ζ hζ]⟩
    rcases a with j | l
    · exact ⟨(hn.2.2.1 j).continuousOn.mono fun ζ hζ => (hsub hζ).1,
        fun ζ hζ => (hn.2.2.1 j).lifts ζ (hsub hζ).1⟩
    · refine ⟨hn.2.1.continuousOn.comp (fun ζ hζ => (continuousAt_sheetRoot hn.2.1.pos.1
        hn.2.1.pos.2 (hbound ζ hζ).1 (hbound ζ hζ).2 l).continuousWithinAt)
        fun ζ hζ => (hroot n hn ζ (hsub hζ).1 (hbound ζ hζ).1 (hbound ζ hζ).2 l).1, fun ζ hζ => ?_⟩
      obtain ⟨hd, he⟩ := hroot n hn ζ (hsub hζ).1 (hbound ζ hζ).1 (hbound ζ hζ).2 l
      obtain ⟨hP₁, hv₁⟩ := hn.2.1.lifts _ hd
      exact ⟨hP₁, hv₁.trans (by rw [he])⟩
  have hsep : ∀ i, ∀ ζ ∈ Dsc, ζ ≠ 0 → ∀ q, StripCover.completion v Pm Pp q =
      StripCover.completion v Pm Pp (S i ζ) → u q = u (S i ζ) → q = S i ζ :=
    fun i ζ hζ hne' q hf hu =>
      (eq_of_completion_eq hA.embedded hu.symm hf.symm fun hE => hne' (hSE i ζ hζ hE)).symm
  have hdist : ∀ ζ ∈ Dsc \ {0}, Function.Injective fun i => u (S i ζ) :=
    fun ζ ⟨hζ, hne'⟩ i l hu => hSi ζ hζ (hsep l ζ hζ hne' _ (by
      rw [StripCover.IsStripMap.completion_of_notMem ((hS i).lifts ζ hζ).1,
        StripCover.IsStripMap.completion_of_notMem ((hS l).lifts ζ hζ).1,
        ((hS i).lifts ζ hζ).2, ((hS l).lifts ζ hζ).2]) hu)
  choose idx hidx using fun a =>
    hA.toIsApproximationOn.exists_sheet_index hR1 hδ hO hSall hR hS hdist (hγ a)
  set ζ₀ : ℂ := (R / 2 : ℝ) * Complex.I
  have hζ₀ : ζ₀ ∈ Dsc \ {0} :=
    ⟨⟨by simp [ζ₀, abs_of_pos hR, hR], show (0 : ℝ) ≤ ζ₀.im by simp [ζ₀]; linarith⟩,
      by simp [ζ₀, hR.ne']⟩
  have hidxne : ∀ a a', a ≠ a' → ∀ᶠ n in atTop, idx a n ≠ idx a' n := by
    intro a a' haa
    refine hA.toIsApproximationOn.eventually_index_ne hR1 hO hS D hbb (γ := γ a) (γ' := γ a')
      hζ₀.1 (fun i => hdef.mono fun n hn => hn i ζ₀ hζ₀.1)
      (fun i => (hS i).isSimplePoint hsc hζ₀.1) (fun i => hsep i ζ₀ hζ₀.1 hζ₀.2) ?_
      (fun i => (hidx a i ζ₀ hζ₀).comp
        (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hζ₀.1))))
      fun i => (hidx a' i ζ₀ hζ₀).comp
        (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hζ₀.1)))
    filter_upwards [hγ a _ isCompact_singleton (singleton_subset_iff.2 hζ₀),
      hγ a' _ isCompact_singleton (singleton_subset_iff.2 hζ₀), hP',
      hsmall ‖ζ₀‖ (norm_pos_iff.2 hζ₀.2)] with n hn hn' hPn ⟨hp₀, hq₀⟩
    refine ⟨hn.2 ζ₀ rfl, hn'.2 ζ₀ rfl, fun e => haa ?_⟩
    have hr := hroot n hPn ζ₀ hζ₀.1 hp₀ hq₀
    rcases a with j | l <;> rcases a' with j' | l' <;>
      simp only [γ, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg _ (hPn.2.2.2.1 ζ₀ hζ₀.1 e)
    · exact absurd e (hPn.2.2.2.2.1 ζ₀ hζ₀.1 _ (hr l').1 j)
    · exact absurd e.symm (hPn.2.2.2.2.1 ζ₀ hζ₀.1 _ (hr l).1 j')
    · have h1 := hPn.2.1.injOn (hr l).1 (hr l').1 e
      have h2 := (sheetRoot_spec hPn.2.1.pos.1 hPn.2.1.pos.2 hp₀ hq₀ hζ₀.1.2 l).2.2.2
      rw [h1, (sheetRoot_spec hPn.2.1.pos.1 hPn.2.1.pos.2 hp₀ hq₀ hζ₀.1.2 l').2.2.2] at h2
      exact congrArg _ h2.symm
  -- the pair is not among the sheets
  have hpair : ∀ l, ∀ᶠ n in atTop, ∀ j, idx (.inl j) n ≠ π l := by
    intro l
    refine eventually_all.2 fun j => by_contra fun hcon => ?_
    obtain ⟨c, hcE, hch, hno⟩ := hfresh l
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
      ((hP'.and (hheight.and hno)).and (Metric.tendsto_nhds.1 hδ (R / 4) (by linarith))))
    have hφi : ∀ m, idx (.inl j) (φ m) = π l := fun m => not_not.1 (hφ' m).1
    have hδφ : ∀ m, |δ (φ m)| < R / 4 := fun m => by simpa using (hφ' m).2.2
    set F : Filter ℕ := atTop ⊓ 𝓟 {n | idx (.inl j) n = π l}
    have hφF : Tendsto φ atTop F :=
      tendsto_inf.2 ⟨hφ.tendsto_atTop, tendsto_principal.2 (.of_forall hφi)⟩
    have hlimall : ∀ ζ ∈ Dsc, Tendsto (fun a : ℕ × ℂ => un a.1 (γ (.inl j) a.1 a.2))
        (F ×ˢ 𝓝[Dsc] ζ) (𝓝 (u (S (π l) ζ))) := fun ζ hζ => by
      rcases eq_or_ne ζ 0 with rfl | hne'
      · exact hA.toIsApproximationOn.tendsto_at_centre hR1 hδ hO hSall hR hS inf_le_left
          ((hP'.mono fun n hn => (⟨(hn.2.2.1 j).continuousOn, (hn.2.2.1 j).lifts⟩ :
            ContinuousOn (γ (.inl j) n) Dsc ∧ ∀ ζ ∈ Dsc, γ (.inl j) n ζ ∉ Pmn n ∪ Ppn n ∧
              vn n (γ (.inl j) n ζ) = eastPoint (t + δ n) ζ)).filter_mono inf_le_left)
          fun z hz => hidx _ _ z hz
      · exact hidx _ _ ζ ⟨hζ, hne'⟩
    have hsub : ball (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im} ⊆ Dsc :=
      inter_subset_inter_left _ (ball_subset_ball (by linarith))
    have hlimσ : ∀ ζ ∈ ball (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un (φ a.1) (σ₀ (φ a.1) j (a.2 - δ (φ a.1))))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S (π l) ζ))) := by
      intro ζ hζ
      have hto : Tendsto (fun a : ℕ × ℂ => (φ a.1, a.2 - (δ (φ a.1) : ℂ)))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (F ×ˢ 𝓝[Dsc] ζ) := by
        refine (hφF.comp tendsto_fst).prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h1 := (tendsto_snd (f := (atTop : Filter ℕ))
            (g := 𝓝[ball (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ)).mono_right nhdsWithin_le_nhds
          have h2 := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
            ((hδ.comp hφ.tendsto_atTop).comp (tendsto_fst (f := (atTop : Filter ℕ))
              (g := 𝓝[ball (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ)))
          simpa using h1.sub h2
        · filter_upwards [tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ))] with a ha
          refine ⟨mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt ?_),
            show (0 : ℝ) ≤ (a.2 - (δ (φ a.1) : ℂ)).im by simpa using ha.2⟩
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith [mem_ball_zero_iff.1 ha.1, hδφ a.1]
      exact (hlimall ζ (hsub hζ)).comp hto
    have hEσ : ∀ ε > 0, ∀ᶠ m in atTop, ∀ s : ℝ, |s| < R / 2 →
        σ₀ (φ m) j (s - δ (φ m)) ∈ En (φ m) → |s| < ε := by
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.1 (hδ.comp hφ.tendsto_atTop) ε hε)] with m hm s hs hE
      have hmem : (s - δ (φ m) : ℂ) ∈ Dsc := by
        rw [show (s - δ (φ m) : ℂ) = ((s - δ (φ m) : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_mem_halfDisc (by linarith [abs_sub s (δ (φ m)), hδφ m])
      have him := congrArg Complex.im (((hφ' m).2.1.1.2.2.1 j).lifts _ hmem).2
      simp only [eastPoint_im, Complex.sub_re, Complex.ofReal_re] at him
      have hh := congrArg Complex.im ((hφ' m).2.1.2.1 _ hE (by
        rw [him, show t + δ (φ m) + (s - δ (φ m)) - t = s by ring]
        linarith [abs_nonneg s]))
      rw [him] at hh
      simp at hh
      rw [show s = δ (φ m) by linarith]
      simpa using hm
    obtain ⟨ψ, r, m, c', qq, -, hr, hrR, hqq, -, hiff, hch', -⟩ :=
      exists_sheet_chords (X := fun m => Xn (φ m)) (u := fun m => un (φ m))
        (v := fun m => vn (φ m)) (σ := fun m ζ => σ₀ (φ m) j (ζ - δ (φ m)))
        (fun m => hA.curves (φ m)) hsc (half_pos hR) (by linarith)
        (fun m => ((hφ' m).2.1.1.2.2.1 j).translate (by linarith [hδφ m]))
        ((hS (π l)).mono (by linarith)) (fun ζ hζ => hSE (π l) ζ (hsub hζ))
        hlimσ hEσ hV (fun s hs a ha e => (hJ.2 s hs).2 a ha e)
    have hm : 0 < m := hiff.1 hcE
    obtain ⟨hmono, hqj, -⟩ := hqq 0
    set n := φ (ψ 0)
    have hat : ∀ i, qq 0 i = δ n ∧
        vn n (σ₀ n j (qq 0 i - δ n : ℂ)) = 1 + (t + δ n : ℝ) * Complex.I ∧
        σ₀ n j (qq 0 i - δ n : ℂ) ∈ En n := fun i => by
      obtain ⟨hqr, hqc⟩ := hqj i
      have hE : σ₀ n j (qq 0 i - δ n : ℂ) ∈ En n := ((hqq 0).2.2 _ hqr).2 ⟨i, rfl⟩
      have hmem : (qq 0 i - δ n : ℂ) ∈ Dsc := by
        rw [show (qq 0 i - δ n : ℂ) = ((qq 0 i - δ n : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_mem_halfDisc (by linarith [abs_sub (qq 0 i) (δ n), hδφ (ψ 0)])
      have hv := (((hφ' (ψ 0)).2.1.1.2.2.1 j).lifts _ hmem).2
      have him := congrArg Complex.im hv
      simp only [eastPoint_im, Complex.sub_re, Complex.ofReal_re] at him
      have hh := (hφ' (ψ 0)).2.1.2.1 _ hE (by
        rw [him, show t + δ n + (qq 0 i - δ n) - t = qq 0 i by ring]
        linarith [abs_nonneg (qq 0 i)])
      refine ⟨?_, hh, hE⟩
      have him' := congrArg Complex.im hh
      rw [him] at him'
      simp at him'
      linarith
    have hm1 : m - 1 = 0 := by
      by_contra hm'
      have := hmono (show (⟨0, hm⟩ : Fin m) < ⟨1, by omega⟩ from Fin.mk_lt_mk.2 zero_lt_one)
      rw [(hat _).1, (hat _).1] at this
      exact lt_irrefl _ this
    have hlast : (⟨m - 1, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hm1
    have hcc : c' ⟨0, hm⟩ = c := hsc.eq_of_hasChord (by simpa [hlast] using hch' hm) hch
    exact (hφ' (ψ 0)).2.1.2.2 _ (hat ⟨0, hm⟩).2.2 (hat ⟨0, hm⟩).2.1
      (hcc ▸ (hqj ⟨0, hm⟩).2)
  -- so the indices are all, and the roots those of the pair
  have hgood : ∀ᶠ n in atTop, Function.Bijective (fun a => idx a n) ∧
      ((∀ l, idx (.inr l) n = π l) ∨ ∀ l, idx (.inr l) n = π !l) := by
    have hne' : ∀ᶠ n in atTop, ∀ a a', a ≠ a' → idx a n ≠ idx a' n :=
      eventually_all.2 fun a => eventually_all.2 fun a' => by
        by_cases h : a = a'
        · exact .of_forall fun n h' => absurd h h'
        · exact (hidxne a a' h).mono fun n hn _ => hn
    filter_upwards [hne', eventually_all.2 hpair] with n hn hpn
    have hinj : Function.Injective (fun a => idx a n) := fun a a' he =>
      by_contra fun h => hn a a' h he
    have h2 : 2 ≤ H.genus := by
      have := Finset.card_le_univ ({π true, π false} : Finset (Fin H.genus))
      rwa [Finset.card_pair hπ, Fintype.card_fin] at this
    have hbij : Function.Bijective (fun a => idx a n) :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp; omega⟩
    refine ⟨hbij, ?_⟩
    have hsome : ∀ l, ∃ l', idx (.inr l') n = π l := fun l => by
      obtain ⟨a | l', ha⟩ := hbij.2 (π l)
      · exact absurd ha (hpn l a)
      · exact ⟨l', ha⟩
    obtain ⟨l₁, h₁⟩ := hsome true
    obtain ⟨l₂, h₂⟩ := hsome false
    cases l₁ <;> cases l₂
    · exact absurd (h₁.symm.trans h₂) hπ
    · exact .inr fun l => by cases l <;> assumption
    · exact .inl fun l => by cases l <;> assumption
    · exact absurd (h₁.symm.trans h₂) hπ
  set Str : Set ℕ := {n | ∀ l, idx (.inr l) n = π l}
  set τ : ∀ n, ℂ → Xn n := fun n =>
    if n ∈ Str then τ₀ n else fun z => τ₀ n (-((p n * q n : ℝ) : ℂ) / z)
  set σ : ∀ n, Fin H.genus → ℂ → Xn n := fun n i ζ =>
    if h : ∃ j, idx (.inl j) n = i then σ₀ n h.choose ζ else (hne n).some
  have hall' : ∀ᶠ n in atTop, P n (p n) (q n) (τ₀ n) (σ₀ n) ∧
      Function.Bijective (fun a => idx a n) ∧
      (∀ i, i ∉ range π ↔ ∃ j, idx (.inl j) n = i) ∧
      ∀ j, σ n (idx (.inl j) n) = σ₀ n j := by
    filter_upwards [hP', hgood] with n hn ⟨hbij, horient⟩
    refine ⟨hn, hbij, fun i => ⟨fun hi => ?_, ?_⟩, fun j => ?_⟩
    · obtain ⟨a | l, ha⟩ := hbij.2 i
      · exact ⟨a, ha⟩
      · exact absurd (horient.elim (fun h => ⟨l, (h l).symm.trans ha⟩)
          fun h => ⟨!l, (h l).symm.trans ha⟩) hi
    · rintro ⟨j, rfl⟩ ⟨l, hl⟩
      rcases horient with h | h
      · exact Sum.inl_ne_inr (hbij.1 (show idx (.inl j) n = idx (.inr l) n by rw [h, hl]))
      · exact Sum.inl_ne_inr (hbij.1 (show idx (.inl j) n = idx (.inr (!l)) n by
          rw [h, Bool.not_not, hl]))
    · have hex' : ∃ j', idx (.inl j') n = idx (.inl j) n := ⟨j, rfl⟩
      funext ζ
      simp only [σ, dif_pos hex']
      rw [Sum.inl_injective (hbij.1 hex'.choose_spec)]
  refine ⟨p, q, τ, σ, hp, hq, ?_, fun i hi ζ hζ => ?_, fun l ζ hζ => ?_⟩
  · filter_upwards [hall'] with n ⟨⟨_, hτ, hσ, hinj, hsepn, halln⟩, _, hrange, hσeq⟩
    have hτ' : IsDoubleSheet (Pmn n) (Ppn n) (vn n) (t + δ n) R (p n) (q n) (τ n) := by
      simp only [τ]; split_ifs
      exacts [hτ, hτ.swap]
    refine ⟨hτ', fun i hi => ?_, fun ζ hζ i hi i' hi' he => ?_, fun ζ hζ z hz i hi => ?_,
      fun ζ hζ a haP hav => ?_⟩
    · obtain ⟨j, rfl⟩ := (hrange i).1 hi
      exact hσeq j ▸ hσ j
    · obtain ⟨j, rfl⟩ := (hrange i).1 hi
      obtain ⟨j', rfl⟩ := (hrange i').1 hi'
      simp only [hσeq] at he
      rw [hinj ζ hζ he]
    · obtain ⟨j, rfl⟩ := (hrange i).1 hi
      rw [hσeq j]
      simp only [τ]; split_ifs
      exacts [hsepn ζ hζ z hz j, hsepn ζ hζ _ (hτ.neg_div_mem hz).1 j]
    · rcases halln ζ hζ a haP hav with ⟨z, hz, he, ha⟩ | ⟨j, hj⟩
      · refine .inl ?_
        simp only [τ]; split_ifs
        · exact ⟨z, hz, he, ha⟩
        · obtain ⟨hmem, he'⟩ := hτ.neg_div_mem hz
          refine ⟨_, hmem, he'.trans he, ?_⟩
          have hz0 := hz.1
          have hpq : ((p n * q n : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (mul_pos hτ.pos.1 hτ.pos.2).ne'
          beta_reduce
          rw [show -((p n * q n : ℝ) : ℂ) / (-((p n * q n : ℝ) : ℂ) / z) = z by field_simp, ha]
      · exact .inr ⟨_, (hrange _).2 ⟨j, rfl⟩, by rw [hσeq j]; exact hj⟩
  · refine tendsto_def.2 fun M hM => ?_
    have key : ∀ j, ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] ζ,
        idx (.inl j) a.1 = i → un a.1 (σ₀ a.1 j a.2) ∈ M := fun j => by
      refine eventually_prod_inf_iff.1 (Tendsto.eventually
        (f := fun a : ℕ × ℂ => un a.1 (σ₀ a.1 j a.2))
        (l₁ := (atTop ⊓ 𝓟 {n | idx (.inl j) n = i}) ×ˢ 𝓝[Dsc] ζ) (p := fun z => z ∈ M) ?_ hM)
      rcases eq_or_ne ζ 0 with rfl | hne'
      · exact hA.toIsApproximationOn.tendsto_at_centre hR1 hδ hO hSall hR hS
          (γ := γ (.inl j)) inf_le_left
          ((hP'.mono fun n hn => (⟨(hn.2.2.1 j).continuousOn, (hn.2.2.1 j).lifts⟩ :
            ContinuousOn (γ (.inl j) n) Dsc ∧ ∀ ζ ∈ Dsc, γ (.inl j) n ζ ∉ Pmn n ∪ Ppn n ∧
              vn n (γ (.inl j) n ζ) = eastPoint (t + δ n) ζ)).filter_mono inf_le_left)
          fun z hz => hidx _ _ z hz
      · exact hidx (.inl j) i ζ ⟨hζ, hne'⟩
    filter_upwards [eventually_all.2 key, tendsto_fst.eventually hall']
      with a ha ⟨_, _, hrange, hσeq⟩
    obtain ⟨j, hj⟩ := (hrange i).1 hi
    show un a.1 (σ a.1 i a.2) ∈ M
    rw [← hj, hσeq j]
    exact ha j hj
  · refine tendsto_def.2 fun M hM => ?_
    have key : ∀ l', ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝[Dsc] ζ, idx (.inr l') a.1 = π l →
        un a.1 (τ₀ a.1 (sheetRoot (p a.1) (q a.1) l' a.2)) ∈ M := fun l' =>
      eventually_prod_inf_iff.1 ((hidx (.inr l') (π l) ζ hζ).eventually hM)
    have hρ : (0 : ℝ) < ‖ζ‖ / 2 := half_pos (norm_pos_iff.2 hζ.2)
    filter_upwards [eventually_all.2 key, tendsto_fst.eventually (hgood.and (hpqb.and
      (hsmall _ hρ))), tendsto_snd.eventually (nhdsWithin_le_nhds (ball_mem_nhds ζ hρ))]
      with a ha ⟨⟨_, horient⟩, ⟨hp0, hq0, _⟩, hpn, hqn⟩ haζ
    have hbig : ‖ζ‖ / 2 < ‖a.2‖ := by
      linarith [norm_le_norm_add_norm_sub' ζ a.2, mem_ball_iff_norm'.1 haζ]
    show un a.1 (τ a.1 (sheetRoot (p a.1) (q a.1) l a.2)) ∈ M
    simp only [τ]
    split_ifs with hs
    · exact ha l (hs l)
    · have hsw := horient.resolve_left hs
      beta_reduce
      rw [neg_div_sheetRoot hp0 hq0 (by linarith) (by linarith)]
      exact ha (!l) (by rw [hsw, Bool.not_not])

end IsEmbeddedApproximationOn

end BorderedFloer.Strips
