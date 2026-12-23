/-
The punctures at east infinity of nearby curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation

/-!
# The heights of nearby levels

On a sheet through a puncture at east infinity the two sides of the edge go to two rays of the
arcs, so the edge of a nearby sheet passes through the puncture nearby.  The nearby curves have as
many punctures and as many levels, so these are all their punctures, one on each sheet and at one
height for each level, and the heights converge.

## Main results

* `BorderedFloer.Strips.exists_eq_puncture_of_rays`: between two rays lies the puncture.
* `BorderedFloer.Strips.IsSimpleCurve.exists_levelShifts`: one height for each level.
* `BorderedFloer.Strips.exists_shifts_of_sheets`: the heights on given sheets.
* `BorderedFloer.Strips.IsApproximation.exists_levelHeights`: the heights.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- The direction of a point in the chart at the puncture. -/
def endDirection (a : H.Surface) : ℂ :=
  H.endChart a / (‖H.endChart a‖ : ℂ)

/-- The direction of an exponential. -/
theorem exp_div_norm (w : ℂ) :
    Complex.exp w / (‖Complex.exp w‖ : ℂ) = Complex.exp ((w.im : ℂ) * Complex.I) := by
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp

/-- The direction is continuous off the puncture. -/
theorem continuousAt_endDirection {a : H.Surface} (ha : a ∈ H.endChart.source)
    (hne : a ≠ H.puncture) : ContinuousAt (endDirection H) a := by
  have h0 : H.endChart a ≠ 0 := fun h =>
    hne (H.endChart.injOn ha H.endChart_spec.1 (h.trans H.endChart_spec.2.1.symm))
  exact (H.endChart.continuousAt ha).div
    (Complex.continuous_ofReal.continuousAt.comp (H.endChart.continuousAt ha).norm)
    (by simpa using h0)

/-- On the α-curves off the puncture the direction is that of the end of an arc. -/
theorem endDirection_mem_range {a : H.Surface} (ha : a ∈ H.endChart.source)
    (hne : a ≠ H.puncture) (hA : a ∈ H.alphaSet) :
    endDirection H a ∈ range fun p => Complex.exp ((H.angle p : ℂ) * Complex.I) := by
  obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves ha hne (.inl hA)
  have h0 : (‖H.endChart a‖ : ℂ) ≠ 0 := by
    simpa using fun h => hne (H.endChart.injOn ha H.endChart_spec.1
      (h.trans H.endChart_spec.2.1.symm))
  refine ⟨p, ?_⟩
  show _ = H.endChart a / (‖H.endChart a‖ : ℂ)
  nth_rewrite 1 [hp]
  rw [mul_div_cancel_left₀ _ h0]

/-- Different ends have different directions. -/
theorem injective_exp_angle :
    Function.Injective fun p => Complex.exp ((H.angle p : ℂ) * Complex.I) := fun p _ h =>
  H.angle_spec.1.injective
    (EastInfinity.eq_angle_of_exp_eq ⟨(H.angle_spec.2 p).1, (H.angle_spec.2 p).2.le⟩ h)

/-- **Between two rays lies the puncture.** A path in the chart at the puncture along the α-curves
whose ends have different directions passes through the puncture. -/
theorem exists_eq_puncture_of_rays {γ : ℝ → H.Surface} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b))
    (hmem : ∀ s ∈ Icc a b, γ s ∈ H.endChart.source ∧ γ s ∈ H.alphaSet)
    (hdir : endDirection H (γ a) ≠ endDirection H (γ b)) :
    ∃ s ∈ Icc a b, γ s = H.puncture := by
  by_contra hcon
  push Not at hcon
  refine hdir ?_
  have hfin : (range fun p => Complex.exp ((H.angle p : ℂ) * Complex.I)).Finite := finite_range _
  refine isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete
    (f := fun s => endDirection H (γ s)) ?_ (fun s hs => ?_)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  · exact fun s hs => (continuousAt_endDirection (hmem s hs).1 (hcon s hs)).comp_continuousWithinAt
      (hγ s hs)
  · exact endDirection_mem_range (hmem s hs).1 (hcon s hs) (hmem s hs).2

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- The real points of a half disc. -/
theorem ofReal_mem_halfDisc {R s : ℝ} (hs : |s| < R) :
    (s : ℂ) ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} :=
  ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩

/-- Points of a sheet over the axis are on the α-curves. -/
theorem mem_alphaSet_of_isSheet (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {t R : ℝ} (hR : R ≤ 1)
    {σ : ℂ → X} (hσ : East.IsSheet Pm Pp v t R σ) {s : ℝ} (hs : |s| < R) :
    u (σ s) ∈ H.alphaSet := by
  have hD := ofReal_mem_halfDisc hs
  by_cases hE : σ s ∈ E
  · rw [(h.eq_puncture_iff _).2 hE]
    exact .inl (.inl rfl)
  obtain ⟨hP, hv⟩ := hσ.lifts _ hD
  rcases h.boundary _ ⟨(hσ.mem_boundary_iff h.toIsCurveData hR hD).2 (Complex.ofReal_im s),
    fun h' => h'.elim hP hE⟩ with h' | h'
  · exact h'.2
  · rw [hv, East.eastPoint_re, Complex.ofReal_im] at h'
    norm_num at h'

/-- A simple curve has as many punctures at east infinity as chords. -/
theorem IsSimpleCurve.ncard_punctures (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    E.ncard = (ρs.map Finset.card).sum := by
  classical
  obtain ⟨τ, lab, -, hlab, -⟩ := h.chords
  rw [← Nat.card_coe_set_eq, Nat.card_congr (((Equiv.Set.univ E).symm.trans hlab.equiv).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun (l : Fin ρs.length) c => c ∈ ρs[(l : ℕ)])),
    Nat.card_sigma, ← Fin.sum_univ_fun_getElem ρs Finset.card]
  exact Finset.sum_congr rfl fun l _ => Nat.card_eq_finsetCard _

/-- **One height for each level.**  If a simple curve has punctures at east infinity near each of
as many heights as it has levels, and as many of them as punctures, these are all its punctures
and near each height they are at one height. -/
theorem IsSimpleCurve.exists_levelShifts (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {L α : Type*}
    [Finite L] [Finite α] (hL : Nat.card L = ρs.length) (hα : E.ncard ≤ Nat.card α) {τ : L → ℝ}
    {a : ℝ} (hgap : Pairwise fun l l' => 2 * a < |τ l - τ l'|) {lev : α → L}
    (hlev : Function.Surjective lev) {q : α → X} (hqi : Function.Injective q)
    (hq : ∀ i, q i ∈ E) {s : α → ℝ} (hs : ∀ i, |s i| ≤ a)
    (hv : ∀ i, v (q i) = 1 + (τ (lev i) + s i : ℝ) * Complex.I) :
    range q = E ∧ ∃ δ : L → ℝ, (∀ l, |δ l| ≤ a) ∧ ∀ i, s i = δ (lev i) := by
  obtain ⟨τ', lab, -, -, hlabv⟩ := h.chords
  have hEfin : E.Finite := h.punctures.1.subset subset_union_right
  have hsame : ∀ i i', τ (lev i) + s i = τ (lev i') + s i' → lev i = lev i' := fun i i' he => by
    by_contra hne
    have h1 : 2 * a < |τ (lev i) - τ (lev i')| := hgap hne
    rw [show τ (lev i) - τ (lev i') = s i' - s i by linarith] at h1
    linarith [(abs_sub _ _).trans (add_le_add (hs i') (hs i))]
  refine ⟨eq_of_subset_of_ncard_le (range_subset_iff.2 hq) (hα.trans_eq (by
    rw [← image_univ, ncard_image_of_injective _ hqi, ncard_univ])) hEfin, ?_⟩
  have hj : ∀ i, τ (lev i) + s i = τ' (lab ⟨q i, hq i⟩).1 := fun i => by
    simpa using congrArg Complex.im ((hv i).symm.trans (hlabv ⟨q i, hq i⟩).1)
  choose rep hrep using hlev
  have hinj : Function.Injective fun l => (lab ⟨q (rep l), hq _⟩).1 := fun l l' hl => by
    rw [← hrep l, ← hrep l']
    exact hsame _ _ ((hj _).trans ((congrArg τ' hl).trans (hj _).symm))
  have hsurj := ((Nat.bijective_iff_injective_and_card _).2
    ⟨hinj, by rw [hL, Nat.card_fin]⟩).2
  refine ⟨fun l => s (rep l), fun l => hs _, fun i => ?_⟩
  obtain ⟨l, hl⟩ := hsurj (lab ⟨q i, hq i⟩).1
  have h1 : τ (lev (rep l)) + s (rep l) = τ (lev i) + s i :=
    (hj _).trans ((congrArg τ' hl).trans (hj i).symm)
  have h2 := (hrep l).symm.trans (hsame _ _ h1)
  subst h2
  rw [hrep] at h1
  show s i = s (rep (lev i))
  linarith

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- Shifts that exist below every small bound and are unique below one tend to zero. -/
theorem exists_tendsto_shifts {L : Type*} [Fintype L] {good : ℕ → (L → ℝ) → Prop} {a₀ : ℝ}
    (ha₀ : 0 < a₀)
    (hgood : ∀ a, 0 < a → a ≤ a₀ → ∀ᶠ n in atTop, ∃ δ, (∀ l, |δ l| ≤ a) ∧ good n δ)
    (huniq : ∀ᶠ n in atTop, ∀ δ δ', (∀ l, |δ l| ≤ a₀) → (∀ l, |δ' l| ≤ a₀) → good n δ →
      good n δ' → δ = δ') :
    ∃ δ : ℕ → L → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, good n (δ n) := by
  classical
  set δ : ℕ → L → ℝ := fun n =>
    if h : ∃ δ, (∀ l, |δ l| ≤ a₀) ∧ good n δ then h.choose else 0
  have hspec : ∀ {n}, (∃ δ, (∀ l, |δ l| ≤ a₀) ∧ good n δ) →
      (∀ l, |δ n l| ≤ a₀) ∧ good n (δ n) := fun {n} h => by
    simp only [δ, dif_pos h]
    exact h.choose_spec
  refine ⟨δ, tendsto_pi_nhds.2 fun l => Metric.tendsto_nhds.2 fun ε hε => ?_,
    (hgood a₀ ha₀ le_rfl).mono fun n hn => (hspec hn).2⟩
  filter_upwards [hgood (min (ε / 2) a₀) (lt_min (half_pos hε) ha₀) (min_le_right _ _),
    hgood a₀ ha₀ le_rfl, huniq] with n ⟨δ', hδ', hgd'⟩ hex hu
  rw [hu (δ n) δ' (hspec hex).1 (fun l' => (hδ' l').trans (min_le_right _ _)) (hspec hex).2 hgd',
    Pi.zero_apply, Real.dist_eq, sub_zero]
  exact ((hδ' l).trans (min_le_left _ _)).trans_lt (half_lt_self hε)

/-- **The heights of punctures on given sheets.**  If late curves have, on each of as many sheets
as they have punctures, one puncture ever nearer the nominal height of the sheet, then these are
all their punctures and lie at one height for each level, and these heights converge. -/
theorem exists_shifts_of_sheets {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hc : ∀ n, IsSimpleCurve H (Jn n) x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {L α : Type*} [Fintype L] [Finite α] (hL : Nat.card L = ρs.length)
    (hα : (ρs.map Finset.card).sum ≤ Nat.card α) {lev : α → L} (hlev : Function.Surjective lev)
    {τ : ℕ → L → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hgap : ∀ᶠ n in atTop, Pairwise fun l l' => 2 * a₀ < |τ n l - τ n l'|)
    {σ : ∀ n, α → ℝ → Xn n}
    (hσ : ∀ᶠ n in atTop, ∀ i s, |s| ≤ a₀ →
      vn n (σ n i s) = 1 + (τ n (lev i) + s : ℝ) * Complex.I ∧
        ∀ j, lev i = lev j → σ n i s = σ n j s → i = j)
    (hpunct : ∀ a, 0 < a → a ≤ a₀ →
      ∀ᶠ n in atTop, ∀ i, ∃ s, |s| ≤ a ∧ σ n i s ∈ En n) :
    ∃ δ : ℕ → L → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ q, q ∈ En n ↔ ∃ i, σ n i (δ n (lev i)) = q := by
  refine exists_tendsto_shifts (good := fun n δ => ∀ q, q ∈ En n ↔ ∃ i, σ n i (δ (lev i)) = q)
    ha₀ (fun a ha haa => ?_) ?_
  · filter_upwards [hgap, hσ, hpunct a ha haa] with n hgn hσn hn
    choose s hsa hsE using hn
    have hheight := fun i => hσn i (s i) ((hsa i).trans haa)
    have hgap' : Pairwise fun l l' => 2 * a < |τ n l - τ n l'| :=
      hgn.mono fun l l' h => by linarith
    have hinj : Function.Injective fun i => σ n i (s i) := fun i j h => by
      have h1 : τ n (lev i) + s i = τ n (lev j) + s j := by
        simpa using congrArg Complex.im
          ((hheight i).1.symm.trans ((congrArg (vn n) h).trans (hheight j).1))
      have hl : lev i = lev j := by
        by_contra hne
        have h2 : 2 * a < |τ n (lev i) - τ n (lev j)| := hgap' hne
        rw [show τ n (lev i) - τ n (lev j) = s j - s i by linarith] at h2
        linarith [(abs_sub _ _).trans (add_le_add (hsa j) (hsa i))]
      rw [hl] at h1
      replace h : σ n i (s i) = σ n j (s j) := h
      rw [show s i = s j by linarith] at h
      exact ((hσn i (s j) ((hsa j).trans haa)).2 j hl h)
    obtain ⟨hall, δ, hδ, hsδ⟩ := (hc n).exists_levelShifts hL
      (le_trans (le_of_eq (hc n).ncard_punctures) hα) hgap' hlev hinj hsE hsa
      fun i => (hheight i).1
    refine ⟨δ, hδ, fun q => ?_⟩
    rw [← hall, mem_range]
    exact exists_congr fun i => by rw [hsδ i]
  filter_upwards [hgap, hσ] with n hgn hσn δ δ' hδ hδ' hg hg'
  funext l
  obtain ⟨i, rfl⟩ := hlev l
  obtain ⟨j, hj⟩ := (hg' _).1 ((hg _).2 ⟨i, rfl⟩)
  have h1 : τ n (lev j) + δ' (lev j) = τ n (lev i) + δ (lev i) := by
    simpa using congrArg Complex.im ((hσn j _ (hδ' _)).1.symm.trans
      ((congrArg (vn n) hj).trans (hσn i _ (hδ _)).1))
  have hl : lev j = lev i := by
    by_contra hne
    have h2 : 2 * a₀ < |τ n (lev j) - τ n (lev i)| := hgn hne
    rw [show τ n (lev j) - τ n (lev i) = δ (lev i) - δ' (lev j) by linarith] at h2
    linarith [(abs_sub _ _).trans (add_le_add (hδ (lev i)) (hδ' (lev j)))]
  rw [hl] at h1
  linarith

/-- Every level of a simple curve has a puncture on a sheet at its height, for sheets at increasing
heights through all punctures. -/
theorem IsSimpleCurve.exists_puncture_on_level (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) {t : Fin ρs.length → ℝ} {γ : Type*} {S : Fin ρs.length → γ → X}
    (hv : ∀ l i, v (S l i) = 1 + t l * Complex.I) (hSE : ∀ q ∈ E, ∃ l i, S l i = q)
    (l : Fin ρs.length) : ∃ i, S l i ∈ E := by
  obtain ⟨τ, lab, hτ, hlab, hlabv⟩ := h.chords
  have hheight : ∀ q : E, ∀ l i, S l i = (q : X) → t l = τ (lab q).1 := fun q l i h => by
    have h1 := congrArg Complex.im ((hv l i).symm.trans ((congrArg v h).trans (hlabv q).1))
    simpa using h1
  choose f g hfg using fun q : E => hSE q q.2
  have hrep : ∀ j : Fin ρs.length, ∃ q : E, (lab q).1 = j := fun j => by
    obtain ⟨c, hc⟩ := hne _ (List.getElem_mem (l := ρs) j.2)
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (j, c) ∈ {l | l.2 ∈ ρs[(l.1 : ℕ)]} from hc)
    exact ⟨q, by rw [hq]⟩
  choose rep hrepj using hrep
  have hinj : Function.Injective fun j => f (rep j) := fun j j' h => by
    have h1 := hheight _ _ _ (hfg (rep j))
    have h2 := hheight _ _ _ (hfg (rep j'))
    rw [show f (rep j) = f (rep j') from h, h2, hrepj, hrepj] at h1
    exact (hτ.injective h1).symm
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) l
  exact ⟨g (rep j), by rw [hfg]; exact (rep j).2⟩

namespace IsApproximationOn

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

/-- Near a puncture of the curve late curves have one, on the sheet that converges. -/
theorem eventually_exists_puncture {x' y' : H.Generator} {O : Set ℂ}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) {σ : ℂ → X} (hσ : East.IsSheet Pm Pp v t R σ) (hE : σ 0 ∈ E)
    {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u (σ 0) c) {σn : ∀ n, ℂ → Xn n}
    (hσn : ∀ᶠ n in atTop, East.IsSheet (Pmn n) (Ppn n) (vn n) t R (σn n))
    (hlim : ∀ ζ ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (σn a.1 a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}] ζ) (𝓝 (u (σ ζ))))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∃ s : ℝ, |s| ≤ a ∧ |s| < R ∧ σn n s ∈ En n := by
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  obtain ⟨r, hr, hrR, g, -, hgi, hform⟩ := hσ.exists_log_at hA.curve.toIsCurveData
    hR hR1 hV (fun s hs b hb e => (hJ.2 s hs).2 b hb e) hE hc
  obtain ⟨b, hb, hba, hbr⟩ : ∃ b > 0, b ≤ a ∧ b < r :=
    ⟨min a (r / 2), lt_min ha (half_pos hr), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}
  have hsI : ∀ s ∈ Icc (-b) b, |s| < r ∧ |s| < R := fun s hs =>
    have h1 : |s| < r := (abs_le.2 ⟨hs.1, hs.2⟩).trans_lt hbr
    ⟨h1, h1.trans_le hrR⟩
  have hsrc : ∀ s ∈ Icc (-b) b, u (σ s) ∈ H.endChart.source := fun s hs =>
    (hform _ (ofReal_mem_halfDisc (hsI s hs).1)).1
  -- late sheets stay in the chart
  have hlate : ∀ᶠ n in atTop, ∀ s ∈ Icc (-b) b, un n (σn n s) ∈ H.endChart.source := by
    refine (isCompact_Icc (a := -b) (b := b)).induction_on (p := fun A => ∀ᶠ n in atTop,
      ∀ s ∈ A, s ∈ Icc (-b) b → un n (σn n s) ∈ H.endChart.source) ?_ ?_ ?_ ?_ |>.mono
        fun n hn s hs => hn s hs hs
    · exact Eventually.of_forall fun n s hs => hs.elim
    · exact fun A B hAB hB => hB.mono fun n hn s hs => hn s (hAB hs)
    · exact fun A B hA' hB => (hA'.and hB).mono fun n hn s hs => hs.elim (hn.1 s) (hn.2 s)
    intro s hs
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
      ((hlim _ (ofReal_mem_halfDisc (hsI s hs).2)).eventually
        (H.endChart.open_source.mem_nhds (hsrc s hs)))
    have hcast : Tendsto (fun s' : ℝ => (s' : ℂ)) (𝓝[Icc (-b) b] s) (𝓝[Dsc] (s : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto s).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun s' hs' => ofReal_mem_halfDisc (hsI s' hs').2⟩
    exact ⟨{s' | pb s'}, hcast.eventually hpb, hpa.mono fun n hn s' hs' _ => hab hn hs'⟩
  -- the directions at the two ends
  have hend : ∀ s ∈ Icc (-b) b, s ≠ 0 → u (σ s) ≠ H.puncture ∧
      endDirection H (u (σ s)) =
        Complex.exp ((H.angle (if s < 0 then c.1 else c.2) : ℂ) * Complex.I) := by
    intro s hs hs0
    have hform' := (hform _ (ofReal_mem_halfDisc (hsI s hs).1)).2 (by exact_mod_cast hs0)
    refine ⟨fun hp => ?_, ?_⟩
    · rw [hp, H.endChart_spec.2.1] at hform'
      exact Complex.exp_ne_zero _ hform'.symm
    rw [endDirection, hform', exp_div_norm]
    congr 2
    have hg := hgi (s : ℂ) (ofReal_mem_halfDisc (hsI s hs).1).1 (Complex.ofReal_im s)
    have hlog : (upperLog (s : ℂ)).im = if s < 0 then π else 0 := by
      split_ifs with hneg
      · have : (s : ℂ) = Complex.exp ((Real.log (-s) : ℂ) + (π : ℂ) * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
            Real.exp_log (neg_pos.2 hneg)]
          simp
        rw [this, upperLog_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
        simp
      · have hpos : 0 < s := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hs0)
        have : (s : ℂ) = Complex.exp (Real.log s : ℂ) := by
          rw [← Complex.ofReal_exp, Real.exp_log hpos]
        rw [this, upperLog_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
        simp
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hg, hlog, East.exponent]
    split_ifs <;> field_simp <;> simp
  have hpos : b ∈ Icc (-b) b := ⟨by linarith, le_rfl⟩
  have hneg : -b ∈ Icc (-b) b := ⟨le_rfl, by linarith⟩
  have hdir : endDirection H (u (σ (-b : ℝ))) ≠ endDirection H (u (σ (b : ℝ))) := by
    rw [(hend _ hneg (neg_ne_zero.2 hb.ne')).2, (hend _ hpos hb.ne').2,
      if_pos (neg_neg_iff_pos.2 hb), if_neg (not_lt.2 hb.le)]
    exact fun h => hc.1.ne (injective_exp_angle h)
  have hpt : ∀ s ∈ Icc (-b) b,
      Tendsto (fun n => un n (σn n s)) atTop (𝓝 (u (σ s))) := fun s hs =>
    (hlim _ (ofReal_mem_halfDisc (hsI s hs).2)).comp (tendsto_id.prodMk
      (tendsto_const_pure.mono_right (pure_le_nhdsWithin (ofReal_mem_halfDisc (hsI s hs).2))))
  have hdlim : ∀ s ∈ Icc (-b) b, s ≠ 0 → Tendsto (fun n => endDirection H (un n (σn n s))) atTop
      (𝓝 (endDirection H (u (σ s)))) := fun s hs hs0 =>
    (continuousAt_endDirection (hsrc s hs) (hend s hs hs0).1).tendsto.comp (hpt s hs)
  filter_upwards [hlate, hσn,
    ((hdlim _ hneg (neg_ne_zero.2 hb.ne')).prodMk_nhds (hdlim _ hpos hb.ne')).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hdir)] with n hn hsheet hdn
  have hsn := hA.curves n
  obtain ⟨s, hs, hsp⟩ := exists_eq_puncture_of_rays (γ := fun s : ℝ => un n (σn n s))
    (a := -b) (b := b) (by linarith) ((hA.curves n).continuous.1.comp_continuousOn
      (hsheet.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun s hs => ofReal_mem_halfDisc (hsI s hs).2))
    (fun s hs => ⟨hn s hs, mem_alphaSet_of_isSheet hsn hR1 hsheet (hsI s hs).2⟩) hdn
  exact ⟨s, (abs_le.2 ⟨hs.1, hs.2⟩).trans hba, (hsI s hs).2,
    ((hA.curves n).eq_puncture_iff _).1 hsp⟩

end IsApproximationOn

namespace IsApproximation

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

/-- **The heights.** Late curves have their punctures at east infinity at heights near those of the
curve, one on each sheet through a puncture of the curve. -/
theorem exists_levelHeights (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) {t R : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hR : ∀ l, 0 < R l ∧ R l ≤ 1)
    {S : Fin ρs.length → Fin H.genus → ℂ → X}
    (hS : ∀ l i, East.IsSheet Pm Pp v (t l) (R l) (S l i))
    (hSE : ∀ q ∈ E, ∃ l i, S l i 0 = q)
    {Sn : ∀ n, Fin ρs.length → Fin H.genus → ℂ → Xn n}
    (hSn : ∀ᶠ n in atTop, ∀ l, (∀ i, East.IsSheet (Pmn n) (Ppn n) (vn n) (t l) (R l) (Sn n l i)) ∧
      ∀ ζ ∈ ball (0 : ℂ) (R l) ∩ {z : ℂ | 0 ≤ z.im}, Function.Injective fun i => Sn n l i ζ)
    (hlim : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) (R l) ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) (R l) ∩ {z : ℂ | 0 ≤ z.im}] ζ) (𝓝 (u (S l i ζ)))) :
    ∃ δ : ℕ → Fin ρs.length → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ q, q ∈ En n ↔ ∃ l i, S l i 0 ∈ E ∧ Sn n l i (δ n l) = q := by
  classical
  obtain ⟨τ, lab, hτ, hlab, hlabv⟩ := hA.curve.chords
  have hEfin : E.Finite := hA.curve.punctures.1.subset subset_union_right
  have h0 : ∀ l, (0 : ℂ) ∈ ball (0 : ℂ) (R l) ∩ {z : ℂ | 0 ≤ z.im} := fun l =>
    ⟨mem_ball_self (hR l).1, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
  have hv : ∀ l i, v (S l i 0) = 1 + t l * Complex.I := fun l i => by
    rw [((hS l i).lifts 0 (h0 l)).2, East.eastPoint, mul_zero, add_zero]
  have hlevel := hA.curve.exists_puncture_on_level hne hv hSE
  -- the margin between the levels
  obtain ⟨a₀, ha₀, hgap⟩ : ∃ a₀ > 0, ∀ l, a₀ < R l ∧ ∀ l', l ≠ l' → 2 * a₀ < |t l - t l'| := by
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ l, a < R l ∧ ∀ l', l ≠ l' → 2 * a < |t l - t l'| := by
      refine eventually_all.2 fun l => ((show ∀ᶠ a in 𝓝 (0 : ℝ), a < R l from
        gt_mem_nhds (hR l).1).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun l' => ?_)
      by_cases hll : l = l'
      · exact Eventually.of_forall fun a h => absurd hll h
      · exact ((show ∀ᶠ a in 𝓝 (0 : ℝ), a < |t l - t l'| / 2 from gt_mem_nhds (half_pos
          (abs_pos.2 (sub_ne_zero.2 fun h => hll (ht.injective h))))).filter_mono
            nhdsWithin_le_nhds).mono fun a ha _ => by linarith
    obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨a, ha, h⟩
  set α := {p : Fin ρs.length × Fin H.genus // S p.1 p.2 0 ∈ E}
  have hlev : Function.Surjective fun p : α => p.1.1 := fun l =>
    (hlevel l).elim fun i hi => ⟨⟨(l, i), hi⟩, rfl⟩
  have hmemR : ∀ l (d : ℝ), |d| ≤ a₀ →
      (d : ℂ) ∈ ball (0 : ℂ) (R l) ∩ {z : ℂ | 0 ≤ z.im} := fun l d hd =>
    ofReal_mem_halfDisc (hd.trans_lt (hgap l).1)
  refine (exists_shifts_of_sheets hA.curves (α := α) (Nat.card_fin _)
    (by
      rw [← hA.curve.ncard_punctures, ← Nat.card_coe_set_eq]
      have : Finite E := hEfin.to_subtype
      exact Nat.card_le_card_of_surjective (fun p : α => (⟨_, p.2⟩ : E)) fun q => by
        obtain ⟨l, i, hi⟩ := hSE q q.2
        exact ⟨⟨(l, i), hi ▸ q.2⟩, Subtype.ext hi⟩)
    hlev (τ := fun _ => t) ha₀ (Eventually.of_forall fun _ l l' hne => (hgap l).2 l' hne)
    (σ := fun n p s => Sn n p.1.1 p.1.2 s) ?_ fun a ha haa => eventually_all.2 fun p => ?_).imp
      fun δ h => ⟨h.1, h.2.mono fun n hn q => (hn q).trans
        ⟨fun ⟨p, hp⟩ => ⟨_, _, p.2, hp⟩, fun ⟨l, i, hi, hq⟩ => ⟨⟨(l, i), hi⟩, hq⟩⟩⟩
  · filter_upwards [hSn] with n hn p d hd
    refine ⟨?_, fun p' hl heq => ?_⟩
    · rw [(((hn p.1.1).1 p.1.2).lifts _ (hmemR _ d hd)).2, East.eastPoint]
      push_cast
      ring
    · obtain ⟨⟨l, i⟩, hp⟩ := p
      obtain ⟨⟨l', i'⟩, hp'⟩ := p'
      obtain rfl : l = l' := hl
      obtain rfl : i = i' := (hn l).2 _ (hmemR l d hd) heq
      rfl
  · exact (hA.toApproximationOn.eventually_exists_puncture hV hJ (hR _).1 (hR _).2 (hS _ _) p.2
      (hlabv ⟨_, p.2⟩).2 (hSn.mono fun n hn => (hn p.1.1).1 p.1.2) (hlim _ _) ha).mono
        fun n ⟨d, hd, _, hdE⟩ => ⟨d, hd, hdE⟩

end IsApproximation

end BorderedFloer.Strips
