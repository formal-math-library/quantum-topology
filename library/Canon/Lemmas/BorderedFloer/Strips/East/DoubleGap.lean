/-
The gap and the height of two merged sheets, read from the tautological map.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlue
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedDeform
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.BorderedFloer.Strips.Source.LevelLifts
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The gap and the height of merged sheets

A map of the disc to the symmetric product has as gap the distance from the edge of the nearest
point of the open strip at which its tuple has a repeat, and as heights those of the puncture on
the edge.  For the tautological map of an embedded curve these are the branch values and the
heights of its punctures at east infinity, so a curve glued from two merging sheets has the gap
`2 √(p q)` and, near the height of the sheets, only their moved height.

## Main definitions

* `BorderedFloer.Strips.stripGap`, `BorderedFloer.Strips.eastHeights`: the gap and the heights.

## Main results

* `BorderedFloer.Strips.DeformationData.exists_eventually_fibre_full`: the deformed projection is
  unbranched near the edge.
* `BorderedFloer.Strips.East.DoublePair.IsGlued.stripGap_eq`: the gap of a glued curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

variable (H) in
/-- The distance from the edge of the points of the open strip at which the tuple has a repeat. -/
def stripGap (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : ℝ :=
  sInf ((fun c : ℝ × ℝ => 1 - c.1) '' {c | c.1 ∈ Ioo (0 : ℝ) 1 ∧
    ¬(SymmetricProductSpace.points (stripForm w c)).Nodup})

variable (H) in
/-- The heights at which the tuple on the edge holds the puncture. -/
def eastHeights (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Set ℝ :=
  {t | H.puncture ∈ SymmetricProductSpace.points (stripForm w (1, t))}

/-- Translations keep the gap. -/
theorem stripGap_translate (τ : ℝ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    stripGap H (translate τ w) = stripGap H w := by
  refine congrArg sInf (Subset.antisymm ?_ ?_) <;> rintro _ ⟨⟨a, t⟩, ⟨ha, hn⟩, rfl⟩
  · exact ⟨(a, t + τ), ⟨ha, by rwa [← stripForm_translate_eq _ _ (Ioo_subset_Icc_self ha)]⟩, rfl⟩
  · exact ⟨(a, t - τ), ⟨ha, by
      rwa [stripForm_translate_eq _ _ (Ioo_subset_Icc_self ha), sub_add_cancel]⟩, rfl⟩

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **The heights of a curve** are those of its punctures at east infinity. -/
theorem mem_eastHeights_iff (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {t : ℝ} :
    t ∈ eastHeights H w ↔ ∃ q ∈ E, v q = 1 + t * Complex.I := by
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  rw [hw.unique hw', eastHeights, mem_ofPred_eq, hpts (1, t) (by norm_num)]
  simp only [hc.eq_puncture_iff, Complex.ofReal_one]
  exact ⟨fun ⟨q, _, hv, hq⟩ => ⟨q, hq, hv⟩,
    fun ⟨q, hq, hv⟩ => ⟨q, fun h => disjoint_left.1 hc.punctures.2.2.2 h hq, hv, hq⟩⟩

/-- **The tuple of an embedded curve has no repeat exactly over the points with full fibre.** -/
theorem nodup_points_iff (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {c : ℝ × ℝ} (h1 : c.1 ∈ Ioo (0 : ℝ) 1) :
    (SymmetricProductSpace.points (stripForm w c)).Nodup ↔
      {q | q ∉ Pm ∪ Pp ∧ v q = c.1 + c.2 * Complex.I}.ncard = H.genus := by
  classical
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  rw [hw.unique hw']
  set F := {q | q ∉ Pm ∪ Pp ∧ v q = c.1 + c.2 * Complex.I}
  set m := SymmetricProductSpace.points (stripForm w' c)
  have hset : (m.toFinset : Set H.Surface) = u '' F := by
    ext a
    simp [m, F, hpts c (Ioo_subset_Icc_self h1), and_assoc]
  have hE : ∀ q ∈ F, q ∈ (Pm ∪ Pp ∪ E)ᶜ := fun q hq h => h.elim hq.1 fun hqE => by
    obtain ⟨t, lab, -, -, hl⟩ := hc.chords
    have := congrArg Complex.re (((hl ⟨q, hqE⟩).1).symm.trans hq.2)
    simp at this
    linarith [h1.2]
  have hinj : InjOn u F := fun q hq q' hq' he =>
    hc.embedded (hE q hq) (hE q' hq') (Prod.ext he (hq.2.trans hq'.2.symm))
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, SymmetricProductSpace.card_points,
    ← Set.ncard_coe_finset, hset, hinj.ncard_image]

/-- **The gap of a curve**: where the nearest repeat is. -/
theorem stripGap_eq (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {d t : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hlow : {q | q ∉ Pm ∪ Pp ∧ v q = (1 - d : ℝ) + t * Complex.I}.ncard ≠ H.genus)
    (hfull : ∀ c : ℂ, c.re ∈ Ioo (1 - d) 1 → {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard = H.genus) :
    stripGap H w = d := by
  refine IsLeast.csInf_eq ⟨⟨(1 - d, t), ⟨?_, ?_⟩, sub_sub_cancel 1 d⟩, ?_⟩
  · exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  · rw [nodup_points_iff hc hw ⟨by linarith [hd.2], by linarith [hd.1]⟩]
    exact hlow
  · rintro _ ⟨c, ⟨h1, hn⟩, rfl⟩
    by_contra hlt
    refine hn ((nodup_points_iff hc hw h1).2 (hfull _ ?_))
    simp only [not_le] at hlt
    simp [h1.2]
    linarith

/-- **Unbranched near the edge.**  For small parameters the deformed projection of a curve has
full fibres in a fixed collar of the edge. -/
theorem DeformationData.exists_eventually_fibre_full {ι κ : Type*} [Finite ι] [Fintype κ]
    (D : DeformationData v ι κ) (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ c : ℂ, c.re ∈ Ioc (1 - r) 1 →
      {q | q ∉ Pm ∪ Pp ∧ D.deform b q = c}.ncard = H.genus := by
  have := h.source.2
  obtain ⟨-, hline, hbad⟩ := h.fibre_bounds
  set bad := {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧ {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard ≠ H.genus}
  -- the cores and the branch values stay off a collar
  have hcore : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ D.core i, (v q).re ≤ 1 - r := fun i => by
    have hcont : ContinuousOn (fun q => (v q).re) (D.core i) :=
      Complex.continuous_re.comp_continuousOn (h.continuous.2.mono fun q hq hP =>
        D.inside i q (D.core_subset i hq) (h.punctures.2.1 (.inl hP)))
    rcases (D.core i).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun r q hq => by simp [he] at hq
    obtain ⟨q₀, hq₀, hmax⟩ := (D.isCompact_core i).exists_isMaxOn hne hcont
    have h1 := (h.isStripMap.re_mem_Ioo (D.inside i q₀ (D.core_subset i hq₀))).2
    filter_upwards [((ge_mem_nhds (sub_pos.2 h1)).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 - (v q₀).re)] with r hr q hq
    linarith [show (v q).re ≤ (v q₀).re from hmax hq]
  have hbadr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c ∈ bad, c.re ≤ 1 - r := by
    refine (Filter.eventually_all_finite hbad).2 fun c hc => ?_
    have h1 : c.re < 1 := hc.1.2.lt_of_ne fun h1 => hc.2 (hline c (.inr h1))
    exact ((ge_mem_nhds (sub_pos.2 h1)).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 - c.re).mono fun r hr => by linarith
  obtain ⟨r, hr, hr1, hC, hB⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1).and ((eventually_all.2 hcore).and hbadr))).exists
  have hr0 : (0 : ℝ) < r := hr
  refine ⟨r / 2, ⟨half_pos hr0, by linarith⟩, ?_⟩
  have : Fintype ι := Fintype.ofFinite ι
  filter_upwards [(continuous_snd.tendsto' (0 : D.Parameter) 0 rfl).eventually
    (eventually_isHomeomorph_heightShift D.bump), D.eventually_dist_deform_le
    (show (0 : ℝ) < r / 2 by linarith)] with b hhom hdist c hc
  obtain ⟨c', hc'⟩ := hhom.surjective c
  have hre : c'.re = c.re := by rw [← hc', re_heightShift]
  have hmem : ∀ q, D.deform b q = c ↔ v q = c' := fun q => by
    have hoff : D.deform b q = c ∨ v q = c' → ∀ i, q ∉ D.core i := fun hor i hi => by
      have h2 := hC i q hi
      rcases hor with he | he
      · have h3 : |(c - v q).re| ≤ r / 2 := (Complex.abs_re_le_norm _).trans (by
          rw [← dist_eq_norm, ← he]; exact hdist q)
        rw [Complex.sub_re, abs_le] at h3
        linarith [hc.1]
      · rw [he, hre] at h2
        linarith [hc.1]
    constructor <;> intro he
    · rw [D.deform_of_notMem_core b (hoff (.inl he)), ← hc'] at he
      exact hhom.injective he
    · rw [D.deform_of_notMem_core b (hoff (.inr he)), he, hc']
  simp only [hmem]
  have hc01 : c'.re ∈ Icc (0 : ℝ) 1 := by
    rw [hre]; exact ⟨by linarith [hc.1], hc.2⟩
  by_contra hne
  linarith [hB c' ⟨hc01, hne⟩, hc.1]

namespace East

/-- **The fibres of the double cover** in the closed half-plane have two points, but that of the
branch value one. -/
theorem ncard_doubleCover_fibre {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {w : ℂ} (hw : 0 ≤ w.im) :
    let R := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0 ∧ doubleCover p q z = w}
    R.Finite ∧ R.ncard ≤ 2 ∧ (R.ncard = 2 ↔ w ≠ ⟨q - p, 2 * √(p * q)⟩) := by
  intro R
  set a : ℂ := w + ((p - q : ℝ) : ℂ)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (a * a + 4 * ((p * q : ℝ) : ℂ))
  set z₁ : ℂ := (a + r) / 2
  have hm : ((p * q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hp hq).ne'
  have hquad : z₁ * z₁ - a * z₁ - ((p * q : ℝ) : ℂ) = 0 := by
    simp only [z₁]
    linear_combination (-(1 : ℂ) / 4) * hr
  have hz₁ : z₁ ≠ 0 := fun h => hm (by simpa [h] using hquad)
  have hd₁ : doubleCover p q z₁ = w := by
    rw [doubleCover]
    field_simp
    simp only [a] at hquad
    push_cast at hquad ⊢
    linear_combination hquad
  have him : ∀ z : ℂ, z ≠ 0 → doubleCover p q z = w → 0 ≤ z.im := fun z _ he => by
    rw [← he, doubleCover_im] at hw
    refine nonneg_of_mul_nonneg_left hw (add_pos_of_pos_of_nonneg one_pos ?_)
    exact div_nonneg (mul_pos hp hq).le (Complex.normSq_nonneg _)
  set z₂ : ℂ := -((p * q : ℝ) : ℂ) / z₁
  have hz₂ : z₂ ≠ 0 := div_ne_zero (neg_ne_zero.2 hm) hz₁
  have hd₂ : doubleCover p q z₂ = w :=
    (doubleCover_swap (mul_pos hp hq).ne' hz₁).trans hd₁
  have hR : R = {z₁, z₂} := by
    ext z
    refine ⟨fun ⟨_, hz, he⟩ => ?_, ?_⟩
    · rcases (doubleCover_eq_iff hz hz₁).1 (he.trans hd₁.symm) with h | h
      · exact .inl h
      · exact .inr (eq_div_of_mul_eq hz₁ h)
    · rintro (rfl | rfl)
      exacts [⟨him _ hz₁ hd₁, hz₁, hd₁⟩, ⟨him _ hz₂ hd₂, hz₂, hd₂⟩]
  have hbr := doubleCover_branch hp hq
  have hsq : ((√(p * q) : ℝ) : ℂ) * Complex.I * ((√(p * q) : ℝ) * Complex.I) =
      -((p * q : ℝ) : ℂ) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_pos hp hq).le, mul_neg_one]
  have hiff : z₁ = z₂ ↔ w = ⟨q - p, 2 * √(p * q)⟩ := by
    set z₀ : ℂ := ((√(p * q) : ℝ) : ℂ) * Complex.I
    have hz₀ : z₀ ≠ 0 := fun h => hm (by simpa [h] using hsq.symm)
    constructor <;> intro he
    · have h : z₁ * z₁ = z₀ * z₀ := by
        rw [hsq]
        exact (eq_div_iff hz₁).1 he
      rcases mul_self_eq_mul_self_iff.1 h with h | h
      · rw [← hd₁, h, hbr]
      · have := him z₁ hz₁ hd₁
        rw [h] at this
        simp [z₀] at this
        linarith [Real.sqrt_pos.2 (mul_pos hp hq)]
    · have h := (doubleCover_eq_iff hz₁ hz₀).1 (hd₁.trans (he.trans hbr.symm))
      have h' : z₁ = z₀ := h.elim id fun h => mul_right_cancel₀ hz₀ (h.trans hsq.symm)
      simp only [z₂, h', ← hsq]
      rw [mul_div_assoc, div_self hz₀, mul_one]
  rw [hR]
  refine ⟨toFinite _, ?_, ?_⟩
  · rw [← pair_comm]
    exact (ncard_insert_le _ _).trans (by simp)
  · rw [Ne, ← hiff]
    by_cases h : z₁ = z₂
    · simp [h]
    · simp [ncard_pair h, h]

namespace DoublePair.IsGlued

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'} {j : ℂ → X'}
  (h : D.IsGlued b β s f i j)
include h

/-- Where the old fibre is full, so is the glued one, but over the branch value. -/
theorem ncard_fibre {c : ℂ}
    (hold : {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c}.ncard = H.genus) (hg : 0 < H.genus) :
    {x | x ∉ i '' (Pm ∪ Pp) ∧ gluedProj f x = c}.ncard = H.genus ↔
      c ≠ eastPoint (t₀ + β) ⟨s.2 - s.1, 2 * √(s.1 * s.2)⟩ := by
  obtain ⟨hp, hq, hp8, hq8⟩ := h.small
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  have hb : (⟨s.2 - s.1, 2 * √(s.1 * s.2)⟩ : ℂ) ∈ ball (0 : ℂ) D.gluingRadius := by
    have hmean : 2 * √(s.1 * s.2) ≤ s.1 + s.2 := by
      nlinarith [Real.sqrt_nonneg (s.1 * s.2), Real.sq_sqrt (mul_pos hp hq).le,
        sq_nonneg (s.1 - s.2)]
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √(s.1 * s.2))]
    linarith [abs_sub_le s.2 0 s.1, abs_of_pos hp, abs_of_pos hq,
      show |(0 : ℝ) - s.1| = s.1 by simp [abs_of_pos hp], 
      show |s.2 - 0| = s.2 by simp [abs_of_pos hq]]
  by_cases hc : c ∈ eastPoint (t₀ + β) '' (ball 0 D.gluingRadius ∩ {w | 0 ≤ w.im})
  · obtain ⟨w, hw, rfl⟩ := hc
    obtain ⟨he, hout, hsub, hdis⟩ := h.fibre_of_near hw
    set F := {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = eastPoint (t₀ + β) w}
    obtain ⟨hRfin, hR2, hRiff⟩ := ncard_doubleCover_fibre hp hq hw.2
    have hFfin : F.Finite := finite_of_ncard_pos (by rw [hold]; exact hg)
    have hwD : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw.1).trans (by linarith)), hw.2⟩
    have hinj : Function.Injective fun l => D.sheet l w := fun l l' hl =>
      D.eq_of_mem_disc (D.sheet_spec l hwD).1
        ((show D.sheet l w = D.sheet l' w from hl) ▸ (D.sheet_spec l' hwD).1)
    have h2 : (range fun l => D.sheet l w).ncard = 2 := by
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_bool]
    have hout' : F \ range (fun l => D.sheet l w) ⊆ D.outer :=
      hout ▸ inter_subset_right
    have hjinj : InjOn j {z : ℂ | 0 ≤ z.im ∧ z ≠ 0 ∧ doubleCover s.1 s.2 z = w} :=
      h.injOn_right.mono fun z hz => root_mem_piece hw.1 hz.1 hz.2.1 hz.2.2
    rw [he, ncard_union_eq hdis ((hFfin.subset sdiff_subset).image i) (hRfin.image j),
      (h.injOn_left.mono hout').ncard_image, hjinj.ncard_image, ncard_sdiff hsub (toFinite _),
      hold, h2, Ne, (eastPoint_injective _).eq_iff, ← Ne, ← hRiff]
    have hge : 2 ≤ H.genus := hold ▸ h2 ▸ ncard_le_ncard hsub hFfin
    omega
  · obtain ⟨he, hsub⟩ := h.fibre_of_far hc
    rw [he, (h.injOn_left.mono hsub).ncard_image, hold]
    exact iff_of_true rfl fun e => hc ⟨_, ⟨hb, by simp⟩, e.symm⟩

/-- **The gap of a glued curve** is `2 √(p q)`, where the old projection is unbranched in a wider
collar. -/
theorem stripGap_eq {r : ℝ} (hr : r ≤ 1)
    (hold : ∀ c : ℂ, c.re ∈ Ioc (1 - r) 1 →
      {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c}.ncard = H.genus)
    (hd : 2 * √(s.1 * s.2) < r) (hg : 0 < H.genus) {E' : Set X'} {U : X' → H.Surface}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hc : H.IsEmbeddedCurve J x y ρ' (i '' Pm) (i '' Pp) E' U (gluedProj f))
    (hw : IsTautological H (i '' Pm) (i '' Pp) U (gluedProj f) w) :
    stripGap H w = 2 * √(s.1 * s.2) := by
  set d := 2 * √(s.1 * s.2)
  have hd0 : 0 < d := mul_pos two_pos (Real.sqrt_pos.2 (mul_pos h.small.1 h.small.2.1))
  have hpt : ((1 - d : ℝ) : ℂ) + (t₀ + β + (s.2 - s.1) : ℝ) * Complex.I =
      eastPoint (t₀ + β) ⟨s.2 - s.1, d⟩ := by
    apply Complex.ext <;> simp [d]
  refine Strips.stripGap_eq hc hw ⟨hd0, hd.trans_le hr⟩
    (t := t₀ + β + (s.2 - s.1)) ?_ fun c hc' => ?_
  · rw [← image_union, hpt]
    exact fun h' => (h.ncard_fibre (hold _ ⟨by simp; linarith, by simp; linarith⟩) hg).1 h' rfl
  · rw [← image_union]
    refine (h.ncard_fibre (hold c ⟨by linarith [hc'.1], hc'.2.le⟩) hg).2 fun e => ?_
    rw [e, eastPoint_re] at hc'
    exact lt_irrefl _ hc'.1

end DoublePair.IsGlued

end East

end BorderedFloer.Strips
