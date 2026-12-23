/-
The quadruple of a step between neighbouring winding diagrams.
-/
import Canon.Lemmas.FloerAnalysis.ISO.IsotopicLift
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.EndClassWindowPiece
import Canon.Lemmas.FloerAnalysis.SURG.TriangleAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassJoined
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassWindows

/-!
# The quadruple of a step

The lower circles, the winding family with `a` and `b + 1` turns, the middle family of graphs over
that with `a + 1` and `b` and the translate of the first form a quadruple with the basepoint `w`.
The last three are isotopic circle by circle, so a multi-periodic domain gives a periodic domain of
the surgery, and there is none: it does not jump along the lower circles.  In the band of the
meridian it is zero at the basepoint, so above and below the window of the wound longitude, where
the graphs change their order; so these have coefficient zero, and then the others too.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsStepQuadruple`: the transversality of the four families.
* `FloerAnalysis.Surgery.WindingFrame.stepQuadruple`: the quadruple.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.isSmoothCircleIsotopy_succ`: the isotopies.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.isAdmissible_stepQuadruple`: admissibility.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Surgery.WindingFrame

open Isotopy (wave CutFamily)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d)

/-- The middle family and the last one are systems off `w`, the four families cross one another
and no point is on three of them. -/
structure IsStepQuadruple (L : ℝ × ℝ → S) (a b : ℕ) (f : Fin d → ℝ → ℝ) (v : ℝ × ℝ) : Prop where
  /-- The middle family. -/
  middle : MOV.IsSystem {F.wPoint} (F.graphFamily L (a + 1) b f)
  /-- The last family. -/
  last : MOV.IsSystem {F.wPoint} (F.graphFamily L a (b + 1) fun _ => wave v)
  /-- It crosses the lower circles. -/
  crosses_middle : CurveFamily.Crosses F.lower (F.graphFamily L (a + 1) b f)
  /-- So does the last family. -/
  crosses_last : CurveFamily.Crosses F.lower (F.graphFamily L a (b + 1) fun _ => wave v)
  /-- The winding family crosses the middle one. -/
  crosses_winding_middle :
    CurveFamily.Crosses (F.winding a (b + 1)) (F.graphFamily L (a + 1) b f)
  /-- And the last one. -/
  crosses_winding_last :
    CurveFamily.Crosses (F.winding a (b + 1)) (F.graphFamily L a (b + 1) fun _ => wave v)
  /-- These two cross. -/
  crosses_middle_last : CurveFamily.Crosses (F.graphFamily L (a + 1) b f)
    (F.graphFamily L a (b + 1) fun _ => wave v)
  /-- No lower circle passes through a common point of the first two upper families. -/
  no_triple₃ : circleSet F.lower ∩ circleSet (F.winding a (b + 1)) ∩
    circleSet (F.graphFamily L (a + 1) b f) = ∅
  /-- Nor of the first and the last. -/
  no_triple₂ : circleSet F.lower ∩ circleSet (F.winding a (b + 1)) ∩
    circleSet (F.graphFamily L a (b + 1) fun _ => wave v) = ∅
  /-- Nor of the middle and the last. -/
  no_triple₁ : circleSet F.lower ∩ circleSet (F.graphFamily L (a + 1) b f) ∩
    circleSet (F.graphFamily L a (b + 1) fun _ => wave v) = ∅
  /-- No point is on all three upper families. -/
  no_triple₀ : circleSet (F.winding a (b + 1)) ∩ circleSet (F.graphFamily L (a + 1) b f) ∩
    circleSet (F.graphFamily L a (b + 1) fun _ => wave v) = ∅

variable {L : ℝ × ℝ → S} {a b : ℕ} {f : Fin d → ℝ → ℝ} {v : ℝ × ℝ}

/-- **The quadruple of a step.** -/
abbrev stepQuadruple (h : F.IsStepQuadruple L a b f v) : MultiDiagram 4 where
  two_le := by norm_num
  genus := d
  k := 1
  d := d
  d_add_one := rfl
  d_pos := F.μ.pos
  Surface := S
  isOfType := F.isOfType
  curve := ![F.lower, F.winding a (b + 1), F.graphFamily L (a + 1) b f,
    F.graphFamily L a (b + 1) fun _ => wave v]
  w := fun _ => F.wPoint
  curve_isSmoothEmbedding i := by
    fin_cases i
    exacts [F.lower_isSmoothEmbedding, F.isSmoothEmbedding_winding a (b + 1),
      h.middle.isSmoothEmbedding, h.last.isSmoothEmbedding]
  curve_disjoint i := by
    fin_cases i
    exacts [F.lower_disjoint, (F.isCurveFamily_winding a (b + 1)).disjoint, h.middle.disjoint,
      h.last.disjoint]
  transverse i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, F.crosses_lower_winding a (b + 1), h.crosses_middle, h.crosses_last,
      Isotopy.crosses_swap (F.crosses_lower_winding a (b + 1)), absurd rfl hij,
      h.crosses_winding_middle, h.crosses_winding_last, Isotopy.crosses_swap h.crosses_middle,
      Isotopy.crosses_swap h.crosses_winding_middle, absurd rfl hij, h.crosses_middle_last,
      Isotopy.crosses_swap h.crosses_last, Isotopy.crosses_swap h.crosses_winding_last,
      Isotopy.crosses_swap h.crosses_middle_last, absurd rfl hij]
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => ?_
    have hm : ∀ {c : Fin d → Circle → S} {r : Fin d}, x ∈ range (c r) → x ∈ circleSet c :=
      fun hr => mem_iUnion.2 ⟨_, hr⟩
    replace hx := hm hx
    replace hx' := hm hx'
    replace hx'' := hm hx''
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact h.no_triple₃.le ⟨⟨by assumption, by assumption⟩, by assumption⟩
      | exact h.no_triple₂.le ⟨⟨by assumption, by assumption⟩, by assumption⟩
      | exact h.no_triple₁.le ⟨⟨by assumption, by assumption⟩, by assumption⟩
      | exact h.no_triple₀.le ⟨⟨by assumption, by assumption⟩, by assumption⟩
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem _ i := by
    fin_cases i
    · exact F.notMem_lower (by norm_num)
    · exact F.notMem_winding a (b + 1) (by norm_num)
    · exact fun hm => disjoint_left.1
        (h.middle.disjoint_avoid (mem_iUnion.1 hm).choose) (mem_iUnion.1 hm).choose_spec rfl
    · exact fun hm => disjoint_left.1
        (h.last.disjoint_avoid (mem_iUnion.1 hm).choose) (mem_iUnion.1 hm).choose_spec rfl
  component i p hp := by
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hw : ∀ C : Set S, IsPreconnected Cᶜ → p ∉ C → F.wPoint ∉ C →
        F.wPoint ∈ connectedComponentIn Cᶜ p := fun C hC hp hq =>
      hC.subset_connectedComponentIn hp subset_rfl hq
    fin_cases i
    · exact hw _ F.lower_isPreconnected hp (F.notMem_lower (by norm_num))
    · exact hw _ (F.isPreconnected_winding a (b + 1)) hp (F.notMem_winding a _ (by norm_num))
    · exact hw _ h.middle.isPreconnected_compl hp fun hm => disjoint_left.1
        (h.middle.disjoint_avoid (mem_iUnion.1 hm).choose) (mem_iUnion.1 hm).choose_spec rfl
    · exact hw _ h.last.isPreconnected_compl hp fun hm => disjoint_left.1
        (h.last.disjoint_avoid (mem_iUnion.1 hm).choose) (mem_iUnion.1 hm).choose_spec rfl

namespace IsLongitudeBand

variable {F} {κ : ℝ} (hL : F.IsLongitudeBand κ L)

omit [Nonempty S] in
include hL in
/-- One more turn on the left twists a graph by the step. -/
theorem graphFamily_succ (hper : ∀ j, Periodic (f j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)
    (j : Fin d) (u : Circle) :
    F.graphFamily L (a + 1) b f j u =
      bandShift (F.band F.μ) (stepShift 1) (F.graphFamily L a (b + 1) f j u) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [graphFamily_self, windingGraph, comp_apply, windingShift_succ,
      (F.isBand F.μ).bandShift_add]
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hL.graphFamily_exp hper, hL.graphFamily_exp hper, F.windingBand_of_ne L _ _ hj,
      F.windingBand_of_ne L _ _ hj]
    exact (bandShift_of_notMem _ fun p hp e => hj (F.band_disjoint F.μ j p _ hp
      ((abs_translate_add_le _ (hsmall j s)).trans_lt (by norm_num)) e).symm).symm

omit [Nonempty S] in
include hL in
/-- **Each circle of the winding family is isotopic to the graph over it and to the one over the
family one turn on.** -/
theorem isSmoothCircleIsotopy_succ (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hper : ∀ j, Periodic (f j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1) (j : Fin d) :
    IsSmoothCircleIsotopy ∅ (fun _ : Fin 1 => F.winding a (b + 1) j)
        (fun _ : Fin 1 => F.graphFamily L (a + 1) b f j) ∧
      IsSmoothCircleIsotopy ∅ (fun _ : Fin 1 => F.winding a (b + 1) j)
        (fun _ : Fin 1 => F.graphFamily L a (b + 1) f j) := by
  have : CompactSpace S := F.isOfType.compactSpace
  have : T2Space S := F.isOfType.t2Space
  set F₁ : Fin 1 → ℝ × Circle → S := fun _ p =>
    F.graphFamily L a (b + 1) (fun i s => p.1 * f i s) j p.2
  have hp1 : ∀ t i, Periodic (fun s => t * f i s) (2 * π) := fun t i s => by simp only [hper i s]
  have hF₁ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (F₁ i) := fun _ =>
    Isotopy.contMDiff_circleDescent_family
      (c := fun q : ℝ × ℝ => F.windingBand L a (b + 1) j (q.2, q.1 * f j q.2))
      ((hL.isBand_windingBand j).contMDiff.comp
        (contDiff_snd.prodMk (contDiff_fst.mul ((hf j).comp contDiff_snd))).contMDiff)
      fun t => (hL.isBand_windingBand j).periodic_graph (hp1 t j)
  have hs1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, |t * f i s| < 1 := fun t ht i s => by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hsmall i s)
  have hemb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => F₁ i (t, u) := fun t ht _ =>
    hL.isSmoothEmbedding_graphFamily (fun i => contDiff_const.mul (hf i)) (hp1 t) (hs1 t ht) j
  have h0 : ∀ i : Fin 1, (fun u => F₁ i (0, u)) = F.winding a (b + 1) j := fun _ => by
    rw [← hL.graphFamily_zero]
    exact funext fun u => by simp only [F₁, zero_mul]; rfl
  have h1 : ∀ i : Fin 1, (fun u => F₁ i (1, u)) = F.graphFamily L a (b + 1) f j := fun _ =>
    funext fun u => by simp only [F₁, one_mul]
  refine ⟨?_, ⟨F₁, hF₁, ?_, ?_, fun t ht => ⟨fun i => ⟨hemb t ht i, disjoint_empty _⟩,
    fun i i' hne => absurd (Subsingleton.elim i i') hne⟩⟩⟩
  · have hiso := (F.isBand F.μ).isSmoothCircleIsotopy_bandShift (σ := fun t => stepShift t)
      (avoid := ∅)
      ((contDiff_const.mul (contDiff_fst.mul (contDiff_stepTurns.comp contDiff_snd))).neg)
      isShift_stepShift hF₁ hemb (fun _ _ i i' hne => absurd (Subsingleton.elim i i') hne)
      fun _ _ _ _ => notMem_empty _
    have e0 : stepShift 0 = 0 := funext fun θ => by simp [stepShift]
    convert hiso using 1
    · refine funext fun i => ?_
      rw [← h0 i, e0]
      refine funext fun u => ?_
      by_cases hm : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band F.μ p = F₁ i (0, u)
      · obtain ⟨p, hp, he⟩ := hm
        rw [← he, (F.isBand F.μ).bandShift_apply 0 hp]
        simp
      · exact (bandShift_of_notMem _ fun p hp he => hm ⟨p, hp, he⟩).symm
    · refine funext fun i => funext fun u => ?_
      rw [hL.graphFamily_succ hper hsmall, ← h1 i]
  · simp only [comp_def, h0]
  · simp only [comp_def, h1]

omit [Nonempty S] in
include hL in
/-- Near the fibre of `w` the three upper families leave the meridian's band free, away from the
levels within `κ ρ` of theirs. -/
theorem band_notMem_step {ρ θ σ : ℝ} (hper : ∀ j, Periodic (f j) (2 * π))
    (hsmall : ∀ j s, |f j s| < 1) (hv : ∀ s, |wave v s| < ρ) (hρ : ρ < 1) (hθ : |θ| ≤ 1 / 2)
    (hg : |stepHeight κ (f F.μ) θ| < ρ) (hσ : κ * ρ ≤ σ) (hσ' : σ ≤ 2 * π - κ * ρ) :
    F.band F.μ (F.s₀ + windingShift (1 / 2) (1 / 4) a (b + 1) θ + σ, θ) ∉
      circleSet (F.winding a (b + 1)) ∪ circleSet (F.graphFamily L (a + 1) b f) ∪
        circleSet (F.graphFamily L a (b + 1) fun _ => wave v) := by
  have no : ∀ r, |r| < ρ → ∀ n : ℤ, σ + κ * r ≠ n * (2 * π) := fun r hr n => by
    obtain ⟨r1, r2⟩ := abs_lt.1 hr
    have := hL.pos
    exact ne_int_mul_two_pi (by nlinarith) (by nlinarith) n
  rintro ((h | h) | h)
  · rw [show F.winding a (b + 1) = _ from hL.graphFamily_zero.symm] at h
    obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem (f := 0) (fun _ _ => rfl) (fun _ _ => by simp)
      hθ h
    simp only [graphLevel, Pi.zero_apply, mul_zero, sub_zero] at hn
    exact no 0 (by simpa using (abs_nonneg _).trans_lt hg) n (by linarith)
  · obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem hper hsmall hθ h
    have e : κ * stepHeight κ (f F.μ) θ = κ * f F.μ θ + 2 * π * (stepTurns θ - 1) := by
      rw [stepHeight, mul_add, mul_div_cancel₀ _ hL.pos.ne']
    simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift] at hn
    exact no _ hg (n - 1) (by push_cast; linarith)
  · obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem (f := fun _ => wave v)
      (fun _ => Isotopy.periodic_wave _) (fun _ s => (hv s).trans hρ) hθ h
    simp only [graphLevel] at hn
    exact no _ (hv θ) n (by linarith)

include hL in
/-- **The quadruple of a step is admissible** when the lower circles and the winding family have
no periodic domain zero at `w`, the heights are small, around the fibre of `w` the window of the
wound longitude has opposite orders at its ends and in each other band some fibre and its opposite
do. -/
theorem isAdmissible_stepQuadruple {m ρ φ₁ φ₂ : ℝ} (h : F.IsStepQuadruple L a b f v)
    (hnone : ∀ φ : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a (b + 1))) {F.wPoint} φ →
        ∀ x ∉ circleSet F.lower ∪ circleSet (F.winding a (b + 1)), φ x = 0)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hper : ∀ j, Periodic (f j) (2 * π))
    (hfm : ∀ j s, |f j s| ≤ m) (hvm : ∀ s, |wave v s| ≤ m) (hm : m < ρ) (hρ : ρ < 1)
    (hρ₀ : ρ ≤ windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hρ₁ : ρ ≤ 1 - windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hlo : φ₁ < -(1 / 4)) (hhi : -(1 / 4) < φ₂)
    (hin : ∀ t ∈ Icc φ₁ φ₂, |t| < 1 / 2 ∧ |stepHeight κ (f F.μ) t| < ρ)
    (hl : wave v φ₁ < stepHeight κ (f F.μ) φ₁ ∧ stepHeight κ (f F.μ) φ₁ < 0)
    (hr : 0 < stepHeight κ (f F.μ) φ₂ ∧ stepHeight κ (f F.μ) φ₂ < wave v φ₂)
    (hrev : ∀ j ≠ F.μ, ∃ θ, f j θ ≠ 0 ∧ wave v θ ≠ 0 ∧ f j θ ≠ wave v θ ∧
      f j (θ + π) = -f j θ) :
    (F.stepQuadruple h).IsAdmissible := by
  classical
  have : CompactSpace S := F.isOfType.compactSpace
  have : T2Space S := F.isOfType.t2Space
  have : PreconnectedSpace S := F.isOfType.connectedSpace.toPreconnectedSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set M := F.stepQuadruple h with hMdef
  set W := ⋃ i : Fin 4, ⋃ c, range (M.curve i c) with hW
  suffices key : ∀ φ : S → ℤ, M.IsMultiPeriodicDomain φ → (∀ x ∉ W, 0 ≤ φ x) →
      ∀ x ∉ W, φ x = 0 by
    rintro φ hφ ⟨p, hp, hp0⟩
    constructor <;> by_contra hc <;> push Not at hc
    · exact hp0 (neg_eq_zero.1 (key _ (fun i => (hφ i).neg)
        (fun x hx => neg_nonneg.2 (hc x hx)) p hp))
    · exact hp0 (key φ hφ hc p hp)
  intro φ hφ hpos
  -- the cuts and the lift
  set g := stepHeight κ (f F.μ) with hgdef
  have hsmall : ∀ j s, |f j s| < 1 := fun j s => ((hfm j s).trans_lt hm).trans hρ
  have hvρ : ∀ s, |wave v s| < ρ := fun s => (hvm s).trans_lt hm
  have hv1 : ∀ (_ : Fin d) s, |wave v s| < 1 := fun _ s => (hvρ s).trans hρ
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hvm 0)
  have hρ0 : 0 < ρ := hm0.trans_lt hm
  have hw := F.isCurveFamily_winding a (b + 1)
  obtain ⟨C₀, hC₀⟩ := Isotopy.exists_cutFamily_of_circles (c := F.lower) F.lower_isSmoothEmbedding
    F.lower_disjoint
  obtain ⟨C₁, hC₁⟩ := Isotopy.exists_cutFamily_of_circles (c := F.winding a (b + 1))
    (F.isSmoothEmbedding_winding a (b + 1)) hw.disjoint
  obtain ⟨C₂, hC₂, hlift₂⟩ := Isotopy.exists_cutFamily_isotopic C₁ hC₁ h.middle.disjoint
    fun j => (hL.isSmoothCircleIsotopy_succ (a := a) (b := b) hf hper hsmall j).1
  obtain ⟨C₃, hC₃, hlift₃⟩ := Isotopy.exists_cutFamily_isotopic C₁ hC₁ h.last.disjoint
    fun j => (hL.isSmoothCircleIsotopy_succ (a := a) (b := b) (fun _ => Isotopy.contDiff_wave v)
      (fun _ => Isotopy.periodic_wave v) hv1 j).2
  set C : Fin 4 → CutFamily S (Fin d) := ![C₀, C₁, C₂, C₃] with hC
  have hcurve : ∀ i c, (C i).curve c = range (M.curve i c) := fun i c => by
    fin_cases i
    exacts [hC₀ c, hC₁ c, hC₂ c, hC₃ c]
  have hu : ∀ i, (C i).union = ⋃ c, range (M.curve i c) := fun i => iUnion_congr (hcurve i)
  have hall : (⋃ i, (C i).union) = W := iUnion_congr hu
  have hother : ∀ i, Isotopy.otherCuts C i = ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (M.curve j c) :=
    fun i => by simp only [Isotopy.otherCuts, hu]
  have hX : Isotopy.CrossesSeparately C := by
    intro i i' hne x hx
    rw [hu, hu] at hx
    refine ⟨?_, fun l hl hl' hxl => ?_⟩
    · rw [hu, hother]
      exact M.exists_isCrossingChart i ⟨hx.1, mem_iUnion₂.2 ⟨i', hne.symm, hx.2⟩⟩
    · rw [hu] at hxl
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxl
      exact (M.no_triple_point i i' l hne hl'.symm hl.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N, Λ, hΛ⟩ := Isotopy.exists_multiLift hX (b := range M.w) (φ := φ) fun i => by
    rw [hu, hother]
    exact hφ i
  obtain ⟨hN0, -⟩ := Isotopy.coeff_eq_zero_of_isotopic hΛ (fun i hi n => by
      rcases hi with rfl | rfl
      exacts [hlift₂ n, hlift₃ n])
    (fun x hx => by
      rw [hu, hu] at hx ⊢
      exact MOV.exists_isCrossingChart_of_crosses
        (Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint) hw
        (F.crosses_lower_winding a (b + 1)) hx)
    (w := F.wPoint) fun ψ hψ x hx => by
      rw [hu, hu] at hψ hx
      exact hnone ψ hψ x hx
  have hwW : F.wPoint ∉ ⋃ i, (C i).union := fun hm =>
    let ⟨i, hi⟩ := mem_iUnion.1 (show F.wPoint ∈ W from hall ▸ hm)
    M.w_notMem (0 : Fin 1) i hi
  have hw0 : φ F.wPoint = 0 := (hφ 0).2.1 _ ⟨(0 : Fin 1), rfl⟩
  -- the upper families in the bands
  set G := F.windingBand L a (b + 1) with hG
  have hB : ∀ j, Isotopy.IsBand (G j) := fun j => hL.isBand_windingBand j
  have hbands : IsBandSystem G := Isotopy.isBandSystem hB hL.windingBand_disjoint
  have hgraph : ∀ (j : Fin d) t, M.curve 1 j (Circle.exp t) = G j (t, 0) ∧
      (j ≠ F.μ → M.curve 2 j (Circle.exp t) = G j (t, f j t)) ∧
      M.curve 3 j (Circle.exp t) = G j (t, wave v t) := fun j t =>
    ⟨hL.winding_exp j t, fun hj => by
      show F.graphFamily L (a + 1) b f j (Circle.exp t) = _
      rw [hL.graphFamily_exp hper, F.windingBand_of_ne L _ _ hj, hG, F.windingBand_of_ne L _ _ hj],
      hL.graphFamily_exp (fun _ => Isotopy.periodic_wave v) j t⟩
  have hrange : ∀ i c, range (M.curve i c) = range fun t => M.curve i c (Circle.exp t) :=
    fun i c => (Circle.exp_surjective.range_comp (M.curve i c)).symm
  have hstrip : ∀ j ≠ F.μ, ∀ c : Fin 3, ∀ x ∈ (C c.succ).curve j,
      ∃ z : ℝ × ℝ, |z.2| ≤ m ∧ G j z = x := by
    intro j hj c x hx
    rw [hcurve, hrange] at hx
    obtain ⟨t, rfl⟩ := hx
    fin_cases c
    exacts [⟨_, by simpa using hm0, ((hgraph j t).1).symm⟩,
      ⟨_, hfm j t, ((hgraph j t).2.1 hj).symm⟩, ⟨_, hvm t, ((hgraph j t).2.2).symm⟩]
  have hmiss : ∀ j ≠ F.μ, ∀ i ≠ j, ∀ c : Fin 3,
      Disjoint ((C c.succ).curve j) (G i '' {z | |z.2| < 1}) := by
    intro j hj i hi c
    refine disjoint_left.2 fun x hx => ?_
    rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ := hstrip j hj c _ hx
    exact hi (hL.windingBand_disjoint j i z' z ((hz'.trans_lt hm).trans hρ) hz he).symm
  have hrest : ∀ (i : Fin d) {T : Set (ℝ × ℝ)}, (∀ z ∈ T, |z.2| < 1) →
      (i ≠ F.μ → ∀ c : Fin 3, N c.succ F.μ = 0) → ∀ (l : Fin 4) (j : Fin d),
      (l, j) ∉ range (fun c : Fin 3 => (c.succ, i)) →
        N l j = 0 ∨ Disjoint ((C l).curve j) (G i '' T) := by
    intro i T hT hμ l j hlj
    rcases eq_or_ne l 0 with rfl | hl0
    · exact Or.inl (congrFun hN0 j)
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hl0
    have hji : j ≠ i := fun e => hlj ⟨c, e ▸ rfl⟩
    rcases eq_or_ne j F.μ with rfl | hj
    · exact Or.inl (hμ hji.symm c)
    · exact Or.inr ((hmiss j hj i hji.symm c).mono_right (image_mono hT))
  -- zero next to the fibre of `w`
  set Θ := windingShift (1 / 2) (1 / 4) a (b + 1) with hΘ
  set τ := windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4))
  have hθ : -(1 / 4) ∈ Icc φ₁ φ₂ := ⟨hlo.le, hhi.le⟩
  set R := (fun σ : ℝ => F.band F.μ (F.s₀ + Θ (-(1 / 4)) + σ, -(1 / 4))) ''
    Icc (κ * ρ) (2 * π - κ * ρ) with hR
  obtain ⟨g₀, hg₀, hg₀φ⟩ := exists_continuousOn_lift hΛ
    (C := Isotopy.otherCuts C 0) fun i c hN => by
      refine fun x hx => Isotopy.mem_otherCuts.2 ⟨i, fun h0 => hN (by rw [h0, hN0]; rfl), ?_⟩
      exact mem_iUnion.2 ⟨c, hx⟩
  have hRU : R ⊆ (Isotopy.otherCuts C 0)ᶜ := by
    rintro _ ⟨σ, hσ, rfl⟩ hm
    obtain ⟨i, hi, hm⟩ := Isotopy.mem_otherCuts.1 hm
    rw [hu] at hm
    have hno := hL.band_notMem_step (a := a) (b := b) hper hsmall hvρ hρ (hin _ hθ).1.le
      (hin _ hθ).2 hσ.1 hσ.2
    fin_cases i
    exacts [hi rfl, hno (Or.inl (Or.inl hm)), hno (Or.inl (Or.inr hm)), hno (Or.inr hm)]
  have hκρ : κ * ρ ≤ ρ := mul_le_of_le_one_left hρ0.le hL.le_one
  have hwR : F.wPoint ∈ R := by
    have hΘw : Θ (-(1 / 4)) = -(2 * π * (a + τ)) := by
      simp only [hΘ, windingShift, windingTurns_middle a (b + 1)
        (show |(-(1 / 4) : ℝ)| ≤ 1 / 4 by norm_num), τ]
    have hπ := Real.pi_gt_three
    refine ⟨2 * π * τ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    show F.band F.μ (_, _) = _
    rw [wPoint, ← (F.isBand F.μ).periodic_int (-(a : ℤ)) F.s₀ (-(1 / 4)), hΘw]
    congr 2
    push_cast
    ring
  have hfib : ∀ r, r = ρ ∨ r = -ρ → G F.μ (-(1 / 4), r) ∈ R := by
    intro r hr
    have hπ := Real.pi_gt_three
    rw [hG, hL.windingBand_middle a (b + 1) (by norm_num)
      (by rcases hr with rfl | rfl <;> simpa [abs_of_pos hρ0] using hρ)]
    rcases hr with rfl | rfl
    · refine ⟨2 * π - κ * r, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [← (F.isBand F.μ).periodic_int 1 (F.s₀ - κ * r + _) (-(1 / 4))]
      exact congrArg (fun s => F.band F.μ (s, -(1 / 4))) (by push_cast; simp only [hΘ]; ring)
    · exact ⟨κ * ρ, ⟨le_rfl, by linarith⟩,
        congrArg (fun s => F.band F.μ (s, -(1 / 4))) (by simp only [hΘ]; ring)⟩
  have hRc : IsPreconnected R := isPreconnected_Icc.image _
    ((F.isBand _).contMDiff.continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
  have hzero : ∀ r, r = ρ ∨ r = -ρ →
      ∀ᶠ x in 𝓝 (G F.μ (-(1 / 4), r)), x ∉ ⋃ i, (C i).union → φ x = 0 := by
    intro r hr
    filter_upwards [eventually_eq_of_continuousOn (Isotopy.isClosed_otherCuts 0).isOpen_compl hg₀
      (hRU (hfib r hr))] with x hx hxo
    rw [← hg₀φ x hxo, hx, hRc.constant (hg₀.mono hRU) (hfib r hr) hwR, hg₀φ _ hwW, hw0]
  -- the window of the wound longitude
  have hgc : Continuous g := (contDiff_stepHeight κ (hf F.μ)).continuous
  have hwc : Continuous (wave v) := (Isotopy.contDiff_wave v).continuous
  have hNμ : ∀ c : Fin 3, N c.succ F.μ = 0 := by
    obtain ⟨θ₀, hθ₀, hθ₀'⟩ : ∃ θ₀ ∈ Ioo φ₁ φ₂, wave v θ₀ < g θ₀ ∧ g θ₀ < 0 :=
      ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT (hlo.trans hhi))).and <| nhdsWithin_le_nhds
        (((hwc.tendsto φ₁).eventually_lt (hgc.tendsto φ₁) hl.1).and
          ((hgc.tendsto φ₁).eventually_lt_const hl.2))).exists
    obtain ⟨θ₁, hθ₁, hθ₁'⟩ : ∃ θ₁ ∈ Ioo φ₁ φ₂, 0 < g θ₁ ∧ g θ₁ < wave v θ₁ :=
      ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT (hlo.trans hhi))).and <| nhdsWithin_le_nhds
        (((hgc.tendsto φ₂).eventually_const_lt hr.1).and
          ((hgc.tendsto φ₂).eventually_lt (hwc.tendsto φ₂) hr.2))).exists
    have habs : ∀ t ∈ Ioo φ₁ φ₂, ∀ c : Fin 3, |![(0 : ℝ → ℝ), g, wave v] c t| < ρ := by
      intro t ht c
      fin_cases c
      exacts [by simpa using hρ0, (hin t (Ioo_subset_Icc_self ht)).2, hvρ t]
    have hwin : φ₂ ≤ φ₁ + 2 * π := by
      linarith [(abs_lt.1 (hin _ ⟨le_rfl, (hlo.trans hhi).le⟩).1).1,
        (abs_lt.1 (hin _ ⟨(hlo.trans hhi).le, le_rfl⟩).1).2, Real.pi_gt_three]
    refine coeff_eq_zero_of_window hbands hwin hΛ (s := fun c : Fin 3 => (c.succ, F.μ))
      (fun c c' e => Fin.succ_injective _ (congrArg Prod.fst e))
      (f := ![0, g, wave v])
      (fun c => by fin_cases c; exacts [continuousOn_const, hgc.continuousOn, hwc.continuousOn])
      (fun c t ht => abs_lt.1 ((habs t ht c).trans hρ)) (fun c p hp => ?_)
      (hrest F.μ (fun z hz => abs_lt.2 hz.2) fun h' => absurd rfl h')
      (t := -(1 / 4)) (yl := -ρ) (yh := ρ) ⟨hlo, hhi⟩ (by linarith) hρ
      (fun c => (abs_lt.1 (habs _ ⟨hlo, hhi⟩ c)).1) (fun c => (abs_lt.1 (habs _ ⟨hlo, hhi⟩ c)).2)
      (hzero _ (Or.inr rfl)) (hzero _ (Or.inl rfl)) (fun x hx => hpos x (hall ▸ hx)) hθ₀ hθ₁
      (fun c c' e => ?_) fun c c' e => ?_
    · have hp1 : |p.2| < 1 := abs_lt.2 hp.2
      obtain ⟨hpI, hpg⟩ := hin p.1 (Ioo_subset_Icc_self hp.1)
      rw [hcurve]
      fin_cases c
      · refine ⟨fun hx => hL.eq_of_windingBand_mem (a := a) (b := b + 1) (j := F.μ) (f := 0)
          (fun _ _ => rfl) (fun _ _ => by simp) hp1 ?_, fun hx => ⟨Circle.exp p.1, ?_⟩⟩
        · rw [hL.graphFamily_zero]
          exact mem_iUnion.2 ⟨F.μ, hx⟩
        exact ((hgraph F.μ p.1).1).trans (congrArg (G F.μ) (Prod.ext rfl hx.symm))
      · refine ⟨fun hx => hL.eq_stepHeight_of_mem hper hsmall
          (hpI.le.trans (by linarith [Real.pi_gt_three])) hp1 (hpg.trans hρ)
          (mem_iUnion.2 ⟨F.μ, hx⟩), fun hx => ⟨Circle.exp p.1, ?_⟩⟩
        exact (hL.graphFamily_succ_exp hper hsmall (hpg.trans hρ)).trans
          (congrArg (G F.μ) (Prod.ext rfl hx.symm))
      · refine ⟨fun hx => hL.eq_of_windingBand_mem (fun _ => Isotopy.periodic_wave v) hv1 hp1
          (mem_iUnion.2 ⟨F.μ, hx⟩), fun hx => ⟨Circle.exp p.1, ?_⟩⟩
        exact ((hgraph F.μ p.1).2.2).trans (congrArg (G F.μ) (Prod.ext rfl hx.symm))
    all_goals fin_cases c <;> fin_cases c' <;> simp at e ⊢ <;> linarith
  -- outside closed strips it is zero, so the other bands carry no coefficient
  set K := (⋃ i, G i '' (univ ×ˢ Icc (-m) m))ᶜ with hK
  have hKo : IsOpen K :=
    (isClosed_iUnion_of_finite fun i => (hB i).isClosed_image_middle).isOpen_compl
  have hKc : IsPreconnected K := by
    refine isPreconnected_compl_closed_strips hB hL.windingBand_disjoint hm0 (hm.trans hρ) ?_
    convert F.isPreconnected_winding a (b + 1) using 1
    simp only [circleSet]
    refine congrArg _ (iUnion_congr fun j => ?_)
    rw [← Circle.exp_surjective.range_comp (F.winding a (b + 1) j)]
    exact congrArg range (funext fun s => (hL.winding_exp j s).symm)
  have hedge : ∀ i t r, |r| = ρ → G i (t, r) ∈ K := fun i t r hr hmem => by
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hmem
    have hz1 : |z.2| ≤ m := abs_le.2 hz.2
    obtain rfl := hL.windingBand_disjoint j i z (t, r) ((hz1.trans_lt hm).trans hρ)
      (hr.trans_lt hρ) he
    rw [((hB j).injective z (t, r) ((hz1.trans_lt hm).trans hρ) (hr.trans_lt hρ) he).1, hr] at hz1
    exact hm.not_ge hz1
  obtain ⟨g₁, hg₁, hg₁φ⟩ := exists_continuousOn_lift hΛ (C := Kᶜ) fun i j hN => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact absurd (congrFun hN0 j) hN
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hi
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hstrip j (fun e => hN (e ▸ hNμ c)) c x hx
    rw [hK, compl_compl]
    exact mem_iUnion.2 ⟨j, z, ⟨mem_univ _, abs_le.1 hz⟩, rfl⟩
  rw [compl_compl] at hg₁
  have hg₁0 : g₁ (G F.μ (-(1 / 4), ρ)) = 0 := by
    have hP : G F.μ (-(1 / 4), ρ) ∈ K := hedge _ _ _ (abs_of_pos hρ0)
    obtain ⟨O, hO, hOo, hPO⟩ := _root_.eventually_nhds_iff.1
      ((eventually_eq_of_continuousOn hKo hg₁ hP).and (hzero ρ (Or.inl rfl)))
    obtain ⟨x, hxO, hx⟩ :=
      (Isotopy.dense_compl_iUnion (F := C)).inter_open_nonempty O hOo ⟨_, hPO⟩
    rw [← (hO x hxO).1, hg₁φ x hx, (hO x hxO).2 hx]
  have hKzero : ∀ {i : Fin d} {r : ℝ}, |r| = ρ →
      ∀ᶠ x in 𝓝 (G i (0, r)), x ∉ ⋃ i, (C i).union → φ x = 0 := by
    intro i r hr
    filter_upwards [eventually_eq_of_continuousOn hKo hg₁ (hedge i 0 r hr)] with x hx hxo
    rw [← hg₁φ x hxo, hx, hKc.constant hg₁ (hedge i 0 r hr) (hedge _ _ _ (abs_of_pos hρ0)), hg₁0]
  have hNj : ∀ j ≠ F.μ, ∀ c : Fin 3, N c.succ j = 0 := by
    intro j hj
    obtain ⟨θ, h0, hw', hne, hanti⟩ := hrev j hj
    have habs : ∀ t, ∀ c : Fin 3, |![(0 : ℝ → ℝ), f j, wave v] c t| < ρ := fun t c => by
      fin_cases c
      exacts [by simpa using hρ0, (hfm j t).trans_lt hm, hvρ t]
    have hneg : ∀ c : Fin 3,
        ![(0 : ℝ → ℝ), f j, wave v] c (θ + π) = -![(0 : ℝ → ℝ), f j, wave v] c θ := fun c => by
      fin_cases c
      exacts [by simp, hanti, by simp [wave, Real.sin_add_pi, Real.cos_add_pi]; ring]
    refine HS.coeff_eq_zero_of_band hbands hΛ (l := j) (s := fun c : Fin 3 => (c.succ, j))
      (fun c c' e => Fin.succ_injective _ (congrArg Prod.fst e)) (f := ![0, f j, wave v])
      (fun c => by fin_cases c; exacts [continuous_const, (hf j).continuous, hwc])
      (fun c => by
        fin_cases c
        exacts [fun _ => rfl, hper j, Isotopy.periodic_wave v])
      (fun c t => abs_lt.1 ((habs t c).trans hρ)) (fun c => ?_)
      (hrest j (fun z hz => abs_lt.2 hz.2) fun _ => hNμ)
      (lo := (0, -ρ)) (hi := (0, ρ)) ⟨mem_univ _, by linarith, by linarith⟩
      ⟨mem_univ _, by linarith, hρ⟩
      (fun c => (abs_lt.1 (habs 0 c)).1) (fun c => (abs_lt.1 (habs 0 c)).2)
      (hKzero (by rw [abs_neg, abs_of_pos hρ0])) (hKzero (abs_of_pos hρ0)) (θ₀ := θ)
      (θ₁ := θ + π) (fun c c' e => ?_) (fun c c' e => ?_)
      fun _ _ y _ _ => Eventually.of_forall fun x hx => hpos x (hall ▸ hx)
    · rw [hcurve, hrange]
      fin_cases c
      exacts [congrArg range (funext fun t => (hgraph j t).1),
        congrArg range (funext fun t => (hgraph j t).2.1 hj),
        congrArg range (funext fun t => (hgraph j t).2.2)]
    · fin_cases c <;> fin_cases c' <;> simp at e ⊢ <;>
        first
        | exact h0 e
        | exact h0 e.symm
        | exact hw' e
        | exact hw' e.symm
        | exact hne e
        | exact hne e.symm
    · simp only [hneg]
      linarith
  -- so it is constant
  intro x hx
  obtain ⟨g₂, hg₂, hg₂φ⟩ := exists_continuousOn_lift hΛ (C := (∅ : Set S)) fun i j hN => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact absurd (congrFun hN0 j) hN
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hi
    rcases eq_or_ne j F.μ with rfl | hj
    exacts [absurd (hNμ c) hN, absurd (hNj j hj c) hN]
  rw [← hg₂φ x (hall ▸ hx), (isPreconnected_univ (α := S)).constant
    (hg₂.mono fun _ _ => notMem_empty _)
    (mem_univ x) (mem_univ F.wPoint), hg₂φ _ hwW, hw0]

end IsLongitudeBand

end FloerAnalysis.Surgery.WindingFrame
