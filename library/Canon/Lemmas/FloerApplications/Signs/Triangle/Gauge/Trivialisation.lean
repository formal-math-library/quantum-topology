/-
A frame along a triangle in a complex manifold that is complex linear everywhere.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Structure
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.TurnPath

/-!
# Complex linear frames along triangles

The structure in the frame is turned onward from the chart at the left end: across to the middle
line, along it, and from there horizontally to every point outside a small square at the origin.
Retracting small neighbourhoods of the origin and of the right end gives a field of invertible
maps that carries `i` to the structure and is, in the chart at each corner, eventually the inverse
of the frame times a constant.

## Main results

* `FarFloer.Signs.exists_triangle_trivialisation`: the global frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The push out of a small square at the origin. -/
def cornerRetract (ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let μ := Real.smoothTransition ((16 * ρ ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) / (7 * ρ ^ 2))
  ((1 - μ) * p.1 + μ * (3 * ρ), (1 - μ) * p.2)

/-- The push is smooth. -/
theorem contDiff_cornerRetract (ρ : ℝ) : ContDiff ℝ ∞ (cornerRetract ρ) := by
  have hμ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Real.smoothTransition ((16 * ρ ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) / (7 * ρ ^ 2)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const _)
  exact (((contDiff_const.sub hμ).mul contDiff_fst).add (hμ.mul contDiff_const)).prodMk
    ((contDiff_const.sub hμ).mul contDiff_snd)

/-- The push on the strip: outside the larger square the identity, inside the smaller one
constant, always outside the square of size `ρ`. -/
theorem cornerRetract_spec {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 3) {p : ℝ × ℝ} (hp : p ∈ strip) :
    cornerRetract ρ p ∈ strip ∧ ρ ≤ ‖cornerRetract ρ p‖ ∧
      ‖cornerRetract ρ p‖ ≤ max ‖p‖ (3 * ρ) ∧ (4 * ρ ≤ ‖p‖ → cornerRetract ρ p = p) ∧
      (‖p‖ ≤ 2 * ρ → cornerRetract ρ p = (3 * ρ, 0)) := by
  set μ := Real.smoothTransition ((16 * ρ ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) / (7 * ρ ^ 2)) with hμ
  have m0 : 0 ≤ μ := Real.smoothTransition.nonneg _
  have m1 : μ ≤ 1 := Real.smoothTransition.le_one _
  have e : cornerRetract ρ p = ((1 - μ) * p.1 + μ * (3 * ρ), (1 - μ) * p.2) := rfl
  have hs := hp.1
  have h7 : 0 < 7 * ρ ^ 2 := by positivity
  have hn1 : p.1 ≤ ‖p‖ := (le_abs_self _).trans (norm_fst_le p)
  have hn2 : |p.2| ≤ ‖p‖ := norm_snd_le p
  have hmax : ‖p‖ = max p.1 |p.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hsq : p.2 ^ 2 = |p.2| ^ 2 := (sq_abs _).symm
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [e]
    exact ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, mem_univ _⟩
  · rw [e, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (1 - μ) * p.1 + μ * (3 * ρ) by nlinarith [hs.1]), abs_mul,
      abs_of_nonneg (sub_nonneg.2 m1)]
    by_cases hm : 1 / 2 ≤ μ
    · exact le_max_of_le_left (by nlinarith [hs.1, mul_nonneg (sub_nonneg.2 m1) hs.1])
    · have hlt : 9 * ρ ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
        by_contra hc
        refine hm ?_
        rw [hμ, Real.smoothTransition.one_of_one_le
          ((one_le_div h7).2 (by linarith [not_lt.1 hc]))]
        norm_num
      rcases le_total p.1 |p.2| with h | h
      · have h2 : 2 * ρ < |p.2| := by nlinarith [hs.1, abs_nonneg p.2]
        exact le_max_of_le_right (by nlinarith [not_le.1 hm])
      · have h2 : 2 * ρ < p.1 := by nlinarith [hs.1, abs_nonneg p.2]
        exact le_max_of_le_left (by nlinarith [not_le.1 hm])
  · rw [e, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hs.1])]
      nlinarith [le_max_left ‖p‖ (3 * ρ), le_max_right ‖p‖ (3 * ρ)]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 m1)]
      nlinarith [le_max_left ‖p‖ (3 * ρ), abs_nonneg p.2]
  · have hge : 16 * ρ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rw [hsq]
      rw [hmax, le_max_iff] at h
      rcases h with h | h
      · nlinarith [abs_nonneg p.2]
      · nlinarith [hs.1]
    rw [e, hμ, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) h7.le)]
    simp
  · rw [e, hμ, Real.smoothTransition.one_of_one_le ((one_le_div h7).2 (by
      rw [hsq]
      nlinarith [hs.1, abs_nonneg p.2]))]
    simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- A field intertwining on `D`, read in the chart at `z` at retracted points of `E`, is one on
`E`; where the retraction is the identity it is the field. -/
theorem exists_retracted (hr : IsOverTriangle r K ψ) {z : X} {E D : Set (ℝ × ℝ)}
    (hE : E ⊆ triangleStrip)
    (hEz : ∀ p ∈ E, r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hgD : ∀ p ∈ E, g p ∈ D ∧ g p ∈ E)
    {Φ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hΦ : ContDiffOn ℝ ∞ Φ D)
    (hΦp : ∀ p ∈ D, IsUnit (Φ p) ∧
      frameStructure r p * Φ p = Φ p * FloerAnalysis.Gauge.mulI d) :
    ∃ Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ Ψ E ∧
      (∀ p ∈ E, IsUnit (Ψ p) ∧ frameStructure r p * Ψ p = Ψ p * FloerAnalysis.Gauge.mulI d ∧
        (g p = p → Ψ p = Φ p)) ∧
      ∀ p₀ ∈ E, g p₀ = p₀ → IsUnit (r.frameInChart z p₀ * Φ p₀) ∧
        Commute (r.frameInChart z p₀ * Φ p₀) (FloerAnalysis.Gauge.mulI d) ∧
        ∀ p ∈ E, g p = p₀ →
          Ψ p = Ring.inverse (r.frameInChart z p) * (r.frameInChart z p₀ * Φ p₀) := by
  have hu : ∀ p ∈ E, IsUnit (r.frameInChart z p) := fun p hp =>
    frameInChart_inverse (hr.2.1 p (hE hp)) (hEz p hp)
  have hfs : ContDiffOn ℝ ∞ (r.frameInChart z) E := fun p hp =>
    (contDiffWithinAt_triangleFrameInChart hr (hE hp) (hEz p hp)).1.mono hE
  set C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => r.frameInChart z p * Φ p with hC
  have hCp : ∀ p ∈ E, p ∈ D → IsUnit (C p) ∧ Commute (C p) (FloerAnalysis.Gauge.mulI d) :=
    fun p hp hpD => ⟨(hu p hp).mul (hΦp p hpD).1,
      commute_frameInChart_triangle hr (hE hp) (hEz p hp) (hΦp p hpD).2⟩
  refine ⟨fun p => Ring.inverse (r.frameInChart z p) * C (g p), ?_, fun p hp => ?_,
    fun p₀ hp₀ h₀ => ?_⟩
  · refine (contDiffOn_inverse hfs hu).clm_comp ?_
    exact ((hfs.mono inter_subset_left).clm_comp (hΦ.mono inter_subset_right) :
      ContDiffOn ℝ ∞ C (E ∩ D)).comp hg.contDiffOn fun p hp => ⟨(hgD p hp).2, (hgD p hp).1⟩
  · obtain ⟨hgu, hgc⟩ := hCp (g p) (hgD p hp).2 (hgD p hp).1
    refine ⟨(hu p hp).ringInverse.mul hgu,
      triangleStructure_mul_inverse hr (hE hp) (hEz p hp) hgc, fun h => ?_⟩
    simp only [hC, h]
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (hu p hp), one_mul]
  · have hpD : p₀ ∈ D := h₀ ▸ (hgD p₀ hp₀).1
    exact ⟨(hCp p₀ hp₀ hpD).1, (hCp p₀ hp₀ hpD).2, fun p _ h => by simp only [hC, h]⟩

/-- The frame carried from the chart at the left end to the part of the triangle outside a square
at the origin and before the time `b`. -/
theorem exists_spread (hr : IsOverTriangle r K ψ) {a b ρ : ℝ} (ha : a ≤ -2) (hb : a ≤ b)
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2)
    (hx : ∀ p ∈ triangleStrip, p.2 ≤ a → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) :
    ∃ Φ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ Φ (strip ∩ {p | p.2 ≤ b ∧ ρ ≤ ‖p‖}) ∧
      ∀ p ∈ strip ∩ {p | p.2 ≤ b ∧ ρ ≤ ‖p‖}, IsUnit (Φ p) ∧
        frameStructure r p * Φ p = Φ p * FloerAnalysis.Gauge.mulI d ∧
        (p.2 ≤ a - 1 → Φ p = Ring.inverse (r.frameInChart x p)) := by
  set D : Set (ℝ × ℝ) := strip ∩ {p | p.2 ≤ b ∧ ρ ≤ ‖p‖}
  set K₀ : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (a - 1) b) ∩ {p | ρ ≤ ‖p‖} with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hK₀s : K₀ ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h => by
    have : ‖p‖ = 0 := by rw [mem_singleton_iff.1 h, norm_zero]
    linarith [show ρ ≤ ‖p‖ from hp.2]⟩
  set c : ℝ → ℝ := fun t => Real.smoothTransition (t - (a - 1)) with hc
  have hcs : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  set σ : ℝ × ℝ → ℝ := fun p => p.1 + c p.2 * (1 / 2 - p.1) with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_fst.add ((hcs.comp contDiff_snd).mul (contDiff_const.sub contDiff_fst))
  have hσI : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → σ p ∈ Icc (0 : ℝ) 1 := fun p hp => by
    have c0 := Real.smoothTransition.nonneg (p.2 - (a - 1))
    have c1 := Real.smoothTransition.le_one (p.2 - (a - 1))
    simp only [hσ, hc]
    constructor <;> nlinarith [hp.1, hp.2]
  have hset : ContDiff ℝ ∞ fun p : ℝ × ℝ => settle a p.2 :=
    (contDiff_settle a).comp contDiff_snd
  have hnear : ∀ p ∈ D, p.2 ≤ a - 1 → settle a p.2 = p.2 ∧ σ p = p.1 ∧ p ∈ triangleStrip :=
    fun p hp h => ⟨settle_of_le h, by
      simp [hσ, hc, Real.smoothTransition.zero_of_nonpos (show p.2 - (a - 1) ≤ 0 by linarith)],
      hp.1, fun h0 => by
        rw [mem_singleton_iff.1 h0, Prod.snd_zero] at h
        linarith⟩
  have hfar : ∀ u : ℝ × ℝ, u.1 ∈ Icc (0 : ℝ) 1 → u.2 ∈ Icc (a - 1) b →
      (u.2 ≤ a ∨ ρ ≤ u.1 ∨ ρ ≤ |u.2|) → u ∈ K₀ := by
    intro u h1 h2 h
    refine ⟨⟨h1, h2⟩, ?_⟩
    show ρ ≤ ‖u‖
    rcases h with h | h | h
    · exact (show ρ ≤ |u.2| by rw [abs_of_nonpos (by linarith)]; linarith).trans (norm_snd_le u)
    · exact (h.trans (le_abs_self _)).trans (norm_fst_le u)
    · exact h.trans (norm_snd_le u)
  have hsa : ∀ t : ℝ, a - 1 ≤ t → settle a t ∈ Icc (a - 1) b := fun t ht =>
    ⟨(le_min (by linarith) ht).trans (min_le_settle a t), (settle_le a t).trans hb⟩
  have hsm := contDiffOn_triangleStructure hr
  have hsq : ∀ p ∈ triangleStrip, frameStructure r p * frameStructure r p = -1 := fun p hp =>
    triangleStructure_mul_self hr hp
  -- across at early times
  have h0S : ∀ p ∈ D, ((p.1, settle a p.2) : ℝ × ℝ) ∈ triangleStrip := fun p hp =>
    ⟨⟨hp.1.1, mem_univ _⟩, fun h => by
      have := congrArg Prod.snd (mem_singleton_iff.1 h)
      simp at this
      linarith [settle_le a p.2]⟩
  have h0z : ∀ p ∈ D, r.map (p.1, settle a p.2) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source :=
    fun p hp => hx _ (h0S p hp) (settle_le a p.2)
  have hseg₁ : ∀ p ∈ D,
      ((p.1, settle a p.2) = (σ p, settle a p.2) ∧ (p.1, settle a p.2) ∈ triangleStrip) ∨
      ∀ l ∈ Icc (0 : ℝ) 1,
        (p.1, settle a p.2) + l • ((σ p, settle a p.2) - (p.1, settle a p.2)) ∈ K₀ :=
    fun p hp => by
    rcases le_total p.2 (a - 1) with h | h
    · obtain ⟨-, e2, -⟩ := hnear p hp h
      exact Or.inl ⟨by rw [e2], h0S p hp⟩
    · refine Or.inr fun l hl => hfar _ ?_ ?_ (Or.inl ?_) <;>
        simp only [Prod.mk_sub_mk, sub_self, Prod.smul_mk, Prod.mk_add_mk, mul_zero, add_zero,
          smul_eq_mul]
      · constructor <;> nlinarith [hl.1, hl.2, hp.1.1.1, hp.1.1.2, (hσI p hp.1.1).1,
          (hσI p hp.1.1).2]
      · exact hsa p.2 h
      · exact settle_le a p.2
  obtain ⟨Φ₁, hΦ₁, hp₁⟩ := exists_turn_segment hsm hsq hK₀c hK₀s (D := D)
    (P := fun p => (p.1, settle a p.2)) (Q := fun p => (σ p, settle a p.2))
    (contDiff_fst.prodMk hset) (hσs.prodMk hset) hseg₁
    (Φ₀ := fun p => Ring.inverse (r.frameInChart x (p.1, settle a p.2)))
    (contDiffOn_inverse (fun p hp =>
      (contDiffWithinAt_triangleFrameInChart hr (h0S p hp) (h0z p hp)).1.comp p
        (f := fun q : ℝ × ℝ => (q.1, settle a q.2))
        (contDiff_fst.prodMk hset).contDiffAt.contDiffWithinAt fun q hq => h0S q hq)
      fun p hp => frameInChart_inverse (hr.2.1 _ (h0S p hp)) (h0z p hp))
    (fun p hp => ⟨(frameInChart_inverse (hr.2.1 _ (h0S p hp)) (h0z p hp)).ringInverse, by
      simpa using triangleStructure_mul_inverse hr (h0S p hp) (h0z p hp) (Commute.one_left _)⟩)
  -- along the middle line
  have hseg₂ : ∀ p ∈ D, ((σ p, settle a p.2) = (σ p, p.2) ∧ (σ p, settle a p.2) ∈ triangleStrip) ∨
      ∀ l ∈ Icc (0 : ℝ) 1, (σ p, settle a p.2) + l • ((σ p, p.2) - (σ p, settle a p.2)) ∈ K₀ :=
    fun p hp => by
    rcases le_total p.2 (a - 1) with h | h
    · obtain ⟨e1, e2, e3⟩ := hnear p hp h
      exact Or.inl ⟨by rw [e1], by rw [e1, e2]; exact e3⟩
    · refine Or.inr fun l hl => hfar _ ?_ ?_ ?_ <;>
        simp only [Prod.mk_sub_mk, sub_self, Prod.smul_mk, Prod.mk_add_mk, mul_zero, add_zero,
          smul_eq_mul]
      · exact hσI p hp.1.1
      · obtain ⟨e1, e2⟩ := hsa p.2 h
        constructor <;> nlinarith [hl.1, hl.2, show p.2 ≤ b from hp.2.1]
      · rcases le_total a p.2 with h' | h'
        · refine Or.inr (Or.inl ?_)
          simp only [hσ, hc, Real.smoothTransition.one_of_one_le
            (show 1 ≤ p.2 - (a - 1) by linarith)]
          linarith
        · refine Or.inl ?_
          nlinarith [hl.1, hl.2, settle_le a p.2]
  obtain ⟨Φ₂, hΦ₂, hp₂⟩ := exists_turn_segment hsm hsq hK₀c hK₀s (D := D)
    (P := fun p => (σ p, settle a p.2)) (Q := fun p => (σ p, p.2)) (hσs.prodMk hset)
    (hσs.prodMk contDiff_snd) hseg₂ hΦ₁
    (fun p hp => ⟨(hp₁ p hp).1, (hp₁ p hp).2.1⟩)
  -- across to the point
  have hseg₃ : ∀ p ∈ D, ((σ p, p.2) = p ∧ (σ p, p.2) ∈ triangleStrip) ∨
      ∀ l ∈ Icc (0 : ℝ) 1, (σ p, p.2) + l • (p - (σ p, p.2)) ∈ K₀ :=
    fun p hp => by
    rcases le_total p.2 (a - 1) with h | h
    · obtain ⟨-, e2, e3⟩ := hnear p hp h
      exact Or.inl ⟨by rw [e2], by rw [e2]; exact e3⟩
    · refine Or.inr fun l hl => hfar _ ?_ ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
          Prod.snd_sub, sub_self, smul_eq_mul, mul_zero, add_zero]
      · constructor <;> nlinarith [hl.1, hl.2, hp.1.1.1, hp.1.1.2, (hσI p hp.1.1).1,
          (hσI p hp.1.1).2]
      · exact ⟨h, hp.2.1⟩
      · rcases le_total a p.2 with h' | h'
        · rcases le_or_gt ρ |p.2| with h'' | h''
          · exact Or.inr (Or.inr h'')
          · refine Or.inr (Or.inl ?_)
            have hs : ρ ≤ p.1 := by
              have hn : ρ ≤ ‖p‖ := hp.2.2
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1.1.1,
                le_max_iff] at hn
              exact hn.resolve_right (not_le.2 h'')
            simp only [hσ, hc, Real.smoothTransition.one_of_one_le
              (show 1 ≤ p.2 - (a - 1) by linarith)]
            nlinarith [hl.1, hl.2]
        · exact Or.inl h'
  obtain ⟨Φ₃, hΦ₃, hp₃⟩ := exists_turn_segment hsm hsq hK₀c hK₀s (D := D)
    (P := fun p => (σ p, p.2)) (Q := fun p => p) (hσs.prodMk contDiff_snd) contDiff_id
    hseg₃ hΦ₂ (fun p hp => ⟨(hp₂ p hp).1, (hp₂ p hp).2.1⟩)
  refine ⟨Φ₃, hΦ₃, fun p hp => ⟨(hp₃ p hp).1, (hp₃ p hp).2.1, fun h => ?_⟩⟩
  obtain ⟨e1, e2, -⟩ := hnear p hp h
  rw [(hp₃ p hp).2.2 (by simp [e2]), (hp₂ p hp).2.2 (by simp [e1]),
    (hp₁ p hp).2.2 (by simp [e2]), e1]

/-- **The frame.** A smooth field of invertible maps on the triangle intertwines `i` with the
structure in the frame and is, in the chart at each corner, eventually the inverse of the frame
times a constant, one at the left end. -/
theorem exists_triangle_trivialisation (hr : IsOverTriangle r K ψ) :
    ∃ (Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (cy cv : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (T ε : ℝ), 0 < T ∧ 0 < ε ∧ ε < 1 / 2 ∧ ContDiffOn ℝ ∞ Θ triangleStrip ∧
      (∀ p ∈ triangleStrip,
        IsUnit (Θ p) ∧ frameStructure r p * Θ p = Θ p * FloerAnalysis.Gauge.mulI d) ∧
      (IsUnit cy ∧ Commute cy (FloerAnalysis.Gauge.mulI d)) ∧
      (IsUnit cv ∧ Commute cv (FloerAnalysis.Gauge.mulI d)) ∧
      (∀ p ∈ triangleStrip, p.2 ≤ -T → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source ∧
        Θ p = Ring.inverse (r.frameInChart x p)) ∧
      (∀ p ∈ triangleStrip, T ≤ p.2 → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) v).source ∧
        Θ p = Ring.inverse (r.frameInChart v p) * cv) ∧
      ∀ p ∈ triangleStrip, ‖p‖ < ε → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) y).source ∧
        Θ p = Ring.inverse (r.frameInChart y p) * cy := by
  obtain ⟨T₀, ε₀, hT₀, hε₀, hε₀2, hx, hv, hy⟩ := exists_triangle_charts hr
  set T₁ := max T₀ 2
  have hT₁ : T₀ ≤ T₁ ∧ 2 ≤ T₁ := ⟨le_max_left _ _, le_max_right _ _⟩
  set b := T₁ + 2 with hb
  set ρ := ε₀ / 20 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 40 := by simp only [hρdef]; linarith
  obtain ⟨Φ, hΦs, hΦp⟩ := exists_spread hr (a := -T₁) (b := b) (by linarith) (by linarith) hρ
    (by linarith) fun p hp h => hx p hp (by linarith)
  set D : Set (ℝ × ℝ) := strip ∩ {p | p.2 ≤ b ∧ ρ ≤ ‖p‖}
  have hD : D ⊆ triangleStrip := fun p hp => ⟨hp.1, fun h => by
    have := hp.2.2
    rw [mem_singleton_iff.1 h, norm_zero] at this
    linarith⟩
  -- near the origin
  set Ey : Set (ℝ × ℝ) := triangleStrip ∩ {p | ‖p‖ < 5 * ρ}
  obtain ⟨Ψy, hΨys, hΨy, hcy⟩ := exists_retracted hr (z := y) (E := Ey) (D := D) inter_subset_left
    (fun p hp => hy p hp.1 (by
      have : ‖p‖ < 5 * ρ := hp.2
      simp only [hρdef] at this
      linarith))
    (contDiff_cornerRetract ρ) (fun p hp => by
      obtain ⟨h1, h2, h3, -, -⟩ := cornerRetract_spec hρ (by linarith) hp.1.1
      have h3' : ‖cornerRetract ρ p‖ < 5 * ρ :=
        h3.trans_lt (max_lt hp.2 (by linarith))
      refine ⟨⟨h1, ?_, h2⟩, ⟨h1, fun h => ?_⟩, h3'⟩
      · show (cornerRetract ρ p).2 ≤ b
        linarith [le_abs_self (cornerRetract ρ p).2, norm_snd_le (cornerRetract ρ p),
          show |(cornerRetract ρ p).2| = ‖(cornerRetract ρ p).2‖ from rfl]
      · rw [mem_singleton_iff.1 h, norm_zero] at h2
        linarith) hΦs fun p hp => ⟨(hΦp p hp).1, (hΦp p hp).2.1⟩
  set p₀ : ℝ × ℝ := (3 * ρ, 0)
  have hp₀n : ‖p₀‖ = 3 * ρ := by simp [p₀, abs_of_pos hρ, hρ.le]
  have hp₀ : p₀ ∈ strip := ⟨⟨by simp [p₀, hρ.le], by simp [p₀]; linarith⟩, mem_univ _⟩
  have hp₀E : p₀ ∈ Ey := ⟨⟨hp₀, fun h => by
    rw [mem_singleton_iff.1 h, norm_zero] at hp₀n; linarith⟩,
    show ‖p₀‖ < 5 * ρ by linarith⟩
  have hp₀g : cornerRetract ρ p₀ = p₀ := by
    have e : (16 * ρ ^ 2 - (p₀.1 ^ 2 + p₀.2 ^ 2)) / (7 * ρ ^ 2) = 1 := by
      rw [div_eq_one_iff_eq (by positivity)]
      simp [p₀]
      ring
    simp only [cornerRetract, e, Real.smoothTransition.one]
    simp [p₀]
  -- near the right end
  set lam : ℝ → ℝ := fun t => Real.smoothTransition (t - (T₁ + 1))
  have hlams : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  set gv : ℝ × ℝ → ℝ × ℝ := fun q => ((1 - lam q.2) * q.1, settle b q.2)
  set Ev : Set (ℝ × ℝ) := strip ∩ {q | T₁ ≤ q.2}
  have hEv : Ev ⊆ triangleStrip := fun p hp => ⟨hp.1, fun h => by
    have := hp.2
    rw [mem_ofPred_eq, mem_singleton_iff.1 h, Prod.snd_zero] at this
    linarith⟩
  have hgv : ∀ q ∈ Ev, gv q ∈ D ∧ gv q ∈ Ev := fun q hq => by
    have h0 := Real.smoothTransition.nonneg (q.2 - (T₁ + 1))
    have h1 := Real.smoothTransition.le_one (q.2 - (T₁ + 1))
    have ht : T₁ ≤ (gv q).2 := (le_min (by linarith) hq.2).trans (min_le_settle b q.2)
    have hs : (gv q).1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> simp only [gv, lam] <;> nlinarith [hq.1.1.1, hq.1.1.2]
    refine ⟨⟨⟨hs, mem_univ _⟩, settle_le b q.2, ?_⟩, ⟨hs, mem_univ _⟩, ht⟩
    exact (show ρ ≤ |(gv q).2| by linarith [le_abs_self (gv q).2]).trans (norm_snd_le (gv q))
  obtain ⟨Ψv, hΨvs, hΨv, hcv⟩ := exists_retracted hr (z := v) (E := Ev) (D := D) hEv
    (fun p hp => hv p (hEv hp) (hT₁.1.trans hp.2))
    (((contDiff_const.sub (hlams.comp contDiff_snd)).mul contDiff_fst).prodMk
      ((contDiff_settle b).comp contDiff_snd) : ContDiff ℝ ∞ gv) hgv hΦs
    fun p hp => ⟨(hΦp p hp).1, (hΦp p hp).2.1⟩
  set p₁ : ℝ × ℝ := (0, b)
  have hp₁E : p₁ ∈ Ev := ⟨⟨by simp [p₁], mem_univ _⟩, show T₁ ≤ b by linarith⟩
  have hgv₁ : ∀ q ∈ Ev, b ≤ q.2 → gv q = p₁ := fun q _ ht => by
    simp [gv, lam, p₁, settle_of_ge ht,
      Real.smoothTransition.one_of_one_le (show 1 ≤ q.2 - (T₁ + 1) by linarith)]
  obtain ⟨hcvu, hcvc, hcvE⟩ := hcv p₁ hp₁E (hgv₁ p₁ hp₁E le_rfl)
  -- the constant at the origin
  obtain ⟨hcyu, hcyc, hcyE⟩ := hcy p₀ hp₀E hp₀g
  -- the field
  set Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    if ‖p‖ < 9 / 2 * ρ then Ψy p else if p.2 ≤ T₁ + 1 / 2 then Φ p else Ψv p with hΘ
  have hmid : ∀ p ∈ triangleStrip, ‖p‖ < 5 * ρ → Θ p = Ψy p := fun p hp h => by
    by_cases h' : ‖p‖ < 9 / 2 * ρ
    · simp only [hΘ, if_pos h']
    · have ht : p.2 ≤ T₁ + 1 / 2 := by
        linarith [(le_abs_self p.2).trans (norm_snd_le p)]
      simp only [hΘ, if_neg h', if_pos ht]
      exact ((hΨy p ⟨hp, h⟩).2.2
        ((cornerRetract_spec hρ (by linarith) hp.1).2.2.2.1 (by linarith [not_lt.1 h']))).symm
  have hrest : ∀ p ∈ triangleStrip, 4 * ρ ≤ ‖p‖ → p.2 ≤ T₁ + 1 → Θ p = Φ p := fun p hp h h' => by
    by_cases h1 : ‖p‖ < 9 / 2 * ρ
    · simp only [hΘ, if_pos h1]
      exact (hΨy p ⟨hp, show ‖p‖ < 5 * ρ by linarith⟩).2.2
        ((cornerRetract_spec hρ (by linarith) hp.1).2.2.2.1 h)
    · by_cases h2 : p.2 ≤ T₁ + 1 / 2
      · simp only [hΘ, if_neg h1, if_pos h2]
      · simp only [hΘ, if_neg h1, if_neg h2]
        refine (hΨv p ⟨hp.1, show T₁ ≤ p.2 by linarith [not_le.1 h2]⟩).2.2 ?_
        simp [lam, Real.smoothTransition.zero_of_nonpos (show p.2 - (T₁ + 1) ≤ 0 by linarith),
          settle_of_le (show p.2 ≤ b - 1 by linarith)]
  have hend : ∀ p ∈ triangleStrip, T₁ + 1 / 2 < p.2 → Θ p = Ψv p := fun p _ h => by
    have h1 : ¬ ‖p‖ < 9 / 2 * ρ := not_lt.2 (by
      linarith [(le_abs_self p.2).trans (norm_snd_le p)])
    simp only [hΘ, if_neg h1, if_neg (not_le.2 h)]
  refine ⟨Θ, _, _, b, 2 * ρ, by linarith, by positivity, by linarith, fun q hq => ?_,
    fun q hq => ?_, ⟨hcyu, hcyc⟩, ⟨hcvu, hcvc⟩, fun q hq ht => ⟨hx q hq (by linarith), ?_⟩,
    fun q hq ht => ⟨hv q hq (by linarith), ?_⟩, fun q hq hn => ⟨hy q hq ?_, ?_⟩⟩
  · have hpieces : (‖q‖ < 5 * ρ) ∨ (4 * ρ < ‖q‖ ∧ q.2 < T₁ + 1) ∨ T₁ + 1 / 2 < q.2 := by
      by_cases h1 : ‖q‖ < 5 * ρ
      · exact Or.inl h1
      · by_cases h2 : q.2 < T₁ + 1
        · exact Or.inr (Or.inl ⟨by linarith [not_lt.1 h1], h2⟩)
        · exact Or.inr (Or.inr (by linarith [not_lt.1 h2]))
    rcases hpieces with h | ⟨h, h'⟩ | h
    · have hn : {u : ℝ × ℝ | ‖u‖ < 5 * ρ} ∈ 𝓝 q :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds h
      refine ((hΨys q ⟨hq, h⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))).congr_of_eventuallyEq ?_
        (hmid q hq h)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
      exact hmid u hu hu'
    · have hn : {u : ℝ × ℝ | 4 * ρ < ‖u‖ ∧ u.2 < T₁ + 1} ∈ 𝓝 q :=
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_snd continuous_const)).mem_nhds
          (show q ∈ {u : ℝ × ℝ | 4 * ρ < ‖u‖} ∩
            {u : ℝ × ℝ | u.2 < T₁ + 1} from ⟨h, h'⟩)
      refine ((hΦs q ⟨hq.1, show q.2 ≤ b by linarith, show ρ ≤ ‖q‖ by linarith⟩
        ).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ (hrest q hq h.le h'.le)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
        exact ⟨hu.1, show u.2 ≤ b by linarith [hu'.2], show ρ ≤ ‖u‖ by linarith [hu'.1]⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
        exact hrest u hu hu'.1.le hu'.2.le
    · have hn : {u : ℝ × ℝ | T₁ + 1 / 2 < u.2} ∈ 𝓝 q :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds h
      refine ((hΨvs q ⟨hq.1, show T₁ ≤ q.2 by linarith⟩).mono_of_mem_nhdsWithin ?_
        ).congr_of_eventuallyEq ?_ (hend q hq h)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
        exact ⟨hu.1, show T₁ ≤ u.2 by linarith [show T₁ + 1 / 2 < u.2 from hu']⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
        exact hend u hu hu'
  · by_cases h1 : ‖q‖ < 5 * ρ
    · rw [hmid q hq h1]
      exact ⟨(hΨy q ⟨hq, h1⟩).1, (hΨy q ⟨hq, h1⟩).2.1⟩
    · by_cases h2 : q.2 ≤ T₁ + 1
      · have hqD : q ∈ D := ⟨hq.1, show q.2 ≤ b by linarith,
          show ρ ≤ ‖q‖ by linarith [not_lt.1 h1]⟩
        rw [hrest q hq (by linarith [not_lt.1 h1]) h2]
        exact ⟨(hΦp q hqD).1, (hΦp q hqD).2.1⟩
      · have hqE : q ∈ Ev := ⟨hq.1, show T₁ ≤ q.2 by linarith [not_le.1 h2]⟩
        rw [hend q hq (by linarith [not_le.1 h2])]
        exact ⟨(hΨv q hqE).1, (hΨv q hqE).2.1⟩
  · have hn : 4 * ρ ≤ ‖q‖ := by
      linarith [(neg_le_abs q.2).trans (norm_snd_le q)]
    rw [hrest q hq hn (by linarith)]
    exact (hΦp q ⟨hq.1, show q.2 ≤ b by linarith, show ρ ≤ ‖q‖ by linarith⟩).2.2 (by linarith)
  · rw [hend q hq (by linarith)]
    exact hcvE q ⟨hq.1, show T₁ ≤ q.2 by linarith⟩
      (hgv₁ q ⟨hq.1, show T₁ ≤ q.2 by linarith⟩ ht)
  · simp only [hρdef] at hn
    linarith
  · rw [hmid q hq (by linarith)]
    exact hcyE q ⟨hq, show ‖q‖ < 5 * ρ by linarith⟩
      ((cornerRetract_spec hρ (by linarith) hq.1).2.2.2.2 hn.le)

end FarFloer.Signs
