/-
Twists and isotopies of a surface, and the classes of curves.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Bridge.Proofs.Surface.CutSystem.Assembly
import Canon.Lemmas.Links2.Proofs.Surface.CurveSides

/-!
# Twists and the classes of curves

An isotopy of a surface carries each closed set to an isotopic one.  So does a twist along a band
for the sets which miss its core: on such a set it agrees with a slide along the band, and slides
belong to isotopies.

## Main results

* `AdditionalLemmas.Lego.isotopicB_image`: isotopies with compact support.
* `AdditionalLemmas.Lego.isotopicB_twist`: twists.
-/

noncomputable section

open Set Function Filter Topology Surface Canon
open scoped Manifold ContDiff unitInterval

namespace AdditionalLemmas.Lego

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- An isotopy with compact support carries each set to an isotopic one. -/
theorem isotopicB_image {h : F → F} (hh : IsCompactlyIsotopicToId (𝓡 2) h) (C : Set F) :
    IsotopicB C (h '' C) := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  have := isotopicB_image_of_family (G := fun t : I => (Φ t).toHomeomorph)
    (hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (Homeomorph.ext h0) C
  simpa using this

variable [T2Space F] {e : ℝ × ℝ → F}

/-- A slide along a band carries each set to an isotopic one. -/
theorem isotopicB_slide (he : IsAnnularBand (𝓡 2) e) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : ∀ s ∉ Icc (-(1 / 2) : ℝ) (1 / 2), ρ s = 0) (C : Set F) :
    IsotopicB C (Band.slide e ρ '' C) := by
  have hc := (Band.contMDiff_slide_family he hρ hsupp).continuous
  have hinv : ∀ t x, Band.slide e (fun s => -t * ρ s) (Band.slide e (fun s => t * ρ s) x) = x :=
    fun t x => by
      rw [Band.slide_slide he]
      simpa using Band.slide_zero he x
  let G : I → F ≃ₜ F := fun t =>
    { toFun := Band.slide e fun s => t * ρ s
      invFun := Band.slide e fun s => -t * ρ s
      left_inv := hinv t
      right_inv := fun x => by simpa using hinv (-t) x
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hc.comp (continuous_const.prodMk continuous_id) }
  have := isotopicB_image_of_family (G := G)
    (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (Homeomorph.ext fun x => by simpa [G] using Band.slide_zero he x) C
  simpa [G] using this

omit [T2Space F] in
/-- A strip round the core of a band misses a closed set which the core misses. -/
theorem exists_width (he : IsAnnularBand (𝓡 2) e) {C : Set F} (hC : IsClosed C)
    (h0 : ∀ t, e (t, 0) ∉ C) : ∃ δ > 0, ∀ q : ℝ × ℝ, e q ∈ C → δ ≤ |q.2| := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, e (t, s) ∉ C :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (show ContinuousAt (fun z : ℝ × ℝ => e (z.2, z.1)) (0, t) from
        (he.contMDiff.continuous.comp continuous_swap).continuousAt).eventually
        (hC.isOpen_compl.mem_nhds (h0 t))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun q hq => ?_⟩
  by_contra h
  refine hball (y := q.2) (by rw [Real.dist_eq, sub_zero]; exact not_le.1 h) (Int.fract q.1)
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ ?_
  rwa [← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]

/-- **A twist and the curves off its core.**  A twist along a band carries a compact set which
misses the core to an isotopic one. -/
theorem isotopicB_twist (he : IsAnnularBand (𝓡 2) e) {C : Set F} (hC : IsCompact C)
    (h0 : ∀ t, e (t, 0) ∉ C) (n : ℤ) : IsotopicB C (Band.twist e n '' C) := by
  obtain ⟨δ, hδ, hoff⟩ := exists_width he hC.isClosed h0
  set η := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  let ρ : ℝ → ℝ := fun s => n * (Band.step s - Band.step (s / η))
  have hzero : ∀ {s : ℝ}, s ≤ -(1 / 2) → Band.step s = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hone : ∀ {s : ℝ}, 1 / 2 ≤ s → Band.step s = 1 := fun h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.mul
    (Band.contDiff_step.sub (Band.contDiff_step.comp (contDiff_id.div_const η)))
  have hsupp : ∀ s ∉ Icc (-(1 / 2) : ℝ) (1 / 2), ρ s = 0 := fun s hs => by
    rcases lt_or_ge s (-(1 / 2)) with h | h
    · have : s / η ≤ -(1 / 2) := by
        rw [div_le_iff₀ hη0]
        nlinarith [min_le_right δ 1]
      simp only [ρ, hzero h.le, hzero this, sub_self, mul_zero]
    · have h' : 1 / 2 < s := not_le.1 fun h' => hs ⟨h, h'⟩
      have : 1 / 2 ≤ s / η := by
        rw [le_div_iff₀ hη0]
        nlinarith [min_le_right δ 1]
      simp only [ρ, hone h'.le, hone this, sub_self, mul_zero]
  rw [show Band.twist e n '' C = Band.slide e ρ '' C from image_congr fun x hx => ?_]
  · exact isotopicB_slide he hρ hsupp C
  by_cases hr : x ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Band.step (q.2 / η) = m := by
      refine Band.exists_step_eq fun h => ?_
      have h1 : |q.2 / η| ≤ 1 / 2 := abs_le.2 h
      rw [abs_div, abs_of_pos hη0, div_le_iff₀ hη0] at h1
      linarith [hoff q hx, min_le_left δ 1]
    rw [Band.twist_apply he, Band.slide_apply he, Band.shear,
      ← he.apply_add_int _ _ (-(n * m))]
    congr 2
    simp only [ρ, hm]
    push_cast
    ring
  · rw [Band.twist_of_notMem hr, Band.slide_of_notMem hr]

end AdditionalLemmas.Lego
