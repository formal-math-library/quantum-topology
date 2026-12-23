/-
The cores of the pair under the placements and under the maps of the profiles.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CarriedCores
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreCurves
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairBundles

/-!
# The placed cores

Under a placement the cores slide along their ribbons to one of the parallels, and from there the
bundles straighten them to the map of the profiles.  So the placed cores are isotopic to the images
of one parallel under that map, and they link their placed parallels as the images of the two
parallels link.

## Main results

* `FarFloer.HaydenSundberg.exists_profileLink_placedCores`.
* `FarFloer.HaydenSundberg.linkingIntegral_placedCores_eq`.
-/

open Set Function Knot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A multiple of the field for each of the smooth parameters. -/
private def slide (u : ℝ) : ℝ :=
  -Real.smoothTransition u

private theorem abs_slide_le (u : ℝ) : |slide u| ≤ 1 := by
  rw [slide, abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg u)]
  exact Real.smoothTransition.le_one u

/-- A parallel is in the region that is placed. -/
private theorem parallel_mem (i : Fin 2) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    pairCore i t + a • pairCoreField ∈ pairSheet.modelRegion :=
  pairCore_mem_region i t (ha.trans one_le_two)

/-- The placed parallels move smoothly along the ribbons. -/
private theorem contDiff_placedSlide (s : Fin 2) (i : Fin 2) : ContDiff ℝ ∞
    fun p : ℝ × ℝ => pairPlacement s (pairCore i p.2 + slide p.1 • pairCoreField) :=
  contDiff_iff_contDiffAt.2 fun p => ((isSheetPlacement_pairPlacement s).map _
    (parallel_mem i p.2 (abs_slide_le p.1))).2.comp p
      (((contDiff_pairCore i).comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).neg.smul contDiff_const)).contDiffAt

/-- A placement does not identify points of the ribbons. -/
private theorem placed_injective (s : Fin 2) {i j : Fin 2} {t t' a a' : ℝ} (ha : |a| ≤ 1)
    (ha' : |a'| ≤ 1) (h : pairPlacement s (pairCore i t + a • pairCoreField) =
      pairPlacement s (pairCore j t' + a' • pairCoreField)) :
    i = j ∧ a = a' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have P := isSheetPlacement_pairPlacement s
  refine pairCore_injective i j t a t' a' ha ha' ?_
  rw [← (P.map _ (parallel_mem i t ha)).1, h, (P.map _ (parallel_mem j t' ha')).1]

/-- A placed parallel is immersed. -/
private theorem deriv_placedParallel_ne_zero (s i : Fin 2) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    deriv (fun x => pairPlacement s (pairCore i x + a • pairCoreField)) t ≠ 0 := fun h => by
  have P := isSheetPlacement_pairPlacement s
  have hm := parallel_mem i t ha
  have hd : HasDerivAt (fun x => pairPlacement s (pairCore i x + a • pairCoreField))
      (fderiv ℝ (pairPlacement s) (pairCore i t + a • pairCoreField) (deriv (pairCore i) t)) t :=
    ((P.map _ hm).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (((contDiff_pairCore i).differentiable (by simp) t).hasDerivAt.add_const _)
  rw [hd.deriv] at h
  refine deriv_pairCore_ne_zero i t ?_
  rw [← P.fderiv_comp pairSheet_isGood hm (deriv (pairCore i) t), h, map_zero]

/-- **The placed cores are isotopic to a parallel under the map of the profiles.** -/
theorem exists_profileLink_placedCores {s : Fin 2} {Λ : Link 𝓘(ℝ, E3) E3 2}
    (hΛ : ∀ i t, Λ i t = pairPlacement s (pairCore i t)) :
    ∃ L : Link 𝓘(ℝ, E3) E3 2,
      (∀ i t, L i t = profilePlace s (pairCore i t + (-1 : ℝ) • pairCoreField)) ∧
        Λ.IsotopicB L := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  let K : Link 𝓘(ℝ, E3) E3 2 := Link.ofContDiff
    (fun i t => pairCore i t + (-1 : ℝ) • pairCoreField)
    (fun i => (contDiff_pairCore i).add contDiff_const)
    (fun i t => by simp only [periodic_pairCore i t])
    (fun i t => by rw [deriv_add_const]; exact deriv_pairCore_ne_zero i t)
    (fun i j t t' h => by
      obtain ⟨a, -, b⟩ := pairCore_injective i j t _ t' _ h1 h1 h
      exact ⟨a, b⟩)
  have hsm := contDiff_placedSlide s
  have hcd : ∀ i, ContDiff ℝ ∞
      fun t => pairPlacement s (pairCore i t + slide 1 • pairCoreField) := fun i =>
    (hsm i).comp (f := fun t : ℝ => ((1 : ℝ), t)) (contDiff_const.prodMk contDiff_id)
  let L₁ : Link 𝓘(ℝ, E3) E3 2 := Link.ofContDiff
    (fun i t => pairPlacement s (pairCore i t + slide 1 • pairCoreField)) hcd
    (fun i t => by simp only [periodic_pairCore i t])
    (fun i t => deriv_placedParallel_ne_zero s i t (abs_slide_le 1))
    (fun i j t t' h => by
      obtain ⟨a, -, b⟩ := placed_injective s (abs_slide_le 1) (abs_slide_le 1) h
      exact ⟨a, b⟩)
  have hiso : Λ.IsotopicB L₁ := Link.isotopic_of_curveFamily Λ L₁
    (fun u i t => pairPlacement s (pairCore i t + slide u • pairCoreField)) hsm
    (fun u _ i t => by simp only [periodic_pairCore i t])
    (fun u _ i t => deriv_placedParallel_ne_zero s i t (abs_slide_le u))
    (fun u _ i j t t' h => by
      obtain ⟨a, -, b⟩ := placed_injective s (abs_slide_le u) (abs_slide_le u) h
      exact ⟨a, b⟩)
    (fun i t => by simp [hΛ, slide, Real.smoothTransition.zero]) fun i t => rfl
  obtain ⟨L, hL, hL₁⟩ := exists_profileLink K (s := s) (fun i t => parallel_mem i t h1) (L := L₁)
    fun i t => by
      show pairPlacement s (pairCore i t + slide 1 • pairCoreField) = _
      rw [slide, Real.smoothTransition.one]
      rfl
  exact ⟨L, hL, hiso.trans hL₁⟩

/-- **A placed core links its placed parallel as the two parallels under the map of the profiles
link.** -/
theorem linkingIntegral_placedCores_eq (s i : Fin 2) :
    linkingIntegral (fun t => pairPlacement s (pairCore i t))
        (fun t => pairPlacement s (pairCore i t + pairCoreField)) =
      linkingIntegral (fun t => profilePlace s (pairCore i t + (-1 : ℝ) • pairCoreField))
        (fun t => profilePlace s (pairCore i t + (1 : ℝ) • pairCoreField)) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hcore : ∀ a : ℝ, ContDiff ℝ 2 fun t => pairCore i t + a • pairCoreField := fun a =>
    ((contDiff_pairCore i).add contDiff_const).of_le ENat.LEInfty.out
  have hper : ∀ a : ℝ, Periodic (fun t => pairCore i t + a • pairCoreField) (2 * Real.pi) :=
    fun a t => by simp only [periodic_pairCore i t]
  have hne : ∀ {a : ℝ}, |a| ≤ 1 → a ≠ 1 → ∀ x y,
      pairCore i x + a • pairCoreField ≠ pairCore i y + (1 : ℝ) • pairCoreField :=
    fun {a} ha ha1 x y h => ha1 (pairCore_injective i i x a y 1 ha h1 h).2.1
  have hslide := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => pairPlacement s (pairCore i t + slide u • pairCoreField))
    (g₂ := fun _ t => pairPlacement s (pairCore i t + (1 : ℝ) • pairCoreField))
    ((contDiff_placedSlide s i).of_le ENat.LEInfty.out)
    (contDiff_iff_contDiffAt.2 fun p => (((isSheetPlacement_pairPlacement s).map _
      (parallel_mem i p.2 h1)).2.of_le ENat.LEInfty.out).comp p
        ((hcore 1).comp contDiff_snd).contDiffAt)
    (fun u t => congrArg (pairPlacement s) (hper _ t))
    (fun _ t => congrArg (pairPlacement s) (hper 1 t))
    (fun u x y h => by
      have := (placed_injective s (abs_slide_le u) h1 h).2.1
      have := Real.smoothTransition.nonneg u
      simp only [slide] at *
      linarith) 0 1
  simp only [slide, Real.smoothTransition.zero, Real.smoothTransition.one, neg_zero, zero_smul,
    add_zero, one_smul] at hslide
  rw [hslide]
  have h := linkingIntegral_pairPlacement_eq (s := s) (hcore (-1)) (hcore 1) (hper _) (hper _)
    (fun t => parallel_mem i t hm) (fun t => parallel_mem i t h1) (hne hm (by norm_num))
  simpa only [one_smul] using h

end FarFloer.HaydenSundberg

end
