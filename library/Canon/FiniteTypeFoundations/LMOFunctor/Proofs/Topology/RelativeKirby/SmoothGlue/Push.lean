/-
The outside of the box pushed off its faces.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue.Capped
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TranslationFamily

/-!
# Pushing the outside of the box

A small radial dilation supported near the faces takes the outside of the open box outside the
closed box, except near a given part of the faces, and moves nothing near a given closed set that
meets the faces there only.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_exterior_push`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- A dilation with factor at least one keeps the outside of the open cube, and a larger factor
takes it off the closed cube. -/
private theorem smul_notMem {y : Space} (hy : y ∉ openCube) {l : ℝ} (hl : 1 ≤ l) :
    (1 < l → l • y ∉ standardCube) ∧ (y ∉ standardCube → l • y ∉ standardCube) := by
  have key : ∀ i : Fin 3, |(l • y : Space) i| = l * |y i| := fun i => by
    simp [abs_mul, abs_of_nonneg (zero_le_one.trans hl)]
  refine ⟨fun h h' => ?_, fun h h' => h ?_⟩
  · have : ¬ (|y 0| < 1 ∧ |y 1| < 1 ∧ |y 2| < 1) := hy
    simp only [not_and_or, not_lt] at this
    obtain ⟨h0, h1, h2⟩ := h'
    rw [key] at h0 h1 h2
    rcases this with e | e | e <;> nlinarith
  · obtain ⟨h0, h1, h2⟩ := h'
    rw [key] at h0 h1 h2
    exact ⟨(le_mul_of_one_le_left (abs_nonneg _) hl).trans h0,
      (le_mul_of_one_le_left (abs_nonneg _) hl).trans h1,
      (le_mul_of_one_le_left (abs_nonneg _) hl).trans h2⟩

/-- **The push.**  The set `A` meets the faces of the cube in `U` only. -/
theorem exists_exterior_push {A U : Set Space} (hA : IsClosed A) (hU : IsOpen U)
    (hAU : ∀ y ∈ A, y ∈ standardCube → y ∉ openCube → y ∈ U) :
    ∃ (h : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space) (C : Set Space), IsCompact C ∧
      Disjoint C (cubeShift '' A) ∧ (∀ x ∉ C, h x = x) ∧
      ∀ y ∉ openCube, cubeShift.symm (h (cubeShift y)) ∈ standardCubeᶜ ∪ U := by
  have hopen : IsOpen openCube := by
    have hc : ∀ i : Fin 3, Continuous fun q : Space => |q i| := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.abs
    exact (isOpen_lt (hc 0) continuous_const).inter
      ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))
  have hcube : IsCompact standardCube :=
    isCompact_iff_compactSpace.2 cubeCobordism.compactSpace
  let Z : Set Space := cubeShift '' ((standardCube \ openCube) \ U)
  have hZ : IsCompact Z := ((hcube.diff hopen).diff hU).image cubeShift.continuous
  have hO : IsOpen (cubeShift '' A)ᶜ := (cubeShift.isClosedMap A hA).isOpen_compl
  have hZO : Z ⊆ (cubeShift '' A)ᶜ := by
    rintro _ ⟨y, ⟨⟨hy, hy'⟩, hyU⟩, rfl⟩ hm
    exact hyU (hAU y (cubeShift.injective.mem_set_image.1 hm) hy hy')
  obtain ⟨C, hC, hZC, hCO⟩ := exists_compact_between hZ hO hZO
  obtain ⟨χ, hχ, -, hχ01, hχ1, hχ0⟩ :=
    Knot.exists_contDiff_hasCompactSupport_cutoff hZ isOpen_interior hZC
  let H : ℝ × Space → Space := fun p => (p.1 * χ p.2) • cubeShift.symm p.2
  have hH : ContDiff ℝ ∞ H := (contDiff_fst.mul (hχ.comp contDiff_snd)).smul
    (contDiff_snd.add contDiff_const)
  obtain ⟨δ, hδ, hL⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH hC
    (fun u x hx => by simp [H, hχ0 x fun h => hx (interior_subset h)]) (u₀ := 0)
    (fun x => by simp [H]) (c := 1 / 2) (by norm_num)
  have hε : (0 : ℝ) < δ / 2 := half_pos hδ
  have hL' := hL (δ / 2) (by rw [sub_zero, abs_of_pos hε]; linarith)
  refine ⟨SmoothPerturbation.diffeomorph (fun x => H (δ / 2, x)) hL' (by norm_num)
    (hH.comp (contDiff_const.prodMk contDiff_id)), C, hC, disjoint_left.2 fun x hx hm => hCO hx hm,
    fun x hx => ?_, fun y hy => ?_⟩
  · simp [H, hχ0 x fun h => hx (interior_subset h)]
  · have e : cubeShift.symm (cubeShift y + H (δ / 2, cubeShift y)) =
        (1 + δ / 2 * χ (cubeShift y)) • y := by
      rw [Homeomorph.symm_apply_eq]
      show cubeShift y + (δ / 2 * χ (cubeShift y)) • cubeShift.symm (cubeShift y) = _
      rw [Homeomorph.symm_apply_apply, cubeShift_apply ((1 + _) • y), cubeShift_apply y]
      module
    rw [SmoothPerturbation.diffeomorph_apply, e]
    set l := 1 + δ / 2 * χ (cubeShift y) with hl
    have hl1 : 1 ≤ l := by
      have := mul_nonneg hε.le (hχ01 (cubeShift y)).1
      linarith
    rcases hl1.eq_or_lt with h1 | h1
    · rw [← h1, one_smul]
      by_cases hys : y ∈ standardCube
      · refine .inr (by_contra fun hyU => ?_)
        have : χ (cubeShift y) = 1 := hχ1 _ ⟨y, ⟨⟨hys, hy⟩, hyU⟩, rfl⟩
        rw [hl, this] at h1
        linarith
      · exact .inl hys
    · exact .inl ((smul_notMem hy hl1).1 h1)

end FiniteTypeFoundations.RelativeKirby

end
