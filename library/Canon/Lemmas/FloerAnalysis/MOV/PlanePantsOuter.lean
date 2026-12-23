/-
Smooth pairs of pants from a twice punctured plane with ends at the punctures and at infinity.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants

/-!
# A pair of pants from a twice punctured plane

A map of the plane without `0` and `1` with smooth ends at both punctures and, read through an
inversion, at infinity gives a smooth pair of pants: the holes are collapsed onto the punctures
and, in the same way after the inversion, the outer circle onto infinity.

## Main definitions

* `FloerAnalysis.outerInversion`: the inversion in the circle of radius `√3 / 2`.

## Main results

* `FloerAnalysis.exists_planePants_of_ends`: the pair of pants.
-/

open Set Topology Metric Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The inversion `z ↦ 3 z / (4 ‖z‖ ^ 2)`, which exchanges the circles of radius `3` and
`1 / 4`. -/
def outerInversion : ℂ → ℂ :=
  radialMap fun r => 3 / 4 / r ^ 2

theorem norm_outerInversion (z : ℂ) : ‖outerInversion z‖ = 3 / 4 / ‖z‖ := by
  rw [outerInversion, norm_radialMap (q := fun r => 3 / 4 / r ^ 2) (by positivity)]
  rcases eq_or_ne ‖z‖ 0 with h | h
  · simp [h]
  · field_simp

theorem outerInversion_outerInversion {z : ℂ} (hz : z ≠ 0) :
    outerInversion (outerInversion z) = z := by
  have h := norm_ne_zero_iff.2 hz
  have hn := norm_outerInversion z
  rw [outerInversion, radialMap] at hn
  rw [outerInversion, radialMap, radialMap, hn, smul_smul]
  convert one_smul ℝ z using 2
  field_simp

theorem outerInversion_ne_zero {z : ℂ} (hz : z ≠ 0) : outerInversion z ≠ 0 := fun h => by
  have := norm_outerInversion z
  rw [h, norm_zero, eq_comm, div_eq_zero_iff] at this
  exact this.elim (fun h => by norm_num at h) fun h => hz (norm_eq_zero.1 h)

theorem contDiffAt_outerInversion {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ outerInversion z :=
  contDiffAt_radialMap hz
    (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)))

theorem injective_fderiv_outerInversion {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ outerInversion z) := by
  have h := norm_ne_zero_iff.2 hz
  refine injective_fderiv_radialMap hz
    ((hasDerivAt_const (𝕜 := ℝ) ‖z‖ (3 / 4 : ℝ)).div ((hasDerivAt_id _).pow 2) (pow_ne_zero 2 h))
    (by positivity) ?_
  field_simp
  ring_nf
  norm_num [h]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- An end stays one on a narrower annulus, for any model that agrees there. -/
theorem IsSmoothEnd.congr {g g' : ℂ → X} {w : ℂ} {c : ℝ} {A : ℂ → X} {ε δ : ℝ}
    (hA : IsSmoothEnd I g w c A ε) (hδ : 0 < δ) (hδε : δ ≤ ε)
    (h : ∀ ζ ∈ unitAnnulus δ, 1 < ‖ζ‖ →
      g' (w + radialMap (fun r => (r - 1 + c) / r) ζ) =
        g (w + radialMap (fun r => (r - 1 + c) / r) ζ)) :
    IsSmoothEnd I g' w c A δ := by
  have hsub : unitAnnulus δ ⊆ unitAnnulus ε := fun ζ (hζ : _ < δ) => hζ.trans_le hδε
  exact ⟨hδ, hδε.trans hA.le_one, hA.contMDiffOn.mono hsub,
    fun ζ hζ => hA.injective_mfderiv ζ (hsub hζ), hA.injOn,
    fun ζ hζ h1 => (hA.eq ζ (hsub hζ) h1).trans (h ζ hζ h1).symm⟩

/-- **Pants from three ends.**  A map of the plane without `0` and `1` with ends at these points
and, after the inversion, at infinity gives a smooth pair of pants bounded by the three circles of
the ends and otherwise inside the image of the map. -/
theorem exists_planePants_of_ends [T2Space X] {f : ℂ → X}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f {0, 1}ᶜ)
    (hf' : ∀ z ∈ ({0, 1}ᶜ : Set ℂ), Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f z))
    (hfi : InjOn f {0, 1}ᶜ) {A A₀ A₁ : ℂ → X} {ε ε₀ ε₁ : ℝ}
    (h₀ : IsSmoothEnd I f 0 0 A₀ ε₀) (h₁ : IsSmoothEnd I f 1 0 A₁ ε₁)
    (hA : IsSmoothEnd I (f ∘ outerInversion) 0 0 A ε)
    (hd : Disjoint (A '' sphere 0 1) (f '' {0, 1}ᶜ))
    (hd₀ : Disjoint (A₀ '' sphere 0 1) (f '' {0, 1}ᶜ))
    (hd₁ : Disjoint (A₁ '' sphere 0 1) (f '' {0, 1}ᶜ))
    (hdA₀ : Disjoint (A '' sphere 0 1) (A₀ '' sphere 0 1))
    (hdA₁ : Disjoint (A '' sphere 0 1) (A₁ '' sphere 0 1))
    (hd₀₁ : Disjoint (A₀ '' sphere 0 1) (A₁ '' sphere 0 1)) :
    ∃ (U : Set ℂ) (P : ℂ → X), IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ P U ∧ (∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I P ζ)) ∧
      P '' sphere 0 3 = A '' sphere 0 1 ∧ P '' sphere 0 (1 / 4) = A₀ '' sphere 0 1 ∧
      P '' sphere 1 (1 / 4) = A₁ '' sphere 0 1 ∧
      P '' Manifold3.discWithHoles 2 ⊆
        f '' {0, 1}ᶜ ∪ (A '' sphere 0 1 ∪ (A₀ '' sphere 0 1 ∪ A₁ '' sphere 0 1)) := by
  classical
  set J := outerInversion with hJ
  set ψ : ℂ → ℂ := fun z => J (holeSqueeze 0 0 (J z)) with hψ
  set g : ℂ → X := fun z => if ‖J z - 0‖ ≤ 1 / 4 then A (holeCoord 0 0 (J z)) else f (ψ z)
    with hgdef
  have hcn : Continuous fun v : ℂ => ‖v - 0‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  set N : Set ℂ := {v | 0 < ‖v - 0‖ ∧ ‖v - 0‖ < 1 / 2 ∧ |collapseRadius 0 ‖v - 0‖ - 0| < ε}
    with hN
  set O : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ < 3 ∧ z ≠ 1} with hO
  set W : Set ℂ := {z | 3 / 2 < ‖z‖} ∩ J ⁻¹' N with hW
  have hne : ∀ {z : ℂ}, 0 < ‖z‖ → z ≠ 0 := fun h => norm_pos_iff.1 h
  have hne' : ∀ {z : ℂ}, 3 / 2 < ‖z‖ → z ≠ 0 := fun h => hne (by linarith)
  have hJO : ∀ {z : ℂ}, 0 < ‖z‖ → ‖z‖ < 3 → 1 / 4 < ‖J z - 0‖ := fun h0 h3 => by
    rw [sub_zero, hJ, norm_outerInversion, lt_div_iff₀ h0]
    linarith
  have hψid : ∀ {z : ℂ}, 0 < ‖z‖ → ‖z‖ ≤ 3 / 2 → ψ z = z := fun h0 h => by
    simp only [hψ]
    rw [holeSqueeze_of_half_le 0 0 (by
      rw [sub_zero, hJ, norm_outerInversion, le_div_iff₀ h0]; linarith)]
    exact outerInversion_outerInversion (hne h0)
  have hsqne : ∀ {z : ℂ}, 0 < ‖z‖ → ‖z‖ < 3 → holeSqueeze 0 0 (J z) ≠ 0 := fun h0 h3 h => by
    have hn := norm_holeSqueeze_sub le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4) (hJO h0 h3)
    rw [h, sub_zero, norm_zero] at hn
    exact (collapseRadius_gt (by norm_num) (hJO h0 h3)).ne hn
  have hψmem : ∀ z ∈ O, ψ z ∈ ({0, 1}ᶜ : Set ℂ) := by
    rintro z ⟨h0, h3, h1⟩ (h | h)
    · exact outerInversion_ne_zero (hsqne h0 h3) h
    · rcases le_or_gt ‖z‖ (3 / 2) with hz | hz
      · exact h1 ((hψid h0 hz).symm.trans h)
      · have hn := congrArg (fun y : ℂ => ‖y‖) h
        simp only [hψ, hJ, norm_outerInversion, norm_one] at hn
        have hs := norm_holeSqueeze_sub le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4) (hJO h0 h3)
        have hle := collapseRadius_le (show (0 : ℝ) ≤ 1 / 4 by norm_num) ‖J z - 0‖
        have hlt : ‖J z - 0‖ < 1 / 2 := by
          rw [sub_zero, hJ, norm_outerInversion, div_lt_iff₀ h0]; linarith
        rw [div_eq_one_iff_eq (fun h' => by rw [h'] at hn; norm_num at hn)] at hn
        simp only [sub_zero] at hs hle hlt
        rw [← hn] at hs
        linarith
  have hψd : ∀ z ∈ O, ContDiffAt ℝ ∞ ψ z ∧ Function.Injective (fderiv ℝ ψ z) := by
    rintro z ⟨h0, h3, -⟩
    have hJz := contDiffAt_outerInversion (hne h0)
    have hh := contDiffAt_holeSqueeze (w := 0) 0 (outerInversion_ne_zero (hne h0))
    have hJs := contDiffAt_outerInversion (hsqne h0 h3)
    refine ⟨hJs.comp z (hh.comp z hJz), ?_⟩
    rw [show ψ = J ∘ (holeSqueeze 0 0 ∘ J) from rfl,
      fderiv_comp z (hJs.differentiableAt (by simp)) ((hh.comp z hJz).differentiableAt (by simp)),
      fderiv_comp z (hh.differentiableAt (by simp)) (hJz.differentiableAt (by simp))]
    exact (injective_fderiv_outerInversion (hsqne h0 h3)).comp
      ((injective_fderiv_holeSqueeze le_rfl (by norm_num) (hJO h0 h3)).comp
        (injective_fderiv_outerInversion (hne h0)))
  have hgO : ∀ z ∈ O, g z = f (ψ z) := fun z hz => if_neg (hJO hz.1 hz.2.1).not_ge
  have hgW : ∀ z ∈ W, g z = A (holeCoord 0 0 (J z)) := by
    rintro z ⟨hz, h0, h2, h3⟩
    rcases le_or_gt ‖J z - 0‖ (1 / 4) with h | h
    · exact if_pos h
    · rw [hgdef]
      simp only [if_neg h.not_ge]
      rw [hA.apply_holeCoord (by norm_num) h
        (by linarith [le_abs_self (collapseRadius 0 ‖J z - 0‖ - 0)])]
      rfl
  set V : Set ℂ := O ∪ W
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
  have hNo : IsOpen N := (isOpen_lt continuous_const hcn).inter ((isOpen_lt hcn
    continuous_const).inter (isOpen_lt (continuous_abs.comp
      (((contDiff_collapseRadius 0).continuous.comp hcn).sub continuous_const)) continuous_const))
  have hWo : IsOpen W := ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (contDiffAt_outerInversion (hne' hz)).continuousAt.continuousWithinAt)
    (isOpen_lt continuous_const continuous_norm) hNo
  have hVd : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) I g z) := by
    rintro z (hz | hz)
    · have hev : g =ᶠ[𝓝 z] f ∘ ψ := eventuallyEq_of_mem (hOo.mem_nhds hz) hgO
      have hfo : IsOpen ({0, 1}ᶜ : Set ℂ) := (toFinite _).isClosed.isOpen_compl
      have hfat := hf.contMDiffAt (hfo.mem_nhds (hψmem z hz))
      refine ⟨(hfat.comp z (hψd z hz).1.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      exact injective_mfderiv_comp_plane (hψd z hz).1 (hψd z hz).2 hfat (hf' _ (hψmem z hz))
    · obtain ⟨hz0, hzN⟩ := hz
      have hev : g =ᶠ[𝓝 z] A ∘ (holeCoord 0 0 ∘ J) :=
        eventuallyEq_of_mem (hWo.mem_nhds ⟨hz0, hzN⟩) hgW
      obtain ⟨z1, -, z3⟩ := hzN
      have hJz : J z ≠ 0 := outerInversion_ne_zero (hne' hz0)
      have hJd := contDiffAt_outerInversion (hne' hz0)
      have hc := contDiffAt_holeCoord (w := 0) 0 hJz
      have habs := abs_lt.1 z3
      have hmem : holeCoord 0 0 (J z) ∈ unitAnnulus ε := by
        have hn := norm_radialMap_div (h := fun r => 1 + (collapseRadius 0 r - 0))
          (sub_ne_zero.2 hJz)
          (show (0 : ℝ) ≤ 1 + (collapseRadius 0 ‖J z - 0‖ - 0) by linarith [hA.le_one, habs.1])
        change |‖holeCoord 0 0 (J z)‖ - 1| < ε
        rw [holeCoord, hn, add_sub_cancel_left]
        exact z3
      have hAat := hA.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus ε).mem_nhds hmem)
      refine ⟨(hAat.comp z (hc.comp z hJd).contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      refine injective_mfderiv_comp_plane (hc.comp z hJd) ?_ hAat (hA.injective_mfderiv _ hmem)
      rw [fderiv_comp z (hc.differentiableAt (by simp)) (hJd.differentiableAt (by simp))]
      exact (injective_fderiv_holeCoord (by norm_num) hJz (by linarith [hA.le_one, habs.1])).comp
        (injective_fderiv_outerInversion (hne' hz0))
  have hrim : ∀ {z : ℂ}, ‖z‖ = 3 → z ∈ W ∧ g z = A ((4 : ℝ) • J z) ∧
      (4 : ℝ) • J z ∈ sphere (0 : ℂ) 1 := fun {z} h => by
    have h4 : ‖J z - 0‖ = 1 / 4 := by rw [sub_zero, hJ, norm_outerInversion, h]; norm_num
    have hzW : z ∈ W := ⟨show 3 / 2 < ‖z‖ by rw [h]; norm_num,
      show 0 < ‖J z - 0‖ by rw [h4]; norm_num, show ‖J z - 0‖ < 1 / 2 by rw [h4]; norm_num,
      show |collapseRadius 0 ‖J z - 0‖ - 0| < ε by
        rw [h4, collapseRadius_quarter, sub_zero, abs_zero]; exact hA.pos⟩
    refine ⟨hzW, ?_, ?_⟩
    · rw [hgW z hzW, holeCoord, radialMap, h4, collapseRadius_quarter, sub_zero]
      norm_num
    · rw [sub_zero] at h4
      rw [mem_sphere_zero_iff_norm, norm_smul, h4]
      norm_num
  have hpants : ∀ z ∈ roundPants 0 0, z ∈ O ∨ ‖z‖ = 3 := fun z ⟨a, b, c⟩ => by
    rcases a.eq_or_lt with a | a
    · exact Or.inr a
    · exact Or.inl ⟨b, a, sub_ne_zero.1 (norm_pos_iff.1 c)⟩
  have hgimage : ∀ z ∈ roundPants 0 0,
      (z ∈ O ∧ g z ∈ f '' {0, 1}ᶜ) ∨ (‖z‖ = 3 ∧ g z ∈ A '' sphere 0 1) := fun z hz =>
    (hpants z hz).imp (fun h => ⟨h, _, hψmem z h, (hgO z h).symm⟩)
      fun h => ⟨h, _, (hrim h).2.2, (hrim h).2.1.symm⟩
  have hψi : InjOn ψ O := fun z hz z' hz' e => by
    have e' := congrArg J e
    simp only [hψ, hJ] at e'
    rw [outerInversion_outerInversion (hsqne hz.1 hz.2.1),
      outerInversion_outerInversion (hsqne hz'.1 hz'.2.1)] at e'
    have e'' := injOn_holeSqueeze 0 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4) (hJO hz.1 hz.2.1)
      (hJO hz'.1 hz'.2.1) e'
    rw [← outerInversion_outerInversion (hne hz.1), ← outerInversion_outerInversion (hne hz'.1)]
    exact congrArg _ e''
  have hgi : InjOn g (roundPants 0 0) := by
    intro z hz z' hz' e
    rcases hgimage z hz with ⟨n, i⟩ | ⟨n, i⟩ <;> rcases hgimage z' hz' with ⟨n', i'⟩ | ⟨n', i'⟩
    · rw [hgO z n, hgO z' n'] at e
      exact hψi n n' (hfi (hψmem z n) (hψmem z' n') e)
    · exact absurd e.symm (disjoint_iff_forall_ne.1 hd i' i)
    · exact absurd e (disjoint_iff_forall_ne.1 hd i i')
    · rw [(hrim n).2.1, (hrim n').2.1] at e
      have e' := smul_right_injective ℂ (four_ne_zero (α := ℝ))
        (hA.injOn (hrim n).2.2 (hrim n').2.2 e)
      rw [← outerInversion_outerInversion (hne (show 0 < ‖z‖ by rw [n]; norm_num)),
        ← outerInversion_outerInversion (hne (show 0 < ‖z'‖ by rw [n']; norm_num))]
      exact congrArg _ e'
  have hgsub : g '' roundPants 0 0 ⊆ f '' {0, 1}ᶜ ∪ A '' sphere 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hgimage z hz).imp And.right And.right
  have hfarEq : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 3 / 2 → g z = f z := fun z h0 h => by
    rw [hgdef]
    simp only [if_neg (hJO h0 (by linarith)).not_ge, hψid h0 h]
  have hgend₀ : IsSmoothEnd I g 0 0 A₀ ε₀ := h₀.congr h₀.pos le_rfl fun ζ hζ h1 => by
    have hn : ‖0 + radialMap (fun r => (r - 1 + 0) / r) ζ‖ = ‖ζ‖ - 1 + 0 := by
      rw [zero_add, norm_radialMap_div (h := fun r => r - 1 + 0)
        (norm_pos_iff.1 (by linarith)) (by linarith)]
    refine hfarEq _ ?_ ?_ <;> rw [hn] <;>
      linarith [h₀.le_one, (abs_lt.1 (show |‖ζ‖ - 1| < ε₀ from hζ)).2]
  have hgend₁ : IsSmoothEnd I g 1 0 A₁ (min ε₁ (1 / 2)) :=
    h₁.congr (lt_min h₁.pos (by norm_num)) (min_le_left _ _) fun ζ hζ h1 => by
      have hn : ‖radialMap (fun r => (r - 1 + 0) / r) ζ‖ = ‖ζ‖ - 1 + 0 :=
        norm_radialMap_div (h := fun r => r - 1 + 0)
          (norm_pos_iff.1 (by linarith)) (by linarith)
      have hlt := (abs_lt.1 (show |‖ζ‖ - 1| < min ε₁ (1 / 2) from hζ)).2
      have := min_le_right ε₁ (1 / 2)
      refine hfarEq _ ?_ ((norm_add_le _ _).trans (by rw [hn, norm_one]; linarith))
      have := norm_sub_norm_le (1 : ℂ) (-radialMap (fun r => (r - 1 + 0) / r) ζ)
      rw [sub_neg_eq_add, norm_one, norm_neg, hn] at this
      linarith
  have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
  obtain ⟨U, P, hU, hsub, hi, hP, hP', h3, hP₀, hP₁, himage⟩ :=
    exists_planePants (hOo.union hWo) le_rfl hq le_rfl hq
      (fun z hz => (hpants z hz).imp id fun h => (hrim h).1)
      (fun z hz => (hVd z hz).1.contMDiffWithinAt) (fun z hz => (hVd z hz).2) hgi hgend₀ hgend₁
      ((disjoint_union_right.2 ⟨hd₀, hdA₀.symm⟩).mono_right hgsub)
      ((disjoint_union_right.2 ⟨hd₁, hdA₁.symm⟩).mono_right hgsub) hd₀₁
  refine ⟨U, P, hU, hsub, hi, hP, hP', h3.trans ?_, hP₀, hP₁, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [(hrim hz).2.1]
      exact mem_image_of_mem _ (hrim hz).2.2
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      have h4 : ‖(1 / 4 : ℝ) • u‖ = 1 / 4 := by rw [norm_smul, hu]; norm_num
      have hu0 : (1 / 4 : ℝ) • u ≠ 0 := norm_pos_iff.1 (by rw [h4]; norm_num)
      have hz : ‖J ((1 / 4 : ℝ) • u)‖ = 3 := by rw [hJ, norm_outerInversion, h4]; norm_num
      refine ⟨_, mem_sphere_zero_iff_norm.2 hz, ?_⟩
      rw [(hrim hz).2.1, hJ, outerInversion_outerInversion hu0, smul_smul]
      norm_num
  · refine himage.trans ?_
    rintro y ((h | h) | h)
    · exact (hgsub h).imp id Or.inl
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end FloerAnalysis
