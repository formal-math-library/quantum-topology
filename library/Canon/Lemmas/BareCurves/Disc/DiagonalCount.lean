/-
The count of the curves near the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.TubeTest
import Canon.Lemmas.BareCurves.Disc.SplitCount
import Canon.Lemmas.BareCurves.PhaseSpinTest
import Canon.Lemmas.BareCurves.Tube.Diagonal
import Canon.Lemmas.BareCurves.Tube.SmallCount
import Canon.Lemmas.BareCurves.Tube.TwistedCount
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.FurtherProofs.SkeinCount.AxisFrame

/-!
# The spin structure of the shifted conormal

The count of the standard tube consists of pairs of equal closed idempotents, with signs that depend
on the test of frames.  For a suitable spin structure of the shifted conormal of a knot all signs
are one.

## Main result

* `BareCurves.exists_spinStructure`: the spin structure.
-/

open Homfly hiding thickening
open KnotContact Manifold Set SkeinCount Topology
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

/-- The frames around the axis, along a circle. -/
private def circleFrames {F : Set ℂ} (hF : ∀ x ∈ SkeinCount.thickening F, x 0 ≠ 0 ∨ x 1 ≠ 0) (r : ℝ)
    (hr : ∀ z : Circle, r • !₂[(z : ℂ).re, (z : ℂ).im, 0] ∈ SkeinCount.thickening F) :
    C(Circle, OrientedFrameBundle (thickeningOrientation F)) :=
  (SkeinCount.axisFrame hF).comp ⟨fun z => ⟨r • !₂[(z : ℂ).re, (z : ℂ).im, 0], hr z⟩, by fun_prop⟩

/-- The plane coordinates of a point of a circle. -/
private theorem shadow_circle (r : ℝ) (z : Circle) :
    shadow (r • !₂[(z : ℂ).re, (z : ℂ).im, 0]) = r * (z : ℂ) := by
  apply Complex.ext <;> simp [shadow]

private theorem norm_shadow_circle {r : ℝ} (hr : 0 < r) (z : Circle) :
    ‖shadow (r • !₂[(z : ℂ).re, (z : ℂ).im, 0])‖ = r := by
  rw [shadow_circle, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β r κ h₀ A s δ : ℝ}
  {J : ℝ → EndoField Phase Phase} {V' : Set Phase}

/-- **The spin structure of the shifted conormal**: the count of the standard tube near a knot is
the sum of the pairs of equal closed idempotents. -/
theorem exists_spinStructure (hJ : IsTubePath K b g N N' φ K₁ β r κ h₀ A s δ J V')
    (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hF : SkeinCount.thickening Annulus.region ≤ SkeinCount.thickening phaseRegion) :
    ∃ (p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)) (𝔰 : SpinStructureB _ p₀)
      (closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop)
      (closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop)
      (Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩), IsSpinTest closes ∧
      (∀ c, closes ((OrientedFrameBundle.pushMap (preserves_includeSurface hF).2
        ((preserves_includeSurface hF).1.of_le (by simp)) rfl).comp c) ↔ spinTest 𝔰 c) ∧
      IsTubeTest K N N' b g φ K₁ β closes closes' ∧ IsTubeCount closes' Ψ ∧
      ∀ μ : YoungDiagram, Ψ μ μ = 1 ∧
        ∀ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0 := by
  have h0 {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖shadow x‖) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h1
    exact hx.ne' (norm_eq_zero.2 (Complex.ext h1.1 h1.2))
  have hA : ∀ x ∈ SkeinCount.thickening Annulus.region, x 0 ≠ 0 ∨ x 1 ≠ 0 := fun x hx =>
    h0 (one_pos.trans (Annulus.mem_thickening_region.1 hx).1)
  have hT : ∀ x ∈ SkeinCount.thickening tubeRegion, x 0 ≠ 0 ∨ x 1 ≠ 0 := fun x hx =>
    h0 ((mem_thickening_tubeRegion.1 hx).elim (fun h => (by norm_num : (0 : ℝ) < 1 / 4).trans h.1)
      fun h => one_pos.trans h.1)
  -- the spin structures of the ring
  let p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region) :=
    SkeinCount.axisFrame hA (torusPoint (0, 0))
  obtain ⟨𝔰, 𝔱, h1⟩ := exists_spinStructure_axisFrame hA p₀
  let c := circleFrames hA (3 / 2) fun z => Annulus.mem_thickening_region.2 (by
    rw [norm_shadow_circle (by norm_num)]
    norm_num)
  have hs : spinTest 𝔰 c := fun x hx => (h1 _ x hx).1
  have ht : ¬ spinTest 𝔱 c := fun h2 => by
    have : PathConnectedSpace (OrientedFrameBundle (thickeningOrientation Annulus.region)) :=
      ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
    obtain ⟨x, hx⟩ := FundamentalGroup.exists_representsLoop p₀ c
    exact absurd ((h2 x hx).symm.trans ((h1 _ x hx).2 (3 / 2) (by norm_num) fun _ => rfl))
      (by decide)
  obtain ⟨closes₀, h2⟩ := exists_isSpinTest_phaseRegion hF
  choose f hf hf0 hf1 using fun 𝔲 : SpinStructureB _ p₀ => h2 𝔲
  -- the count for the plane circle
  obtain ⟨hc, hφc, -⟩ := isConormalFrame_planeCircle one_pos
  obtain ⟨q₀, hq₀, hq₀', -⟩ := exists_isTubeTest hc hφc (hf 𝔰)
  obtain ⟨Ψ, hΨ⟩ := exists_isTubeCount hq₀
  obtain ⟨ε, hε⟩ := hΨ.exists_apply_eq hq₀
  have h3 := apply_eq_pow_card_of_isSplitCount (hΨ.apply_bot hq₀) hε
    (fun μ ν h h' => hΨ.apply_eq_zero hq₀ h h')
    fun k => exists_isSplitCount one_pos (hf 𝔰) hq₀' hΨ k
  choose q hq hq' hq'' using fun 𝔲 => exists_isTubeTest h hφ (hf 𝔲)
  let d : Fin 2 → C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) :=
    ![circleFrames hT (3 / 8) fun z => mem_thickening_tubeRegion.2 (.inl (by
        rw [norm_shadow_circle (by norm_num)]
        norm_num)),
      circleFrames hT (3 / 2) fun z => mem_thickening_tubeRegion.2 (.inr (by
        rw [norm_shadow_circle (by norm_num)]
        norm_num))]
  -- the first ring lies in the disc, the second one is the ring
  obtain ⟨P, hP⟩ : ∃ P : Prop, ∀ 𝔲, q 𝔲 (d 0) ↔ P := by
    obtain ⟨δ₀, hδ₀, h5⟩ := exists_isOpenPart_tube h hφ hJ.scale_pos hJ.isTubeRadius hJ.isOpen
      hJ.isTubeStructure hJ.mem
    obtain ⟨δ', hδ'⟩ := exists_between hδ₀
    obtain ⟨-, σ', ψ, -, h6⟩ := h5 δ' hδ'
    have h7 := h6 _ _ (hq' 𝔰)
    refine ⟨closes₀ ((OrientedFrameBundle.pushMap h7.preserves (h7.contMDiff.of_le (by simp))
      rfl).comp (d 0)), fun 𝔲 => ((h6 _ _ (hq' 𝔲)).closes_iff _).trans (hf0 𝔲 _ fun z => ?_)⟩
    have h8 : shadow (d 0 z).1.1.1 = ((3 / 8 : ℝ) : ℂ) *
        Complex.exp (((z : ℂ).arg : ℂ) * Complex.I) := by
      rw [← Circle.coe_exp, Circle.exp_arg]
      exact shadow_circle _ z
    have h9 := eq_discInverse_of_tubeMap h hφ (injective_phaseBrane h) h7.comm h8 (by norm_num)
    refine if_pos ?_
    show ‖shadow (ψ (d 0 z).1.1).1‖ < 3 / 4
    rw [h9]
    exact (norm_shadow_discInverse_lt _).trans (by norm_num)
  have h4 (𝔲) : q 𝔲 (d 1) ↔ spinTest 𝔲 c :=
    (hq'' 𝔲 c ((OrientedFrameBundle.pushMap (preserves_includeSurface hF).2
      ((preserves_includeSurface hF).1.of_le (by simp)) rfl).comp c) (d 1) fun z =>
        ⟨rfl, rfl, fun k => ⟨(OrientedFrameBundle.vec_pushMap
          (hf := (preserves_includeSurface hF).2)
          (hc := (preserves_includeSurface hF).1.of_le (by simp)) (h := rfl) _ k).trans
            (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
              L ((c z).vec k)) (mfderiv_inclusion hF (c z).1.1)), rfl⟩⟩).trans (hf1 𝔲 c)
  obtain ⟨𝔲, h𝔲⟩ : ∃ 𝔲, ε = 1 ↔ ((q₀ (d 0) ↔ q 𝔲 (d 0)) ↔ (q₀ (d 1) ↔ q 𝔲 (d 1))) := by
    simp only [hP, h4]
    by_cases h5 : ε = 1 ↔ ((q₀ (d 0) ↔ P) ↔ (q₀ (d 1) ↔ spinTest 𝔰 c))
    · exact ⟨𝔰, h5⟩
    · exact ⟨𝔱, by tauto⟩
  refine ⟨p₀, 𝔲, f 𝔲, q 𝔲, _, hf 𝔲, hf1 𝔲, hq' 𝔲, hΨ.of_isSpinTest hq₀ (hq 𝔲) (c := d) ?_ h𝔲,
    fun μ => ⟨?_, fun ν hμν hne => ?_⟩⟩
  · intro k z
    fin_cases k
    · exact ⟨3 / 8, by norm_num, by norm_num, shadow_circle _ z⟩
    · exact ⟨3 / 2, by norm_num, by norm_num, shadow_circle _ z⟩
  · rw [h3, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · rw [hΨ.apply_eq_zero hq₀ hμν hne, mul_zero]

end BareCurves
