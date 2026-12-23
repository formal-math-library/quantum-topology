/-
The crossings of a layer on its level, their depths moved to the middle.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingStagger
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.DepthCentre

/-!
# Depths at the crossings of a level moved to the middle

A layer lies on a level `L` in time, with the time scaled by `s` about it.  In the coordinates
`(u, (T - L u) / s)` its crossings are at the middle, so the motion that moves depths to one half
about finitely many places is carried to the picture: it keeps place and time, and near a crossing
the depth of the screen becomes the middle depth and a shear in the place across.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_levelCentred`: the motion.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- The place across and the scaled time about a level, at the depth it had. -/
private def levelChart (L : ℝ → ℝ) (s : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y.1, y.2.1, 1 / 2 + (y.2.2 - L y.2.1) / s)

/-- **The depths moved to the middle on a level**: `L u + s * (v - 1/2)` is the time of the scaled
time `v`, and near each crossing of the layer `i` its depth becomes one half and a shear. -/
theorem eventually_exists_levelCentred (g : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (i : Fin 2) (L : ℝ → ℝ) (s : ℝ), ContDiff ℝ ∞ L → s ≠ 0 →
      (∀ u, ∀ v ∈ Icc (0 : ℝ) 1, L u + s * (v - 1 / 2) ∈ Ioo 0 1) →
      ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
        (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Function.Injective (M t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
          (fderiv ℝ (M t) y (0, 0, 1))) ∧
        (∀ t y, (M t y).2 = y.2 ∧ KeepsViewer (fderiv ℝ (M t) y)) ∧
        (∀ y : ℝ × ℝ × ℝ, (∀ x : RegionIndex g, layerOf x = i →
          2 * r < |y.2.1 - rayPlace (.inl x)| ∨ 2 * r < |(y.2.2 - L y.2.1) / s|) →
            M 1 =ᶠ[𝓝 y] id) ∧
        ∀ x : RegionIndex g, layerOf x = i → ∀ y : ℝ × ℝ × ℝ,
          |y.1 - (crossingCentre x).1| ≤ r → |y.2.1 - rayPlace (.inl x)| ≤ r →
          |(y.2.2 - L y.2.1) / s| ≤ r →
          M 1 y = (1 / 2 + (y.1 - (crossingCentre x).1) +
            straightScale (g + 2) * (DefectTQFT.SurgeryHQFT.OpenBook.Model.slitDir.im / 20) /
              raySlope x * (y.2.1 - rayPlace (.inl x)), y.2) := by
  have key := fun i : Fin 2 => eventually_exists_depthCentred
    (ι := {x : RegionIndex g // layerOf x = i})
    (o := fun x => (rayPlace (.inl x.1), 1 / 2))
    (fun x => ⟨by
      have h := abs_lt.1 (abs_rayPlace_sub_half_lt x.1)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩, by norm_num⟩)
    (fun x x' h => Subtype.ext (Sum.inl_injective (rayPlace_injective (congrArg Prod.fst h))))
    (d := fun x => (crossingCentre x.1).1)
    (fun x => by
      show 1 / 2 - outward (regionAbove x.1) / 16 ∈ Ioo (0 : ℝ) 1
      cases regionAbove x.1 <;> norm_num [outward])
    (fun x => (straightScale (g + 2) * (DefectTQFT.SurgeryHQFT.OpenBook.Model.slitDir.im / 20) /
      raySlope x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  filter_upwards [eventually_all.2 key] with r hr i L s hL hs hmem
  obtain ⟨G, K, hG, hKc, hK, hG0, hGid, hGi, -, hGkeep, hGv, hGfar, hGeq⟩ := hr i
  set Φ := levelChart L s with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_const.add (((contDiff_snd.comp contDiff_snd).sub
      (hL.comp (contDiff_fst.comp contDiff_snd))).div_const s)))
  set Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1, y.2.1, L y.2.1 + s * (y.2.2 - 1 / 2))
  have hΘΦ : ∀ y, Θ (Φ y) = y := fun y => by
    simp [Θ, Φ, levelChart, mul_div_cancel₀ _ hs]
  have hM : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => ((G z.1 (Φ z.2)).1, z.2.2) :=
    (contDiff_fst.comp (hG.comp (contDiff_fst.prodMk (hΦ.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)
  set M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y => ((G t (Φ y)).1, y.2)
  have hfix : ∀ t y, G t (Φ y) = Φ y → M t y = y := fun t y h => by
    simp only [M, h]
    rfl
  have hkeep : ∀ t y, (∀ v, (fderiv ℝ (M t) y v).2 = v.2) ∧
      0 < (fderiv ℝ (M t) y (1, 0, 0)).1 := fun t y => by
    have hGt : Differentiable ℝ (G t) :=
      (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ y) y := (hΦ.differentiable (by simp) y).hasFDerivAt
    have hd : HasFDerivAt (M t) (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        ((fderiv ℝ (G t) (Φ y)).comp (fderiv ℝ Φ y))).prod
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) y :=
      ((hasFDerivAt_fst (p := G t (Φ y))).comp y (((hGt _).hasFDerivAt).comp y hΦd)).prodMk
        hasFDerivAt_snd
    have he : fderiv ℝ Φ y (1, 0, 0) = (1, 0, 0) := by
      have h₁ : HasDerivAt (fun τ : ℝ => Φ (τ, y.2)) (fderiv ℝ Φ y (1, 0, 0)) y.1 :=
        HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun τ : ℝ => (τ, y.2)) y.1 hΦd
          ((hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2))
      exact h₁.unique ((hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1
        (y.2.1, 1 / 2 + (y.2.2 - L y.2.1) / s)))
    rw [hd.fderiv]
    refine ⟨fun v => rfl, ?_⟩
    show 0 < (fderiv ℝ (G t) (Φ y) (fderiv ℝ Φ y (1, 0, 0))).1
    rw [he]
    exact (hGv t (Φ y)).pos
  refine ⟨M, Θ '' K, hM, hKc.image (by fun_prop : Continuous Θ), ?_,
    fun y => hfix 0 y (hG0 _), fun t y hy => hfix t y (hGid t _ fun h => hy ⟨Φ y, h, hΘΦ y⟩),
    fun t y y' h => ?_, fun t y => ?_, fun t y => ⟨rfl, ?_⟩, fun y hy => ?_,
    fun x hx y h₁ h₂ h₃ => ?_⟩
  · rintro _ ⟨⟨d, u, v⟩, hp, rfl⟩
    obtain ⟨⟨hd, hu⟩, hv⟩ := hK hp
    exact ⟨⟨hd, hu⟩, hmem u v (Ioo_subset_Icc_self hv)⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hΦ2 : (Φ y).2 = (Φ y').2 := by simp only [Φ, levelChart, h2]
    have := hGi t (Prod.ext h1 (by rw [hGkeep, hGkeep, hΦ2]))
    rw [← hΘΦ y, this, hΘΦ y']
  · obtain ⟨h2, h1⟩ := hkeep t y
    simpa [det3, h2, Prod.mk_zero_zero] using h1
  · obtain ⟨h2, h1⟩ := hkeep t y
    refine ⟨(h2 _).trans rfl, h1, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    have hv2 : v.2 = 0 := by rw [← h2 v, hv]; rfl
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      Prod.ext (by simp) (hv2.trans (by simp [Prod.mk_zero_zero]))
    rw [hv', map_smul, smul_eq_zero] at hv
    rcases hv with hv | hv
    · exact Prod.ext hv hv2
    · simp [hv] at h1
  · have hLc : Continuous L := hL.continuous
    have hopen : ∀ᶠ z in 𝓝 y, ∀ x : RegionIndex g, layerOf x = i →
        2 * r < |z.2.1 - rayPlace (.inl x)| ∨ 2 * r < |(z.2.2 - L z.2.1) / s| :=
      eventually_all.2 fun x => by
        by_cases hx : layerOf x = i
        · exact (((isOpen_lt continuous_const (by fun_prop :
              Continuous fun z : ℝ × ℝ × ℝ => |z.2.1 - rayPlace (.inl x)|)).union
            (isOpen_lt continuous_const (by fun_prop :
              Continuous fun z : ℝ × ℝ × ℝ => |(z.2.2 - L z.2.1) / s|))).eventually_mem
            (hy x hx)).mono fun z hz _ => hz
        · exact .of_forall fun z h => absurd h hx
    filter_upwards [hopen] with z hz
    refine hfix 1 z (hGfar 1 _ fun x => ?_)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Φ, levelChart]
    rw [add_sub_cancel_left]
    exact lt_max_iff.2 (hz x.1 x.2)
  · have hdist : dist (Φ y).2 (rayPlace (.inl x), (1 : ℝ) / 2) ≤ r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [Φ, levelChart]
      rw [add_sub_cancel_left]
      exact max_le h₂ h₃
    simp only [M]
    rw [hGeq ⟨x, hx⟩ (Φ y) h₁ hdist]
    refine Prod.ext ?_ rfl
    simp [Φ, levelChart]

end FurtherProofs.Orbifold

end
