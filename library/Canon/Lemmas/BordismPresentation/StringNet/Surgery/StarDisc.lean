/-
Discs in which given straight segments from a point become the model star.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths
import Canon.Lemmas.BordismPresentation.StringNet.Value.Convex

/-!
# Star discs

Around an interior point of a piece of an embedded disc there is a small disc whose legs from the
centre down to the bottom side run along given straight segments from the point, listed
counterclockwise, and which meets those segments in these legs only.

## Main results

* `BordismPresentation.StringNets.exists_starDisc`: the disc.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- The centre of the square. -/
noncomputable abbrev squareCentre : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The `i`-th of `n` points on the bottom side. -/
noncomputable abbrev bottomPoint (n i : ℕ) : ℂ := ⟨(i + 1 : ℝ) / (n + 1), 0⟩

/-- A translate of a positive cone map, shrunk by `ε`, is near each point a selection among affine
maps of positive determinant. -/
theorem isSignedAffineSelectionAt_coneMap {F : ℂ → ℂ} (hF : IsPositiveConeMap F) {ε : ℝ}
    (hε : 0 < ε) (z c w : ℂ) :
    PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (fun y => z + ε • F (y - c)) w := by
  classical
  obtain ⟨A, hA, hsel⟩ := hF.pieces
  refine ⟨univ, univ_mem, A.image fun a =>
    (ε • a).toAffineMap + AffineMap.const ℝ ℂ (z - ε • a c), fun b hb => ?_, fun y _ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simp only [AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear, add_zero,
      LinearMap.det_smul, Units.val_one, Int.cast_one, one_mul]
    exact mul_pos (pow_pos hε _) (hA a ha)
  · obtain ⟨a, ha, e⟩ := hsel (y - c)
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    simp [e, smul_sub]
    ring

/-- A disc moved into a smaller part by a positive piecewise affine embedding of the square. -/
theorem isEmbeddedDisc_comp (hd : IsEmbeddedDisc σ U h) {R : ℂ → ℂ} (hc : Continuous R)
    (hi : Function.Injective R) (hR : MapsTo R unitSquare unitSquare)
    (hR' : MapsTo R openUnitSquare openUnitSquare)
    (hsel : ∀ w, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) R w) :
    IsEmbeddedDisc σ U (h ∘ R) where
  isPLMap := by
    classical
    have hc' : Continuous fun q : unitSquare => (⟨R q, hR q.2⟩ : unitSquare) :=
      (hc.comp continuous_subtype_val).subtype_mk _
    refine ⟨hd.isPLMap.1.comp hc', fun e he p hp => ?_⟩
    obtain ⟨u, hu, A, -, hA⟩ := hsel p
    obtain ⟨v, hv, B, hB⟩ := hd.isPLMap.2 e he ⟨R p, hR p.2⟩ hp
    refine ⟨Subtype.val ⁻¹' u ∩ (fun q : unitSquare => (⟨R q, hR q.2⟩ : unitSquare)) ⁻¹' v,
      inter_mem (continuous_subtype_val.continuousAt hu) (hc'.continuousAt hv),
      Finset.image₂ (fun b a => b.comp a) B A, fun y hy => ?_⟩
    obtain ⟨a, ha, e₁⟩ := hA y hy.1
    obtain ⟨b, hb, e₂⟩ := hB _ hy.2
    exact ⟨_, Finset.mem_image₂_of_mem hb ha, e₂.trans (congrArg b e₁)⟩
  injOn := hd.injOn.comp hi.injOn hR
  mapsTo := hd.mapsTo.comp hR
  positive w hw e he hwe := by
    classical
    obtain ⟨u, hu, A, hA, hAsel⟩ := hsel w
    obtain ⟨v, hv, B, hB, hBsel⟩ := hd.positive (R w) (hR' hw) e he hwe
    refine ⟨u ∩ R ⁻¹' v, inter_mem hu (hc.continuousAt hv),
      Finset.image₂ (fun b a => b.comp a) B A, ?_, fun y hy => ?_⟩
    · simp only [Finset.forall_mem_image₂]
      intro b hb a ha
      have h₁ := hB b hb
      have h₂ := hA a ha
      simp only [Units.val_one, Int.cast_one, one_mul] at h₁ h₂ ⊢
      rw [AffineMap.comp_linear, LinearMap.det_comp]
      exact mul_pos h₁ h₂
    · obtain ⟨a, ha, e₁⟩ := hAsel y hy.1
      obtain ⟨b, hb, e₂⟩ := hBsel _ hy.2
      exact ⟨_, Finset.mem_image₂_of_mem hb ha, e₂.trans (congrArg b e₁)⟩

/-- **Star discs.**  Counterclockwise segments from an interior point of a piece are, near the
point, the legs of a disc in the piece, which meets them there only. -/
theorem exists_starDisc (hd : IsEmbeddedDisc σ U h) {Q : Set ℂ} (hQ : Convex ℝ Q)
    (hQs : Q ⊆ unitSquare) {z : ℂ} (hz : z ∈ interior Q) {q : List ℂ}
    (hq : ∀ x ∈ q, x ∈ frontier Q) (hnd : q.Nodup) (hccw : IsCcwList z id q) :
    ∃ R : ℂ → ℂ, IsEmbeddedDisc σ U (h ∘ R) ∧ R squareCentre = z ∧ MapsTo R unitSquare Q ∧
      ∀ (i : ℕ) (hi : i < q.length), ∃ ρ ∈ Ioc (0 : ℝ) 1,
        (∀ r : ℝ, 0 ≤ r → R (squareCentre + r • (bottomPoint q.length i - squareCentre)) =
          z + (ρ * r) • (q[i] - z)) ∧
        ∀ w ∈ unitSquare, ∀ s : ℝ, 0 ≤ s → R w = z + s • (q[i] - z) →
          w ∈ segment ℝ squareCentre (bottomPoint q.length i) := by
  set n := q.length with hn
  have hne : ∀ i : Fin n, q[i.1] - z ≠ 0 := fun i e =>
    (hq _ (List.getElem_mem i.2)).2 (sub_eq_zero.1 e ▸ hz)
  obtain ⟨F, hF, hFr⟩ := exists_isPositiveConeMap_rays
    (t := fun i : Fin n => 2 * ((i.1 + 1 : ℝ) / (n + 1)) - 1)
    (fun i j hij => by
      have : (i.1 + 1 : ℝ) / (n + 1) < (j.1 + 1) / (n + 1) := by
        gcongr
        exact_mod_cast hij
      linarith)
    (v := fun i => q[i.1] - z) hne
    (fun i j hij => not_sameRay hQ hz (hq _ (List.getElem_mem i.2)) (hq _ (List.getElem_mem j.2))
      fun e => hij (Fin.ext ((hnd.getElem_inj_iff).1 e)))
    (fun i j l hij hjl => (List.triplewise_iff_getElem.1 hccw) i.1 j.1 l.1 hij hjl l.2)
  choose r hr hFr using hFr
  have hF0 : F 0 = 0 := by simpa using hF.smul 0 le_rfl 0
  have hcont : Continuous fun w => F (w - squareCentre) :=
    hF.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨M, hM⟩ := ((isCompact_Icc.reProdIm isCompact_Icc : IsCompact unitSquare).image
    hcont).isBounded.exists_norm_le
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  -- the shrinking factor
  have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, ε * (|M| + 1) < δ :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually_lt_const hδ
  have h₂ : ∀ i : Fin n, ∀ᶠ ε : ℝ in 𝓝 0, ε * (r i / 2) < 1 := fun i =>
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually_lt_const one_pos
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ := (((h₁.and (eventually_all.2 h₂)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and eventually_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  set R : ℂ → ℂ := fun w => z + ε • F (w - squareCentre) with hR
  have hRint : ∀ w ∈ unitSquare, R w ∈ interior Q := by
    intro w hw
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, hR, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((hM _ (mem_image_of_mem _ hw)).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hε.le).trans_lt hε₁
  have hopen : interior Q ⊆ openUnitSquare := by
    have := interior_mono hQs
    rwa [unitSquare, Complex.interior_reProdIm, interior_Icc] at this
  have hb : ∀ i : Fin n, bottomPoint n i - squareCentre =
      (1 / 2 : ℝ) • below (2 * ((i.1 + 1 : ℝ) / (n + 1)) - 1) := fun i => by
    simp [bottomPoint, squareCentre, below, Complex.ext_iff]; ring
  refine ⟨R, isEmbeddedDisc_comp hd (continuous_const.add (hcont.const_smul ε)) ?_ ?_ ?_
      (isSignedAffineSelectionAt_coneMap hF hε z squareCentre), by simp [hR, hF0],
    fun w hw => interior_subset (hRint w hw), fun i hi => ?_⟩
  · exact fun w w' e => sub_left_injective (hF.injective
      (smul_right_injective ℂ hε.ne' (add_right_injective z e)))
  · exact fun w hw => hQs (interior_subset (hRint w hw))
  · exact fun w hw => hopen (hRint w (openUnitSquare_subset hw))
  · refine ⟨ε * (r ⟨i, hi⟩ / 2), ⟨mul_pos hε (half_pos (hr _)), (hε₂ ⟨i, hi⟩).le⟩,
      fun s hs => ?_, fun w hw s hs e => ?_⟩
    · rw [hR]
      simp only [add_sub_cancel_left]
      rw [hb ⟨i, hi⟩, smul_smul, hF.smul _ (by positivity), hFr, smul_smul, smul_smul]
      congr 2
      ring
    · have hρ : 0 < ε * r ⟨i, hi⟩ := mul_pos hε (hr _)
      have e₁ : F (w - squareCentre) = F ((s / (ε * r ⟨i, hi⟩)) •
          below (2 * ((i + 1 : ℝ) / (n + 1)) - 1)) := by
        refine smul_right_injective ℂ hε.ne' ?_
        show ε • F _ = ε • F _
        rw [hF.smul _ (div_nonneg hs hρ.le), hFr ⟨i, hi⟩, smul_smul, smul_smul,
          show ε * (s / (ε * r ⟨i, hi⟩)) * r ⟨i, hi⟩ = s by field_simp [(hr _).ne']]
        exact add_right_injective z e
      set k := s / (ε * r ⟨i, hi⟩) with hk
      have hw' := hF.injective e₁
      have hk1 : 2 * k ≤ 1 := by
        have := congrArg Complex.im hw'
        simp [below, squareCentre] at this
        linarith [hw.2.1]
      refine ⟨1 - 2 * k, 2 * k, by linarith, by have := div_nonneg hs hρ.le; linarith, by ring, ?_⟩
      rw [show below (2 * ((i + 1 : ℝ) / (n + 1)) - 1) =
        (2 : ℝ) • (bottomPoint n i - squareCentre) by
          rw [hb ⟨i, hi⟩, smul_smul]; norm_num] at hw'
      rw [eq_add_of_sub_eq hw']
      module

end BordismPresentation.StringNets
