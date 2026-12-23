import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.ClosedCurves
import Canon.Lemmas.Homfly.Satellite.ClosedBraidPush
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BandLift
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge

/-!
# Framed links over the planar annulus as bands

Every framed link over a plane region is the family of centre lines of thin bands, and over the
planar annulus these bands come from the thickened annulus.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_isBandsIn`: framed closed curves are centre lines of bands.
* `ComparisonTheorems.AnnulusClosure.exists_bands`: framed links over the planar annulus are given by
  bands in the thickened annulus.
-/

open Set Function Filter Homfly Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

variable {F : Set ℂ} {n : ℕ} {γ f : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The plane bands along the curves `γ i` in the direction of the fields `f i`. -/
def fieldBand (γ f : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ i p.1 + p.2 • f i p.1

/-- The derivative of the bands at the centre lines. -/
theorem hasFDerivAt_fieldBand (h : IsCurvesIn F γ f) (i : Fin n) (s : ℝ) :
    HasFDerivAt (fieldBand γ f i) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (γ i) s) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (f i s)) (s, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => γ i p.1) _ (s, (0 : ℝ)) :=
    ((h.1.contDiff i).differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp _ hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => f i p.1) _ (s, (0 : ℝ)) :=
    ((h.1.contDiff_field i).differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp _
      hasFDerivAt_fst
  refine (h1.add (hasFDerivAt_snd.smul h2)).congr_fderiv ?_
  ext <;> simp

/-- The bands are germs of bands along their centre lines. -/
theorem isBandGerm_fieldBand (h : IsCurvesIn F γ f) : IsBandGerm (𝓡 3) (fieldBand γ f) := by
  refine ⟨fun i => (((h.1.contDiff i).comp contDiff_fst).add
    (contDiff_snd.smul ((h.1.contDiff_field i).comp contDiff_fst))).contMDiff, fun i s t => ?_,
    fun i s => ?_, fun i j s s' hs => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · simp [fieldBand, h.1.periodic i s, h.1.periodic_field i s]
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_fieldBand h i s).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    exact Prod.ext_iff.2 (LinearIndependent.pair_iff.1 (h.1.indep i s) v.1 v.2 hv)
  · obtain ⟨hij, k, hk⟩ := h.1.inj i j s s' (by simpa [fieldBand] using hs)
    exact ⟨hij, -k, by push_cast; linarith⟩

/-- The centre lines of thin bands. -/
theorem level_thinBand_fieldBand (r : ℝ) : level (thinBand r (fieldBand γ f)) 0 = γ := by
  funext i s
  simp [level, thinBand_apply, fieldBand]

/-- The fields across thin bands. -/
theorem side_thinBand_fieldBand (h : IsCurvesIn F γ f) (r : ℝ) (i : Fin n) (s : ℝ) :
    side (thinBand r (fieldBand γ f)) 0 i s = r • f i s := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, r * p.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (r • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul r)
  have h2 := hasFDerivAt_fieldBand h i s
  rw [show (s, (0 : ℝ)) = (fun p : ℝ × ℝ => (p.1, r * p.2)) (s, 0) by simp] at h2
  have h3 : thinBand r (fieldBand γ f) i = fieldBand γ f i ∘ fun p : ℝ × ℝ => (p.1, r * p.2) :=
    funext fun p => thinBand_apply r _ i p.1 p.2
  rw [side, h3, (h2.comp (s, (0 : ℝ)) h1).fderiv]
  simp

/-- **Framed closed curves are the centre lines of bands.** -/
theorem exists_isBandsIn (h : IsCurvesIn F γ f) :
    ∃ (r : ℝ) (hb : IsBandsIn F (thinBand r (fieldBand γ f))), 0 < r ∧
      bandClass F _ hb = curveClass F γ f h := by
  have hg := isBandGerm_fieldBand h
  obtain ⟨ε, hε, hband⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => fieldBand γ f)
    (fun i => (hg.1 i).comp contDiff_snd.contMDiff) fun _ _ => hg
  have hmem : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, fieldBand γ f i (s, t) ∈ thickening F :=
    fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      (((hg.1 i).continuous.comp continuous_swap).tendsto (0, s)).eventually
        ((isOpen_thickening F).mem_nhds (by simpa [fieldBand] using h.2 i s))
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hmem)
  set r := min ε (δ / 2) with hr
  have hr0 : 0 < r := lt_min hε (half_pos hδ)
  have hb : IsBandsIn F (thinBand r (fieldBand γ f)) := by
    refine ⟨hband 0 (left_mem_Icc.2 zero_le_one) r hr0 (min_le_left _ _), ?_⟩
    rintro _ ⟨i, s, t, ht, rfl⟩
    have hper : Periodic (fun s => fieldBand γ f i (s, r * t)) 1 := fun s => hg.2.1 i s _
    obtain ⟨s', hs', he⟩ := hper.exists_mem_Ico₀ one_pos s
    rw [thinBand_apply]
    refine he ▸ hδF ?_ i s' (Ico_subset_Icc_self hs')
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr0]
    have := min_le_right ε (δ / 2)
    nlinarith [abs_nonneg t]
  refine ⟨r, hb, hr0, curveClass_eq_of_points (iUnion_congr fun i => ?_)⟩
  rw [level_thinBand_fieldBand, funext (side_thinBand_fieldBand h r i)]
  exact framedPointsOn_smul_field _ _ (fun _ => hr0) univ

/-- The thickened annulus covers the thickened planar annulus. -/
theorem exists_annulusPlane_eq {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ thickening Annulus.region) : ∃ q, annulusPlane q = p := by
  obtain ⟨h1, h2⟩ := Annulus.mem_thickening_region.1 hp
  refine ⟨((Circle.exp (shadow p).arg, -Real.log (unsquash ‖shadow p‖)), p 2), ?_⟩
  have hr : planeRadius (-Real.log (unsquash ‖shadow p‖)) = ‖shadow p‖ := by
    rw [planeRadius, neg_neg, Real.exp_log (unsquash_pos h1 h2), squash_unsquash h2]
  rw [annulusPlane_exp, hr]
  ext i
  fin_cases i
  · simp [Braid.ClosedBraid.cyl_apply_zero, Complex.norm_mul_cos_arg, shadow]
  · simp [Braid.ClosedBraid.cyl_apply_one, Complex.norm_mul_sin_arg, shadow]
  · simp [Braid.ClosedBraid.cyl_apply_two]

/-- **Framed links over the planar annulus are given by bands** in the thickened annulus, the
centre lines of which run through the framed points of the link. -/
theorem exists_bands (L : ClosedLink Annulus.region) :
    ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      bandClass Annulus.region _ (isBandsIn_annulusPlane hb) = Quot.mk _ L ∧
      ∀ i s, ∃ v, (annulusPlane (b i (s, 0)), deriv (fun s => annulusPlane (b i (s, 0))) s, v) ∈
        L.1.points := by
  obtain ⟨⟨⟨m, γ, f⟩, h⟩, rfl⟩ := (Published2.Links.Homfly.closedLinkEquiv _).surjective L
  obtain ⟨r, hB, hr, hclass⟩ := exists_isBandsIn h
  obtain ⟨b, hb, hbB⟩ := hB.1.exists_lift injective_annulusPlane
    (by simp [ModelWithCorners.interior_eq_univ])
    (fun w _ => preserves_annulusPlane.isLocalDiffeomorph contMDiff_annulusPlane w)
    fun i s t ht => by
      obtain ⟨q, hq⟩ := exists_annulusPlane_eq (hB.2 ⟨i, s, t, ht, rfl⟩)
      exact ⟨q, BoundarylessManifold.isInteriorPoint, hq⟩
  have hlevel : level (fun i p => annulusPlane (b i p)) 0 = γ := by
    rw [← level_thinBand_fieldBand (γ := γ) (f := f) r]
    exact funext fun i => funext fun s => hbB i s 0 abs_zero_le_one
  have hnear : ∀ i s, (fun p => annulusPlane (b i p)) =ᶠ[𝓝 (s, (0 : ℝ))]
      thinBand r (fieldBand γ f) i := fun i s => by
    filter_upwards [(continuous_snd.abs.tendsto (s, (0 : ℝ))).eventually
      (Iic_mem_nhds (by simp : |(0 : ℝ)| < 1))] with p hp
    exact hbB i p.1 p.2 hp
  have hside : side (fun i p => annulusPlane (b i p)) 0 = side (thinBand r (fieldBand γ f)) 0 :=
    funext fun i => funext fun s => by rw [side, side, (hnear i s).fderiv_eq]
  refine ⟨m, b, hb, (curveClass_congr (hlevel.trans (level_thinBand_fieldBand r).symm) hside).trans
    hclass, fun i s => ⟨f i s, ?_⟩⟩
  have hp : (Published2.Links.Homfly.closedLinkEquiv Annulus.region ⟨⟨m, γ, f⟩, h⟩).1.points =
      ⋃ j, framedPointsOn (γ j) (f j) univ := points_closedCurves γ f
  rw [hp]
  refine mem_iUnion.2 ⟨i, s, mem_univ _, 1, 1, 0, one_pos, one_pos, ?_⟩
  have e : (fun s => annulusPlane (b i (s, 0))) = γ i := congrFun hlevel i
  rw [e, congrFun e s]
  simp

end ComparisonTheorems.AnnulusClosure
