/-
Discs with rims and the spheres that they make.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.Jordan.ArcFamilyTransport

/-!
# Discs and spheres

A Jordan curve on a sphere cuts it into two discs with that rim, and two discs that meet in their
common rim form a sphere.  The disc without its rim is connected and dense in it.  Straightened
cells over triangles are discs, and standard spheres are spheres.

## Main results

* `LowDimensionalTopology.Tower.exists_discs_of_isJordanCurve`.
* `LowDimensionalTopology.Tower.IsDiscWithRim.nonempty_homeomorph_union`.

This file contains auxiliary lemmas only.
-/

open Set Metric Function
open scoped OnePoint

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A Jordan curve on a sphere bounds two discs**, which cover the sphere and meet in the
curve. -/
theorem exists_discs_of_isJordanCurve {U Z : Set Space3}
    (hU : Nonempty (U ≃ₜ sphere (0 : Space3) 1)) (hZ : Z ⊆ U) (hJ : Jordan.IsJordanCurve Z) :
    ∃ X₁ X₂, IsDiscWithRim X₁ Z ∧ IsDiscWithRim X₂ Z ∧ X₁ ∪ X₂ = U ∧ X₁ ∩ X₂ = Z := by
  obtain ⟨e⟩ := hU
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨s, -⟩ := Jordan.exists_homeomorph_onePoint_sphere
    ⟨EuclideanSpace.single 0 1, by simp⟩
  set c : Circle → OnePoint ℂ := fun u => s.symm (e ⟨γ u, hZ (mem_range_self u)⟩)
  have hc : Topology.IsEmbedding c := (Continuous.isClosedEmbedding (by fun_prop) fun u v h =>
    hinj (congrArg Subtype.val (e.injective (s.symm.injective h)))).isEmbedding
  -- the curve is the unit circle of a completed plane
  obtain ⟨H, hH⟩ := Kleinian.Uniformisation.exists_homeomorph_realCircle ⟨c, hc, rfl⟩
  set T := Kleinian.Uniformisation.sphereMoebius Kleinian.Uniformisation.cayley
  let φ : OnePoint ℂ ≃ₜ U := (T.symm.trans H).trans (s.trans e.symm)
  have hφ : Injective fun x => (φ x : Space3) := Subtype.val_injective.comp φ.injective
  have hφc : Continuous fun x => (φ x : Space3) := continuous_subtype_val.comp φ.continuous
  set ι := Kleinian.Uniformisation.inversionAt 0
  have hι : ∀ z : ℂ, z ≠ 0 → ι z = ((z⁻¹ : ℂ) : OnePoint ℂ) := fun z hz => by
    rw [Kleinian.Uniformisation.inversionAt_coe hz, sub_zero]
  set A : Set (OnePoint ℂ) := (↑) '' closedBall (0 : ℂ) 1
  set S : Set (OnePoint ℂ) := (↑) '' sphere (0 : ℂ) 1
  have hS : (fun x => (φ x : Space3)) '' S = range γ := by
    have hT : T.symm '' S = Kleinian.Uniformisation.realCircle := by
      simp only [S, T.image_symm, ← Kleinian.Uniformisation.image_cayley_realCircle, T,
        Homeomorph.preimage_image]
    have hrw : (fun x => (φ x : Space3)) = (fun y => ((s.trans e.symm) y : Space3)) ∘ H ∘ T.symm :=
      rfl
    rw [hrw, image_comp, image_comp, hT, hH, ← range_comp]
    congr 1
    funext u
    simp [c]
  have hιS : ι '' S = S := by
    have hmaps : MapsTo ι S S := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z⁻¹, by simpa using hz, (hι z (ne_of_mem_sphere hz one_ne_zero)).symm⟩
    refine Subset.antisymm hmaps.image_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : (z⁻¹ : ℂ) ∈ sphere (0 : ℂ) 1 := by simpa using hz
    exact ⟨_, mem_image_of_mem _ hz', by
      rw [hι _ (ne_of_mem_sphere hz' one_ne_zero), inv_inv]⟩
  have hcover : A ∪ ι '' A = univ := eq_univ_of_forall fun x => by
    induction x using OnePoint.rec with
    | infty =>
      exact Or.inr ⟨(0 : ℂ), mem_image_of_mem _ (mem_closedBall_self zero_le_one),
        Kleinian.Uniformisation.inversionAt_self 0⟩
    | coe z =>
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · exact Or.inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
      · have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
        refine Or.inr ⟨(z⁻¹ : ℂ), mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_), ?_⟩
        · rw [norm_inv]
          exact inv_le_one_of_one_le₀ hz.le
        · rw [hι _ (inv_ne_zero hz0), inv_inv]
  have hmeet : A ∩ ι '' A = S := by
    refine Subset.antisymm ?_ (subset_inter (image_mono sphere_subset_closedBall)
      (hιS.symm.subset.trans (image_mono (image_mono sphere_subset_closedBall))))
    rintro _ ⟨⟨z, hz, rfl⟩, _, ⟨w, hw, rfl⟩, hzw⟩
    rw [mem_closedBall_zero_iff] at hz hw
    have hw0 : w ≠ 0 := fun h => OnePoint.coe_ne_infty z
      (hzw.symm.trans (h ▸ Kleinian.Uniformisation.inversionAt_self 0))
    rw [hι w hw0, OnePoint.coe_eq_coe] at hzw
    subst hzw
    refine mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (le_antisymm hz ?_))
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.2 hw0)).2 hw
  refine ⟨(fun x => (φ x : Space3)) '' A, (fun x => (φ x : Space3)) '' (ι '' A),
    ⟨fun z => φ (z : OnePoint ℂ), (hφc.comp OnePoint.continuous_coe).continuousOn,
      (hφ.comp OnePoint.coe_injective).injOn, ?_, ?_⟩,
    ⟨fun z => φ (ι (z : OnePoint ℂ)),
      (hφc.comp (ι.continuous.comp OnePoint.continuous_coe)).continuousOn,
      (hφ.comp (ι.injective.comp OnePoint.coe_injective)).injOn, ?_, ?_⟩, ?_, ?_⟩
  · simp only [A, image_image]
  · simp only [← hS, S, image_image]
  · simp only [A, image_image]
  · rw [← hS, ← hιS]
    simp only [S, image_image]
  · rw [← image_union, hcover, image_univ, range_comp' Subtype.val φ, φ.surjective.range_eq,
      image_univ, Subtype.range_coe]
  · rw [← image_inter hφ, hmeet, hS]

/-- A disc may be parametrised so as to agree on the circle with a given disc that has the same
rim. -/
private theorem IsDiscWithRim.exists_eqOn_rim {Y Z : Set Space3} (hY : IsDiscWithRim Y Z)
    {f : ℂ → Space3} (hf : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hfZ : f '' sphere 0 1 = Z) : ∃ k : ℂ → Space3, ContinuousOn k (closedBall 0 1) ∧
      InjOn k (closedBall 0 1) ∧ k '' closedBall 0 1 = Y ∧ EqOn k f (sphere 0 1) := by
  obtain ⟨g, hg, hgi, rfl, hgZ⟩ := hY
  set C : Set ℂ := sphere 0 1
  have hCD : C ⊆ closedBall 0 1 := sphere_subset_closedBall
  -- the identification of the two rims, and its cone
  set u : ℂ → ℂ := fun z => invFunOn g C (f z)
  set v : ℂ → ℂ := fun z => invFunOn f C (g z)
  have hfg : ∀ z ∈ C, ∃ w ∈ C, g w = f z := fun z hz => by
    rw [← mem_image, hgZ, ← hfZ]
    exact mem_image_of_mem f hz
  have hgf : ∀ z ∈ C, ∃ w ∈ C, f w = g z := fun z hz => by
    rw [← mem_image, hfZ, ← hgZ]
    exact mem_image_of_mem g hz
  have hum : MapsTo u C C := fun z hz => invFunOn_mem (hfg z hz)
  have hvm : MapsTo v C C := fun z hz => invFunOn_mem (hgf z hz)
  have hgu : ∀ z ∈ C, g (u z) = f z := fun z hz => invFunOn_eq (hfg z hz)
  have hfv : ∀ z ∈ C, f (v z) = g z := fun z hz => invFunOn_eq (hgf z hz)
  have huc : ContinuousOn u C :=
    (Jordan.continuousOn_invFunOn (isCompact_sphere 0 1) (hg.mono hCD) (hgi.mono hCD)).comp
      (hf.mono hCD) fun z hz => hgu z hz ▸ mem_image_of_mem g (hum hz)
  have huv : ∀ z ∈ C, u (v z) = z := fun z hz =>
    hgi (hCD (hum (hvm hz))) (hCD hz) ((hgu _ (hvm hz)).trans (hfv z hz))
  have hvu : ∀ z ∈ C, v (u z) = z := fun z hz =>
    hfi (hCD (hvm (hum hz))) (hCD hz) ((hfv _ (hum hz)).trans (hgu z hz))
  have hcone : ∀ {w : ℂ → ℂ}, MapsTo w C C →
      MapsTo (Jordan.circleCone w) (closedBall 0 1) (closedBall 0 1) := fun hw z hz => by
    rwa [mem_closedBall_zero_iff, Jordan.norm_circleCone hw, ← mem_closedBall_zero_iff]
  have hbij : BijOn (Jordan.circleCone u) (closedBall 0 1) (closedBall 0 1) :=
    InvOn.bijOn ⟨fun z _ => Jordan.circleCone_circleCone hum hvu z,
      fun z _ => Jordan.circleCone_circleCone hvm huv z⟩ (hcone hum) (hcone hvm)
  refine ⟨g ∘ Jordan.circleCone u,
    hg.comp (Jordan.continuous_circleCone huc hum).continuousOn (hcone hum),
    hgi.comp hbij.injOn (hcone hum), by rw [image_comp, hbij.image_eq], fun z hz => ?_⟩
  rw [comp_apply, Jordan.circleCone_of_mem_sphere u hz, hgu z hz]

/-- **Two discs with a common rim and nothing else in common make a sphere.** -/
theorem IsDiscWithRim.nonempty_homeomorph_union {X Y Z : Set Space3} (hX : IsDiscWithRim X Z)
    (hY : IsDiscWithRim Y Z) (h : X ∩ Y = Z) :
    Nonempty (↥(X ∪ Y) ≃ₜ sphere (0 : Space3) 1) := by
  obtain ⟨f, hf, hfi, rfl, hfZ⟩ := hX
  obtain ⟨k, hk, hki, rfl, hkC⟩ := hY.exists_eqOn_rim hf hfi hfZ
  -- the two hemispheres over the disc
  set pr : Space3 → ℂ := fun x => ⟨x 0, x 1⟩
  have hprc : Continuous pr := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun x : Space3 => (x 0, x 1)) (by fun_prop)
  have hnorm : ∀ x ∈ sphere (0 : Space3) 1, ‖pr x‖ ^ 2 + x 2 ^ 2 = 1 := fun x hx => by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hx, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have hprD : ∀ x : sphere (0 : Space3) 1, pr x ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff]
    nlinarith [hnorm x x.2, sq_nonneg ((x : Space3) 2), norm_nonneg (pr x)]
  have hequ : ∀ x : sphere (0 : Space3) 1,
      pr x ∈ sphere (0 : ℂ) 1 ↔ (x : Space3) 2 = 0 := fun x => by
    rw [mem_sphere_zero_iff_norm]
    refine ⟨fun h1 => by simpa [h1] using hnorm x x.2, fun h0 => ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    simpa [h0] using hnorm x x.2
  set P : sphere (0 : Space3) 1 → Space3 := fun x =>
    if 0 ≤ (x : Space3) 2 then f (pr x) else k (pr x)
  have hPc : Continuous P := continuous_if_le continuous_const (by fun_prop)
    (hf.comp (hprc.comp continuous_subtype_val).continuousOn fun x _ => hprD x)
    (hk.comp (hprc.comp continuous_subtype_val).continuousOn fun x _ => hprD x)
    fun x hx => (hkC ((hequ x).2 hx.symm)).symm
  have hlift : ∀ x y : sphere (0 : Space3) 1, pr x = pr y →
      0 ≤ (x : Space3) 2 * (y : Space3) 2 → x = y := fun x y hxy hs => by
    have hsq := (hnorm x x.2).trans (hnorm y y.2).symm
    rw [hxy, add_right_inj, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    have h2 : (x : Space3) 2 = (y : Space3) 2 := hsq.elim id fun he => by
      rw [he] at hs ⊢
      nlinarith [sq_nonneg ((y : Space3) 2)]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [congrArg Complex.re hxy, congrArg Complex.im hxy, h2]
  have hcross : ∀ x y : sphere (0 : Space3) 1, (y : Space3) 2 < 0 → f (pr x) ≠ k (pr y) := by
    intro x y hy he
    have hy' : k (pr y) ∈ f '' sphere 0 1 :=
      hfZ.symm ▸ h ▸ ⟨he ▸ mem_image_of_mem f (hprD x), mem_image_of_mem k (hprD y)⟩
    rw [← hkC.image_eq] at hy'
    exact hy.ne ((hequ y).1
      ((hki.mem_image_iff sphere_subset_closedBall (hprD y)).1 hy'))
  have hPi : Injective P := by
    intro x y he
    simp only [P] at he
    split_ifs at he with hx hy hy
    · exact hlift x y (hfi (hprD x) (hprD y) he) (mul_nonneg hx hy)
    · exact absurd he (hcross x y (not_le.1 hy))
    · exact absurd he.symm (hcross y x (not_le.1 hx))
    · exact hlift x y (hki (hprD x) (hprD y) he)
        (mul_nonneg_of_nonpos_of_nonpos (not_le.1 hx).le (not_le.1 hy).le)
  have hup : ∀ (z : ℂ) (t : ℝ), t ^ 2 = 1 - ‖z‖ ^ 2 →
      !₂[z.re, z.im, t] ∈ sphere (0 : Space3) 1 := fun z t ht => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp [ht, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hPr : range P = f '' closedBall 0 1 ∪ k '' closedBall 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) (union_subset ?_ ?_)
    · simp only [P]
      split_ifs
      exacts [Or.inl (mem_image_of_mem f (hprD x)), Or.inr (mem_image_of_mem k (hprD x))]
    all_goals
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
    · refine ⟨⟨!₂[z.re, z.im, √(1 - ‖z‖ ^ 2)], hup z _ (Real.sq_sqrt (sub_nonneg.2 hz1))⟩, ?_⟩
      simp [P, pr, Real.sqrt_nonneg]
    · refine ⟨⟨!₂[z.re, z.im, -√(1 - ‖z‖ ^ 2)],
        hup z _ (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.2 hz1)])⟩, ?_⟩
      rcases hz1.eq_or_lt with hz' | hz'
      · have hC : z ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm]
          nlinarith [norm_nonneg z]
        simp [P, pr, hz', hkC hC]
      · simp [P, pr, not_le.2 (Real.sqrt_pos.2 (sub_pos.2 hz'))]
  rw [← hPr]
  exact ⟨(hPc.isClosedEmbedding hPi).isEmbedding.toHomeomorph.symm⟩

/-- A disc without its rim is connected and dense in the disc. -/
theorem IsDiscWithRim.isConnected_diff {X Z : Set Space3} (h : IsDiscWithRim X Z) :
    IsConnected (X \ Z) ∧ closure (X \ Z) = X := by
  obtain ⟨j, hj, hji, rfl, rfl⟩ := h
  rw [← hji.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  refine ⟨((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)).image j
    (hj.mono ball_subset_closedBall), Subset.antisymm
    (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hj).isClosed) ?_⟩
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact (hj.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure

/-- A cell straightened over a triangle is a disc. -/
theorem isDiscWithRim_of_isStraightened {K : ℕ} {A Z : Set Space3}
    {b : AffineBasis (Fin 3) ℝ ℂ} (hA : IsStraightened K b A Z) : IsDiscWithRim A Z := by
  obtain ⟨hZA, h, hi, hinv, hbij, hrim, -, hic, -, -⟩ := hA
  set C := convexHull ℝ (range b)
  have hcpt : IsCompact C := (finite_range b).isCompact_convexHull ℝ
  obtain ⟨e, -, he, her⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range b)) ⟨_, b.centroid_mem_interior_convexHull⟩ hcpt.isBounded
  rw [hcpt.isClosed.closure_eq] at he
  have heC : e.symm '' closedBall 0 1 = C := by rw [← he, ← image_comp]; simp
  have heR : e.symm '' sphere 0 1 = frontier C := by rw [← her, ← image_comp]; simp [C]
  refine ⟨fun z => hi (e.symm z), hic.comp e.symm.continuous.continuousOn
    (mapsTo_iff_image_subset.2 heC.subset), fun x hx y hy hxy => ?_, ?_, ?_⟩
  · exact e.symm.injective (hinv.right.injOn (heC ▸ mem_image_of_mem _ hx)
      (heC ▸ mem_image_of_mem _ hy) hxy)
  · rw [← image_image hi e.symm, heC, ← hbij.image_eq, hinv.left.image_image]
  · rw [← image_image hi e.symm, heR, ← hrim]
    exact hinv.left.image_image' hZA

end LowDimensionalTopology.Tower
