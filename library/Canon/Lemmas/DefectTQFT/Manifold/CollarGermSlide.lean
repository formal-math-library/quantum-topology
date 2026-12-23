/-
Extension of a germ of diffeomorphism of a collar, with control of the motion along the face.
-/
import Canon.Lemmas.Bordism.CollarGerm

/-!
# Germs of collar diffeomorphisms, slide form

`Manifold.exists_diffeomorph_eq_germ` extends a germ `g` of diffeomorphism of `[0, ∞) × N` along
the end to a diffeomorphism which is the identity far out.  Here the extension is sharpened: it
can be chosen so that its component in `N` at height `t` is that of `g` at a height `τ t` inside
the domain of `g`.  In particular, it fixes the component in `N` of every point over which the
germ does, and its derivative along `N` there is that of the germ.

## Main results

* `DefectTQFT.exists_diffeomorph_eq_germ_slide`: the extension.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
  [BoundarylessManifold J N]

/-- A germ of diffeomorphism of a collar along its end extends to a diffeomorphism of the collar
which is the identity far out and whose component in the face is that of the germ at a height
inside the domain of the germ. -/
theorem exists_diffeomorph_eq_germ_slide
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (τ : ℝ → ℝ) (ε R : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Γ p = g p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord p.1 → Γ p = p) ∧
      (∀ t, 0 ≤ t → 0 ≤ τ t ∧ τ t ≤ t) ∧ (∀ t x, 0 ≤ t → (halfLineMk (τ t), x) ∈ U) ∧
      ∀ q : EuclideanHalfSpace 1 × N,
        (Γ q).2 = (g (halfLineMk (τ (halfLineCoord q.1)), q.2)).2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  -- the height is interpolated
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd⟩ :=
    exists_height_interpolation hV hV0 hh hfix
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  set e := Equiv.ofBijective _ (bijective_prodMk_halfLineMk hAsm.continuous hAnn hA0 hAfar hAd)
  -- far out the height at which the germ is read is frozen
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  have hη : δ / 3 < δ / 2 := by linarith
  set τ : ℝ → ℝ := fun t => t * (1 - SmoothReparam.step (δ / 3) (δ / 2) t) with hτ
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hτfar : ∀ t, δ / 2 ≤ t → τ t = 0 := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_ge hη ht, sub_self, mul_zero]
  have hτbd : ∀ t, 0 ≤ t → 0 ≤ τ t ∧ τ t ≤ t := fun t ht =>
    ⟨mul_nonneg ht (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _)),
      mul_le_of_le_one_right ht (sub_le_self _ (SmoothReparam.step_nonneg _ _ _))⟩
  have hτlt : ∀ t, 0 ≤ t → τ t < δ := fun t ht => by
    rcases le_or_gt (δ / 2) t with h1 | h1
    · rw [hτfar t h1]
      exact hδ
    · linarith [(hτbd t ht).2]
  have hτU : ∀ t x, 0 ≤ t → (halfLineMk (τ t), x) ∈ U := fun t x ht => hmemU _ (by
    change halfLineCoord (halfLineMk (τ t)) < δ
    rw [halfLineCoord_mk_of_nonneg (hτbd t ht).1]
    exact hτlt t ht)
  set Φ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (q.1, (g (halfLineMk (τ (halfLineCoord q.1)), q.2)).2) with hΦ
  have hκ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (τ (halfLineCoord q.1)), q.2)) :=
    (contMDiff_halfLineMk_comp
      (hτsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => (hτbd _ (halfLineCoord_nonneg _)).1)).prodMk contMDiff_snd
  have hΦsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ := fun q =>
    contMDiffAt_fst.prodMk (contMDiffAt_snd.comp q
      (ContMDiffAt.comp (g := g) q (hg _ (hτU _ _ (halfLineCoord_nonneg _))).contMDiffAt (hκ q)))
  have hsl := fun q : EuclideanHalfSpace 1 × N => hslice _
    (hτbd _ (halfLineCoord_nonneg q.1)).1 (hτlt _ (halfLineCoord_nonneg q.1))
  have hΦbij : Bijective Φ := by
    refine ⟨fun q q' hqq' => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
      rw [← h1] at h2
      exact Prod.ext h1 ((hsl q).1.1 h2)
    · obtain ⟨x, hx⟩ := (hsl p).1.2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  -- near the end the quotient of the two extensions is the germ
  obtain ⟨ε₀, hε₀, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    ((show ContinuousOn g U from fun p hp => (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
      ).isOpen_inter_preimage hU
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < εA
      rw [hzero]
      exact hεA⟩)
  have hnear : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < min ε₀ (δ / 3) →
      e.symm (Φ p) = g p := by
    intro p hp
    obtain ⟨hpU, hgp⟩ := hO p (hp.trans_le (min_le_left _ _))
    rw [Equiv.symm_apply_eq]
    change (p.1, (g (halfLineMk (τ (halfLineCoord p.1)), p.2)).2) =
      (halfLineMk (A (g p)), (g p).2)
    rw [hAnear _ hgp, hhg p hpU, halfLineMk_coord, hτ]
    simp only [SmoothReparam.step_of_le hη (hp.le.trans (min_le_right _ _)), sub_zero, mul_one,
      halfLineMk_coord]
  have hfar : ∀ p : EuclideanHalfSpace 1 × N, max RA (δ / 2) ≤ halfLineCoord p.1 →
      e.symm (Φ p) = p := by
    intro p hp
    rw [Equiv.symm_apply_eq]
    change (p.1, (g (halfLineMk (τ (halfLineCoord p.1)), p.2)).2) = (halfLineMk (A p), p.2)
    rw [hτfar _ ((le_max_right _ _).trans hp), hg0, hAfar p ((le_max_left _ _).trans hp),
      halfLineMk_coord]
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (fun p => e.symm (Φ p)) := by
    intro p
    by_cases hp : halfLineCoord p.1 < min ε₀ (δ / 3)
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hg p (hO p (hp.trans_le (min_le_left _ _))).1) ?_
      filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds hp] with p' hp'
      exact (hnear p' hp').symm
    · have hpos : 0 < halfLineCoord p.1 := (lt_min hε₀ (by linarith)).trans_le (not_lt.1 hp)
      have hΦloc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ p :=
        isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          (isInteriorPoint_of_halfLineCoord_pos hpos) (Eventually.of_forall fun y => hΦsm y)
          (bijective_mfderiv_of_injective ((injective_mfderiv_iff_of_fst_eq
            ((hΦsm p).mdifferentiableAt (by simp)) (fun _ => rfl)).2 ((hsl p).2 p.2)))
      have hq : 0 < halfLineCoord (e.symm (Φ p)).1 := by
        refine (halfLineCoord_nonneg _).lt_of_ne' fun h0 => hpos.ne' ?_
        have h5 : e.symm (Φ p) = (halfLineMk 0, (e.symm (Φ p)).2) :=
          Prod.ext (halfLine_ext (by rw [h0, hzero])) rfl
        calc halfLineCoord p.1 = halfLineCoord (e (e.symm (Φ p))).1 := by
              rw [e.apply_symm_apply]
          _ = halfLineCoord (halfLineMk (A (e.symm (Φ p)))) := rfl
          _ = 0 := by rw [h5, hA0, hzero]
      have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ e.symm
          (e (e.symm (Φ p))) :=
        isLocalDiffeomorphAt_of_eventually_comp_eq
          (isLocalDiffeomorphAt_prodMk_halfLineMk hAsm hAnn hAd hq)
          ((Diffeomorph.refl ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N) ∞).isLocalDiffeomorph _)
          (Eventually.of_forall fun u => e.symm_apply_apply u)
      rw [e.apply_symm_apply] at h1
      exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N) hΦloc h1
  refine ⟨hloc.diffeomorphOfBijective (e.symm.bijective.comp hΦbij), τ, min ε₀ (δ / 3),
    max RA (δ / 2), lt_min hε₀ (by linarith), hnear, hfar, hτbd, hτU, fun q => ?_⟩
  calc (e.symm (Φ q)).2 = (e (e.symm (Φ q))).2 := rfl
    _ = (Φ q).2 := by rw [e.apply_symm_apply]

end DefectTQFT

end
