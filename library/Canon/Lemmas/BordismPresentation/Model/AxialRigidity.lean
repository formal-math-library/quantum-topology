/-
Isomorphisms of planar bordisms which keep the real axis of an axial model.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneRigidity
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.PlanarIsotopyClass
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Rigidity of axial models

An axial model of a bordism into the circle is the closed unit disc without round discs centred on
the real axis.  An isomorphism of the bordism which carries the points on the real axis to such
points is isotopic to the identity relative to the collars, so the class of its mapping cylinder
is the class of the cylinder.  In particular an isomorphism which commutes with the reflection has
this class, and two isomorphisms which carry one reflection to another have the same class:
equivariant classes are unique.

## Main results

* `BordismPresentation.Model.ofDiffeo_eq_id_of_real`: rigidity.
* `BordismPresentation.Model.ofDiffeo_eq_id_of_reflection`: the case of a reflection.
* `BordismPresentation.Model.ofDiffeo_eq_of_reflection`: uniqueness of equivariant classes.
-/

open Set Filter Function Metric
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismPresentation.Model

open BordismB
open TwoBordism (Class)
open PlanarDomain Manifold

section Extension

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}

/-- A point off the boundary of a planar bordism is sent to the interior of the image. -/
theorem mem_interior_range_of_notMem_boundary (hι : W.IsPlanarEmbedding ι) {x : W.carrier}
    (hx : x ∉ (𝓡∂ 2).boundary W.carrier) : ι x ∈ interior (range ι) := by
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.2 hx)
    (Eventually.of_forall fun y => hι.2.1 y) (hι.preserves x).bijective_mfderiv
  obtain ⟨Φ, hxs, heq⟩ := hloc
  refine mem_interior.2 ⟨Φ.target, ?_, Φ.open_target, by
    rw [heq hxs]; exact Φ.toPartialEquiv.map_source hxs⟩
  intro z hz
  exact ⟨Φ.toPartialEquiv.symm z,
    (heq (Φ.toPartialEquiv.map_target hz)).trans (Φ.toPartialEquiv.right_inv hz)⟩

/-- A point which a planar embedding sends to the interior of the image is off the boundary. -/
theorem notMem_boundary_of_mem_interior_range (hι : W.IsPlanarEmbedding ι) {x : W.carrier}
    (hx : ι x ∈ interior (range ι)) : x ∉ (𝓡∂ 2).boundary W.carrier := by
  have : Nonempty W.carrier := ⟨x⟩
  have hball : ∀ᶠ w in 𝓝 (ι x), w ∈ range ι := mem_interior_iff_mem_nhds.1 hx
  have hid : ι ∘ invFun ι =ᶠ[𝓝 (ι x)] id := hball.mono fun w hw => invFun_eq hw
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ι) (ι x) :=
    hι.2.2.1 _ _ _ (contMDiffAt_id.congr_of_eventuallyEq hid)
  have hg := hinv.mdifferentiableAt (by simp)
  have hxe : invFun ι (ι x) = x := leftInverse_invFun hι.1 x
  have hdι := (hι.preserves (invFun ι (ι x))).bijective_mfderiv
  have hcomp := mfderiv_comp (ι x) (hι.2.1.mdifferentiable (by simp) _) hg
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  have hsurj : Surjective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (invFun ι) (ι x)) := fun w => by
    refine ⟨mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (invFun ι (ι x)) w, hdι.1 ?_⟩
    exact DFunLike.congr_fun hcomp.symm _
  have hi := hg.isInteriorPoint_of_surjective_mfderiv hsurj
    (BoundarylessManifold.isInteriorPoint)
  rw [hxe] at hi
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hi

/-- An isomorphism of a planar bordism, read in the plane and continued by the identity, is a
smooth map which fixes everything outside a compact subset of the interior of the image. -/
theorem exists_planeExtension (hι : W.IsPlanarEmbedding ι) (p : CollarDiffeo W W) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ (∀ x, F (ι x) = ι (p x)) ∧ (∀ z ∉ range ι, F z = z) ∧
      ∃ C, IsCompact C ∧ C ⊆ interior (range ι) ∧ ∀ z ∉ C, F z = z := by
  classical
  by_cases hne : Nonempty W.carrier
  swap
  · exact ⟨id, contDiff_id, fun x => (hne ⟨x⟩).elim, fun _ _ => rfl, ∅, isCompact_empty,
      empty_subset _, fun _ _ => rfl⟩
  let F : ℂ → ℂ := fun z => if z ∈ range ι then ι (p (invFun ι z)) else z
  have hF : ∀ x, F (ι x) = ι (p x) := fun x => by
    simp only [F, if_pos (mem_range_self x), leftInverse_invFun hι.1 x]
  have hF' : ∀ z ∉ range ι, F z = z := fun z hz => by simp only [F, if_neg hz]
  obtain ⟨ε₁, hε₁, h₁⟩ := p.inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := p.outCollar
  have hopen : ∀ {B : ClosedOrientedManifold 1} (ε : ℝ),
      IsOpen {q : EuclideanHalfSpace 1 × B.carrier | q.1.1 0 < ε} := fun {B} ε =>
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  set O : Set W.carrier :=
    W.inCollar '' {q | q.1.1 0 < ε₁} ∪ W.outCollar '' {q | q.1.1 0 < ε₂} with hO
  have hOopen : IsOpen O :=
    (W.isLocalDiffeomorph_inCollar.isOpenMap _ (hopen ε₁)).union
      (W.isLocalDiffeomorph_outCollar.isOpenMap _ (hopen ε₂))
  have hOfix : ∀ x ∈ O, p x = x := by
    rintro x (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact h₁ q hq
    · exact h₂ q hq
  have hCint : ι '' Oᶜ ⊆ interior (range ι) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_interior_range_of_notMem_boundary hι fun hb => hx ?_
    rw [W.boundary_eq] at hb
    rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨q, (hq.trans_lt hε₁ : q.1.1 0 < ε₁), rfl⟩
    · exact Or.inr ⟨q, (hq.trans_lt hε₂ : q.1.1 0 < ε₂), rfl⟩
  have hC : IsCompact (ι '' Oᶜ) := hOopen.isClosed_compl.isCompact.image hι.continuous
  have hfix : ∀ z ∉ ι '' Oᶜ, F z = z := fun z hz => by
    by_cases hm : z ∈ range ι
    · obtain ⟨x, rfl⟩ := hm
      rw [hF, hOfix x (by_contra fun h => hz ⟨x, h, rfl⟩)]
    · exact hF' z hm
  refine ⟨F, contDiff_iff_contDiffAt.2 fun z => ?_, hF, hF', _, hC, hCint, hfix⟩
  by_cases hz : z ∈ ι '' Oᶜ
  · have hball : ∀ᶠ w in 𝓝 z, w ∈ range ι := mem_interior_iff_mem_nhds.1 (hCint hz)
    have hinv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ι) z :=
      hι.2.2.1 _ _ z ((contMDiffAt_id).congr_of_eventuallyEq
        (hball.mono fun w hw => invFun_eq hw))
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => ι (p (invFun ι w))) z :=
      (hι.2.1 _).comp z ((p.toDiffeomorph.contMDiff _).comp z hinv)
    exact (contMDiffAt_iff_contDiffAt.1 hcomp).congr_of_eventuallyEq
      (hball.mono fun w hw => by simp only [F, if_pos hw])
  · exact contDiffAt_id.congr_of_eventuallyEq
      (mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds hz) hfix)

/-- An isomorphism of a planar bordism which is the end of an isotopy inside the interior of the
image has the class of the cylinder. -/
theorem ofDiffeo_eq_id_of_isotopicToIdIn (hι : W.IsPlanarEmbedding ι) {p : CollarDiffeo W W}
    {F : ℂ → ℂ} (hF : ∀ x, F (ι x) = ι (p x))
    (h : IsotopicToIdIn (interior (range ι)) F) : Class.ofDiffeo p = Class.id W := by
  obtain ⟨K, K', hK, hK', hinv, h0, h1, C, hC, hCU, hfix⟩ := h
  -- the support avoids the boundary, hence thin collars
  have key : ∀ {B : ClosedOrientedManifold 1} (c : EuclideanHalfSpace 1 × B.carrier → W.carrier),
      Continuous c → (∀ y, c (halfLineMk 0, y) ∈ (𝓡∂ 2).boundary W.carrier) →
      ∃ ε > 0, ∀ t y, halfLineCoord t < ε → ι (c (t, y)) ∉ C := by
    intro B c hc hbd
    have hnot : ∀ y, ι (c (halfLineMk 0, y)) ∉ C := fun y hy =>
      notMem_boundary_of_mem_interior_range hι (hCU hy) (hbd y)
    have hop : IsOpen {q : ℝ × B.carrier | ι (c (halfLineMk q.1, q.2)) ∉ C} :=
      hC.isClosed.isOpen_compl.preimage (hι.continuous.comp (hc.comp
        ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)))
    obtain ⟨u, v, hu, -, hu0, huv, hsub⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hop fun q hq => by
        obtain ⟨t, y⟩ := q
        obtain rfl : t = 0 := hq.1
        exact hnot y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
    refine ⟨ε, hε, fun t y ht => ?_⟩
    have h2 := hsub (show (halfLineCoord t, y) ∈ u ×ˢ v from
      ⟨hball (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (halfLineCoord_nonneg t)]),
        huv trivial⟩)
    simpa using h2
  obtain ⟨ε₁, hε₁, hin⟩ := key W.inCollar W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    fun y => W.boundary_eq ▸ Or.inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  obtain ⟨ε₂, hε₂, hout⟩ := key W.outCollar W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    fun y => W.boundary_eq ▸ Or.inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  rw [← Class.ofDiffeo_refl]
  exact hι.ofDiffeo_eq_of_isotopy (p := CollarDiffeo.refl W) (q := p) hK hK' hinv
    (fun x => (h0 _).symm) (fun x => ((h1 _).trans (hF x)).symm)
    (fun s z hz => hfix s z fun hzC => hz (interior_subset (hCU hzC))) (lt_min hε₁ hε₂)
    (fun s t x ht => hfix s _ (hin t x (ht.trans_le (min_le_left _ _))))
    (fun s t x ht => hfix s _ (hout t x (ht.trans_le (min_le_right _ _))))

end Extension

variable {M : ClosedOrientedManifold 1} {W : BordismB M circle} {ι : W.carrier → ℂ}
  {cen : M.carrier → ℂ} {dir : M.carrier → Circle} {r : ℝ}

/-- The interior of the image of an axial model is an axial region. -/
theorem isAxialRegion_interior_range (h : IsAxialModel W ι cen dir r) :
    IsAxialRegion (interior (range ι)) where
  isOpen := isOpen_interior
  subset_ball := by
    rw [h.range_eq, ← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_mono sdiff_subset
  ring := by
    obtain ⟨ε, hε, hout⟩ := h.outCollar_eq
    refine ⟨kappa (-ε), by
      rw [← kappa_zero]; exact kappa_strictMono (by linarith), fun z hz hz' => ?_⟩
    have hopen : IsOpen {z : ℂ | kappa (-ε) < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    refine (interior_maximal ?_ hopen) ⟨hz, hz'⟩
    rintro w ⟨hw, hw'⟩
    have hn : 0 < ‖w‖ := (kappa_pos _).trans hw
    obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc (show -ε ≤ (0 : ℝ) by linarith)
      (contDiff_kappa (n := 0)).continuous.continuousOn ⟨hw.le, kappa_zero.symm ▸ hw'.le⟩
    have hs' : -ε < s := lt_of_le_of_ne hs.1 fun e => by
      rw [← e] at hsw
      exact hw.ne hsw
    let u : Circle := ⟨w / (‖w‖ : ℂ), by
      change w / (‖w‖ : ℂ) ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hn.ne']⟩
    refine ⟨W.outCollar (halfLineMk (-s), u), ?_⟩
    have hc : halfLineCoord (halfLineMk (-s)) = -s :=
      halfLineCoord_mk_of_nonneg (by linarith [hs.2])
    rw [hout _ _ (by
      rw [show (halfLineMk (-s)).1 0 = halfLineCoord (halfLineMk (-s)) from rfl, hc]
      linarith), hc, neg_neg]
    simp only [polar, hsw, one_mul, zero_add, u]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')
  conj_mem := by
    intro z hz
    obtain ⟨τ, hτ⟩ := h.exists_reflection
    have hsub : Complex.conjCLE.toHomeomorph '' range ι ⊆ range ι := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨τ x, hτ x⟩
    refine interior_mono hsub ?_
    rw [← Homeomorph.image_interior]
    exact ⟨z, hz, rfl⟩
  upward := by
    intro z hz w hz0 hre him hw
    have hzball : ‖z‖ ≤ 1 := by
      have h1 := interior_subset hz
      rw [h.range_eq] at h1
      simpa using h1.1
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have hmem : ∀ d : ℂ, ‖d‖ < e → ‖w + d‖ < 1 → 0 ≤ (z + d).im → w + d ∈ range ι := by
      intro d hd hwd hzd
      have h1 := interior_subset (hball (show z + d ∈ ball z e by simpa [dist_eq_norm] using hd))
      rw [h.range_eq] at h1 ⊢
      refine ⟨by simpa using hwd.le, fun hm => h1.2 ?_⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨y, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      refine lt_of_le_of_lt ?_ hy
      have hcy : (cen y).im = 0 := Complex.conj_eq_iff_im.1 (h.conj_cen y)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, hcy, sub_zero,
        hre] at hzd ⊢
      nlinarith
    rcases him.eq_or_lt with he0 | hlt
    · rwa [show w = z from Complex.ext hre he0.symm]
    -- strictly above: a small ball about `w` moves to points above the axis or above `z`
    refine mem_interior.2 ⟨ball w (min (min e (1 - ‖w‖)) (w.im - z.im)), fun u hu => ?_,
      isOpen_ball, mem_ball_self (lt_min (lt_min he (by linarith)) (by linarith))⟩
    rw [mem_ball, dist_eq_norm] at hu
    have hu' := lt_min_iff.1 hu
    have hu1 := lt_min_iff.1 hu'.1
    by_cases hzd : 0 ≤ (z + (u - w)).im
    · have h1 := hmem (u - w) hu1.1 (by
        rw [add_sub_cancel]
        linarith [norm_le_norm_add_norm_sub' u w]) hzd
      rwa [add_sub_cancel] at h1
    · -- compare with the point of the axis below `z + (u - w)`
      have h1 : ((z + (u - w)).re : ℂ) ∈ range ι := by
        have hd : ‖((u - w).re : ℂ) - (z.im : ℂ) * Complex.I‖ < e := by
          refine lt_of_le_of_lt ?_ hu1.1
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_im, not_le] at hzd
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, add_zero, zero_sub, Complex.sub_im] at hzd ⊢
          nlinarith
        have h2 := interior_subset (hball (show z + (((u - w).re : ℂ) - (z.im : ℂ) * Complex.I) ∈
          ball z e by simpa [dist_eq_norm] using hd))
        convert h2 using 1
        apply Complex.ext <;> simp
      have hu_im : 0 ≤ u.im := by
        have := (Complex.abs_im_le_norm (u - w)).trans_lt hu'.2
        rw [Complex.sub_im] at this
        linarith [(abs_lt.1 this).1]
      rw [h.range_eq] at h1 ⊢
      refine ⟨by
        simp only [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_le_norm_add_norm_sub' u w, hu1.2], fun hm => h1.2 ?_⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨y, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      refine lt_of_le_of_lt ?_ hy
      have hcy : (cen y).im = 0 := Complex.conj_eq_iff_im.1 (h.conj_cen y)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, hcy, sub_zero, hre,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith

/-- **Rigidity of axial models.** An isomorphism of a bordism with an axial model which carries
the points on the real axis to points on the real axis has the class of the cylinder. -/
theorem ofDiffeo_eq_id_of_real (h : IsAxialModel W ι cen dir r) (p : CollarDiffeo W W)
    (hp : ∀ x, (ι x).im = 0 → (ι (p x)).im = 0) : Class.ofDiffeo p = Class.id W := by
  obtain ⟨F, hFs, hF, hFout, C, hC, hCU, hfix⟩ := exists_planeExtension h.isPlanarEmbedding p
  obtain ⟨F', hF's, hF', hF'out, -⟩ := exists_planeExtension h.isPlanarEmbedding p.symm
  have hl : LeftInverse F' F := fun z => by
    by_cases hz : z ∈ range ι
    · obtain ⟨x, rfl⟩ := hz
      rw [hF, hF', p.symm_apply_apply]
    · rw [hFout z hz, hF'out z hz]
  have hr : LeftInverse F F' := fun z => by
    by_cases hz : z ∈ range ι
    · obtain ⟨x, rfl⟩ := hz
      rw [hF', hF, p.apply_symm_apply]
    · rw [hF'out z hz, hFout z hz]
  refine ofDiffeo_eq_id_of_isotopicToIdIn h.isPlanarEmbedding hF
    ((isAxialRegion_interior_range h).isotopicToIdIn hC hCU hFs hF's hl hr hfix fun x => ?_)
  by_cases hx : (x : ℂ) ∈ range ι
  · obtain ⟨q, hq⟩ := hx
    rw [← hq, hF]
    exact hp q (by rw [hq, Complex.ofReal_im])
  · rw [hFout _ hx, Complex.ofReal_im]

/-- An isomorphism of a bordism with an axial model which commutes with the reflection has the
class of the cylinder. -/
theorem ofDiffeo_eq_id_of_reflection (h : IsAxialModel W ι cen dir r) {τ : W.carrier → W.carrier}
    (hτ : ∀ x, ι (τ x) = conj (ι x)) (p : CollarDiffeo W W) (hp : ∀ x, p (τ x) = τ (p x)) :
    Class.ofDiffeo p = Class.id W := by
  refine ofDiffeo_eq_id_of_real h p fun x hx => ?_
  have hfix : τ x = x :=
    h.isPlanarEmbedding.1 (by rw [hτ, Complex.conj_eq_iff_im.2 hx])
  have h1 := hτ (p x)
  rw [← hp, hfix] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- **Equivariant classes are unique.** Two isomorphisms from a bordism with an axial model which
carry its reflection to one map of the target have equal classes. -/
theorem ofDiffeo_eq_of_reflection (h : IsAxialModel W ι cen dir r) {τ : W.carrier → W.carrier}
    (hτ : ∀ x, ι (τ x) = conj (ι x)) {T : BordismB M circle} {τ' : T.carrier → T.carrier}
    (p q : CollarDiffeo W T) (hp : ∀ x, p (τ x) = τ' (p x)) (hq : ∀ x, q (τ x) = τ' (q x)) :
    Class.ofDiffeo q = Class.ofDiffeo p := by
  have e : q = (q.trans p.symm).trans p := CollarDiffeo.ext fun x => by simp
  rw [e, ← Class.vcomp_ofDiffeo, ofDiffeo_eq_id_of_reflection h hτ (q.trans p.symm) fun x => ?_,
    Class.id_vcomp]
  have h1 := hp (p.symm (q x))
  rw [p.apply_symm_apply] at h1
  rw [CollarDiffeo.trans_apply, CollarDiffeo.trans_apply, hq, ← h1, p.symm_apply_apply]

end BordismPresentation.Model
