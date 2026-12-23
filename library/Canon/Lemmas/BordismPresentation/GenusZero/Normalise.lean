/-
Parametrisations with one outer circle differ by homeomorphisms which translate the holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.CircleExtension
import Canon.Lemmas.BordismPresentation.GenusZero.ModelBoundary
import Canon.Lemmas.BordismPresentation.GenusZero.NodeReparam
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.ParamIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle

/-!
# Normalising the comparison of two parametrisations

Two parametrisations of an e-surface with the same outer circle differ by a bijection of the model
which permutes the boundary circles, lowest points to lowest points, and preserves orientation.
After the parameters of the boundary circles are changed, without moving a given bracketing, it
translates the hole circles and fixes the outer one, so it extends to a homeomorphism of the
model.

## Main results

* `BordismPresentation.GenusZero.exists_modelHomeo_treeConnected`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ Φ' : ℂ → S} {t : Bracketing Unit}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- Two boundary circles with a common point are one. -/
theorem eq_of_isBoundaryCircle {c d : Set S} (hc : IsBoundaryCircle I c) (hd : IsBoundaryCircle I d)
    {x : S} (hxc : x ∈ c) (hxd : x ∈ d) : c = d := by
  obtain ⟨y, -, rfl⟩ := hc
  obtain ⟨y', -, rfl⟩ := hd
  rw [connectedComponentIn_eq hxc, connectedComponentIn_eq hxd]

omit [FiniteDimensional ℝ E] in
/-- The change of parameters between two parametrisations with one outer circle: it permutes the
hole circles and takes lowest points to lowest points. -/
theorem exists_paramChange (hΦ : IsParam X k Φ) (hΦ' : IsParam X k Φ') (hk : 2 ≤ k)
    (ho : Φ' '' sphere 0 (nodeRadius k) = Φ '' sphere 0 (nodeRadius k)) :
    ∃ (h h' : ℂ → ℂ) (π : Equiv.Perm (Fin k)),
      ContinuousOn h (modelDisc k) ∧ ContinuousOn h' (modelDisc k) ∧
      MapsTo h (modelDisc k) (modelDisc k) ∧ MapsTo h' (modelDisc k) (modelDisc k) ∧
      LeftInvOn h' h (modelDisc k) ∧ RightInvOn h' h (modelDisc k) ∧
      (∀ z ∈ modelDisc k, Φ (h z) = Φ' z) ∧
      h '' sphere 0 (nodeRadius k) = sphere 0 (nodeRadius k) ∧
      (∀ i : Fin k,
        h '' sphere (holeCentre k i) (1 / 2) = sphere (holeCentre k (π i)) (1 / 2)) ∧
      h (circlePoint 0 (nodeRadius k) 0) = circlePoint 0 (nodeRadius k) 0 ∧
      ∀ i : Fin k,
        h (circlePoint (holeCentre k i) (1 / 2) 0) =
          circlePoint (holeCentre k (π i)) (1 / 2) 0 := by
  classical
  obtain ⟨e, he⟩ := hΦ.exists_homeomorph
  obtain ⟨e', he'⟩ := hΦ'.exists_homeomorph
  set u := e'.trans e.symm with hu
  let h : ℂ → ℂ := fun z => if hz : z ∈ modelDisc k then (u ⟨z, hz⟩ : ℂ) else z
  let h' : ℂ → ℂ := fun z => if hz : z ∈ modelDisc k then (u.symm ⟨z, hz⟩ : ℂ) else z
  have hh : ∀ (z : ℂ) (hz : z ∈ modelDisc k), h z = u ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hh' : ∀ (z : ℂ) (hz : z ∈ modelDisc k), h' z = u.symm ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hm : MapsTo h (modelDisc k) (modelDisc k) := fun z hz => hh z hz ▸ (u ⟨z, hz⟩).2
  have hm' : MapsTo h' (modelDisc k) (modelDisc k) := fun z hz => hh' z hz ▸ (u.symm ⟨z, hz⟩).2
  have hl : LeftInvOn h' h (modelDisc k) := fun z hz => by
    rw [hh' _ (hm hz), show (⟨h z, hm hz⟩ : modelDisc k) = u ⟨z, hz⟩ from Subtype.ext (hh z hz),
      u.symm_apply_apply]
  have hr : RightInvOn h' h (modelDisc k) := fun z hz => by
    rw [hh _ (hm' hz),
      show (⟨h' z, hm' hz⟩ : modelDisc k) = u.symm ⟨z, hz⟩ from Subtype.ext (hh' z hz),
      u.apply_symm_apply]
  have hΦh : ∀ z ∈ modelDisc k, Φ (h z) = Φ' z := fun z hz => by
    rw [hh z hz, ← he, hu, Homeomorph.trans_apply, e.apply_symm_apply, he']
  have hinj : InjOn h (modelDisc k) := hl.injOn
  have himg : ∀ {C : Set ℂ}, C ⊆ modelDisc k → Φ '' (h '' C) = Φ' '' C := fun {C} hC => by
    rw [image_image]
    exact image_congr fun z hz => hΦh z (hC hz)
  have hcirc : ∀ {C}, C ∈ modelCircles k → C ⊆ modelDisc k := fun hC =>
    circle_subset_modelDisc hk hC
  have hO : sphere (0 : ℂ) (nodeRadius k) ∈ modelCircles k := mem_modelCircles.2 (Or.inl rfl)
  -- the outer circle
  have hout : h '' sphere 0 (nodeRadius k) = sphere 0 (nodeRadius k) :=
    (hΦ.injOn.image_eq_image_iff ((image_mono (hcirc hO)).trans hm.image_subset) (hcirc hO)).1
      ((himg (hcirc hO)).trans ho)
  -- the hole circles
  have hhole : ∀ i : Fin k, ∃ j : Fin k,
      h '' sphere (holeCentre k i) (1 / 2) = sphere (holeCentre k j) (1 / 2) := by
    intro i
    have hi := holeCircle_mem_modelCircles (k := k) i.2
    have hb := hΦ'.isBoundaryCircle hk hi
    have hx : Φ' (circlePoint (holeCentre k i) (1 / 2) 0) ∈ Φ' '' sphere (holeCentre k i) (1 / 2) :=
      mem_image_of_mem _ ((range_circlePoint _ (by norm_num)).subset (mem_range_self _))
    obtain ⟨y, hy, hyx⟩ := hb
    have hxb : Φ' (circlePoint (holeCentre k i) (1 / 2) 0) ∈ I.boundary S :=
      connectedComponentIn_subset _ _ (hyx.subset hx)
    rw [hΦ.boundary_eq, image_sUnion] at hxb
    obtain ⟨_, ⟨D, hD, rfl⟩, hxD⟩ := hxb
    have heq : h '' sphere (holeCentre k i) (1 / 2) = D :=
      (hΦ.injOn.image_eq_image_iff ((image_mono (hcirc hi)).trans hm.image_subset) (hcirc hD)).1
        ((himg (hcirc hi)).trans
          (eq_of_isBoundaryCircle ⟨y, hy, hyx⟩ (hΦ.isBoundaryCircle hk hD) hx hxD))
    rcases mem_modelCircles.1 hD with rfl | ⟨j, hj, rfl⟩
    · exfalso
      have := (hinj.image_eq_image_iff (hcirc hi) (hcirc hO)).1 (heq.trans hout.symm)
      have hmem : circlePoint (holeCentre k i) (1 / 2) 0 ∈ sphere (0 : ℂ) (nodeRadius k) :=
        this.subset ((range_circlePoint _ (by norm_num)).subset (mem_range_self _))
      exact (norm_lt_nodeRadius_of_mem_hole i.2 hk
        (norm_circlePoint_sub _ (by norm_num) _).le).ne (mem_sphere_zero_iff_norm.1 hmem)
    · exact ⟨⟨j, hj⟩, heq⟩
  choose f hf using hhole
  have hfinj : Function.Injective f := fun i j hij => by
    by_contra hne
    have := (hinj.image_eq_image_iff (hcirc (holeCircle_mem_modelCircles i.2))
      (hcirc (holeCircle_mem_modelCircles j.2))).1 ((hf i).trans (hij ▸ (hf j).symm))
    have hmem : circlePoint (holeCentre k i) (1 / 2) 0 ∈ sphere (holeCentre k j) (1 / 2) :=
      this.subset ((range_circlePoint _ (by norm_num)).subset (mem_range_self _))
    have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i)
      (circlePoint (holeCentre k i) (1 / 2) 0) (holeCentre k j)
    rw [norm_sub_rev (holeCentre k i) (circlePoint (holeCentre k i) (1 / 2) 0),
      norm_circlePoint_sub _ (by norm_num),
      mem_sphere_iff_norm.1 hmem] at h1
    linarith [two_le_norm_holeCentre_sub (k := k) (Fin.val_ne_of_ne hne)]
  -- lowest points
  have hlow : ∀ {c c' : ℂ} {r : ℝ}, 0 ≤ r → sphere c r ∈ modelCircles k →
      sphere c' r ∈ modelCircles k → circlePoint c r 0 ∈ modelVertices k →
      circlePoint c' r 0 ∈ modelVertices k → h '' sphere c r = sphere c' r →
      h (circlePoint c r 0) = circlePoint c' r 0 := by
    intro c c' r hr0 hC hC' hv hv' hhC
    have hz : circlePoint c r 0 ∈ sphere c r :=
      (range_circlePoint c hr0).subset (mem_range_self _)
    have hz' : circlePoint c' r 0 ∈ sphere c' r :=
      (range_circlePoint c' hr0).subset (mem_range_self _)
    have hhz : h (circlePoint c r 0) ∈ sphere c' r := hhC.subset (mem_image_of_mem h hz)
    obtain ⟨y, hy, hyd⟩ := hΦ.isBoundaryCircle hk hC'
    refine hΦ.injOn (hm (hcirc hC hz)) (hcirc hC' hz') ?_
    refine (X.existsUnique_markedPoint y hy).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [hΦh _ (hcirc hC hz)]
      exact hΦ'.mapsTo_vertices hv
    · exact hyd.subset (mem_image_of_mem _ hhz)
    · exact hΦ.mapsTo_vertices hv'
    · exact hyd.subset (mem_image_of_mem _ hz')
  have hvi : ∀ i : Fin k, circlePoint (holeCentre k i) (1 / 2) 0 ∈ modelVertices k := fun i => by
    refine Or.inr ⟨holeCentre k i, mem_holeCentres.2 ⟨i, i.2, rfl⟩, ?_⟩
    rw [circlePoint_zero]
    push_cast
    ring
  have hvo : circlePoint 0 (nodeRadius k) 0 ∈ modelVertices k := by
    refine Or.inl ?_
    rw [circlePoint_zero]
    ring
  refine ⟨h, h', Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj), ?_, ?_, hm, hm', hl,
    hr, hΦh, hout, hf, hlow (nodeRadius_pos (by omega)).le hO hO hvo hvo hout,
    fun i => hlow (by norm_num) (holeCircle_mem_modelCircles i.2)
      (holeCircle_mem_modelCircles (f i).2) (hvi i) (hvi (f i)) (hf i)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp u.continuous).congr fun z => (hh z z.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp u.symm.continuous).congr fun z => (hh' z z.2).symm

/-- **Normalisation.**  Two parametrisations with one outer circle differ, up to a change which
keeps the marking of a given bracketing, by a homeomorphism which translates the holes. -/
theorem exists_modelHomeo_treeConnected (hΦ : IsParam X k Φ) (hΦ' : IsParam X k Φ') (hk : 2 ≤ k)
    (ho : Φ' '' sphere 0 (nodeRadius k) = Φ '' sphere 0 (nodeRadius k)) (ht : size t = k) :
    ∃ g, IsModelHomeo k g ∧ ∀ M, IsTreeMarking X (Φ ∘ g) t M ↔ IsTreeMarking X Φ' t M := by
  obtain ⟨h, h', π, hc, hc', hm, hm', hl, hr, hΦh, hout, hhole, hv₀, hv⟩ :=
    exists_paramChange hΦ hΦ' hk ho
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hcirc : ∀ {C}, C ∈ modelCircles k → C ⊆ modelDisc k := fun hC =>
    circle_subset_modelDisc hk hC
  -- an extension preserves orientation
  obtain ⟨G₀, hG₀, -, -⟩ := exists_modelExtension hk π hc hc' hm hm' hl hr hout hhole
  have hor : ∀ z, IsOrientationPreservingAt G₀ z := by
    set p : ℂ := ((3 / 4 : ℝ) : ℂ) * Complex.I with hp
    have hpn : ‖p‖ = 3 / 4 := by
      rw [hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      norm_num
    have hpr : p ∈ modelRegion k := by
      refine mem_modelRegion.2 ⟨?_, fun i _ => ?_⟩
      · have := sub_le_nodeRadius hk
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      · have h1 := Complex.abs_im_le_norm (p - holeCentre k i)
        rw [Complex.sub_im, holeCentre, Complex.ofReal_im, sub_zero, hp] at h1
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero] at h1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h1
        rw [holeCentre]
        linarith
    have hpd := modelRegion_subset_modelDisc hpr
    have hqr : G₀ p ∈ modelRegion k := by
      rw [hG₀ p hpd]
      by_contra hq
      have hb := (hΦ.apply_mem_boundary_iff hk (hm hpd)).2 hq
      rw [hΦh p hpd] at hb
      exact (hΦ'.apply_mem_boundary_iff hk hpd).1 hb hpr
    have hev : Φ' =ᶠ[𝓝 p] Φ ∘ G₀ := by
      filter_upwards [isOpen_modelRegion.mem_nhds hpr] with w hw
      rw [Function.comp_apply, hG₀ w (modelRegion_subset_modelDisc hw),
        hΦh w (modelRegion_subset_modelDisc hw)]
    have h1 : IsOrientationPreservingAt G₀ p :=
      (preservesOrientationAt_comp_iff (hΦ.preserves _ hqr) isOpen_univ
        G₀.continuous.continuousOn G₀.injective.injOn (mem_univ p)).1
        ((hΦ'.preserves p hpr).congr hev)
    exact fun z => LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ G₀.continuous.continuousOn
      G₀.injective.injOn isPreconnected_univ Subset.rfl (mem_univ p) (mem_univ z) h1
  -- the lifts on the circles
  have hlift : ∀ {c c' : ℂ} {r : ℝ}, 0 < r → sphere c r ∈ modelCircles k →
      h '' sphere c r = sphere c' r → h (circlePoint c r 0) = circlePoint c' r 0 →
      ∃ L : CircleLift, ∀ a, h (circlePoint c r (L.toFun a)) = circlePoint c' r a := by
    intro c c' r hr0 hC hhC hv0
    have hsub := hcirc hC
    have him : G₀ '' sphere c r = sphere c' r :=
      (image_congr fun z hz => hG₀ z (hsub hz)).trans hhC
    have hmem : ∀ a, circlePoint c r a ∈ sphere c r := fun a =>
      (range_circlePoint c hr0.le).subset (mem_range_self _)
    obtain ⟨L, hL⟩ := exists_circleLift_of_homeomorph G₀.symm
      (isOrientationPreservingAt_symm hor) (a := c') (b := c) hr0 hr0
      (by rw [← him, ← image_comp]; simp)
      (by rw [G₀.symm_apply_eq, hG₀ _ (hsub (hmem 0)), hv0])
    exact ⟨L, fun a => by rw [← hG₀ _ (hsub (hmem _)), ← hL a, G₀.apply_symm_apply]⟩
  obtain ⟨L₀, hL₀⟩ := hlift hR (mem_modelCircles.2 (Or.inl rfl)) hout hv₀
  choose L hL using fun i : Fin k =>
    hlift one_half_pos (holeCircle_mem_modelCircles i.2) (hhole i) (hv i)
  obtain ⟨r, hrd, hrC, hrS, hr₀, hri⟩ := exists_nodeReparam ht hk L₀ L
  have hrd' : ∀ z ∈ modelDisc k, r.symm z ∈ modelDisc k := fun z hz => by
    rwa [← hrd, r.apply_symm_apply]
  -- on the circles the corrected change is a translation
  have htr₀ : ∀ a, h (r (circlePoint 0 (nodeRadius k) a)) = circlePoint 0 (nodeRadius k) a :=
    fun a => by rw [hr₀, hL₀]
  have htr : ∀ (i : Fin k) a, h (r (circlePoint (holeCentre k i) (1 / 2) a)) =
      circlePoint (holeCentre k (π i)) (1 / 2) a := fun i a => by rw [hri, hL]
  have hsph : ∀ {c c' : ℂ} {s : ℝ}, 0 ≤ s →
      (∀ a, h (r (circlePoint c s a)) = circlePoint c' s a) →
      (h ∘ r) '' sphere c s = sphere c' s := fun {c c' s} hs he => by
    rw [← range_circlePoint c hs, ← range_circlePoint c' hs, ← range_comp]
    exact congrArg range (funext he)
  obtain ⟨g, hg, hgo, hgi⟩ := exists_modelExtension (h := h ∘ r) (h' := r.symm ∘ h') hk π
    (hc.comp r.continuous.continuousOn fun z hz => (hrd z).2 hz)
    (r.symm.continuous.comp_continuousOn hc')
    (fun z hz => hm ((hrd z).2 hz)) (fun z hz => hrd' _ (hm' hz))
    (fun z hz => by simp [hl ((hrd z).2 hz)]) (fun z hz => by simp [hr hz])
    (hsph hR.le htr₀) (fun i => hsph (by norm_num) (htr i))
  refine ⟨g, ⟨hgo fun z hz => ?_, π, fun i => hgi i fun z hz => ?_⟩, fun M => ?_⟩
  · obtain ⟨a, rfl⟩ := (range_circlePoint (0 : ℂ) hR.le).symm.subset
      (mem_sphere_zero_iff_norm.2 hz)
    exact htr₀ a
  · obtain ⟨a, rfl⟩ := (range_circlePoint (holeCentre k i) one_half_pos.le).symm.subset
      (mem_sphere_iff_norm.2 hz)
    refine (htr i a).trans ?_
    simp only [circlePoint]
    ring
  -- the markings agree
  have hfix : ∀ A : Set ℂ, A ⊆ modelDisc k → (∀ z ∈ A, r z = z) → (Φ ∘ g) '' A = Φ' '' A :=
    fun A hA hAf => image_congr fun z hz => by
      rw [Function.comp_apply, hg z (hA hz), Function.comp_apply, hAf z hz, hΦh z (hA hz)]
  have hCd : ∀ C ∈ treeCircles t, C ⊆ modelDisc k := fun C hC =>
    (ht ▸ treeCircle_subset hC).trans modelRegion_subset_modelDisc
  have hcurves : (fun C => (Φ ∘ g) '' C) '' treeCircles t = (fun C => Φ' '' C) '' treeCircles t :=
    image_congr fun C hC => hfix C (hCd C hC) (hrC C hC)
  have hpoints : (Φ ∘ g) '' treePoints t = Φ' '' treePoints t :=
    hfix _ (treePoints_subset.trans (sUnion_subset hCd)) fun z hz => by
      obtain ⟨C, hC, hzC⟩ := treePoints_subset hz
      exact hrC C hC z hzC
  have hseams : (fun A => (Φ ∘ g) '' A) '' treeSeams t = (fun A => Φ' '' A) '' treeSeams t :=
    image_congr fun A hA => hfix A (ht ▸ treeSeam_subset hA) (hrS A hA)
  exact ⟨fun h => ⟨hcurves ▸ h.curves_eq, hpoints ▸ h.points_eq, hseams ▸ h.seams_eq⟩,
    fun h => ⟨hcurves ▸ h.curves_eq, hpoints ▸ h.points_eq, hseams ▸ h.seams_eq⟩⟩

end BordismPresentation.GenusZero
