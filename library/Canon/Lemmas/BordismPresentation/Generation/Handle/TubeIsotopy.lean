/-
Tubes with one middle circle are isotopic.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.EndIsotopy
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tubes with one middle circle

Two open embeddings of `Circle × ℝ` in a Hausdorff space which send the circle of level `0` onto
one set carry the band of the levels in `[-1, 1]` onto sets which are isotopic with compact
support.  In the plane the two boundary curves of the band are moved onto round circles one side
at a time, and a band between round circles is the round annulus.

## Main results

* `BordismPresentation.Handle.isotopicWithCompactSupport_band`: a band about the level `0` of the
  cylinder is isotopic to the standard one.
* `BordismPresentation.Handle.isotopicWithCompactSupport_tube`: tubes with one middle circle.
-/

open Set Metric Function unitInterval Topology
open Jordan

noncomputable section

namespace BordismPresentation.Handle

/-! ### Regions of round annuli -/

/-- The points with norm in a connected set of positive numbers form a connected set. -/
theorem isPreconnected_norm_preimage {S : Set ℝ} (hS : IsPreconnected S) (h0 : S ⊆ Ioi 0) :
    IsPreconnected ((fun z : ℂ => ‖z‖) ⁻¹' S) := by
  have h : (fun z : ℂ => ‖z‖) ⁻¹' S =
      (fun p : Circle × ℝ => p.2 • (p.1 : ℂ)) '' (univ ×ˢ S) := by
    ext z
    constructor
    · intro hz
      have hz0 : (0 : ℝ) < ‖z‖ := h0 hz
      refine ⟨(⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 ?_⟩, ‖z‖), ⟨mem_univ _, hz⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
      · exact smul_inv_smul₀ hz0.ne' z
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      show ‖p.2 • (p.1 : ℂ)‖ ∈ S
      rwa [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (le_of_lt (h0 hp))]
  rw [h]
  have : PreconnectedSpace Circle := inferInstance
  exact (isPreconnected_univ.prod hS).image _ (by fun_prop)

/-- A round circle is the image of the circle. -/
theorem range_smul_circle {r : ℝ} (hr : 0 < r) :
    range (fun ζ : Circle => r • (ζ : ℂ)) = sphere (0 : ℂ) r := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨ζ, rfl⟩
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  · intro hz
    refine ⟨⟨r⁻¹ • z, mem_sphere_zero_iff_norm.2 ?_⟩, smul_inv_smul₀ hr.ne' z⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hz, inv_mul_cancel₀ hr.ne']

/-- The point `z` of the unit circle is a limit of points of norm in an interval ending at one. -/
theorem mem_closure_norm_preimage {z : ℂ} (hz : ‖z‖ = 1) {S : Set ℝ} (hS : 1 ∈ closure S)
    (h0 : S ⊆ Ici 0) : z ∈ closure ((fun z : ℂ => ‖z‖) ⁻¹' S) := by
  have h : MapsTo (fun t : ℝ => t • z) S ((fun z : ℂ => ‖z‖) ⁻¹' S) := fun t ht => by
    show ‖t • z‖ ∈ S
    rwa [norm_smul, hz, mul_one, Real.norm_of_nonneg (h0 ht)]
  simpa using h.closure (continuous_id.smul continuous_const) hS

variable {h : ℂ → ℂ}

/-- A continuous injective map of the punctured plane is open. -/
theorem isOpen_image_norm_preimage (hc : ContinuousOn h {0}ᶜ) (hi : InjOn h {0}ᶜ) {S : Set ℝ}
    (hS : IsOpen S) (h0 : S ⊆ Ioi 0) : IsOpen (h '' ((fun z : ℂ => ‖z‖) ⁻¹' S)) := by
  have hsub : (fun z : ℂ => ‖z‖) ⁻¹' S ⊆ ({0} : Set ℂ)ᶜ := fun z hz e => by
    rw [mem_singleton_iff] at e
    subst e
    exact lt_irrefl (0 : ℝ) (by simpa using h0 hz)
  exact Brouwer.isOpen_image_of_injOn (hS.preimage continuous_norm) (hc.mono hsub) (hi.mono hsub)

/-- A continuous injective map of the punctured plane carries round circles onto Jordan curves. -/
theorem isJordanCurve_image_sphere (hc : ContinuousOn h {0}ᶜ) (hi : InjOn h {0}ᶜ) {r : ℝ}
    (hr : 0 < r) : IsJordanCurve (h '' sphere 0 r) := by
  have hne : ∀ ζ : Circle, r • (ζ : ℂ) ∈ ({0} : Set ℂ)ᶜ := fun ζ =>
    smul_ne_zero hr.ne' (Circle.coe_ne_zero ζ)
  refine ⟨fun ζ => h (r • (ζ : ℂ)), hc.comp_continuous (by fun_prop) hne, fun a b hab => ?_, ?_⟩
  · exact Circle.coe_injective (smul_right_injective ℂ hr.ne' (hi (hne a) (hne b) hab))
  · rw [← range_smul_circle hr, ← range_comp]
    rfl

/-- A connected set in which a curve with its inside, continued by an open set, is closed lies in
the union of the two. -/
theorem subset_union_inside {J C U K : Set ℂ} (hJ : IsJordanCurve J) (hC : IsPreconnected C)
    (hU : IsOpen U) (hne : (C ∩ U).Nonempty) (hK : IsCompact K)
    (h : C ∩ (U ∪ inside J) = C ∩ K) : C ⊆ U ∪ inside J := by
  intro x hx
  by_contra hxV
  obtain ⟨y, hy, hyV, hyK⟩ := hC (U ∪ inside J) Kᶜ (hU.union hJ.isOpen_inside)
    hK.isClosed.isOpen_compl (fun z hz => by
      by_cases hzK : z ∈ K
      · exact Or.inl (h.ge ⟨hz, hzK⟩).2
      · exact Or.inr hzK)
    (hne.mono (inter_subset_inter_right _ subset_union_left))
    ⟨x, hx, fun hxK => hxV (h.ge ⟨hx, hxK⟩).2⟩
  exact hyK (h.le ⟨hy, hyV⟩).2

/-! ### The two sides of the band -/

/-- If the outside of the unit circle goes outside, the image of a larger circle has the closed
unit disc inside. -/
theorem closedBall_subset_inside (hc : ContinuousOn h {0}ᶜ) (hi : InjOn h {0}ᶜ)
    (h1 : h '' sphere 0 1 = sphere 0 1) (hout : ∀ z, 1 < ‖z‖ → 1 < ‖h z‖) {r : ℝ} (hr : 1 < r) :
    closedBall (0 : ℂ) 1 ⊆ inside (h '' sphere 0 r) := by
  set J := h '' sphere 0 r
  have hJ : IsJordanCurve J := isJordanCurve_image_sphere hc hi (by linarith)
  have hJ1 : ∀ q ∈ J, 1 < ‖q‖ := by
    rintro _ ⟨p, hp, rfl⟩
    exact hout p (by rw [mem_sphere_zero_iff_norm.1 hp]; exact hr)
  have hdisj : Disjoint (closedBall (0 : ℂ) 1) J := disjoint_left.2 fun q hq hqJ =>
    absurd (hJ1 q hqJ) (not_lt.2 (mem_closedBall_zero_iff.1 hq))
  have hconv := (convex_closedBall (0 : ℂ) 1).isPreconnected
  rcases mem_inside_or_mem_outside (K := J)
    (disjoint_left.1 hdisj (mem_closedBall_self zero_le_one)) with h0 | h0
  · exact Jordan.subset_inside_of_isPreconnected hconv hdisj (mem_closedBall_self zero_le_one) h0
  exfalso
  have hball : closedBall (0 : ℂ) 1 ⊆ outside J :=
    Jordan.subset_outside_of_isPreconnected hconv hdisj (mem_closedBall_self zero_le_one) h0
  let near : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioo 1 r
  let far : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioi r
  let C : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioi 1
  have hsub : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z ∈ ({0} : Set ℂ)ᶜ := fun {z} hz e => by
    rw [mem_singleton_iff] at e
    rw [e, norm_zero] at hz
    linarith
  have hCsub : C ⊆ ({0} : Set ℂ)ᶜ := fun z hz => hsub hz.le
  have havoid : ∀ z ∈ C, ‖z‖ ≠ r → h z ∉ J := by
    rintro z hz hne ⟨p, hp, hpz⟩
    rw [mem_sphere_zero_iff_norm] at hp
    exact hne (hi (hsub (by linarith)) (hCsub hz) hpz ▸ hp)
  -- the near side lies outside
  have hnearC : near ⊆ C := fun z hz => hz.1
  have hone : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
  have hcl : h 1 ∈ closure (h '' near) :=
    ((hc 1 (hsub (by simp))).mono (hnearC.trans hCsub)).mem_closure_image
      (mem_closure_norm_preimage norm_one (by rw [closure_Ioo hr.ne]; exact left_mem_Icc.2 hr.le)
        fun t ht => (zero_le_one.trans ht.1.le : (0 : ℝ) ≤ t))
  obtain ⟨q₀, hq₀o, hq₀n⟩ := mem_closure_iff.1 hcl _ hJ.isOpen_outside
    (hball (mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 (h1.le ⟨1, hone, rfl⟩)).le))
  have hnear : h '' near ⊆ outside J := Jordan.subset_outside_of_isPreconnected
    ((isPreconnected_norm_preimage isPreconnected_Ioo fun t ht =>
      (one_pos.trans ht.1 : (0 : ℝ) < t)).image _ (hc.mono (hnearC.trans hCsub)))
    (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact havoid z hz.1 hz.2.ne)) hq₀n hq₀o
  -- the far side lies inside
  have hfarC : far ⊆ C := fun z hz => (hr.trans hz : (1 : ℝ) < ‖z‖)
  have hopen : IsOpen (h '' C) :=
    isOpen_image_norm_preimage hc hi isOpen_Ioi fun t ht => (one_pos.trans ht : (0 : ℝ) < t)
  obtain ⟨q, hqJ⟩ : J.Nonempty := by
    obtain ⟨γ, -, -, hγ⟩ := hJ
    exact hγ ▸ range_nonempty γ
  have hJC : J ⊆ h '' C := image_mono fun z hz => (by
    show 1 < ‖z‖
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact hr)
  obtain ⟨q₁, hq₁C, hq₁i⟩ := mem_closure_iff.1
    (frontier_subset_closure (hJ.frontier_inside.ge hqJ)) _ hopen (hJC hqJ)
  obtain ⟨p₁, hp₁, rfl⟩ := hq₁C
  have hp₁r : r < ‖p₁‖ := by
    rcases lt_trichotomy ‖p₁‖ r with hlt | he | hgt
    · exact absurd (hnear ⟨p₁, ⟨hp₁, hlt⟩, rfl⟩)
        ((disjoint_inside_outside J).notMem_of_mem_left hq₁i)
    · exact absurd ⟨p₁, mem_sphere_zero_iff_norm.2 he, rfl⟩
        ((disjoint_inside J).notMem_of_mem_left hq₁i)
    · exact hgt
  have hfar : h '' far ⊆ inside J := Jordan.subset_inside_of_isPreconnected
    ((isPreconnected_norm_preimage isPreconnected_Ioi fun t ht =>
      (one_pos.trans (hr.trans ht) : (0 : ℝ) < t)).image _ (hc.mono (hfarC.trans hCsub)))
    (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact havoid z (hfarC hz) (ne_of_gt hz)))
    ⟨p₁, hp₁r, rfl⟩ hq₁i
  -- so the outside of the unit circle is bounded
  have hins : ∀ z ∈ inside J, 1 < ‖z‖ := fun z hz => lt_of_not_ge fun hle =>
    (disjoint_inside_outside J).le_bot ⟨hz, hball (mem_closedBall_zero_iff.2 hle)⟩
  have hA : IsCompact ((fun z : ℂ => ‖z‖) ⁻¹' Icc 1 r) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
      (isBounded_closedBall.subset fun z hz => mem_closedBall_zero_iff.2 hz.2)
  have hK : IsCompact (h '' ((fun z => ‖z‖) ⁻¹' Icc 1 r) ∪ cell J) :=
    (hA.image_of_continuousOn (hc.mono fun z hz => hsub hz.1)).union hJ.isCompact_cell
  have hall : C ⊆ h '' C ∪ inside J := by
    refine subset_union_inside hJ
      (isPreconnected_norm_preimage isPreconnected_Ioi fun t ht => (one_pos.trans ht : (0 : ℝ) < t))
      hopen ⟨q, hJ1 q hqJ, hJC hqJ⟩ hK (Subset.antisymm ?_ ?_)
    · rintro _ ⟨hzC, ⟨z, hz, rfl⟩ | hin⟩
      · refine ⟨hzC, ?_⟩
        rcases le_or_gt ‖z‖ r with hzr | hzr
        · exact Or.inl ⟨z, ⟨le_of_lt hz, hzr⟩, rfl⟩
        · exact Or.inr (Or.inl (hfar ⟨z, hzr, rfl⟩))
      · exact ⟨hzC, Or.inr (Or.inl hin)⟩
    · rintro _ ⟨hzC, ⟨z, hz, rfl⟩ | hin | hin⟩
      · refine ⟨hzC, Or.inl ⟨z, lt_of_le_of_ne hz.1 fun e => ?_, rfl⟩⟩
        have h2 := mem_sphere_zero_iff_norm.1
          (h1.le ⟨z, mem_sphere_zero_iff_norm.2 e.symm, rfl⟩)
        exact absurd h2 (ne_of_gt hzC)
      · exact ⟨hzC, Or.inr hin⟩
      · exact ⟨hzC, Or.inl (hJC hin)⟩
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 1 0
  have hbig : ((R + 1 : ℝ) : ℂ) ∈ C := by
    show 1 < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hmem : ((R + 1 : ℝ) : ℂ) ∈ h '' ((fun z => ‖z‖) ⁻¹' Icc 1 r) ∪ cell J := by
    rcases hall hbig with ⟨z, hz, hzeq⟩ | hin
    · rcases le_or_gt ‖z‖ r with hzr | hzr
      · exact Or.inl ⟨z, ⟨le_of_lt hz, hzr⟩, hzeq⟩
      · exact Or.inr (Or.inl (hzeq ▸ hfar ⟨z, hzr, rfl⟩))
    · exact Or.inr (Or.inl hin)
  have := mem_closedBall_zero_iff.1 (hKR hmem)
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
  linarith

/-- If the punctured unit disc goes into itself, the image of a smaller circle has the origin
inside. -/
theorem zero_mem_inside (hc : ContinuousOn h {0}ᶜ) (hi : InjOn h {0}ᶜ)
    (h0 : ∀ z, z ≠ 0 → h z ≠ 0) (h1 : h '' sphere 0 1 = sphere 0 1)
    (hin : ∀ z, z ≠ 0 → ‖z‖ < 1 → ‖h z‖ < 1) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (0 : ℂ) ∈ inside (h '' sphere 0 s) := by
  set J := h '' sphere 0 s
  have hJ : IsJordanCurve J := isJordanCurve_image_sphere hc hi hs
  have hne : ∀ {z : ℂ}, 0 < ‖z‖ → z ∈ ({0} : Set ℂ)ᶜ := fun {z} hz =>
    norm_pos_iff.1 hz
  have hJb : J ⊆ ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hp
    exact mem_ball_zero_iff.2 (hin p (hne (by linarith)) (by linarith))
  obtain ⟨b, -, hb1, hJb'⟩ := exists_lt_subset_ball hJ.isCompact one_pos hJb
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → z ∈ outside J := fun z hz =>
    compl_closedBall_subset_outside (hJb'.trans ball_subset_closedBall) fun hz' => by
      rw [mem_closedBall_zero_iff] at hz'
      linarith
  let near : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioo s 1
  let far : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioo 0 s
  let D : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioo 0 1
  have hDsub : D ⊆ ({0} : Set ℂ)ᶜ := fun z hz => hne hz.1
  have havoid : ∀ z ∈ D, ‖z‖ ≠ s → h z ∉ J := by
    rintro z hz hns ⟨p, hp, hpz⟩
    rw [mem_sphere_zero_iff_norm] at hp
    exact hns (hi (hne (by linarith)) (hDsub hz) hpz ▸ hp)
  have hnearD : near ⊆ D := fun z hz => ⟨hs.trans hz.1, hz.2⟩
  have hone : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
  have hcl : h 1 ∈ closure (h '' near) :=
    ((hc 1 (by simp)).mono (hnearD.trans hDsub)).mem_closure_image
      (mem_closure_norm_preimage norm_one
        (by rw [closure_Ioo hs1.ne]; exact right_mem_Icc.2 hs1.le)
        fun t ht => (hs.le.trans ht.1.le : (0 : ℝ) ≤ t))
  obtain ⟨q₀, hq₀o, hq₀n⟩ := mem_closure_iff.1 hcl _ hJ.isOpen_outside
    (hout _ (mem_sphere_zero_iff_norm.1 (h1.le ⟨1, hone, rfl⟩)).ge)
  have hnear : h '' near ⊆ outside J := Jordan.subset_outside_of_isPreconnected
    ((isPreconnected_norm_preimage isPreconnected_Ioo fun t ht =>
      (hs.trans ht.1 : (0 : ℝ) < t)).image _ (hc.mono (hnearD.trans hDsub)))
    (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact havoid z (hnearD hz) (ne_of_gt hz.1)))
    hq₀n hq₀o
  have hfarD : far ⊆ D := fun z hz => ⟨hz.1, hz.2.trans hs1⟩
  have hopen : IsOpen (h '' D) := isOpen_image_norm_preimage hc hi isOpen_Ioo fun t ht => ht.1
  obtain ⟨q, hqJ⟩ : J.Nonempty := by
    obtain ⟨γ, -, -, hγ⟩ := hJ
    exact hγ ▸ range_nonempty γ
  have hJD : J ⊆ h '' D := image_mono fun z hz => (by
    show ‖z‖ ∈ Ioo (0 : ℝ) 1
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact ⟨hs, hs1⟩)
  obtain ⟨q₁, hq₁D, hq₁i⟩ := mem_closure_iff.1
    (frontier_subset_closure (hJ.frontier_inside.ge hqJ)) _ hopen (hJD hqJ)
  obtain ⟨p₁, hp₁, rfl⟩ := hq₁D
  have hp₁s : ‖p₁‖ < s := by
    rcases lt_trichotomy ‖p₁‖ s with hlt | he | hgt
    · exact hlt
    · exact absurd ⟨p₁, mem_sphere_zero_iff_norm.2 he, rfl⟩
        ((disjoint_inside J).notMem_of_mem_left hq₁i)
    · exact absurd (hnear ⟨p₁, ⟨hgt, hp₁.2⟩, rfl⟩)
        ((disjoint_inside_outside J).notMem_of_mem_left hq₁i)
  have hfar : h '' far ⊆ inside J := Jordan.subset_inside_of_isPreconnected
    ((isPreconnected_norm_preimage isPreconnected_Ioo fun t ht => ht.1).image _
      (hc.mono (hfarD.trans hDsub)))
    (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact havoid z (hfarD hz) hz.2.ne))
    ⟨p₁, ⟨hp₁.1, hp₁s⟩, rfl⟩ hq₁i
  have hA : IsCompact ((fun z : ℂ => ‖z‖) ⁻¹' Icc s 1) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
      (isBounded_closedBall.subset fun z hz => mem_closedBall_zero_iff.2 hz.2)
  have hK : IsCompact (h '' ((fun z => ‖z‖) ⁻¹' Icc s 1) ∪ cell J) :=
    (hA.image_of_continuousOn (hc.mono fun z hz => hne (hs.trans_le hz.1))).union
      hJ.isCompact_cell
  have hall : ball (0 : ℂ) 1 ⊆ h '' D ∪ inside J := by
    refine subset_union_inside hJ (convex_ball (0 : ℂ) 1).isPreconnected hopen
      ⟨q, hJb hqJ, hJD hqJ⟩ hK (Subset.antisymm ?_ ?_)
    · rintro _ ⟨hzb, ⟨z, hz, rfl⟩ | hin'⟩
      · refine ⟨hzb, ?_⟩
        rcases le_or_gt s ‖z‖ with hzs | hzs
        · exact Or.inl ⟨z, ⟨hzs, le_of_lt hz.2⟩, rfl⟩
        · exact Or.inr (Or.inl (hfar ⟨z, ⟨hz.1, hzs⟩, rfl⟩))
      · exact ⟨hzb, Or.inr (Or.inl hin')⟩
    · rintro _ ⟨hzb, ⟨z, hz, rfl⟩ | hin' | hin'⟩
      · refine ⟨hzb, Or.inl ⟨z, ⟨hs.trans_le hz.1, lt_of_le_of_ne hz.2 fun e => ?_⟩, rfl⟩⟩
        have h2 := mem_sphere_zero_iff_norm.1 (h1.le ⟨z, mem_sphere_zero_iff_norm.2 e, rfl⟩)
        exact absurd h2 (ne_of_lt (mem_ball_zero_iff.1 hzb))
      · exact ⟨hzb, Or.inr hin'⟩
      · exact ⟨hzb, Or.inl (hJD hin')⟩
  exact (hall (mem_ball_self one_pos)).resolve_left fun ⟨z, hz, e⟩ => h0 z (hne hz.1) e

/-! ### Moving the two boundary curves -/

/-- Isotopies of the plane supported in a set are run backwards. -/
theorem isotopicIn_symm {E S T : Set ℂ} (hST : IsotopicIn E S T) : IsotopicIn E T S := by
  obtain ⟨K, hK, h0, h1, A, hA, hAE, hfix⟩ := hST
  have hfix1 : ∀ z ∉ A, (K 1).symm z = z := fun z hz => (K 1).symm_apply_eq.2 (hfix 1 z hz).symm
  refine ⟨fun t => (K 1).symm.trans (K (σ t)), ?_, ?_, ?_, A, hA, hAE, fun t z hz => ?_⟩
  · exact hK.comp ((continuous_symm.comp continuous_fst).prodMk
      ((K 1).symm.continuous.comp continuous_snd))
  · ext z
    simp
  · rw [← h1]
    ext z
    simp [h0]
  · show K (σ t) ((K 1).symm z) = z
    rw [hfix1 z hz, hfix (σ t) z hz]

/-- Isotopies of the plane supported in a set are composed. -/
theorem isotopicIn_trans {E S T U : Set ℂ} (hST : IsotopicIn E S T) (hTU : IsotopicIn E T U) :
    IsotopicIn E S U := by
  obtain ⟨K, hK, h0, h1, A, hA, hAE, hfix⟩ := hST
  obtain ⟨L, hL, l0, l1, B, hB, hBE, lfix⟩ := hTU
  refine ⟨fun t => (K t).trans (L t), hL.comp (continuous_fst.prodMk hK), ?_, ?_, A ∪ B,
    hA.union hB, union_subset hAE hBE, fun t z hz => ?_⟩
  · ext z
    simp [h0, l0]
  · rw [← l1, ← h1, ← image_comp]
    rfl
  · rw [mem_union, not_or] at hz
    show L t (K t z) = z
    rw [hfix t z hz.1, lfix t z hz.2]

/-- The two boundary curves of a band go onto round circles by one isotopy of the punctured plane
which fixes the middle circle. -/
theorem exists_isotopy_boundary {J₁ J₂ : Set ℂ} (hJ₁ : IsJordanCurve J₁)
    (hJ₂ : IsJordanCurve J₂) (h1 : closedBall (0 : ℂ) 1 ⊆ inside J₁) (h2 : J₂ ⊆ ball 0 1)
    (h20 : (0 : ℂ) ∈ inside J₂) {r : ℝ} (hr : 1 < r) :
    ∃ K : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => K p.1 p.2) ∧ K 0 = Homeomorph.refl ℂ ∧
      (∃ A, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ t z, z ∉ A → K t z = z) ∧
      K 1 '' J₁ = sphere 0 r ∧ K 1 '' J₂ = sphere 0 r⁻¹ ∧ ∀ z ∈ sphere (0 : ℂ) 1, K 1 z = z := by
  have hr0 : 0 < r := one_pos.trans hr
  have hri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let E₁ : Set ℂ := (closedBall 0 1)ᶜ
  let E₂ : Set ℂ := ball 0 1 \ {0}
  have hE₁ : IsOpen E₁ := isClosed_closedBall.isOpen_compl
  have hE₂ : IsOpen E₂ := isOpen_ball.sdiff isClosed_singleton
  -- outside
  obtain ⟨δ, hδ, hδJ⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hJ₁.isOpen_inside h1
  rw [cthickening_closedBall hδ.le zero_le_one] at hδJ
  obtain ⟨s, hs1, hsr, hsJ⟩ : ∃ s : ℝ, 1 < s ∧ s < r ∧ closedBall (0 : ℂ) s ⊆ inside J₁ :=
    ⟨min (1 + δ) ((1 + r) / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith),
      (closedBall_subset_closedBall (by linarith [min_le_left (1 + δ) ((1 + r) / 2)])).trans hδJ⟩
  have hsub : ∀ A : Set ℂ, A \ inside (sphere (0 : ℂ) s) ⊆ E₁ := fun A z hz hz' => hz.2 (by
    rw [inside_sphere (one_pos.trans hs1)]
    exact closedBall_subset_ball hs1 hz')
  obtain ⟨K, hK, hK0, hK1, A, hA, hAE, hKfix⟩ : IsotopicIn E₁ J₁ (sphere 0 r) :=
    isotopicIn_trans
      (isotopicIn_of_subset_inside (isJordanCurve_sphere (one_pos.trans hs1)) hJ₁
        (sphere_subset_closedBall.trans hsJ) hE₁ (hsub _))
      (isotopicIn_symm (isotopicIn_of_subset_inside (isJordanCurve_sphere (one_pos.trans hs1))
        (isJordanCurve_sphere hr0) (by
          rw [inside_sphere hr0]
          exact sphere_subset_closedBall.trans (closedBall_subset_ball hsr)) hE₁ (hsub _)))
  -- inside
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.1 hJ₂.isOpen_inside 0 h20
  obtain ⟨u, hu, hur, huJ⟩ : ∃ u : ℝ, 0 < u ∧ u < r⁻¹ ∧ closedBall (0 : ℂ) u ⊆ inside J₂ :=
    ⟨min (η / 2) (r⁻¹ / 2), lt_min (by linarith) (by positivity),
      (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 hr0)),
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hη))).trans hηJ⟩
  have hcell₂ : cell J₂ ⊆ ball 0 1 := by
    obtain ⟨b, -, hb, hJb⟩ := exists_lt_subset_ball hJ₂.isCompact one_pos h2
    rintro z (hz | hz)
    · refine mem_ball_zero_iff.2 (lt_of_not_ge fun hle => ?_)
      refine (disjoint_inside_outside J₂).le_bot ⟨hz,
        compl_closedBall_subset_outside (hJb.trans ball_subset_closedBall) fun hz' => ?_⟩
      rw [mem_closedBall_zero_iff] at hz'
      linarith
    · exact h2 hz
  have hsub₂ : ∀ A : Set ℂ, A ⊆ ball 0 1 → A \ inside (sphere (0 : ℂ) u) ⊆ E₂ :=
    fun A hA z hz => ⟨hA hz.1, fun e => hz.2 (by
      rw [inside_sphere hu, mem_singleton_iff.1 e]; exact mem_ball_self hu)⟩
  obtain ⟨L, hL, hL0, hL1, B, hB, hBE, hLfix⟩ : IsotopicIn E₂ J₂ (sphere 0 r⁻¹) :=
    isotopicIn_trans
      (isotopicIn_of_subset_inside (isJordanCurve_sphere hu) hJ₂
        (sphere_subset_closedBall.trans huJ) hE₂ (hsub₂ _ hcell₂))
      (isotopicIn_symm (isotopicIn_of_subset_inside (isJordanCurve_sphere hu)
        (isJordanCurve_sphere (inv_pos.2 hr0)) (by
          rw [inside_sphere (inv_pos.2 hr0)]
          exact sphere_subset_closedBall.trans (closedBall_subset_ball hur)) hE₂
        (hsub₂ _ (by
          rw [cell, inside_sphere (inv_pos.2 hr0)]
          exact union_subset (ball_subset_ball hri.le)
            (sphere_subset_closedBall.trans (closedBall_subset_ball hri))))))
  have hLout : ∀ z : ℂ, 1 ≤ ‖z‖ → L 1 z = z := fun z hz => hLfix 1 z fun hzB =>
    absurd (mem_ball_zero_iff.1 (hBE hzB).1) (not_lt.2 hz)
  have hKin : ∀ z : ℂ, ‖z‖ ≤ 1 → K 1 z = z := fun z hz => hKfix 1 z fun hzA =>
    hAE hzA (mem_closedBall_zero_iff.2 hz)
  refine ⟨fun t => (L t).trans (K t), hK.comp (continuous_fst.prodMk hL), ?_,
    ⟨A ∪ B, hA.union hB, ?_, fun t z hz => ?_⟩, ?_, ?_, fun z hz => ?_⟩
  · ext z
    simp [hK0, hL0]
  · rintro (h | h)
    · exact hAE h (mem_closedBall_self zero_le_one)
    · exact (hBE h).2 rfl
  · rw [mem_union, not_or] at hz
    show K t (L t z) = z
    rw [hLfix t z hz.2, hKfix t z hz.1]
  · rw [← hK1]
    refine image_congr fun z hz => congrArg (K 1) (hLout z (le_of_lt ?_))
    by_contra hle
    exact (disjoint_inside J₁).le_bot ⟨h1 (mem_closedBall_zero_iff.2 (not_lt.1 hle)), hz⟩
  · show (K 1 ∘ L 1) '' J₂ = _
    rw [image_comp, hL1]
    refine (image_congr fun z hz => ?_).trans (image_id _)
    exact hKin z (by rw [mem_sphere_zero_iff_norm.1 hz]; exact hri.le)
  · show K 1 (L 1 z) = z
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hLout z hz.ge, hKin z hz.le]

/-- A band of the punctured plane between round circles is the round annulus. -/
theorem image_annulus_eq (hc : ContinuousOn h {0}ᶜ) (hi : InjOn h {0}ᶜ) {r : ℝ} (hr : 1 < r)
    (h1 : h '' sphere 0 1 = sphere 0 1) (h2 : h '' sphere 0 r = sphere 0 r)
    (h3 : h '' sphere 0 r⁻¹ = sphere 0 r⁻¹) :
    h '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r) = (fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r := by
  have hr0 : 0 < r := one_pos.trans hr
  have hri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let O : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioo r⁻¹ r
  have hpos : Ioo r⁻¹ r ⊆ Ioi (0 : ℝ) := fun t ht => ((inv_pos.2 hr0).trans ht.1 : (0 : ℝ) < t)
  have hne : ∀ {z : ℂ}, r⁻¹ ≤ ‖z‖ → z ∈ ({0} : Set ℂ)ᶜ := fun {z} hz =>
    norm_pos_iff.1 ((inv_pos.2 hr0).trans_le hz)
  have hcon : IsPreconnected (h '' O) :=
    (isPreconnected_norm_preimage isPreconnected_Ioo hpos).image _
      (hc.mono fun z hz => hne hz.1.le)
  have havoid : ∀ z ∈ O, ‖h z‖ ≠ r ∧ ‖h z‖ ≠ r⁻¹ := fun z hz => by
    constructor <;> intro he
    · obtain ⟨p, hp, hpz⟩ := h2.ge (mem_sphere_zero_iff_norm.2 he)
      rw [mem_sphere_zero_iff_norm] at hp
      rw [← hi (hne (by linarith [hz.1])) (hne hz.1.le) hpz] at hz
      exact absurd hp (ne_of_lt hz.2)
    · obtain ⟨p, hp, hpz⟩ := h3.ge (mem_sphere_zero_iff_norm.2 he)
      rw [mem_sphere_zero_iff_norm] at hp
      rw [← hi (hne hp.ge) (hne hz.1.le) hpz] at hz
      exact absurd hp (ne_of_gt hz.1)
  obtain ⟨p, hp, hp1⟩ := h1.ge (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)
  have hpO : p ∈ O := by
    show ‖p‖ ∈ Ioo r⁻¹ r
    rw [mem_sphere_zero_iff_norm.1 hp]
    exact ⟨hri, hr⟩
  -- the open band goes into the open annulus
  have hsub : h '' O ⊆ O := by
    have hnorm : IsPreconnected ((fun z : ℂ => ‖z‖) '' (h '' O)) :=
      hcon.image _ continuous_norm.continuousOn
    have hone : (1 : ℝ) ∈ (fun z : ℂ => ‖z‖) '' (h '' O) :=
      ⟨h p, ⟨p, hpO, rfl⟩, by show ‖h p‖ = 1; rw [hp1, norm_one]⟩
    rintro _ ⟨z, hz, rfl⟩
    have hmem : ‖h z‖ ∈ (fun z : ℂ => ‖z‖) '' (h '' O) := ⟨h z, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hnorm.Icc_subset hmem hone ⟨hle, hri.le⟩
      exact (havoid w hw).2 he
    · obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hnorm.Icc_subset hone hmem ⟨hr.le, hle⟩
      exact (havoid w hw).1 he
  have hbd : ∀ z : ℂ, ‖z‖ ∈ Icc r⁻¹ r → z ∈ O ∨ z ∈ sphere (0 : ℂ) r ∨ z ∈ sphere (0 : ℂ) r⁻¹ :=
    fun z hz => by
      rcases eq_or_lt_of_le hz.1 with he | he
      · exact Or.inr (Or.inr (mem_sphere_zero_iff_norm.2 he.symm))
      rcases eq_or_lt_of_le hz.2 with he' | he'
      · exact Or.inr (Or.inl (mem_sphere_zero_iff_norm.2 he'))
      · exact Or.inl ⟨he, he'⟩
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rcases hbd z hz with hz | hz | hz
    · exact ⟨(hsub ⟨z, hz, rfl⟩).1.le, (hsub ⟨z, hz, rfl⟩).2.le⟩
    · show ‖h z‖ ∈ Icc r⁻¹ r
      rw [mem_sphere_zero_iff_norm.1 (h2.le ⟨z, hz, rfl⟩)]
      exact ⟨(hri.trans hr).le, le_rfl⟩
    · show ‖h z‖ ∈ Icc r⁻¹ r
      rw [mem_sphere_zero_iff_norm.1 (h3.le ⟨z, hz, rfl⟩)]
      exact ⟨le_rfl, (hri.trans hr).le⟩
  rcases hbd w hw with hwO | hw' | hw'
  · -- and covers it
    have hcl : IsClosed (h '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r)) := by
      refine ((Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
        (isBounded_closedBall.subset fun z hz => mem_closedBall_zero_iff.2 hz.2))
        |>.image_of_continuousOn (hc.mono fun z hz => hne hz.1)).isClosed
    by_contra hwn
    obtain ⟨y, hy, ⟨hy1, hy2⟩⟩ := (isPreconnected_norm_preimage isPreconnected_Ioo hpos)
      (h '' O) (h '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r))ᶜ
      (isOpen_image_norm_preimage hc hi isOpen_Ioo hpos) hcl.isOpen_compl
      (fun y hy => by
        by_cases hy' : y ∈ h '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r)
        · left
          obtain ⟨z, hz, rfl⟩ := hy'
          rcases hbd z hz with hz | hz | hz
          · exact ⟨z, hz, rfl⟩
          · exact absurd (mem_sphere_zero_iff_norm.1 (h2.le ⟨z, hz, rfl⟩)) (ne_of_lt hy.2)
          · exact absurd (mem_sphere_zero_iff_norm.1 (h3.le ⟨z, hz, rfl⟩)) (ne_of_gt hy.1)
        · exact Or.inr hy')
      ⟨h p, hsub ⟨p, hpO, rfl⟩, ⟨p, hpO, rfl⟩⟩ ⟨w, hwO, hwn⟩
    exact hy2 (image_mono (show O ⊆ (fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r from
      fun z hz => ⟨hz.1.le, hz.2.le⟩) hy1)
  · obtain ⟨z, hz, rfl⟩ := h2.ge hw'
    refine ⟨z, ?_, rfl⟩
    show ‖z‖ ∈ Icc r⁻¹ r
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact ⟨(hri.trans hr).le, le_rfl⟩
  · obtain ⟨z, hz, rfl⟩ := h3.ge hw'
    refine ⟨z, ?_, rfl⟩
    show ‖z‖ ∈ Icc r⁻¹ r
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact ⟨le_rfl, (hri.trans hr).le⟩

/-- A band about the unit circle is moved onto the round annulus by an isotopy of the punctured
plane, when the outside goes outside. -/
theorem exists_isotopy_annulus (hc : ContinuousOn h {0}ᶜ) (hi : InjOn h {0}ᶜ)
    (h0 : ∀ z, z ≠ 0 → h z ≠ 0) (h1 : h '' sphere 0 1 = sphere 0 1)
    (hout : ∀ z, 1 < ‖z‖ → 1 < ‖h z‖) (hin : ∀ z, z ≠ 0 → ‖z‖ < 1 → ‖h z‖ < 1) {r : ℝ}
    (hr : 1 < r) :
    ∃ K : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => K p.1 p.2) ∧ K 0 = Homeomorph.refl ℂ ∧
      (∃ A, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ t z, z ∉ A → K t z = z) ∧
      K 1 '' (h '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r)) = (fun z : ℂ => ‖z‖) ⁻¹' Icc r⁻¹ r := by
  have hr0 : 0 < r := one_pos.trans hr
  have hri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hJ₂ : h '' sphere 0 r⁻¹ ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact mem_ball_zero_iff.2
      (hin z (norm_pos_iff.1 (hz ▸ inv_pos.2 hr0)) (hz ▸ hri))
  obtain ⟨K, hK, hK0, hA, hK1, hK2, hK3⟩ := exists_isotopy_boundary
    (isJordanCurve_image_sphere hc hi hr0) (isJordanCurve_image_sphere hc hi (inv_pos.2 hr0))
    (closedBall_subset_inside hc hi h1 hout hr) hJ₂
    (zero_mem_inside hc hi h0 h1 hin (inv_pos.2 hr0) hri) hr
  refine ⟨K, hK, hK0, hA, ?_⟩
  rw [← image_comp]
  refine image_annulus_eq (h := K 1 ∘ h) ((K 1).continuous.comp_continuousOn hc)
    ((K 1).injective.comp_injOn hi) hr ?_ (by rw [image_comp]; exact hK1)
    (by rw [image_comp]; exact hK2)
  rw [image_comp, h1]
  exact (image_congr hK3).trans (image_id _)

/-! ### The cylinder -/

/-- The cylinder as the punctured plane. -/
def polarHomeomorph : Circle × ℝ ≃ₜ {z : ℂ // z ≠ 0} where
  toFun p := ⟨Real.exp p.2 • (p.1 : ℂ), smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero _)⟩
  invFun z := (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])⟩,
    Real.log ‖(z : ℂ)‖)
  left_inv p := by
    have hn : ‖Real.exp p.2 • (p.1 : ℂ)‖ = Real.exp p.2 := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Prod.ext (Circle.coe_injective ?_) (by show Real.log _ = _; rw [hn, Real.log_exp])
    show ‖Real.exp p.2 • (p.1 : ℂ)‖⁻¹ • (Real.exp p.2 • (p.1 : ℂ)) = p.1
    rw [hn, inv_smul_smul₀ (Real.exp_ne_zero _)]
  right_inv z := by
    refine Subtype.ext ?_
    show Real.exp (Real.log ‖(z : ℂ)‖) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = z
    rw [Real.exp_log (norm_pos_iff.2 z.2), smul_inv_smul₀ (norm_ne_zero_iff.2 z.2)]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hne : ∀ z : {z : ℂ // z ≠ 0}, ‖(z : ℂ)‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2
    fun_prop (disch := exact hne)

/-- The norm of a point given in polar coordinates. -/
theorem norm_polarHomeomorph (p : Circle × ℝ) :
    ‖(polarHomeomorph p : ℂ)‖ = Real.exp p.2 := by
  show ‖Real.exp p.2 • (p.1 : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The levels of the cylinder are the norms of the punctured plane. -/
theorem image_polarHomeomorph {a b : ℝ} :
    (fun p => (polarHomeomorph p : ℂ)) '' (univ ×ˢ Icc a b) =
      (fun z : ℂ => ‖z‖) ⁻¹' Icc (Real.exp a) (Real.exp b) := by
  ext z
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    show ‖(polarHomeomorph p : ℂ)‖ ∈ Icc (Real.exp a) (Real.exp b)
    rw [norm_polarHomeomorph]
    exact ⟨Real.exp_le_exp.2 hp.1, Real.exp_le_exp.2 hp.2⟩
  · intro hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos a).trans_le hz.1)
    obtain ⟨p, hp⟩ := polarHomeomorph.surjective ⟨z, hz0⟩
    have hpz : (polarHomeomorph p : ℂ) = z := congrArg Subtype.val hp
    refine ⟨p, ⟨mem_univ _, ?_⟩, hpz⟩
    have hz' : ‖z‖ ∈ Icc (Real.exp a) (Real.exp b) := hz
    rw [← hpz, norm_polarHomeomorph] at hz'
    exact ⟨Real.exp_le_exp.1 hz'.1, Real.exp_le_exp.1 hz'.2⟩

/-- **Bands about the middle level.**  A continuous injective map of the cylinder into itself
which keeps the middle level carries the standard band onto a set isotopic to it with compact
support. -/
theorem isotopicWithCompactSupport_band {g : Circle × ℝ → Circle × ℝ} (hg : Continuous g)
    (hgi : Injective g) (hg0 : g '' (univ ×ˢ ({0} : Set ℝ)) = univ ×ˢ {0}) :
    Surface.IsotopicWithCompactSupport (g '' (univ ×ˢ Icc (-1) 1))
      ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  let P : Circle × ℝ → ℂ := fun p => (polarHomeomorph p : ℂ)
  have hPi : Injective P := Subtype.val_injective.comp polarHomeomorph.injective
  have hPc : Continuous P := continuous_subtype_val.comp polarHomeomorph.continuous
  have hP0 : P '' (univ ×ˢ ({0} : Set ℝ)) = sphere 0 1 := by
    rw [← Icc_self, image_polarHomeomorph, Real.exp_zero]
    ext z
    simp
  -- in the plane, arranged so that the outside goes outside
  have key : ∀ h : ℂ → ℂ, ContinuousOn h {0}ᶜ → InjOn h {0}ᶜ → (∀ z, z ≠ 0 → h z ≠ 0) →
      h '' sphere 0 1 = sphere 0 1 → (∀ z, 1 < ‖z‖ → 1 < ‖h z‖) →
      (∀ z, z ≠ 0 → ‖z‖ < 1 → ‖h z‖ < 1) →
      ∀ B : Set (Circle × ℝ), P '' B =
        h '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc (Real.exp 1)⁻¹ (Real.exp 1)) →
      Surface.IsotopicWithCompactSupport B ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) := by
    intro h hc hi h0 h1 hout hin B hB
    obtain ⟨K, hK, hK0, ⟨A, hA, hA0, hfix⟩, hK1⟩ :=
      exists_isotopy_annulus hc hi h0 h1 hout hin (Real.one_lt_exp_iff.2 one_pos)
    have hKne : ∀ t z, z ≠ 0 ↔ K t z ≠ 0 := fun t z => by
      constructor <;> intro hz he
      · exact hz ((K t).injective (he.trans (hfix t 0 hA0).symm))
      · exact hz (he ▸ hfix t 0 hA0)
    let G : I → Circle × ℝ ≃ₜ Circle × ℝ := fun t =>
      (polarHomeomorph.trans ((K t).subtype (hKne t))).trans polarHomeomorph.symm
    have hPG : ∀ t p, P (G t p) = K t (P p) := fun t p =>
      congrArg Subtype.val (polarHomeomorph.apply_symm_apply _)
    refine ⟨G, ?_, ?_, ⟨P ⁻¹' A, ?_, fun t p hp => hPi ((hPG t p).trans (hfix t _ hp))⟩, ?_⟩
    · exact polarHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (hK.comp (continuous_fst.prodMk (hPc.comp continuous_snd)))
          fun q => (hKne q.1 _).1 (polarHomeomorph q.2).2)
    · exact Homeomorph.ext fun p => hPi (by rw [hPG, hK0]; rfl)
    · have he : IsEmbedding P := IsEmbedding.subtypeVal.comp polarHomeomorph.isEmbedding
      refine he.isCompact_iff.2 ?_
      rw [image_preimage_eq_of_subset fun z hz => ?_]
      · exact hA
      · obtain ⟨p, hp⟩ := polarHomeomorph.surjective ⟨z, fun e => hA0 (e ▸ hz)⟩
        exact ⟨p, congrArg Subtype.val hp⟩
    · refine hPi.image_injective ?_
      rw [← image_comp, show P ∘ G 1 = K 1 ∘ P from funext (hPG 1), image_comp, hB, hK1,
        image_polarHomeomorph, Real.exp_neg]
  let f : ℂ → ℂ := fun z => if hz : z = 0 then 0 else P (g (polarHomeomorph.symm ⟨z, hz⟩))
  have hf : ∀ p, f (P p) = P (g p) := fun p => by
    have hp : P p ≠ 0 := (polarHomeomorph p).2
    simp only [f, dif_neg hp]
    exact congrArg (fun q => P (g q)) (polarHomeomorph.symm_apply_apply p)
  have hfc : ContinuousOn f {0}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hPc.comp (hg.comp (polarHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun z => z.2)))).congr fun z => ?_
    have hz : (z : ℂ) ≠ 0 := z.2
    simp only [f, Set.domRestrict, Function.comp_def, dif_neg hz]
  have hsurj : ∀ z : ℂ, z ≠ 0 → ∃ p, P p = z := fun z hz =>
    ⟨polarHomeomorph.symm ⟨z, hz⟩, congrArg Subtype.val (polarHomeomorph.apply_symm_apply _)⟩
  have hfi : InjOn f {0}ᶜ := fun z hz w hw he => by
    obtain ⟨p, rfl⟩ := hsurj z hz
    obtain ⟨q, rfl⟩ := hsurj w hw
    rw [hf, hf] at he
    rw [hgi (hPi he)]
  have hf0 : ∀ z, z ≠ 0 → f z ≠ 0 := fun z hz => by
    obtain ⟨p, rfl⟩ := hsurj z hz
    rw [hf]
    exact (polarHomeomorph (g p)).2
  have hf1 : f '' sphere 0 1 = sphere 0 1 := by
    rw [← hP0, image_image, image_congr fun p _ => hf p, ← image_image, hg0]
  have hfB : P '' (g '' (univ ×ˢ Icc (-1) 1)) =
      f '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc (Real.exp 1)⁻¹ (Real.exp 1)) := by
    rw [← Real.exp_neg, ← image_polarHomeomorph, image_image, image_image]
    exact image_congr fun p _ => (hf p).symm
  -- the two sides
  let D₁ : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioi 1
  let D₂ : Set ℂ := (fun z => ‖z‖) ⁻¹' Ioo 0 1
  have hD₁ : D₁ ⊆ ({0} : Set ℂ)ᶜ := fun z hz =>
    norm_pos_iff.1 (zero_lt_one.trans (show (1 : ℝ) < ‖z‖ from hz))
  have hD₂ : D₂ ⊆ ({0} : Set ℂ)ᶜ := fun z hz => norm_pos_iff.1 hz.1
  have side : ∀ D : Set ℂ, D ⊆ ({0} : Set ℂ)ᶜ → IsPreconnected D → (∀ z ∈ D, ‖z‖ ≠ 1) →
      (∀ z ∈ D, 1 < ‖f z‖) ∨ ∀ z ∈ D, ‖f z‖ < 1 := by
    intro D hD hDc hD1
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    have hpre : IsPreconnected ((fun z => ‖f z‖) '' D) :=
      hDc.image _ (continuous_norm.comp_continuousOn (hfc.mono hD))
    obtain ⟨z, hz, hz1⟩ := hpre.Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨ha', hb'⟩
    obtain ⟨w, hw, hwz⟩ := hf1.ge (mem_sphere_zero_iff_norm.2 hz1)
    rw [mem_sphere_zero_iff_norm] at hw
    refine hD1 z hz ?_
    rw [← hfi (norm_pos_iff.1 (hw ▸ one_pos)) (hD hz) hwz]
    exact hw
  have s₁ := side D₁ hD₁ (isPreconnected_norm_preimage isPreconnected_Ioi fun t ht =>
    (zero_lt_one.trans ht : (0 : ℝ) < t)) fun z hz => ne_of_gt hz
  have s₂ := side D₂ hD₂ (isPreconnected_norm_preimage isPreconnected_Ioo fun t ht => ht.1)
    fun z hz => ne_of_lt hz.2
  have hcover : ∀ z : ℂ, z ≠ 0 → z ∈ D₁ ∨ z ∈ D₂ ∨ z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · exact Or.inr (Or.inl ⟨norm_pos_iff.2 hz, h⟩)
    · exact Or.inr (Or.inr (mem_sphere_zero_iff_norm.2 h))
    · exact Or.inl h
  -- both sides cannot go to one side
  have hboth : ∀ P' : ℝ → Prop, ¬ P' 1 → (∀ z ∈ D₁, P' ‖f z‖) → (∀ z ∈ D₂, P' ‖f z‖) →
      ∀ w : ℝ, 0 ≤ w → ((w : ℂ) ∈ f '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioi 0)) → w ≠ 1 → P' w := by
    rintro P' - h₁ h₂ w hw ⟨z, hz, hzw⟩ hw1
    have hzn : ‖f z‖ = w := by rw [hzw, Complex.norm_real, Real.norm_of_nonneg hw]
    rcases hcover z (norm_pos_iff.1 hz) with h | h | h
    · exact hzn ▸ h₁ z h
    · exact hzn ▸ h₂ z h
    · exact absurd (hzn.symm.trans (mem_sphere_zero_iff_norm.1 (hf1.le ⟨z, h, rfl⟩))) hw1
  have hopen : IsOpen (Complex.ofReal ⁻¹' (f '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioi 0))) :=
    (isOpen_image_norm_preimage hfc hfi isOpen_Ioi Subset.rfl).preimage Complex.continuous_ofReal
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hopen 1 (by
    obtain ⟨z, hz, hz1⟩ := hf1.ge (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)
    exact ⟨z, by show (0 : ℝ) < ‖z‖; rw [mem_sphere_zero_iff_norm.1 hz]; exact one_pos,
      by simpa using hz1⟩)
  have hm : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
  have habove := hεU (show 1 + min (ε / 2) (1 / 2) ∈ ball (1 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]
    linarith [min_le_left (ε / 2) (1 / 2)])
  have hbelow := hεU (show 1 - min (ε / 2) (1 / 2) ∈ ball (1 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hm]
    linarith [min_le_left (ε / 2) (1 / 2)])
  rcases s₁ with o₁ | i₁
  · -- the outside goes outside
    have i₂ : ∀ z ∈ D₂, ‖f z‖ < 1 := s₂.resolve_left fun o₂ => by
      have := hboth (fun w => 1 < w) (lt_irrefl 1) o₁ o₂ _
        (by linarith [min_le_right (ε / 2) (1 / 2)]) hbelow (by linarith)
      linarith
    exact key f hfc hfi hf0 hf1 o₁ (fun z hz hz1 => i₂ z ⟨norm_pos_iff.2 hz, hz1⟩) _ hfB
  · -- otherwise invert first
    have o₂ : ∀ z ∈ D₂, 1 < ‖f z‖ := s₂.resolve_right fun i₂ => by
      have := hboth (fun w => w < 1) (lt_irrefl 1) i₁ i₂ _ (by linarith) habove (by linarith)
      linarith
    let ι : ℂ → ℂ := fun z => (‖z‖ ^ 2)⁻¹ • z
    have hιn : ∀ z, ‖ι z‖ = ‖z‖⁻¹ := fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · simp [ι]
      have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      simp only [ι, norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
    have hιι : ∀ z, ι (ι z) = z := fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · simp [ι]
      have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      show (‖ι z‖ ^ 2)⁻¹ • ((‖z‖ ^ 2)⁻¹ • z) = z
      rw [hιn, smul_smul]
      convert one_smul ℝ z using 2
      field_simp
    have hι0 : ∀ z, z ≠ 0 → ι z ≠ 0 := fun z hz => by
      simp [ι, hz]
    have hιS : ∀ a b : ℝ, 0 < a → 0 < b →
        ι '' ((fun z : ℂ => ‖z‖) ⁻¹' Icc a b) = (fun z : ℂ => ‖z‖) ⁻¹' Icc b⁻¹ a⁻¹ := by
      intro a b ha hb
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        show ‖ι w‖ ∈ Icc b⁻¹ a⁻¹
        have hw' : ‖w‖ ∈ Icc a b := hw
        rw [hιn]
        exact ⟨inv_anti₀ (ha.trans_le hw'.1) hw'.2, inv_anti₀ ha hw'.1⟩
      · intro hz
        have hz' : ‖z‖ ∈ Icc b⁻¹ a⁻¹ := hz
        refine ⟨ι z, ?_, hιι z⟩
        show ‖ι z‖ ∈ Icc a b
        rw [hιn]
        have h0 : 0 < ‖z‖ := (inv_pos.2 hb).trans_le hz'.1
        exact ⟨(le_inv_comm₀ ha h0).2 hz'.2, (inv_le_comm₀ h0 hb).2 hz'.1⟩
    refine key (f ∘ ι) (hfc.comp ?_ hι0)
      (fun z hz w hw he => (hιι z).symm.trans (by rw [hfi (hι0 z hz) (hι0 w hw) he, hιι]))
      (fun z hz => hf0 _ (hι0 z hz)) ?_ ?_ ?_ _ ?_
    · exact ContinuousOn.smul ((continuous_norm.pow 2).continuousOn.inv₀ fun z hz =>
        pow_ne_zero 2 (norm_ne_zero_iff.2 hz)) continuousOn_id
    · rw [image_comp, show sphere (0 : ℂ) 1 = (fun z : ℂ => ‖z‖) ⁻¹' Icc 1 1 by ext z; simp,
        hιS 1 1 one_pos one_pos, inv_one,
        show (fun z : ℂ => ‖z‖) ⁻¹' Icc 1 1 = sphere (0 : ℂ) 1 by ext z; simp, hf1]
    · intro z hz
      refine o₂ _ ⟨show 0 < ‖ι z‖ from ?_, show ‖ι z‖ < 1 from ?_⟩ <;> rw [hιn]
      · exact inv_pos.2 (one_pos.trans hz)
      · exact inv_lt_one_of_one_lt₀ hz
    · intro z hz hz1
      refine i₁ _ (show (1 : ℝ) < ‖ι z‖ from ?_)
      rw [hιn]
      exact (one_lt_inv₀ (norm_pos_iff.2 hz)).2 hz1
    · rw [image_comp, hιS _ _ (inv_pos.2 (Real.exp_pos 1)) (Real.exp_pos 1), inv_inv, hfB]

/-- **Tubes with one middle circle.**  Two open embeddings of the cylinder in a Hausdorff space
with the same middle circle carry the standard band onto sets isotopic with compact support. -/
theorem isotopicWithCompactSupport_tube {X : Type*} [TopologicalSpace X] [T2Space X]
    {τ τ' : Circle × ℝ → X} (hτ : IsOpenEmbedding τ) (hτ' : IsOpenEmbedding τ')
    (h0 : τ '' (univ ×ˢ ({0} : Set ℝ)) = τ' '' (univ ×ˢ {0})) :
    Surface.IsotopicWithCompactSupport (τ '' (univ ×ˢ Icc (-1) 1))
      (τ' '' (univ ×ˢ Icc (-1) 1)) := by
  -- a thin band of the one inside the other
  have hW : IsOpen (τ ⁻¹' range τ') := hτ'.isOpen_range.preimage hτ.continuous
  have hW0 : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ τ ⁻¹' range τ' := fun p hp =>
    image_subset_range τ' _ (h0.le ⟨p, hp, rfl⟩)
  obtain ⟨U, V, -, hV, hU1, hV0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hW0
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  let s : ℝ → ℝ := fun x => ε / (2 * Real.pi) * Real.arctan x
  have hs : Continuous s := continuous_const.mul Real.continuous_arctan
  have hsi : Injective s := fun x y h =>
    Real.arctan_injective (mul_left_cancel₀ (by positivity) h)
  have hsV : ∀ x, s x ∈ V := fun x => hεV (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc ε / (2 * Real.pi) * |Real.arctan x| ≤ ε / (2 * Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩)
            (by positivity)
      _ = ε / 4 := by field_simp; ring
      _ < ε := by linarith)
  let g₂ : Circle × ℝ → Circle × ℝ := fun p => (p.1, s p.2)
  have hg₂i : Injective g₂ := injective_id.prodMap hsi
  have hg₂0 : g₂ '' (univ ×ˢ ({0} : Set ℝ)) = univ ×ˢ {0} := by
    ext p
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      rw [mem_singleton_iff] at hq
      exact ⟨mem_univ _, by simp [g₂, s, hq]⟩
    · rintro ⟨-, hp⟩
      rw [mem_singleton_iff] at hp
      exact ⟨p, ⟨mem_univ _, hp⟩, Prod.ext rfl (by simp [g₂, s, hp])⟩
  have hmem : ∀ p, τ (g₂ p) ∈ range τ' := fun p => hUV ⟨hU1 (mem_univ _), hsV _⟩
  let g₁ : Circle × ℝ → Circle × ℝ := fun p => Classical.choose (hmem p)
  have hg₁ : ∀ p, τ' (g₁ p) = τ (g₂ p) := fun p => Classical.choose_spec (hmem p)
  have hg₁c : Continuous g₁ := by
    rw [hτ'.isInducing.continuous_iff, show τ' ∘ g₁ = τ ∘ g₂ from funext hg₁]
    exact hτ.continuous.comp (continuous_fst.prodMk (hs.comp continuous_snd))
  have himg : ∀ B, τ' '' (g₁ '' B) = τ '' (g₂ '' B) := fun B => by
    rw [image_image, image_image]
    exact image_congr fun p _ => hg₁ p
  have hg₁0 : g₁ '' (univ ×ˢ ({0} : Set ℝ)) = univ ×ˢ {0} :=
    hτ'.injective.image_injective (by rw [himg, hg₂0, h0])
  have e₂ := (isotopicWithCompactSupport_band (continuous_fst.prodMk (hs.comp continuous_snd))
    hg₂i hg₂0).image_of_isOpenEmbedding hτ
  have e₁ := (isotopicWithCompactSupport_band hg₁c
    (fun p q h => hg₂i (hτ.injective ((hg₁ p).symm.trans ((congrArg τ' h).trans (hg₁ q)))))
    hg₁0).image_of_isOpenEmbedding hτ'
  rw [himg] at e₁
  exact e₂.symm.trans e₁

end BordismPresentation.Handle
