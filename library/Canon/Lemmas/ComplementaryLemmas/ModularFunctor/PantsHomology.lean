import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsGluing
import Canon.Lemmas.ComplementaryLemmas.RealHomologyUnion

/-!
# The first homology of the sphere with four holes comes from its two pairs of pants

## Main results

* `ComplementaryLemmas.isPathConnected_modelSurface`: the plane models are path-connected.
* `ComplementaryLemmas.range_realH1Map_pantsGlue`: the map from two pairs of pants to the sphere with four
  holes is onto on first homology.
-/

open Set Topology Complex ComplexConjugate ModularFunctor StandardSurfaceConstruction
open scoped Real

noncomputable section

namespace ComplementaryLemmas

/-- The polar coordinates of a collar are continuous. -/
theorem continuous_pol {n : ℕ} (j : Fin n) (θ : ℝ) : Continuous fun s => Pol n j θ s := by
  unfold Pol
  split_ifs <;> fun_prop

/-- The plane models are path-connected. -/
theorem isPathConnected_modelSurface {n : ℕ} (hn : 0 < n) : IsPathConnected (modelSurface n) := by
  have hmodel := (Raw.ModelCover_h n hn).1
  have hp := fun sg => Seams.port3 (⟨0, hn⟩ : Fin n) 0 sg ⟨le_rfl, zero_le_one⟩
  set p := ((1 - 0 : ℝ) : ℂ) * Pol n ⟨0, hn⟩ 1 1 +
    ((0 : ℝ) : ℂ) * Pol n (finRotate n ⟨0, hn⟩) 3 1
  have hsub : ∀ sg : ℝ, sg = 1 ∨ sg = -1 → halfCore n sg ⊆ modelSurface n := by
    rintro sg (rfl | rfl) z hz
    · exact (hmodel z).2 (.inl hz)
    · exact (hmodel z).2 (.inr (.inl hz))
  have hcore : ∀ sg : ℝ, sg = 1 ∨ sg = -1 → ∀ z ∈ halfCore n sg,
      JoinedIn (modelSurface n) p z := fun sg hsg z hz => by
    obtain ⟨E, -⟩ := Raw.HalfCell_h n hn sg hsg
    have : PathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isPathConnected
        ⟨0, by simp⟩)
    have h : IsPathConnected (Raw.halfCore n sg) :=
      isPathConnected_iff_pathConnectedSpace.2 (E.surjective.pathConnectedSpace E.continuous)
    exact (h.joinedIn p (hp sg) z hz).mono (hsub sg hsg)
  refine ⟨p, hsub 1 (.inl rfl) (hp 1), fun {z} hz => ?_⟩
  rcases (hmodel z).1 hz with h | h | ⟨j, θ, s, hs, rfl⟩
  · exact hcore 1 (.inl rfl) z h
  · exact hcore (-1) (.inr rfl) z h
  · have h1 : JoinedIn (modelSurface n) (Pol n j θ 1) (Pol n j θ s) := by
      refine JoinedIn.ofLine (f := fun t => Pol n j θ (1 + t * (s - 1)))
        ((continuous_pol j θ).comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact (hmodel _).2 (.inr (.inr ⟨j, θ, _, ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by
        nlinarith [hs.1, hs.2, ht.1, ht.2]⟩, rfl⟩))
    rcases le_total 0 (Real.sin (π / 2 * (θ + 1))) with h | h
    · exact (hcore 1 (.inl rfl) _ ((Seams.port1 hn j θ 1).2 (by linarith))).trans h1
    · exact (hcore (-1) (.inr rfl) _ ((Seams.port1 hn j θ (-1)).2 (by linarith))).trans h1

/-- The disc with three holes that the two pairs of pants fill. -/
def pantsRegion : Set ℂ := pantsPlane ⁻¹' modelSurface 4

variable (P : StdS 3) (W : StdS 4)

/-- The sphere with four holes as the disc filled by the two pairs of pants. -/
def regionChart : W.Q.carrier ≃ₜ pantsRegion :=
  (straight W four_pos).trans (pantsPlane.subtype fun _ => Iff.rfl).symm

/-- The chart on the disc, followed by the homeomorphism of the plane. -/
theorem pantsPlane_regionChart (z : W.Q.carrier) :
    pantsPlane (regionChart W z) = straight W four_pos z :=
  pantsPlane.apply_symm_apply _

variable {P} {ρ : Auto P}

/-- In the chart on the disc, a point of the two pairs of pants is at its place. -/
theorem regionChart_pantsGlue (a : P.Q.carrier ⊕ P.Q.carrier) :
    (regionChart W (pantsGlue P ρ W a) : ℂ) = pantsPoint P ρ a :=
  pantsPlane.injective ((pantsPlane_regionChart W _).trans (straight_pantsGlue P ρ W a))

/-- Maps to the sphere with four holes that are joined by segments in the disc are homotopic. -/
theorem homotopic_of_segment_subset {X : Type} [TopologicalSpace X] {f g : C(X, W.Q.carrier)}
    (h : ∀ x, segment ℝ (regionChart W (f x) : ℂ) (regionChart W (g x)) ⊆ pantsRegion) :
    f.Homotopic g := by
  have hmem : ∀ p : unitInterval × X, (1 - (p.1 : ℝ)) • (regionChart W (f p.2) : ℂ) +
      (p.1 : ℝ) • (regionChart W (g p.2) : ℂ) ∈ pantsRegion := fun p => by
    refine h p.2 ?_
    rw [segment_eq_image]
    exact ⟨p.1, p.1.2, rfl⟩
  refine ⟨⟨⟨fun p => (regionChart W).symm ⟨_, hmem p⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine (regionChart W).symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have hf : Continuous fun p : unitInterval × X => (regionChart W (f p.2) : ℂ) :=
      continuous_subtype_val.comp ((regionChart W).continuous.comp
        (f.continuous.comp continuous_snd))
    have hg : Continuous fun p : unitInterval × X => (regionChart W (g p.2) : ℂ) :=
      continuous_subtype_val.comp ((regionChart W).continuous.comp
        (g.continuous.comp continuous_snd))
    fun_prop
  · refine (regionChart W).injective (Subtype.ext ?_)
    simp
  · refine (regionChart W).injective (Subtype.ext ?_)
    simp

/-- The annulus around the seam between the two pairs of pants. -/
theorem mem_pantsRegion_of_annulus {z : ℂ} (h1 : 1 / 12 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖)
    (h2 : ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 2) : z ∈ pantsRegion := by
  have e1 := norm_sub_norm_le z ((1 / 3 : ℝ) : ℂ)
  have e2 := sub_le_norm_sub z (-1 / 3) (1 / 3)
  have e3 := norm_sub_le_norm_sub_add_norm_sub z ((5 / 18 : ℝ) : ℂ) ((1 / 3 : ℝ) : ℂ)
  have e4 := norm_sub_le_norm_sub_add_norm_sub z ((7 / 18 : ℝ) : ℂ) ((1 / 3 : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at e1
  rw [abs_of_pos (by norm_num)] at e2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by norm_num)] at e3
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at e4
  exact (pantsPlane_mem_iff z).2 ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A point of the disc may be moved in the annulus along a ray from `1 / 3`. -/
theorem segment_subset_pantsRegion {z : ℂ} (hz : z ∈ pantsRegion) {c : ℝ}
    (hc : c = 1 ∨ (1 / 12 ≤ ‖z - ((1 / 3 : ℝ) : ℂ)‖ ∧ ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 2 ∧
      1 / 12 ≤ c * ‖z - ((1 / 3 : ℝ) : ℂ)‖ ∧ c * ‖z - ((1 / 3 : ℝ) : ℂ)‖ ≤ 1 / 2)) :
    segment ℝ z (((1 / 3 : ℝ) : ℂ) + (c : ℂ) * (z - ((1 / 3 : ℝ) : ℂ))) ⊆ pantsRegion := by
  rcases hc with rfl | ⟨h1, h2, h3, h4⟩
  · rw [Complex.ofReal_one, one_mul, add_sub_cancel, segment_same]
    exact singleton_subset_iff.2 hz
  · rw [segment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    set r := ‖z - ((1 / 3 : ℝ) : ℂ)‖
    have hr : 0 < r := by linarith
    have hc : 0 < c := by
      by_contra h
      nlinarith [not_lt.1 h]
    have e : (1 - t) • z + t • (((1 / 3 : ℝ) : ℂ) + (c : ℂ) * (z - ((1 / 3 : ℝ) : ℂ))) -
        ((1 / 3 : ℝ) : ℂ) = ((1 - t + t * c : ℝ) : ℂ) * (z - ((1 / 3 : ℝ) : ℂ)) := by
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    have e' : ‖(1 - t) • z + t • (((1 / 3 : ℝ) : ℂ) + (c : ℂ) * (z - ((1 / 3 : ℝ) : ℂ))) -
        ((1 / 3 : ℝ) : ℂ)‖ = (1 - t) * r + t * (c * r) := by
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
      ring
    refine mem_pantsRegion_of_annulus ?_ ?_ <;> rw [e'] <;> nlinarith [ht.1, ht.2]

/-- A map to the plane model with three circles is covered by the first pair of pants. -/
theorem exists_lift_inl {X : Type} [TopologicalSpace X] (f : C(X, ℂ))
    (hf : ∀ x, f x ∈ modelSurface 3) :
    ∃ r : C(X, P.Q.carrier), ∀ x, pantsPoint P ρ (.inl (r x)) = f x :=
  ⟨⟨fun x => ρ.toHomeomorph.symm (ρ.toHomeomorph.symm ((straight P three_pos).symm ⟨f x, hf x⟩)),
    ρ.toHomeomorph.symm.continuous.comp (ρ.toHomeomorph.symm.continuous.comp
      ((straight P three_pos).symm.continuous.comp (f.continuous.subtype_mk hf)))⟩,
    fun x => by simp [pantsPoint]⟩

/-- A map to the second hole of the plane model is covered by the second pair of pants. -/
theorem exists_lift_inr {X : Type} [TopologicalSpace X] (f : C(X, ℂ))
    (hf : ∀ x, ∃ w ∈ modelSurface 3, inPants w = f x) :
    ∃ r : C(X, P.Q.carrier), ∀ x, pantsPoint P ρ (.inr (r x)) = f x := by
  have h6 : ∀ x, 6 * (f x - ((1 / 3 : ℝ) : ℂ)) ∈ modelSurface 3 := fun x => by
    obtain ⟨w, hw, h⟩ := hf x
    rwa [← h, inPants, add_sub_cancel_left, ← mul_assoc, show (6 : ℂ) * ((1 / 6 : ℝ) : ℂ) = 1 by
      norm_num, one_mul]
  refine ⟨⟨fun x => (straight P three_pos).symm ⟨_, h6 x⟩,
    (straight P three_pos).symm.continuous.comp (Continuous.subtype_mk (by fun_prop) h6)⟩,
    fun x => ?_⟩
  simp only [pantsPoint, ContinuousMap.coe_mk, Sum.elim_inr, Homeomorph.apply_symm_apply, inPants]
  push_cast
  ring

/-- The distance of a point from the centre of the seam between the two pairs of pants. -/
def seamDist (z : W.Q.carrier) : ℝ := ‖(regionChart W z : ℂ) - ((1 / 3 : ℝ) : ℂ)‖

/-- The distance from the centre is continuous. -/
theorem continuous_seamDist : Continuous (seamDist W) :=
  ((continuous_subtype_val.comp (regionChart W).continuous).sub continuous_const).norm

/-- If the inclusion of a subset can be pushed along rays into the two pairs of pants, the first
homology of the subset comes from them. -/
theorem range_inclusionMap_le {O : Set W.Q.carrier} (c : ℝ → ℝ)
    (hc : ContinuousOn c (seamDist W '' O))
    (hO : ∀ z ∈ O, c (seamDist W z) = 1 ∨ (1 / 12 ≤ seamDist W z ∧ seamDist W z ≤ 1 / 2 ∧
      1 / 12 ≤ c (seamDist W z) * seamDist W z ∧ c (seamDist W z) * seamDist W z ≤ 1 / 2))
    (hlift : ∀ f : C(O, ℂ), (∀ z : O, f z ∈ pantsRegion ∧
      ‖f z - ((1 / 3 : ℝ) : ℂ)‖ = |c (seamDist W z)| * seamDist W z) →
        ∃ r : C(O, P.Q.carrier ⊕ P.Q.carrier), ∀ z, pantsPoint P ρ (r z) = f z) :
    LinearMap.range (realH1Map (inclusionMap O)) ≤
      LinearMap.range (realH1Map (pantsGlue P ρ W)) := by
  have hcont : Continuous fun z : O => c (seamDist W z) :=
    hc.comp_continuous ((continuous_seamDist W).comp continuous_subtype_val)
      fun z => mem_image_of_mem _ z.2
  have hchart : Continuous fun z : O => (regionChart W z : ℂ) :=
    continuous_subtype_val.comp ((regionChart W).continuous.comp continuous_subtype_val)
  let f : C(O, ℂ) := ⟨fun z => ((1 / 3 : ℝ) : ℂ) +
    (c (seamDist W z) : ℂ) * ((regionChart W z : ℂ) - ((1 / 3 : ℝ) : ℂ)),
    continuous_const.add ((Complex.continuous_ofReal.comp hcont).mul
      (hchart.sub continuous_const))⟩
  have hseg := fun z : O => segment_subset_pantsRegion (regionChart W z).2 (hO z z.2)
  obtain ⟨r, hr⟩ := hlift f fun z => ⟨hseg z (right_mem_segment ℝ _ _), by
    change ‖((1 / 3 : ℝ) : ℂ) + (c (seamDist W z) : ℂ) * _ - ((1 / 3 : ℝ) : ℂ)‖ = _
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rfl⟩
  have h : (inclusionMap O).Homotopic ((pantsGlue P ρ W).comp r) :=
    homotopic_of_segment_subset W fun z => by
      rw [ContinuousMap.comp_apply, regionChart_pantsGlue, hr]
      exact hseg z
  rw [h1Htpy _ _ _ _ h, realH1Map_comp]
  exact LinearMap.range_comp_le_range _ _

/-- The part of the sphere with four holes on the outer side of the seam, and a little more. -/
theorem range_inclusionMap_outer_le :
    LinearMap.range (realH1Map (inclusionMap {z | 1 / 8 < seamDist W z})) ≤
      LinearMap.range (realH1Map (pantsGlue P ρ W)) := by
  refine range_inclusionMap_le W (fun r => max r (1 / 6) / r) ?_ ?_ ?_
  · refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
    rintro _ ⟨z, hz, rfl⟩
    have : 1 / 8 < seamDist W z := hz
    exact ne_of_gt (show (0 : ℝ) < seamDist W z by linarith)
  · intro z hz
    have hz' : 1 / 8 < seamDist W z := hz
    have h0 : 0 < seamDist W z := by linarith
    rcases le_total (1 / 6) (seamDist W z) with h | h
    · exact .inl (by rw [max_eq_left h, div_self h0.ne'])
    · right
      rw [max_eq_right h, div_mul_cancel₀ _ h0.ne']
      exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  · intro f hf
    obtain ⟨r, hr⟩ := exists_lift_inl (P := P) (ρ := ρ) f fun z => by
      obtain ⟨h1, h2⟩ := hf z
      have hz' : 1 / 8 < seamDist W z := z.2
      have h0 : 0 < seamDist W z := by linarith
      refine mem_of_pantsPlane_mem h1 ?_
      rw [h2, abs_of_pos (by positivity), div_mul_cancel₀ _ h0.ne']
      exact le_max_right _ _
    exact ⟨(⟨Sum.inl, continuous_inl⟩ : C(_, _)).comp r, hr⟩

/-- The part of the sphere with four holes on the inner side of the seam, and a little more. -/
theorem range_inclusionMap_inner_le :
    LinearMap.range (realH1Map (inclusionMap {z | seamDist W z < 1 / 4})) ≤
      LinearMap.range (realH1Map (pantsGlue P ρ W)) := by
  refine range_inclusionMap_le W (fun r => 1 / 6 / max r (1 / 6)) ?_ ?_ ?_
  · refine Continuous.continuousOn (Continuous.div (by fun_prop) (by fun_prop) fun r => ?_)
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  · intro z hz
    have hz' : seamDist W z < 1 / 4 := hz
    rcases le_total (seamDist W z) (1 / 6) with h | h
    · exact .inl (by rw [max_eq_right h, div_self (by norm_num)])
    · right
      have h0 : 0 < seamDist W z := by linarith
      rw [max_eq_left h, div_mul_cancel₀ _ h0.ne']
      exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  · intro f hf
    obtain ⟨r, hr⟩ := exists_lift_inr (P := P) (ρ := ρ) f fun z => by
      obtain ⟨h1, h2⟩ := hf z
      refine exists_inPants_of_pantsPlane_mem h1 ?_
      have h3 : (0 : ℝ) < max (seamDist W z) (1 / 6) :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      rw [h2, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ h3]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    exact ⟨(⟨Sum.inr, continuous_inr⟩ : C(_, _)).comp r, hr⟩

/-- A realised standard surface is path-connected. -/
theorem pathConnectedSpace_stdS {n : ℕ} (hn : 0 < n) (S : StdS n) :
    PathConnectedSpace S.Q.carrier :=
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_modelSurface hn)
  (straight S hn).symm.surjective.pathConnectedSpace (straight S hn).symm.continuous

/-- The annulus around the seam between the two pairs of pants is path-connected. -/
theorem isPathConnected_seamAnnulus :
    IsPathConnected {z | 1 / 8 < seamDist W z ∧ seamDist W z < 1 / 4} := by
  have hI : PathConnectedSpace (Ioo (1 / 8 : ℝ) (1 / 4)) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo _ _).isPathConnected ⟨1 / 6, by norm_num, by norm_num⟩)
  have hnorm : ∀ p : Ioo (1 / 8 : ℝ) (1 / 4) × ℝ, ‖((1 / 3 : ℝ) : ℂ) +
      ((p.1 : ℝ) : ℂ) * (Circle.exp p.2 : ℂ) - ((1 / 3 : ℝ) : ℂ)‖ = p.1 := fun p => by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [p.1.2.1])]
  have hmem : ∀ p : Ioo (1 / 8 : ℝ) (1 / 4) × ℝ, ((1 / 3 : ℝ) : ℂ) +
      ((p.1 : ℝ) : ℂ) * (Circle.exp p.2 : ℂ) ∈ pantsRegion := fun p =>
    mem_pantsRegion_of_annulus (by rw [hnorm]; linarith [p.1.2.1])
      (by rw [hnorm]; linarith [p.1.2.2])
  have hcont : Continuous fun p : Ioo (1 / 8 : ℝ) (1 / 4) × ℝ =>
      (regionChart W).symm ⟨_, hmem p⟩ :=
    (regionChart W).symm.continuous.comp (Continuous.subtype_mk (by fun_prop) hmem)
  convert isPathConnected_range hcont using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨seamDist W z, h1, h2⟩,
      Complex.arg ((regionChart W z : ℂ) - ((1 / 3 : ℝ) : ℂ))), ?_⟩
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    have h := Complex.norm_mul_exp_arg_mul_I ((regionChart W z : ℂ) - ((1 / 3 : ℝ) : ℂ))
    exact (congrArg (((1 / 3 : ℝ) : ℂ) + ·) h).trans (add_sub_cancel _ _)
  · rintro ⟨p, rfl⟩
    have : seamDist W ((regionChart W).symm ⟨_, hmem p⟩) = p.1 := by
      rw [seamDist, Homeomorph.apply_symm_apply, hnorm]
    exact ⟨by rw [this]; exact p.1.2.1, by rw [this]; exact p.1.2.2⟩

/-- The larger pair of pants is outside the circle of radius `1/6`. -/
theorem le_seamDist_inl (x : P.Q.carrier) : 1 / 6 ≤ seamDist W (pantsGlue P ρ W (.inl x)) := by
  rw [seamDist, regionChart_pantsGlue]
  exact ((mem_modelSurface_three_iff _).1 (straight P three_pos _).2).2.2

/-- The smaller pair of pants is inside the circle of radius `1/6`. -/
theorem seamDist_inr_le (y : P.Q.carrier) : seamDist W (pantsGlue P ρ W (.inr y)) ≤ 1 / 6 := by
  have e := norm_inPants_sub (straight P three_pos y) 0
  rw [Complex.ofReal_zero, sub_zero, show (1 / 3 + 0 / 6 : ℝ) = 1 / 3 by norm_num] at e
  rw [seamDist, regionChart_pantsGlue]
  change ‖inPants (straight P three_pos y) - _‖ ≤ _
  rw [e]
  linarith [(straight P three_pos y).2.1]

/-- **The first homology of the sphere with four holes comes from the two pairs of pants.** -/
theorem range_realH1Map_pantsGlue (hρ : IsRot P ρ) :
    LinearMap.range (realH1Map (pantsGlue P ρ W)) = ⊤ := by
  have hP := pathConnectedSpace_stdS three_pos P
  have hA := isPathConnected_seamAnnulus W
  have hd := continuous_seamDist W
  obtain ⟨t⟩ : Nonempty stdPLCircle := ⟨P.Q.circle.symm 1⟩
  -- a point of the seam
  set q := pantsGlue P ρ W (.inl (P.Q.param (P.Q.numbering 0) t)) with hq
  have hq' : q = pantsGlue P ρ W (.inr (P.Q.param (P.Q.numbering 0) (stdPLCircle.reflect t))) :=
    (pantsGlue_eq_iff P ρ W _ _).2 (pantsPoint_inl_param_zero P hρ t)
  have hqd : seamDist W q = 1 / 6 :=
    le_antisymm (hq' ▸ seamDist_inr_le W _) (le_seamDist_inl W _)
  have hqA : q ∈ {z | 1 / 8 < seamDist W z ∧ seamDist W z < 1 / 4} := by
    constructor <;> rw [hqd] <;> norm_num
  have hU : IsPathConnected {z | 1 / 8 < seamDist W z} := by
    have h := (isPathConnected_range ((pantsGlue P ρ W).continuous.comp continuous_inl)).union hA
      ⟨q, ⟨_, rfl⟩, hqA⟩
    convert h using 1
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨x | y, rfl⟩ := pantsGlue_surjective P ρ W z
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨hz, by linarith [seamDist_inr_le (P := P) (ρ := ρ) W y]⟩
    · rintro (⟨x, rfl⟩ | hz)
      · exact lt_of_lt_of_le (by norm_num) (le_seamDist_inl W x)
      · exact hz.1
  have hV : IsPathConnected {z | seamDist W z < 1 / 4} := by
    have h := (isPathConnected_range ((pantsGlue P ρ W).continuous.comp continuous_inr)).union hA
      ⟨q, ⟨_, hq'.symm⟩, hqA⟩
    convert h using 1
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨x | y, rfl⟩ := pantsGlue_surjective P ρ W z
      · exact .inr ⟨by linarith [le_seamDist_inl (P := P) (ρ := ρ) W x], hz⟩
      · exact .inl ⟨y, rfl⟩
    · rintro (⟨y, rfl⟩ | hz)
      · exact lt_of_le_of_lt (seamDist_inr_le W y) (by norm_num)
      · exact hz.2
  refine eq_top_iff.2 ?_
  rw [← range_realH1Map_sup_range_eq_top (isOpen_lt continuous_const hd)
    (isOpen_lt hd continuous_const) ?_ hU hV hA]
  · exact sup_le (range_inclusionMap_outer_le W) (range_inclusionMap_inner_le W)
  · refine eq_univ_of_forall fun z => ?_
    rcases le_total (seamDist W z) (1 / 6) with h | h
    · exact .inr (lt_of_le_of_lt h (by norm_num))
    · exact .inl (lt_of_lt_of_le (by norm_num) h)

end ComplementaryLemmas
