/-
The two great circles of the sphere as a diagram with two basepoints, with its analytic data.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.SphereMetric
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleCurves
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleRegions

/-!
# The sphere diagram with two basepoints

On the Riemann sphere the real circle and the unit circle cross at `1` and `-1`.  With basepoints
at `i / 2` and `-2 i`, one on each side of either circle, they form a pointed diagram of genus zero
with two basepoints.  The four points `±i / 2`, `±2 i` mark the four regions.

## Main definitions

* `FloerAnalysis.SpherePair.diagram`: the diagram.
* `FloerAnalysis.SpherePair.data`: analytic data of it, with the round metric.
-/

open scoped Manifold Topology
open Set Filter OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.SpherePair

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The identity of the sphere has injective derivative. -/
theorem injective_mfderiv_id (x : OnePoint ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : OnePoint ℂ → OnePoint ℂ) x) := by
  rw [mfderiv_id]; exact fun _ _ h => h

/-- The real curve is a smoothly embedded circle. -/
theorem isSmoothEmbedding_realCurve :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) GreatCircles.realCurve :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (OnePoint ℂ) := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id injective_mfderiv_id
    (fun _ => rfl) GreatCircles.injective_realCurve GreatCircles.contMDiff_realCurve_exp
    GreatCircles.velocity_realCurve_ne_zero

/-- The unit curve is a smoothly embedded circle. -/
theorem isSmoothEmbedding_unitCurve :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) GreatCircles.unitCurve :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (OnePoint ℂ) := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id injective_mfderiv_id
    (fun _ => rfl) GreatCircles.injective_unitCurve GreatCircles.contMDiff_unitCurve_exp
    GreatCircles.velocity_unitCurve_ne_zero

/-- At their common points the velocities of the two curves are a real basis. -/
theorem velocity_transverse {s t : Circle}
    (h : GreatCircles.realCurve s = GreatCircles.unitCurve t) :
    (starRingEnd ℂ (velocity GreatCircles.realCurve s) * velocity GreatCircles.unitCurve t).im ≠
      0 := by
  have hs : s ≠ 1 := fun hs => by
    rw [hs, GreatCircles.realCurve_one] at h
    exact OnePoint.infty_ne_coe _ h
  have hs' : (s : ℂ) ≠ 1 := fun h1 => hs (Circle.coe_eq_one.1 h1)
  rw [GreatCircles.realCurve_of_ne hs, GreatCircles.unitCurve, OnePoint.coe_eq_coe] at h
  have him : (t : ℂ).im = 0 := h ▸ GreatCircles.cayleyMap_im s
  have hre : (t : ℂ).re ≠ 0 := fun h0 => Circle.coe_ne_zero t (Complex.ext h0 him)
  have hv : velocity GreatCircles.realCurve s = -1 := by
    have hn := Circle.normSq_coe t
    rw [Complex.normSq_apply, him] at hn
    rcases mul_self_eq_one_iff.1 (show (t : ℂ).re * (t : ℂ).re = 1 by linarith) with h1 | h1
    · refine GreatCircles.velocity_realCurve_I (GreatCircles.cayleyMap_injective hs' ?_ ?_)
      · exact fun h2 => by simpa using congrArg Complex.im h2
      · rw [h, GreatCircles.cayleyMap, show (t : ℂ) = 1 from Complex.ext h1 him,
          eq_div_iff (sub_ne_zero.2 fun h2 => by simpa using congrArg Complex.im h2)]
        linear_combination -Complex.I_sq
    · refine GreatCircles.velocity_realCurve_neg_I (GreatCircles.cayleyMap_injective hs' ?_ ?_)
      · exact fun h2 => by simpa using congrArg Complex.im h2
      · rw [h, GreatCircles.cayleyMap, show (t : ℂ) = -1 from Complex.ext (by simpa using h1)
          (by simpa using him),
          eq_div_iff (sub_ne_zero.2 fun h2 => by simpa using congrArg Complex.im h2)]
        linear_combination Complex.I_sq
  rw [hv, GreatCircles.velocity_unitCurve]
  simpa using hre

/-- The union of the ranges of a family of one curve. -/
theorem iUnion_range (γ : Fin 1 → Circle → OnePoint ℂ) :
    (⋃ i, range (γ i)) = range (γ 0) :=
  iSup_unique (f := fun i => range (γ i))

/-- The two basepoints. -/
def basepoint (m : Fin 2) : OnePoint ℂ := ((regionPoint (![0, 3] m) : ℂ) : OnePoint ℂ)

/-- The sphere cut along a set with two open preconnected sides, with one basepoint on each. -/
theorem existsUnique_component {C U₀ U₁ : Set (OnePoint ℂ)} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)
    (hd : Disjoint U₀ U₁) (hc : U₀ ∪ U₁ = Cᶜ) (p₀ : IsPreconnected U₀) (p₁ : IsPreconnected U₁)
    (hw₀ : basepoint 0 ∈ U₀) (hw₁ : basepoint 1 ∈ U₁) {p : OnePoint ℂ} (hp : p ∉ C) :
    ∃! m, basepoint m ∈ connectedComponentIn Cᶜ p := by
  have hp' : p ∈ U₀ ∪ U₁ := hc ▸ hp
  have hpre : IsPreconnected (connectedComponentIn Cᶜ p) := isPreconnected_connectedComponentIn
  have hmem : p ∈ connectedComponentIn Cᶜ p := mem_connectedComponentIn hp
  have hsub : connectedComponentIn Cᶜ p ⊆ U₀ ∪ U₁ := hc ▸ connectedComponentIn_subset _ _
  rcases hp' with h | h
  · have hin : connectedComponentIn Cᶜ p ⊆ U₀ :=
      hpre.subset_left_of_subset_union h₀ h₁ hd hsub ⟨p, hmem, h⟩
    refine ⟨0, p₀.subset_connectedComponentIn h (hc ▸ subset_union_left) hw₀, fun m hm => ?_⟩
    fin_cases m
    · rfl
    · exact absurd hw₁ (disjoint_left.1 hd (hin hm))
  · have hin : connectedComponentIn Cᶜ p ⊆ U₁ :=
      hpre.subset_left_of_subset_union h₁ h₀ hd.symm (by rwa [union_comm]) ⟨p, hmem, h⟩
    refine ⟨1, p₁.subset_connectedComponentIn h (hc ▸ subset_union_right) hw₁, fun m hm => ?_⟩
    fin_cases m
    · exact absurd (hin hm) (disjoint_left.1 hd hw₀)
    · rfl

/-- The two half planes of the sphere without the real circle. -/
theorem component_real {p : OnePoint ℂ} (hp : p ∉ realCircle 0) :
    ∃! m, basepoint m ∈ connectedComponentIn (realCircle 0)ᶜ p := by
  refine existsUnique_component (U₀ := (fun v : ℂ => (v : OnePoint ℂ)) '' {v | 0 < v.im})
    (U₁ := (fun v : ℂ => (v : OnePoint ℂ)) '' {v | v.im < 0})
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im))
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const))
    ?_ ?_ ((convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ((convex_halfSpace_im_lt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ⟨_, by simp [regionPoint], rfl⟩ ⟨_, by simp [regionPoint], rfl⟩ hp
  · refine disjoint_image_of_injective OnePoint.coe_injective (disjoint_left.2 fun v h h' => ?_)
    exact lt_asymm (show 0 < v.im from h) (show v.im < 0 from h')
  · ext x
    induction x using OnePoint.rec with
    | infty => simp [infty_mem_realCircle]
    | coe v =>
      simp only [mem_union, mem_compl_iff, coe_mem_realCircle, mem_image, OnePoint.coe_eq_coe,
        exists_eq_right]
      exact ⟨fun h => h.elim (fun h => ne_of_gt h) fun h => ne_of_lt h,
        fun h => (lt_or_gt_of_ne h).symm⟩

/-- The two discs of the sphere without the unit circle. -/
theorem component_unit {p : OnePoint ℂ} (hp : p ∉ unitCircle 0) :
    ∃! m, basepoint m ∈ connectedComponentIn (unitCircle 0)ᶜ p := by
  have hin : IsOpen ((fun v : ℂ => (v : OnePoint ℂ)) '' Metric.ball 0 1) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  refine existsUnique_component (U₀ := (fun v : ℂ => (v : OnePoint ℂ)) '' Metric.ball 0 1)
    (U₁ := sphereInv '' ((fun v : ℂ => (v : OnePoint ℂ)) '' Metric.ball 0 1))
    hin (sphereInvHomeomorph.isOpenMap _ hin)
    ?_ ?_ ((convex_ball (0 : ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _
      continuous_sphereInv.continuousOn)
    ⟨_, mem_ball_zero_iff.2 (show ‖regionPoint (![0, 3] 0)‖ < 1 by norm_num [regionPoint]), rfl⟩
    ⟨_, ⟨(regionPoint (![0, 3] 1))⁻¹, mem_ball_zero_iff.2
      (show ‖(regionPoint (![0, 3] 1))⁻¹‖ < 1 by
        rw [show regionPoint (![0, 3] 1) = -(2 * Complex.I) from rfl]; norm_num), rfl⟩, by
        show sphereInv _ = basepoint 1
        rw [sphereInv_coe_of_ne (inv_ne_zero (by simp [regionPoint])), inv_inv]
        rfl⟩ hp
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨_, ⟨u, hu, rfl⟩, he⟩
    by_cases hu0 : u = 0
    · subst hu0
      exact OnePoint.infty_ne_coe v (sphereInv_zero.symm.trans he)
    · rw [sphereInv_coe_of_ne hu0, OnePoint.coe_eq_coe] at he
      subst he
      rw [mem_ball_zero_iff] at hu hv
      rw [norm_inv] at hv
      have := norm_pos_iff.2 hu0
      rw [inv_lt_one₀ this] at hv
      linarith
  · ext x
    induction x using OnePoint.rec with
    | infty =>
      simp only [mem_union, mem_compl_iff, infty_notMem_unitCircle, not_false_iff, iff_true]
      exact Or.inr ⟨_, ⟨0, Metric.mem_ball_self one_pos, rfl⟩, sphereInv_zero⟩
    | coe v =>
      simp only [mem_union, mem_compl_iff, coe_mem_unitCircle]
      constructor
      · rintro (⟨u, hu, he⟩ | ⟨_, ⟨u, hu, rfl⟩, he⟩)
        · obtain rfl := OnePoint.coe_injective he
          exact (mem_ball_zero_iff.1 hu).ne
        · by_cases hu0 : u = 0
          · subst hu0
            exact absurd (sphereInv_zero.symm.trans he) (OnePoint.infty_ne_coe v)
          · rw [sphereInv_coe_of_ne hu0, OnePoint.coe_eq_coe] at he
            subst he
            rw [norm_inv, inv_eq_one]
            exact (mem_ball_zero_iff.1 hu).ne
      · intro h
        rcases lt_or_gt_of_ne h with h | h
        · exact Or.inl ⟨v, mem_ball_zero_iff.2 h, rfl⟩
        · have hv : v ≠ 0 := fun h0 => by simp [h0] at h; linarith
          exact Or.inr ⟨_, ⟨v⁻¹, mem_ball_zero_iff.2 (by
            rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h), rfl⟩, by
            rw [sphereInv_coe_of_ne (inv_ne_zero hv), inv_inv]⟩

/-- The pointed diagram of the two great circles with basepoints `i / 2` and `-2 i`. -/
def diagram : PointedDiagram where
  genus := 0
  k := 2
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := OnePoint ℂ
  topology := inferInstance
  chartedSpace := sphereChartedSpace
  riemannSurface := sphere_riemannSurface
  nonemptySurface := inferInstance
  isOfType := Surface.isOfType_onePoint_complex
  lower _ := GreatCircles.realCurve
  upper _ := GreatCircles.unitCurve
  w := basepoint
  lower_isSmoothEmbedding _ := isSmoothEmbedding_realCurve
  upper_isSmoothEmbedding _ := isSmoothEmbedding_unitCurve
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse _ _ s t h := velocity_transverse h
  w_injective := by
    intro m n h
    have h' : regionPoint (![0, 3] m) = regionPoint (![0, 3] n) := OnePoint.coe_injective h
    have h0 : regionPoint (![0, 3] 0) = Complex.I / 2 := rfl
    have h1 : regionPoint (![0, 3] 1) = -(2 * Complex.I) := rfl
    fin_cases m <;> fin_cases n <;> first
      | rfl
      | (have h2 := congrArg Complex.im h'
         simp only [Fin.zero_eta, Fin.mk_one, h0, h1] at h2
         norm_num at h2)
  w_notMem m := by
    rw [iUnion_range, iUnion_range, GreatCircles.range_realCurve, GreatCircles.range_unitCurve,
      mem_union, basepoint, coe_mem_realCircle, coe_mem_unitCircle]
    exact fun h => h.elim (im_regionPoint_ne_zero _) (norm_regionPoint_ne_one _)
  lower_component p hp := by
    rw [iUnion_range, GreatCircles.range_realCurve] at hp ⊢
    exact component_real hp
  upper_component p hp := by
    rw [iUnion_range, GreatCircles.range_unitCurve] at hp ⊢
    exact component_unit hp

/-- The four reference points, one in each region. -/
def marked : Set (OnePoint ℂ) := range fun i => ((regionPoint i : ℂ) : OnePoint ℂ)

/-- The circles of the diagram, as sets. -/
theorem curves_eq : (Set.range ∘ diagram.lower) = realCircle ∧
    (Set.range ∘ diagram.upper) = unitCircle :=
  ⟨funext fun _ => GreatCircles.range_realCurve,
    funext fun _ => GreatCircles.range_unitCurve⟩

/-- The complement of the circles is that of the two great circles. -/
theorem compl_curves_eq :
    (⋃ k, realCircle k ∪ unitCircle k)ᶜ = GreatCircles.offCircles := by
  rw [GreatCircles.offCircles, iUnion_union_distrib, iUnion_unitCircle,
    show (⋃ k, realCircle k) = realCircle 0 from (iSup_unique (f := realCircle)).trans rfl,
    Set.compl_eq_univ_sdiff]

/-- The small discs about the four reference points. -/
def neighbourhood : Set (SymmetricProductSpace (OnePoint ℂ) 1) :=
  SymmetricProductSpace.mk '' {p | ∃ i, p 0 ∈
    (fun v : ℂ => (v : OnePoint ℂ)) '' Metric.ball (regionPoint i) (1 / 4)}

/-- The discs of radius `1/4` about the reference points are off both circles. -/
theorem closedBall_off (i : Fin 4) {v : ℂ} (hv : v ∈ Metric.closedBall (regionPoint i) (1 / 4)) :
    v.im ≠ 0 ∧ ‖v‖ ≠ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  have h1 := abs_le.1 ((Complex.abs_im_le_norm _).trans hv)
  have h2 := abs_le.1 ((abs_norm_sub_norm_le v (regionPoint i)).trans hv)
  fin_cases i <;> simp [regionPoint] at h1 h2 <;> norm_num at h1 h2 <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

/-- Every region contains one of the four reference points. -/
theorem meetsEveryRegion : MeetsEveryRegion realCircle unitCircle marked := by
  intro x hx
  have hx' : x ∈ GreatCircles.offCircles := compl_curves_eq ▸ hx
  rw [← GreatCircles.iUnion_sphereRegion, mem_iUnion] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine ⟨_, ⟨i, rfl⟩, ?_⟩
  rw [compl_curves_eq, GreatCircles.connectedComponentIn_offCircles hi]
  exact ⟨regionPoint i, ⟨im_regionPoint_ne_zero i, norm_regionPoint_ne_one i,
    sameRegion_regionPoint_iff.2 rfl⟩, rfl⟩

/-- On the first symmetric product the quotient map is a bijection. -/
theorem mk_injective : Function.Injective
    (SymmetricProductSpace.mk : (Fin 1 → OnePoint ℂ) → SymmetricProductSpace (OnePoint ℂ) 1) :=
  TorusModel.mk_injective

/-- The closure of the discs is off both tori. -/
theorem disjoint_closure_neighbourhood :
    Disjoint (closure neighbourhood) (torus realCircle ∪ torus unitCircle) := by
  have hK : IsClosed ((SymmetricProductSpace.mk : (Fin 1 → OnePoint ℂ) → _) '' {p | ∃ i, p 0 ∈
      (fun v : ℂ => (v : OnePoint ℂ)) '' Metric.closedBall (regionPoint i) (1 / 4)}) := by
    refine (IsCompact.image ?_ SymmetricProductSpace.mk.continuous).isClosed
    refine IsClosed.isCompact ?_
    have hU : IsClosed (⋃ i, (fun v : ℂ => (v : OnePoint ℂ)) ''
        Metric.closedBall (regionPoint i) (1 / 4)) :=
      isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    convert hU.preimage (continuous_apply (A := fun _ : Fin 1 => OnePoint ℂ) (0 : Fin 1))
      using 1
    ext p
    exact mem_iUnion.symm
  refine Disjoint.mono_left (closure_minimal ?_ hK) (disjoint_left.2 ?_)
  · rintro _ ⟨p, ⟨i, hi⟩, rfl⟩
    exact ⟨p, ⟨i, image_mono Metric.ball_subset_closedBall hi⟩, rfl⟩
  rintro _ ⟨p, ⟨i, v, hv, hvp⟩, rfl⟩ hT
  obtain ⟨h1, h2⟩ := closedBall_off i hv
  rcases hT with ⟨r, hr, he⟩ | ⟨r, hr, he⟩ <;> obtain rfl := mk_injective he
  · have h := hr 0
    rw [← hvp, coe_mem_realCircle] at h
    exact h1 h
  · have h := hr 0
    rw [← hvp, coe_mem_unitCircle] at h
    exact h2 h

/-- The data for nearly symmetric structures. -/
theorem data_conditions : IsNearlySymmetric.Data
    (SymmetricProductSpace.mk : (Fin 1 → OnePoint ℂ) → _) realCircle unitCircle marked neighbourhood
    SphereMetric.roundMetric := by
  refine ⟨finite_range _, disjoint_left.2 ?_, ?_, ?_, ?_,
    disjoint_closure_neighbourhood.mono_left subset_closure, SphereMetric.roundMetric_mul_I⟩
  · rintro _ ⟨i, rfl⟩ h
    obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
    · exact im_regionPoint_ne_zero i (coe_mem_realCircle.1 hk)
    · exact norm_regionPoint_ne_one i (coe_mem_unitCircle.1 hk)
  · refine SymmetricProductSpace.isOpenMap_mk _ ?_
    have hU : IsOpen (⋃ i, (fun v : ℂ => (v : OnePoint ℂ)) ''
        Metric.ball (regionPoint i) (1 / 4)) :=
      isOpen_iUnion fun i => OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    convert hU.preimage (continuous_apply (A := fun _ : Fin 1 => OnePoint ℂ) (0 : Fin 1))
      using 1
    ext p
    exact mem_iUnion.symm
  · rintro _ ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro _ ⟨p, ⟨k, i, hi⟩, rfl⟩
    rw [Subsingleton.elim k 0] at hi
    exact ⟨p, ⟨i, regionPoint i, Metric.mem_ball_self (by norm_num), hi⟩, rfl⟩

/-- The analytic data with the four marked points and the round metric. -/
def data : AnalyticData diagram where
  marked := marked
  nearDiagonal := neighbourhood
  metric := SphereMetric.roundMetric
  isData := by
    rw [curves_eq.1, curves_eq.2]
    exact data_conditions
  meetsEveryRegion := by
    rw [curves_eq.1, curves_eq.2]
    exact meetsEveryRegion
  disjoint_closure := by
    rw [curves_eq.1, curves_eq.2]
    exact disjoint_closure_neighbourhood
  w_mem m := ⟨![0, 3] m, rfl⟩

end FloerAnalysis.SpherePair
