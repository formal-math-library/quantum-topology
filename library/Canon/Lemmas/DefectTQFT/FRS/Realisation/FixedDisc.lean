/-
Discs on which the embedding of a model rests.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.PushedDisc

/-!
# Clean cuts of fixed discs

At the circle of a disc which the embedding of a model fixes pointwise its differential is the
identity.  So a set and its image cross the circle with the same directions.

## Main results

* `DefectTQFT.FRS.Model.cutsCleanly_of_fixed`: the image of a clean cut cuts cleanly.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Function
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Model

/-- A map which is the identity on a closed ball has the identity as differential at each point of
it at which it is differentiable. -/
theorem fderiv_eq_id_of_eqOn_closedBall {c a : Net.Plane} {R : ℝ} (hR : 0 < R)
    (ha : a ∈ closedBall c R) {f : Net.Plane → Net.Plane} (hf : DifferentiableAt ℝ f a)
    (he : ∀ᶠ z in 𝓝[closedBall c R] a, f z = z) :
    fderiv ℝ f a = ContinuousLinearMap.id ℝ Net.Plane := by
  have hu : UniqueDiffWithinAt ℝ (closedBall c R) a :=
    uniqueDiffWithinAt_convex (convex_closedBall c R)
      ((nonempty_ball.2 hR).mono (interior_maximal ball_subset_closedBall isOpen_ball))
      (subset_closure ha)
  exact hu.eq hf.hasFDerivAt.hasFDerivWithinAt
    ((hasFDerivWithinAt_id a _).congr_of_eventuallyEq he (he.self_of_nhdsWithin ha))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (P : Model D)

/-- **Images cut fixed discs as cleanly.** If the embedding fixes an interior disc pointwise and
near its circle `T` is the image of a set which cuts it cleanly, so does `T`. -/
theorem cutsCleanly_of_fixed {W : Net.Disc X.carrier} {G T : Set X.carrier}
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) (hfix : ∀ x ∈ W.carrier, P.push x = x)
    (h : Net.CutsCleanly ∅ G W) (hnear : ∀ x ∈ W.rim, ∀ᶠ y in 𝓝 x, P.push y ∈ T ↔ y ∈ G) :
    Net.CutsCleanly ∅ T W := by
  have hrim : ∀ x ∈ W.rim, P.push x = x := fun x hx => hfix x (W.rim_subset_carrier hx)
  have hTG : T ∩ W.rim = G ∩ W.rim := by
    ext x
    refine and_congr_left fun hx => ?_
    have := (hnear x hx).self_of_nhds
    rwa [hrim x hx] at this
  refine ⟨hTG ▸ h.finite, fun _ _ => notMem_empty _, fun p hp => ?_⟩
  have hpW : p ∈ W.rim := hp.2
  have hpi : p ∈ (𝓡∂ 2).interior X.carrier := hW (W.rim_subset_carrier hpW)
  obtain ⟨E, θ, hEc, hEp, hstar, hout, hin⟩ := h.crossing p (hTG ▸ hp)
  obtain ⟨Φ, hΦs, hΦ, -⟩ := P.exists_pushPartialHomeomorph
  have hco : E.coord = W.coord := by rw [Net.Disc.coord, Net.Disc.coord, hEc]
  have hint : IsOpen ((𝓡∂ 2).interior X.carrier) :=
    ModelWithCorners.isOpen_interior (I := 𝓡∂ 2) (n := ∞) (by simp)
  -- a small disc around the crossing, with its image in the chart
  obtain ⟨w, hw, hwE, hsub⟩ := E.exists_shrink_subset
    (U := ((𝓡∂ 2).interior X.carrier ∩ W.chart.source) ∩
      (P.push ⁻¹' W.chart.source ∩ {y | P.push y ∈ T ↔ y ∈ G}))
    (hEp.symm ▸ inter_mem ((hint.inter W.chart.open_source).mem_nhds ⟨hpi, hpW.1⟩)
      (inter_mem (P.continuous_push.continuousAt.preimage_mem_nhds
        (W.chart.open_source.mem_nhds (by rw [hrim p hpW]; exact hpW.1))) (hnear p hpW)))
  have hs := hstar.shrink hw hwE
  set E₁ := E.shrink w hw hwE with hE₁
  have hE₁c : E₁.coord = W.coord := hco
  have hE₁p : E₁.centrePt = p := hEp
  have hmem := fun y (hy : y ∈ E₁.carrier) => hsub w hw hwE le_rfl hy
  set φ : Net.Plane → Net.Plane := fun z => W.coord (P.push (W.coord.symm z)) with hφ
  set γ : Fin 2 → ℝ → Net.Plane := fun j ρ => φ (Net.polar E₁.centre ρ (θ j ρ)) with hγ
  have hray : ∀ j, ∀ ρ ∈ Icc 0 w,
      E₁.coord.symm (Net.polar E₁.centre ρ (θ j ρ)) ∈ G ∩ E₁.carrier ∧
        W.coord (E₁.coord.symm (Net.polar E₁.centre ρ (θ j ρ))) =
          Net.polar E₁.centre ρ (θ j ρ) := fun j ρ hρ => by
    have hm : Net.polar E₁.centre ρ (θ j ρ) ∈ Net.rays E₁.centre θ w :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, hρ, rfl⟩)
    refine ⟨by rw [hs.inter_carrier_eq]; exact mem_image_of_mem _ hm, ?_⟩
    rw [← hE₁c]
    exact E₁.coord.right_inv
      (E₁.mem_target (Net.rays_subset_closedBall _ _ hw.le hm) (hs.rays_subset_upper hm))
  have ha : W.coord p = E₁.centre := by rw [← hE₁c, ← hE₁p]; exact E₁.coord_centrePt
  -- the map in the coordinates is smooth on the interior and fixes the disc
  have htgt : ∀ y ∈ (𝓡∂ 2).interior X.carrier, y ∈ W.chart.source →
      W.coord.target ∈ 𝓝 (W.coord y) := fun y hyi hys => by
    have h0 : 0 < W.coord y 0 := (W.coord_nonneg hys).lt_of_ne fun e =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hyi
        ((Net.isBoundaryPoint_iff_zero W.chart hys).2 e.symm)
    have hr : range (𝓡∂ 2) ∈ 𝓝 (W.coord y) := by
      rw [Net.range_model]
      exact mem_of_superset ((isOpen_lt (continuous_const (y := (0 : ℝ)))
        (by fun_prop : Continuous fun z : Net.Plane => z 0)).mem_nhds h0) fun z (hz : (0 : ℝ) < z 0) => (hz.le : 0 ≤ z 0)
    have := W.chart.extend_target_mem_nhdsWithin (I := 𝓡∂ 2) hys
    have e : 𝓝[range (𝓡∂ 2)] W.chart.extend (𝓡∂ 2) y = 𝓝 (W.chart.extend (𝓡∂ 2) y) :=
      nhdsWithin_eq_nhds.2 hr
    rwa [e] at this
  have hsm : ∀ y ∈ E₁.carrier, ContDiffAt ℝ ∞ φ (W.coord y) := fun y hy => by
    obtain ⟨⟨hyi, hys⟩, hyp, -⟩ := hmem y hy
    have he : W.coord.symm (W.coord y) = y := W.coord.left_inv (by rwa [W.coord_source])
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ W.coord.symm (W.coord y) :=
      ((contMDiffOn_extend_symm W.chart_mem).mono W.chart.extend_target'.subset).contMDiffAt
        (htgt y hyi hys)
    exact (((W.chart.contMDiffAt_extend W.chart_mem hyp).comp y
      (P.contMDiff_push y)).comp_of_eq h1 he).contDiffAt
  have hpE : p ∈ E₁.carrier := hE₁p ▸ E₁.openPart_subset_carrier E₁.centrePt_mem_openPart
  have hD : fderiv ℝ φ E₁.centre = ContinuousLinearMap.id ℝ Net.Plane := by
    refine fderiv_eq_id_of_eqOn_closedBall W.radius_pos
      (ha ▸ sphere_subset_closedBall hpW.2) (ha ▸ ((hsm p hpE).differentiableAt (by simp))) ?_
    filter_upwards [nhdsWithin_le_nhds (ha ▸ htgt p hpi hpW.1), self_mem_nhdsWithin] with z hz hzR
    have hzc : W.coord.symm z ∈ W.carrier :=
      ⟨W.coord_source ▸ W.coord.map_target hz, by rw [mem_preimage, W.coord.right_inv hz]; exact hzR⟩
    show W.coord (P.push (W.coord.symm z)) = z
    rw [hfix _ hzc, W.coord.right_inv hz]
  have hin₁ : ∀ j, ∀ ρ ∈ Icc 0 w, Net.polar E₁.centre ρ (θ j ρ) ∈
      {z | ContDiffAt ℝ ∞ φ z} := fun j ρ hρ => by
    rw [← (hray j ρ hρ).2]
    exact hsm _ (hray j ρ hρ).1.2
  have hder : ∀ j, derivWithin (γ j) (Icc 0 w) 0 = Net.dir (θ j 0) := fun j => by
    have h1 : HasDerivWithinAt (fun σ => Net.polar E₁.centre σ (θ j σ)) (Net.dir (θ j 0))
        (Icc 0 w) 0 := by
      have h2 : HasDerivWithinAt (fun σ => Net.dir (θ j σ))
          (derivWithin (θ j) (Icc 0 w) 0 • Net.dir (θ j 0 + Real.pi / 2)) (Icc 0 w) 0 := by
        have hsm : ContDiffOn ℝ ∞ (θ j) (Icc 0 w) := hs.smooth j
        have h3 := (Net.hasDerivAt_dir_comp (hasDerivAt_id (θ j 0))).scomp_hasDerivWithinAt 0
          ((hsm.differentiableOn (by simp) 0 (left_mem_Icc.2 hw.le)).hasDerivWithinAt)
        simpa [Function.comp_def] using h3
      have h4 := ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 w)).smul h2).const_add E₁.centre
      simpa [Net.polar] using h4
    refine (HasFDerivAt.comp_hasDerivWithinAt (l := φ) 0
      (l' := ContinuousLinearMap.id ℝ Net.Plane) ?_ h1).derivWithin
      (uniqueDiffOn_Icc hw 0 (left_mem_Icc.2 hw.le))
    rw [Net.polar_zero, ← hD]
    exact ((ha ▸ hsm p hpE).differentiableAt (by simp)).hasFDerivAt
  have hone : ∀ j, ‖derivWithin (γ j) (Icc 0 w) 0‖ = 1 := fun j => by
    rw [hder, Net.norm_dir]
  -- the images of the rays
  have hU : P.push '' E₁.openPart ∈ 𝓝 p := by
    have ho : IsOpen (Φ '' E₁.openPart) := Φ.isOpen_image_of_subset_source E₁.isOpen_openPart
      fun y hy => hΦs ▸ (hmem y (E₁.openPart_subset_carrier hy)).1.1
    refine (hΦ ▸ ho).mem_nhds ⟨p, hE₁p ▸ E₁.centrePt_mem_openPart, hrim p hpW⟩
  obtain ⟨θ', r₀, hr₀, hr₀E, hθ0, hstar'⟩ := Net.exists_star_of_curves E₁ (γ := γ) two_pos hw
    (fun j => by
      show φ (Net.polar E₁.centre 0 (θ j 0)) = E₁.centre
      rw [Net.polar_zero, ← ha, hφ]
      show W.coord (P.push (W.coord.symm (W.coord p))) = W.coord p
      rw [W.coord.left_inv (by rw [W.coord_source]; exact hpW.1), hrim p hpW])
    (fun j ρ hρ => ContDiffAt.comp_contDiffWithinAt (g := φ)
      (f := fun ρ => Net.polar E₁.centre ρ (θ j ρ)) ρ (hin₁ j ρ hρ)
      (Net.contDiffOn_polar (hs.smooth j) _ ρ hρ))
    (fun j e => by simpa [e] using hone j)
    (fun j i c hc e => by
      have hc1 : c = 1 := by
        have := congrArg norm e
        rw [hone, norm_smul, hone, Real.norm_eq_abs, abs_of_pos hc, mul_one] at this
        exact this.symm
      rw [hc1, one_smul, hder, hder] at e
      exact hs.separated 0 (left_mem_Icc.2 hw.le) e)
    (fun j ρ hρ e => by
      obtain ⟨⟨-, hy⟩, hye⟩ := hray j ρ ⟨hρ.1.le, hρ.2⟩
      obtain ⟨⟨-, hys⟩, hyp, -⟩ := hmem _ hy
      set y := E₁.coord.symm (Net.polar E₁.centre ρ (θ j ρ)) with hydef
      have e' : W.coord (P.push y) = W.coord p := by
        rw [ha, ← e, hydef, hE₁c]
      have := W.coord.injOn (by rw [W.coord_source]; exact hyp)
        (by rw [W.coord_source]; exact hpW.1) e'
      rw [← hrim p hpW] at this
      rw [P.injective_push this, ha] at hye
      have h3 := Net.dist_polar E₁.centre ρ (θ j ρ)
      rw [← hye, dist_self, abs_of_pos hρ.1] at h3
      linarith [hρ.1])
    (fun j ρ hρ => by
      obtain ⟨⟨-, hy⟩, -⟩ := hray j ρ hρ
      exact W.coord_nonneg (hE₁c ▸ (hmem _ hy).2.1))
    (G := T) (hE₁p.symm ▸ hU) fun y hy => by
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
      have hzc := E₁.openPart_subset_carrier hz
      obtain ⟨⟨-, hzs⟩, hzp, hiff⟩ := hmem z hzc
      have hiff : P.push z ∈ T ↔ z ∈ G := hiff
      rw [hiff]
      constructor
      · intro hzG
        have hr := (hs.mem_iff hzc).1 hzG
        obtain ⟨j, ρ, hρ, hzr⟩ : ∃ j, ∃ ρ ∈ Icc 0 w, E₁.coord z = Net.polar E₁.centre ρ (θ j ρ) := by
          rcases mem_insert_iff.1 hr with hr | hr
          · exact ⟨0, 0, left_mem_Icc.2 hw.le, by rw [hr, Net.polar_zero]⟩
          · obtain ⟨j, ρ, hρ, e⟩ := mem_iUnion.1 hr
            exact ⟨j, ρ, hρ, e.symm⟩
        refine ⟨j, ρ, hρ, ?_⟩
        show E₁.coord (P.push z) = φ _
        rw [← hzr, hE₁c, hφ]
        show W.coord (P.push z) = W.coord (P.push (W.coord.symm (W.coord z)))
        rw [W.coord.left_inv (by rwa [W.coord_source])]
      · rintro ⟨j, ρ, hρ, e⟩
        obtain ⟨⟨hyG, hy⟩, -⟩ := hray j ρ hρ
        obtain ⟨-, hyp, -⟩ := hmem _ hy
        have e' : W.coord (P.push z) =
            W.coord (P.push (E₁.coord.symm (Net.polar E₁.centre ρ (θ j ρ)))) := by
          rw [← hE₁c, e, hE₁c]
        rwa [P.injective_push (W.coord.injOn (by rw [W.coord_source]; exact hzp)
          (by rw [W.coord_source]; exact hyp) e')]
  have hdir : ∀ j, Net.dir (θ' j 0) = Net.dir (θ j 0) := fun j => by
    have := hθ0 j
    rwa [hone, one_smul, hder] at this
  refine ⟨E₁.shrink r₀ hr₀ hr₀E, θ', hEc, hE₁p, hstar' r₀ hr₀ hr₀E le_rfl, ?_, ?_⟩
  · rw [hdir]; exact hout
  · rw [hdir]; exact hin

end DefectTQFT.FRS.Model

end
