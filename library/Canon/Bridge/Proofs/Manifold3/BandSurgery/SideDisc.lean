/-
A singular disc on one side of a surface after surgery along a band that shortcuts it.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Deform
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Push
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Rim
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The side disc of a surgery along a band

If the axis of the band is homotopic in the manifold into a π₁-injective surface, the loop over
the half tube and back along the surgered surface bounds a singular disc on the positive side: it
is null in the complement of the old surface, and that retracts out of the tube. The loop turns
once under the crossing map.

## Main results

* `Canon.SlabBand.exists_sideDisc`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

open BandModel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {S : Set M}

namespace SlabBand

variable (B : SlabBand S)

/-- The point above an end of the axis at squared distance three quarters. -/
def highPoint (x : ℝ) : M :=
  B.chart.symm ⟨point x (3 / 4) 0, point_apply_zero_nonneg _ _ _⟩

theorem raiseBand_coord_foot (x : ℝ) :
    raiseBand (3 / 4) !₂[(0 : ℝ), x, 0] = ⟨point x (3 / 4) 0, point_apply_zero_nonneg _ _ _⟩ := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [raiseBand, point]
  positivity

omit [T2Space M] in
/-- A path over the half tube. -/
theorem exists_bandPath : ∃ p : C(I, M), p 0 = B.highPoint 0 ∧ p 1 = B.highPoint 1 ∧
    ∀ t, p t ∈ B.surface ∧ p t ∈ B.chart.source ∧ B.coord (p t) 1 ∈ Icc (0 : ℝ) 1 ∧
      BandModel.radiusSq (B.coord (p t)) ≤ 3 / 4 ∧ B.coord (p t) 2 = 0 := by
  obtain ⟨φ, hφ⟩ := exists_surface_homeomorph B.margin_pos B.margin_lt
  let par : I → Ioo (-(3 / 4) : ℝ) (3 / 4) × Icc (-1 : ℝ) 1 := fun t =>
    (⟨-(5 / 8) + 5 / 4 * t, by constructor <;> linarith [t.2.1, t.2.2]⟩, ⟨0, by norm_num⟩)
  let q : I → BandModel.surface B.margin := fun t => φ.symm (par t)
  have hq : ∀ t, length (q t).1.1 = -(5 / 8) + 5 / 4 * t ∧ (q t).1.1 2 = 0 := fun t => by
    obtain ⟨h1, h2⟩ := hφ (q t)
    simp only [q, φ.apply_symm_apply] at h1 h2
    refine ⟨h1.symm, ?_⟩
    have h3 : (q t).1.1 2 / √(BandModel.radiusSq (q t).1.1) = 0 := h2.symm
    refine (div_eq_zero_iff.1 h3).resolve_right ?_
    exact (Real.sqrt_pos.2 (radiusSq_pos_of_fn_eq_zero B.margin_pos B.margin_lt (q t).2.2.2)).ne'
  have htar : ∀ p : BandModel.surface B.margin, (p : EuclideanHalfSpace 3) ∈ B.chart.target :=
    fun p => B.target_eq.ge ⟨p.2.1, p.2.2.1⟩
  have hqc : Continuous q := φ.symm.continuous.comp (by fun_prop)
  refine ⟨⟨fun t => B.chart.symm (q t), B.chart.continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp hqc) fun t => htar _⟩, ?_, ?_, fun t => ?_⟩
  iterate 2
    · refine congrArg B.chart.symm ?_
      let e : ∀ x : ℝ, x = 0 ∨ x = 1 → BandModel.surface B.margin := fun x hx =>
        ⟨⟨point x (3 / 4) 0, point_apply_zero_nonneg _ _ _⟩, by
          rcases hx with rfl | rfl <;> constructor <;> simp <;> linarith [B.margin_pos],
          by rw [radiusSq_point (by norm_num) (by norm_num)]; norm_num,
          (fn_eq_zero_iff B.margin_pos B.margin_lt).2 (.inl ⟨by simpa using hx, by
            rw [radiusSq_point (by norm_num) (by norm_num)]; norm_num⟩)⟩
      have he : ∀ x hx, φ (e x hx) = (⟨-(5 / 8) + 5 / 4 * x, by
          rcases hx with rfl | rfl <;> norm_num⟩, ⟨0, by norm_num⟩) := fun x hx => by
        obtain ⟨h1, h2⟩ := hφ (e x hx)
        refine Prod.ext (Subtype.ext (h1.trans ?_)) (Subtype.ext (h2.trans ?_))
        · show length (point x (3 / 4) 0) = _
          rw [length, radiusSq_point (by norm_num) (by norm_num), point_apply_one]
          rcases hx with rfl | rfl <;> norm_num
        · simp [e, point]
      first
        | exact congrArg Subtype.val ((congrArg φ.symm (he 0 (.inl rfl)).symm).trans
            (φ.symm_apply_apply (e 0 (.inl rfl))))
        | exact congrArg Subtype.val ((congrArg φ.symm (he 1 (.inr rfl)).symm).trans
            (φ.symm_apply_apply (e 1 (.inr rfl))))
  have hs := B.chart.map_target (htar (q t))
  have hco : B.coord (B.chart.symm (q t)) = (q t).1.1 :=
    congrArg Subtype.val (B.chart.right_inv (htar (q t)))
  refine ⟨(B.mem_surface_iff_of_source hs).2 (by rw [B.chart.right_inv (htar _)]; exact (q t).2),
    hs, ?_, ?_, ?_⟩ <;> show _ <;> simp only [ContinuousMap.coe_mk, hco]
  · exact mem_Icc_of_fn_eq_zero B.margin_pos B.margin_lt (q t).2.2.2
  · rcases length_cases B.margin_pos B.margin_lt (q t).2.2.2 with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
    · rw [(hq t).1] at e
      linarith [t.2.1]
    · rw [(hq t).1] at e
      linarith [t.2.2]
    · linarith
  · exact (hq t).2

/-- A loop over the half tube and back outside the core turns once. -/
theorem not_nullhomotopic_crossing_circleCurve {a b : B.surface} (p : Path a b) (q : Path b a)
    (hp : ∀ t, (p t : M) ∈ B.chart.source) (h0 : B.coord a 1 = 0) (h1 : B.coord b 1 = 1)
    (hq : ∀ t, (q t : M) ∈ S) : ¬ (B.crossing.comp (p.trans q).circleCurve).Nullhomotopic := by
  intro hn
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_nullhomotopic _ hn
  have hturn : ∀ t : I, L (Circle.exp (2 * π * t)) = L (Circle.exp (2 * π * t)) := fun t => rfl
  have hcross : ∀ t, B.crossing (p t) = Circle.exp (2 * π * crossStep (B.coord (p t) 1)) :=
    fun t => B.crossing_apply_of_source (hp t)
  let T : I → ℝ := fun t => L (Circle.exp (2 * π * t))
  have hT : ∀ t, Circle.exp (T t) = B.crossing ((p.trans q) t) := fun t => by
    rw [hL]
    exact congrArg B.crossing (Path.circleCurve_exp _ t)
  let half : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  let half' : I → I := fun t => ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  have hTc : Continuous T := L.continuous.comp (by fun_prop)
  have e1 := NormalSurfaces.Haken.Hierarchy.sub_eq_sub_of_circleExp_eqOn (s := univ)
    (θ := fun t => T (half t)) (η := fun t => 2 * π * crossStep (B.coord (p t) 1))
    isPreconnected_univ (hTc.comp (by fun_prop)).continuousOn
    (by
      refine (Continuous.mul (by fun_prop) (continuous_crossStep.comp ?_)).continuousOn
      exact (show Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 1 by fun_prop).comp
        (continuous_subtype_val.comp (B.chart.continuousOn.comp_continuous
          (continuous_subtype_val.comp p.continuous) hp)))
    (fun t _ => by
      rw [hT, ← hcross, Path.trans_apply, dif_pos (show ((half t : I) : ℝ) ≤ 1 / 2 by
        show (t : ℝ) / 2 ≤ _; linarith [t.2.2])]
      exact congrArg (fun r => B.crossing (p r)) (Subtype.ext (by show 2 * ((t : ℝ) / 2) = t; ring)))
    (mem_univ (0 : I)) (mem_univ (1 : I))
  have e2 := NormalSurfaces.Haken.Hierarchy.sub_eq_sub_of_circleExp_eqOn (s := univ)
    (θ := fun t => T (half' t)) (η := fun _ => (0 : ℝ))
    isPreconnected_univ (hTc.comp (by fun_prop)).continuousOn continuousOn_const
    (fun t _ => by
      rw [hT, Circle.exp_zero]
      refine B.crossing_of_mem ?_
      rw [Path.trans_apply]
      split_ifs with ht
      · have ht' : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := ht
        rw [show (⟨2 * ((half' t : I) : ℝ), _⟩ : I) = 1 from Subtype.ext (show 2 * (((t : ℝ) + 1) / 2)
          = 1 by linarith [t.2.1]), p.target, ← q.source]
        exact hq 0
      · exact hq _)
    (mem_univ (0 : I)) (mem_univ (1 : I))
  simp only [p.source, p.target, h0, h1, crossStep_zero, crossStep_one] at e1
  have a0 : half 0 = 0 := Subtype.ext (by simp [half])
  have a1 : half' 1 = 1 := Subtype.ext (by norm_num [half'])
  have am : half' 0 = half 1 := Subtype.ext (by simp [half, half'])
  have hper : T 1 = T 0 := by simp [T]
  rw [a0] at e1
  rw [a1, am, hper] at e2
  linarith [Real.pi_pos]

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

include B in
omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The complement of a π₁-injective surface with a slab is π₁-injective. -/
theorem isPi1Injective_compl_surface (hS : IsClosed S) (hinj : IsPi1Injective S) :
    IsPi1Injective Sᶜ := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let C : TwoSidedCut M :=
    { surface := S
      collar := fun p => B.slab (p.1, φ p.2)
      isCompact := hS.isCompact
      isOpenEmbedding := B.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap φ.isOpenEmbedding)
      collar_zero := fun s => by
        rw [show φ 0 = ⟨0, by norm_num⟩ from Subtype.ext (by simp [φ, orderIsoIooNegOneOne, Set.codRestrict])]
        exact B.slab_zero s }
  exact C.isPi1Injective_compl
    ⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩ hinj

/-- **The side disc.** If the axis is homotopic into the π₁-injective surface, a singular disc on
the positive side of the surgered surface has a rim that is not null under the crossing map. -/
theorem exists_sideDisc (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (τ : Path (B.foot₁ : M) B.foot₀) (hτ : ∀ t, τ t ∈ S)
    (hnull : ((B.axis.map continuous_subtype_val).trans τ).Homotopic (Path.refl _)) :
    ∃ (W : Set M) (H : M → ℝ), IsOpen W ∧ W ⊆ (𝓡∂ 3).interior M ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H W ∧
      {x ∈ W | H x = 0} = B.surface ∩ (𝓡∂ 3).interior M ∧
      (∀ x ∈ B.surface ∩ (𝓡∂ 3).interior M, ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ)) ∧
      ∃ (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M))
        (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B.surface)),
        (∀ z, F z ∈ W ∧ 0 ≤ H (F z)) ∧ (∀ z, (R z : M) = F ⟨z, sphere_subset_closedBall z.2⟩) ∧
        ¬ (B.crossing.comp R).Nullhomotopic := by
  classical
  have hF := B.isSmoothTwoSidedSurface_surface hS.1
  obtain ⟨Rad, -, -, hRiff⟩ := exists_radius B.margin_pos B.margin_lt
  obtain ⟨π', hπ0, hπs, hπn⟩ := B.exists_raising
  obtain ⟨bp, hbp0, hbp1, hbp⟩ := B.exists_bandPath
  have h34 : ((1 : I) : ℝ) * (3 / 4) = 3 / 4 := by simp
  have hcoordπ : ∀ (s : I) (z : B.raiseDomain), (z : M) ∈ B.chart.source →
      π' (s, z) ∈ B.chart.source ∧
        B.coord (π' (s, z)) = (raiseBand ((s : ℝ) * (3 / 4)) (B.coord z)).1 := fun s z hz => by
    have ht := B.raise_mem_target hz (r := (s : ℝ) * (3 / 4)) (by linarith [s.2.2])
    rw [hπs s z hz]
    exact ⟨B.chart.map_target ht, congrArg Subtype.val (B.chart.right_inv ht)⟩
  -- the return path off the core
  have hS0 : ∀ t, τ t ∈ B.raiseDomain := fun t => .inl (hτ t)
  let τ₁ : C(I, M) := ⟨fun t => π' (1, ⟨τ t, hS0 t⟩), by fun_prop⟩
  have hτ₁S : ∀ t, τ₁ t ∈ S ∧ τ₁ t ∉ B.core := fun t => by
    by_cases hz : τ t ∈ B.chart.source
    · obtain ⟨hs, hc⟩ := hcoordπ 1 ⟨τ t, hS0 t⟩ hz
      refine ⟨B.mem_of_end _ hs ?_, fun hcore => ?_⟩
      · show B.coord (τ₁ t) 1 = 0 ∨ B.coord (τ₁ t) 1 = 1
        rw [show B.coord (τ₁ t) = _ from hc, raiseBand_apply_one]
        exact (B.mem_iff_of_source hz).1 (hτ t)
      · have := (B.mem_core_iff.1 hcore).2.2
        rw [show B.coord (τ₁ t) = _ from hc, radiusSq_raiseBand (B.coord_zero_nonneg _),
          h34] at this
        linarith [le_max_right (BandModel.radiusSq (B.coord (τ t))) (3 / 4)]
    · rw [show τ₁ t = τ t from hπn 1 ⟨τ t, hS0 t⟩ hz]
      exact ⟨hτ t, fun h => hz (B.core_subset h)⟩
  have hτ₁F : ∀ t, τ₁ t ∈ B.surface := fun t =>
    (B.mem_surface_iff_of_notMem_core (hτ₁S t).2).2 (hτ₁S t).1
  have hfoot : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hd : B.bottom (x, 0) ∈ B.raiseDomain),
      π' (1, ⟨B.bottom (x, 0), hd⟩) = B.highPoint x := fun x hx hd => by
    rw [hπs 1 _ (B.bottom_mem_source hx (by norm_num)), h34, B.coord_bottom hx (by norm_num),
      raiseBand_coord_foot]
    rfl
  have hτ0 : τ₁ 0 = B.highPoint 1 := by
    show π' (1, ⟨τ 0, _⟩) = _
    simp only [τ.source]
    exact hfoot 1 (by norm_num) (.inl (B.bottom_mem (.inr rfl) (by norm_num)))
  have hτ1 : τ₁ 1 = B.highPoint 0 := by
    show π' (1, ⟨τ 1, _⟩) = _
    simp only [τ.target]
    exact hfoot 0 (by norm_num) (.inl (B.bottom_mem (.inl rfl) (by norm_num)))
  -- the loop in the surgered surface
  let pF : Path (⟨bp 0, (hbp 0).1⟩ : B.surface) ⟨bp 1, (hbp 1).1⟩ :=
    { toFun := fun t => ⟨bp t, (hbp t).1⟩, source' := rfl, target' := rfl }
  let qF : Path (⟨bp 1, (hbp 1).1⟩ : B.surface) ⟨bp 0, (hbp 0).1⟩ :=
    { toFun := fun t => ⟨τ₁ t, hτ₁F t⟩
      source' := Subtype.ext (hτ0.trans hbp1.symm)
      target' := Subtype.ext (hτ1.trans hbp0.symm) }
  let R₀ : C(Circle, B.surface) := (pF.trans qF).circleCurve
  have hend : ∀ x : ℝ, x = 0 ∨ x = 1 → B.coord (B.highPoint x) 1 = x := fun x hx => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [SurgeryBand.coord, highPoint, B.chart.right_inv (B.target_eq.ge ⟨by
      constructor <;> simp <;> linarith [hx'.1, hx'.2, B.margin_pos], by
      rw [radiusSq_point (by norm_num) (by norm_num)]; norm_num⟩)]
    simp
  have hR₀ : ¬ (B.crossing.comp R₀).Nullhomotopic :=
    B.not_nullhomotopic_crossing_circleCurve pF qF (fun t => (hbp t).2.1)
      (by show B.coord (bp 0) 1 = 0; rw [hbp0, hend 0 (.inl rfl)])
      (by show B.coord (bp 1) 1 = 1; rw [hbp1, hend 1 (.inr rfl)]) fun t => (hτ₁S t).1
  have hR₀dom : ∀ u, (R₀ u : M) ∈ B.raiseDomain := fun u => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    simp only [R₀, Path.circleCurve_exp, Path.trans_apply]
    split_ifs
    exacts [.inr ⟨(hbp _).2.1, (hbp _).2.2.1⟩, .inl (hτ₁S _).1]
  -- the loop over the axis
  have hax : ∀ t, (B.coord (bp t) 1, (0 : ℝ)) ∈ bandRectangle := fun t => ⟨(hbp t).2.2.1, by norm_num⟩
  let v₀ : bandRectangle := ⟨(0, 0), by norm_num [bandRectangle]⟩
  let v₁ : bandRectangle := ⟨(1, 0), by norm_num [bandRectangle]⟩
  let ax' : Path v₀ v₁ :=
    { toFun := fun t => ⟨_, hax t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
        exact (show Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 1 by fun_prop).comp
          (continuous_subtype_val.comp
            (B.chart.continuousOn.comp_continuous bp.continuous fun t => (hbp t).2.1))
      source' := Subtype.ext (Prod.ext
        ((congrArg (fun x => B.coord x 1) hbp0).trans (hend 0 (.inl rfl))) rfl)
      target' := Subtype.ext (Prod.ext
        ((congrArg (fun x => B.coord x 1) hbp1).trans (hend 1 (.inr rfl))) rfl) }
  let ax : Path v₀ v₁ :=
    { toFun := fun t => ⟨((t : ℝ), 0), t.2, by norm_num⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let toM : C(bandRectangle, M) :=
    ⟨fun v => (B.bottomMap v : M), continuous_subtype_val.comp B.bottomMap.continuous⟩
  let L₀ : Path (B.foot₀ : M) B.foot₀ := (ax'.map toM.continuous).trans τ
  have := simplyConnectedSpace_bandRectangle
  have hL₀ : L₀.circleCurve.Nullhomotopic := by
    have h1 : (ax'.map toM.continuous).Homotopic (B.axis.map continuous_subtype_val) :=
      (SimplyConnectedSpace.paths_homotopic ax' ax).map toM
    have h2 := homotopic_circleCurve ((h1.hcomp (Path.Homotopic.refl τ)).trans hnull)
    refine ⟨(B.foot₀ : M), ?_⟩
    convert h2 using 1
    · rfl
    · refine ContinuousMap.ext fun u => ?_
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
      exact (Path.circleCurve_exp (Path.refl (B.foot₀ : M)) t).symm
  have hL₀dom : ∀ u, L₀.circleCurve u ∈ B.raiseDomain := fun u => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    rw [Path.circleCurve_exp]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [show L₀ t = _ from (Path.trans_apply _ _ t).trans (dif_pos ht)]
      have hr := hax ⟨2 * t, by linarith [t.2.1], by linarith⟩
      refine .inr ⟨B.bottom_mem_source hr.1 (sq_lt_one_of_mem hr), ?_⟩
      show B.coord (B.bottom (B.coord (bp ⟨2 * t, _⟩) 1, 0)) 1 ∈ _
      rw [B.coord_bottom hr.1 (by norm_num)]
      simpa using hr.1
    · rw [show L₀ t = _ from (Path.trans_apply _ _ t).trans (dif_neg ht)]
      exact hS0 _
  let R₁ : C(Circle, M) := ⟨fun u => π' (1, ⟨R₀ u, hR₀dom u⟩), by fun_prop⟩
  have hR₁eq : ∀ u, π' (1, ⟨L₀.circleCurve u, hL₀dom u⟩) = R₁ u := fun u => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    have hcongr : ∀ {a b : M} (ha : a ∈ B.raiseDomain) (hb : b ∈ B.raiseDomain), a = b →
        π' (1, ⟨a, ha⟩) = π' (1, ⟨b, hb⟩) := fun _ _ e => by subst e; rfl
    show π' (1, ⟨_, hL₀dom _⟩) = π' (1, ⟨_, hR₀dom _⟩)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · set r : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ with hr
      obtain ⟨-, hs, hx, hρ, hy⟩ := hbp r
      have hb := B.bottom_mem_source hx (y := 0) (by norm_num)
      have e1 : L₀.circleCurve (Circle.exp (2 * π * t)) = B.bottom (B.coord (bp r) 1, 0) := by
        rw [Path.circleCurve_exp]
        exact (Path.trans_apply _ _ t).trans (dif_pos ht)
      have e2 : (R₀ (Circle.exp (2 * π * t)) : M) = bp r := congrArg Subtype.val
        ((Path.circleCurve_exp _ t).trans ((Path.trans_apply _ _ t).trans (dif_pos ht)))
      refine (hcongr _ (.inr ⟨hb, by
        show B.coord _ 1 ∈ _
        rw [B.coord_bottom hx (by norm_num)]
        simpa using hx⟩) e1).trans (Eq.trans ?_ (hcongr _ (.inr ⟨hs, hx⟩) e2).symm)
      rw [hπs 1 _ hb, hπs 1 _ hs, h34, B.coord_bottom hx (by norm_num)]
      refine congrArg B.chart.symm (Subtype.ext (PiLp.ext fun i => ?_))
      have hz : B.coord (bp r) 0 ≤ √(3 / 4) := Real.le_sqrt_of_sq_le (by
        simp only [BandModel.radiusSq, hy] at hρ
        linarith)
      fin_cases i
      · show max (0 : ℝ) √(3 / 4 - (0 : ℝ) ^ 2) =
          max (B.coord (bp r) 0) √(3 / 4 - B.coord (bp r) 2 ^ 2)
        simp only [hy, zero_pow (n := 2) (by norm_num), sub_zero]
        rw [max_eq_right hz, max_eq_right (Real.sqrt_nonneg _)]
      all_goals simp [raiseBand, hy]
    · set r : I := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ with hr
      have e1 : L₀.circleCurve (Circle.exp (2 * π * t)) = τ r := by
        rw [Path.circleCurve_exp]
        exact (Path.trans_apply _ _ t).trans (dif_neg ht)
      have e2 : (R₀ (Circle.exp (2 * π * t)) : M) = τ₁ r := congrArg Subtype.val
        ((Path.circleCurve_exp _ t).trans ((Path.trans_apply _ _ t).trans (dif_neg ht)))
      refine (hcongr _ (hS0 r) e1).trans
        (Eq.trans ?_ (hcongr _ (.inl (hτ₁S r).1) e2).symm)
      by_cases hz : τ r ∈ B.chart.source
      · obtain ⟨hs, hc⟩ := hcoordπ 1 ⟨τ r, hS0 r⟩ hz
        refine (hπs 1 ⟨τ r, _⟩ hz).trans (Eq.trans ?_ (hπs 1 ⟨τ₁ r, _⟩ hs).symm)
        rw [show B.coord (τ₁ r) = _ from hc, h34, raiseBand_eq_self
          (raiseBand (3 / 4) (B.coord (τ r))).2 (by
            rw [radiusSq_raiseBand (B.coord_zero_nonneg _)]; exact le_max_right _ _)]
        rfl
      · exact hcongr _ _ (hπn 1 ⟨τ r, hS0 r⟩ hz).symm
  have hnullM : R₁.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hL₀
    refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
    exact (ContinuousMap.Homotopic.symm ⟨
      { toFun := fun q => π' (q.1, ⟨L₀.circleCurve q.2, hL₀dom q.2⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun u => hπ0 _
        map_one_left := hR₁eq }⟩)
  -- on the positive side
  have hpos : ∀ (s : I) u, π' (s, ⟨R₀ u, hR₀dom u⟩) ∈ B.dom ∪ B.chart.source →
      0 ≤ B.fn (π' (s, ⟨R₀ u, hR₀dom u⟩)) := fun s u _ => by
    by_cases hz : (R₀ u : M) ∈ B.chart.source
    · obtain ⟨hs, hc⟩ := hcoordπ s ⟨R₀ u, hR₀dom u⟩ hz
      have hx := B.coord_mem_of_raiseDomain (hR₀dom u) hz
      have h0 := (B.fn_of_source hz).symm.trans (R₀ u).2.2
      rw [B.fn_of_source hs, hc]
      refine (hRiff _ (by rw [raiseBand_apply_one]; exact hx)).2 ?_
      rw [raiseBand_apply_one, radiusSq_raiseBand (B.coord_zero_nonneg _)]
      exact ((hRiff _ hx).1 h0.ge).trans (le_max_left _ _)
    · rw [hπn s ⟨R₀ u, hR₀dom u⟩ hz]
      exact (R₀ u).2.2.ge
  have hR₁core : Disjoint (range R₁) B.core := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hcore
    by_cases hz : (R₀ u : M) ∈ B.chart.source
    · obtain ⟨-, hc⟩ := hcoordπ 1 ⟨R₀ u, hR₀dom u⟩ hz
      have := (B.mem_core_iff.1 hcore).2.2
      rw [show B.coord (R₁ u) = _ from hc, radiusSq_raiseBand (B.coord_zero_nonneg _), h34] at this
      linarith [le_max_right (BandModel.radiusSq (B.coord (R₀ u : M))) (3 / 4)]
    · rw [show R₁ u = R₀ u from hπn 1 ⟨R₀ u, hR₀dom u⟩ hz] at hcore
      exact hz (B.core_subset hcore)
  obtain ⟨Φ, hΦ0, hΦpos, hΦ1⟩ := B.exists_shift hS.1 (isCompact_range R₁.continuous) hR₁core
    (by rintro _ ⟨u, rfl⟩; exact hpos 1 u)
  let ℓ : C(Circle, (Sᶜ : Set M)) :=
    ⟨fun u => ⟨Φ (1, ⟨R₁ u, mem_range_self u⟩), hΦ1 _⟩, by fun_prop⟩
  let incl : C((Sᶜ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hℓ : ℓ.Nullhomotopic := by
    refine nullhomotopic_of_injective incl ℓ (B.isPi1Injective_compl_surface hS.1 hinj _) ?_
    obtain ⟨y, hy⟩ := hnullM
    refine ⟨y, ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ⟨?_⟩) hy⟩
    exact
      { toFun := fun q => Φ (q.1, ⟨R₁ q.2, mem_range_self q.2⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun u => hΦ0 _
        map_one_left := fun u => rfl }
  obtain ⟨E, hE⟩ := exists_disc_extension_of_nullhomotopic hℓ
  obtain ⟨r, hrS, hrpos, hrfix⟩ := B.exists_retraction
  -- a neighbourhood with no point of the negative side that is met
  let N : Set M := B.dom ∪ B.chart.source
  have hnbhd : B.surface ⊆ interior {y | y ∈ N ∧ (y ∈ range (r ∘ E) → 0 ≤ B.fn y)} := by
    intro x hx
    refine mem_interior_iff_mem_nhds.2 (inter_mem (B.isOpen_ambient.mem_nhds hx.1) ?_)
    by_cases hxS : x ∈ S
    · filter_upwards [(isCompact_range (r.comp E).continuous).isClosed.isOpen_compl.mem_nhds
        (show x ∉ range (r ∘ E) from fun ⟨z, hz⟩ =>
          hrS (E z) (by rw [show r (E z) = x from hz]; exact hxS))] with y hy hy'
      exact absurd hy' hy
    · have hxc : x ∈ B.core := by_contra fun h => hxS ((B.mem_surface_iff_of_notMem_core h).1 hx)
      have hs := B.core_subset hxc
      have hm := mem_Icc_of_fn_eq_zero B.margin_pos B.margin_lt
        ((B.fn_of_source hs).symm.trans hx.2)
      have hI : B.coord x 1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨hm.1.lt_of_ne' fun h => hxS (B.mem_of_end _ hs (.inl h)),
          hm.2.lt_of_ne fun h => hxS (B.mem_of_end _ hs (.inr h))⟩
      filter_upwards [(B.chart.isOpen_inter_preimage (isOpen_Ioo.preimage
        (by fun_prop : Continuous fun p : EuclideanHalfSpace 3 => p.1 1))).mem_nhds
          (show x ∈ B.chart.source ∩ B.chart ⁻¹' ((fun p : EuclideanHalfSpace 3 => p.1 1) ⁻¹'
            Ioo (0 : ℝ) 1) from ⟨hs, hI⟩)] with y hy
      rintro ⟨z, rfl⟩
      exact hrpos _ hy.1 hy.2
  obtain ⟨C₀, hC₀, hFC₀, hC₀sub⟩ := exists_compact_between hF.1.isCompact isOpen_interior hnbhd
  have hC₀N : C₀ ⊆ N := fun y hy => (interior_subset (hC₀sub hy)).1
  let Y : Set M := {y | y ∈ C₀ → 0 ≤ B.fn y}
  have hY : ∀ {y}, (y ∈ N → 0 ≤ B.fn y) → y ∈ Y := fun h hy => h (hC₀N hy)
  have hEY : ∀ z, r (E z) ∈ Y := fun z hy => (interior_subset (hC₀sub hy)).2 ⟨z, rfl⟩
  let R₀Y : C(Circle, Y) := ⟨fun u => ⟨R₀ u, hY fun _ => (R₀ u).2.2.ge⟩, by fun_prop⟩
  have hR₀Y : R₀Y.Nullhomotopic := by
    let R₁Y : C(Circle, Y) := ⟨fun u => ⟨R₁ u, hY (hpos 1 u)⟩, by fun_prop⟩
    let ℓY : C(Circle, Y) := ⟨fun u => ⟨ℓ u, hY (hΦpos _)⟩, by fun_prop⟩
    have h1 : R₀Y.Homotopic R₁Y := ⟨
      { toFun := fun q => ⟨π' (q.1, ⟨R₀ q.2, hR₀dom q.2⟩), hY (hpos q.1 q.2)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun u => Subtype.ext (hπ0 _)
        map_one_left := fun u => rfl }⟩
    have h2 : R₁Y.Homotopic ℓY := ⟨
      { toFun := fun q => ⟨Φ (q.1, ⟨R₁ q.2, mem_range_self q.2⟩), hY (hΦpos _)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun u => Subtype.ext (hΦ0 _)
        map_one_left := fun u => rfl }⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let ext : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun u => ⟨Complex.orthonormalBasisOneI.repr (u : ℂ), by
        rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩, by fun_prop⟩
    obtain ⟨y, hy⟩ := (((id_nullhomotopic _).comp_left ext).comp_right
      (⟨fun z => ⟨r (E z), hEY z⟩, by fun_prop⟩ : C(_, Y)))
    refine ⟨y, h1.trans (h2.trans ?_)⟩
    convert hy using 1
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show (ℓ u : M) = r (E (ext u))
    rw [show E (ext u) = ℓ u from hE u _]
    exact (hrfix _ (hΦpos _)).symm
  obtain ⟨D, hD⟩ := exists_disc_extension_of_nullhomotopic hR₀Y
  -- pushed into the interior
  obtain ⟨C, hC, hFC, hCsub⟩ := exists_compact_between hF.1.isCompact isOpen_interior hFC₀
  obtain ⟨frame⟩ := hF.nonempty_cutFrame
  obtain ⟨P, hP0, hPint, hPmem⟩ := frame.exists_small_push
  have hΩ : IsOpen {q : Icc (0 : ℝ) (1 / 4) × M |
      (P q ∉ C ∨ q.2 ∈ interior C₀) ∧ (q.2 ∉ C₀ ∨ P q ∈ N)} :=
    ((hC.isClosed.isOpen_compl.preimage P.continuous).union
      (isOpen_interior.preimage continuous_snd)).inter
      ((hC₀.isClosed.isOpen_compl.preimage continuous_snd).union
        (B.isOpen_ambient.preimage P.continuous))
  obtain ⟨U, V, hU, -, hU0, hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Icc (0 : ℝ) (1 / 4)))) isCompact_univ hΩ (by
      rintro ⟨κ, x⟩ ⟨rfl : κ = _, -⟩
      simp only [mem_ofPred_eq, hP0]
      exact ⟨(em (x ∈ C)).symm.imp_right fun h => hCsub h, (em (x ∈ C₀)).symm.imp_right (@hC₀N x)⟩)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU _ (hU0 rfl)
  let κ₀ : Icc (0 : ℝ) (1 / 4) := ⟨min (ε / 2) (1 / 4), le_min (by linarith) (by norm_num),
    min_le_right _ _⟩
  have hκ0 : 0 < (κ₀ : ℝ) := lt_min (by linarith) (by norm_num)
  have hsmall : ∀ κ : Icc (0 : ℝ) (1 / 4), (κ : ℝ) ≤ κ₀ → ∀ x,
      (P (κ, x) ∉ C ∨ x ∈ interior C₀) ∧ (x ∉ C₀ ∨ P (κ, x) ∈ N) := fun κ hκ x => by
    refine hUV (mk_mem_prod (hεU ?_) (hV (mem_univ x)))
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg κ.2.1]
    linarith [min_le_left (ε / 2) (1 / 4), show (κ₀ : ℝ) = min (ε / 2) (1 / 4) from rfl]
  have hside : ∀ x ∈ Y, P (κ₀, x) ∈ C → 0 ≤ B.fn (P (κ₀, x)) := by
    intro x hx hmem
    by_contra! hneg
    have hxC₀ : x ∈ C₀ :=
      interior_subset ((hsmall κ₀ le_rfl x).1.resolve_left fun h => h hmem)
    have h0 := hx hxC₀
    let g : Icc (0 : ℝ) (1 / 4) → ℝ := fun κ => B.fn (P (κ, x))
    have hN : ∀ κ ∈ {κ : Icc (0 : ℝ) (1 / 4) | (κ : ℝ) ≤ κ₀}, P (κ, x) ∈ N := fun κ hκ =>
      (hsmall κ hκ x).2.resolve_left fun h => h hxC₀
    have hgc : ContinuousOn g {κ | (κ : ℝ) ≤ κ₀} :=
      B.contMDiffOn_fn.continuousOn.comp (by fun_prop) hN
    have hpre : IsPreconnected {κ : Icc (0 : ℝ) (1 / 4) | (κ : ℝ) ≤ κ₀} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_Icc (a := (0 : ℝ)) (b := κ₀) using 1
      ext u
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨w.2.1, hw⟩,
        fun hu => ⟨⟨u, hu.1, hu.2.trans κ₀.2.2⟩, hu.2, rfl⟩⟩
    obtain ⟨κ, hκ, hgκ⟩ := hpre.intermediate_value
      (show κ₀ ∈ {κ : Icc (0 : ℝ) (1 / 4) | (κ : ℝ) ≤ κ₀} from le_refl (κ₀ : ℝ))
        (show (⟨0, by norm_num⟩ : Icc (0 : ℝ) (1 / 4)) ∈ _ from hκ0.le) hgc
        (show (0 : ℝ) ∈ Icc (g κ₀) (g ⟨0, by norm_num⟩) from ⟨hneg.le, by simpa [g, hP0] using h0⟩)
    have hxF : x ∈ B.surface := (hPmem (κ, x)).1 ⟨hN κ hκ, hgκ⟩
    exact hneg.ne ((hPmem (κ₀, x)).2 hxF).2
  -- the side function
  obtain ⟨a, ha, hafr⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ frontier C, a < |B.fn x| := by
    have hcont : ContinuousOn B.fn (frontier C) := B.contMDiffOn_fn.continuousOn.mono fun x hx =>
      hC₀N (interior_subset (hCsub (hC.isClosed.frontier_subset hx)))
    rcases (frontier C).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (hC.of_isClosed_subset isClosed_frontier
      hC.isClosed.frontier_subset).exists_isMinOn h hcont.abs
    have hpos' : 0 < |B.fn x₀| := abs_pos.2 fun h0 => hx₀.2 (hFC
      ⟨hC₀N (interior_subset (hCsub (hC.isClosed.frontier_subset hx₀))), h0⟩)
    exact ⟨|B.fn x₀| / 2, half_pos hpos', fun x hx => by linarith [isMinOn_iff.1 hmin x hx]⟩
  let h : ℝ → ℝ := fun t =>
    t * (1 - Real.smoothTransition (2 * t / a - 1)) + Real.smoothTransition (2 * t / a - 1)
  have hh : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (2 * t / a - 1) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
    exact (contDiff_id.mul (contDiff_const.sub this)).add this
  have hh_low : ∀ t ≤ a / 2, h t = t := fun t ht => by
    simp only [h, Real.smoothTransition.zero_of_nonpos (x := 2 * t / a - 1)
      (by rw [sub_nonpos, div_le_one ha]; linarith)]
    ring
  have hh_high : ∀ t, a ≤ t → h t = 1 := fun t ht => by
    simp only [h, Real.smoothTransition.one_of_one_le (x := 2 * t / a - 1)
      (by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith)]
    ring
  have hh_pos : ∀ t, 0 < t → 0 < h t := fun t ht => by
    have h0 := Real.smoothTransition.nonneg (2 * t / a - 1)
    have h1 := Real.smoothTransition.le_one (2 * t / a - 1)
    simp only [h]
    rcases h0.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [mul_nonneg ht.le (sub_nonneg.2 h1)]
  have hh_zero : ∀ t, h t = 0 ↔ t = 0 := fun t => by
    rcases le_or_gt t 0 with ht | ht
    · rw [hh_low t (by linarith)]
    · exact iff_of_false (hh_pos t ht).ne' ht.ne'
  let H : M → ℝ := fun x => if x ∈ interior C then h (B.fn x) else 1
  let W : Set M := (𝓡∂ 3).interior M ∩ (interior C ∪ (C ∩ B.fn ⁻¹' Iic a)ᶜ)
  have hCN : C ⊆ N := fun y hy => hC₀N (interior_subset (hCsub hy))
  have hbadc : IsClosed (C ∩ B.fn ⁻¹' Iic a) :=
    (B.contMDiffOn_fn.continuousOn.mono hCN).preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic
  have hHsmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H W := fun x hx => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hxC : x ∈ interior C
    · refine (hh.contMDiff.contMDiffAt.comp x (B.contMDiffOn_fn.contMDiffAt
        (B.isOpen_ambient.mem_nhds (hCN (interior_subset hxC))))).congr_of_eventuallyEq ?_
      exact eventually_of_mem (isOpen_interior.mem_nhds hxC) fun y hy => if_pos hy
    · have hbad := hx.2.resolve_left hxC
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hbadc.isOpen_compl.mem_nhds hbad] with y hy
      show (if y ∈ interior C then h (B.fn y) else 1) = 1
      split_ifs with hyC
      · exact hh_high _ (le_of_not_ge fun hle => hy ⟨interior_subset hyC, hle⟩)
      · rfl
  have hWint : W ⊆ (𝓡∂ 3).interior M := inter_subset_left
  refine ⟨W, H, ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).inter (isOpen_interior.union hbadc.isOpen_compl), hWint,
    hHsmooth, ?_, fun x hx => ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hx0⟩
      by_cases hxC : x ∈ interior C
      · simp only [H, if_pos hxC, hh_zero] at hx0
        exact ⟨⟨hCN (interior_subset hxC), hx0⟩, hx.1⟩
      · simp only [H, if_neg hxC] at hx0
        exact absurd hx0 one_ne_zero
    · rintro ⟨hxF, hxI⟩
      refine ⟨⟨hxI, .inl (hFC hxF)⟩, ?_⟩
      simp only [H, if_pos (hFC hxF), hxF.2, hh_zero]
  · obtain ⟨v, -, hv⟩ := B.regular_fn hx.1
    refine ⟨v, fun h0 => hv ?_⟩
    have heq : H =ᶠ[𝓝 x] B.fn := by
      filter_upwards [isOpen_interior.mem_nhds (hFC hx.1),
        (B.contMDiffOn_fn.contMDiffAt (B.isOpen_ambient.mem_nhds hx.1.1)).continuousAt.eventually
          (eventually_le_nhds (show B.fn x < a / 2 by rw [hx.1.2]; linarith))] with y hy hy'
      simp only [H, if_pos hy, hh_low _ hy']
    rwa [heq.mfderiv_eq] at h0
  let T : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun z => ⟨Complex.orthonormalBasisOneI.repr.symm z, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 z.2))⟩, by fun_prop⟩
  let F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M) :=
    ⟨fun z => P (κ₀, D z), by fun_prop⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B.surface) :=
    ⟨fun z => ⟨P (κ₀, R₀ (T z)), (hPmem _).2 (R₀ (T z)).2⟩, by fun_prop⟩
  refine ⟨F, R, fun z => ?_, fun z => ?_, ?_⟩
  · have hint : F z ∈ (𝓡∂ 3).interior M := hPint _ hκ0
    by_cases hzC : F z ∈ interior C
    · refine ⟨⟨hint, .inl hzC⟩, ?_⟩
      have h0 := hside _ (D z).2 (interior_subset hzC)
      simp only [H, if_pos hzC]
      rcases h0.eq_or_lt with e | e
      · exact ((hh_zero _).2 e.symm).ge
      · exact (hh_pos _ e).le
    · refine ⟨⟨hint, .inr fun hb => ?_⟩, by simp [H, if_neg hzC]⟩
      have h0 := hside _ (D z).2 hb.1
      have := hafr (F z) ⟨subset_closure hb.1, hzC⟩
      rw [show |B.fn (F z)| = B.fn (F z) from abs_of_nonneg h0] at this
      exact this.not_ge hb.2
  · show P (κ₀, (R₀ (T z) : M)) = P (κ₀, (D ⟨z, _⟩ : M))
    have e : Complex.orthonormalBasisOneI.repr ((T z : Circle) : ℂ) = z :=
      Complex.orthonormalBasisOneI.repr.apply_symm_apply _
    have h := hD (T z) (by rw [e]; exact sphere_subset_closedBall z.2)
    simp only [e] at h
    rw [h]
    rfl
  · rintro ⟨y, hy⟩
    refine hR₀ ?_
    have h1 : (B.crossing.comp (R₀.comp T)).Nullhomotopic := ⟨y, ContinuousMap.Homotopic.trans ⟨
      { toFun := fun q => B.crossing ⟨P (⟨(q.1 : ℝ) * κ₀, mul_nonneg q.1.2.1 κ₀.2.1,
            (mul_le_of_le_one_left κ₀.2.1 q.1.2.2).trans κ₀.2.2⟩, R₀ (T q.2)),
          (hPmem _).2 (R₀ (T q.2)).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => congrArg B.crossing (Subtype.ext (by simp [hP0]))
        map_one_left := fun z => congrArg B.crossing (Subtype.ext (by simp [R])) }⟩ hy⟩
    let T' : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun u => ⟨Complex.orthonormalBasisOneI.repr (u : ℂ), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩, by fun_prop⟩
    have hT : T.comp T' = ContinuousMap.id Circle := ContinuousMap.ext fun u =>
      Circle.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
    have := h1.comp_left T'
    rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hT, ContinuousMap.comp_id] at this

end SlabBand

end Canon

end
