/-
Necessary conditions for a mapping cylinder: orientation, marked points and class.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.Manifold.HalfLine

/-!
# Necessary conditions for a mapping cylinder

A diffeomorphism `f` of the surfaces of two decorated surfaces which has a mapping cylinder
preserves orientation, carries the marked points of the first surface to marked points of the
second, and pulls the class of the second surface back to the class of the first.

## Main results

* `CGP.IsCylinderMap.preserves`: a diffeomorphism through which a cylinder map reads the
  incoming end preserves orientation.
* `CGP.DecoratedCobordism.apply_pt_mem_of_isCylinderMap`: the map through which a cylinder with
  vertical ribbons reads its incoming end carries marked points to marked points.
* `CGP.DecoratedCobordism.IsMappingCylinder.isPullbackOn`: a diffeomorphism which has a mapping
  cylinder pulls the class of the second surface back to the class of the first.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Manifold

namespace CGP

/-- A diffeomorphism `f` through which a cylinder map reads the incoming end of a bordism
preserves orientation: near the incoming end the cylinder map, read in the collar, is the
product of the increasing profile `u ↦ u / (1 + 2 u)` and `f`, and it preserves the product
orientations. -/
theorem IsCylinderMap.preserves {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)}
    (h : IsCylinderMap W f ψ) : M.orientation.Preserves N.orientation f := by
  obtain ⟨ho, ε, hε, hin, -⟩ := h
  intro x
  have hnhds := BordismB.setOf_coord_lt_mem_nhds hε x
  have hj : (halfLine.prod M.orientation).PreservesAt W.orientation W.inCollar
      (halfLineMk 0, x) := W.preserves_inCollar _
  have hcomp : (halfLine.prod M.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod N.orientation) (ψ ∘ W.inCollar)
      (halfLineMk 0, x) :=
    Manifold.Orientation.PreservesAt.comp (ho _) hj (ψ.mdifferentiable (by simp) _)
      ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
  have hprod : (halfLine.prod M.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod N.orientation)
      (Prod.map (fun t : EuclideanHalfSpace 1 =>
        projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) f)
      (halfLineMk 0, x) := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with p hp
    have h1 := hin p hp
    exact Prod.ext (Subtype.ext (h1.1.trans (coe_projIcc_collarProfile p.1).symm)) h1.2
  exact Manifold.Orientation.PreservesAt.snd_of_prodMap hprod (preserves_collarProfile _)
    (f.mfderivToContinuousLinearEquiv (by simp) x).bijective
    (mdifferentiable_collarProfile _) (f.mdifferentiable (by simp) x)

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
  {f : S.surface.carrier → S'.surface.carrier}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × S'.surface.carrier)}

/-- Let `M` be identified with the cylinder over `S'` through a map `f`, with its graph formed
by the vertical ribbons over the marked points of `S'`.  Then `f` carries the marked points of
`S` to marked points of `S'`: a ribbon of `M` ends at every marked point `p` of `S`, near its
end it runs along the collar over `p`, which the cylinder map carries into the vertical segment
over `f p`, and the points of the graph lie over the marked points of `S'`. -/
theorem apply_pt_mem_of_isCylinderMap (hψ : IsCylinderMap M.toBordismB f ψ)
    (hfig : M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) :
    f p.pt ∈ MarkedPoint.pt '' S'.marks := by
  obtain ⟨-, ε, hε, hin, -⟩ := hψ
  obtain ⟨a, ha, h, -, -, g, k, U, δ, -, haU, hδ, -, hkmem, hktend, hga, -, hprod⟩ :=
    M.graph.marks_bottom p hp
  obtain ⟨b, hb, hstrand⟩ := M.graph.diagram.boundary_covered false a ha
  obtain ⟨top, a', -, -, -, hend, -, hvert⟩ := M.graph.diagram.free_end b hb
  have ha1 : a'.1.1 = a.1.1 := (Prod.mk.inj (hend.symm.trans hstrand)).1
  have ha2 : a'.1.2 = a.1.2 := (Prod.mk.inj (Prod.mk.inj (hend.symm.trans hstrand)).2).1
  rw [ha1, ha2] at hvert
  -- the strand is vertical over `a` for the parameters at distance less than `η` from its end
  obtain ⟨η, hη, hvert⟩ := Metric.mem_nhdsWithin_iff.1 hvert
  set d : ℝ := if b.2 then -1 else 1 with hd
  set τ₁ : ℝ := min η 1 / 2 with hτ₁
  have hτ₁pos : 0 < τ₁ := by positivity
  have hτ₁η : τ₁ < η := by
    have := min_le_left η 1
    rw [hτ₁]
    linarith
  have hτ₁half : τ₁ ≤ 1 / 2 := by
    have := min_le_right η 1
    rw [hτ₁]
    linarith
  have hpar : ∀ τ ∈ Ioc (0 : ℝ) τ₁, RibbonGraphB.level b.2 + d * τ ∈ Ioo (0 : ℝ) 1 := by
    intro τ hτ
    rcases hb2 : b.2 with _ | _
    · simp only [hd, hb2, RibbonGraphB.level, Bool.false_eq_true, if_false]
      constructor <;> linarith [hτ.1, hτ.2]
    · simp only [hd, hb2, RibbonGraphB.level, if_true]
      constructor <;> linarith [hτ.1, hτ.2]
  have hdist : ∀ τ ∈ Icc (0 : ℝ) τ₁,
      RibbonGraphB.level b.2 + d * τ ∈ Metric.ball (RibbonGraphB.level b.2) η := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul]
    have hd1 : |d| = 1 := by
      rcases hb2 : b.2 with _ | _ <;> simp [hd, hb2]
    rw [hd1, one_mul, abs_of_nonneg hτ.1]
    exact hτ.2.trans_lt hτ₁η
  -- the height of the strand near its end
  set z : ℝ → ℝ := fun τ => (M.graph.diagram.strand b.1 (RibbonGraphB.level b.2 + d * τ)).2.2
    with hz
  have hzcont : Continuous z :=
    (continuous_snd.comp continuous_snd).comp
      ((M.graph.diagram.strand_contDiff b.1).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
  have hz0 : z 0 = 0 := by
    simp only [hz, mul_zero, add_zero, hstrand]
    rfl
  have hcube : ∀ τ ∈ Ioc (0 : ℝ) τ₁,
      M.graph.diagram.strand b.1 (RibbonGraphB.level b.2 + d * τ) ∈ RibbonGraphB.openCube := by
    intro τ hτ
    refine M.graph.diagram.strand_mem_openCube b.1 _ (Ioo_subset_Icc_self (hpar τ hτ)) ?_
    intro e _ he
    have h1 := hpar τ hτ
    rw [he] at h1
    rcases e with _ | _
    · exact lt_irrefl _ h1.1
    · exact lt_irrefl _ h1.2
  have hzτ₁ : 0 < z τ₁ := (hcube τ₁ ⟨hτ₁pos, le_rfl⟩).2.1
  -- a small height of the collar which is a height of the strand
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), k u < z τ₁ ∧ u ∈ Ioo (0 : ℝ) (min δ ε) :=
    (hktend.eventually (gt_mem_nhds hzτ₁)).and (Ioo_mem_nhdsGT (lt_min hδ hε))
  obtain ⟨u, hku, hu⟩ := hev.exists
  have huδ : u ∈ Ioo (0 : ℝ) δ := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have huε : u < ε := hu.2.trans_le (min_le_right _ _)
  have hk0 : 0 < k u := (hkmem u huδ).1
  obtain ⟨τ, hτ, hzτ⟩ : k u ∈ z '' Icc (0 : ℝ) τ₁ :=
    intermediate_value_Icc hτ₁pos.le hzcont.continuousOn ⟨by rw [hz0]; exact hk0.le, hku.le⟩
  have hτ0 : 0 < τ := by
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · rw [← h0, hz0] at hzτ
      exact absurd hzτ hk0.ne
    · exact h0
  have hτ' : τ ∈ Ioc (0 : ℝ) τ₁ := ⟨hτ0, hτ.2⟩
  have hv := hvert ⟨hdist τ hτ, Ioo_subset_Icc_self (hpar τ hτ')⟩
  have hpoint : M.graph.diagram.strand b.1 (RibbonGraphB.level b.2 + d * τ) =
      (a.1.1, a.1.2, k u) := Prod.ext hv.1 (Prod.ext hv.2.1 hzτ)
  have hmem : M.graph.chart h (a.1.1, a.1.2, k u) ∈
      ⋃ h, M.graph.chart h '' (M.graph.diagram.support ∩ RibbonGraphB.openCube) := by
    refine mem_iUnion.2 ⟨h, mem_image_of_mem _ ⟨?_, hpoint ▸ hcube τ hτ'⟩⟩
    exact Or.inl (mem_iUnion.2 ⟨b.1, ⟨_, Ioo_subset_Icc_self (hpar τ hτ'), hpoint⟩⟩)
  rw [iUnion_chart_image_support_of_figure_eq_verticalFigure hfig] at hmem
  obtain ⟨p', hp', t, -, hx⟩ := hmem
  refine ⟨p', hp', ?_⟩
  have hcoord : (halfLineMk u).1 0 = u := halfLineCoord_mk_of_nonneg hu.1.le
  have h1 := (hin (halfLineMk u, p.pt) (by rw [hcoord]; exact huε)).2
  have h2 : M.toBordismB.inCollar (halfLineMk u, p.pt) =
      ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, p'.pt) := by
    rw [← hx, (hprod a.1 haU u huδ).2, hga]
  rw [h2, Diffeomorph.apply_symm_apply] at h1
  exact h1

/-- A diffeomorphism which has a mapping cylinder pulls the class of the second surface back to
the class of the first: the class of the cylinder restricts to the class of the first surface
along the incoming end, and it is the pull-back of the class of the second surface along the
projection, which on the incoming end is the diffeomorphism. -/
theorem IsMappingCylinder.isPullbackOn
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : M.IsMappingCylinder f) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass := by
  obtain ⟨ψ, ⟨-, ε, hε, hin, -⟩, -, ⟨ι₂, hι₂, hι₂f, hc₂⟩, -⟩ := h
  obtain ⟨ι₁, hι₁, hι₁f, hc₁⟩ := M.restrict_in
  refine ⟨ι₂.comp ι₁, hι₂.comp hι₁, fun x => ?_, ?_⟩
  · have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
      have := Manifold.halfLineCoord_mk 0
      rw [Manifold.halfLineCoord, max_self] at this
      rw [this]
      exact hε
    calc ((ι₂.comp ι₁) x : S'.surface.carrier) = (ψ (M.toBordismB.inEnd x)).2 := by
          rw [ContinuousMap.comp_apply, hι₂f, hι₁f]
      _ = f x := (hin (Manifold.halfLineMk 0, x) h0).2
  · rw [← hc₁, ← hc₂]
    exact (relativeCohomology.map_map ℤ _ 1 ι₂ ι₁ hι₂ hι₁ _ _).symm

end DecoratedCobordism

end CGP
