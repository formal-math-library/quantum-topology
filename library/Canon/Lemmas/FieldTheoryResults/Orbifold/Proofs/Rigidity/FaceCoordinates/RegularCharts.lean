/-
Regular coordinates from coordinates that are smooth at the faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.DualFigures
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CoreStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CrossingRays
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Finish

/-!
# Regular coordinates from coordinates smooth at the faces

Let a graph of dual shape be traced in coordinates of the tetrahedra that are once differentiable
inside, smooth where two tetrahedra are sewn and products with the collars at the free faces, the
traces ending on the axes of their faces.  Smoothed along the squares and traces, and the traces run
anew, these are regular coordinates.

Route: the smoothing rests outside a compact part of the open tetrahedra, so it changes neither the
sewings near the barycentres nor the collars nor the marks.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.hasRegularCoordinates_of_axes`
-/

open Set Function Filter Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

section Germs

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- A product with a collar is smooth inside near the origin. -/
theorem eventually_smooth_collarChart {F X : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    {c : EuclideanHalfSpace 1 × F → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {g : ℝ × ℝ → F}
    (hg0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ × ℝ × ℝ → X} (hg : ∀ w : ℝ × ℝ × ℝ, |w.1| < δ → |w.2.1| < δ → 0 ≤ w.2.2 → w.2.2 < δ →
      M w = collarChart c g w) :
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < w.2.2 →
      M w = collarChart c g w ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (collarChart c g) w := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := hg0
  filter_upwards [ball_mem_nhds (0 : ℝ × ℝ × ℝ) hδ,
    (show Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1) by fun_prop).continuousAt.eventually_mem
      (Φ.open_source.mem_nhds (show ((0 : ℝ × ℝ × ℝ).1, (0 : ℝ × ℝ × ℝ).2.1) ∈ Φ.source from
        hΦ0))] with w hw hwΦ h0
  rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def] at hw
  simp only [max_lt_iff, Real.norm_eq_abs] at hw
  exact ⟨hg w hw.1 hw.2.1 h0.le (lt_of_abs_lt hw.2.2),
    (isLocalDiffeomorphAt_collarChart hc ⟨Φ, hwΦ, hΦ⟩ h0).contMDiffAt⟩

/-- A chart is smooth inside near the barycentre of a face at which it is sewn smoothly or is a
product with a collar. -/
theorem exists_smooth_halfBall (a : Fin T.card × Fin 4)
    (hsew : ∀ b, T.mate a = some b → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (T.sew a b) 0)
    (hcol : T.mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v))) :
    ∃ ρ > (0 : ℝ), ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) ρ, 0 < w.2.2 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart a.1) (faceDiffeo a.2 w) := by
  suffices h : ∃ F : ℝ × ℝ × ℝ → V.carrier, ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < w.2.2 →
      T.chart a.1 (faceDiffeo a.2 w) = F w ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F w by
    obtain ⟨F, hF⟩ := h
    obtain ⟨ρ, hρ, hρF⟩ := Metric.eventually_nhds_iff_ball.1 hF
    refine ⟨ρ, hρ, fun w hw h0 => ?_⟩
    refine (((hρF w hw h0).2).comp_of_eq (faceDiffeo a.2).symm.contMDiff.contMDiffAt
      ((faceDiffeo a.2).symm_apply_apply w)).congr_of_eventuallyEq ?_
    have hU : IsOpen (ball (0 : ℝ × ℝ × ℝ) ρ ∩ {x | 0 < x.2.2}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [(faceDiffeo a.2).symm.continuous.continuousAt.eventually_mem
      (hU.mem_nhds (show (faceDiffeo a.2).symm (faceDiffeo a.2 w) ∈ _ by
        rw [Diffeomorph.symm_apply_apply]; exact ⟨hw, h0⟩))] with x hx
    simpa using (hρF _ hx.1 hx.2).1
  rcases Option.eq_none_or_eq_some (T.mate a) with ha | ⟨b, hab⟩
  · obtain ⟨δ, hδ, hg | hg⟩ := hcol ha
    on_goal 1 =>
      obtain ⟨g, hg0, hg⟩ := hg
      exact ⟨collarChart V.inCollar g,
        eventually_smooth_collarChart V.isLocalDiffeomorph_inCollar hg0 hδ
          fun w h₁ h₂ h₃ h₄ => hg _ _ _ h₁ h₂ h₃ h₄⟩
    obtain ⟨g, hg0, hg⟩ := hg
    exact ⟨collarChart V.outCollar g,
      eventually_smooth_collarChart V.isLocalDiffeomorph_outCollar hg0 hδ
        fun w h₁ h₂ h₃ h₄ => hg _ _ _ h₁ h₂ h₃ h₄⟩
  · obtain ⟨Φ, hΦ0, hΦ⟩ := hsew b hab
    refine ⟨T.sew a b ∘ reflectEquiv, ?_⟩
    filter_upwards [reflectEquiv.continuous.continuousAt.eventually_mem
      (Φ.open_source.mem_nhds (show reflectEquiv 0 ∈ Φ.source by rwa [map_zero]))] with w hw h0
    refine ⟨?_, ((show IsLocalDiffeomorphAt _ _ _ _ _ from ⟨Φ, hw, hΦ⟩).contMDiffAt).comp w
      reflectEquiv.contDiff.contMDiff.contMDiffAt⟩
    rw [Function.comp_apply, T.sew_of_le a b (show (reflectEquiv w).2.2 ≤ 0 by
      simp [reflectEquiv_apply, h0.le])]
    simp [reflectEquiv_apply, TetraSystem.faceMap, faceDiffeo_apply]

/-- The ends of a trace to the barycentre lie in the open set where the chart is smooth. -/
theorem eventually_mem_smooth (a : Fin T.card × Fin 4)
    (hsew : ∀ b, T.mate a = some b → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (T.sew a b) 0)
    (hcol : T.mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v)))
    {K : Set (ℝ × ℝ × ℝ)} {l : ℝ} {z n : ℝ → ℝ × ℝ × ℝ} (hl : IsLegTrace K a.2 l z n)
    (hend : z l = faceDiffeo a.2 0) :
    ∀ᶠ u in 𝓝[<] l, z u ∈ interior {y | ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (T.chart a.1) y} ∩ openTetrahedron := by
  obtain ⟨ρ, hρ, hsm⟩ := exists_smooth_halfBall a hsew hcol
  have hU : IsOpen (faceDiffeo a.2 '' (ball (0 : ℝ × ℝ × ℝ) ρ ∩ {w | 0 < w.2.2})) :=
    (faceDiffeo a.2).toHomeomorph.isOpenMap _
      (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop)))
  have hlim : Tendsto (fun u => (faceDiffeo a.2).symm (z u)) (𝓝[<] l) (𝓝 0) := by
    have h := ((faceDiffeo a.2).symm.continuous.continuousAt.comp_continuousWithinAt
      (hl.contDiffOn.continuousOn l ⟨hl.pos.le, le_rfl⟩)).tendsto
    rw [Function.comp_apply, hend, Diffeomorph.symm_apply_apply,
      nhdsWithin_Icc_eq_nhdsLE hl.pos] at h
    exact h.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  filter_upwards [hlim.eventually (ball_mem_nhds 0 hρ), Ioo_mem_nhdsLT hl.pos] with u hu hu0
  have ho := hl.mem u (Ioo_subset_Ico_self hu0)
  refine ⟨interior_maximal ?_ hU ⟨(faceDiffeo a.2).symm (z u), ⟨hu, ?_⟩, by simp⟩, ho⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hsm w hw.1 hw.2
  · show (0 : ℝ) < 4 * bary (z u) a.2
    linarith [ho a.2]

end Germs

/-- A curve that runs on the axis of a face has velocities along it. -/
theorem IsLegTrace.exists_velocity_axis {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {l : ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace K j l z n)
    (hax : ∀ᶠ u in 𝓝[<] l, ∃ d : ℝ, z u = faceDiffeo j (0, 0, d)) :
    ∀ᶠ u in 𝓝[<] l, ∃ d : ℝ, d ≠ 0 ∧ derivWithin z (Icc 0 l) u = faceVector j (0, 0, d) := by
  obtain ⟨m, hm, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h.pos).1 hax
  filter_upwards [Ioo_mem_nhdsLT hm, Ioo_mem_nhdsLT h.pos] with u hu hu0
  obtain ⟨hd, hneg⟩ := h.faceCoord.1 u (Ioo_subset_Icc_self hu0)
  set y := faceInverse j (derivWithin z (Icc 0 l) u)
  have hev : (fun s => (faceDiffeo j).symm (z s)) =ᶠ[𝓝 u]
      fun s => (0, 0, ((faceDiffeo j).symm (z s)).2.2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    obtain ⟨d, hd⟩ := hsub hs
    simp [hd]
  have hd' := hd.hasDerivAt (Icc_mem_nhds hu0.1 hu0.2)
  have h1 := (hasFDerivAt_fst.comp_hasDerivAt u hd').unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => congrArg Prod.fst hs))
  have h2 := (hasFDerivAt_fst.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u hd')).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hs))
  refine ⟨y.2.2, hneg.ne, ?_⟩
  rw [show ((0 : ℝ), (0 : ℝ), y.2.2) = y from Prod.ext h1.symm (Prod.ext h2.symm rfl)]
  exact (faceVector_faceInverse _ _).symm

/-- A trace on the axis framed by the first sheet is straight. -/
theorem IsLegTrace.straight_of_axis {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {l : ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace K j l z n)
    (hax : ∀ᶠ u in 𝓝[<] l, (∃ d : ℝ, z u = faceDiffeo j (0, 0, d)) ∧
      ∃ q : ℝ, n u = faceVector j (1, 0, q)) :
    ∀ᶠ u in 𝓝[<] l, z u = faceDiffeo j (0, 0, ((faceDiffeo j).symm (z u)).2.2) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ,
        n u = b • faceVector j (1, 0, 0) + c • derivWithin z (Icc 0 l) u := by
  filter_upwards [h.exists_velocity_axis (hax.mono fun u hu => hu.1), hax]
    with u ⟨d', hd'0, hd'⟩ ⟨⟨d, hd⟩, q, hq⟩
  refine ⟨by rw [hd]; simp, 1, one_pos, q / d', ?_⟩
  rw [hq, hd', one_smul, ← map_smul, ← map_add]
  congr 1
  simp [div_mul_cancel₀ _ hd'0]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [MonoidalPreadditive C] in
/-- Changes that agree near the centre of a face have the same framed end of the leg there. -/
theorem legFrame_map_congr {A A' : DecoratedSurface C} {V : BordismB A.surface A'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {f f' : V.carrier ≃ₜ V.carrier}
    {hf : f '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {hf' : f' '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {a : Fin T.card × Fin 4} (hgerm : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ p.2.2 →
      (T.map f' hf').chart a.1 (inward a.2 p.1 p.2.1 p.2.2) =
        (T.map f hf).chart a.1 (inward a.2 p.1 p.2.1 p.2.2)) :
    (T.map f' hf').legFrame a 1 = (T.map f hf).legFrame a 1 :=
  legFrame_eq_of_germ ((((show Continuous fun w : ℝ × ℝ => (w.1, w.2, (0 : ℝ)) by
    fun_prop).tendsto' 0 0 rfl).eventually hgerm).mono fun w hw => hw le_rfl)

/-- **Regular coordinates from coordinates smooth at the faces.** -/
theorem hasRegularCoordinates_of_axes (hG : IsDualShape t G ribbonAt couponAt)
    {e : W.carrier ≃ₜ W.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    {q : ℝ → S.surface.carrier → S.surface.carrier}
    {q' : ℝ → S'.surface.carrier → S'.surface.carrier}
    (hq : IsSmoothingTrack (halfDualSurface D S τ) q)
    (hq' : IsSmoothingTrack (halfDualSurface D S' τ') q')
    (hin : ∀ y, e (W.inEnd y) = W.inEnd (q 1 y)) (hout : ∀ y, e (W.outEnd y) = W.outEnd (q' 1 y))
    (hleg : ∀ a, (orbifoldSystem t).mate a = none →
      ((orbifoldSystem t).map e hB).legFrame a 1 = (orbifoldSystem t).legFrame a 1)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map e hB).chart a) openTetrahedron)
    (hreg : ∀ a, ∀ y ∈ openTetrahedron, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (((orbifoldSystem t).map e hB).chart a) y) ∧
      (if (orbifoldSystem t).positive a then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation (((orbifoldSystem t).map e hB).chart a) y)
    (hsew : ∀ a b, (orbifoldSystem t).mate a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (((orbifoldSystem t).map e hB).sew a b) 0)
    (hcol : ∀ a, (orbifoldSystem t).mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          ((orbifoldSystem t).map e hB).chart a.1 (inward a.2 u v s) =
            W.outCollar (Manifold.halfLineMk s, g (u, v)))
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ z n v μ)
    (haxis : ∀ a, ∀ᶠ u in 𝓝[<] v a, (∃ d : ℝ, z a u = faceDiffeo a.2 (0, 0, d)) ∧
      ∃ q : ℝ, n a u = faceVector a.2 (1, 0, q))
    (hlinear : ∀ a b, (orbifoldSystem t).mate a = some b →
      ∀ᶠ u in 𝓝[<] v a, z a u = faceDiffeo a.2 (0, 0, v a - u))
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) :
    HasRegularCoordinates G ribbonAt couponAt := by
  classical
  set T := (orbifoldSystem t).map e hB with hTdef
  obtain ⟨h, hh, g, L, κ', z', n', hhB, hLc, hLo, hgfix, hgchart, hC1', hreg', hT', hloc, hsame⟩ :=
    exists_coreStep hG hC1 (fun a y hy => (hreg a y hy).1) (fun a y hy => (hreg a y hy).2) hT
      (S₀ := fun k => interior {y | ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart k) y} ∩
        openTetrahedron) (fun _ => isOpen_interior.inter isOpen_openTetrahedron)
      (fun _ => inter_subset_right) (fun _ _ hy => interior_subset hy.1)
      fun a => eventually_mem_smooth (T := T) a (hsew a) (hcol a) (hT.isLegTrace a) (hend a)
  -- the change rests near the faces
  have hfix : ∀ a : Fin (orbifoldSystem t).card × Fin 4, ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ w.2.2 →
      h (T.chart a.1 (faceDiffeo a.2 w)) = T.chart a.1 (faceDiffeo a.2 w) := fun a => by
    have h0 : faceDiffeo a.2 0 ∉ L := fun hm => by
      have := hLo hm a.2
      rw [bary_faceDiffeo_self] at this
      simp at this
    filter_upwards [(faceDiffeo a.2).continuous.continuousAt.eventually_mem
      (hLc.isClosed.isOpen_compl.mem_nhds h0), ball_mem_nhds (0 : ℝ × ℝ × ℝ)
        (show (0 : ℝ) < 1 / 12 by norm_num)] with w hw hw12 hw0
    exact (T.chart_map h hh _ _).symm.trans ((hgchart a.1 _
      (faceDiffeo_mem_openStar a.2 hw12 hw0).1).trans (congrArg (T.chart a.1) (hgfix _ _ hw)))
  set E := e.trans h with hEdef
  have hE : E '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [hEdef, show ⇑(e.trans h) = h ∘ e from rfl, image_comp, hB, hh]
  have hchart : ((orbifoldSystem t).map E hE).chart = (T.map h hh).chart := funext fun a =>
    funext fun p => ((orbifoldSystem t).chart_map E hE a p).trans
      ((T.chart_map h hh a p).trans (congrArg h ((orbifoldSystem t).chart_map e hB a p))).symm
  have hsewE : ∀ a b w, ((orbifoldSystem t).map E hE).sew a b w = h (T.sew a b w) := fun a b w =>
    ((orbifoldSystem t).sew_map E hE a b w).trans
      (congrArg h ((orbifoldSystem t).sew_map e hB a b w)).symm
  have hgerm : ∀ a b, (orbifoldSystem t).mate a = some b →
      ((orbifoldSystem t).map E hE).sew a b =ᶠ[𝓝 0] T.sew a b := fun a b hab => by
    have hr := (reflectEquiv.continuous.tendsto' 0 0 (map_zero _)).eventually (hfix a)
    filter_upwards [hr, hfix b] with w hwa hwb
    refine (hsewE a b w).trans ?_
    rcases le_or_gt w.2.2 0 with hle | hlt
    · rw [T.sew_of_le a b hle]
      simpa [TetraSystem.faceMap, reflectEquiv_apply, faceDiffeo_apply] using
        hwa (by simpa [reflectEquiv_apply] using hle)
    · rw [T.sew_of_lt a b hlt]
      exact hwb hlt.le
  have hinw : ∀ a : Fin (orbifoldSystem t).card × Fin 4, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ p.2.2 →
      ((orbifoldSystem t).map E hE).chart a.1 (inward a.2 p.1 p.2.1 p.2.2) =
        T.chart a.1 (inward a.2 p.1 p.2.1 p.2.2) := fun a => (hfix a).mono fun p hp hp0 => by
    exact (congrFun (congrFun hchart _) _).trans ((T.chart_map h hh _ _).trans (hp hp0))
  -- the traces are straight at their ends
  have hinj : ∀ a, InjOn ((T.map h hh).chart a) openTetrahedron := fun a =>
    (T.map h hh).injOn_chart a
  have hnear : ∀ a, ∀ᶠ u in 𝓝[<] v a, z' a u = z a u ∧ n' a u = n a u := fun a =>
    (hsame a).filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)
  obtain ⟨κ'', γ, f, hshown, hsub⟩ := exists_isShownBy hG hT' hinj hloc fun a =>
    (hT'.isLegTrace a).straight_of_axis (((haxis a).and (hnear a)).mono fun u hu => by
      rw [hu.2.1, hu.2.2]
      exact hu.1)
  refine ⟨E, hE, q, q', κ'', γ, f, v, ⟨hq, hq', fun y => ?_, fun y => ?_, fun a ha => ?_⟩,
    fun a b hab => ?_, fun a ha => ?_, ?_, fun a p hp => ?_, fun hn a b hab ho => ?_⟩
  · show h (e _) = _
    rw [hin, hhB _ (BordismB.inEnd_mem_boundary W _)]
  · show h (e _) = _
    rw [hout, hhB _ (BordismB.outEnd_mem_boundary W _)]
  · exact (legFrame_map_congr (A := halfDualSurface D S τ) (A' := halfDualSurface D S' τ')
      (V := W) (T := orbifoldSystem t) (hinw a)).trans (hleg a ha)
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hsew a b hab) (hgerm a b hab).symm
  · obtain ⟨δ, hδ, hg⟩ := hcol a ha
    obtain ⟨ρ, hρ, hρE⟩ := Metric.eventually_nhds_iff_ball.1 (hinw a)
    have key : ∀ u w s : ℝ, |u| < min δ ρ → |w| < min δ ρ → 0 ≤ s → s < min δ ρ →
        ((orbifoldSystem t).map E hE).chart a.1 (inward a.2 u w s) =
          T.chart a.1 (inward a.2 u w s) := fun u w s hu hw hs hs' => by
      refine hρE (u, w, s) ?_ hs
      rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
      simp only [max_lt_iff, Real.norm_eq_abs, abs_of_nonneg hs]
      exact ⟨hu.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _),
        hs'.trans_le (min_le_right _ _)⟩
    refine ⟨min δ ρ, lt_min hδ hρ, hg.imp ?_ ?_⟩ <;>
      exact fun ⟨g, hg0, hg⟩ => ⟨g, hg0, fun u w s hu hw hs hs' =>
        (key u w s hu hw hs hs').trans (hg u w s (hu.trans_le (min_le_left _ _))
          (hw.trans_le (min_le_left _ _)) hs (hs'.trans_le (min_le_left _ _)))⟩
  · rw [hchart]
    exact hshown
  · have hp' := hsub a hp
    have hpo : p ∈ openTetrahedron := by
      rcases hp' with ⟨x, hx, rfl⟩ | hp'
      · exact hT'.mem a x hx
      · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hp'
        exact (hT'.isLegTrace (a, j)).mem x hx
    rw [hchart]
    exact ⟨hloc a p hp', (hreg' a p hpo).2⟩
  · refine IsTracedBy.crossingRays hG (hchart ▸ hT') hn hab ho ?_ ?_ ?_
    · filter_upwards [haxis a, hlinear a b hab, hnear a] with u hu hl hz
      rw [hz.1, hz.2]
      exact ⟨hl, hu.2⟩
    · rw [((hsame a).self_of_nhdsWithin self_mem_Iic).1, hend a]
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hsew a b hab) (hgerm a b hab).symm

end FieldTheoryResults.Orbifold.Rigidity

end
