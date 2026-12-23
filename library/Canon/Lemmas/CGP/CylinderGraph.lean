/-
The graph of vertical ribbons in the cylinder of a diffeomorphism of decorated surfaces.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.SurfaceDiffeomorphism
import Canon.Lemmas.CGP.TubeDerivative
import Canon.Lemmas.CGP.CylinderChartOrientation
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The vertical ribbons of a mapping cylinder

Let `f` be an orientation-preserving diffeomorphism of the surfaces of two decorated surfaces
`S` and `S'` which carries the marked points of `S` onto those of `S'`.  In the cylinder over
`S'` whose incoming end is read through `f`, the vertical segments over the marked points of
`S'` form a ribbon graph which ends at the marked points of `S` and `S'`.  This file builds it
as a `CGP.CobordismGraph`: the drawing consists of vertical strands in the cube, and the
embedding is the chart of the tubes `CGP.MarkDiscs.chart`.

## Main definitions

* `CGP.MarkDiscs.points`: the points of the square under the vertical strands.
* `CGP.MarkDiscs.cylinderGraph`: the graph of vertical ribbons.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

/-- The differential of the inverse of a diffeomorphism undoes the differential of the
diffeomorphism. -/
theorem mfderiv_symm_apply_mfderiv {M N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (x : M.carrier) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) (𝓡 2) f.symm (f x) (mfderiv (𝓡 2) (𝓡 2) f x v) = v := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) f.symm (f x) := f.symm.mdifferentiable (by simp) (f x)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) f x := f.mdifferentiable (by simp) x
  have h3 := mfderiv_comp x h1 h2
  have h4 : (f.symm ∘ f : M.carrier → M.carrier) = id := by
    funext y
    exact f.symm_apply_apply y
  rw [h4, mfderiv_id] at h3
  have h5 := congrArg (fun L : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x => L v) h3
  exact h5.symm

namespace MarkDiscs

variable {r : ℕ} {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)

/-- The framing vector, in the square, of the point under the `i`-th vertical strand: the
rescaling of the square sends it to minus the vector over the framing vector of the marked
point. -/
def frame (i : Fin n) : ℝ × ℝ :=
  planeEuclid.symm (D.scale⁻¹ • -D.frameVec i)

/-- The rescaling of the square sends the framing vector under the `i`-th strand to minus the
vector over the framing vector of the `i`-th marked point. -/
theorem planeEuclid_scale_smul_frame (i : Fin n) :
    planeEuclid (D.scale • D.frame i) = -D.frameVec i := by
  rw [frame, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ D.scale_pos.ne', one_smul]

/-- The framing vector under the `i`-th vertical strand is not zero. -/
theorem frame_ne_zero (i : Fin n) : D.frame i ≠ 0 := by
  intro h
  have h1 := D.planeEuclid_scale_smul_frame i
  rw [h, smul_zero, map_zero] at h1
  exact D.frameVec_ne_zero i (neg_eq_zero.1 h1.symm)

/-- The points of the square under the vertical strands: the `i`-th point is at the position
`CGP.tubeCentre n i`, with the colour of the `i`-th marked point, directed upwards exactly when
this marked point is positive, and they do not move. -/
def points : MovingPoints (Fin n) (WeightModuleB r) where
  pos i _ := tubeCentre n i
  frame i _ := D.frame i
  colour i := (D.mark i).colour
  dir i := (D.mark i).positive
  pos_contDiff _ := contDiff_const
  frame_contDiff _ := contDiff_const
  pos_mem i _ := tubeCentre_mem_openSquare n i
  frame_ne_zero i _ := D.frame_ne_zero i
  pos_injective i j _ h :=
    eq_of_mem_tube (tubeCentre_mem_tube n i) (h ▸ tubeCentre_mem_tube n j)
  const_near := ⟨1, one_pos, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- The point of the faces of the cube under or over the `i`-th vertical strand. -/
def endPoint (i : Fin n) : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool :=
  (tubeCentre n i, D.frame i, (D.mark i).colour, (D.mark i).positive)

/-- The points of the faces of the cube under and over the vertical strands are the points
`D.endPoint i`. -/
theorem mem_boundary_pts (t : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool) :
    a ∈ (D.points.boundary t).pts ↔ ∃ i, a = D.endPoint i := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

section Diagram

variable [NeZero r]

/-- The part of the drawing in the open cube lies in the domain of the chart. -/
theorem support_inter_openCube_subset :
    D.points.diagram.support ∩ openCube ⊆ D.nhd := by
  rintro p ⟨hp, hcube⟩
  rcases hp with hp | hp
  · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
    exact ⟨⟨i, tubeCentre_mem_tube n i⟩, hcube.2⟩
  · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
    exact c.elim0

/-- A point of the drawing in the open cube is a point of a vertical segment, at a height
strictly between `0` and `1`. -/
theorem mem_support_inter_openCube {p : ℝ × ℝ × ℝ} :
    p ∈ D.points.diagram.support ∩ openCube ↔
      ∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, p = ((tubeCentre n i).1, (tubeCentre n i).2, s) := by
  constructor
  · rintro ⟨hp, hcube⟩
    rcases hp with hp | hp
    · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
      exact ⟨i, s, hcube.2, rfl⟩
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  · rintro ⟨i, s, hs, rfl⟩
    refine ⟨Or.inl ?_, tubeCentre_mem_openSquare n i, hs⟩
    exact mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩

end Diagram

end MarkDiscs

/-- The height function of the collar of the outgoing end of the cylinder tends to `1` and
stays strictly between `0` and `1`. -/
theorem collarHeight_top :
    ContinuousOn (fun u : ℝ => 1 - collarProfile u) (Ioo 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 1 - collarProfile u ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun u : ℝ => 1 - collarProfile u) (𝓝[>] 0) (𝓝 (level true)) := by
  have hc : ContinuousOn collarProfile (Ioi (-(1 / 2) : ℝ)) := contDiffOn_collarProfile.continuousOn
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi (-(1 / 2) : ℝ) := fun u hu => by
    have := hu.1
    show -(1 / 2 : ℝ) < u
    linarith
  refine ⟨continuousOn_const.sub (hc.mono hsub), fun u hu => ?_, ?_⟩
  · have h1 := collarProfile_lt_half hu.1.le
    have h2 : 0 < collarProfile u :=
      lt_of_le_of_ne (collarProfile_nonneg hu.1.le)
        (fun h => hu.1.ne' ((collarProfile_eq_zero_iff hu.1.le).1 h.symm))
    constructor <;> linarith
  · have h0 : ContinuousAt (fun u : ℝ => 1 - collarProfile u) 0 :=
      continuousAt_const.sub (hc.continuousAt (Ioi_mem_nhds (by norm_num)))
    have h1 : (fun u : ℝ => 1 - collarProfile u) 0 = level true := by
      simp [collarProfile_zero, level]
    rw [← h1]
    exact h0.tendsto.mono_left nhdsWithin_le_nhds

/-- The height function of the collar of the incoming end of the cylinder tends to `0` and
stays strictly between `0` and `1`. -/
theorem collarHeight_bottom :
    ContinuousOn collarProfile (Ioo 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, collarProfile u ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto collarProfile (𝓝[>] 0) (𝓝 (level false)) := by
  have hc : ContinuousOn collarProfile (Ioi (-(1 / 2) : ℝ)) := contDiffOn_collarProfile.continuousOn
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi (-(1 / 2) : ℝ) := fun u hu => by
    have := hu.1
    show -(1 / 2 : ℝ) < u
    linarith
  refine ⟨hc.mono hsub, fun u hu => ?_, ?_⟩
  · have h1 := collarProfile_lt_half hu.1.le
    have h2 : 0 < collarProfile u :=
      lt_of_le_of_ne (collarProfile_nonneg hu.1.le)
        (fun h => hu.1.ne' ((collarProfile_eq_zero_iff hu.1.le).1 h.symm))
    constructor <;> linarith
  · have h0 : ContinuousAt collarProfile 0 := hc.continuousAt (Ioi_mem_nhds (by norm_num))
    have h1 : collarProfile 0 = level false := by
      simp [collarProfile_zero, level]
    rw [← h1]
    exact h0.tendsto.mono_left nhdsWithin_le_nhds

namespace MarkDiscs

variable {r : ℕ} {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)

/-- The map of the square of the `i`-th marked point into the surface sends the framing vector
of the drawing, at the centre, to minus the framing vector of the marked point. -/
theorem mfderiv_disc_planeCoord_frame (i : Fin n) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) (tubeCentre n i)
      (D.frame i) = -(D.mark i).vec := by
  rw [D.mfderiv_disc_planeCoord, D.planeEuclid_scale_smul_frame]
  have h := D.mfderiv_frameVec i
  have h2 := ContinuousLinearMap.map_neg (mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0) (D.frameVec i)
  exact h2.trans (congrArg Neg.neg h)

variable [Nonempty S'.surface.carrier]

/-- Near the top end of the `i`-th vertical strand, the chart of the tubes is a product with the
collar of the outgoing end of the cylinder, over the `i`-th marked point. -/
theorem isProductEnd_top (i : Fin n) :
    IsProductEnd (BordismB.cylinder S'.surface).outCollar D.nhd D.chart true (D.endPoint i)
      (D.mark i) := by
  obtain ⟨hk1, hk2, hk3⟩ := collarHeight_top
  refine ⟨rfl, rfl, fun q => D.disc i (D.planeCoord i q), fun u => 1 - collarProfile u,
    tube n i, 1, isOpen_tube n i, tubeCentre_mem_tube n i, one_pos, hk1, hk2, hk3, ?_, ?_, ?_⟩
  · show D.disc i (D.planeCoord i (tubeCentre n i)) = (D.mark i).pt
    rw [D.planeCoord_tubeCentre, D.disc_zero]
  · exact D.mfderiv_disc_planeCoord_frame i
  · intro q hq u hu
    refine ⟨⟨⟨i, hq⟩, hk2 u hu⟩, ?_⟩
    rw [D.chart_of_mem (p := (q.1, q.2, 1 - collarProfile u)) hq,
      cylinder_outCollar_eq S'.surface hu.1.le]

/-- Near the bottom end of the `i`-th vertical strand, the chart of the tubes is a product with
the collar of the incoming end of the cylinder read through the diffeomorphism `f`, over a
marked point which `f` carries to the `i`-th marked point. -/
theorem isProductEnd_bottom (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (i : Fin n) {p : MarkedPoint r S.surface} (hp : MarkedPoint.map f p = D.mark i) :
    IsProductEnd ((BordismB.cylinder S'.surface).inCollar ∘ Prod.map id f) D.nhd D.chart false
      (D.endPoint i) p := by
  obtain ⟨hk1, hk2, hk3⟩ := collarHeight_bottom
  have key : ∀ m : MarkedPoint r S'.surface, MarkedPoint.map f p = m → D.disc i 0 = m.pt →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) (tubeCentre n i)
        (D.frame i) = -m.vec →
      f.symm (D.disc i (D.planeCoord i (tubeCentre n i))) = p.pt ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f.symm (D.disc i (D.planeCoord i q)))
          (tubeCentre n i) (D.frame i) = -p.vec := by
    rintro m rfl h0 hv
    have hpt : D.disc i (D.planeCoord i (tubeCentre n i)) = f p.pt := by
      rw [D.planeCoord_tubeCentre, h0]
      rfl
    refine ⟨by rw [hpt]; exact f.symm_apply_apply p.pt, ?_⟩
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q))
        (tubeCentre n i) :=
      ((D.contMDiff_disc i).mdifferentiableAt (by simp)).comp (tubeCentre n i)
        (D.hasFDerivAt_planeCoord i (tubeCentre n i)).differentiableAt.mdifferentiableAt
    have hs : MDifferentiableAt (𝓡 2) (𝓡 2) f.symm
        (D.disc i (D.planeCoord i (tubeCentre n i))) :=
      f.symm.mdifferentiable (by simp) _
    have h3 := mfderiv_comp (tubeCentre n i) hs hg
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f.symm (D.disc i (D.planeCoord i q)))
          (tubeCentre n i) (D.frame i) =
        mfderiv (𝓡 2) (𝓡 2) f.symm (D.disc i (D.planeCoord i (tubeCentre n i)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) (tubeCentre n i)
            (D.frame i)) :=
      congrArg (fun L => L (D.frame i)) h3
    have key2 : ∀ (y : S'.surface.carrier), y = f p.pt → ∀ v : TangentSpace (𝓡 2) y,
        v = -mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec →
        mfderiv (𝓡 2) (𝓡 2) f.symm y v = -p.vec := by
      rintro y rfl v rfl
      exact (ContinuousLinearMap.map_neg (mfderiv (𝓡 2) (𝓡 2) f.symm (f p.pt))
        (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec)).trans
        (congrArg Neg.neg (mfderiv_symm_apply_mfderiv f p.pt p.vec))
    rw [h4]
    exact key2 _ hpt _ hv
  obtain ⟨h1, h2⟩ := key (D.mark i) hp (D.disc_zero i) (D.mfderiv_disc_planeCoord_frame i)
  refine ⟨?_, ?_, fun q => f.symm (D.disc i (D.planeCoord i q)), collarProfile,
    tube n i, 1, isOpen_tube n i, tubeCentre_mem_tube n i, one_pos, hk1, hk2, hk3, h1, h2, ?_⟩
  · show (D.mark i).colour = p.colour
    rw [← hp]
    rfl
  · show (D.mark i).positive = p.positive
    rw [← hp]
    rfl
  · intro q hq u hu
    refine ⟨⟨⟨i, hq⟩, hk2 u hu⟩, ?_⟩
    rw [D.chart_of_mem (p := (q.1, q.2, collarProfile u)) hq]
    show _ = (BordismB.cylinder S'.surface).inCollar
      (Manifold.halfLineMk u, f (f.symm (D.disc i (D.planeCoord i q))))
    rw [f.apply_symm_apply, cylinder_inCollar_eq S'.surface hu.1.le]

end MarkDiscs

namespace MarkDiscs

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)

omit [NeZero r] in
/-- If the domain of the chart is not empty, neither is the surface. -/
theorem nonempty_of_nhd (h : D.nhd.Nonempty) : Nonempty S'.surface.carrier := by
  obtain ⟨p, ⟨i, -⟩, -⟩ := h
  exact ⟨(D.mark i).pt⟩

omit [NeZero r] in
/-- The domain of the chart contains the middle of every vertical segment. -/
theorem nhd_nonempty (i : Fin n) : D.nhd.Nonempty :=
  ⟨((tubeCentre n i).1, (tubeCentre n i).2, 1 / 2), ⟨i, tubeCentre_mem_tube n i⟩, by norm_num⟩

/-- The graph of the vertical ribbons over the marked points of `S'`, in the cylinder over `S'`
whose incoming end is read through a diffeomorphism `f` which carries the marked points of `S`
onto those of `S'`: the drawing consists of the vertical strands over the points
`CGP.tubeCentre n i` of the square, and the embedding is the chart of the tubes. -/
def cylinderGraph (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks) :
    CobordismGraph (S := S) (S' := S') ((BordismB.cylinder S'.surface).relabelIn f hf) where
  bottom := D.points.boundary 0
  top := D.points.boundary 1
  diagram := D.points.diagram
  nhd := D.nhd
  chart := fun h => haveI := D.nonempty_of_nhd h; D.chart
  isOpen_nhd := D.isOpen_nhd
  support_subset_nhd := D.support_inter_openCube_subset
  contMDiffOn_chart := fun h => haveI := D.nonempty_of_nhd h; D.contMDiffOn_chart
  injOn_chart := fun h => haveI := D.nonempty_of_nhd h; D.injOn_chart
  preservesAt_chart := fun h p hp => haveI := D.nonempty_of_nhd h; D.preservesAt_chart hp
  bottom_end := by
    intro a ha
    obtain ⟨i, rfl⟩ := (D.mem_boundary_pts 0 a).1 ha
    have hm : D.mark i ∈ MarkedPoint.map f '' S.marks := hmarks ▸ D.mark_mem i
    obtain ⟨p, hp, hpm⟩ := hm
    have := D.nonempty_of_nhd (D.nhd_nonempty i)
    exact ⟨p, hp, D.nhd_nonempty i, D.isProductEnd_bottom f i hpm⟩
  marks_bottom := by
    intro p hp
    have hm : MarkedPoint.map f p ∈ S'.marks := hmarks ▸ mem_image_of_mem _ hp
    obtain ⟨i, hi⟩ := D.exists_mark _ hm
    have := D.nonempty_of_nhd (D.nhd_nonempty i)
    exact ⟨D.endPoint i, (D.mem_boundary_pts 0 _).2 ⟨i, rfl⟩, D.nhd_nonempty i,
      D.isProductEnd_bottom f i hi.symm⟩
  top_end := by
    intro a ha
    obtain ⟨i, rfl⟩ := (D.mem_boundary_pts 1 a).1 ha
    have := D.nonempty_of_nhd (D.nhd_nonempty i)
    exact ⟨D.mark i, D.mark_mem i, D.nhd_nonempty i, D.isProductEnd_top i⟩
  marks_top := by
    intro p hp
    obtain ⟨i, rfl⟩ := D.exists_mark p hp
    have := D.nonempty_of_nhd (D.nhd_nonempty i)
    exact ⟨D.endPoint i, (D.mem_boundary_pts 1 _).2 ⟨i, rfl⟩, D.nhd_nonempty i,
      D.isProductEnd_top i⟩

end MarkDiscs

end CGP
