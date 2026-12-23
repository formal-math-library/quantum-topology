/-
The vertical ribbons of the cylinder in the surgered cylinder.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.DGGPR.Proofs.Spanning.Compression.CarrySurgery
import Canon.DGGPR.Proofs.Spanning.Compression.ThinTube
import Canon.DGGPR.Proofs.Spanning.Compression.Verticals

/-!
# The vertical ribbons carried into the surgered cylinder

The identity graph of the cylinder, carried by the gluing map of the surgery, is a graph of the
surgered cylinder, and it has a neighbourhood off the thin tube about the new core.

## Main results

* `DGGPR.Spanning.BandSurgery.exists_carriedGraph`.
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

variable (F : ClosedOrientedManifold 2)

/-- Near the end the incoming collar of the cylinder is at the same time in the product. -/
theorem cylinder_inCollar_eq_swap {u : EuclideanHalfSpace 1}
    (hu : Manifold.halfLineCoord u ≤ 1 / 16) (x : F.carrier) :
    ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ 1 / 16 ∧
      (productCylinder F).inCollar (x, u) = (x, t) ∧
        (cylinder F).inCollar (u, x) = cylinderSwap F (x, t) := by
  refine ⟨((productCylinder F).inCollar (x, u)).2, ?_, rfl,
    (cylinder F).toOtherDiffeomorph.injective (cylinderPair_inCollar F (x, u) hu).symm⟩
  show (Canon.Manifold.intervalCollar u : ℝ) ≤ 1 / 16
  rw [Canon.Manifold.coe_intervalCollar,
    Canon.Manifold.collarProfile_of_le (s := Canon.Manifold.halfLineCoord u) hu]
  exact hu

/-- Near the end the outgoing collar of the cylinder is at the same time in the product. -/
theorem cylinder_outCollar_eq_swap {u : EuclideanHalfSpace 1}
    (hu : Manifold.halfLineCoord u ≤ 1 / 16) (x : F.carrier) :
    ∃ t : Icc (0 : ℝ) 1, 15 / 16 ≤ (t : ℝ) ∧
      (productCylinder F).outCollar (x, u) = (x, t) ∧
        (cylinder F).outCollar (u, x) = cylinderSwap F (x, t) := by
  refine ⟨((productCylinder F).outCollar (x, u)).2, ?_, rfl,
    (cylinder F).toOtherDiffeomorph.injective (cylinderPair_outCollar F (x, u) hu).symm⟩
  show (15 / 16 : ℝ) ≤ (Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar u) : ℝ)
  rw [Canon.Manifold.coe_intervalFlip_apply, Canon.Manifold.coe_intervalCollar,
    Canon.Manifold.collarProfile_of_le (s := Canon.Manifold.halfLineCoord u) hu]
  change Canon.Manifold.halfLineCoord u ≤ 1 / 16 at hu
  linarith

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The points of the cylinder carried off the thin tube. -/
def safeSet : Set (cylinder S.surface).carrier :=
  B.exterior ∩ B.carry ⁻¹' B.thinTubeᶜ

theorem isOpen_safeSet : IsOpen B.safeSet :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hx => ((B.isLocalDiffeomorphAt_carry hx).contMDiffAt.continuousAt).continuousWithinAt)
    B.isOpen_exterior B.isClosed_thinTube.isOpen_compl

theorem swap_mem_safeSet_of_time {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∉ Ioo (1 / 4 : ℝ) (3 / 4))
    (x : S.surface.carrier) : cylinderSwap S.surface (x, t) ∈ B.safeSet :=
  ⟨B.mem_exterior_of_ne fun e => ht (e ▸ Canon.middleTime_mem_Ioo 0),
    B.carry_notMem_thinTube_of_time ht x⟩

theorem mark_mem_safeSet {q : MarkedPoint C S.surface} (hq : q ∈ S.marks) (s : ℝ) :
    CGP.cylinderPoint S.surface s q.pt ∈ B.safeSet := by
  have e : CGP.cylinderPoint S.surface s q.pt =
      cylinderSwap S.surface (q.pt, intervalReparam (projIcc 0 1 zero_le_one s)) := by
    rw [cylinderSwap_apply, Diffeomorph.symm_apply_apply, CGP.cylinderPoint]
  rw [e]
  exact ⟨B.mark_mem_exterior hq _, B.carry_mark_notMem_thinTube hq _⟩

/-- Near the end the incoming collar of the surgered cylinder is the carried one. -/
theorem inCollar_eq_carry {u : EuclideanHalfSpace 1}
    (hu : Manifold.halfLineCoord u ≤ B.shrink / 8) (x : S.surface.carrier) :
    B.manifold.inCollar (u, x) = B.carry ((cylinder S.surface).inCollar (u, x)) ∧
      (cylinder S.surface).inCollar (u, x) ∈ B.safeSet := by
  have h16 : Manifold.halfLineCoord u ≤ 1 / 16 :=
    hu.trans (by linarith [B.shrink_le, B.shrink_pos])
  obtain ⟨t, ht, e, e'⟩ := cylinder_inCollar_eq_swap S.surface h16 x
  refine ⟨?_, e' ▸ B.swap_mem_safeSet_of_time (fun h => by linarith [h.1]) x⟩
  rw [e']
  show ofOtherDiffeomorph B.surgered (B.surgered.inCollar (x, u)) =
    ofOtherDiffeomorph B.surgered (B.glue ((cylinderSwap S.surface).symm _))
  rw [B.inCollar_eq, Diffeomorph.symm_apply_apply]
  exact congrArg (fun q => ofOtherDiffeomorph B.surgered (B.glue q))
    ((congrArg (fun v => (productCylinder S.surface).inCollar (x, v))
      (Canon.Manifold.shrinkCoord_of_le B.shrink_pos hu)).trans e)

/-- Near the end the outgoing collar of the surgered cylinder is the carried one. -/
theorem outCollar_eq_carry {u : EuclideanHalfSpace 1}
    (hu : Manifold.halfLineCoord u ≤ B.shrink / 8) (x : S.surface.carrier) :
    B.manifold.outCollar (u, x) = B.carry ((cylinder S.surface).outCollar (u, x)) ∧
      (cylinder S.surface).outCollar (u, x) ∈ B.safeSet := by
  have h16 : Manifold.halfLineCoord u ≤ 1 / 16 :=
    hu.trans (by linarith [B.shrink_le, B.shrink_pos])
  obtain ⟨t, ht, e, e'⟩ := cylinder_outCollar_eq_swap S.surface h16 x
  refine ⟨?_, e' ▸ B.swap_mem_safeSet_of_time (fun h => by linarith [h.2]) x⟩
  rw [e']
  show ofOtherDiffeomorph B.surgered (B.surgered.outCollar (x, u)) =
    ofOtherDiffeomorph B.surgered (B.glue ((cylinderSwap S.surface).symm _))
  rw [B.outCollar_eq, Diffeomorph.symm_apply_apply]
  exact congrArg (fun q => ofOtherDiffeomorph B.surgered (B.glue q))
    ((congrArg (fun v => (productCylinder S.surface).outCollar (x, v))
      (Canon.Manifold.shrinkCoord_of_le B.shrink_pos hu)).trans e)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The carried vertical ribbons.** -/
theorem exists_carriedGraph :
    ∃ T : CobordismGraph (S := S) (S' := S) B.manifold,
      T.figure = verticalFigure S (fun t x => B.carry (swapPoint S.surface t x)) ∧
        ∀ h, ∀ p ∈ T.nhd, T.chart h p ∉ B.thinTube := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  let N : Set (ℝ × ℝ × ℝ) := {p ∈ D.nhd | ∀ h, D.chart h p ∈ B.safeSet}
  have hN : IsOpen N := by
    by_cases h : D.nhd.Nonempty
    · have e : N = D.nhd ∩ D.chart h ⁻¹' B.safeSet :=
        Set.ext fun p => ⟨fun hp => ⟨hp.1, hp.2 h⟩, fun hp => ⟨hp.1, fun _ => hp.2⟩⟩
      rw [e]
      exact ContinuousOn.isOpen_inter_preimage
        (fun p hp => (D.contMDiffAt_chart h hp).continuousAt.continuousWithinAt)
        D.graph.isOpen_nhd B.isOpen_safeSet
    · rw [show N = ∅ from eq_empty_of_forall_notMem fun p hp => h ⟨p, hp.1⟩]
      exact isOpen_empty
  have hsafe : ∀ i (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      (((CGP.tubeCentre n i).1, (CGP.tubeCentre n i).2, s) : ℝ × ℝ × ℝ) ∈ N := fun i s hs =>
    ⟨⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, hs⟩, fun h => by
      rw [D.chart_of_mem h (CGP.tubeCentre_mem_tube n i), Prod.mk.eta, D.coord_centre]
      exact B.mark_mem_safeSet (D.mark_mem i) s⟩
  have hne : ∀ i : Fin n, N.Nonempty := fun i => ⟨_, hsafe i (1 / 2) (by norm_num)⟩
  have hDne : N.Nonempty → D.nhd.Nonempty := fun h => h.mono (sep_subset _ _)
  have hδ : 0 < B.shrink / 8 := by linarith [B.shrink_pos]
  have hl : ∀ {δ : ℝ} (u : ℝ), u ∈ Ioo 0 (min δ (B.shrink / 8)) →
      Manifold.halfLineCoord (Manifold.halfLineMk u) ≤ B.shrink / 8 := fun u hu => by
    rw [Manifold.halfLineCoord, Manifold.halfLineMk]
    simpa [max_eq_left hu.1.le] using hu.2.le.trans (min_le_right _ _)
  have hend : ∀ (i : Fin n) (top : Bool),
      IsProductEnd (bif top then B.manifold.outCollar else B.manifold.inCollar) N
        (B.carry ∘ D.chart (hDne (hne i))) top (D.endPoint i) (D.mark i) := by
    intro i top
    cases top
    · obtain ⟨h1, h2, g, k, U, δ, hU, haU, hδ', hk1, hk2, hk3, hg1, hg2, hq⟩ :=
        D.isProductEnd_bottom i
      refine ⟨h1, h2, g, k, U, min δ (B.shrink / 8), hU, haU, lt_min hδ' hδ,
        hk1.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
        fun u hu => hk2 u (Ioo_subset_Ioo_right (min_le_left _ _) hu), hk3, hg1, hg2,
        fun q hqU u hu => ?_⟩
      obtain ⟨hm, hc⟩ := hq q hqU u (Ioo_subset_Ioo_right (min_le_left _ _) hu)
      obtain ⟨e1, e2⟩ := B.inCollar_eq_carry (hl u hu) (g q)
      exact ⟨⟨hm, fun _ => hc ▸ e2⟩, (congrArg B.carry hc).trans e1.symm⟩
    · obtain ⟨h1, h2, g, k, U, δ, hU, haU, hδ', hk1, hk2, hk3, hg1, hg2, hq⟩ :=
        D.isProductEnd_top i
      refine ⟨h1, h2, g, k, U, min δ (B.shrink / 8), hU, haU, lt_min hδ' hδ,
        hk1.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
        fun u hu => hk2 u (Ioo_subset_Ioo_right (min_le_left _ _) hu), hk3, hg1, hg2,
        fun q hqU u hu => ?_⟩
      obtain ⟨hm, hc⟩ := hq q hqU u (Ioo_subset_Ioo_right (min_le_left _ _) hu)
      obtain ⟨e1, e2⟩ := B.outCollar_eq_carry (hl u hu) (g q)
      exact ⟨⟨hm, fun _ => hc ▸ e2⟩, (congrArg B.carry hc).trans e1.symm⟩
  let T : CobordismGraph (S := S) (S' := S) B.manifold :=
    { bottom := D.graph.bottom
      top := D.graph.top
      diagram := D.graph.diagram
      nhd := N
      chart := fun h => B.carry ∘ D.chart (hDne h)
      isOpen_nhd := hN
      support_subset_nhd := by
        rintro p ⟨hp | hp, hcube⟩
        · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
          exact hsafe i s hcube.2
        · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
          exact c.elim0
      contMDiffOn_chart := fun h p hp => ((B.isLocalDiffeomorphAt_carry
        (hp.2 (hDne h)).1).contMDiffAt.comp p (D.contMDiffAt_chart (hDne h) hp.1)).contMDiffWithinAt
      injOn_chart := fun h p hp q hq e => D.graph.injOn_chart (hDne h) hp.1 hq.1
        (B.injOn_carry (hp.2 (hDne h)).1 (hq.2 (hDne h)).1 e)
      preservesAt_chart := fun h p hp => (B.preservesAt_carry (hp.2 (hDne h)).1).comp
        (D.graph.preservesAt_chart (hDne h) p hp.1)
        ((B.isLocalDiffeomorphAt_carry (hp.2 (hDne h)).1).mdifferentiableAt (by simp))
        ((D.contMDiffAt_chart (hDne h) hp.1).mdifferentiableAt (by simp))
      bottom_end := by
        rintro _ ⟨i, rfl⟩
        exact ⟨D.mark i, D.mark_mem i, hne i, hend i false⟩
      marks_bottom := fun p hp => by
        obtain ⟨i, rfl⟩ := D.exists_mark p hp
        exact ⟨_, ⟨i, rfl⟩, hne i, hend i false⟩
      top_end := by
        rintro _ ⟨i, rfl⟩
        exact ⟨D.mark i, D.mark_mem i, hne i, hend i true⟩
      marks_top := fun p hp => by
        obtain ⟨i, rfl⟩ := D.exists_mark p hp
        exact ⟨_, ⟨i, rfl⟩, hne i, hend i true⟩ }
  refine ⟨T, ?_, fun h p hp => (hp.2 (hDne h)).2⟩
  have hmap : T.figure = D.graph.figure.map B.carry := by
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)
    · rw [CobordismGraph.mem_figure_fst_iff]
      constructor
      · rintro ⟨h, w, hw, hc, rfl⟩
        have hm : w.1 ∈ N := T.support_subset_nhd
          ⟨D.graph.diagram.support_eq_figure.ge (Or.inl (mem_image_of_mem _ hw)), hc⟩
        exact ⟨_, (D.graph.mem_figure_fst_iff _).2 ⟨hDne h, w, hw, hc, rfl⟩,
          map_pushPoint w
            ((B.isLocalDiffeomorphAt_carry (hm.2 (hDne h)).1).mdifferentiableAt (by simp))
            ((D.contMDiffAt_chart (hDne h) hm.1).mdifferentiableAt (by simp))⟩
      · rintro ⟨z₀, hz₀, rfl⟩
        obtain ⟨h, w, hw, hc, rfl⟩ := (D.graph.mem_figure_fst_iff z₀).1 hz₀
        have hm : w.1 ∈ N := T.support_subset_nhd
          ⟨D.graph.diagram.support_eq_figure.ge (Or.inl (mem_image_of_mem _ hw)), hc⟩
        exact ⟨⟨_, hm⟩, w, hw, hc, (map_pushPoint w
          ((B.isLocalDiffeomorphAt_carry (hm.2 h).1).mdifferentiableAt (by simp))
            ((D.contMDiffAt_chart h hm.1).mdifferentiableAt (by simp))).symm⟩
    · obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (T.mem_figure_snd_iff z).1 hz
      exact c.elim0
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (D.graph.mem_figure_snd_iff z₀).1 hz₀
      exact c.elim0
  rw [hmap, D.figure_graph, ← verticalFigure_swapPoint]
  refine Prod.ext ?_ (image_empty _)
  show _ '' (verticalFigure S (swapPoint S.surface)).1 = _
  rw [verticalFigure_fst, verticalFigure_fst, ribbonsOver, ribbonsOver, image_iUnion₂]
  refine iUnion_congr fun q => iUnion_congr fun hq => ?_
  rw [image_iUnion₂]
  refine iUnion_congr fun t => iUnion_congr fun ht => ?_
  have hc : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) B.carry (swapPoint S.surface t q.pt) :=
    (B.isLocalDiffeomorphAt_carry (B.mark_mem_exterior hq _)).mdifferentiableAt (by simp)
  exact image_coreFigure (f := id) (Ψ' := fun p => B.carry (swapPoint S.surface p.1 p.2)) hc
    (mdifferentiableAt_swapPoint S.surface ht q.pt)
    (MDifferentiableAt.comp (g := B.carry) (t, q.pt) hc
      (mdifferentiableAt_swapPoint S.surface ht q.pt)) (hasDerivAt_id t) one_pos
    (Eventually.of_forall fun _ => rfl)

end BandSurgery

end DGGPR.Spanning

end
