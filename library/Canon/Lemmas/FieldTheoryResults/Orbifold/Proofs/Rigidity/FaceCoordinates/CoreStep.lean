/-
A traced graph in charts that are smooth where it is traced.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Orientation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.TetrahedraChange
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.CoreSmoothing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.ModelChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.TracedPerturbation

/-!
# Charts smooth where a graph is traced

The charts of the system of a triangulated bordism have the signs of their tetrahedra.  Let a graph
be traced in once differentiable charts of these signs that are smooth near the faces where the
traces arrive.  A homeomorphism of the space, at rest on the boundary and outside compact parts of
the open tetrahedra, gives charts that are smooth with their signs along the squares and traces.

Route: one smoothing of the charts on compact neighbourhoods of the squares and of the traces
without their ends, so small that the graph stays traced.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.preservesAt_orbifoldChart`: the signs of the charts.
* `FieldTheoryResults.Orbifold.Rigidity.exists_coreStep`: the smoothed system.
-/

open Set Filter Function Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates (closedTetrahedron)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}

/-- **The chart of a tetrahedron has its sign** inside the tetrahedron. -/
theorem preservesAt_orbifoldChart (k : Fin (orbifoldSystem t).card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ openTetrahedron) :
    (if (orbifoldSystem t).positive k then
        Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation ((orbifoldSystem t).chart k) p := by
  have hz : cellOfModel p ∈ Dual.openCell := fun i => by
    rw [← bary_modelPoint, modelPoint_cellOfModel]
    exact hp _
  have h := Dual.preservesAt_cellPoint t.isOfClass t.isFundamentalCycle (orbifoldTet t k) hz
  have hdet : (fderiv ℝ cellOfModel p).det < 0 := by
    rw [(hasFDerivAt_cellOfModel p).fderiv, clm_det_eq_det3]
    show det3 (revVector (1, 0, 0)) (revVector (0, 1, 0)) (revVector (0, 0, 1)) < 0
    norm_num [det3, revVector]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (Dual.cellPoint t.toTriangulation (orbifoldTet t k)) (cellOfModel p) :=
    ((Dual.hasMFDerivWithinAt_cellPoint t.isOfClass (orbifoldTet t k)
      (Dual.openCell_subset hz)).hasMFDerivAt (mem_of_superset (Dual.isOpen_openCell.mem_nhds hz)
        Dual.openCell_subset)).mdifferentiableAt
  refine (Manifold.Orientation.PreservesAt.comp h ?_ hd
    (hasFDerivAt_cellOfModel p).differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
      (eventually_of_mem (closedTetrahedron_mem_nhds hp) fun q hq => (chart_eq_cellPoint k hq).symm)
  rw [orbifoldSystem_positive]
  rcases Int.units_eq_one_or (t.sign (orbifoldTet t k)) with e | e <;> rw [e]
  · exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ (-spaceOrientation)
      spaceOrientation).2 (Or.inr ⟨hdet, (@neg_neg
        (_root_.Orientation ℝ (ℝ × ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ × ℝ)))) _
        spaceOrientation).symm⟩)
  · exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ spaceOrientation
      (-spaceOrientation)).2 (Or.inr ⟨hdet, rfl⟩)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}

/-- The derivative of a chart in changed coordinates is bijective. -/
theorem bijective_mfderiv_of_eventuallyEq_comp {c c' : ℝ × ℝ × ℝ → W.carrier}
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {y : ℝ × ℝ × ℝ} (hc' : c' =ᶠ[𝓝 y] c ∘ g)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (g y)) (hg : DifferentiableAt ℝ g y)
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (g y)))
    (hgbij : Bijective (fderiv ℝ g y)) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c' y) := by
  rw [hc'.mfderiv_eq, mfderiv_comp y hc hg.mdifferentiableAt, mfderiv_eq_fderiv]
  exact hbij.comp hgbij

/-- A graph is traced in charts that agree on the closed tetrahedra with those that trace it. -/
theorem IsTracedBy.congr_chart {T T' : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hTT' : ∀ a, EqOn (T' a) (T a) closedTetrahedron) :
    IsTracedBy G ribbonAt couponAt T' κ z n v μ := by
  have hsub : ∀ y ∈ openTetrahedron, y ∈ closedTetrahedron := fun y hy =>
    mem_of_mem_nhds (closedTetrahedron_mem_nhds hy)
  have hev : ∀ a, ∀ y ∈ openTetrahedron, T' a =ᶠ[𝓝 y] T a := fun a y hy =>
    eventually_of_mem (closedTetrahedron_mem_nhds hy) (hTT' a)
  refine
    { contDiffOn := hT.contDiffOn
      mem := hT.mem
      upright := hT.upright
      coupon := fun hn b q hq => ?_
      isLegTrace := hT.isLegTrace
      crossing := hT.crossing
      free := hT.free
      parameter := hT.parameter
      parameter_eq := hT.parameter_eq
      point := fun hn b l hl hμ => ?_
      velocity := fun hn b l hl => ?_
      framing := fun hn b l hl => ?_ }
  · refine (hT.coupon hn b q hq).trans (hTT' b (hsub _ (hT.mem b _ ?_))).symm
    refine ⟨hq.1, ?_⟩
    show (if _ then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
    split
    · exact hq.2
    · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  · refine (hTT' b.1 ?_).trans (hT.point hn b l hl hμ)
    rcases lt_or_eq_of_le hl.2 with h' | rfl
    · exact hsub _ ((hT.isLegTrace b).mem l ⟨hl.1, h'⟩)
    · have htr := hT.isLegTrace b
      have : (𝓝[Ico 0 (v b)] v b).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ico htr.pos.ne]; exact right_mem_Icc.2 htr.pos.le)
      exact FaceCoordinates.isCompact_closedTetrahedron.isClosed.mem_of_tendsto
        (((htr.contDiffOn.continuousOn _ ⟨htr.pos.le, le_rfl⟩).mono Ico_subset_Icc_self).tendsto)
        (eventually_nhdsWithin_of_forall fun u hu => hsub _ (htr.mem u hu))
  · rw [(hev b.1 _ ((hT.isLegTrace b).mem l hl)).mfderiv_eq]
    exact hT.velocity hn b l hl
  · rw [(hev b.1 _ ((hT.isLegTrace b).mem l hl)).mfderiv_eq]
    exact hT.framing hn b l hl

/-- **The core step.**  A graph traced in once differentiable charts with their signs, smooth near
the ends of the traces, is traced with the same ends in charts changed inside compact parts of the
open tetrahedra that are smooth with their signs along the squares and the traces. -/
theorem exists_coreStep (hG : IsDualShape t G ribbonAt couponAt) {e : W.carrier ≃ₜ W.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map e hB).chart a) openTetrahedron)
    (hbij : ∀ a, ∀ y ∈ openTetrahedron, Bijective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (((orbifoldSystem t).map e hB).chart a) y))
    (hsign : ∀ a, ∀ y ∈ openTetrahedron,
      (if (orbifoldSystem t).positive a then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation (((orbifoldSystem t).map e hB).chart a) y)
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ z n v μ)
    {S₀ : Fin (orbifoldSystem t).card → Set (ℝ × ℝ × ℝ)} (hSopen : ∀ a, IsOpen (S₀ a))
    (hSo : ∀ a, S₀ a ⊆ openTetrahedron)
    (hS : ∀ a, ∀ y ∈ S₀ a, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (((orbifoldSystem t).map e hB).chart a) y)
    (hSz : ∀ a, ∀ᶠ u in 𝓝[<] (v a), z a u ∈ S₀ a.1) :
    ∃ (h : W.carrier ≃ₜ W.carrier)
      (hh : h '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
      (g : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : Set (ℝ × ℝ × ℝ))
      (κ' : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
      (z' n' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ),
      (∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, h x = x) ∧
      IsCompact L ∧ L ⊆ openTetrahedron ∧ (∀ a, ∀ y ∉ L, g a y = y) ∧
      (∀ a, ∀ y ∈ closedTetrahedron, (((orbifoldSystem t).map e hB).map h hh).chart a y =
        ((orbifoldSystem t).map e hB).chart a (g a y)) ∧
      (∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
        ((((orbifoldSystem t).map e hB).map h hh).chart a) openTetrahedron) ∧
      (∀ a, ∀ y ∈ openTetrahedron, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        ((((orbifoldSystem t).map e hB).map h hh).chart a) y) ∧
        (if (orbifoldSystem t).positive a then
            Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation ((((orbifoldSystem t).map e hB).map h hh).chart a) y) ∧
      IsTracedBy G ribbonAt couponAt (((orbifoldSystem t).map e hB).map h hh).chart
        κ' z' n' v μ ∧
      (∀ a, ∀ p ∈ κ' a '' unitSquare ∪ ⋃ j, z' (a, j) '' Ico (0 : ℝ) (v (a, j)),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
          ((((orbifoldSystem t).map e hB).map h hh).chart a) p) ∧
      ∀ a, ∀ᶠ u in 𝓝[≤] (v a), z' a u = z a u ∧ n' a u = n a u := by
  classical
  let T := (orbifoldSystem t).map e hB
  have hsub : ∀ y ∈ openTetrahedron, y ∈ closedTetrahedron := fun y hy =>
    mem_of_mem_nhds (closedTetrahedron_mem_nhds hy)
  have hinj : ∀ a, InjOn (T.chart a) openTetrahedron := fun a p hp q hq h => by
    rcases T.eq_of_chart_eq_chart (openTetrahedron_subset_openStar hp) (hsub q hq) h with
      ⟨-, e'⟩ | ⟨i, -, -, hi, -⟩
    exacts [e', absurd hi (hp i).ne']
  -- the traces without their ends
  have hlast : ∀ a, ∃ l ∈ Ico (0 : ℝ) (v a), ∀ u ∈ Ico l (v a), z a u ∈ S₀ a.1 := fun a => by
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 (hSz a)
    exact ⟨max 0 l, ⟨le_max_left _ _, max_lt (hT.isLegTrace a).pos hl⟩,
      fun u hu => hls ⟨(le_max_right _ _).trans hu.1, hu.2⟩⟩
  choose l hl hlS using hlast
  have hzc : ∀ a, ContinuousOn (z a) (Icc 0 (v a)) := fun a =>
    (hT.isLegTrace a).contDiffOn.continuousOn
  set B : Fin (orbifoldSystem t).card → Set (ℝ × ℝ × ℝ) := fun a =>
    κ a '' unitSquare ∪ ⋃ j, z (a, j) '' Icc 0 (l (a, j)) with hBdef
  set B₀ : Set (ℝ × ℝ × ℝ) := ⋃ a, B a
  have hB₀ : IsCompact B₀ := isCompact_iUnion fun a =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hT.contDiffOn a).continuousOn).union
      (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn
        ((hzc (a, j)).mono (Icc_subset_Icc_right (hl (a, j)).2.le)))
  have hB₀o : B₀ ⊆ openTetrahedron := by
    simp only [B₀, hBdef, iUnion_subset_iff, union_subset_iff, image_subset_iff]
    exact fun a => ⟨hT.mem a, fun j u hu =>
      (hT.isLegTrace (a, j)).mem u ⟨hu.1, hu.2.trans_lt (hl (a, j)).2⟩⟩
  obtain ⟨r, hr, hrsub⟩ := hB₀.exists_cthickening_subset_open isOpen_openTetrahedron hB₀o
  set K := cthickening (r / 2) B₀
  set L := cthickening r B₀
  have hK : IsCompact K := hB₀.cthickening
  have hL : IsCompact L := hB₀.cthickening
  have hKL : K ⊆ interior L :=
    (cthickening_subset_thickening' hr (by linarith) _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  -- the ends inside the changed part
  have hroom : ∀ a, ∃ ρ > (0 : ℝ), ∀ u ∈ Ico (l a) (v a), z a u ∈ L →
      ∀ y, ‖y - z a u‖ < ρ → y ∈ S₀ a.1 := fun a => by
    have hc : IsCompact (z a '' Icc (l a) (v a) ∩ L) :=
      (isCompact_Icc.image_of_continuousOn ((hzc a).mono (Icc_subset_Icc_left (hl a).1))).inter hL
    have hs : z a '' Icc (l a) (v a) ∩ L ⊆ S₀ a.1 := by
      rintro _ ⟨⟨u, hu, rfl⟩, huL⟩
      rcases lt_or_eq_of_le hu.2 with h' | rfl
      · exact hlS a u ⟨hu.1, h'⟩
      · exact absurd (hT.isLegTrace a).finish (hrsub huL a.2).ne'
    obtain ⟨ρ, hρ, hρs⟩ := hc.exists_cthickening_subset_open (hSopen a.1) hs
    exact ⟨ρ, hρ, fun u hu huL y hy => hρs (mem_cthickening_of_dist_le y (z a u) ρ _
      ⟨mem_image_of_mem _ ⟨hu.1, hu.2.le⟩, huL⟩ (by rw [dist_eq_norm]; exact hy.le))⟩
  choose ρ hρ hρS using hroom
  have hdetc : ∀ᶠ A in 𝓝 (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)), 0 < A.det :=
    ContinuousLinearMap.continuous_det.continuousAt.eventually
      (eventually_gt_nhds (by simp [ContinuousLinearMap.det]))
  obtain ⟨δ, hδ, hδdet⟩ := Metric.eventually_nhds_iff.1 hdetc
  have hpert := hT.exists_perturb hG hC1 hinj hbij (L := fun _ => L) (fun _ => hL) (fun _ => hrsub)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r / 4 ∧ (∀ a, ε < ρ a / 2) ∧ ε < δ ∧ ε < 1 / 2 :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds (by positivity)).filter_mono
      nhdsWithin_le_nhds |>.and ((eventually_all.2 fun a => (eventually_lt_nhds
        (half_pos (hρ a))).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and
        ((eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds))))
  obtain ⟨ε, hpert, hε0, hεr, hερ, hεδ, hε2⟩ := (hpert.and hpos).exists
  -- the changes of coordinates
  choose g hg hgbij hgL hgO hgε hgs using fun a => exists_core_smoothing isOpen_openTetrahedron
    (hC1 a) (hbij a) hK hL hKL hrsub (hSo a) (hS a) hε0
  obtain ⟨k, hk, hT'⟩ := hpert g hg hgL hgε
  let H : Fin (orbifoldSystem t).card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := fun a =>
    { toFun := g a
      invFun := k a
      left_inv := (hk a).2.1
      right_inv := (hk a).2.2.1
      continuous_toFun := (hg a).continuous
      continuous_invFun := (hk a).1.continuous }
  obtain ⟨h, hh, hfix, hchart⟩ := exists_tetrahedraChange T H hL hrsub hgL
  have hchart' : ∀ a, ∀ y ∈ closedTetrahedron, (T.map h hh).chart a y = T.chart a (g a y) :=
    fun a y hy => (chart_map T h hh a y).trans (hchart a y hy)
  have hev : ∀ a, ∀ y ∈ openTetrahedron, (T.map h hh).chart a =ᶠ[𝓝 y] T.chart a ∘ g a :=
    fun a y hy => eventually_of_mem (closedTetrahedron_mem_nhds hy) (hchart' a)
  have hTd : ∀ a, ∀ y ∈ openTetrahedron,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (T.chart a) y := fun a y hy =>
    (hC1 a).contMDiffAt (isOpen_openTetrahedron.mem_nhds hy)
  have hA : ∀ a y, 0 < (fderiv ℝ (g a) y).det := fun a y => hδdet (by
    rw [dist_eq_norm]
    exact (hgε a y).2.trans_lt hεδ)
  have hA' : ∀ a y, Bijective (fderiv ℝ (g a) y) := fun a y =>
    bijective_of_norm_sub_id_lt (E := ℝ × ℝ × ℝ)
      (((hgε a y).2.trans hε2.le).trans_lt one_half_lt_one)
  have hbij' : ∀ a, ∀ y ∈ openTetrahedron,
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((T.map h hh).chart a) y) := fun a y hy =>
    bijective_mfderiv_of_eventuallyEq_comp (hev a y hy)
      ((hTd a _ (hgO a hy)).mdifferentiableAt one_ne_zero) ((hg a).differentiable one_ne_zero y)
      (hbij a _ (hgO a hy)) (hA' a y)
  refine ⟨h, hh, g, L, fun a => k a ∘ κ a, fun a => k a.1 ∘ z a,
    fun a u => fderiv ℝ (k a.1) (z a u) (n a u), hfix, hL, hrsub, hgL, hchart', fun a => ?_,
    fun a y hy => ⟨hbij' a y hy, ?_⟩, ?_, fun a p hp => ?_, fun a => ?_⟩
  · exact ((hC1 a).comp (hg a).contMDiff.contMDiffOn (hgO a)).congr fun y hy =>
      hchart' a y (hsub y hy)
  · refine (Manifold.Orientation.PreservesAt.comp (hsign a _ (hgO a hy)) ?_
      ((hTd a _ (hgO a hy)).mdifferentiableAt one_ne_zero)
      ((hg a).differentiable one_ne_zero y).mdifferentiableAt).congr_of_eventuallyEq
        (hev a y hy).symm
    split
    · exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ spaceOrientation
        spaceOrientation).2 (Or.inl ⟨hA a y, rfl⟩)
    · exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ (-spaceOrientation)
        (-spaceOrientation)).2 (Or.inl ⟨hA a y, rfl⟩)
  · exact hT'.congr_chart hchart'
  · -- the new points are near the smoothed ones
    have hnear : ∀ y, ‖k a y - y‖ ≤ ε := fun y => by
      conv_lhs => rw [show k a y - y = k a y - g a (k a y) by rw [(hk a).2.2.1 y], norm_sub_rev]
      exact (hgε a _).1
    have hpo : p ∈ openTetrahedron := by
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact hT'.mem a q hq
      · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hp
        exact (hT'.isLegTrace (a, j)).mem u hu
    have hBp : ∀ y ∈ B a, k a y ∈ interior K := fun y hy =>
      interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening
        (mem_thickening_iff.2 ⟨y, mem_iUnion.2 ⟨a, hy⟩, by
          rw [dist_eq_norm]
          linarith [hnear y, hεr]⟩)
    have hmem : p ∈ interior K ∪ S₀ a := by
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact Or.inl (hBp _ (Or.inl (mem_image_of_mem _ hq)))
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hp
      rcases le_or_gt u (l (a, j)) with h' | h'
      · exact Or.inl (hBp _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨hu.1, h'⟩⟩)))
      refine Or.inr ?_
      show k a (z (a, j) u) ∈ S₀ a
      by_cases huL : z (a, j) u ∈ L
      · exact hρS (a, j) u ⟨h'.le, hu.2⟩ huL _
          ((hnear _).trans_lt (by linarith [hρ (a, j), hερ (a, j)]))
      · rw [(hk a).2.2.2.1 _ huL]
        exact hlS (a, j) u ⟨h'.le, hu.2⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (hbij' a p hpo)
    filter_upwards [(isOpen_interior.union (hSopen a)).mem_nhds hmem,
      isOpen_openTetrahedron.mem_nhds hpo] with y hy hyo
    exact (hgs a y (hy.imp_left fun h' => interior_subset h')).1.congr_of_eventuallyEq (hev a y hyo)
  · -- the ends are kept
    have hend : z a (v a) ∉ L := fun h' => (hrsub h' a.2).ne' (hT.isLegTrace a).finish
    have hIcc : 𝓝[≤] (v a) ≤ 𝓝[Icc 0 (v a)] (v a) :=
      (nhdsWithin_Icc_eq_nhdsLE (hT.isLegTrace a).pos).ge
    filter_upwards [hIcc ((hzc a (v a) ⟨(hT.isLegTrace a).pos.le, le_rfl⟩).preimage_mem_nhdsWithin
      (hL.isClosed.isOpen_compl.mem_nhds hend))] with u hu
    have hid : k a.1 =ᶠ[𝓝 (z a u)] id :=
      eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hu) (hk a.1).2.2.2.1
    refine ⟨hid.self_of_nhds, ?_⟩
    rw [hid.fderiv_eq, fderiv_id]
    rfl

end FieldTheoryResults.Orbifold.Rigidity

end
