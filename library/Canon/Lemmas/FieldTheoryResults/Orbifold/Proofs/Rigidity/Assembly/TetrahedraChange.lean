/-
Systems changed inside their tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementMaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Axis
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap

/-!
# Changes inside the tetrahedra of a system

Homeomorphisms of the open tetrahedra with compact support are together one homeomorphism of the
space, which fixes the free faces.  The system that it carries is regular as soon as the
tetrahedra are smooth with their signs at the images of the pieces of the model, and regular at
the common and free faces; its dual graph then consists of these images and the old crossings.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_tetrahedraChange`: the homeomorphism.
* `FieldTheoryResults.Orbifold.Rigidity.isRegular_map_of_change`: regularity of the changed system.
* `FieldTheoryResults.Orbifold.Rigidity.marksMatch_map_of_change`: marked points stay matched.
* `FieldTheoryResults.Orbifold.Rigidity.innerFigure_map_of_change`: the dual graph of the changed system.
-/

open Set Function Filter Metric Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB DGGPR

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

section Space

variable {W : Type} [TopologicalSpace W] [T2Space W] {B : Set W} (T : TetraSystem W B)

/-- The open tetrahedra of a system are open pieces of the space. -/
theorem isOpenEmbedding_chart :
    IsOpenEmbedding fun x : Fin T.card × openTetrahedron => T.chart x.1 x.2 := by
  set j := fun x : Fin T.card × openTetrahedron => T.chart x.1 x.2
  have hone : ∀ {t t' : Fin T.card} {p p' : ℝ × ℝ × ℝ}, p ∈ openTetrahedron →
      bary p' ∈ stdSimplex ℝ (Fin 4) → T.chart t p = T.chart t' p' → t = t' ∧ p = p' :=
    fun hp hp' h => by
      rcases T.eq_of_chart_eq_chart (openTetrahedron_subset_openStar hp) hp' h with
        e | ⟨i, -, -, hi, -⟩
      exacts [e, absurd hi (hp i).ne']
  have hc : Continuous j := continuous_prod_of_discrete_left.2 fun t =>
    ((T.continuousOn_chart t).mono fun _ hp => openTetrahedron_mem_stdSimplex hp).domRestrict
  refine .of_continuous_injective_isOpenMap hc (fun x y h => ?_) fun U hU => ?_
  · obtain ⟨e, e'⟩ := hone x.2.2 (openTetrahedron_mem_stdSimplex y.2.2) h
    exact Prod.ext e (Subtype.ext e')
  · have hcomp : IsCompact ({p | bary p ∈ stdSimplex ℝ (Fin 4)} : Set (ℝ × ℝ × ℝ)) := by
      have e : ({p | bary p ∈ stdSimplex ℝ (Fin 4)} : Set (ℝ × ℝ × ℝ)) =
          (fun y : Fin 4 → ℝ => ∑ i, y i • vertex i) '' stdSimplex ℝ (Fin 4) := by
        refine Set.ext fun p => ⟨fun hp => ⟨_, hp, sum_bary_smul_vertex p⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        simpa [bary_combination _ hy.2] using hy
      exact e ▸ (isCompact_stdSimplex ℝ (Fin 4)).image (by fun_prop)
    set O : Fin T.card → Set (ℝ × ℝ × ℝ) := fun t => Subtype.val '' ((fun q => (t, q)) ⁻¹' U)
    have hO : ∀ t, IsOpen (O t) := fun t =>
      isOpen_openTetrahedron.isOpenMap_subtype_val _
        (hU.preimage (continuous_const.prodMk continuous_id))
    have heq : (j '' U)ᶜ = ⋃ t, T.chart t '' ({p | bary p ∈ stdSimplex ℝ (Fin 4)} \ O t) := by
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨t, y, rfl⟩ := T.cell_surjective x
        have e : bary (∑ i, y i • vertex i) = ⇑y := bary_combination _ y.2.2
        have hm : bary (∑ i, y i • vertex i) ∈ stdSimplex ℝ (Fin 4) := e.symm ▸ y.2
        have hy : T.chart t (∑ i, y i • vertex i) = T.cell t y :=
          (T.chart_of_mem hm).trans (congrArg (T.cell t) (Subtype.ext e))
        refine mem_iUnion.2 ⟨t, _, ⟨hm, fun ⟨q, hq, hqe⟩ => hx ⟨(t, q), hq, ?_⟩⟩, hy⟩
        show T.chart t (q : ℝ × ℝ × ℝ) = _
        rw [hqe, hy]
      · obtain ⟨t, p, ⟨hp, hpO⟩, rfl⟩ := mem_iUnion.1 hx
        rintro ⟨⟨s, q⟩, hq, e⟩
        obtain ⟨rfl, rfl⟩ := hone q.2 hp e
        exact hpO ⟨q, hq, rfl⟩
    rw [← isClosed_compl_iff, heq]
    exact isClosed_iUnion_of_finite fun t => ((hcomp.diff (hO t)).image_of_continuousOn
      ((T.continuousOn_chart t).mono sdiff_subset)).isClosed

/-- **Homeomorphisms of the open tetrahedra with compact support are one homeomorphism of the
space**, which fixes the free faces. -/
theorem exists_tetrahedraChange (H : Fin T.card → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openTetrahedron)
    (hH : ∀ t, ∀ p ∉ K, H t p = p) :
    ∃ h : W ≃ₜ W, h '' B = B ∧ (∀ x ∈ B, h x = x) ∧
      ∀ t p, bary p ∈ stdSimplex ℝ (Fin 4) → h (T.chart t p) = T.chart t (H t p) := by
  have hmem : ∀ t p, H t p ∈ openTetrahedron ↔ p ∈ openTetrahedron := fun t p => by
    by_cases hp : p ∈ K
    · refine iff_of_true (hKo (by_contra fun h => h ?_)) (hKo hp)
      rwa [(H t).injective (hH t _ h)]
    · rw [hH t p hp]
  let r : (Fin T.card × openTetrahedron) ≃ₜ (Fin T.card × openTetrahedron) :=
    { toFun := fun x => (x.1, ⟨H x.1 x.2, (hmem _ _).2 x.2.2⟩)
      invFun := fun x => (x.1, ⟨(H x.1).symm x.2,
        (hmem x.1 _).1 (by rw [Homeomorph.apply_symm_apply]; exact x.2.2)⟩)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := continuous_prod_of_discrete_left.2 fun t => continuous_const.prodMk
        (((H t).continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := continuous_prod_of_discrete_left.2 fun t => continuous_const.prodMk
        (((H t).symm.continuous.comp continuous_subtype_val).subtype_mk _) }
  obtain ⟨h, hj, hfix⟩ := Canon.exists_homeomorph_extend (isOpenEmbedding_chart T) r
    (K := univ ×ˢ (Subtype.val ⁻¹' K))
    (isCompact_univ.prod (Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      fun p hp => ⟨⟨p, hKo hp⟩, rfl⟩))
    (fun x hx => Prod.ext rfl (Subtype.ext (hH x.1 x.2 fun h => hx ⟨trivial, h⟩)))
  have hbd : ∀ x ∈ B, h x = x := fun x hx => by
    refine hfix x ?_
    rintro ⟨⟨t, p⟩, -, rfl⟩
    obtain ⟨i, hi, -⟩ := (T.chart_mem_iff (openTetrahedron_subset_openStar p.2)).1 hx
    exact (p.2 i).ne' hi
  refine ⟨h, Subset.antisymm ?_ fun x hx => ⟨x, hx, hbd x hx⟩, hbd, fun t p hp => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hbd x hx]
  · by_cases ho : p ∈ openTetrahedron
    · exact hj (t, ⟨p, ho⟩)
    · rw [hH t p fun hk => ho (hKo hk)]
      refine hfix _ ?_
      rintro ⟨⟨s, q⟩, -, e⟩
      rcases T.eq_of_chart_eq_chart (openTetrahedron_subset_openStar q.2) hp e with
        ⟨-, rfl⟩ | ⟨i, -, -, hi, -⟩
      exacts [ho q.2, (q.2 i).ne' hi]

end Space

section Changed

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {H : Fin T.card → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
  {K : Set (ℝ × ℝ × ℝ)} {h : V.carrier ≃ₜ V.carrier}
  {hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
  (hh : ∀ t p, bary p ∈ stdSimplex ℝ (Fin 4) → h (T.chart t p) = T.chart t (H t p))

include hh in
/-- Inside a tetrahedron the changed chart is the old one after the change. -/
theorem chart_map_eventuallyEq {t : Fin T.card} {p : ℝ × ℝ × ℝ} (hp : p ∈ openTetrahedron) :
    (T.map h hB).chart t =ᶠ[𝓝 p] T.chart t ∘ H t := by
  filter_upwards [isOpen_openTetrahedron.mem_nhds hp] with q hq
  rw [chart_map, hh t q (openTetrahedron_mem_stdSimplex hq)]
  rfl

/-- The pieces of the model are inside the tetrahedron. -/
theorem regularSet_subset_openTetrahedron {p : ℝ × ℝ × ℝ}
    (hp : p ∈ square '' unitSquare ∪ ⋃ j, leg j '' Ico (0 : ℝ) 1) : p ∈ openTetrahedron := by
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · exact square_mem_openTetrahedron hq
  · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact leg_mem_openTetrahedron j hs

variable (hK : IsCompact K) (hKo : K ⊆ openTetrahedron) (hH : ∀ t, ∀ p ∉ K, H t p = p)
include hh hK hKo hH

/-- Near the barycentre of a face the changed tetrahedron is the old one. -/
theorem eventually_chart_map_inward (a : Fin T.card × Fin 4) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      (T.map h hB).chart a.1 (inward a.2 w.1 w.2.1 w.2.2) =
        T.chart a.1 (inward a.2 w.1 w.2.1 w.2.2) := by
  have h0 : faceDiffeo a.2 0 ∉ K := fun hk => by
    have := hKo hk a.2
    rw [bary_faceDiffeo_self] at this
    simp at this
  filter_upwards [(faceDiffeo a.2).continuous.continuousAt.preimage_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds h0), ball_mem_nhds (0 : ℝ × ℝ × ℝ)
      (show (0 : ℝ) < 1 / 12 by norm_num)] with w hw hb hs
  rw [chart_map, ← faceDiffeo_apply, hh _ _ (faceDiffeo_mem_openStar a.2 hb hs).1, hH _ _ hw]

/-- Near the barycentre of a common face the changed sewn chart is the old one. -/
theorem sew_map_eventuallyEq (a b : Fin T.card × Fin 4) :
    (T.map h hB).sew a b =ᶠ[𝓝 0] T.sew a b := by
  have hc : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2) := by fun_prop
  have hneg := hc.tendsto' 0 0 (by simp)
  filter_upwards [hneg.eventually (eventually_chart_map_inward hh hK hKo hH (hB := hB) a),
    eventually_chart_map_inward hh hK hKo hH (hB := hB) b] with w ha hb
  simp only [sew]
  split <;> rename_i hw
  · exact ha (by show 0 ≤ -w.2.2; linarith)
  · exact hb (not_le.1 hw).le

/-- The changed system has the old germs at the free faces. -/
theorem chart_map_inward_germ (a : Fin T.card × Fin 4) :
    (fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0]
      fun z => (T.map h hB).chart a.1 (inward a.2 z.1 z.2 0) := by
  have hc : Continuous fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ)) := by fun_prop
  filter_upwards [(hc.tendsto' 0 0 rfl).eventually
    (eventually_chart_map_inward hh hK hKo hH (hB := hB) a)] with z hz
  exact (hz le_rfl).symm

/-- **The changed system is regular** when the tetrahedra are smooth with their signs at the
images of the pieces and regular at the faces. -/
theorem isRegular_map_of_change (hdet : ∀ t x, 0 < (fderiv ℝ (H t) x).det)
    (hreg : ∀ t, ∀ p ∈ square '' unitSquare ∪ ⋃ j, leg j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart t) (H t p) ∧
        (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            V.orientation (T.chart t) (H t p))
    (hsew : ∀ a b, T.mate a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.sew a b) 0)
    (hcol : ∀ a, T.mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v))) :
    (T.map h hB).IsRegular where
  chart_regular t p hp := by
    obtain ⟨hl, ho⟩ := hreg t p hp
    have he := chart_map_eventuallyEq hh (hB := hB) (t := t) (regularSet_subset_openTetrahedron hp)
    have hd : DifferentiableAt ℝ (H t) p := (H t).contMDiff.contDiff.differentiable (by simp) p
    refine ⟨(IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier
      ((H t).isLocalDiffeomorph p) hl).congr_of_eventuallyEq he, ?_⟩
    refine (Manifold.Orientation.PreservesAt.comp ho ?_ (hl.mdifferentiableAt (by simp))
      hd.mdifferentiableAt).congr_of_eventuallyEq he.symm
    show (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt _ _ p
    by_cases hpos : T.positive t
    · rw [if_pos hpos]
      exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ _ _).2 (Or.inl ⟨hdet t p, rfl⟩)
    · rw [if_neg hpos]
      exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ (-spaceOrientation)
        (-spaceOrientation)).2 (Or.inl ⟨hdet t p, rfl⟩)
  sew_regular a b hm :=
    (hsew a b hm).congr_of_eventuallyEq (sew_map_eventuallyEq hh hK hKo hH (hB := hB) a b)
  collar_regular a hm := by
    obtain ⟨δ, hδ, hg⟩ := hcol a hm
    obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1
      (eventually_chart_map_inward hh hK hKo hH (hB := hB) a)
    have key : ∀ u v s : ℝ, |u| < ε → |v| < ε → 0 ≤ s → s < ε →
        (T.map h hB).chart a.1 (inward a.2 u v s) = T.chart a.1 (inward a.2 u v s) :=
      fun u v s hu hv hs hs' => @hev (u, v, s) (by
        simp [dist_zero_right, Prod.norm_def, hu, hv, abs_of_nonneg hs, hs']) hs
    refine ⟨min δ ε, lt_min hδ hε, hg.imp (Exists.imp fun g => And.imp_right fun he => ?_)
      (Exists.imp fun g => And.imp_right fun he => ?_)⟩
    all_goals
      intro u v s hu hv hs hs'
      rw [key u v s (hu.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _)) hs
        (hs'.trans_le (min_le_right _ _))]
      exact he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hs
        (hs'.trans_le (min_le_left _ _))

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The dual graph of the changed system** consists of the images of the changed pieces and of
the old crossings. -/
theorem innerFigure_map_of_change (d : T.DualData C)
    (hreg : ∀ t, ∀ p ∈ square '' unitSquare ∪ ⋃ j, leg j '' Ico (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) (H t p)) :
    (d.map h hB).innerFigure =
      (⨆ t, Figure.image (𝓡∂ (2 + 1)) (T.chart t) (Figure.map (H t)
        (pieceFigure (T.positive t) (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t))))) ⊔
      ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) (T.sew a b) (crossFigure (d.obj a)) := by
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun t => ?_)
    (iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => ?_)
  · rw [image_figureMap _ _ _ fun z hz => ?_]
    · refine SurgeryHQFT.OpenBook.Cell.image_congr_germ (fun z hz => ?_) fun w hw => ?_
      · obtain ⟨j, u, hu, -, -, -, -, -, rfl⟩ := hz
        exact chart_map_eventuallyEq hh (leg_mem_openTetrahedron j hu)
      · rw [eq_of_mem_singleton hw]
        funext q
        exact (chart_map_eventuallyEq hh (hB := hB) (t := t)
          (square_mem_openTetrahedron (T.plaque_coord_mem t q.2))).self_of_nhds
    · obtain ⟨j, u, hu, -, -, -, -, -, rfl⟩ := hz
      exact ⟨hreg t _ (leg_mem_regularSet j hu),
        (H t).contMDiff.contDiff.differentiable (by simp) _⟩
  · refine SurgeryHQFT.OpenBook.Cell.image_congr_germ (fun z hz => ?_)
      fun w hw => absurd hw (notMem_empty w)
    obtain ⟨-, -, -, -, -, rfl⟩ := hz
    exact sew_map_eventuallyEq hh hK hKo hH a b

end Colours

end Changed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : DecoratedSurface C} in
/-- **Marked points stay matched** by the changed system. -/
theorem marksMatch_map_of_change {V : BordismB S.surface S'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {H : Fin T.card → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    {K : Set (ℝ × ℝ × ℝ)} {h : V.carrier ≃ₜ V.carrier}
    {hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (hh : ∀ t p, bary p ∈ stdSimplex ℝ (Fin 4) → h (T.chart t p) = T.chart t (H t p))
    (hK : IsCompact K) (hKo : K ⊆ openTetrahedron) (hH : ∀ t, ∀ p ∉ K, H t p = p)
    {d : T.DualData C} (hd : d.MarksMatch) : (d.map h hB).MarksMatch :=
  hd.of_germs (fun b hb => ⟨b, hb, rfl, rfl, chart_map_inward_germ hh hK hKo hH b⟩)
    fun a ha => ⟨a, ha, chart_map_inward_germ hh hK hKo hH a⟩

end FieldTheoryResults.Orbifold.Rigidity

end
