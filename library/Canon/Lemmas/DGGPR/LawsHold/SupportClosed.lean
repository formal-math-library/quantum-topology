/-
The points of a graph coloured by a category in a bordism form a closed set.
-/
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.NearFace

/-!
# The points of a graph form a closed set

The points of a drawing in the open cube tend only to points of the drawing there and to the
points on the faces, and along the vertical segments at these the embedding tends to the marked
points.

## Main results

* `DGGPR.CobordismGraph.isClosed_support`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Where points of a drawing in the cube tend to a point over `a` on a face, their images under
the embedding tend to the marked point only. -/
theorem IsProductEnd.eq_of_tendsto {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [T2Space X] {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c)
    (hinj : Function.Injective c) {A B : Boundary C} (D : Diagram A B) {top : Bool}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p : MarkedPoint C F} (ha : a ∈ (if top then B else A).pts)
    (h : IsProductEnd c N φ top a p) {l : Filter (ℝ × ℝ × ℝ)} [l.NeBot]
    (hl : l ≤ 𝓝 (a.1.1, a.1.2, level top)) (hlD : l ≤ 𝓟 (D.support ∩ openCube)) {x : X}
    (hx : Tendsto φ l (𝓝 x)) : x = c (halfLineMk 0, p.pt) := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, hg, -, hq⟩ := h
  obtain ⟨η, hη, hvert, hplaque, -⟩ := D.exists_nearFace top
  have hd0 : depth top (a.1.1, a.1.2, level top) = 0 := by simp [depth]
  have hdepth : ∀ η' > (0 : ℝ), ∀ᶠ z in l, depth top z < η' := fun η' hη' =>
    hl ((continuous_depth top).continuousAt.eventually_lt_const (by rwa [hd0]))
  -- near the point only the segment over `a`
  have hxy : ∀ᶠ z in l, z.1 = a.1.1 ∧ z.2.1 = a.1.2 := by
    have hfin : IsClosed ((fun b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => b.1) ''
        (if top then B else A).pts \ {a.1}) :=
      (((if top then B else A).finite.image _).subset sdiff_subset).isClosed
    have hnear : ∀ᶠ z in l, (z.1, z.2.1) ∉ (fun b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => b.1) ''
        (if top then B else A).pts \ {a.1} :=
      hl (((continuous_fst.prodMk continuous_snd.fst).continuousAt (x := (a.1.1, a.1.2, level top))
        ).preimage_mem_nhds (hfin.isOpen_compl.mem_nhds fun hm => hm.2 rfl))
    filter_upwards [hlD (mem_principal_self _), hdepth η hη.1, hnear] with z hz hzη hzn
    rcases hz.1 with hz' | hz'
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hz'
      obtain ⟨b, hb, hb1, hb2, -⟩ := hvert ρ s hs hz.2 hzη
      by_contra hne
      exact hzn ⟨⟨b, hb, Prod.ext hb1.symm hb2.symm⟩, fun e => hne (Prod.ext_iff.1 e)⟩
    · obtain ⟨κ, q, hq', rfl⟩ := mem_iUnion.1 hz'
      exact absurd (hplaque κ q hq') (not_le.2 hzη)
  -- so the limit is on each short segment of the collar
  have hseg : ∀ δ' ∈ Ioo (0 : ℝ) δ, x ∈ (fun u => c (halfLineMk u, p.pt)) '' Icc 0 δ' := by
    intro δ' hδ'
    obtain ⟨η', hη', hcov⟩ := CGP.exists_eq_height_near_face hδ'.1
      (hk.mono (Ioo_subset_Ioo_right hδ'.2.le))
      (fun u hu => hk01 u ⟨hu.1, hu.2.trans hδ'.2⟩) top hlim
    refine ((isCompact_Icc.image (hc.comp (continuous_halfLineMk.prodMk continuous_const))
      ).isClosed).mem_of_tendsto hx ?_
    filter_upwards [hlD (mem_principal_self _), hdepth η' hη'.1, hxy] with z hz hzd hz'
    obtain ⟨u, hu, hku⟩ := hcov _ ⟨depth_pos top hz.2, hzd⟩
    refine ⟨u, Ioo_subset_Icc_self hu, ?_⟩
    have e : k u = z.2.2 := by
      rw [hku]
      cases top <;> simp [depth, level, outward]
    rw [show z = (a.1.1, a.1.2, k u) from Prod.ext hz'.1 (Prod.ext hz'.2 e.symm),
      (hq a.1 haU u ⟨hu.1, hu.2.trans hδ'.2⟩).2, hg]
    rfl
  obtain ⟨u, hu, rfl⟩ := hseg (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
  suffices u = 0 by rw [this]
  by_contra hu0
  have hu1 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  obtain ⟨u', hu', e⟩ := hseg (u / 2) ⟨half_pos hu1, by linarith [hu.2]⟩
  have := congrArg halfLineCoord (Prod.ext_iff.1 (hinj e)).1
  rw [halfLineCoord_mk_of_nonneg hu'.1, halfLineCoord_mk_of_nonneg hu.1] at this
  linarith [hu'.2]

namespace CobordismGraph

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **The points of a graph form a closed set.** -/
theorem isClosed_support (T : CobordismGraph (S := S) (S' := S') W) : IsClosed T.support := by
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [CobordismGraph.support, union_assoc, closure_union, (((S.finite_marks.image _).image _).union
    ((S'.finite_marks.image _).image _)).isClosed.closure_eq] at hx
  rw [CobordismGraph.support, union_assoc]
  refine hx.elim (fun hx => ?_) Or.inr
  by_cases h : T.nhd.Nonempty
  swap
  · simp [iUnion_eq_empty.2 fun h' => absurd h' h] at hx
  rw [show (⋃ h', T.chart h' '' (T.diagram.support ∩ openCube)) =
    T.chart h '' (T.diagram.support ∩ openCube) from
    Subset.antisymm (iUnion_subset fun _ => Subset.rfl)
      (subset_iUnion (fun h' => T.chart h' '' (T.diagram.support ∩ openCube)) h)] at hx ⊢
  set l := comap (T.chart h) (𝓝 x) ⊓ 𝓟 (T.diagram.support ∩ openCube)
  have : l.NeBot := by
    refine ⟨fun hbot => ?_⟩
    obtain ⟨V, hV, hsub⟩ := mem_comap.1 (mem_inf_principal.1 (empty_mem_iff_bot.2 hbot))
    obtain ⟨_, hyV, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hx V hV
    exact hsub hyV hz
  obtain ⟨q, hq, hqc⟩ := T.diagram.isCompact_support.exists_clusterPt (f := l)
    (inf_le_right.trans (principal_mono.2 inter_subset_left))
  have : (l ⊓ 𝓝 q).NeBot := by
    rw [inf_comm]
    exact hqc
  have hxl : Tendsto (T.chart h) (l ⊓ 𝓝 q) (𝓝 x) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
  rcases mem_openCube_or_face T.diagram hq with hcube | ⟨top, a, ha, rfl⟩
  · refine Or.inl ⟨q, ⟨hq, hcube⟩, tendsto_nhds_unique ?_ hxl⟩
    exact (T.mdifferentiableAt_chart h (T.support_subset_nhd ⟨hq, hcube⟩)).continuousAt.tendsto
      |>.mono_left inf_le_right
  · cases top
    · obtain ⟨p, hp, _, hend⟩ := T.bottom_end a ha
      exact Or.inr (Or.inl ⟨p.pt, ⟨p, hp, rfl⟩, (hend.eq_of_tendsto
        W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar T.diagram ha
        inf_le_right (inf_le_left.trans inf_le_right) hxl).symm⟩)
    · obtain ⟨p, hp, _, hend⟩ := T.top_end a ha
      exact Or.inr (Or.inr ⟨p.pt, ⟨p, hp, rfl⟩, (hend.eq_of_tendsto
        W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar T.diagram ha
        inf_le_right (inf_le_left.trans inf_le_right) hxl).symm⟩)

end CobordismGraph

end DGGPR

end
