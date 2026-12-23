/-
The free bases of a filling and the marked points.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Graph

/-!
# The free bases of a filling are the marked points

The graph of a cobordism from the empty surface has its free bases on the top face of its
drawing, one under each marked point, with the colour of that point and pointing up exactly when
the point is positive.  So the labels of the free bases are the row of the marked points.

## Main results

* `SkeinStructure.GraphBasis.exists_freeBase_equiv_marks`
* `SkeinStructure.GraphBasis.sum_freeLabel_eq`
-/

open scoped Topology
open CategoryTheory RibbonGraphB Set Filter DGGPR

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- **The free bases of a filling are the marked points**, with their colours and signs. -/
theorem exists_freeBase_equiv_marks (M : DecoratedCobordism DecoratedSurface.empty S) :
    ∃ Φ : {b // M.graph.diagram.graph.IsFree b} ≃ S.marks, ∀ b,
      M.graph.diagram.colouring.ribbon b.1.1 = (Φ b).1.colour ∧
        (Φ b).1.positive = M.graph.diagram.graph.upward b.1 true := by
  let T := M.graph
  let D := T.diagram
  have hA : ∀ a, a ∉ T.bottom.pts := fun a ha => by
    obtain ⟨p, hp, -⟩ := T.bottom_end a ha
    exact absurd hp (Set.notMem_empty p)
  have hend : ∀ b, D.graph.IsFree b → ∃ a ∈ T.top.pts, D.colouring.ribbon b.1 = a.2.2.1 ∧
      a.2.2.2 = D.graph.upward b true ∧ D.strand b.1 (level b.2) = (a.1.1, a.1.2, level true) := by
    intro b hb
    obtain ⟨top, a, ha, h1, h2, h3, -⟩ := D.free_end b hb
    cases top
    · exact absurd ha (hA a)
    · exact ⟨a, ha, h1, h2, h3⟩
  choose pt hpt hcol hdir hpos using hend
  choose mark hmark hh hprod using T.top_end
  let f : {b // D.graph.IsFree b} → S.marks := fun b =>
    ⟨mark _ (hpt b.1 b.2), hmark _ (hpt b.1 b.2)⟩
  -- two product ends of one point of the face lie over one marked point
  have huniq : ∀ {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p p' : MarkedPoint C S.surface}
      {h : T.nhd.Nonempty}, IsProductEnd M.toBordismB.outCollar T.nhd (T.chart h) true a p →
      IsProductEnd M.toBordismB.outCollar T.nhd (T.chart h) true a p' → p.pt = p'.pt := by
    rintro a p p' h ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, hg, -, hq⟩
      ⟨-, -, g', k', U', δ', -, haU', hδ', hk', hk01', hlim', hg', -, hq'⟩
    obtain ⟨η, hη, hcov⟩ := CGP.exists_eq_height_near_face hδ hk hk01 true hlim
    obtain ⟨η', hη', hcov'⟩ := CGP.exists_eq_height_near_face hδ' hk' hk01' true hlim'
    have hm : min η η' / 2 ∈ Ioo 0 η ∧ min η η' / 2 ∈ Ioo 0 η' := by
      have := lt_min hη.1 hη'.1
      exact ⟨⟨half_pos this, (half_lt_self this).trans_le (min_le_left _ _)⟩,
        half_pos this, (half_lt_self this).trans_le (min_le_right _ _)⟩
    obtain ⟨u, hu, hku⟩ := hcov _ hm.1
    obtain ⟨u', hu', hku'⟩ := hcov' _ hm.2
    have e1 := (hq a.1 haU u hu).2
    have e2 := (hq' a.1 haU' u' hu').2
    rw [hku] at e1
    rw [hku', e1, hg, hg'] at e2
    exact (Prod.ext_iff.1 (M.toBordismB.isOpenEmbedding_outCollar.injective e2)).2
  have hsurj : Function.Surjective f := fun p => by
    obtain ⟨a, ha, h, hap⟩ := T.marks_top p.1 p.2
    obtain ⟨b, hb, hbp⟩ := D.boundary_covered true a ha
    refine ⟨⟨b, hb⟩, Subtype.ext (S.injOn_pt (hmark _ _) p.2 ?_)⟩
    have e : pt b hb = a := T.top.position_injective _ (hpt b hb) a ha (by
      have e := (hpos b hb).symm.trans hbp
      exact Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e))
    exact huniq (e ▸ hprod _ (hpt b hb)) hap
  have hinj : Function.Injective f := by
    rintro ⟨b, hb⟩ ⟨b', hb'⟩ e
    have e' : mark _ (hpt b hb) = mark _ (hpt b' hb') := congrArg Subtype.val e
    have ea : pt b hb = pt b' hb' := T.top.position_injective _ (hpt b hb) _ (hpt b' hb') (by
      obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, hg, -, hq⟩ := hprod _ (hpt b hb)
      obtain ⟨-, -, g', k', U', δ', -, haU', hδ', -, -, -, hg', -, hq'⟩ := hprod _ (hpt b' hb')
      have hm := lt_min hδ hδ'
      obtain ⟨m1, e1⟩ := hq _ haU _ ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _)⟩
      obtain ⟨m2, e2⟩ := hq' _ haU' _ ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩
      have := T.injOn_chart (hh _ (hpt b hb)) m1 m2 (by rw [e1, e2, hg, hg', e'])
      exact Prod.ext (congrArg (fun z => z.1) this) (congrArg (fun z => z.2.1) this))
    have es : D.strand b.1 (level b.2) = D.strand b'.1 (level b'.2) := by
      rw [hpos b hb, hpos b' hb', ea]
    have hmem : ∀ x : Bool, level x ∈ Icc (0 : ℝ) 1 := fun x => by cases x <;> simp [level]
    obtain ⟨hr, hs | ⟨ha, -⟩⟩ := D.strand_injective _ _ _ _ (hmem _) (hmem _) es
    · refine Subtype.ext (Prod.ext hr ?_)
      revert hs
      cases b.2 <;> cases b'.2 <;> simp [level]
    · simp [hb.1] at ha
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun b => ?_⟩
  obtain ⟨h1, h2, -⟩ := hprod _ (hpt b.1 b.2)
  exact ⟨(hcol b.1 b.2).trans h1, h2.symm.trans (hdir b.1 b.2)⟩

open Classical in
/-- **The labels of the free bases are the row of the marked points.** -/
theorem sum_freeLabel_eq (M : DecoratedCobordism DecoratedSurface.empty S) {ι : Type*}
    {V : ι → C} (hV : Function.Injective V) (dual : ι → ι)
    (c : Fin M.graph.diagram.graph.ribbons → ι)
    (hc : ∀ b, M.graph.diagram.graph.IsFree b → V (c b.1) = M.graph.diagram.colouring.ribbon b.1)
    (ν : MarkedPoint C S.surface → ι) (hν : ∀ p ∈ S.marks, V (ν p) = p.colour) :
    ∑ b ∈ Finset.univ.filter M.graph.diagram.graph.IsFree,
        ({freeLabel dual c b} : Multiset ι) =
      ∑ p ∈ S.finite_marks.toFinset, {if p.positive then ν p else dual (ν p)} := by
  obtain ⟨Φ, hΦ⟩ := exists_freeBase_equiv_marks M
  have := S.finite_marks.fintype
  rw [Finset.sum_subtype _ (p := M.graph.diagram.graph.IsFree) (by simp),
    Finset.sum_subtype _ (p := (· ∈ S.marks)) (by simp)]
  refine Fintype.sum_equiv Φ _ _ fun b => ?_
  obtain ⟨h1, h2⟩ := hΦ b
  have e : c b.1.1 = ν (Φ b).1 :=
    hV ((hc b.1 b.2).trans (h1.trans (hν _ (Φ b).2).symm))
  rw [h2, freeLabel, e]
  cases hd : M.graph.diagram.graph.dir b.1.1 <;> cases hx : b.1.2 <;>
    simp [RibbonGraphB.upward, hd, hx]

end SkeinStructure.GraphBasis

end
