import Canon.CobordismSingularities.LinkEvaluation
import Canon.Lemmas.CobordismSingularities.Test.CircleStratum
import Canon.Lemmas.CobordismSingularities.Test.ClosedComponent
import Canon.Lemmas.CobordismSingularities.Test.Cone
import Canon.Lemmas.CobordismSingularities.Test.PointLink
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The right target with a circle too many

In dimension one, with the end of the half-interval as link, forgetting the stratum with a circle
for every singular point sends the cone to a 1-morphism whose target lies in the component of the
target of the half-interval, while the 1-morphism itself does not lie in the component of the
half-interval: it has a closed component.

## Main definitions

* `CobordismSingularities.Test.pointWithCircle`: the map.

## Main results

* `CobordismSingularities.Test.π₀_mk_end_pointWithCircle`: the target is right.
* `CobordismSingularities.Test.π₀_mk_pointWithCircle_ne`: the 1-morphism is wrong.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismProgram
open CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

/-- The framed curves with free boundary of the multi-index of the 1-morphisms. -/
abbrev Curves : SSet :=
  ((freeBoundaryBord 0).obj (1 : ℕ)).obj (op (morphismIndex 1 1))

/-- The last vertex of the multi-index of the 1-morphisms. -/
def endVertex : zeroIndex 1 ⟶ morphismIndex 1 1 :=
  fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)

/-- The shape of the end of the half-interval has the point as link. -/
theorem isPointLink_end : IsPointLink (halfIntervalEnd 0).datum.toShape :=
  isPointLink_of_box (halfIntervalEnd 0).datum.isLink (linkIntervals 1 (0 : Fin 1).val) _
      repr_symm_trans_apply fun _ =>
    ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), rfl⟩

/-- Forgetting the stratum, with a circle for every singular point. -/
def pointWithCircle : (halfIntervalEnd 0).datum.bord ⟶ freeBoundaryBord 0 :=
  let X : SingularityDatum 1 1 := (halfIntervalEnd 0).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  forgetWithCircles (X := X.toShape) isPointLink_end

/-- The image of the cone. -/
def circleCone : Curves _⦋0⦌ :=
  ((pointWithCircle.app (1 : ℕ)).app (op (morphismIndex 1 1))).app (op ⦋0⦌)
    ((halfIntervalEnd 0).datum.cone (halfIntervalEnd 0).singularLabel)

/-- The singular point of the cone is over the time `1/2`. -/
theorem singularPoint_time {y : TotalInf 1 0} (hy : y ∈ singularPoints
    ((halfIntervalEnd 0).datum.cone (halfIntervalEnd 0).singularLabel) (0 : Fin 1)) :
    y.2.1 0 = 1 / 2 := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [show ((halfIntervalEnd 0).datum.cone (halfIntervalEnd 0).singularLabel).1.2
    (0 : Fin 1).succ 0 = _ from (halfIntervalEnd 0).datum.coneGraphs_last _ 0] at hz
  exact hz.2.2.1 0 Nat.one_pos

/-! ### The target -/

/-- Spreading the objects to the even positions. -/
def spreadObjects : ((freeBoundaryBord 0).obj (1 : ℕ)).obj (op (zeroIndex 1)) ⟶
    ((freeBoundaryBord 0).obj (1 : ℕ)).obj (op (zeroIndex 1)) where
  app L := TypeCat.ofHom fun P => addCircles P (fun _ => ∅)
    ⟨0, fun _ => PBordSimplex.empty 0 0 P.1.1.1, Subsingleton.pairwise,
      fun _ => ⟨rfl, Set.image_empty _⟩⟩
  naturality L L' f := by
    ext P : 3
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    show withCircles (GraphInf.map f.unop.toOrderHom ⁻¹' P.1.1.2 β) ∅ =
      GraphInf.map f.unop.toOrderHom ⁻¹' withCircles (P.1.1.2 β) ∅
    rw [withCircles, withCircles, Set.preimage_union, ← circleGraph_preimage, Set.preimage_empty,
      moveBody_preimage]

/-- A transport of a cell along an equality of multi-indices keeps the graph. -/
theorem graph_eqToHom {c c' : Fin 1 → SimplexCategory} (e : c = c')
    (p : (((freeBoundaryBord 0).obj (1 : ℕ)).obj (op c')) _⦋0⦌) :
    ((((freeBoundaryBord 0).obj (1 : ℕ)).map (eqToHom e).op).app (op ⦋0⦌) p).1.1.2 0 =
      p.1.1.2 0 := by
  subst e
  simp

/-- The half-interval lies in the first position. -/
theorem halfInterval_support {z} (hz : z ∈ (halfInterval 0).1.1.2 (0 : Fin 1)) :
    ∃ u v : Fin 1 → ℝ, z.1.1.1 = extendZero 1 u ∧ z.1.2.1 = extendZero 1 v := by
  obtain ⟨⟨⟨⟨y, v⟩, -, -⟩, rfl⟩, -⟩ := hz
  exact ⟨y.1, v.1, rfl, rfl⟩

/-- Sequences in the first position are kept by the spread. -/
theorem bodyEmb_extendZero_one (u : Fin 1 → ℝ) :
    bodyEmb 0 (extendZero 1 u) = extendZero 1 u := by
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact bodyEmb_zero_apply_zero _
  · rw [show extendZero 1 u i = 0 from dif_neg (by omega)]
    by_cases h : ∃ q, linkBody 0 q = i
    · obtain ⟨q, rfl⟩ := h
      rw [bodyEmb, (linkBody_injective 0).extend_apply]
      exact dif_neg fun hq => by
        obtain rfl : q = 0 := by omega
        simp [linkBody] at hi
    · exact Function.extend_apply' _ _ _ h

/-- The target of the image of the cone lies in the component of that of the half-interval. -/
theorem π₀_mk_end_pointWithCircle :
    SSet.π₀.mk ((((freeBoundaryBord 0).obj (1 : ℕ)).map endVertex.op).app (op ⦋0⦌) circleCone) =
      SSet.π₀.mk ((((freeBoundaryBord 0).obj (1 : ℕ)).map endVertex.op).app (op ⦋0⦌)
        (halfIntervalCell 0)) := by
  let X : SingularityDatum 1 1 := (halfIntervalEnd 0).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  let x := (halfIntervalEnd 0).singularLabel
  let T := ((freeBoundaryBord 0).obj (1 : ℕ)).map endVertex.op
  let c := ((((forgetStratum (X := X.toShape) isPointLink_end).app (1 : ℕ)).app
    (op (morphismIndex 1 1))).app (op ⦋0⦌) (X.cone x))
  have h1 : spreadObjects.app (op ⦋0⦌) (T.app (op ⦋0⦌) c) = T.app (op ⦋0⦌) circleCone := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    obtain rfl : β = 0 := Subsingleton.elim _ _
    let B := boxFamily fun d => ((X.cone x).1.1 d).reindex (endVertex d).toOrderHom
    show withCircles (unlabel '' (X.cone x).1.2 0 0 ∩ {z | z.1.1.2 ∈ B}) ∅ =
      withCircles (unlabel '' (X.cone x).1.2 0 0) (singularPoints (X.cone x) 0) ∩ {z | z.1.1.2 ∈ B}
    rw [withCircles, withCircles, Set.union_inter_distrib_right, ← circleGraph_inter,
      Set.eq_empty_of_forall_notMem
        (s := singularPoints (X.cone x) 0 ∩ {y | y.2 ∈ B}) fun y hy => by
        have h := (hy.2 0).1
        rw [singularPoint_time hy.1] at h
        simp [coneIntervals, endIntervals, endVertex, SingularityDatum.cone, morphismIndex,
          IntSimplex.reindex, X] at h
        replace h : (if (1 : Fin 2) = 0 then (0 : ℝ) else 3 / 4) < 2⁻¹ := h
        norm_num at h]
    exact congrArg (· ∪ _) (Set.image_inter_preimage (moveBody 0) _ {z | z.1.1.2 ∈ B})
  have h2 : spreadObjects.app (op ⦋0⦌) (T.app (op ⦋0⦌) (halfIntervalCell 0)) =
      T.app (op ⦋0⦌) (halfIntervalCell 0) := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    obtain rfl : β = 0 := Subsingleton.elim _ _
    show withCircles ((T.app (op ⦋0⦌) (halfIntervalCell 0)).1.1.2 0) ∅ = _
    have hc : circleGraph (∅ : Set (TotalInf 1 0)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ⟨y, hy, _⟩ => hy
    rw [withCircles, hc, Set.union_empty]
    refine Set.EqOn.image_eq_self fun z hz => ?_
    have hz' : z ∈ (halfInterval 0).1.1.2 0 := by
      rw [← graph_eqToHom (morphismIndex_one_eq 0) (halfInterval 0)]
      exact hz.1
    obtain ⟨u, v, hu, hv⟩ := halfInterval_support hz'
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · show bodyEmb 0 z.1.1.1 = z.1.1.1
      rw [hu, bodyEmb_extendZero_one]
    · show bodyEmb 0 z.1.2.1 = z.1.2.1
      rw [hv, bodyEmb_extendZero_one]
  exact (congrArg SSet.π₀.mk h1.symm).trans ((congrArg
    (fun a => SSet.mapπ₀ spreadObjects (SSet.mapπ₀ T a))
      (π₀_mk_forgetStratum_cone X isPointLink_end x)).trans (congrArg SSet.π₀.mk h2))

/-! ### The 1-morphism -/

/-- A curve has a closed component that avoids the free boundary and the intervals. -/
def HasInnerComponent (c : Curves _⦋0⦌) : Prop :=
  HasClosedPart (ptsParam c.1) (innerPts c.1) (ExtSimplex.vertex 0)

/-- Having a closed component depends only on the component of the 1-morphism. -/
theorem hasInnerComponent_congr {a b : Curves _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : HasInnerComponent a ↔ HasInnerComponent b := by
  have he : ∀ (a b : Curves _⦋0⦌) (e : SSet.Edge a b),
      HasInnerComponent a = HasInnerComponent b := fun a b e => by
    refine (congrArg HasInnerComponent e.src_eq).symm.trans
      ((propext ?_).trans (congrArg HasInnerComponent e.tgt_eq))
    exact hasClosedPart_spatial_iff e.edge.1 _ _
  have := congrArg (SSet.π₀.lift HasInnerComponent fun _ _ e => he _ _ e) h
  simpa using this

/-- The half-interval is connected and meets the free boundary, so it has no such component. -/
theorem not_hasInnerComponent_half : ¬ HasInnerComponent (halfIntervalCell 0) := by
  let c := halfIntervalCell 0
  have hg : c.1.1.2 0 = (halfInterval 0).1.1.2 0 :=
    graph_eqToHom (morphismIndex_one_eq 0) (halfInterval 0)
  let φ : ℝ → TotalInf 1 0 := fun a =>
    (extendZero 1 (fun _ => a - 1 / 2), fun _ => a, ExtSimplex.vertex 0)
  have hpts : Pts c.1 = φ '' Set.Ico (1 / 2) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hg] at hz
      obtain ⟨⟨⟨⟨y, v⟩, ⟨hb, hy⟩, hv⟩, rfl⟩, h0⟩ := hz
      have h0' : 0 ≤ y.1 0 :=
        le_of_le_of_eq (show 0 ≤ extendZero 1 y.1 0 from h0) (extendZero_one_zero _)
      have hy' : y.1 0 = y.2.1 0 - 1 / 2 := hy
      refine ⟨y.2.1 0, ⟨by linarith, (hb 0).2⟩, Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
      · show extendZero 1 (fun _ => y.2.1 0 - 1 / 2) = extendZero 1 y.1
        exact congrArg (extendZero 1) (funext fun i => by rw [Fin.fin_one_eq_zero i, hy'])
      · exact funext fun i => congrArg y.2.1 (Fin.fin_one_eq_zero i).symm
    · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
      let y : Total 1 1 0 := (fun _ => a - 1 / 2, fun _ => a, ExtSimplex.vertex 0)
      obtain ⟨z, hz, hzy⟩ := (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin 1))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        (halfInterval 0).1.1.1 (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
        ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.trans
          (halfIntervalFrame 0).repr.symm.toLinearEquiv)).exists_mem_graphInf_of_mem
        (x := y) ⟨fun i => by
          rw [Fin.fin_one_eq_zero i]
          exact ⟨lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num) ha, ha'⟩, rfl⟩
      refine ⟨z, hg ▸ ⟨hz, ?_⟩, hzy⟩
      show 0 ≤ z.1.1.1 0
      rw [hzy]
      exact le_of_le_of_eq (sub_nonneg.2 ha) (extendZero_one_zero y.1).symm
  have hconn : _root_.IsPreconnected (Set.univ : Set (Pts c.1)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_univ, Subtype.range_val,
      hpts]
    exact isPreconnected_Ico.image φ (((continuous_extendZero 1).comp (by fun_prop)).prodMk
      (Continuous.prodMk (by fun_prop) continuous_const)).continuousOn
  rintro ⟨U, V, hU, hV, ⟨y, hy⟩, hG, hcov, hd⟩
  have hs : ∀ z : Pts c.1, z ∈ ptsParam c.1 ⁻¹' {ExtSimplex.vertex 0} := fun z =>
    Subsingleton.elim (α := ExtSimplex 0) _ _
  have hU' : (Set.univ : Set (Pts c.1)) ⊆ U := by
    refine hconn.subset_left_of_subset_union hU hV ?_ (fun z _ => hcov (hs z)) ⟨y, trivial, hy.2⟩
    exact Set.disjoint_left.2 fun z h1 h2 =>
      Set.eq_empty_iff_forall_notMem.1 hd z ⟨hs z, h1, h2⟩
  let w : Pts c.1 := ⟨φ (1 / 2), hpts ▸ Set.mem_image_of_mem φ ⟨le_rfl, by norm_num⟩⟩
  exact (hG ⟨hs w, hU' trivial⟩).2
    ((extendZero_one_zero fun _ => (1 / 2 : ℝ) - 1 / 2).trans (sub_self _))

/-- The image of the cone has the circle as such a component. -/
theorem hasInnerComponent_circleCone : HasInnerComponent circleCone := by
  let X : SingularityDatum 1 1 := (halfIntervalEnd 0).datum
  let x := (halfIntervalEnd 0).singularLabel
  have hmem : ∀ y : Pts circleCone.1, y.1.1 1 = 0 ∨ 1 ≤ y.1.1 1 ∧ y.1.1 0 = 1 ∧
      y.1.2.1 0 = 1 / 2 := by
    rintro ⟨_, z, ⟨w, -, rfl⟩ | ⟨y, hy, u, v, a, hc, h1, -, -⟩, rfl⟩
    · exact Or.inl (bodyEmb_zero_apply_one _)
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · show 1 ≤ z.1.1.1 1
        rw [h1]
        show 1 ≤ u
        nlinarith [sq_nonneg v]
      · show z.1.1.1 0 = 1
        rw [h1]
        rfl
      · show z.1.1.2.1 0 = 1 / 2
        rw [h1]
        show y.2.1 0 = 1 / 2
        exact singularPoint_time hy
  refine ⟨{y | 1 / 2 < y.1.1 1}, {y | y.1.1 1 < 1 / 2}, isOpen_lt continuous_const (by fun_prop),
    isOpen_lt (by fun_prop) continuous_const, ?_, ?_, fun y _ => ?_,
    Set.eq_empty_iff_forall_notMem.2 fun y hy => absurd (show y.1.1 1 < 1 / 2 from hy.2.2)
      (not_lt.2 (le_of_lt (show 1 / 2 < y.1.1 1 from hy.2.1)))⟩
  · let y : TotalInf 1 0 := (0, fun _ => 1 / 2, ExtSimplex.vertex 0)
    have hy : y ∈ singularPoints (X.cone x) (0 : Fin 1) := by
      refine ⟨((y, (0, 0)), ⟨WithTopology.toTopology ⊥ x,
        vertexFrame X.length_le (0 : Fin 1 → ℝ)⟩), ?_, rfl⟩
      rw [show (X.cone x).1.2 (0 : Fin 1).succ 0 = _ from X.coneGraphs_last x 0]
      refine ⟨rfl, fun d => ?_, fun d _ => rfl, rfl, fun d _ => rfl, rfl⟩
      rw [Fin.fin_one_eq_zero d]
      show (endIntervals 1).a 0 (ExtSimplex.vertex 0) < 1 / 2 ∧
        1 / 2 < (endIntervals 1).b (Fin.last 1) (ExtSimplex.vertex 0)
      simp [endIntervals]
      norm_num
    let z : FrGraph 0 1 0 :=
      (((shiftInf 1 (shiftInf 3 (shiftInf 0 y.1)), y.2),
        (shiftInf 0 (shiftInf (-1 * 0) (shiftInf (1 * (3 - 2)) 0)), 0)),
        ⟨PUnit.unit, WithLp.toLp 2 fun _ => 1⟩)
    exact ⟨⟨z.1.1, z, Or.inr ⟨y, hy, 3, 0, 1, by norm_num, rfl, rfl, rfl⟩, rfl⟩,
      Subsingleton.elim (α := ExtSimplex 0) _ _, show (1 / 2 : ℝ) < 3 by norm_num⟩
  · rintro y ⟨-, hy⟩
    rcases hmem y with h | ⟨-, h0, ht⟩
    · rw [Set.mem_ofPred_eq, h] at hy
      norm_num at hy
    · refine ⟨⟨?_, ?_⟩, by rw [h0]; exact one_ne_zero⟩ <;> rw [ht]
      · show (coneIntervals 1 0 0).b 0 _ ≤ 1 / 2
        simp [coneIntervals, endIntervals]
        norm_num
      · show 1 / 2 ≤ (coneIntervals 1 0 0).a (Fin.last _) _
        simp [coneIntervals, endIntervals, morphismIndex]
        norm_num
  · rcases hmem y with h | ⟨h, -, -⟩
    · exact Or.inr (show y.1.1 1 < 1 / 2 by rw [h]; norm_num)
    · exact Or.inl (show 1 / 2 < y.1.1 1 by linarith)

/-- The image of the cone is not in the component of the half-interval. -/
theorem π₀_mk_pointWithCircle_ne :
    SSet.π₀.mk circleCone ≠ SSet.π₀.mk (halfIntervalCell 0) := fun h =>
  not_hasInnerComponent_half ((hasInnerComponent_congr h).1 hasInnerComponent_circleCone)

end CobordismSingularities.Test
