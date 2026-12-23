/-
A chambering graph in the square with one edge.
-/
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples
import Canon.Lemmas.Surface.DiscBoundaryArcs

/-!
# A chambering graph with one edge

The vertical segment from the middle of the bottom side of the square to the point `(1/2, 1/4)` is
a chambering graph for every graphic that it misses: one edge, which ends on the boundary, with one
univalent vertex.

## Main definitions

* `ComplementaryLemmas.Segment.chambering`: the chambering graph.
-/

open Filter GenericMap GenericMap.FoldLine Set Stratified Topology
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.Segment

/-! ### The open cone on one point -/

/-- The open cone on one point is the interval `[0, 1)`. -/
def coneHomeomorph : PointedOpenCone (Fin 1) ≃ₜ Ico (0 : ℝ) 1 where
  toFun := Quotient.lift (Sum.elim (fun _ => ⟨0, by simp⟩) Prod.snd) fun a b h => by
    rcases h with rfl | ⟨h, h'⟩
    · rfl
    · rcases a with - | a <;> rcases b with - | b
      exacts [rfl, Subtype.ext h'.symm, Subtype.ext h, Subtype.ext (h.trans h'.symm)]
  invFun t := Quotient.mk _ (Sum.inr (0, t))
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h a =>
      rcases a with - | ⟨i, t⟩
      · exact Quotient.sound (Or.inr ⟨rfl, trivial⟩)
      · rw [Subsingleton.elim i 0]
        rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_const.sumElim continuous_snd).quotient_lift _
  continuous_invFun := continuous_quot_mk.comp (continuous_inr.comp (Continuous.prodMk_right _))

/-- An end of an arc: a filtered set is near a point the open cone on one point if an open set meets
it in a copy of `[0, 1)` and the point at `0` is the only one in the lowest member. -/
theorem isModelAt_cone {E : Type} [TopologicalSpace E] {s : ℕ → Set E} {V : Set E} (hV : IsOpen V)
    (hs : ∀ j, s (j + 1) = s 1) (e : ↥(V ∩ s 1) ≃ₜ Ico (0 : ℝ) 1)
    (h0 : ∀ v : ↥(V ∩ s 1), (v : E) ∈ s 0 ↔ (e v : ℝ) = 0) {x : ↥(V ∩ s 1)} (hx : (e x : ℝ) = 0) :
    (LocalModel.cone (Link.finDiscrete 1)).IsModelAt s x := by
  let H : (LocalModel.cone (Link.finDiscrete 1)).Carrier ≃ₜ PointedOpenCone (Fin 1) :=
    (Homeomorph.uniqueProd (Fin 0 → ℝ) (Fin 1 → PointedOpenCone (Fin 1))).trans
      (Homeomorph.funUnique (Fin 1) _)
  have hH (t : Ico (0 : ℝ) 1) : H.symm (coneHomeomorph.symm t) = ConeProduct.origin _ ↔
      (t : ℝ) = 0 := by
    have : H.symm (coneHomeomorph.symm ⟨0, by simp⟩) = ConeProduct.origin _ := by
      rw [Homeomorph.symm_apply_eq]
      exact Quotient.sound (Or.inr ⟨rfl, trivial⟩)
    rw [← this, H.symm.injective.eq_iff, coneHomeomorph.symm.injective.eq_iff, Subtype.ext_iff]
  let e' := e.trans (coneHomeomorph.symm.trans H.symm)
  refine ⟨V, hV, e', congrArg Subtype.val ((Homeomorph.symm_apply_eq _).2 ((hH _).2 hx).symm),
    fun j v => ?_⟩
  cases j with
  | zero =>
    rw [h0, ← hH]
    refine ⟨fun h => ?_, fun h => ConeProduct.skeleton_zero_subset _ h⟩
    rw [show e' v = ConeProduct.origin _ from h]
    exact ⟨fun _ => 0, show 0 + ∑ _ : Fin 1, 0 ≤ 0 by simp, fun _ => ⟨Sum.inl (), trivial, rfl⟩⟩
  | succ j =>
    refine iff_of_true ((hs j).symm ▸ v.2.2)
      ⟨fun _ => 1, show 0 + ∑ _ : Fin 1, 1 ≤ j + 1 by simp, fun i => ?_⟩
    induction (e' v).2 i using Quotient.inductionOn with
    | h a => exact ⟨a, by rcases a with - | a; exacts [trivial, Or.inr ⟨0, rfl, mem_univ _⟩], rfl⟩

/-- The open cone on three points is not a subset of the line. -/
theorem not_injective_of_cone {f : PointedOpenCone (Fin 3) → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  let γ (i : Fin 3) (t : Ico (0 : ℝ) 1) : PointedOpenCone (Fin 3) := Quotient.mk _ (Sum.inr (i, t))
  have hγ (i : Fin 3) : Continuous (γ i) :=
    continuous_quot_mk.comp (continuous_inr.comp (Continuous.prodMk_right i))
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  let o : Ico (0 : ℝ) 1 := ⟨0, by simp⟩
  let m : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  -- the middle of a leg is not between the middles of the other two
  have key (i j k : Fin 3) (hij : i ≠ j) (hkj : k ≠ j) :
      f (γ j m) ∉ uIcc (f (γ i m)) (f (γ k m)) := by
    intro h
    have hc : IsPreconnected (range (γ i) ∪ range (γ k)) :=
      (isPreconnected_range (hγ i)).union (γ i o) ⟨o, rfl⟩
        ⟨o, Quotient.sound (Or.inr ⟨rfl, rfl⟩)⟩ (isPreconnected_range (hγ k))
    obtain ⟨z, hz, hzj⟩ := (hc.image f hf.continuousOn).ordConnected.uIcc_subset
      ⟨_, Or.inl ⟨m, rfl⟩, rfl⟩ ⟨_, Or.inr ⟨m, rfl⟩, rfl⟩ h
    have hne (l : Fin 3) (hl : l ≠ j) (t : Ico (0 : ℝ) 1) : γ l t ≠ γ j m := fun h => by
      rcases Quotient.exact h with h | ⟨-, h⟩
      · exact hl (Prod.ext_iff.1 (Sum.inr_injective h)).1
      · exact one_half_pos.ne' h
    rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
    exacts [hne i hij t (hinj hzj), hne k hkj t (hinj hzj)]
  have h0 := key 1 0 2 (by decide) (by decide)
  have h1 := key 0 1 2 (by decide) (by decide)
  have h2 := key 0 2 1 (by decide) (by decide)
  simp only [mem_uIcc, not_or, not_and_or, not_le] at h0 h1 h2
  grind

/-! ### The segment -/

/-- The vertical segment from the middle of the bottom side of the square to `(1/2, 1/4)`. -/
def edge : Set (Fin 2 → ℝ) := {y | y 0 = 1 / 2 ∧ y 1 ∈ Icc (0 : ℝ) (1 / 4)}

/-- The upper end of the segment. -/
def vertex : Fin 2 → ℝ := ![1 / 2, 1 / 4]

/-- The segment with its upper end as a vertex. -/
def skeleton : ℕ → Set (Fin 2 → ℝ)
  | 0 => {vertex}
  | _ + 1 => edge

/-- A point of the segment is the vertex if it is as high. -/
theorem eq_vertex_iff {y : Fin 2 → ℝ} (hy : y 0 = 1 / 2) : y = vertex ↔ y 1 = 1 / 4 := by
  refine ⟨fun h => by simp [h, vertex], fun h => funext fun i => ?_⟩
  fin_cases i
  exacts [hy, h]

/-- The vertex lies on the segment. -/
theorem vertex_mem_edge : vertex ∈ edge := by
  norm_num [vertex, edge]

/-- The segment without the vertex. -/
theorem edge_diff_vertex : edge \ {vertex} = {y | y 0 = 1 / 2 ∧ y 1 ∈ Ico (0 : ℝ) (1 / 4)} := by
  ext y
  constructor
  · rintro ⟨hy, hne⟩
    exact ⟨hy.1, hy.2.1, hy.2.2.lt_of_ne fun h => hne ((eq_vertex_iff hy.1).2 h)⟩
  · rintro ⟨hy, h0, h1⟩
    exact ⟨⟨hy, h0, h1.le⟩, fun h => h1.ne ((eq_vertex_iff hy).1 h)⟩

/-- The segment lies in the square. -/
theorem edge_subset : edge ⊆ Icc (0 : Fin 2 → ℝ) 1 := fun y hy => by
  rw [mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_two, Fin.forall_fin_two, hy.1]
  norm_num
  exact ⟨hy.2.1, hy.2.2.trans (by norm_num)⟩

/-- The segment is compact. -/
theorem isCompact_edge : IsCompact edge := by
  have : edge = Icc ![1 / 2, 0] ![1 / 2, 1 / 4] := by
    ext y
    simp [edge, Pi.le_def, Fin.forall_fin_two, le_antisymm_iff]
    tauto
  exact this ▸ isCompact_Icc

/-- At the vertex the segment is the open cone on one point. -/
theorem isModelAt_vertex : (LocalModel.cone (Link.finDiscrete 1)).IsModelAt skeleton vertex := by
  let e : ↥({y : Fin 2 → ℝ | 0 < y 1} ∩ skeleton 1) ≃ₜ Ico (0 : ℝ) 1 :=
    { toFun := fun y => ⟨1 - 4 * y.1 1, by linarith [y.2.2.2.2], by
        have : 0 < y.1 1 := y.2.1
        linarith⟩
      invFun := fun t => ⟨![1 / 2, (1 - t) / 4], by
        have := t.2.2
        show 0 < (1 - (t : ℝ)) / 4
        linarith, rfl, by
        have := t.2.2
        show 0 ≤ (1 - (t : ℝ)) / 4
        linarith, by
        have := t.2.1
        show (1 - (t : ℝ)) / 4 ≤ 1 / 4
        linarith⟩
      left_inv := fun y => Subtype.ext <| funext fun i => by
        fin_cases i
        · exact y.2.2.1.symm
        · show (1 - (1 - 4 * y.1 1)) / 4 = y.1 1
          ring
      right_inv := fun t => Subtype.ext <| by
        show 1 - 4 * ((1 - (t : ℝ)) / 4) = t
        ring
      continuous_toFun := (continuous_const.sub (continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := by fun_prop }
  exact isModelAt_cone (isOpen_lt continuous_const (continuous_apply 1)) (fun _ => rfl) e
    (fun v => (eq_vertex_iff v.2.2.1).trans (by
      show v.1 1 = 1 / 4 ↔ 1 - 4 * v.1 1 = 0
      constructor <;> intro h <;> linarith))
    (x := ⟨vertex, by norm_num [vertex], vertex_mem_edge⟩) (by
      show 1 - 4 * (1 / 4 : ℝ) = 0
      norm_num)

/-- **The chambering graph with one edge**, the vertical segment from the middle of the bottom side
of the square to `(1/2, 1/4)`, for a graphic that misses it. -/
def chambering (Ψ : Graphic2D (Icc (0 : Fin 2 → ℝ) 1)) (hΨ : Disjoint edge Ψ.locus) :
    ChamberingGraph Ψ where
  skeleton := skeleton
  monotone_skeleton := monotone_nat_of_le_succ fun j => by
    cases j
    exacts [singleton_subset_iff.2 vertex_mem_edge, Subset.rfl]
  skeleton_succ _ := rfl
  subset := edge_subset
  locallyConical := fun x ⟨hx, hi⟩ => by
    have h0 : x 1 ≠ 0 := fun h => disjoint_interior_frontier.le_bot
      ⟨hi, mem_frontier_square.2 ⟨interior_subset hi, 1, Or.inl h⟩⟩
    by_cases h1 : x 1 = 1 / 4
    · rw [(eq_vertex_iff hx.1).2 h1]
      exact ⟨_, by simp [chamberingGraphModels], isModelAt_vertex⟩
    · obtain ⟨φ⟩ := Surface.DiscBoundary.nonempty_homeomorph_Ioo (show (0 : ℝ) < 1 / 4 by norm_num)
      exact ⟨LocalModel.euclidean 1, mem_insert _ _, LocalModel.isModelAt_euclidean_of_vertical
        isOpen_Ioo φ ⟨hx.2.1.lt_of_ne' h0, hx.2.2.lt_of_ne h1⟩
        (fun q hq (h : q = vertex) => hq.2.ne (congrFun h 1))
        fun j q hq => ⟨fun h => h.1.trans hx.1.symm, fun h => ⟨h.trans hx.1, hq.1.le, hq.2.le⟩⟩⟩
  edge_isLocalGraph := fun p hp => by
    refine ⟨fun _ => 1 / 2, contDiffAt_const, {y | y 1 < 1 / 4}, (isOpen_lt (continuous_apply 1)
      continuous_const).mem_nhds (edge_diff_vertex.subset hp).2.2, ?_⟩
    rw [show skeleton 1 \ skeleton 0 = _ from edge_diff_vertex]
    ext y
    constructor
    · rintro ⟨⟨h, h0, h1⟩, hU⟩
      exact ⟨⟨h, hU⟩, edge_subset ⟨h, h0, h1.le⟩⟩
    · rintro ⟨⟨h, hU⟩, hs⟩
      exact ⟨⟨h, hs.1 1, hU⟩, hU⟩
  disjoint_vertex := hΨ.mono_left (singleton_subset_iff.2 vertex_mem_edge)
  disjoint_edge := hΨ.mono_right (by
    unfold Graphic2D.locus
    rw [union_assoc]
    exact subset_union_right)
  disjoint_crossing c _ _ := hΨ.mono_right <| inter_subset_left.trans <|
    (subset_iUnion _ c).trans (subset_union_left.trans subset_union_left)
  transverse c p hp := (hΨ.le_bot ⟨hp.1.1, Or.inl (Or.inl (mem_iUnion.2 ⟨c, hp.2⟩))⟩).elim
  disjoint_vertex_frontier := by
    rw [skeleton, disjoint_singleton_left, mem_frontier_square]
    norm_num [Fin.exists_fin_two, vertex]
  transverse_frontier := fun p ⟨hp, hf⟩ h => by
    have hp' := edge_diff_vertex.subset hp
    have h1 : p 1 = 0 := by
      obtain ⟨-, i, hi⟩ := mem_frontier_square.1 hf
      fin_cases i
      · norm_num [hp'.1] at hi
      · exact hi.resolve_right fun h => by linarith [h ▸ hp'.2.2]
    let ℓ (i : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hc : Convex ℝ {y : Fin 2 → ℝ | y 0 = 1 / 2 ∧ y 1 ∈ Ico (0 : ℝ) (1 / 4)} :=
      ((convex_singleton (1 / 2)).linear_preimage (ℓ 0)).inter
        ((convex_Ico 0 (1 / 4)).linear_preimage (ℓ 1))
    have hq : (![1 / 2, 1 / 8] : Fin 2 → ℝ) - p ∈ tangentConeAt ℝ (skeleton 1 \ skeleton 0) p :=
      mem_tangentConeAt_of_segment_subset <| by
        rw [show skeleton 1 \ skeleton 0 = _ from edge_diff_vertex]
        exact hc.segment_subset hp' (by norm_num)
    have hq' := h hq
    rw [tangentConeAt_frontier_square (by rw [hp'.1]; norm_num) (by rw [hp'.1]; norm_num)
      (Or.inl h1)] at hq'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hq'
    have := congrFun hc 1
    norm_num [h1] at this
  trivalent := fun p ⟨V, _, e, _, _⟩ => by
    refine (not_injective_of_cone
      (f := fun z => (e.symm (0, fun _ => z) : Fin 2 → ℝ) 1) ?_ fun z z' h => ?_).elim
    · exact (continuous_apply 1).comp (continuous_subtype_val.comp
        (e.symm.continuous.comp (by fun_prop)))
    · have h' : e.symm (0, fun _ => z) = e.symm (0, fun _ => z') := by
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        exacts [(e.symm _).2.2.1.trans (e.symm _).2.2.1.symm, h]
      exact congrFun (Prod.ext_iff.1 (e.symm.injective h')).2 (0 : Fin 1)
  isCompact_skeleton j := by
    cases j
    exacts [isCompact_singleton, isCompact_edge]

variable {Ψ : Graphic2D (Icc (0 : Fin 2 → ℝ) 1)} (hΨ : Disjoint edge Ψ.locus)

/-- The graph has one vertex. -/
@[simp]
theorem chambering_skeleton_zero : (chambering Ψ hΨ).skeleton 0 = {![1 / 2, 1 / 4]} :=
  rfl

/-- The graph is the segment. -/
@[simp]
theorem chambering_skeleton_succ (j : ℕ) : (chambering Ψ hΨ).skeleton (j + 1) = edge :=
  rfl

/-- The graph misses the vertical sides of the square. -/
theorem disjoint_chambering_sides :
    Disjoint ((chambering Ψ hΨ).skeleton 1) {y | y 0 = 0 ∨ y 0 = 1} :=
  disjoint_left.2 fun y hy h => by
    have h0 : y 0 = 1 / 2 := hy.1
    rcases h with h | h <;> norm_num [h] at h0

end ComplementaryLemmas.Segment
