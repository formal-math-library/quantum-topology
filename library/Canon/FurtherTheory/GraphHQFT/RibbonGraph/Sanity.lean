import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfFilling
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# Tests for ribbon graphs in 3-manifolds with pointed boundary

* Every manifold has the empty graph.  Over every point of a surface that is no base point there is
  a vertical arc in the cylinder, and the same with a coupon in its middle, with any directions of
  the two arcs.
* The sphere holds the round loop through one coupon, and two concentric loops through one coupon.
* The arcs on a base of a coupon are listed from left to right.
* A graph meets the boundary in the ends of arcs that are on no coupon, and misses the base points.
  In a closed manifold all ends are on coupons, and without coupons there are no arcs.
* An end of an arc is at one place of one base only, and between its ends an arc meets no coupon.
* The framing is transversal to the strata, and along the boundary at the ends of arcs.  An attached
  arc continues that of its coupon.  Coupons are oriented against it.
* The mirror image of a thick stratum is none, nor is a constant map.
* The graphs of `FieldTheoryResults.SurgeryHQFT.RibbonGraph` are the upright ones.
-/

namespace FurtherTheory.GraphHQFT.RibbonGraphSanity

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace sphereBare turnBox turnBox_eq_iff isBoxEmbedding_turnBox)
open scoped Manifold ContDiff Topology

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

/-- **Example.**  Every manifold has the empty graph. -/
theorem exists_empty (W : HQFT.Cobordism.{0} 2) :
    ∃ Γ : RibbonGraph W, Γ.arcs = 0 ∧ Γ.coupons = 0 ∧ Γ.support = ∅ :=
  ⟨.empty W, rfl, rfl, RibbonGraph.support_empty W⟩

/-- **Example.**  In the cylinder over a surface a vertical arc runs over each point that is no base
point, from the boundary to the boundary. -/
theorem exists_vertical_arc {X : Type*} [TopologicalSpace X] {x : X} (M : HQFT.XManifold.{0} X x 2)
    {a : M.M} (ha : a ∉ M.basepoints) :
    ∃ Γ : RibbonGraph M.cylinderCobordism.toCobordism, Γ.arcs = 1 ∧ Γ.coupons = 0 ∧
      Γ.support = range fun t => M.slice t a := by
  obtain ⟨f, hf, h, -⟩ := exists_column M a Filter.univ_mem
  refine ⟨column hf fun e => h (level e) ▸ slice_notMem_boundaryPoints M ha _, rfl, rfl, ?_⟩
  ext w
  simp only [RibbonGraph.support, mem_union, mem_iUnion, mem_image]
  constructor
  · rintro (⟨c, -⟩ | ⟨-, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩)
    · exact c.elim0
    · exact ⟨_, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact .inr ⟨(0 : Fin 1), (1 / 2, t, 0), ⟨rfl, t.2, rfl⟩, (h t).trans (by rw [projIcc_val])⟩

/-- **Example.**  The same segment with a coupon in its middle.  The arc on the base `top` can be
attached by either of its ends. -/
theorem exists_bead {X : Type*} [TopologicalSpace X] {x : X} (M : HQFT.XManifold.{0} X x 2)
    {a : M.M} (ha : a ∉ M.basepoints) (o : Bool → Bool) :
    ∃ (Γ : RibbonGraph M.cylinderCobordism.toCobordism) (c : Fin Γ.coupons) (r : Bool → Fin Γ.arcs),
      Γ.arcs = 2 ∧ Γ.coupons = 1 ∧ r false ≠ r true ∧ ∀ top, Γ.legs c top = [(r top, o top)] := by
  obtain ⟨f, hf, h, -⟩ := exists_column M a Filter.univ_mem
  exact ⟨bead hf (fun e => h (level e) ▸ slice_notMem_boundaryPoints M ha _) o, (0 : Fin 1),
    fun top => if top then (1 : Fin 2) else (0 : Fin 2), rfl, rfl,
    (zero_ne_one : (0 : Fin 2) ≠ 1), fun top => rfl⟩

/-- **Example.**  The sphere holds the round loop through one coupon: its arc runs out of the
coupon on the bottom and into it on the top base. -/
theorem exists_loop :
    ∃ (Γ : RibbonGraph FieldTheoryResults.SurgeryHQFT.sphereBare.toCobordism) (c : Fin Γ.coupons)
      (r : Fin Γ.arcs), Γ.arcs = 1 ∧ Γ.coupons = 1 ∧ ∀ top, Γ.legs c top = [(r, !top)] :=
  ⟨.ofInputs FieldTheoryResults.SurgeryHQFT.loopGraph, (0 : Fin 1), (0 : Fin 1), rfl, rfl,
    fun top => by cases top <;> rfl⟩

/-- Two concentric loops through one coupon in the sphere.  To the right is inwards. -/
noncomputable def twoLoops : RibbonGraph sphereBare.toCobordism where
  arcs := 2
  coupons := 1
  legs _ top := [(0, !top), (1, !top)]
  arc r := turnBox (71 / 56 - 3 / 7 * (r : ℕ)) (3 / 28) (7 * Real.pi / 4) (3 * Real.pi / 2)
  coupon _ := turnBox (11 / 8) (3 / 4) (Real.pi / 4) (Real.pi / 2)
  isThick_arc r := by
    have h : {e | ∀ (c : Fin 1) (top : Bool), (r, e) ∉ [((0 : Fin 2), !top), (1, !top)]} = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => he 0 (!e) ?_
      fin_cases r <;> simp
    rw [h]
    exact .of_isBoxEmbedding <| isBoxEmbedding_turnBox (by norm_num)
      (by fin_cases r <;> norm_num) (by positivity) (by linarith [Real.pi_pos])
  isThick_coupon _ := .of_isBoxEmbedding <| isBoxEmbedding_turnBox (by norm_num) (by norm_num)
    (by positivity) (by linarith [Real.pi_pos])
  arc_eq_coupon c top i := by
    refine ⟨1, one_pos, fun s hs z _ t _ => (turnBox_eq_iff ?_ ?_).2
      ⟨?_, ?_, if top then 1 else 0, ?_⟩⟩ <;>
    · obtain ⟨hs₀, hs₁⟩ := hs
      cases top <;> fin_cases i <;> norm_num [joint, portPlace, level] <;> linarith
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint r r' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨⟨hp, hp'⟩, -⟩, rfl⟩ ⟨q, ⟨⟨hq, hq'⟩, -⟩, e⟩
    fin_cases r <;> fin_cases r' <;> first
      | exact h rfl
      | have e := ((turnBox_eq_iff (by norm_num; linarith) (by norm_num; linarith)).1 e).1
        norm_num at e
        linarith
  arc_coupon r c p hp q hq h := by
    obtain ⟨⟨hp₁, hp₁'⟩, ⟨hp₂, hp₂'⟩, -⟩ := hp
    obtain ⟨⟨hq₁, hq₁'⟩, ⟨hq₂, hq₂'⟩, -⟩ := hq
    have hr : 0 < 71 / 56 - 3 / 7 * ((r : ℕ) : ℝ) - 3 / 28 * p.1 := by
      fin_cases r <;> norm_num <;> linarith
    obtain ⟨-, -, m, hm⟩ := (turnBox_eq_iff hr (by linarith)).1 h
    have hpi := Real.pi_pos
    have h₀ : (0 : ℝ) ≤ m := by nlinarith
    have h₁ : (m : ℝ) ≤ 1 := by nlinarith
    have h₀ : 0 ≤ m := by exact_mod_cast h₀
    have h₁ : m ≤ 1 := by exact_mod_cast h₁
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · refine ⟨true, false, by fin_cases r <;> simp, ?_⟩
      push_cast at hm
      exact le_antisymm hp₂' (by change 1 ≤ p.2.1; nlinarith)
    · refine ⟨false, true, by fin_cases r <;> simp, ?_⟩
      push_cast at hm
      exact le_antisymm (by change p.2.1 ≤ 0; nlinarith) hp₂
  end_notMem r e h := (h (0 : Fin 1) (!e) (by fin_cases r <;> simp)).elim

/-- **Example.**  The sphere holds two concentric loops through one coupon.  On both bases the
outer loop is the first: to the right is inwards. -/
theorem exists_two_loops :
    ∃ (Γ : RibbonGraph sphereBare.toCobordism) (c : Fin Γ.coupons) (r r' : Fin Γ.arcs),
      Γ.arcs = 2 ∧ Γ.coupons = 1 ∧ r ≠ r' ∧ ∀ top, Γ.legs c top = [(r, !top), (r', !top)] :=
  ⟨twoLoops, (0 : Fin 1), (0 : Fin 2), (1 : Fin 2), rfl, rfl, (zero_ne_one : (0 : Fin 2) ≠ 1),
    fun _ => rfl⟩

/-- The arcs on a base are listed from left to right: of two arcs the first is at `3 / 14` of the
base and the second at `11 / 14`. -/
theorem legs_left_to_right (Γ : RibbonGraph W) {c : Fin Γ.coupons} {top : Bool}
    {a b : Fin Γ.arcs × Bool} (h : Γ.legs c top = [a, b]) :
    Γ.arc a.1 (1 / 2, level a.2, 0) = Γ.coupon c (3 / 14, level top, 0) ∧
      Γ.arc b.1 (1 / 2, level b.2, 0) = Γ.coupon c (11 / 14, level top, 0) := by
  have hl : (Γ.legs c top).length = 2 := by rw [h]; rfl
  have h₀ := Γ.arc_level c top ⟨0, by omega⟩ (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  have h₁ := Γ.arc_level c top ⟨1, by omega⟩ (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  simp only [List.get_eq_getElem, h, List.getElem_cons_zero, List.getElem_cons_succ, joint,
    portPlace] at h₀ h₁
  norm_num at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- A graph meets the boundary in the ends of arcs that are on no coupon. -/
theorem support_inter_boundary (Γ : RibbonGraph W) :
    Γ.support ∩ (𝓡∂ (2 + 1)).boundary W.W =
      {w | ∃ r e, (∀ c top, (r, e) ∉ Γ.legs c top) ∧ w = Γ.arc r (1 / 2, level e, 0)} := by
  ext w
  simp only [RibbonGraph.support, mem_inter_iff, mem_union, mem_iUnion, mem_image, mem_ofPred]
  constructor
  · rintro ⟨⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ | ⟨r, ⟨s, t, z⟩,
      ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩, hb⟩
    · obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
      obtain ⟨e, he, -⟩ := (H (s, t, 0) ⟨hU ⟨hs, ht, by norm_num⟩, by simp [within]⟩).2.1.1 hb
      exact he.elim
    · obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
      obtain ⟨e, he, rfl : t = level e⟩ := (H (1 / 2, t, 0) ⟨hU ⟨by norm_num, ht, by norm_num⟩,
        fun _ => ht.1, fun _ => ht.2⟩).2.1.1 hb
      exact ⟨r, e, he, rfl⟩
  · rintro ⟨r, e, he, rfl⟩
    have ht := RibbonGraph.level_mem e
    obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
    exact ⟨.inr ⟨r, (1 / 2, level e, 0), ⟨rfl, ht, rfl⟩, rfl⟩,
      (H (1 / 2, level e, 0) ⟨hU ⟨by norm_num, ht, by norm_num⟩,
        fun _ => ht.1, fun _ => ht.2⟩).2.1.2 ⟨e, he, rfl⟩⟩

/-- A graph misses the base points of the boundary. -/
theorem disjoint_boundaryPoints (Γ : RibbonGraph W) : Disjoint Γ.support (boundaryPoints W) := by
  refine disjoint_left.2 fun w hw hp => ?_
  have hb : w ∈ (𝓡∂ (2 + 1)).boundary W.W := by
    rw [← W.range_union]
    rcases hp with ⟨m, -, rfl⟩ | ⟨m, -, rfl⟩
    exacts [.inl (mem_range_self m), .inr (mem_range_self m)]
  obtain ⟨r, e, he, rfl⟩ := (support_inter_boundary Γ).subset ⟨hw, hb⟩
  exact Γ.end_notMem r e he hp

/-- The base points of the incoming and of the outgoing boundary are off the graph. -/
theorem disjoint_basepoints (Γ : RibbonGraph W) :
    Disjoint Γ.support (W.incl₀ '' W.base₀.basepoints) ∧
      Disjoint Γ.support (W.incl₁ '' W.base₁.basepoints) :=
  disjoint_union_right.1 (disjoint_boundaryPoints Γ)

/-- In a closed manifold all ends of arcs are on coupons. -/
theorem exists_coupon_of_boundary_eq_empty (Γ : RibbonGraph W)
    (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅) (r : Fin Γ.arcs) (e : Bool) :
    ∃ c top, (r, e) ∈ Γ.legs c top := by
  by_contra h
  push Not at h
  have := (support_inter_boundary Γ).superset ⟨r, e, h, rfl⟩
  rw [hW, inter_empty] at this
  exact this

/-- **Non-example.**  In a closed manifold there is no graph with arcs and without coupons. -/
theorem arcs_eq_zero (Γ : RibbonGraph W) (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅)
    (hc : Γ.coupons = 0) : Γ.arcs = 0 := by
  by_contra h
  obtain ⟨c, -⟩ := exists_coupon_of_boundary_eq_empty Γ hW ⟨0, Nat.pos_of_ne_zero h⟩ true
  exact absurd c.isLt (by omega)

/-- An end of an arc is at one place of one base only. -/
theorem leg_unique (Γ : RibbonGraph W) {c c' : Fin Γ.coupons} {top top' : Bool}
    {i : Fin (Γ.legs c top).length} {j : Fin (Γ.legs c' top').length}
    (h : (Γ.legs c top).get i = (Γ.legs c' top').get j) :
    c = c' ∧ top = top' ∧ (i : ℕ) = j :=
  Γ.leg_unique h

/-- Between its ends an arc meets no coupon. -/
theorem arc_notMem_coupon (Γ : RibbonGraph W) (r : Fin Γ.arcs) (c : Fin Γ.coupons) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : Γ.arc r (1 / 2, t, 0) ∉ Γ.coupon c '' box := by
  rintro ⟨q, hq, h⟩
  obtain ⟨e, top, -, he⟩ := Γ.arc_coupon r c (1 / 2, t, 0)
    ⟨by norm_num, Ioo_subset_Icc_self ht, by norm_num⟩ q hq h.symm
  have he : t = level e := he
  cases e <;> simp [level] at he <;> simp [he] at ht

/-- The framing is transversal to every thick stratum. -/
theorem framing_notMem_span (h : IsThick W F f) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p ((0, 0, 1) : ℝ × ℝ × ℝ) ∉
      Submodule.map (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p).toLinearMap
        (Submodule.span ℝ {((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, 0) : ℝ × ℝ × ℝ)}) := by
  obtain ⟨U, -, hU, -, -, H⟩ := h
  have hi := (H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).1
  rintro ⟨v, hv, e⟩
  have hv' : v = ((0, 0, 1) : ℝ × ℝ × ℝ) := hi e
  subst hv'
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 hv
  have h' : a * 0 + b * 0 = (1 : ℝ) := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  simp at h'

/-- The directions upwards, to the right and along the framing of a coupon are, in this order, a
negative basis. -/
theorem coupon_negative (Γ : RibbonGraph W) (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡∂ (2 + 1)) (Γ.coupon c p)),
      (∀ i, b i = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.coupon c) p
        (![(0, 1, 0), (1, 0, 0), (0, 0, 1)] i : ℝ × ℝ × ℝ)) ∧
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        -W.orientation.toOrientation.toFun (Γ.coupon c p) := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
  obtain ⟨-, hb, ho⟩ := H p ⟨hU hp, by simp [within]⟩
  obtain ⟨A, hA, h⟩ := ho (by
    rw [← ModelWithCorners.compl_boundary]
    exact fun h => (hb.1 h).elim fun e he => he.1)
  let b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    (Module.Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1)
  refine ⟨b.map A, fun i => (hA (b i)).trans (congrArg _ ?_), Eq.trans (Eq.symm ?_) h⟩
  · change (Module.Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1) i = _
    fin_cases i <;> simp [spaceCoord, show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl]
  · refine (Manifold.reindex_map_orientation_eq_iff finrank_space finrank_euclideanSpace_fin _ b (b.map A) A).2 ?_
    exact zero_lt_one.trans_eq (b.map A).det_self.symm

/-- Where an arc ends on a coupon, by its upper or by its lower end, its framing is that of the
coupon: a point over the end of the arc is over a point of the base at the same height. -/
theorem framing_continues (Γ : RibbonGraph W) (c : Fin Γ.coupons) (top : Bool)
    (i : Fin (Γ.legs c top).length) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, Γ.arc ((Γ.legs c top).get i).1 (1 / 2, level ((Γ.legs c top).get i).2, z) =
      Γ.coupon c (x, level top, z) := by
  refine ⟨portPlace _ i (1 / 2), RibbonGraph.portPlace_mem i (by norm_num),
    (Γ.arc_level c top i (by norm_num) hz).trans (congrArg (Γ.coupon c) ?_)⟩
  unfold joint
  split_ifs <;> norm_num

/-- Where an arc ends on the boundary, the framing runs along the boundary. -/
theorem framing_mem_boundary (Γ : RibbonGraph W) {r : Fin Γ.arcs} {e : Bool}
    (h : ∀ c top, (r, e) ∉ Γ.legs c top) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc r (1 / 2, level e, z) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  have ht := RibbonGraph.level_mem e
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
  exact (H (1 / 2, level e, z) ⟨hU ⟨by norm_num, ht, hz⟩, fun _ => ht.1, fun _ => ht.2⟩).2.1.2
    ⟨e, h, rfl⟩

/-- The loop around an arc starts at the parallel copy and passes the left, the back and the right
of the arc. -/
theorem meridian_values (Γ : RibbonGraph W) (r : Fin Γ.arcs) :
    (Γ.meridian r ⟨0, by norm_num⟩ : W.W) = Γ.arc r (1 / 2, 1 / 2, 1) ∧
      (Γ.meridian r ⟨1 / 4, by norm_num⟩ : W.W) = Γ.arc r (0, 1 / 2, 0) ∧
      (Γ.meridian r ⟨1 / 2, by norm_num⟩ : W.W) = Γ.arc r (1 / 2, 1 / 2, -1) ∧
      (Γ.meridian r ⟨3 / 4, by norm_num⟩ : W.W) = Γ.arc r (1, 1 / 2, 0) := by
  have e : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have e' : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have e'' : 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine congrArg (Γ.arc r) ?_ <;> simp only [e, e', e''] <;>
    norm_num [Real.sin_add_pi, Real.cos_add_pi]

/-- **Non-example.**  The mirror image of a thick stratum is none. -/
theorem not_isThick_mirror (h : IsThick W F f) : ¬ IsThick W F fun q => f (1 - q.1, q.2) := by
  intro h'
  change IsThick W F (f ∘ mirror) at h'
  obtain ⟨U, hU, hbU, hs, -, H⟩ := h
  obtain ⟨V, hV, hbV, hs', -, H'⟩ := h'
  have hc : mirror (1 / 2, 1 / 2, 0) = (1 / 2, 1 / 2, 0) := by norm_num [mirror]
  have hm : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := by norm_num [box]
  have hw : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ interior (within F) := centre_mem_interior_within
  have hi : f (1 / 2, 1 / 2, 0) ∈ (𝓡∂ (2 + 1)).interior W.W := by
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    obtain ⟨e, -, he⟩ := (H _ ⟨hbU hm, interior_subset hw⟩).2.1.1 hb
    cases e <;> norm_num [level] at he
  have hd := ((hs _ ⟨hbU hm, interior_subset hw⟩).contMDiffAt
    (Filter.inter_mem (hU.mem_nhds (hbU hm)) (mem_interior_iff_mem_nhds.1 hw))).mdifferentiableAt
      (by simp)
  refine not_preservesAt_mirror _ (Manifold.Orientation.PreservesAt.of_comp_left (g := f)
    (hc.symm ▸ preservesAt_swap_iff.1 ((H _ ⟨hbU hm, interior_subset hw⟩).2.2 hi))
    (preservesAt_swap_iff.1 ((H' _ ⟨hbV hm, interior_subset hw⟩).2.2
      (by rwa [Function.comp_apply, hc]))) (hc.symm ▸ hd)
    (hasFDerivAt_mirror _).differentiableAt.mdifferentiableAt)

/-- **Non-example.**  A constant map is no thick stratum. -/
theorem not_isThick_const (y : W.W) : ¬ IsThick W F fun _ => y := by
  intro h
  have h' := h.injOn_box (x₁ := (0, 0, 0)) (x₂ := (1, 0, 0)) ⟨by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num⟩ rfl
  simp at h'

/-- **Comparison.**  A graph of `FieldTheoryResults.SurgeryHQFT.RibbonGraph` is a graph with the same points
and the same coupons, and it is upright. -/
theorem exists_of_inputs (Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph W) :
    ∃ Γ' : RibbonGraph W, Γ'.IsUpright ∧ Γ'.support = Γ.support ∧ Γ'.coupons = Γ.coupons :=
  ⟨.ofInputs Γ, RibbonGraph.isUpright_ofInputs Γ, RibbonGraph.support_ofInputs Γ, rfl⟩

/-- **Comparison.**  Every upright graph comes from one. -/
theorem exists_inputs (Γ : RibbonGraph W) (h : Γ.IsUpright) :
    ∃ Γ' : FieldTheoryResults.SurgeryHQFT.RibbonGraph W, Γ'.support = Γ.support ∧ Γ'.coupons = Γ.coupons :=
  ⟨h.byInputs, h.support_byInputs, rfl⟩

end FurtherTheory.GraphHQFT.RibbonGraphSanity
