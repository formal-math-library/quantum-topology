import Canon.Geometry.Manifold.Bordism.TwoBordism.Core
import Canon.Lemmas.Manifold.CornerWall
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The unit square as a `⟨2⟩`-manifold

The unit square `[0, 1]²` with the product charts of `[0, 1]`, read in the quadrant of the plane:
a compact smooth surface with corners.  Its connected faces are its four edges, and the pairs of
opposite edges `∂₀ = {t = 0} ∪ {t = 1}` and `∂₁ = {s = 0} ∪ {s = 1}` make it a `⟨2⟩`-manifold.

* `SquareTwoBordism.Sq`: the square, with its charts and `SquareTwoBordism.isManifold`.
* `SquareTwoBordism.cornerIndex_eq_edgeCount`: the corner index counts the edges through a point.
* `SquareTwoBordism.janichStructure`: the `⟨2⟩`-structure.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace SquareTwoBordism

/-- The unit square `[0, 1]²`, as a type of its own so that it can carry quadrant charts. -/
def Sq : Type := unitInterval × unitInterval

/-- The product topology of the unit square. -/
instance : TopologicalSpace Sq := inferInstanceAs (TopologicalSpace (unitInterval × unitInterval))

/-- The unit square is compact. -/
instance : CompactSpace Sq := inferInstanceAs (CompactSpace (unitInterval × unitInterval))

/-- The unit square is Hausdorff. -/
instance : T2Space Sq := inferInstanceAs (T2Space (unitInterval × unitInterval))

/-- The point `(s, t)` of the unit square. -/
def pt (s t : unitInterval) : Sq := (s, t)

/-- The first coordinate `s` of a point of the unit square. -/
def sc (p : Sq) : unitInterval := Prod.fst (α := unitInterval) (β := unitInterval) p

/-- The second coordinate `t` of a point of the unit square. -/
def tc (p : Sq) : unitInterval := Prod.snd (α := unitInterval) (β := unitInterval) p

/-- Two points of the square with the same coordinates are equal. -/
theorem ext_coord {p q : Sq} (hs : (sc p : ℝ) = sc q) (ht : (tc p : ℝ) = tc q) : p = q :=
  Prod.ext (α := unitInterval) (β := unitInterval) (Subtype.ext hs) (Subtype.ext ht)

/-- A point of the square is `(a, b)` exactly when its coordinates are `a` and `b`. -/
theorem eq_pt_iff {p : Sq} {a b : unitInterval} : p = pt a b ↔ sc p = a ∧ tc p = b :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
    fun h => Prod.ext (α := unitInterval) (β := unitInterval) h.1 h.2⟩

/-- The product of two closed half-lines is the closed quadrant of the plane. -/
def quadEquiv : EuclideanHalfSpace 1 × EuclideanHalfSpace 1 ≃ₜ EuclideanQuadrant 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.1.1 0, p.2.1 0], fun i => by
    fin_cases i
    · exact p.1.2
    · exact p.2.2⟩
  invFun x := (⟨WithLp.toLp 2 fun _ => x.1 0, x.2 0⟩, ⟨WithLp.toLp 2 fun _ => x.1 1, x.2 1⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    · ext i
      rw [Subsingleton.elim i 0]
      rfl
  right_inv x := by
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => ?_)) _) (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => ?_)) _)
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val

/-- The chart of the square at `p`: the product of the charts of `[0, 1]` at the two
coordinates of `p`, read in the quadrant. -/
def chart (p : Sq) : OpenPartialHomeomorph Sq (EuclideanQuadrant 2) :=
  ((chartAt (EuclideanHalfSpace 1) (sc p)).prod (chartAt (EuclideanHalfSpace 1) (tc p))).trans
    quadEquiv.toOpenPartialHomeomorph

/-- The unit square is charted on the quadrant, by the products of the charts of `[0, 1]`. -/
instance : ChartedSpace (EuclideanQuadrant 2) Sq where
  atlas := range chart
  chartAt := chart
  mem_chart_source p := ⟨⟨mem_chart_source _ (sc p), mem_chart_source _ (tc p)⟩, trivial⟩
  chart_mem_atlas p := ⟨p, rfl⟩

/-- The number of coordinates of `p` that are `0` or `1`: the number of edges through `p`. -/
def edgeCount (p : Sq) : ℕ :=
  (if sc p = 0 ∨ sc p = 1 then 1 else 0) + (if tc p = 0 ∨ tc p = 1 then 1 else 0)

/-- The vertical edge `{s = a}` of the square. -/
def sEdge (a : unitInterval) : Set Sq := {p | sc p = a}

/-- The horizontal edge `{t = a}` of the square. -/
def tEdge (a : unitInterval) : Set Sq := {p | tc p = a}

/-- The four edges of the square. -/
def edges : Set (Set Sq) := {sEdge 0, sEdge 1, tEdge 0, tEdge 1}

/-- The face `∂₀ = {t = 0} ∪ {t = 1}` of the square: its bottom and top edges. -/
def face0 : Set Sq := tEdge 0 ∪ tEdge 1

/-- The face `∂₁ = {s = 0} ∪ {s = 1}` of the square: its left and right edges. -/
def face1 : Set Sq := sEdge 0 ∪ sEdge 1

/-- The two faces of the square as a `⟨2⟩`-manifold. -/
def face : Fin 2 → Set Sq := ![face0, face1]

/-- The linear identification of `ℝ¹ × ℝ¹` with `ℝ²`. -/
def pairLin : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.1 0, z.2 0]
  invFun y := (WithLp.toLp 2 fun _ => y 0, WithLp.toLp 2 fun _ => y 1)
  map_add' u v := by
    ext j
    fin_cases j
    · simp
    · simp
  map_smul' r u := by
    ext j
    fin_cases j
    · simp
    · simp
  left_inv z := by
    refine Prod.ext ?_ ?_ <;>
    · ext i
      rw [Subsingleton.elim i 0]
      simp
  right_inv y := by ext i; fin_cases i <;> simp

/-- The continuous linear identification of `ℝ¹ × ℝ¹` with `ℝ²`. -/
def pairCLE : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  pairLin.toContinuousLinearEquiv

/-- The quadrant model is the product of two half-line models, read through `pairCLE`. -/
theorem quad_comp (z : EuclideanHalfSpace 1 × EuclideanHalfSpace 1) :
    (modelWithCornersEuclideanQuadrant 2) (quadEquiv z) = pairCLE (((𝓡∂ 1).prod (𝓡∂ 1)) z) := by
  ext i
  fin_cases i <;> rfl

/-- The inverse of the quadrant model is the inverse of the product of two half-line
models, read through `pairCLE`. -/
theorem quad_symm_comp (x : EuclideanSpace ℝ (Fin 2)) :
    quadEquiv.symm ((modelWithCornersEuclideanQuadrant 2).symm x) =
      ((𝓡∂ 1).prod (𝓡∂ 1)).symm (pairCLE.symm x) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
  · ext i
    rw [Subsingleton.elim i 0]
    simp [quadEquiv, modelWithCornersEuclideanQuadrant,
      modelWithCornersEuclideanHalfSpace_symm_apply, pairCLE, pairLin]

/-- The range of the quadrant model is that of the product model, read through `pairCLE`. -/
theorem range_quad : range (modelWithCornersEuclideanQuadrant 2) =
    pairCLE.symm ⁻¹' range ((𝓡∂ 1).prod (𝓡∂ 1)) := by
  ext x
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  change x ∈ range (Subtype.val : EuclideanQuadrant 2 → _) ↔ _
  rw [range_euclideanQuadrant]
  simp [Fin.forall_fin_two, pairCLE, pairLin]

/-- The unit square is a smooth manifold with corners: its changes of charts are those of
`[0, 1] × [0, 1]`, read through `pairCLE`. -/
instance isManifold : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ Sq := by
  refine isManifold_of_contDiffOn (modelWithCornersEuclideanQuadrant 2) ∞ Sq ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  have hP : ((chartAt (EuclideanHalfSpace 1) (sc p)).prod
      (chartAt (EuclideanHalfSpace 1) (tc p)) :
        OpenPartialHomeomorph (unitInterval × unitInterval) _) ∈
      atlas (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
        (unitInterval × unitInterval) :=
    chart_mem_atlas _ (M := unitInterval × unitInterval) p
  have hQ : ((chartAt (EuclideanHalfSpace 1) (sc q)).prod
      (chartAt (EuclideanHalfSpace 1) (tc q)) :
        OpenPartialHomeomorph (unitInterval × unitInterval) _) ∈
      atlas (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
        (unitInterval × unitInterval) :=
    chart_mem_atlas _ (M := unitInterval × unitInterval) q
  have hT := HasGroupoid.compatible (G := contDiffGroupoid ∞ ((𝓡∂ 1).prod (𝓡∂ 1))) hP hQ
  have hT1 := (mem_groupoid_of_pregroupoid.1 hT).1
  have key := pairCLE.contDiff.comp_contDiffOn
    (hT1.comp_continuousLinearMap pairCLE.symm.toContinuousLinearMap)
  convert key using 1
  · funext x
    let P : OpenPartialHomeomorph (unitInterval × unitInterval) _ :=
      (chartAt (EuclideanHalfSpace 1) (sc p)).prod (chartAt (EuclideanHalfSpace 1) (tc p))
    let Q : OpenPartialHomeomorph (unitInterval × unitInterval) _ :=
      (chartAt (EuclideanHalfSpace 1) (sc q)).prod (chartAt (EuclideanHalfSpace 1) (tc q))
    change (modelWithCornersEuclideanQuadrant 2)
      (quadEquiv (Q (P.symm (quadEquiv.symm ((modelWithCornersEuclideanQuadrant 2).symm x))))) =
      pairCLE (((𝓡∂ 1).prod (𝓡∂ 1)) (Q (P.symm (((𝓡∂ 1).prod (𝓡∂ 1)).symm (pairCLE.symm x)))))
    rw [quad_comp, quad_symm_comp]
  · ext x
    have hx := quad_symm_comp x
    have hr : x ∈ range (modelWithCornersEuclideanQuadrant 2) ↔
        pairCLE.symm x ∈ range ((𝓡∂ 1).prod (𝓡∂ 1)) := by rw [range_quad]; rfl
    let P : OpenPartialHomeomorph (unitInterval × unitInterval) _ :=
      (chartAt (EuclideanHalfSpace 1) (sc p)).prod (chartAt (EuclideanHalfSpace 1) (tc p))
    let Q : OpenPartialHomeomorph (unitInterval × unitInterval) _ :=
      (chartAt (EuclideanHalfSpace 1) (sc q)).prod (chartAt (EuclideanHalfSpace 1) (tc q))
    constructor
    · rintro ⟨⟨⟨-, h1⟩, h2, -⟩, h3⟩
      refine ⟨⟨?_, ?_⟩, hr.1 h3⟩
      · have h : quadEquiv.symm ((modelWithCornersEuclideanQuadrant 2).symm x) ∈ P.target := h1
        rw [hx] at h
        exact h
      · have h : P.symm (quadEquiv.symm ((modelWithCornersEuclideanQuadrant 2).symm x)) ∈
            Q.source := h2
        rw [hx] at h
        exact h
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨trivial, ?_⟩, ?_, trivial⟩, hr.2 h3⟩
      · show quadEquiv.symm ((modelWithCornersEuclideanQuadrant 2).symm x) ∈ P.target
        rw [hx]
        exact h1
      · show P.symm (quadEquiv.symm ((modelWithCornersEuclideanQuadrant 2).symm x)) ∈ Q.source
        rw [hx]
        exact h2

/-- A point of `[0, 1]` has chart coordinate `0` at itself exactly when it is an end point. -/
theorem chartAt_unitInterval_self_eq_zero (s : unitInterval) :
    (chartAt (EuclideanHalfSpace 1) s s).1 0 = 0 ↔ s = 0 ∨ s = 1 := by
  by_cases h : (s : ℝ) < 1
  · rw [Icc_chartedSpaceChartAt_of_le_top h, IccLeftChart_apply]
    change (s : ℝ) - 0 = 0 ↔ _
    have h1 : s ≠ 1 := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [sub_zero, or_iff_left h1]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  · have h1 : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.1 h))
    rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h), IccRightChart_apply]
    change (1 : ℝ) - s = 0 ↔ _
    rw [h1]
    simp

/-- The corner index of a point of the square is the number of edges through it. -/
theorem cornerIndex_eq_edgeCount (p : Sq) : cornerIndex (m := 2) p = edgeCount p := by
  change (Finset.univ.filter fun i : Fin 2 => (chart p p).1 i = 0).card = _
  rw [Finset.card_filter, Fin.sum_univ_two]
  have e0 : (chart p p).1 0 = (chartAt (EuclideanHalfSpace 1) (sc p) (sc p)).1 0 := rfl
  have e1 : (chart p p).1 1 = (chartAt (EuclideanHalfSpace 1) (tc p) (tc p)).1 0 := rfl
  simp only [edgeCount, e0, e1, chartAt_unitInterval_self_eq_zero]

/-- The four corners of the square have corner index `2`. -/
theorem cornerIndex_pt_of_ends {a b : unitInterval} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    cornerIndex (m := 2) (pt a b) = 2 := by
  rw [cornerIndex_eq_edgeCount]
  simp [edgeCount, sc, tc, pt, ha, hb]

/-- A point of `[0, 1]` has positive chart coordinate at itself exactly when it is no end
point. -/
theorem chartAt_unitInterval_self_pos (s : unitInterval) :
    0 < (chartAt (EuclideanHalfSpace 1) s s).1 0 ↔ ¬(s = 0 ∨ s = 1) := by
  rw [← chartAt_unitInterval_self_eq_zero]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (chartAt (EuclideanHalfSpace 1) s s).2
    (Ne.symm h)⟩

/-- The boundary of the square is the union of its two faces. -/
theorem boundary_eq : (modelWithCornersEuclideanQuadrant 2).boundary Sq = face0 ∪ face1 := by
  ext x
  have hI : (modelWithCornersEuclideanQuadrant 2).IsInteriorPoint x ↔ ∀ i, 0 < (chart x x).1 i := by
    rw [ModelWithCorners.IsInteriorPoint]
    change (chart x x).1 ∈ interior (range (Subtype.val : EuclideanQuadrant 2 → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    exact Iff.rfl
  have e0 : (chart x x).1 0 = (chartAt (EuclideanHalfSpace 1) (sc x) (sc x)).1 0 := rfl
  have e1 : (chart x x).1 1 = (chartAt (EuclideanHalfSpace 1) (tc x) (tc x)).1 0 := rfl
  change (modelWithCornersEuclideanQuadrant 2).IsBoundaryPoint x ↔ _
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI,
    Fin.forall_fin_two, e0, e1, chartAt_unitInterval_self_pos, chartAt_unitInterval_self_pos]
  simp only [face0, face1, tEdge, sEdge, mem_union, mem_ofPred_eq]
  tauto

/-- The two faces of the square meet in its four corners. -/
theorem face0_inter_face1 : face0 ∩ face1 = {pt 0 0, pt 0 1, pt 1 0, pt 1 1} := by
  ext p
  simp only [face0, face1, tEdge, sEdge, mem_inter_iff, mem_union, mem_ofPred_eq,
    mem_insert_iff, mem_singleton_iff, eq_pt_iff]
  tauto

/-- A point whose two coordinates are end points lies on both faces. -/
theorem pt_mem_face0_inter_face1 {a b : unitInterval} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) : pt a b ∈ face0 ∩ face1 := by
  refine ⟨?_, ?_⟩
  · rcases hb with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rcases ha with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

/-- A vertical edge is not a horizontal edge. -/
theorem sEdge_ne_tEdge {a b : unitInterval} (hb : b = 0 ∨ b = 1) : sEdge a ≠ tEdge b := by
  intro h
  have hm : pt a ⟨1 / 2, by norm_num, by norm_num⟩ ∈ sEdge a := rfl
  rw [h] at hm
  have hm' : ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = b :=
    congrArg Subtype.val hm
  rcases hb with rfl | rfl
  · norm_num at hm'
  · norm_num at hm'

/-- The two vertical edges differ, and so do the two horizontal edges. -/
theorem sEdge_zero_ne_one : sEdge 0 ≠ sEdge 1 ∧ tEdge 0 ≠ tEdge 1 := by
  constructor
  · intro h
    have hm : pt 0 0 ∈ sEdge 0 := rfl
    rw [h] at hm
    have h' : (0 : ℝ) = 1 := congrArg Subtype.val (show sc (pt 0 0) = 1 from hm)
    norm_num at h'
  · intro h
    have hm : pt 0 0 ∈ tEdge 0 := rfl
    rw [h] at hm
    have h' : (0 : ℝ) = 1 := congrArg Subtype.val (show tc (pt 0 0) = 1 from hm)
    norm_num at h'

open Classical in
/-- Of two different sets, the number of those that contain `x`. -/
theorem encard_sep_edgePair {a b : Set Sq} (hab : a ≠ b) (x : Sq) :
    {F ∈ ({a, b} : Set (Set Sq)) | x ∈ F}.encard =
      (if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0) := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp only [ha, hb, if_true, if_false]
  · have : {F ∈ ({a, b} : Set (Set Sq)) | x ∈ F} = {a, b} := by
      ext F
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [this, encard_pair hab]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set Sq)) | x ∈ F} = {a} := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_right (by rintro rfl; exact hb hx),
        fun h => ⟨Or.inl h, by rw [h]; exact ha⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set Sq)) | x ∈ F} = {b} := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_left (by rintro rfl; exact ha hx),
        fun h => ⟨Or.inr h, by rw [h]; exact hb⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set Sq)) | x ∈ F} = ∅ := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hx⟩
      exacts [ha hx, hb hx]
    rw [this, encard_empty]
    norm_num

open Classical in
/-- The number of edges through a point is its `edgeCount`. -/
theorem encard_edges (x : Sq) : {F ∈ edges | x ∈ F}.encard = edgeCount x := by
  have hsplit : {F ∈ edges | x ∈ F} =
      {F ∈ ({sEdge 0, sEdge 1} : Set (Set Sq)) | x ∈ F} ∪
        {F ∈ ({tEdge 0, tEdge 1} : Set (Set Sq)) | x ∈ F} := by
    ext F
    simp only [edges, mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
    tauto
  have hdisj : Disjoint {F ∈ ({sEdge 0, sEdge 1} : Set (Set Sq)) | x ∈ F}
      {F ∈ ({tEdge 0, tEdge 1} : Set (Set Sq)) | x ∈ F} := by
    refine disjoint_left.2 fun F hF hF' => ?_
    rcases hF.1 with rfl | rfl <;> rcases hF'.1 with h | h
    all_goals first
      | exact sEdge_ne_tEdge (Or.inl rfl) h
      | exact sEdge_ne_tEdge (Or.inr rfl) h
  rw [hsplit, encard_union_eq hdisj, encard_sep_edgePair sEdge_zero_ne_one.1,
    encard_sep_edgePair sEdge_zero_ne_one.2]
  have h01 : (0 : unitInterval) ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  simp only [sEdge, tEdge, mem_ofPred_eq, edgeCount]
  by_cases hs0 : sc x = 0 <;> by_cases hs1 : sc x = 1 <;> by_cases ht0 : tc x = 0 <;>
    by_cases ht1 : tc x = 1 <;> simp_all <;> norm_num

/-- The left and right edges are disjoint. -/
theorem disjoint_sEdge : Disjoint (sEdge 0) (sEdge 1) := disjoint_left.2 fun x h h' => by
  have : (0 : unitInterval) = 1 := (h : sc x = 0).symm.trans h'
  exact absurd (congrArg Subtype.val this) (by norm_num)

/-- The bottom and top edges are disjoint. -/
theorem disjoint_tEdge : Disjoint (tEdge 0) (tEdge 1) := disjoint_left.2 fun x h h' => by
  have : (0 : unitInterval) = 1 := (h : tc x = 0).symm.trans h'
  exact absurd (congrArg Subtype.val this) (by norm_num)

/-- No edge lies in the set of corners. -/
theorem not_subset_face0_inter_face1 : ∀ F ∈ edges, ¬F ⊆ face0 ∩ face1 := by
  intro F hF hsub
  have half : ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ≠ 0 ∧
      ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ≠ 1 := by norm_num
  simp only [edges, mem_insert_iff, mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · rcases (hsub (show pt 0 ⟨1 / 2, by norm_num, by norm_num⟩ ∈ sEdge 0 from rfl)).1 with h | h
    · exact half.1 (congrArg Subtype.val (h : tc _ = 0))
    · exact half.2 (congrArg Subtype.val (h : tc _ = 1))
  · rcases (hsub (show pt 1 ⟨1 / 2, by norm_num, by norm_num⟩ ∈ sEdge 1 from rfl)).1 with h | h
    · exact half.1 (congrArg Subtype.val (h : tc _ = 0))
    · exact half.2 (congrArg Subtype.val (h : tc _ = 1))
  · rcases (hsub (show pt ⟨1 / 2, by norm_num, by norm_num⟩ 0 ∈ tEdge 0 from rfl)).2 with h | h
    · exact half.1 (congrArg Subtype.val (h : sc _ = 0))
    · exact half.2 (congrArg Subtype.val (h : sc _ = 1))
  · rcases (hsub (show pt ⟨1 / 2, by norm_num, by norm_num⟩ 1 ∈ tEdge 1 from rfl)).2 with h | h
    · exact half.1 (congrArg Subtype.val (h : sc _ = 0))
    · exact half.2 (congrArg Subtype.val (h : sc _ = 1))

/-- A preconnected set that is cut out of `F` by an open set whose complement in `F` is
also open is a connected component of `F`. -/
theorem connectedComponentIn_eq_of_open {F O U V : Set Sq} {x : Sq} (hO : IsPreconnected O)
    (hOF : O = F ∩ U) (hU : IsOpen U) (hV : IsOpen V) (hcov : F ⊆ U ∪ V)
    (hdisj : F ∩ (U ∩ V) = ∅) (hx : x ∈ O) : connectedComponentIn F x = O := by
  have hxFU : x ∈ F ∩ U := hOF ▸ hx
  apply Subset.antisymm
  · have hsub := connectedComponentIn_subset F x
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn
        (F := F) (x := x)) U V hU hV (hsub.trans hcov) (by
          refine eq_empty_of_forall_notMem fun y hy => ?_
          have : y ∈ F ∩ (U ∩ V) := ⟨hsub hy.1, hy.2⟩
          rw [hdisj] at this
          exact this) with hu | hv
    · intro y hy
      rw [hOF]
      exact ⟨hsub hy, hu hy⟩
    · have : x ∈ F ∩ (U ∩ V) := ⟨hxFU.1, hxFU.2, hv (mem_connectedComponentIn hxFU.1)⟩
      rw [hdisj] at this
      exact absurd this (notMem_empty x)
  · exact hO.subset_connectedComponentIn hx (hOF ▸ inter_subset_left)

/-- Being an end point of `[0, 1]`, read on real numbers. -/
theorem ends_iff (u : unitInterval) : (u = 0 ∨ u = 1) ↔ ((u : ℝ) = 0 ∨ (u : ℝ) = 1) := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- Not being an end point of `[0, 1]`, read on real numbers. -/
theorem mid_iff (u : unitInterval) : ¬(u = 0 ∨ u = 1) ↔ (0 < (u : ℝ) ∧ (u : ℝ) < 1) := by
  rw [ends_iff]
  have h0 := u.2.1
  have h1 := u.2.2
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne h0 fun e => h (Or.inl e.symm), lt_of_le_of_ne h1 fun e => h (Or.inr e)⟩
  · rintro ⟨a, b⟩ (e | e) <;> linarith

/-- Exactly one edge passes through `y` when one coordinate is an end point and the other
is not. -/
theorem edgeCount_eq_one_iff (y : Sq) : edgeCount y = 1 ↔
    (((sc y : ℝ) = 0 ∨ (sc y : ℝ) = 1) ∧ 0 < (tc y : ℝ) ∧ (tc y : ℝ) < 1) ∨
      (0 < (sc y : ℝ) ∧ (sc y : ℝ) < 1 ∧ ((tc y : ℝ) = 0 ∨ (tc y : ℝ) = 1)) := by
  rw [← ends_iff, ← ends_iff, ← mid_iff, ← and_assoc, ← mid_iff]
  unfold edgeCount
  split_ifs with h1 h2 h2 <;> simp_all

/-- The first coordinate is continuous. -/
theorem continuous_sc : Continuous fun y : Sq => (sc y : ℝ) :=
  continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := unitInterval))

/-- The second coordinate is continuous. -/
theorem continuous_tc : Continuous fun y : Sq => (tc y : ℝ) :=
  continuous_subtype_val.comp (continuous_snd (X := unitInterval) (Y := unitInterval))

/-- Two end points of `[0, 1]` are equal when closer than `1 / 2`, and further apart than
`1 / 2` otherwise. -/
theorem near_iff {S a : ℝ} (hS : S = 0 ∨ S = 1) (ha : a = 0 ∨ a = 1) :
    (|S - a| < 1 / 2 ↔ S = a) ∧ (S ≠ a → 1 / 2 < |S - a|) := by
  rcases hS with rfl | rfl <;> rcases ha with rfl | rfl <;> norm_num

/-- The vertical edge `{s = a}`, parametrised by the real line (clamped to `[0, 1]`). -/
def γs (a : unitInterval) (r : ℝ) : Sq := pt a (projIcc 0 1 zero_le_one r)

/-- The horizontal edge `{t = a}`, parametrised by the real line (clamped to `[0, 1]`). -/
def γt (a : unitInterval) (r : ℝ) : Sq := pt (projIcc 0 1 zero_le_one r) a

/-- The parametrisation of a vertical edge is continuous. -/
theorem continuous_γs (a : unitInterval) : Continuous (γs a) :=
  continuous_const.prodMk continuous_projIcc

/-- The parametrisation of a horizontal edge is continuous. -/
theorem continuous_γt (a : unitInterval) : Continuous (γt a) :=
  continuous_projIcc.prodMk continuous_const

/-- The open vertical edge `{s = a, 0 < t < 1}`. -/
def Os (a : unitInterval) : Set Sq := {y | (sc y : ℝ) = a ∧ 0 < (tc y : ℝ) ∧ (tc y : ℝ) < 1}

/-- The open horizontal edge `{t = a, 0 < s < 1}`. -/
def Ot (a : unitInterval) : Set Sq := {y | (tc y : ℝ) = a ∧ 0 < (sc y : ℝ) ∧ (sc y : ℝ) < 1}

/-- The open vertical edge is the image of the open unit interval. -/
theorem Os_eq_image (a : unitInterval) : Os a = γs a '' Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨tc y, ⟨h2, h3⟩, ext_coord h1.symm ?_⟩
    change ((projIcc 0 1 zero_le_one (tc y : ℝ) : unitInterval) : ℝ) = tc y
    rw [projIcc_of_mem _ (tc y).2]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨rfl, ?_⟩
    change 0 < ((projIcc 0 1 zero_le_one r : unitInterval) : ℝ) ∧
      ((projIcc 0 1 zero_le_one r : unitInterval) : ℝ) < 1
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr)]
    exact hr

/-- The open horizontal edge is the image of the open unit interval. -/
theorem Ot_eq_image (a : unitInterval) : Ot a = γt a '' Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨sc y, ⟨h2, h3⟩, ext_coord ?_ h1.symm⟩
    change ((projIcc 0 1 zero_le_one (sc y : ℝ) : unitInterval) : ℝ) = sc y
    rw [projIcc_of_mem _ (sc y).2]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨rfl, ?_⟩
    change 0 < ((projIcc 0 1 zero_le_one r : unitInterval) : ℝ) ∧
      ((projIcc 0 1 zero_le_one r : unitInterval) : ℝ) < 1
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr)]
    exact hr

/-- The points of the square of corner index `1`: the four open edges. -/
def stratum : Set Sq := {y | edgeCount y = 1}

/-- The component of a point of an open vertical edge in the stratum of corner index `1` is
that open edge. -/
theorem cc_Os {a : unitInterval} (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1) {x : Sq} (hx : x ∈ Os a) :
    connectedComponentIn stratum x = Os a := by
  refine connectedComponentIn_eq_of_open (U := {y | |(sc y : ℝ) - a| < 1 / 2 ∧
      0 < (tc y : ℝ) ∧ (tc y : ℝ) < 1})
    (V := {y | 0 < (sc y : ℝ) ∧ (sc y : ℝ) < 1} ∪ {y | 1 / 2 < |(sc y : ℝ) - a|})
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rw [Os_eq_image]
    exact isPreconnected_Ioo.image _ (continuous_γs a).continuousOn
  · ext y
    simp only [Os, stratum, mem_inter_iff, mem_ofPred_eq, edgeCount_eq_one_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨Or.inl ⟨h1 ▸ ha, h2, h3⟩, ?_, h2, h3⟩
      rw [h1, sub_self, abs_zero]
      norm_num
    · rintro ⟨(⟨hS, -⟩ | ⟨-, -, hT⟩), hU, h2, h3⟩
      · exact ⟨(near_iff hS ha).1.1 hU, h2, h3⟩
      · rcases hT with hT | hT <;> linarith
  · exact (isOpen_lt (continuous_sc.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const continuous_tc).inter (isOpen_lt continuous_tc continuous_const))
  · exact ((isOpen_lt continuous_const continuous_sc).inter
      (isOpen_lt continuous_sc continuous_const)).union
      (isOpen_lt continuous_const (continuous_sc.sub continuous_const).abs)
  · intro y hy
    rcases (edgeCount_eq_one_iff y).1 hy with ⟨hS, h2, h3⟩ | ⟨h1, h2, -⟩
    · by_cases e : (sc y : ℝ) = a
      · left
        refine ⟨?_, h2, h3⟩
        rw [e, sub_self, abs_zero]
        norm_num
      · exact Or.inr (Or.inr ((near_iff hS ha).2 e))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · refine eq_empty_of_forall_notMem fun y ⟨hy, ⟨hU, h2, h3⟩, hV⟩ => ?_
    rcases (edgeCount_eq_one_iff y).1 hy with ⟨hS, -⟩ | ⟨-, -, hT⟩
    · have e := (near_iff hS ha).1.1 hU
      rcases hV with ⟨h1, h1'⟩ | hV
      · rw [e] at h1 h1'
        rcases ha with h | h <;> linarith
      · have hV : 1 / 2 < |(sc y : ℝ) - a| := hV
        rw [e, sub_self, abs_zero] at hV
        norm_num at hV
    · rcases hT with hT | hT <;> linarith

/-- The component of a point of an open horizontal edge in the stratum of corner index `1`
is that open edge. -/
theorem cc_Ot {a : unitInterval} (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1) {x : Sq} (hx : x ∈ Ot a) :
    connectedComponentIn stratum x = Ot a := by
  refine connectedComponentIn_eq_of_open (U := {y | |(tc y : ℝ) - a| < 1 / 2 ∧
      0 < (sc y : ℝ) ∧ (sc y : ℝ) < 1})
    (V := {y | 0 < (tc y : ℝ) ∧ (tc y : ℝ) < 1} ∪ {y | 1 / 2 < |(tc y : ℝ) - a|})
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rw [Ot_eq_image]
    exact isPreconnected_Ioo.image _ (continuous_γt a).continuousOn
  · ext y
    simp only [Ot, stratum, mem_inter_iff, mem_ofPred_eq, edgeCount_eq_one_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨Or.inr ⟨h2, h3, h1 ▸ ha⟩, ?_, h2, h3⟩
      rw [h1, sub_self, abs_zero]
      norm_num
    · rintro ⟨(⟨hT, -⟩ | ⟨-, -, hS⟩), hU, h2, h3⟩
      · rcases hT with hT | hT <;> linarith
      · exact ⟨(near_iff hS ha).1.1 hU, h2, h3⟩
  · exact (isOpen_lt (continuous_tc.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const continuous_sc).inter (isOpen_lt continuous_sc continuous_const))
  · exact ((isOpen_lt continuous_const continuous_tc).inter
      (isOpen_lt continuous_tc continuous_const)).union
      (isOpen_lt continuous_const (continuous_tc.sub continuous_const).abs)
  · intro y hy
    rcases (edgeCount_eq_one_iff y).1 hy with ⟨-, h1, h2⟩ | ⟨h2, h3, hS⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · by_cases e : (tc y : ℝ) = a
      · left
        refine ⟨?_, h2, h3⟩
        rw [e, sub_self, abs_zero]
        norm_num
      · exact Or.inr (Or.inr ((near_iff hS ha).2 e))
  · refine eq_empty_of_forall_notMem fun y ⟨hy, ⟨hU, h2, h3⟩, hV⟩ => ?_
    rcases (edgeCount_eq_one_iff y).1 hy with ⟨hT, -⟩ | ⟨-, -, hS⟩
    · rcases hT with hT | hT <;> linarith
    · have e := (near_iff hS ha).1.1 hU
      rcases hV with ⟨h1, h1'⟩ | hV
      · rw [e] at h1 h1'
        rcases ha with h | h <;> linarith
      · have hV : 1 / 2 < |(tc y : ℝ) - a| := hV
        rw [e, sub_self, abs_zero] at hV
        norm_num at hV

/-- The closure of an open vertical edge is the edge. -/
theorem closure_Os (a : unitInterval) : closure (Os a) = sEdge a := by
  apply Subset.antisymm
  · exact closure_minimal (fun y hy => Subtype.ext hy.1)
      (isClosed_eq (continuous_fst (X := unitInterval) (Y := unitInterval)) continuous_const)
  · intro y hy
    rw [Os_eq_image]
    refine image_closure_subset_closure_image (continuous_γs a) ⟨tc y, ?_, ext_coord ?_ ?_⟩
    · rw [closure_Ioo zero_ne_one]
      exact (tc y).2
    · exact congrArg Subtype.val (hy : sc y = a).symm
    · change ((projIcc 0 1 zero_le_one (tc y : ℝ) : unitInterval) : ℝ) = tc y
      rw [projIcc_of_mem _ (tc y).2]

/-- The closure of an open horizontal edge is the edge. -/
theorem closure_Ot (a : unitInterval) : closure (Ot a) = tEdge a := by
  apply Subset.antisymm
  · exact closure_minimal (fun y hy => Subtype.ext hy.1)
      (isClosed_eq (continuous_snd (X := unitInterval) (Y := unitInterval)) continuous_const)
  · intro y hy
    rw [Ot_eq_image]
    refine image_closure_subset_closure_image (continuous_γt a) ⟨sc y, ?_, ext_coord ?_ ?_⟩
    · rw [closure_Ioo zero_ne_one]
      exact (sc y).2
    · change ((projIcc 0 1 zero_le_one (sc y : ℝ) : unitInterval) : ℝ) = sc y
      rw [projIcc_of_mem _ (sc y).2]
    · exact congrArg Subtype.val (hy : tc y = a).symm

/-- The midpoint `1 / 2` of the unit interval. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The closures of the components of the stratum of corner index `1` are the four edges. -/
theorem closure_connectedComponentIn_eq_edges :
    {F : Set Sq | ∃ x : Sq, edgeCount x = 1 ∧
      F = closure (connectedComponentIn {y : Sq | edgeCount y = 1} x)} = edges := by
  have hend : ∀ u : unitInterval, ((u : ℝ) = 0 ∨ (u : ℝ) = 1) → u = 0 ∨ u = 1 :=
    fun u h => (ends_iff u).2 h
  have hs : ∀ a : unitInterval, (a : ℝ) = 0 ∨ (a : ℝ) = 1 →
      pt a half ∈ Os a ∧ edgeCount (pt a half) = 1 := fun a ha => by
    refine ⟨⟨rfl, by norm_num [half, pt, tc], by norm_num [half, pt, tc]⟩, ?_⟩
    exact (edgeCount_eq_one_iff _).2 (Or.inl ⟨ha, by norm_num [half, pt, tc],
      by norm_num [half, pt, tc]⟩)
  have ht : ∀ a : unitInterval, (a : ℝ) = 0 ∨ (a : ℝ) = 1 →
      pt half a ∈ Ot a ∧ edgeCount (pt half a) = 1 := fun a ha => by
    refine ⟨⟨rfl, by norm_num [half, pt, sc], by norm_num [half, pt, sc]⟩, ?_⟩
    exact (edgeCount_eq_one_iff _).2 (Or.inr ⟨by norm_num [half, pt, sc],
      by norm_num [half, pt, sc], ha⟩)
  change {F : Set Sq | ∃ x : Sq, edgeCount x = 1 ∧ F = closure (connectedComponentIn stratum x)} =
    edges
  ext F
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (edgeCount_eq_one_iff x).1 hx with ⟨hS, h2, h3⟩ | ⟨h1, h2, hT⟩
    · rw [cc_Os hS ⟨rfl, h2, h3⟩, closure_Os]
      rcases hend _ hS with e | e <;> rw [e] <;> simp [edges]
    · rw [cc_Ot hT ⟨rfl, h1, h2⟩, closure_Ot]
      rcases hend _ hT with e | e <;> rw [e] <;> simp [edges]
  · intro hF
    simp only [edges, mem_insert_iff, mem_singleton_iff] at hF
    have h0 : ((0 : unitInterval) : ℝ) = 0 ∨ ((0 : unitInterval) : ℝ) = 1 := Or.inl rfl
    have h1 : ((1 : unitInterval) : ℝ) = 0 ∨ ((1 : unitInterval) : ℝ) = 1 := Or.inr rfl
    rcases hF with rfl | rfl | rfl | rfl
    · exact ⟨_, (hs 0 h0).2, by rw [cc_Os h0 (hs 0 h0).1, closure_Os]⟩
    · exact ⟨_, (hs 1 h1).2, by rw [cc_Os h1 (hs 1 h1).1, closure_Os]⟩
    · exact ⟨_, (ht 0 h0).2, by rw [cc_Ot h0 (ht 0 h0).1, closure_Ot]⟩
    · exact ⟨_, (ht 1 h1).2, by rw [cc_Ot h1 (ht 1 h1).1, closure_Ot]⟩

/-- The connected faces of the square are its four edges. -/
theorem connectedFaces_eq_edges : connectedFaces (m := 2) Sq = edges := by
  unfold connectedFaces
  simp_rw [cornerIndex_eq_edgeCount]
  exact closure_connectedComponentIn_eq_edges

/-- The union of two disjoint edges is a face of the square. -/
theorem isFace_pair {a b : Set Sq} (ha : a ∈ edges) (hb : b ∈ edges) (hab : Disjoint a b) :
    IsFace (m := 2) Sq (a ∪ b) := by
  refine ⟨{a, b}, ?_, ?_, (sUnion_pair a b).symm⟩
  · rw [connectedFaces_eq_edges]
    exact insert_subset ha (singleton_subset_iff.2 hb)
  · exact (pairwise_pair.2 fun _ => ⟨hab, hab.symm⟩)

/-- The unit square as a `⟨2⟩`-manifold, with faces `∂₀ = {t = 0} ∪ {t = 1}` and
`∂₁ = {s = 0} ∪ {s = 1}`. -/
def janichStructure : JanichStructure (m := 2) Sq 2 :=
  JanichStructure.ofNotSubsetInter face
    (fun x => by
      rw [connectedFaces_eq_edges, encard_edges x, cornerIndex_eq_edgeCount x])
    (fun i => by
      fin_cases i
      · exact isFace_pair (by simp [edges]) (by simp [edges]) disjoint_tEdge
      · exact isFace_pair (by simp [edges]) (by simp [edges]) disjoint_sEdge)
    (by
      rw [boundary_eq]
      ext x
      simp [face, Fin.exists_fin_two])
    (fun i j hij F hF' hsub => by
      rw [connectedFaces_eq_edges] at hF'
      refine not_subset_face0_inter_face1 F hF' fun x hx => ?_
      have := hsub hx
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact this
      · exact ⟨this.2, this.1⟩
      · exact absurd rfl hij)

end SquareTwoBordism
