/-
Sphere systems in normal position in a mesh: crossings, gaps and pieces.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageGaps
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh

/-!
# Normal position of a sphere system in a mesh

The crossings of a system are its zeros on the edges of the mesh.  A gap is a segment of an edge
between two crossings on which the function is positive.  A gap lies in one piece, and in a piece
without vertices every crossing is an end of exactly one gap.

* `KneserMilnor.IsPosition`, `KneserMilnor.IsCrossing`, `KneserMilnor.IsGap`.
* `KneserMilnor.IsGap.image_segment_subset`: a gap lies in the piece at its end.
* `KneserMilnor.exists_gap_or_nonneg`, `KneserMilnor.IsGap.eq_of_left`: gaps at a crossing.
* `KneserMilnor.IsPosition.existsUnique_gap`: the gap at a crossing of a piece without vertices.
-/

open Set Metric Filter Topology Geometry Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ} {f : E → ℝ} {a b p q : E}

/-- A sphere system inside a mesh, transverse to it, with discs on the rims in the tetrahedra and
with normal traces on the triangles. -/
structure IsPosition (K : SimplicialComplex ℝ E) (φ : E → N) (h : N → ℝ) : Prop where
  isMesh : Canon.IsMesh K φ
  isSphereSystem : IsSphereSystem h
  zeros_subset : {x | h x = 0} ⊆ interior (φ '' K.space)
  isTransverseTo : IsTransverseTo K (h ∘ φ)
  hasDiscRims : HasDiscRims K (h ∘ φ)
  hasNormalTrace : HasNormalTrace K (h ∘ φ)

/-- A zero on an edge of the complex. -/
def IsCrossing (K : SimplicialComplex ℝ E) (f : E → ℝ) (a : E) : Prop :=
  f a = 0 ∧ ∃ t ∈ K.faces, t.card = 2 ∧ a ∈ convexHull ℝ (t : Set E)

/-- A segment of an edge between two zeros on which the function is positive. -/
def IsGap [DecidableEq E] (K : SimplicialComplex ℝ E) (f : E → ℝ) (a b : E) : Prop :=
  (∃ p q, p ≠ q ∧ {p, q} ∈ K.faces ∧ a ∈ segment ℝ p q ∧ b ∈ segment ℝ p q) ∧ a ≠ b ∧
    f a = 0 ∧ f b = 0 ∧ ∀ x ∈ openSegment ℝ a b, 0 < f x

section Gap

variable [DecidableEq E]

/-- Gaps may be read from either end. -/
theorem IsGap.symm (hg : IsGap K f a b) : IsGap K f b a :=
  ⟨let ⟨p, q, h1, h2, h3, h4⟩ := hg.1; ⟨p, q, h1, h2, h4, h3⟩, hg.2.1.symm, hg.2.2.2.1, hg.2.2.1,
    fun x hx => hg.2.2.2.2 x (openSegment_symm ℝ a b ▸ hx)⟩

/-- The end of a gap is a crossing. -/
theorem IsGap.isCrossing (hg : IsGap K f a b) : IsCrossing K f a := by
  obtain ⟨⟨p, q, hpq, hpqK, ha, -⟩, -, ha0, -⟩ := hg
  exact ⟨ha0, {p, q}, hpqK, Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩

/-- A crossing is on the segment of two vertices. -/
theorem IsCrossing.exists_segment (ha : IsCrossing K f a) :
    ∃ p q, p ≠ q ∧ {p, q} ∈ K.faces ∧ a ∈ segment ℝ p q := by
  obtain ⟨-, t, ht, h2, hat⟩ := ha
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
  exact ⟨p, q, hpq, ht, by rwa [Finset.coe_pair, convexHull_pair] at hat⟩

/-- The closed gap is in the space of the complex, and the function is nonnegative on it. -/
theorem IsGap.segment_subset (hg : IsGap K f a b) :
    segment ℝ a b ⊆ K.space ∧ ∀ x ∈ segment ℝ a b, 0 ≤ f x := by
  obtain ⟨⟨p, q, -, hpqK, ha, hb⟩, -, ha0, hb0, hpos⟩ := hg
  refine ⟨fun x hx => K.convexHull_subset_space hpqK ?_, fun x hx => ?_⟩
  · rw [Finset.coe_pair, convexHull_pair]
    exact (convex_segment p q).segment_subset ha hb hx
  · rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    exacts [ha0.ge, hb0.ge, (hpos x hx).le]

end Gap

namespace IsPosition

/-- The function read on the complex is smooth near its space. -/
theorem isSmoothNear (hp : IsPosition K φ h) : Canon.IsSmoothNear K (h ∘ φ) :=
  hp.isMesh.isSmoothNear hp.isSphereSystem.contMDiff

/-- The function read on the complex is continuous on its space. -/
theorem continuousOn (hp : IsPosition K φ h) : ContinuousOn (h ∘ φ) K.space :=
  hp.isSmoothNear.continuousOn

/-- The map of the mesh is continuous on the space of the complex. -/
theorem continuousOn_map (hp : IsPosition K φ h) : ContinuousOn φ K.space :=
  hp.isMesh.isSmoothComplex.continuousOn

/-- No vertex is a zero. -/
theorem apply_vertex_ne_zero (hp : IsPosition K φ h) {v : E} (hv : {v} ∈ K.faces) :
    h (φ v) ≠ 0 :=
  hp.isTransverseTo.apply_vertex_ne_zero hv

/-- A preconnected part of the space on which the function is nonnegative is in one piece. -/
theorem image_subset_piece (hp : IsPosition K φ h) {S : Set E} (hS : IsPreconnected S)
    (hSK : S ⊆ K.space) (hpos : ∀ x ∈ S, 0 ≤ h (φ x)) (ha : a ∈ S) :
    φ '' S ⊆ piece h (φ a) :=
  (hS.image φ (hp.continuousOn_map.mono hSK)).subset_connectedComponentIn
    (mem_image_of_mem φ ha) (image_subset_iff.2 hpos)

/-- Finitely many crossings. -/
theorem finite_crossings [FiniteDimensional ℝ E] (hp : IsPosition K φ h) :
    {a | IsCrossing K (h ∘ φ) a}.Finite := by
  classical
  refine ((hp.isMesh.finite.sep fun t => t.card = 2).biUnion
    (t := fun t => {x | (h ∘ φ) x = 0} ∩ convexHull ℝ (t : Set E)) fun t ht =>
      hp.isTransverseTo.finite_edge hp.isSmoothNear ht.1 ht.2).subset ?_
  rintro a ⟨ha, t, ht, h2, hat⟩
  exact mem_iUnion₂.2 ⟨t, ⟨ht, h2⟩, ha, hat⟩

end IsPosition

variable [DecidableEq E]

/-- A gap lies in the piece at its end. -/
theorem IsGap.image_segment_subset (hp : IsPosition K φ h) (hg : IsGap K (h ∘ φ) a b) :
    φ '' segment ℝ a b ⊆ piece h (φ a) :=
  hp.image_subset_piece (convex_segment a b).isPreconnected hg.segment_subset.1
    hg.segment_subset.2 (left_mem_segment ℝ a b)

/-- The two ends of a gap are in one piece. -/
theorem IsGap.piece_eq (hp : IsPosition K φ h) (hg : IsGap K (h ∘ φ) a b) :
    piece h (φ b) = piece h (φ a) :=
  (connectedComponentIn_eq
    (hg.image_segment_subset hp (mem_image_of_mem φ (right_mem_segment ℝ a b)))).symm

/-- From a crossing a gap runs on the positive side, or a segment to a vertex on which the
function is nonnegative. -/
theorem exists_gap_or_nonneg (hf : IsTransverseTo K f)
    (hd : Canon.IsSmoothNear K f) (ha : IsCrossing K f a) :
    (∃ b, IsGap K f a b) ∨
      ∃ v, {v} ∈ K.faces ∧ segment ℝ a v ⊆ K.space ∧ ∀ x ∈ segment ℝ a v, 0 ≤ f x := by
  classical
  obtain ⟨p, q, hne, hpq, hapq⟩ := ha.exists_segment
  rw [segment_eq_image_lineMap] at hapq
  obtain ⟨r, hr, rfl⟩ := hapq
  set g : ℝ → ℝ := fun t => f (AffineMap.lineMap p q t)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ K.space := fun t ht =>
    K.convexHull_subset_space hpq (by
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ht)
  have hgc : ContinuousOn g (Icc 0 1) :=
    hd.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hmem
  have hder : deriv g r ≠ 0 :=
    hf.deriv_lineMap_ne_zero hd hpq hr ha.1
  have hgd : HasDerivAt g (deriv g r) r := (differentiableAt_of_deriv_ne_zero hder).hasDerivAt
  have hpv : ({p} : Finset E) ∈ K.faces := left_mem_faces hpq
  have hqv : ({q} : Finset E) ∈ K.faces := left_mem_faces (Finset.pair_comm p q ▸ hpq)
  -- the end on the positive side
  obtain ⟨t, ht, htv, ε, hε, hnear⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
      {AffineMap.lineMap p q t} ∈ K.faces ∧ ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε,
        0 < g (r + s * (t - r)) := by
    have hr0 : r ≠ 0 := fun e => hf.apply_vertex_ne_zero hpv (by simpa [e] using ha.1)
    have hr1 : r ≠ 1 := fun e => hf.apply_vertex_ne_zero hqv (by simpa [e] using ha.1)
    have hg0 : g r = 0 := ha.1
    obtain ⟨t, ht, htv, hpos⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
        {AffineMap.lineMap p q t} ∈ K.faces ∧ 0 < deriv g r * (t - r) := by
      rcases hder.lt_or_gt with hneg | hpos
      · exact ⟨0, .inl rfl, by simpa using hpv,
          mul_pos_of_neg_of_neg hneg (by linarith [hr.1.lt_of_ne' hr0])⟩
      · exact ⟨1, .inr rfl, by simpa using hqv, mul_pos hpos (by linarith [hr.2.lt_of_ne hr1])⟩
    have hd' : HasDerivAt (fun s : ℝ => g (r + s * (t - r))) (deriv g r * (t - r)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => r + s * (t - r)) (t - r) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t - r)).const_add r
      exact HasDerivAt.comp (0 : ℝ) (by rw [zero_mul, add_zero]; exact hgd) h1
    have hev := (hd'.tendsto_slope.mono_left
      (nhdsWithin_mono _ (fun s hs => ne_of_gt (mem_Ioi.1 hs)))).eventually_const_lt hpos
    obtain ⟨ε, hε, hεs⟩ := (Metric.mem_nhdsWithin_iff.1 hev)
    refine ⟨t, ht, htv, ε, hε, fun s hs => ?_⟩
    have := hεs ⟨by simpa [abs_of_pos hs.1] using hs.2, hs.1⟩
    simp only [mem_ofPred_eq, slope_def_field, zero_mul, add_zero, hg0, sub_zero] at this
    exact (div_pos_iff_of_pos_right hs.1).1 this
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, r + s * (t - r) ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rcases ht with rfl | rfl <;> constructor <;> nlinarith [hs.1, hs.2, hr.1, hr.2]
  have hts : ContinuousOn (fun s : ℝ => g (r + s * (t - r))) (Icc 0 1) :=
    hgc.comp (by fun_prop) hline
  by_cases hzero : ∃ s ∈ Ioc (0 : ℝ) 1, g (r + s * (t - r)) = 0
  · -- the first zero ends a gap
    set S := {s ∈ Icc (0 : ℝ) 1 | g (r + s * (t - r)) = 0 ∧ ε / 2 ≤ s}
    have hSne : S.Nonempty := by
      obtain ⟨s, hs, hs0⟩ := hzero
      refine ⟨s, Ioc_subset_Icc_self hs, hs0, le_of_not_gt fun hlt => ?_⟩
      exact (hnear s ⟨hs.1, by linarith⟩).ne' hs0
    have hScl : IsClosed S := by
      have := (hts.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton (t := {0})).inter
        (isClosed_Ici (a := ε / 2))
      convert this using 1
      ext s
      simp [S]
      tauto
    have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set m := sInf S
    have hm : m ∈ S := hScl.csInf_mem hSne hSbdd
    have hm0 : 0 < m := by linarith [hm.2.2]
    have hbefore : ∀ s ∈ Ioo 0 m, 0 < g (r + s * (t - r)) := by
      intro s hs
      by_contra hle
      push Not at hle
      set s₀ := min (ε / 2) (s / 2)
      have hs₀ : s₀ ∈ Ioo 0 ε :=
        ⟨lt_min (half_pos hε) (half_pos hs.1), (min_le_left _ _).trans_lt (half_lt_self hε)⟩
      have hs₀s : s₀ ≤ s := (min_le_right _ _).trans (half_le_self hs.1.le)
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hs₀s
        (hts.mono (Icc_subset_Icc hs₀.1.le (hs.2.le.trans hm.1.2))) ⟨hle, (hnear s₀ hs₀).le⟩
      have hzε : ε / 2 ≤ z := le_of_not_gt fun hlt =>
        (hnear z ⟨hs₀.1.trans_le hz.1, by linarith⟩).ne' hz0
      exact (hz.2.trans_lt hs.2).not_ge
        (csInf_le hSbdd ⟨⟨(hs₀.1.trans_le hz.1).le, (hz.2.trans hs.2.le).trans hm.1.2⟩, hz0, hzε⟩)
    refine .inl ⟨AffineMap.lineMap p q (r + m * (t - r)), ⟨p, q, hne, hpq,
      segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hr,
      segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ (hline m hm.1)⟩, fun e => ?_, ha.1,
      hm.2.1, fun x hx => ?_⟩
    · have : r = r + m * (t - r) := AffineMap.lineMap_injective ℝ hne e
      have hrt : r ≠ t := fun e' => by
        subst e'
        exact hf.apply_vertex_ne_zero htv ha.1
      exact mul_ne_zero hm0.ne' (sub_ne_zero.2 hrt.symm) (by linarith)
    · rw [openSegment_eq_image_lineMap] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      convert hbefore (v * m) ⟨mul_pos hv.1 hm0, by nlinarith [hv.2]⟩ using 1
      simp only [g, AffineMap.lineMap_apply_module]
      congr 1
      module
  · -- no zero: the function is nonnegative up to the vertex
    push Not at hzero
    have hseg : segment ℝ (AffineMap.lineMap p q r) (AffineMap.lineMap p q t) =
        (fun s : ℝ => AffineMap.lineMap p q (r + s * (t - r))) '' Icc 0 1 := by
      rw [← image_segment, segment_eq_image', image_image]
      rfl
    refine .inr ⟨_, htv, hseg ▸ image_subset_iff.2 fun s hs => hmem _ (hline s hs), fun x hx => ?_⟩
    rw [hseg] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    by_contra hlt
    push Not at hlt
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp only [zero_mul, add_zero] at hlt
      exact hlt.ne ha.1
    set s₀ := min (ε / 2) s
    have hs₀ : s₀ ∈ Ioo 0 ε :=
      ⟨lt_min (half_pos hε) hs0, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (min_le_right (ε / 2) s)
      (hts.mono (Icc_subset_Icc hs₀.1.le hs.2)) ⟨hlt.le, (hnear s₀ hs₀).le⟩
    exact hzero z ⟨hs₀.1.trans_le hz.1, hz.2.trans hs.2⟩ hz0

/-- At most one gap ends at a point. -/
theorem IsGap.eq_of_left {b' : E} (hf : IsTransverseTo K f)
    (hd : Canon.IsSmoothNear K f) (hg : IsGap K f a b) (hg' : IsGap K f a b') : b = b' := by
  obtain ⟨⟨p, q, hne, hpq, ha, hb⟩, hab, ha0, hb0, hpos⟩ := hg
  obtain ⟨⟨p', q', hne', hpq', ha', hb'⟩, hab', -, hb0', hpos'⟩ := hg'
  have hseg : segment ℝ p' q' = segment ℝ p q := by
    rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair,
      hf.pair_eq hpq hne hpq' hne' ha ha' ha0]
  rw [hseg] at hb'
  rw [segment_eq_image_lineMap] at ha hb hb'
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨u, hu, rfl⟩ := hb
  obtain ⟨u', hu', rfl⟩ := hb'
  set g : ℝ → ℝ := fun t => f (AffineMap.lineMap p q t)
  have hru : r ≠ u := fun e => hab (by rw [e])
  have hru' : r ≠ u' := fun e => hab' (by rw [e])
  have hbetween : ∀ {v : ℝ}, (∀ x ∈ openSegment ℝ (AffineMap.lineMap p q r)
      (AffineMap.lineMap p q v), 0 < f x) → ∀ w, (r < w ∧ w < v ∨ v < w ∧ w < r) → 0 < g w :=
    fun {v} hv w hw => hv _ (by
      rcases hw with hw | hw
      · rw [openSegment_lineMap p q (hw.1.trans hw.2)]
        exact mem_image_of_mem _ hw
      · rw [openSegment_symm, openSegment_lineMap p q (hw.1.trans hw.2)]
        exact mem_image_of_mem _ hw)
  -- two sides of a crossing cannot both be positive
  have htwo : ∀ {x y : ℝ}, x < r → r < y → (∀ w, x < w → w < r → 0 < g w) →
      ¬ ∀ w, r < w → w < y → 0 < g w := by
    refine fun {x y} hx hy hl hrt => hf.deriv_lineMap_ne_zero hd hpq hr
      ha0 (IsLocalMin.deriv_eq_zero ?_)
    filter_upwards [Ioo_mem_nhds hx hy] with w hw
    show g r ≤ g w
    rw [show g r = 0 from ha0]
    rcases lt_trichotomy w r with h3 | rfl | h3
    exacts [(hl w hw.1 h3).le, ha0.ge, (hrt w h3 hw.2).le]
  congr 1
  by_contra huu
  rcases hru.lt_or_gt with h1 | h1 <;> rcases hru'.lt_or_gt with h2 | h2
  · rcases Ne.lt_or_gt huu with h3 | h3
    · exact (hbetween hpos' u (.inl ⟨h1, h3⟩)).ne' hb0
    · exact (hbetween hpos u' (.inl ⟨h2, h3⟩)).ne' hb0'
  · exact htwo h2 h1 (fun w h4 h5 => hbetween hpos' w (.inr ⟨h4, h5⟩))
      fun w h4 h5 => hbetween hpos w (.inl ⟨h4, h5⟩)
  · exact htwo h1 h2 (fun w h4 h5 => hbetween hpos w (.inr ⟨h4, h5⟩))
      fun w h4 h5 => hbetween hpos' w (.inl ⟨h4, h5⟩)
  · rcases Ne.lt_or_gt huu with h3 | h3
    · exact (hbetween hpos u' (.inr ⟨h3, h2⟩)).ne' hb0'
    · exact (hbetween hpos' u (.inr ⟨h3, h1⟩)).ne' hb0

namespace IsPosition

/-- From a crossing a gap runs on the positive side, or a segment to a vertex in the same piece. -/
theorem exists_gap_or_vertex (hp : IsPosition K φ h)
    (ha : IsCrossing K (h ∘ φ) a) :
    (∃ b, IsGap K (h ∘ φ) a b) ∨ ∃ v, {v} ∈ K.faces ∧ φ v ∈ piece h (φ a) :=
  (exists_gap_or_nonneg hp.isTransverseTo hp.isSmoothNear ha).imp_right
    fun ⟨v, hv, hsub, hnn⟩ => ⟨v, hv, hp.image_subset_piece (convex_segment a v).isPreconnected
      hsub hnn (left_mem_segment ℝ a v) (mem_image_of_mem φ (right_mem_segment ℝ a v))⟩

/-- At most one gap ends at a point. -/
theorem gap_unique (hp : IsPosition K φ h) {b' : E}
    (hg : IsGap K (h ∘ φ) a b) (hg' : IsGap K (h ∘ φ) a b') : b = b' :=
  hg.eq_of_left hp.isTransverseTo hp.isSmoothNear hg'

/-- In a piece without vertices each crossing is an end of exactly one gap. -/
theorem existsUnique_gap (hp : IsPosition K φ h)
    (ha : IsCrossing K (h ∘ φ) a) (hv : ∀ v, {v} ∈ K.faces → φ v ∉ piece h (φ a)) :
    ∃! b, IsGap K (h ∘ φ) a b := by
  obtain ⟨b, hb⟩ := (hp.exists_gap_or_vertex ha).resolve_right fun ⟨v, h1, h2⟩ => hv v h1 h2
  exact ⟨b, hb, fun b' hb' => hp.gap_unique hb' hb⟩

end IsPosition

end KneserMilnor
