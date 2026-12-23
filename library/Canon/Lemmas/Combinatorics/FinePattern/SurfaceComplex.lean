/-
Complexes whose realisation is a surface with boundary.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedRegion
import Canon.Lemmas.Combinatorics.FinePattern.RimCycles
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.PuncturedNeighbourhood
import Canon.TopManifold.Basic
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Triangulated surfaces with boundary

If the realisation of a finite complex is a surface with boundary, then by invariance of domain
its simplices have at most three vertices and lie in triangles, an edge lies in one or two
triangles, in one exactly when its middle is a boundary point, and the link of a vertex is
connected because a small disc or half disc stays connected without its centre.  So the edges in
one triangle form circles, and they are the edges of any complex of edges that covers the
boundary.

## Main results

* `FinePattern.card_le_three_of_surface`, `FinePattern.exists_triangle_superset`.
* `FinePattern.ncard_trianglesAt_of_surface`: one or two triangles on an edge.
* `FinePattern.linkGraph_preconnected_of_surface`: connected links.
* `FinePattern.rimGraph_adj_iff_of_boundary_eq`: the rim is the boundary.
-/

open Set Filter Topology TopManifold
open AbstractSimplicialComplex (closedFace)

namespace FinePattern

/-- The plane. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Charts

variable {X : Type*} [TopologicalSpace X] (hX : IsTopologicalManifold 2 X)

include hX

/-- A point that is not on the boundary of a surface has a chart into the plane. -/
private theorem exists_chart_of_notMem {x : X} (hx : x ∉ boundary 2 X) :
    ∃ Ψ : OpenPartialHomeomorph X Plane, x ∈ Ψ.source := by
  rcases hX.2.2 x with h | ⟨_, Φ, h, h0⟩
  · exact h
  · exact absurd ⟨Φ, h, h0⟩ hx

/-- Near each point of a surface there is a continuous injection into the plane; at a boundary
point it goes into the half plane and the point to its edge. -/
private theorem exists_planeMap (x : X) : ∃ (O : Set X) (f : X → Plane), IsOpen O ∧ x ∈ O ∧
    ContinuousOn f O ∧ InjOn f O ∧
      (x ∈ boundary 2 X → (∀ z ∈ O, 0 ≤ f z 0) ∧ f x 0 = 0) := by
  by_cases hx : x ∈ boundary 2 X
  · obtain ⟨Φ, h, h0⟩ := hx
    exact ⟨Φ.source, fun z => (Φ z).1, Φ.open_source, h,
      continuous_subtype_val.comp_continuousOn Φ.continuousOn,
      fun a ha b hb e => Φ.injOn ha hb (Subtype.ext e), fun _ => ⟨fun z _ => (Φ z).2, h0⟩⟩
  · obtain ⟨Ψ, h⟩ := exists_chart_of_notMem hX hx
    exact ⟨Ψ.source, Ψ, Ψ.open_source, h, Ψ.continuousOn, Ψ.injOn, fun h' => absurd h' hx⟩

/-- Every nonempty open set of a surface contains a continuous injective image of an open set of
the plane. -/
private theorem exists_planeParam {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ (W : Set Plane) (g : Plane → X), IsOpen W ∧ W.Nonempty ∧ ContinuousOn g W ∧ InjOn g W ∧
      MapsTo g W U := by
  by_cases hb : x ∈ boundary 2 X
  · obtain ⟨Φ, h, h0⟩ := hb
    obtain ⟨W₀, hW₀, hWT⟩ := isOpen_induced_iff.1
      (Φ.isOpen_image_of_subset_source (Φ.open_source.inter hU) inter_subset_left)
    have hxW : (Φ x).1 ∈ W₀ := hWT.superset (mem_image_of_mem Φ ⟨h, hx⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW₀ _ hxW
    classical
    let g : Plane → X := fun v => if hv : 0 ≤ v 0 then Φ.symm ⟨v, hv⟩ else x
    have hg : ∀ v ∈ W₀ ∩ {v : Plane | 0 < v 0}, ∃ hv : 0 ≤ v 0,
        (⟨v, hv⟩ : EuclideanHalfSpace 2) ∈ Φ.target ∧ g v = Φ.symm ⟨v, hv⟩ ∧ g v ∈ U := by
      rintro v ⟨hv, hv0⟩
      have hv0' : 0 ≤ v 0 := le_of_lt hv0
      obtain ⟨z, hz, hzv⟩ := hWT.subset (show (⟨v, hv0'⟩ : EuclideanHalfSpace 2).1 ∈ W₀ from hv)
      refine ⟨hv0', hzv ▸ Φ.map_source hz.1, dif_pos hv0', ?_⟩
      rw [show g v = Φ.symm ⟨v, hv0'⟩ from dif_pos hv0', ← hzv, Φ.left_inv hz.1]
      exact hz.2
    refine ⟨W₀ ∩ {v : Plane | 0 < v 0}, g, hW₀.inter (isOpen_lt continuous_const (by fun_prop)),
      ⟨(Φ x).1 + EuclideanSpace.single 0 (ε / 2), hball ?_, ?_⟩, ?_, ?_,
      fun v hv => (hg v hv).2.2.2⟩
    · simp [abs_of_pos hε]
      linarith
    · simp [h0, hε]
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun v : ↥(W₀ ∩ {v : Plane | 0 < v 0}) =>
          Φ.symm ⟨v.1, le_of_lt (show 0 < v.1 0 from v.2.2)⟩ :=
        Φ.continuousOn_symm.comp_continuous (continuous_subtype_val.subtype_mk _) fun v =>
          (hg v.1 v.2).2.1
      exact h1.congr fun v => (hg v.1 v.2).2.2.1.symm
    · intro a ha b hb' e
      obtain ⟨_, ta, ea, -⟩ := hg a ha
      obtain ⟨_, tb, eb, -⟩ := hg b hb'
      rw [ea, eb] at e
      exact congrArg Subtype.val (Φ.symm.injOn ta tb e)
  · obtain ⟨Ψ, h⟩ := exists_chart_of_notMem hX hb
    refine ⟨Ψ '' (Ψ.source ∩ U), Ψ.symm,
      Ψ.isOpen_image_of_subset_source (Ψ.open_source.inter hU) inter_subset_left,
      ⟨_, mem_image_of_mem Ψ ⟨h, hx⟩⟩, Ψ.continuousOn_symm.mono ?_, Ψ.symm.injOn.mono ?_, ?_⟩
    all_goals rintro _ ⟨z, hz, rfl⟩
    · exact Ψ.map_source hz.1
    · exact Ψ.map_source hz.1
    · rw [Ψ.left_inv hz.1]
      exact hz.2

/-- A point of a surface has small neighbourhoods that stay connected without it. -/
private theorem exists_nhds_punctured {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ B ⊆ U, B ∈ 𝓝 x ∧ IsPreconnected (B \ {x}) := by
  by_cases hx : x ∈ boundary 2 X
  · exact exists_nhds_isPreconnected_diff_singleton hx hU
  obtain ⟨Ψ, h⟩ := exists_chart_of_notMem hX hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ψ.open_target.mem_nhds (Ψ.map_source h))
    ((Ψ.continuousAt_symm (Ψ.map_source h)).preimage_mem_nhds (by rwa [Ψ.left_inv h])))
  refine ⟨Ψ.symm '' Metric.ball (Ψ x) ε, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hball hv).2
  · exact (Ψ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun v hv => (hball hv).1).mem_nhds
      ⟨Ψ x, Metric.mem_ball_self hε, Ψ.left_inv h⟩
  · have himg : Ψ.symm '' Metric.ball (Ψ x) ε \ {x} =
        Ψ.symm '' (Metric.ball (Ψ x) ε \ {Ψ x}) := by
      ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hne⟩
        exact ⟨v, ⟨hv, fun e => hne (by
          rw [mem_singleton_iff] at e ⊢; rw [e, Ψ.left_inv h])⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hne⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, fun e => hne (by
          rw [mem_singleton_iff] at e ⊢; rw [← e, Ψ.right_inv (hball hv).1])⟩
    rw [himg]
    refine IsPreconnected.image ?_ _ (Ψ.continuousOn_symm.mono fun v hv => (hball hv.1).1)
    set χ := OpenPartialHomeomorph.univBall (Ψ x) ε
    have hsrc : χ.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have htgt : χ.target = Metric.ball (Ψ x) ε := OpenPartialHomeomorph.univBall_target _ hε
    have h0 : χ 0 = Ψ x := OpenPartialHomeomorph.univBall_apply_zero _ _
    have e : χ '' {0}ᶜ = Metric.ball (Ψ x) ε \ {Ψ x} := by
      rw [← htgt, ← χ.image_source_eq_target, hsrc, ← h0, ← image_singleton (f := χ),
        ← image_sdiff (injOn_univ.1 (hsrc ▸ χ.injOn)), compl_eq_univ_sdiff]
    rw [← e]
    refine (isPathConnected_compl_singleton_of_one_lt_rank ?_ 0).isConnected.isPreconnected.image _
      (χ.continuousOn.mono (hsrc ▸ subset_univ _))
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num

end Charts

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι)
  (hK : IsTopologicalManifold 2 K.stdRealization)

omit [DecidableEq ι] in
/-- A point lies in a face on all vertices where it is positive. -/
private theorem exists_face_support (y : K.stdRealization) :
    ∃ s ∈ K.faces, (y : ι → ℝ) ∈ closedFace s ∧ ∀ i, (y : ι → ℝ) i ≠ 0 → i ∈ s := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp y.2
  exact ⟨s, hs, hys, fun i hi =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hi⟩

omit [DecidableEq ι] in
/-- The coordinates of a point add up to one. -/
private theorem sum_coe (y : K.stdRealization) : ∑ i, (y : ι → ℝ) i = 1 :=
  (K.realization_subset_stdSimplex y.2).2

omit [DecidableEq ι] in
/-- The coordinates of a point are not negative. -/
private theorem coe_nonneg (y : K.stdRealization) (i : ι) : 0 ≤ (y : ι → ℝ) i :=
  (K.realization_subset_stdSimplex y.2).1 i

/-- The middle of a simplex. -/
noncomputable def middle {s : Finset ι} (hs : s ∈ K.faces) : K.stdRealization :=
  ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0,
    AbstractSimplicialComplex.closedFace_subset_realization _ hs ⟨⟨fun i => by positivity, by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀]
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (K.isRelLowerSet_faces hs).1)⟩,
      fun i hi => if_neg hi⟩⟩

/-- The middle is positive on the simplex. -/
private theorem middle_pos {s : Finset ι} (hs : s ∈ K.faces) {i : ι} (hi : i ∈ s) :
    0 < (middle K hs : ι → ℝ) i := by
  show 0 < if i ∈ s then (s.card : ℝ)⁻¹ else 0
  rw [if_pos hi]
  exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩))

include hK

/-- **A simplex of a triangulated surface has at most three vertices.** -/
theorem card_le_three_of_surface {s : Finset ι} (hs : s ∈ K.faces) : s.card ≤ 3 := by
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
  set t := s.erase a
  let P : (t → ℝ) → ι → ℝ := fun q i =>
    if h : i ∈ t then q ⟨i, h⟩ else if i = a then 1 - ∑ j, q j else 0
  have hPc : Continuous P := continuous_pi fun i => by
    by_cases h : i ∈ t
    · simp only [P, dif_pos h]; fun_prop
    · simp only [P, dif_neg h]; split_ifs <;> fun_prop
  set Ω : Set (t → ℝ) := {q | (∀ j, 0 < q j) ∧ ∑ j, q j < 1}
  have hΩ : IsOpen Ω := by
    have : IsOpen {q : t → ℝ | ∀ j, 0 < q j} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    exact this.inter (isOpen_lt (f := fun q : t → ℝ => ∑ j, q j) (g := fun _ => (1 : ℝ))
      (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have hP : ∀ q ∈ Ω, P q ∈ closedFace s := fun q hq => by
    have hout : ∀ i, i ∉ s → P q i = 0 := fun i hi => by
      rw [show P q i = _ from dif_neg fun h => hi (Finset.mem_of_mem_erase h),
        if_neg fun e : i = a => hi (e ▸ ha)]
    refine ⟨⟨fun i => ?_, ?_⟩, hout⟩
    · by_cases h : i ∈ t
      · simp only [P, dif_pos h]; exact (hq.1 _).le
      · simp only [P, dif_neg h]; split_ifs <;> linarith [hq.2]
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hout i hi,
        ← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a s),
        ← Finset.sum_coe_sort t]
      have e1 : P q a = 1 - ∑ j, q j := by
        simp [P, t]
      have e2 : ∀ j : t, P q j = q j := fun j => dif_pos j.2
      simp only [e1, e2, sub_add_cancel]
  classical
  let G : (t → ℝ) → K.stdRealization := fun q => if hq : q ∈ Ω then
    ⟨P q, AbstractSimplicialComplex.closedFace_subset_realization _ hs (hP q hq)⟩ else middle K hs
  have hG : ∀ q ∈ Ω, (G q : ι → ℝ) = P q := fun q hq => by simp [G, hq]
  have hGc : ContinuousOn G Ω :=
    IsInducing.subtypeVal.continuousOn_iff.mpr (hPc.continuousOn.congr hG)
  let q₀ : t → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hq₀ : q₀ ∈ Ω := by
    refine ⟨fun j => inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, ha⟩)), ?_⟩
    simp only [q₀, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_lt_one (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, ha⟩))]
    exact_mod_cast Finset.card_erase_lt_of_mem ha
  obtain ⟨O, f, hO, hmem, hfc, hfi, -⟩ := exists_planeMap hK (G q₀)
  have hV := hGc.isOpen_inter_preimage hΩ hO
  have hle := Brouwer.finrank_le_of_continuousOn_injOn hV ⟨q₀, hq₀, hmem⟩
    (hfc.comp (hGc.mono inter_subset_left) fun q hq => hq.2) fun q hq q' hq' e => by
      have e' := congrArg Subtype.val (hfi hq.2 hq'.2 e)
      rw [hG q hq.1, hG q' hq'.1] at e'
      funext j
      simpa [P, j.2] using congrFun e' j
  rw [Module.finrank_pi, finrank_euclideanSpace_fin, Fintype.card_coe,
    Finset.card_erase_of_mem ha] at hle
  omega

/-- **Every simplex of a triangulated surface lies in a triangle.** -/
theorem exists_triangle_superset {r : Finset ι} (hr : r ∈ K.faces) :
    ∃ s ∈ K.faces, r ⊆ s ∧ s.card = 3 := by
  classical
  obtain ⟨s, hs, hmax⟩ := (Finset.univ.filter fun s => s ∈ K.faces ∧ r ⊆ s).exists_max_image
    Finset.card ⟨r, by simp [hr]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmax
  refine ⟨s, hs.1, hs.2, le_antisymm (card_le_three_of_surface K hK hs.1) ?_⟩
  by_contra hlt
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs.1).1
  set U : Set K.stdRealization := {y | ∀ i ∈ s, 0 < (y : ι → ℝ) i}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hsupp : ∀ y ∈ U, ∀ i, i ∉ s → (y : ι → ℝ) i = 0 := fun y hy i hi => by
    by_contra hne
    obtain ⟨u, hu, -, huy⟩ := exists_face_support K y
    have hsu : s ⊆ u := fun j hj => huy j (hy j hj).ne'
    exact hi ((Finset.eq_of_subset_of_card_le hsu (hmax u ⟨hu, hs.2.trans hsu⟩)) ▸ huy i hne)
  obtain ⟨W, g, hW, hne, hgc, hgi, hgU⟩ :=
    exists_planeParam hK hU (x := middle K hs.1) fun i hi => middle_pos K hs.1 hi
  have hle := Brouwer.finrank_le_of_continuousOn_injOn hW hne
    (f := fun v (j : s.erase a) => (g v : ι → ℝ) j.1)
    ((continuous_pi fun j : s.erase a => (continuous_apply j.1).comp
      continuous_subtype_val).comp_continuousOn hgc) fun v hv v' hv' e => by
      refine hgi hv hv' (Subtype.ext (funext fun i => ?_))
      have hother : ∀ j, j ≠ a → (g v : ι → ℝ) j = (g v' : ι → ℝ) j := fun j hj => by
        by_cases h : j ∈ s
        · exact congrFun e ⟨j, Finset.mem_erase.2 ⟨hj, h⟩⟩
        · rw [hsupp _ (hgU hv) j h, hsupp _ (hgU hv') j h]
      by_cases hi : i = a
      · subst hi
        have h1 := sum_coe K (g v)
        have h2 := sum_coe K (g v')
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
        rw [Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)] at h1
        linarith
      · exact hother i hi
  rw [Module.finrank_pi, finrank_euclideanSpace_fin, Fintype.card_coe,
    Finset.card_erase_of_mem ha] at hle
  omega

omit hK [Fintype ι] in
/-- The third vertices of the triangles on an edge. -/
private theorem mem_trianglesAt {a c d : ι} (hne : a ≠ c) :
    d ∈ trianglesAt (smallFaces K) a c ↔
      d ≠ a ∧ d ≠ c ∧ ({a, c, d} : Finset ι) ∈ K.faces := by
  refine and_congr_right fun hda => and_congr_right fun hdc => ⟨And.left, fun h => ⟨h, .inr ?_⟩⟩
  exact Finset.card_eq_three.2 ⟨a, c, d, hne, hda.symm, hdc.symm, rfl⟩

/-- Near the middle of an edge a point lies on the edge or on one of its triangles. -/
private theorem apply_eq_zero_near {a c : ι} (hne : a ≠ c) {y : K.stdRealization}
    (ha : 0 < (y : ι → ℝ) a) (hc : 0 < (y : ι → ℝ) c) :
    (∀ i, i ≠ a → i ≠ c → (y : ι → ℝ) i = 0) ∨
      ∃ u ∈ trianglesAt (smallFaces K) a c,
        ∀ i, i ≠ a → i ≠ c → i ≠ u → (y : ι → ℝ) i = 0 := by
  obtain ⟨s, hs, -, hys⟩ := exists_face_support K y
  have has := hys a ha.ne'
  have hcs := hys c hc.ne'
  by_cases h : ∃ u ∈ s, u ≠ a ∧ u ≠ c
  · obtain ⟨u, hus, hua, huc⟩ := h
    have hsub : ({a, c, u} : Finset ι) ⊆ s := by
      simp [Finset.insert_subset_iff, hus, has, hcs]
    have heq : ({a, c, u} : Finset ι) = s :=
      Finset.eq_of_subset_of_card_le hsub ((card_le_three_of_surface K hK hs).trans
        (le_of_eq (Finset.card_eq_three.mpr ⟨a, c, u, hne, hua.symm, huc.symm, rfl⟩).symm))
    refine .inr ⟨u, (mem_trianglesAt K hne).2 ⟨hua, huc, heq ▸ hs⟩, fun i hia hic hiu => ?_⟩
    by_contra hi
    have := hys i hi
    rw [← heq] at this
    simp [hia, hic, hiu] at this
  · push Not at h
    refine .inl fun i hia hic => ?_
    by_contra hi
    exact hic (h i (hys i hi) hia)

/-- Two triangles on an edge are all of them, and its middle is inside the surface. -/
private theorem two_triangles {a c u u' : ι} (hne : a ≠ c) (he : ({a, c} : Finset ι) ∈ K.faces)
    (hu : u ∈ trianglesAt (smallFaces K) a c) (hu' : u' ∈ trianglesAt (smallFaces K) a c)
    (huu : u ≠ u') :
    middle K he ∉ boundary 2 K.stdRealization ∧
      ∀ d ∈ trianglesAt (smallFaces K) a c, d = u ∨ d = u' := by
  rw [mem_trianglesAt K hne] at hu hu'
  set m := middle K he with hm
  have hma : (m : ι → ℝ) a = 1 / 2 := by simp [hm, middle, Finset.card_pair hne]
  have hmc : (m : ι → ℝ) c = 1 / 2 := by simp [hm, middle, Finset.card_pair hne]
  have hm0 : ∀ i, i ≠ a → i ≠ c → (m : ι → ℝ) i = 0 := fun i h1 h2 => by
    simp [hm, middle, h1, h2]
  let G : Plane → ι → ℝ := fun q =>
    (1 / 2 + q 0 - |q 1| / 2) • Pi.single a 1 + (1 / 2 - q 0 - |q 1| / 2) • Pi.single c 1 +
      max (q 1) 0 • Pi.single u 1 + max (-q 1) 0 • Pi.single u' 1
  set Q : Set Plane := {q | |q 0| < 1 / 4 ∧ |q 1| < 1 / 4}
  have hQo : IsOpen Q :=
    (isOpen_lt (f := fun q : Plane => |q 0|) (g := fun _ => (1 / 4 : ℝ)) (by fun_prop)
      continuous_const).inter
    (isOpen_lt (f := fun q : Plane => |q 1|) (g := fun _ => (1 / 4 : ℝ)) (by fun_prop)
      continuous_const)
  have hGc : Continuous G := by fun_prop
  have hGmem : ∀ q ∈ Q, G q ∈ K.stdRealization := by
    intro q hq
    obtain ⟨h0, h1⟩ := hq
    rw [abs_lt] at h0
    obtain ⟨w, hw, hGw⟩ : ∃ w, (w ≠ a ∧ w ≠ c ∧ ({a, c, w} : Finset ι) ∈ K.faces) ∧
        G q = (1 / 2 + q 0 - |q 1| / 2) • Pi.single a 1 +
          (1 / 2 - q 0 - |q 1| / 2) • Pi.single c 1 + |q 1| • Pi.single w 1 := by
      rcases le_total 0 (q 1) with h | h
      · exact ⟨u, hu,
          by simp [G, max_eq_left h, abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]⟩
      · exact ⟨u', hu',
          by simp [G, max_eq_right h, abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]⟩
    refine AbstractSimplicialComplex.closedFace_subset_realization _ hw.2.2
      ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · rw [hGw]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      have := abs_nonneg (q 1)
      split_ifs <;> linarith
    · rw [hGw]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hGw]
      simp [hi.1, hi.2.1, hi.2.2]
  classical
  let G' : Plane → K.stdRealization := fun q => if hq : q ∈ Q then ⟨G q, hGmem q hq⟩ else m
  have hG' : ∀ q ∈ Q, (G' q : ι → ℝ) = G q := fun q hq => by simp [G', hq]
  have hG'c : ContinuousOn G' Q :=
    IsInducing.subtypeVal.continuousOn_iff.mpr (hGc.continuousOn.congr hG')
  have h00 : (0 : Plane) ∈ Q := by simp [Q]
  have hG'0 : G' 0 = m := by
    refine Subtype.ext ((hG' _ h00).trans (funext fun i => ?_))
    rcases eq_or_ne i a with rfl | hia
    · simp [G, hma, hne]
    rcases eq_or_ne i c with rfl | hic
    · simp [G, hmc, hne.symm]
    · simp [G, hm0 i hia hic, hia, hic]
  obtain ⟨O, f, hO, hmO, hfc, hfi, hfb⟩ := exists_planeMap hK m
  set V : Set Plane := Q ∩ G' ⁻¹' O
  have hVo : IsOpen V := hG'c.isOpen_inter_preimage hQo hO
  have hinj : InjOn (f ∘ G') V := by
    intro q hq q' hq' h
    have h' := congrArg Subtype.val (hfi hq.2 hq'.2 h)
    rw [hG' q hq.1, hG' q' hq'.1] at h'
    have ea := congrFun h' a
    have eu := congrFun h' u
    have eu' := congrFun h' u'
    simp [G, hne, hu.1, hu.1.symm, hu.2.1, hu'.1, hu'.1.symm, hu'.2.1, huu, huu.symm]
      at ea eu eu'
    have hd : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
      rcases le_total 0 x with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    have e1 : q 1 = q' 1 := by rw [← hd (q 1), ← hd (q' 1), eu, eu']
    rw [e1] at ea
    ext i
    fin_cases i
    · exact (by linarith : q 0 = q' 0)
    · exact e1
  have h00V : (0 : Plane) ∈ interior V := by
    rw [hVo.interior_eq]
    exact ⟨h00, by show G' 0 ∈ O; rwa [hG'0]⟩
  have hint := Brouwer.mem_interior_image_of_injOn rfl
    (hfc.comp (hG'c.mono inter_subset_left) fun _ hq => hq.2) hinj h00V
  rw [Function.comp_apply, hG'0] at hint
  refine ⟨fun hb => ?_, fun d hd => ?_⟩
  · obtain ⟨hpos, h0⟩ := hfb hb
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨q, hq, e⟩ := hball (show f m - EuclideanSpace.single 0 (ε / 2) ∈
      Metric.ball (f m) ε by simp [abs_of_pos hε]; linarith)
    have h : 0 ≤ (f (G' q)) 0 := hpos _ hq.2
    rw [show f (G' q) = _ from e] at h
    simp [h0] at h
    linarith
  · by_contra hno
    push Not at hno
    rw [mem_trianglesAt K hne] at hd
    let γ : ℝ → ι → ℝ := fun t => (1 - t) • (m : ι → ℝ) + t • Pi.single d 1
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K.stdRealization := fun t ht =>
      AbstractSimplicialComplex.closedFace_subset_realization _ hd.2.2
        ⟨⟨fun i => by
          simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          have := coe_nonneg K m i
          split_ifs <;> nlinarith [ht.1, ht.2], by
          simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true, sum_coe K m]
          ring⟩, fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [γ, hm0 i hi.1 hi.2.1, hi.2.2]⟩
    let γ' : ℝ → K.stdRealization := fun t =>
      if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hγ t ht⟩ else m
    have hγc : ContinuousWithinAt γ' (Icc 0 1) 0 :=
      (IsInducing.subtypeVal.continuousOn_iff.mpr
        ((by fun_prop : Continuous γ).continuousOn.congr fun t ht => by
          simp only [γ', dif_pos ht, Function.comp_apply])) 0 (by norm_num)
    have hγ0 : γ' 0 = m := by simp [γ', γ]
    have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, γ' t ∈ O ∧ f (γ' t) ∈ (f ∘ G') '' V := by
      refine hγc.eventually (show ∀ᶠ y in 𝓝 (γ' 0), y ∈ O ∧ f y ∈ (f ∘ G') '' V from ?_)
      rw [hγ0]
      exact Filter.Eventually.and (hO.mem_nhds hmO)
        ((hfc.continuousAt (hO.mem_nhds hmO)).eventually (mem_interior_iff_mem_nhds.mp hint))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    set t := min (δ / 2) 1
    have ht0 : 0 < t := lt_min (by linarith) one_pos
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, min_le_right _ _⟩
    obtain ⟨hsrc, q, hq, hqe⟩ := hδ' ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (by linarith), ht⟩
    have hd' := congrFun (congrArg Subtype.val (hfi hq.2 hsrc hqe)) d
    rw [hG' q hq.1] at hd'
    simp only [γ', dif_pos ht] at hd'
    simp [G, γ, hm0 d hd.1 hd.2.1, hd.1, hd.2.1, hno.1, hno.2] at hd'
    linarith

/-- If an edge lies in one triangle its middle is a boundary point. -/
private theorem middle_mem_boundary {a c u : ι} (hne : a ≠ c) (he : ({a, c} : Finset ι) ∈ K.faces)
    (hu : ∀ d, d ∈ trianglesAt (smallFaces K) a c ↔ d = u) :
    middle K he ∈ boundary 2 K.stdRealization := by
  by_contra hb
  obtain ⟨Ψ, hΨ⟩ := exists_chart_of_notMem hK hb
  obtain ⟨hua, huc, -⟩ := (mem_trianglesAt K hne).1 ((hu u).2 rfl)
  set m := middle K he with hm
  have hma : (m : ι → ℝ) a = 1 / 2 := by simp [hm, middle, Finset.card_pair hne]
  have hmc : (m : ι → ℝ) c = 1 / 2 := by simp [hm, middle, Finset.card_pair hne]
  set O : Set K.stdRealization := Ψ.source ∩ {y | 0 < (y : ι → ℝ) a ∧ 0 < (y : ι → ℝ) c}
  have hOo : IsOpen O := Ψ.open_source.inter
    ((isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply c).comp continuous_subtype_val)))
  have hmO : m ∈ O := ⟨hΨ, by rw [hma]; norm_num, by rw [hmc]; norm_num⟩
  have hV : IsOpen (Ψ '' O) := Ψ.isOpen_image_of_subset_source hOo inter_subset_left
  have hVO : ∀ z ∈ Ψ '' O, Ψ.symm z ∈ O ∧ z ∈ Ψ.target := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Ψ.left_inv hy.1]
    exact ⟨hy, Ψ.map_source hy.1⟩
  have hcar : ∀ y ∈ O, ∀ i, i ≠ a → i ≠ c → i ≠ u → (y : ι → ℝ) i = 0 := by
    intro y hy i hia hic hiu
    rcases apply_eq_zero_near K hK hne hy.2.1 hy.2.2 with h | ⟨w, hw, h⟩
    · exact h i hia hic
    · exact h i hia hic ((hu w).1 hw ▸ hiu)
  let p : Plane → ℝ × ℝ := fun z => ((Ψ.symm z : ι → ℝ) a, (Ψ.symm z : ι → ℝ) u)
  have hinj : InjOn p (Ψ '' O) := by
    intro z hz z' hz' h
    obtain ⟨ha', hu'⟩ := Prod.ext_iff.mp h
    have hother : ∀ i, i ≠ c → (Ψ.symm z : ι → ℝ) i = (Ψ.symm z' : ι → ℝ) i := fun i hic => by
      by_cases hia : i = a
      · exact hia ▸ ha'
      by_cases hiu : i = u
      · exact hiu ▸ hu'
      · rw [hcar _ (hVO z hz).1 i hia hic hiu, hcar _ (hVO z' hz').1 i hia hic hiu]
    refine Ψ.symm.injOn (hVO z hz).2 (hVO z' hz').2 (Subtype.ext (funext fun i => ?_))
    by_cases hic : i = c
    · subst hic
      have h1 := sum_coe K (Ψ.symm z)
      have h2 := sum_coe K (Ψ.symm z')
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
      rw [Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)] at h1
      linarith
    · exact hother i hic
  have hcont : ContinuousOn p (Ψ '' O) :=
    (((continuous_apply a).prodMk (continuous_apply u)).comp
      continuous_subtype_val).comp_continuousOn (Ψ.continuousOn_symm.mono fun z hz => (hVO z hz).2)
  have hint := Brouwer.mem_interior_image_of_injOn (by simp) hcont hinj
    (hV.interior_eq.symm ▸ mem_image_of_mem Ψ hmO)
  have hp : p (Ψ m) = (1 / 2, 0) := by
    simp only [p, Ψ.left_inv hΨ]
    exact Prod.ext hma (by simp [hm, middle, hua, huc])
  rw [hp] at hint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨z, -, hzp⟩ := hball (show ((1 / 2 : ℝ), -(δ / 2)) ∈ Metric.ball (1 / 2, 0) δ by
    simp [Prod.dist_eq, abs_of_pos hδ]; exact hδ)
  have := coe_nonneg K (Ψ.symm z) u
  rw [show (Ψ.symm z : ι → ℝ) u = -(δ / 2) from congrArg Prod.snd hzp] at this
  linarith

/-- **An edge of a triangulated surface lies in one or two triangles.** -/
theorem ncard_trianglesAt_of_surface {a c : ι} (hne : a ≠ c)
    (he : ({a, c} : Finset ι) ∈ smallFaces K) :
    1 ≤ (trianglesAt (smallFaces K) a c).ncard ∧ (trianglesAt (smallFaces K) a c).ncard ≤ 2 := by
  obtain ⟨s, hs, hsub, h3⟩ := exists_triangle_superset K hK he.1
  obtain ⟨d, hd, hda, hdc⟩ : ∃ d ∈ s, d ≠ a ∧ d ≠ c := by
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, c} : Finset ι).card < s.card by rw [Finset.card_pair hne, h3]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
    exact ⟨d, hd, hd'.1, hd'.2⟩
  have hdt : d ∈ trianglesAt (smallFaces K) a c := (mem_trianglesAt K hne).2 ⟨hda, hdc, by
    refine (K.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hsub (by simp), hsub (by simp), hd⟩⟩
  refine ⟨(Set.ncard_pos).2 ⟨d, hdt⟩, ?_⟩
  by_contra hlt
  obtain ⟨u, hu, hud⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < (trianglesAt (smallFaces K) a c).ncard by omega) d
  have hsubset : trianglesAt (smallFaces K) a c ⊆ {d, u} := fun w hw =>
    (two_triangles K hK hne he.1 hdt hu hud.symm).2 w hw
  have := Set.ncard_le_ncard hsubset
  rw [Set.ncard_pair hud.symm] at this
  omega

/-- **An edge lies in one triangle exactly when its middle is a boundary point.** -/
theorem ncard_trianglesAt_eq_one_iff {a c : ι} (hne : a ≠ c)
    (he : ({a, c} : Finset ι) ∈ smallFaces K) :
    (trianglesAt (smallFaces K) a c).ncard = 1 ↔
      middle K he.1 ∈ boundary 2 K.stdRealization := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu⟩ := Set.ncard_eq_one.1 h
    exact middle_mem_boundary K hK hne he.1 fun d => by rw [hu]; rfl
  · by_contra h1
    have := ncard_trianglesAt_of_surface K hK hne he
    obtain ⟨u, u', huu, e⟩ := Set.ncard_eq_two.1
      (show (trianglesAt (smallFaces K) a c).ncard = 2 by omega)
    exact (two_triangles K hK hne he.1 (by rw [e]; simp) (by rw [e]; simp) huu).1 h

/-- **The rim is the boundary**: edges that cover the boundary and lie in it are the edges in one
triangle. -/
theorem rimGraph_adj_iff_of_boundary_eq {R : Set (Finset ι)}
    (hR : ∀ s ∈ R, s ∈ K.faces ∧ s.card = 2)
    (hb : {x : K.stdRealization | ∃ s ∈ R, (x : ι → ℝ) ∈ closedFace s} =
      boundary 2 K.stdRealization) (a c : ι) :
    (rimGraph (smallFaces K)).Adj a c ↔ ({a, c} : Finset ι) ∈ R := by
  refine ⟨fun ⟨hne, he, h1⟩ => ?_, fun h => ?_⟩
  · have hm := (ncard_trianglesAt_eq_one_iff K hK hne he).1 h1
    rw [← hb] at hm
    obtain ⟨s, hs, hms⟩ := hm
    rwa [Finset.eq_of_subset_of_card_le (t := s) (fun i hi =>
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hms (middle_pos K he.1 hi).ne')
      (by rw [(hR s hs).2, Finset.card_pair hne])]
  · have hne : a ≠ c := fun e => by simpa [e] using (hR _ h).2
    have he : ({a, c} : Finset ι) ∈ smallFaces K := ⟨(hR _ h).1, .inl (hR _ h).2⟩
    refine ⟨hne, he, (ncard_trianglesAt_eq_one_iff K hK hne he).2 ?_⟩
    rw [← hb]
    refine ⟨_, h, ⟨K.realization_subset_stdSimplex (middle K he.1).2, fun i hi => ?_⟩⟩
    simp only [middle, if_neg hi]

/-- **The link of a vertex of a triangulated surface is connected.** -/
theorem linkGraph_preconnected_of_surface (w : ι) : (linkGraph (smallFaces K) w).Preconnected := by
  classical
  intro c d
  by_contra hno
  let L := linkGraph (smallFaces K) w
  set p := K.vertex w
  set St : Set K.stdRealization := K.openStarB w
  obtain ⟨B, hB, hBp, hpre⟩ := exists_nhds_punctured hK
    ((K.isOpen_openStar w).mem_nhds (K.vertex_mem_openStar_iff.mpr rfl) : St ∈ 𝓝 p)
  let S : Set {v // w ≠ v ∧ ({w, v} : Finset ι) ∈ smallFaces K} → Set K.stdRealization := fun A =>
    {y | ∃ v ∈ A, 0 < (y : ι → ℝ) v.1}
  have hopen : ∀ A, IsOpen (S A) := fun A => by
    have : S A = ⋃ v ∈ A, {y : K.stdRealization | 0 < (y : ι → ℝ) v.1} := by
      ext y; simp [S]
    rw [this]
    exact isOpen_biUnion fun v _ =>
      isOpen_lt continuous_const ((continuous_apply v.1).comp continuous_subtype_val)
  have hcover : B \ {p} ⊆ S {v | L.Reachable c v} ∪ S {v | ¬ L.Reachable c v} := by
    rintro y ⟨hyB, hyp⟩
    obtain ⟨v, hvw, hv⟩ : ∃ v, v ≠ w ∧ (y : ι → ℝ) v ≠ 0 := by
      by_contra h
      push Not at h
      refine hyp (Subtype.ext (funext fun i => ?_))
      rw [AbstractSimplicialComplex.vertex_apply]
      split_ifs with hi
      · have h1 := sum_coe K y
        rwa [Finset.sum_eq_single w (fun j _ hj => h j hj) (by simp), ← hi] at h1
      · exact h i hi
    obtain ⟨s, hs, -, hys⟩ := exists_face_support K y
    have hwv : ({w, v} : Finset ι) ∈ smallFaces K := ⟨(K.isRelLowerSet_faces hs).2
      (Finset.insert_subset (hys w (ne_of_gt (hB hyB)))
        (Finset.singleton_subset_iff.2 (hys v hv))) (Finset.insert_nonempty _ _),
      .inl (Finset.card_pair hvw.symm)⟩
    have hpos := (coe_nonneg K y v).lt_of_ne' hv
    by_cases h : L.Reachable c ⟨v, hvw.symm, hwv⟩
    · exact .inl ⟨_, h, hpos⟩
    · exact .inr ⟨_, h, hpos⟩
  have hhit : ∀ A, ∀ v ∈ A, ((B \ {p}) ∩ S A).Nonempty := by
    intro A v hv
    let γ : ℝ → ι → ℝ := fun t => (1 - t) • Pi.single w 1 + t • Pi.single v.1 1
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K.stdRealization := fun t ht =>
      AbstractSimplicialComplex.closedFace_subset_realization _ v.2.2.1
        (AbstractSimplicialComplex.convex_closedFace _
          (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self w _))
          (AbstractSimplicialComplex.single_mem_closedFace
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1)))
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    let γ' : ℝ → K.stdRealization := fun t =>
      if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hγ t ht⟩ else p
    have hγc : ContinuousWithinAt γ' (Icc 0 1) 0 :=
      (IsInducing.subtypeVal.continuousOn_iff.mpr
        ((by fun_prop : Continuous γ).continuousOn.congr fun t ht => by
          simp only [γ', dif_pos ht, Function.comp_apply])) 0 (by norm_num)
    have hγ0 : γ' 0 = p := Subtype.ext (by
      simp [γ', γ, p, AbstractSimplicialComplex.coe_vertex])
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp (hγc.eventually (hγ0.symm ▸ hBp))
    set t := min (δ / 2) 1
    have ht0 : 0 < t := lt_min (by linarith) one_pos
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, min_le_right _ _⟩
    have hpos : 0 < (γ' t : ι → ℝ) v.1 := by
      have e : (γ' t : ι → ℝ) v.1 = t := by
        rw [show γ' t = ⟨γ t, hγ t ht⟩ from dif_pos ht]
        simp [γ, v.2.1.symm]
      rw [e]
      exact ht0
    refine ⟨γ' t, ⟨hδ' ⟨?_, ht⟩, fun e => hpos.ne' ?_⟩, v, hv, hpos⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (by linarith)
    · rw [e, AbstractSimplicialComplex.vertex_apply, if_neg v.2.1.symm]
  obtain ⟨y, ⟨hyB, -⟩, ⟨v, hv, hvy⟩, v', hv', hvy'⟩ := hpre _ _ (hopen _) (hopen _) hcover
    (hhit {v | L.Reachable c v} c (SimpleGraph.Reachable.refl c))
    (hhit {v | ¬ L.Reachable c v} d hno)
  obtain ⟨s, hs, -, hys⟩ := exists_face_support K y
  have hvv : v ≠ v' := fun e => hv' (e ▸ hv)
  have h3 : ({w, v.1, v'.1} : Finset ι) ∈ smallFaces K := by
    refine ⟨(K.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _), .inr ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hys w (ne_of_gt (hB hyB)), hys _ hvy.ne', hys _ hvy'.ne'⟩
    · exact Finset.card_eq_three.2
        ⟨w, v.1, v'.1, v.2.1, v'.2.1, fun e => hvv (Subtype.ext e), rfl⟩
  exact hv' (hv.trans (SimpleGraph.Adj.reachable (show L.Adj v v' from ⟨hvv, h3⟩)))

/-- **The rim of a triangulated surface consists of circles.** -/
theorem rimGraph_isCycles_of_surface : (rimGraph (smallFaces K)).IsCycles :=
  rimGraph_isCycles (isClosedComplex_smallFaces K)
    (fun _ _ hne he => ncard_trianglesAt_of_surface K hK hne he)
    (linkGraph_preconnected_of_surface K hK)

end FinePattern
