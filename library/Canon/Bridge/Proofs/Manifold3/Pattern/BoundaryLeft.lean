/-
The left sides that oriented tetrahedra give on the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.MarkedCut
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.BoundaryOrientation
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Left sides from oriented tetrahedra

Oriented tetrahedra orient their free triangles, apex first: a path that leaves an edge into such a
triangle is on the left of the edge when it is listed in the positive order.  A simplicial splitting
pulls the orientation back; off the copies of the surface the left sides are then pulled back, and
on them the orientation of the triangles of the surface from the copy A fixes them, so these left
sides serve a cut of marked complexes.

## Main definitions

* `Manifold3.Pattern.boundaryLeft`: the left sides.
* `Manifold3.Pattern.IsOrientedBy`: an orientation of the tetrahedra.

## Main results

* `Manifold3.Pattern.boundaryLeft_pullback_iff`: off the copies they are pulled back.
* `Manifold3.Pattern.isLeftRule_boundaryLeft`: the rule on the surface.
* `Manifold3.Pattern.mem_boundaryLeft_subcomplex_iff`: they restrict to components.
-/

noncomputable section

open Set Geometry TopManifold Filter
open Canon (openFace)
open Canon.TriangleSurface (IsTetrahedralOrientation)
open scoped Topology Classical

namespace Manifold3.Pattern

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- About its middle the path runs along the segment from `a` towards `b`. -/
def RunsAlong (α : unitInterval → E) (a b : E) : Prop :=
  ∃ (u v : unitInterval) (l : unitInterval → ℝ), u < midTime ∧ midTime < v ∧
    StrictMonoOn l (Icc u v) ∧
      ∀ t ∈ Icc u v, l t ∈ Icc (0 : ℝ) 1 ∧ α t = AffineMap.lineMap a b (l t)

/-- Soon after its start the path is in the triangle and off the first side. -/
def Enters (γ : unitInterval → E) (a b c : E) : Prop :=
  ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
    γ t ∈ convexHull ℝ ({a, b, c} : Set E) ∧ γ t ∉ segment ℝ a b

/-- The pairs of an arc and a path leaving its middle into a free triangle with the edge of the arc
first that is positive after its apex. -/
def boundaryLeft (K : SimplicialComplex ℝ E) (P : E → E → E → E → Prop) :
    Set ((unitInterval → E) × (unitInterval → E)) :=
  {σ | ∃ a b c d, ({d, a, b, c} : Finset E) ∈ K.faces ∧ ({d, a, b, c} : Finset E).card = 4 ∧
    (∀ x, ({x, a, b, c} : Finset E) ∈ K.faces → x ∈ ({d, a, b, c} : Finset E)) ∧
    P d a b c ∧ RunsAlong σ.1 a b ∧ σ.2 0 = σ.1 midTime ∧ Enters σ.2 a b c}

/-- An orientation of the tetrahedra of a finite complex. -/
def IsOrientedBy (K : SimplicialComplex ℝ E) (P : E → E → E → E → Prop) : Prop :=
  ∀ hK : K.faces.Finite, IsTetrahedralOrientation (Canon.topFaces hK 3) P

/-- The middle is fixed by the reversal. -/
theorem symm_midTime : unitInterval.symm midTime = midTime :=
  Subtype.ext (by norm_num [midTime, unitInterval.coe_symm_eq])

/-- The reversed path runs the other way. -/
theorem RunsAlong.symm {α : unitInterval → E} {a b : E} (h : RunsAlong α a b) :
    RunsAlong (α ∘ unitInterval.symm) b a := by
  obtain ⟨u, v, l, hu, hv, hl, hα⟩ := h
  have hmaps : ∀ t ∈ Icc (unitInterval.symm v) (unitInterval.symm u),
      unitInterval.symm t ∈ Icc u v := fun t ht =>
    ⟨unitInterval.le_symm_comm.1 ht.2, unitInterval.symm_le_comm.1 ht.1⟩
  refine ⟨unitInterval.symm v, unitInterval.symm u, fun t => 1 - l (unitInterval.symm t), ?_, ?_,
    fun t ht t' ht' htt => ?_, fun t ht => ?_⟩
  · exact symm_midTime ▸ unitInterval.symm_lt_symm.2 hv
  · exact symm_midTime ▸ unitInterval.symm_lt_symm.2 hu
  · exact sub_lt_sub_left (hl (hmaps t' ht') (hmaps t ht) (unitInterval.symm_lt_symm.2 htt)) 1
  · obtain ⟨h01, heq⟩ := hα _ (hmaps t ht)
    refine ⟨⟨by linarith [h01.2], by linarith [h01.1]⟩, ?_⟩
    rw [Function.comp_apply, heq, AffineMap.lineMap_apply_one_sub]

/-- A linear map carries a path along a segment to one along the image. -/
theorem RunsAlong.map {α : unitInterval → E'} {a b : E'} (h : RunsAlong α a b)
    (q : E' →ₗ[ℝ] E) : RunsAlong (q ∘ α) (q a) (q b) := by
  obtain ⟨u, v, l, hu, hv, hl, hα⟩ := h
  refine ⟨u, v, l, hu, hv, hl, fun t ht => ⟨(hα t ht).1, ?_⟩⟩
  rw [Function.comp_apply, (hα t ht).2, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]

/-- A path along a segment meets it. -/
theorem RunsAlong.midTime_mem {α : unitInterval → E} {a b : E} (h : RunsAlong α a b) :
    α midTime ∈ segment ℝ a b := by
  obtain ⟨u, v, l, hu, hv, -, hα⟩ := h
  obtain ⟨h01, heq⟩ := hα midTime ⟨hu.le, hv.le⟩
  exact heq ▸ segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ h01

/-- The middle of the path is no end of the segment. -/
theorem RunsAlong.midTime_mem_openFace {α : unitInterval → E} {a b : E} (h : RunsAlong α a b)
    (hab : a ≠ b) : α midTime ∈ openFace ({a, b} : Finset E) := by
  obtain ⟨u, v, l, hu, hv, hl, hα⟩ := h
  have hm : midTime ∈ Icc u v := ⟨hu.le, hv.le⟩
  have h0 : 0 < l midTime :=
    (hα u (left_mem_Icc.2 (hu.trans hv).le)).1.1.trans_lt
      (hl (left_mem_Icc.2 (hu.trans hv).le) hm hu)
  have h1 : l midTime < 1 :=
    (hl hm (right_mem_Icc.2 (hu.trans hv).le) hv).trans_le
      (hα v (right_mem_Icc.2 (hu.trans hv).le)).1.2
  refine ⟨fun z => if z = a then 1 - l midTime else l midTime, fun z _ => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · rw [Finset.sum_pair hab, if_pos rfl, if_neg hab.symm]
    ring
  · simp only [Finset.sum_pair hab, if_pos, if_neg hab.symm]
    rw [(hα midTime hm).2, AffineMap.lineMap_apply_module]

/-- Two directions of one segment exclude each other. -/
theorem RunsAlong.not_reverse {α : unitInterval → E} {a b : E} (hab : a ≠ b)
    (h : RunsAlong α a b) : ¬ RunsAlong α b a := by
  obtain ⟨u, v, l, hu, hv, hl, hα⟩ := h
  rintro ⟨u', v', l', hu', hv', hl', hα'⟩
  have hlt : midTime < min v v' := lt_min hv hv'
  have ht : midTime ∈ Icc u v ∧ min v v' ∈ Icc u v ∧ midTime ∈ Icc u' v' ∧ min v v' ∈ Icc u' v' :=
    ⟨⟨hu.le, hv.le⟩, ⟨(hu.trans hlt).le, min_le_left _ _⟩, ⟨hu'.le, hv'.le⟩,
      ⟨(hu'.trans hlt).le, min_le_right _ _⟩⟩
  have key : ∀ t ∈ Icc u v, t ∈ Icc u' v' → l t = 1 - l' t := fun t h1 h2 => by
    refine AffineMap.lineMap_injective ℝ hab ?_
    rw [← (hα t h1).2, AffineMap.lineMap_apply_one_sub, ← (hα' t h2).2]
  have h1 := hl ht.1 ht.2.1 hlt
  have h2 := hl' ht.2.2.1 ht.2.2.2 hlt
  rw [key _ ht.1 ht.2.2.1, key _ ht.2.1 ht.2.2.2] at h1
  linarith

/-- The edge of a path along an edge is unique. -/
theorem RunsAlong.edge_eq {K : SimplicialComplex ℝ E} {α : unitInterval → E} {a b a' b' : E}
    (h : RunsAlong α a b) (h' : RunsAlong α a' b') (hs : ({a, b} : Finset E) ∈ K.faces)
    (hs' : ({a', b'} : Finset E) ∈ K.faces) (hab : a ≠ b) (hab' : a' ≠ b') :
    ({a, b} : Finset E) = {a', b'} :=
  Canon.face_eq_of_mem_openFace hs hs' (h.midTime_mem_openFace hab) (h'.midTime_mem_openFace hab')

/-- The faces of a tetrahedron listed from its apex. -/
theorem tetrahedron_faces {K : SimplicialComplex ℝ E} {a b c d : E}
    (hf : ({d, a, b, c} : Finset E) ∈ K.faces) (h4 : ({d, a, b, c} : Finset E).card = 4) :
    (d ∉ ({a, b, c} : Finset E) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      ({a, b, c} : Finset E) ∈ K.faces ∧ ({a, b} : Finset E) ∈ K.faces := by
  have h3 := Finset.card_le_three (a := a) (b := b) (c := c)
  have hd : d ∉ ({a, b, c} : Finset E) := fun h => by
    rw [Finset.insert_eq_of_mem h] at h4
    omega
  rw [Finset.card_insert_of_notMem hd] at h4
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · subst e; simp at h4; linarith [Finset.card_le_two (a := a) (b := c)]
    · subst e; simp at h4; linarith [Finset.card_le_two (a := b) (b := a)]
    · subst e; simp at h4; linarith [Finset.card_le_two (a := a) (b := b)]
  exact ⟨⟨hd, hab, hac, hbc⟩, K.down_closed hf (Finset.subset_insert _ _) ⟨a, by simp⟩,
    K.down_closed hf (by intro x; simp +contextual [or_imp]) ⟨a, by simp⟩⟩

/-- **Membership is decided by any listing that fits.** -/
theorem mem_boundaryLeft_iff {K : SimplicialComplex ℝ E} {P : E → E → E → E → Prop}
    {α γ : unitInterval → E} {a b c d : E} (hf : ({d, a, b, c} : Finset E) ∈ K.faces)
    (h4 : ({d, a, b, c} : Finset E).card = 4)
    (hfree : ∀ x, ({x, a, b, c} : Finset E) ∈ K.faces → x ∈ ({d, a, b, c} : Finset E))
    (hα : RunsAlong α a b) (h0 : γ 0 = α midTime) (hγ : Enters γ a b c) :
    (α, γ) ∈ boundaryLeft K P ↔ P d a b c := by
  refine ⟨?_, fun h => ⟨a, b, c, d, hf, h4, hfree, h, hα, h0, hγ⟩⟩
  rintro ⟨a', b', c', d', hf', h4', hfree', hP, hα', -, hγ'⟩
  obtain ⟨⟨hd, hab, hac, hbc⟩, habc, he⟩ := tetrahedron_faces hf h4
  obtain ⟨⟨hd', hab', hac', hbc'⟩, habc', he'⟩ := tetrahedron_faces hf' h4'
  have hpair := hα.edge_eq hα' he he' hab hab'
  have ha : a' = a := by
    have h := (Finset.ext_iff.1 hpair a').2 (by simp)
    have hb := (Finset.ext_iff.1 hpair b').2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h hb
    refine h.resolve_right fun e => hα.not_reverse hab ?_
    obtain rfl : b' = a := hb.resolve_right fun e' => hab' (e.trans e'.symm)
    exact e ▸ hα'
  subst ha
  obtain rfl : b' = b := by
    have h := (Finset.ext_iff.1 hpair b').2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left hab'.symm
  have hc : c' = c := by
    by_contra hne
    obtain ⟨ε, hε, hin⟩ := hγ
    obtain ⟨ε', hε', hin'⟩ := hγ'
    obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε hε')
    obtain ⟨h1, h2⟩ := hin t ht0 (ht.trans_le (min_le_left _ _))
    obtain ⟨h1', -⟩ := hin' t ht0 (ht.trans_le (min_le_right _ _))
    have h := K.inter_subset_convexHull habc habc' ⟨by simpa using h1, by simpa using h1'⟩
    rw [← Finset.coe_inter] at h
    refine h2 (convexHull_pair (𝕜 := ℝ) a' b' ▸ convexHull_mono ?_ h)
    intro x hx
    simp only [Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton, mem_inter_iff,
      mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with ⟨rfl | rfl | rfl, h'⟩
    exacts [.inl rfl, .inr rfl,
      absurd h' (by rintro (e | e | e); exacts [hac e.symm, hbc e.symm, hne e.symm])]
  subst hc
  obtain rfl : d' = d :=
    (Finset.mem_insert.1 (hfree d' hf')).resolve_right hd'
  exact hP

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The apex moved last changes the sign. -/
theorem apex_last_iff {Q : Finset (Finset E)} {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation Q P) {a b c d : E} (hQ : ({d, a, b, c} : Finset E) ∈ Q) :
    P a b c d ↔ ¬ P d a b c := by
  have h1 := hP.swap_fst d a b c hQ
  have hQ1 : ({a, d, b, c} : Finset E) ∈ Q := by rwa [Finset.insert_comm a d]
  have h2 := hP.swap_mid a d b c hQ1
  have hQ2 : ({a, b, d, c} : Finset E) ∈ Q := by rwa [Finset.insert_comm b d]
  have h3 := hP.swap_last a b d c hQ2
  tauto

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The listing from the apex turned by one place keeps the sign. -/
theorem apex_rotate_iff {Q : Finset (Finset E)} {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation Q P) {a b c d : E} (hQ : ({d, a, b, c} : Finset E) ∈ Q) :
    P d b c a ↔ P d a b c := by
  have h1 := hP.swap_mid d a b c hQ
  have h2 := hP.swap_last d b a c (by rwa [Finset.insert_comm b a])
  tauto

/-- Entering across the side read backwards. -/
theorem Enters.symm {γ : unitInterval → E} {a b c : E} (h : Enters γ a b c) : Enters γ b a c := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun t h0 ht => ⟨?_, segment_symm ℝ a b ▸ (h t h0 ht).2⟩⟩
  rw [show ({b, a, c} : Set E) = {a, b, c} from insert_comm b a _]
  exact (h t h0 ht).1

section Splitting

variable {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'} {q : E' →ₗ[ℝ] E} {S : Set E}
  {A B : Set E'} (hq : IsSimplicialSplitting K K' q S A B)
include hq

/-- The copies are what lies over the surface. -/
theorem mem_copies_iff {y : E'} (hy : y ∈ K'.space) : q y ∈ S ↔ y ∈ A ∪ B :=
  Set.ext_iff.1 hq.isSplitting.preimage_eq ⟨y, hy⟩

/-- Off the surface the fibres are points. -/
theorem eq_of_map_eq {y z : E'} (hy : y ∈ K'.space) (hz : z ∈ K'.space) (hn : q y ∉ S)
    (h : q z = q y) : z = y :=
  congrArg Subtype.val (hq.isSplitting.injOn_compl (x₁ := ⟨z, hz⟩) (x₂ := ⟨y, hy⟩)
    (show q z ∉ S by rwa [h]) hn (Subtype.ext h))

/-- Every face has one over it. -/
theorem exists_lift {s : Finset E} (hs : s ∈ K.faces) :
    ∃ s' ∈ K'.faces, s'.image q = s := by
  obtain ⟨z, hz⟩ := Canon.openFace_nonempty (K.nonempty_of_mem_faces hs)
  obtain ⟨y, hy⟩ := hq.isSplitting.surjective
    ⟨z, K.convexHull_subset_space hs (Canon.openFace_subset_convexHull s hz)⟩
  obtain ⟨s', hs', hys⟩ := Canon.exists_face_mem_openFace K' y.2
  refine ⟨s', hs', Canon.face_eq_of_mem_openFace (hq.image_mem_faces hs').1 hs
    (hq.mem_openFace hs' hys) ?_⟩
  rwa [show q y.1 = z from congrArg Subtype.val hy]

/-- Off the surface a face is alone over its image. -/
theorem eq_of_image_eq {s t : Finset E'} (hs : s ∈ K'.faces) (ht : t ∈ K'.faces) {w : E'}
    (hw : w ∈ openFace s) (hn : q w ∉ S) (h : t.image q = s.image q) : s ⊆ t := by
  have hqw : q w ∈ q '' convexHull ℝ (t : Set E') := by
    rw [hq.image_convexHull, h, ← hq.image_convexHull]
    exact mem_image_of_mem q (Canon.openFace_subset_convexHull s hw)
  obtain ⟨y, hy, hyw⟩ := hqw
  have hwK := K'.convexHull_subset_space hs (Canon.openFace_subset_convexHull s hw)
  obtain rfl := eq_of_map_eq hq hwK (K'.convexHull_subset_space ht hy) hn hyw
  exact Canon.face_subset_of_mem hs ht hw hy

/-- A free triangle off the surface goes to a free one, with the apex. -/
theorem free_image {a b c d : E'} (hf : ({d, a, b, c} : Finset E') ∈ K'.faces)
    (hfree : ∀ x, ({x, a, b, c} : Finset E') ∈ K'.faces → x ∈ ({d, a, b, c} : Finset E'))
    {w : E'} (hw : w ∈ openFace ({a, b, c} : Finset E')) (hn : q w ∉ S) :
    ∀ x, ({x, q a, q b, q c} : Finset E) ∈ K.faces →
      x ∈ ({q d, q a, q b, q c} : Finset E) := by
  intro x hx
  obtain ⟨s', hs', himg⟩ := exists_lift hq hx
  have habc : ({a, b, c} : Finset E') ∈ K'.faces :=
    K'.down_closed hf (Finset.subset_insert _ _) ⟨a, by simp⟩
  have hwK := K'.convexHull_subset_space habc (Canon.openFace_subset_convexHull _ hw)
  have hqw : q w ∈ q '' convexHull ℝ (s' : Set E') := by
    rw [hq.image_convexHull, himg]
    refine convexHull_mono ?_ ((hq.image_convexHull _).subset (mem_image_of_mem q
      (Canon.openFace_subset_convexHull _ hw)))
    intro z
    simp +contextual
  obtain ⟨y, hy, hyw⟩ := hqw
  obtain rfl := eq_of_map_eq hq hwK (K'.convexHull_subset_space hs' hy) hn hyw
  have hsub := Canon.face_subset_of_mem habc hs' hw hy
  have hall : ∀ z ∈ s', z ∈ ({d, a, b, c} : Finset E') := fun z hz =>
    hfree z (K'.down_closed hs' (Finset.insert_subset hz hsub) ⟨z, by simp⟩)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (himg.symm ▸ Finset.mem_insert_self x _)
  have := Finset.mem_image_of_mem q (hall z hz)
  simpa using this

/-- The orientation pulled back. -/
theorem isTetrahedralOrientation_pullback [FiniteDimensional ℝ E']
    (hK : K.faces.Finite) (hX' : IsTopologicalManifold 3 K'.space)
    {P : E → E → E → E → Prop} (hP : IsTetrahedralOrientation (Canon.topFaces hK 3) P) :
    IsTetrahedralOrientation (Canon.topFaces hq.finite_faces 3)
      fun a b c d => P (q a) (q b) (q c) (q d) := by
  have hmem : ∀ {a b c d : E'}, ({a, b, c, d} : Finset E') ∈ Canon.topFaces hq.finite_faces 3 →
      ({q a, q b, q c, q d} : Finset E) ∈ Canon.topFaces hK 3 := by
    intro a b c d h
    obtain ⟨hf, h4⟩ := (Canon.mem_topFaces _).1 h
    obtain ⟨hi, hc⟩ := hq.image_mem_faces hf
    simp only [Finset.image_insert, Finset.image_singleton] at hi hc
    exact (Canon.mem_topFaces _).2 ⟨hi, hc.trans h4⟩
  refine ⟨fun a b c d h => hP.swap_fst _ _ _ _ (hmem h),
    fun a b c d h => hP.swap_mid _ _ _ _ (hmem h),
    fun a b c d h => hP.swap_last _ _ _ _ (hmem h), fun a b c d d' h h' hne => ?_⟩
  refine hP.opposite _ _ _ _ _ (hmem h) (hmem h') fun e => hne ?_
  obtain ⟨hf, h4⟩ := (Canon.mem_topFaces _).1 h
  obtain ⟨hf', h4'⟩ := (Canon.mem_topFaces _).1 h'
  obtain ⟨w, hw⟩ := Canon.openFace_nonempty (K'.nonempty_of_mem_faces hf)
  have hn : q w ∉ S := openFace_map_notMem hq hX' hf h4 hw
  have hsub := eq_of_image_eq hq hf hf' hw hn (by simp [Finset.image_insert, e])
  have hd : d ∈ ({a, b, c, d'} : Finset E') := hsub (by simp)
  have hd3 : d ∉ ({a, b, c} : Finset E') := fun hd3 => by
    have h3 := Finset.card_le_card (show ({a, b, c, d} : Finset E') ⊆ {a, b, c} by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hd3 ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> tauto)
    have := Finset.card_le_three (a := a) (b := b) (c := c)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd hd3
  tauto
where
  /-- A tetrahedron is off the surface inside. -/
  openFace_map_notMem (hq : IsSimplicialSplitting K K' q S A B)
      (hX' : IsTopologicalManifold 3 K'.space) {s : Finset E'}
      (hs : s ∈ K'.faces) (h4 : s.card = 4) {w : E'} (hw : w ∈ openFace s) : q w ∉ S := by
    intro hS
    have hwK := K'.convexHull_subset_space hs (Canon.openFace_subset_convexHull s hw)
    have hb : (⟨w, hwK⟩ : K'.space) ∈ boundary 3 K'.space := by
      rw [hq.isSplitting.boundary_eq]
      rcases (mem_copies_iff hq hwK).1 hS with h | h
      exacts [.inl (.inr h), .inr h]
    have hX := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hq.finite_faces
      hX'.toOther
    rw [hX'.boundary_eq_other] at hb
    obtain ⟨u, h3, hsu, -⟩ := (Canon.mem_plBoundary_iff_isBoundaryFace_topFaces hq.finite_faces hX
      hs hw).1 ((Canon.mem_plBoundary_iff_mem_manifoldBoundary hX ⟨w, hwK⟩).2 hb)
    have := Finset.card_le_card hsu
    omega

/-- A face with a point off the surface in the hull is off it inside. -/
theorem map_notMem_of_mem_openFace {s : Finset E'} (hs : s ∈ K'.faces) {w y : E'}
    (hw : w ∈ openFace s) (hy : y ∈ convexHull ℝ (s : Set E')) (hn : y ∉ A ∪ B) : q w ∉ S := by
  intro hS
  have hwK := K'.convexHull_subset_space hs (Canon.openFace_subset_convexHull s hw)
  rcases (mem_copies_iff hq hwK).1 hS with h | h
  · exact hn (.inl (hq.isFullIn_left.convexHull_subset hs
      (hq.isFullIn_left.subset_of_mem hs hw h) hy))
  · exact hn (.inr (hq.isFullIn_right.convexHull_subset hs
      (hq.isFullIn_right.subset_of_mem hs hw h) hy))

/-- **Off the copies the left sides are pulled back.** -/
theorem boundaryLeft_pullback_iff (P : E → E → E → E → Prop) {α γ : unitInterval → K'.space}
    (hα : Continuous α) (hγ : Continuous γ) (hmid : (α midTime : E') ∉ A ∪ B) :
    (Subtype.val ∘ α, Subtype.val ∘ γ) ∈
        boundaryLeft K' (fun a b c d => P (q a) (q b) (q c) (q d)) ↔
      (q ∘ Subtype.val ∘ α, q ∘ Subtype.val ∘ γ) ∈ boundaryLeft K P := by
  constructor
  · rintro ⟨a, b, c, d, hf, h4, hfree, hP, hr, h0, hin⟩
    obtain ⟨⟨-, hab, -, -⟩, habc, -⟩ := tetrahedron_faces hf h4
    obtain ⟨himg, hcard⟩ := hq.image_mem_faces hf
    simp only [Finset.image_insert, Finset.image_singleton] at himg hcard
    obtain ⟨w, hw⟩ := Canon.openFace_nonempty (K'.nonempty_of_mem_faces habc)
    have hm : (α midTime : E') ∈ convexHull ℝ (({a, b, c} : Finset E') : Set E') :=
      segment_subset_convexHull (by simp) (by simp) hr.midTime_mem
    refine ⟨q a, q b, q c, q d, himg, hcard.trans h4,
      free_image hq hf hfree hw (map_notMem_of_mem_openFace hq habc hw hm hmid), hP, hr.map q,
      congrArg q h0, ?_⟩
    obtain ⟨ε, hε, hin⟩ := hin
    refine ⟨ε, hε, fun t ht ht' => ?_⟩
    obtain ⟨h1, h2⟩ := hin t ht ht'
    refine ⟨?_, fun h => h2 ?_⟩
    · have := mem_image_of_mem q h1
      rwa [q.image_convexHull, image_insert_eq, image_insert_eq, image_singleton] at this
    · rw [show segment ℝ (q a) (q b) = q '' segment ℝ a b from
        (image_segment ℝ q.toAffineMap a b).symm] at h
      obtain ⟨z, hz, hzt⟩ := h
      have hz' : z ∈ convexHull ℝ (({a, b, c} : Finset E') : Set E') :=
        segment_subset_convexHull (by simp) (by simp) hz
      show (γ t : E') ∈ segment ℝ a b
      have he : z = (γ t : E') := hq.injOn _ habc hz' (by simpa using h1) hzt
      rwa [← he]
  · rintro ⟨a, b, c, d, hf, h4, hfree, hP, hr, h0, hin⟩
    obtain ⟨s', hs', himg⟩ := exists_lift hq hf
    have hpre : ∀ x ∈ ({d, a, b, c} : Finset E), ∃ y ∈ s', q y = x := fun x hx =>
      Finset.mem_image.1 (himg ▸ hx)
    obtain ⟨d', hd', rfl⟩ := hpre d (by simp)
    obtain ⟨a', ha', rfl⟩ := hpre a (by simp)
    obtain ⟨b', hb', rfl⟩ := hpre b (by simp)
    obtain ⟨c', hc', rfl⟩ := hpre c (by simp)
    have hsub : ({d', a', b', c'} : Finset E') ⊆ s' := by
      simp [Finset.insert_subset_iff, hd', ha', hb', hc']
    have himg' : ({d', a', b', c'} : Finset E').image q = {q d', q a', q b', q c'} := by
      simp [Finset.image_insert]
    have hcard4 : ({d', a', b', c'} : Finset E').card = 4 := by
      refine le_antisymm (Finset.card_le_four ..) ?_
      rw [← h4, ← himg']
      exact Finset.card_image_le
    have heq : ({d', a', b', c'} : Finset E') = s' := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard4, ← (hq.image_mem_faces hs').2, himg, h4])
    subst heq
    obtain ⟨⟨hd, hab, -, -⟩, habc, -⟩ := tetrahedron_faces hs' hcard4
    have hhull : ∀ {z}, z ∈ convexHull ℝ ({a', b', c'} : Set E') → z ∈ K'.space := fun hz =>
      K'.convexHull_subset_space habc (by simpa using hz)
    have hfib : ∀ y : K'.space, (y : E') ∉ A ∪ B → q y ∉ S := fun y hy h =>
      hy ((mem_copies_iff hq y.2).1 h)
    have hopen : IsOpen {y : K'.space | (y : E') ∉ A ∪ B} :=
      (hq.isSplitting.isClosed_left.union hq.isSplitting.isClosed_right).isOpen_compl
    have hγ0 : γ 0 = α midTime := Subtype.ext
      (eq_of_map_eq hq (α midTime).2 (γ 0).2 (hfib _ hmid) h0)
    -- the arc
    obtain ⟨u, v, l, hu, hv, hl, hαl⟩ := hr
    obtain ⟨l₀, r₀, ⟨hl₀, hr₀⟩, hsubO⟩ := (mem_nhds_iff_exists_Ioo_subset'
      ⟨u, hu⟩ ⟨v, hv⟩).1 (hα.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmid))
    obtain ⟨u', hu₁, hu₂⟩ := exists_between (max_lt hl₀ hu)
    obtain ⟨v', hv₁, hv₂⟩ := exists_between (lt_min hr₀ hv)
    have hIcc : Icc u' v' ⊆ Icc u v ∩ α ⁻¹' {y | (y : E') ∉ A ∪ B} := fun t ht =>
      ⟨⟨((le_max_right _ _).trans_lt hu₁).le.trans ht.1,
        ht.2.trans (hv₂.trans_le (min_le_right _ _)).le⟩,
      hsubO ⟨((le_max_left _ _).trans_lt hu₁).trans_le ht.1,
        ht.2.trans_lt (hv₂.trans_le (min_le_left _ _))⟩⟩
    have hrun : RunsAlong (Subtype.val ∘ α) a' b' := by
      refine ⟨u', v', l, hu₂, hv₁, hl.mono fun t ht => (hIcc ht).1, fun t ht => ?_⟩
      obtain ⟨htI, htO⟩ := hIcc ht
      obtain ⟨h01, hval⟩ := hαl t htI
      refine ⟨h01, (eq_of_map_eq hq (α t).2 (hhull ?_) (hfib _ htO) ?_).symm⟩
      · exact segment_subset_convexHull (by simp) (by simp)
          (segment_eq_image_lineMap ℝ a' b' ▸ mem_image_of_mem _ h01)
      · rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
          ← AffineMap.lineMap_apply_module]
        exact hval.symm
    -- the free triangle
    refine ⟨a', b', c', d', hs', hcard4, fun x hx => ?_, hP, hrun, congrArg Subtype.val hγ0, ?_⟩
    · obtain ⟨himgx, -⟩ := hq.image_mem_faces hx
      simp only [Finset.image_insert, Finset.image_singleton] at himgx
      have hqx := hfree _ himgx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqx ⊢
      rcases hqx with h | h | h | h
      · left
        by_contra hne
        by_cases hxm : x ∈ ({a', b', c'} : Finset E')
        · exact hd ((hq.injOn _ hs' (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp at hxm ⊢; tauto)) h.symm) ▸ hxm)
        have h4' : ({x, a', b', c'} : Finset E').image q = ({d', a', b', c'} : Finset E').image q := by
          simp [Finset.image_insert, h]
        obtain ⟨w, hw⟩ := Canon.openFace_nonempty (K'.nonempty_of_mem_faces hx)
        have hm : (α midTime : E') ∈ convexHull ℝ (({x, a', b', c'} : Finset E') : Set E') :=
          segment_subset_convexHull (by simp) (by simp) hrun.midTime_mem
        have := eq_of_image_eq hq hx hs' hw (map_notMem_of_mem_openFace hq hx hw hm hmid) h4'.symm
          (Finset.mem_insert_self x _)
        simp at this hxm
        tauto
      · have hx' : x = a' := hq.injOn _ hx (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) h
        simp [hx']
      · have hx' : x = b' := hq.injOn _ hx (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) h
        simp [hx']
      · have hx' : x = c' := hq.injOn _ hx (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) h
        simp [hx']
    · obtain ⟨ε, hε, hin⟩ := hin
      have hev : {t | (γ t : E') ∉ A ∪ B} ∈ 𝓝 (0 : unitInterval) :=
        hγ.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by rw [hγ0]; exact hmid))
      obtain ⟨ε', hε', hout⟩ := exists_Ico_subset_of_mem_nhds hev ⟨1, zero_lt_one⟩
      refine ⟨min ε ε', lt_min hε hε', fun t ht0 ht => ?_⟩
      obtain ⟨h1, h2⟩ := hin t ht0 (ht.trans_le (min_le_left _ _))
      rw [show ({q a', q b', q c'} : Set E) = q '' {a', b', c'} by
        simp [image_insert_eq], ← q.image_convexHull] at h1
      obtain ⟨z, hz, hzt⟩ := h1
      obtain rfl := eq_of_map_eq hq (γ t).2 (hhull hz)
        (hfib _ (hout ⟨ht0.le, ht.trans_le (min_le_right _ _)⟩)) hzt
      refine ⟨hz, fun h => h2 ?_⟩
      show q (γ t : E') ∈ _
      rw [show segment ℝ (q a') (q b') = q '' segment ℝ a' b' from
        (image_segment ℝ q.toAffineMap a' b').symm]
      exact mem_image_of_mem q h

/-- A triangle of the surface has one free copy on either side, with an apex. -/
theorem exists_copy [FiniteDimensional ℝ E'] (hX' : IsTopologicalManifold 3 K'.space) (side : Bool)
    {a b c : E} (ht : ({a, b, c} : Finset E) ∈ K.faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htS : ((({a, b, c} : Finset E)) : Set E) ⊆ S) :
    ∃ a' b' c' d' : E', q a' = a ∧ q b' = b ∧ q c' = c ∧
      a' ∈ (if side then A else B) ∧ b' ∈ (if side then A else B) ∧
      c' ∈ (if side then A else B) ∧ ({d', a', b', c'} : Finset E') ∈ K'.faces ∧
      ({d', a', b', c'} : Finset E').card = 4 ∧
      ∀ x, ({x, a', b', c'} : Finset E') ∈ K'.faces → x ∈ ({d', a', b', c'} : Finset E') := by
  set C := if side then A else B with hC
  obtain ⟨hfull, himgC, hinjC, hsubbd⟩ : IsFullIn K' C ∧
      hq.mapsTo.restrict '' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' S ∧
      InjOn hq.mapsTo.restrict (Subtype.val ⁻¹' C) ∧
      (Subtype.val ⁻¹' C : Set K'.space) ⊆ boundary 3 K'.space := by
    rw [hq.isSplitting.boundary_eq]
    cases side
    · exact ⟨hq.isFullIn_right, hq.isSplitting.image_right, hq.isSplitting.injOn_right,
        subset_union_right⟩
    · exact ⟨hq.isFullIn_left, hq.isSplitting.image_left, hq.isSplitting.injOn_left,
        fun x hx => .inl (.inr hx)⟩
  obtain ⟨w, hw⟩ := Canon.openFace_nonempty (K.nonempty_of_mem_faces ht)
  have hwS : w ∈ S := hq.isFullIn_surface.convexHull_subset ht htS
    (Canon.openFace_subset_convexHull _ hw)
  obtain ⟨⟨y, hyK⟩, hyC, hyw⟩ :=
    himgC.symm.subset (show (⟨w, hq.subset_space hwS⟩ : K.space) ∈ _ from hwS)
  have hyw' : q y = w := congrArg Subtype.val hyw
  obtain ⟨s, hs, hys⟩ := Canon.exists_face_mem_openFace K' hyK
  obtain ⟨hi, hcard⟩ := hq.image_mem_faces hs
  have himg : s.image q = {a, b, c} :=
    Canon.face_eq_of_mem_openFace hi ht (hq.mem_openFace hs hys) (hyw' ▸ hw)
  have hsC : (s : Set E') ⊆ C := hfull.subset_of_mem hs hys hyC
  have hpre : ∀ x ∈ ({a, b, c} : Finset E), ∃ z ∈ s, q z = x := fun x hx =>
    Finset.mem_image.1 (himg ▸ hx)
  obtain ⟨a', ha', rfl⟩ := hpre a (by simp)
  obtain ⟨b', hb', rfl⟩ := hpre b (by simp)
  obtain ⟨c', hc', rfl⟩ := hpre c (by simp)
  have h3 : ∀ {α : Type} {x y z : α}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset α).card = 3 :=
    fun hxy hxz hyz => by simp [hxy, hxz, hyz]
  have hs3 : s = {a', b', c'} := by
    refine (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha', hb', hc'])
      ?_).symm
    rw [← hcard, himg, h3 hab hac hbc, h3 (fun e => hab (congrArg q e))
      (fun e => hac (congrArg q e)) fun e => hbc (congrArg q e)]
  subst hs3
  have hX := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hq.finite_faces hX'.toOther
  have hyb : (⟨y, hyK⟩ : K'.space) ∈ boundary 3 K'.space := hsubbd hyC
  rw [hX'.boundary_eq_other] at hyb
  obtain ⟨u, hu3, hsu, hdeg⟩ := (Canon.mem_plBoundary_iff_isBoundaryFace_topFaces hq.finite_faces
    hX hs hys).1 ((Canon.mem_plBoundary_iff_mem_manifoldBoundary hX ⟨y, hyK⟩).2 hyb)
  have hs3' : ({a', b', c'} : Finset E').card = 3 :=
    h3 (fun e => hab (congrArg q e)) (fun e => hac (congrArg q e)) fun e => hbc (congrArg q e)
  obtain rfl : ({a', b', c'} : Finset E') = u :=
    Finset.eq_of_subset_of_card_le hsu (by omega)
  obtain ⟨t, ht1⟩ := Finset.card_eq_one.1 (show ((Canon.topFaces hq.finite_faces 3).filter
    (({a', b', c'} : Finset E') ⊆ ·)).card = 1 from hdeg)
  obtain ⟨htQ, hsub⟩ := Finset.mem_filter.1 (ht1 ▸ Finset.mem_singleton_self t)
  obtain ⟨htf, ht4⟩ := (Canon.mem_topFaces _).1 htQ
  obtain ⟨d', -, rfl⟩ := Canon.TriangleSurface.exists_eq_insert hsub (by omega)
  refine ⟨a', b', c', d', rfl, rfl, rfl, hsC (by simp), hsC (by simp), hsC (by simp), htf, ht4,
    fun x hx => ?_⟩
  by_cases hxm : x ∈ ({a', b', c'} : Finset E')
  · exact Finset.mem_insert_of_mem hxm
  have hx4 : ({x, a', b', c'} : Finset E').card = 4 := by
    rw [Finset.card_insert_of_notMem hxm, hs3']
  have hmem : ({x, a', b', c'} : Finset E') ∈ (Canon.topFaces hq.finite_faces 3).filter
      (({a', b', c'} : Finset E') ⊆ ·) :=
    Finset.mem_filter.2 ⟨(Canon.mem_topFaces _).2 ⟨hx, hx4⟩, Finset.subset_insert _ _⟩
  rw [ht1, Finset.mem_singleton] at hmem
  exact hmem ▸ Finset.mem_insert_self x _

/-- Points of one copy over one point are equal. -/
theorem eq_of_mem_copy (side : Bool) {y z : E'} (hy : y ∈ (if side then A else B))
    (hz : z ∈ (if side then A else B)) (h : q y = q z) : y = z := by
  cases side
  · exact congrArg Subtype.val (hq.isSplitting.injOn_right (x₁ := ⟨y, hq.right_subset hy⟩)
      (x₂ := ⟨z, hq.right_subset hz⟩) hy hz (Subtype.ext h))
  · exact congrArg Subtype.val (hq.isSplitting.injOn_left (x₁ := ⟨y, hq.left_subset hy⟩)
      (x₂ := ⟨z, hq.left_subset hz⟩) hy hz (Subtype.ext h))

/-- The apexes over one triangle of the surface on the two copies are opposite. -/
theorem apex_opposite_iff [FiniteDimensional ℝ E'] (hK : K.faces.Finite)
    (hX' : IsTopologicalManifold 3 K'.space) {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (Canon.topFaces hK 3) P) {a b c d a₂ b₂ c₂ d₂ : E'}
    (ha : a ∈ A) (ha₂ : a₂ ∈ B) (hqa : q a₂ = q a) (hqb : q b₂ = q b) (hqc : q c₂ = q c)
    (hf : ({d, a, b, c} : Finset E') ∈ K'.faces) (h4 : ({d, a, b, c} : Finset E').card = 4)
    (hf₂ : ({d₂, a₂, b₂, c₂} : Finset E') ∈ K'.faces)
    (h4₂ : ({d₂, a₂, b₂, c₂} : Finset E').card = 4) :
    P (q d₂) (q a) (q b) (q c) ↔ ¬ P (q d) (q a) (q b) (q c) := by
  obtain ⟨hi, hc4⟩ := hq.image_mem_faces hf
  obtain ⟨hi₂, hc4₂⟩ := hq.image_mem_faces hf₂
  simp only [Finset.image_insert, Finset.image_singleton] at hi hc4 hi₂ hc4₂
  rw [hqa, hqb, hqc] at hi₂ hc4₂
  have hQ : ({q d, q a, q b, q c} : Finset E) ∈ Canon.topFaces hK 3 :=
    (Canon.mem_topFaces _).2 ⟨hi, hc4.trans h4⟩
  have hQ₂ : ({q d₂, q a, q b, q c} : Finset E) ∈ Canon.topFaces hK 3 :=
    (Canon.mem_topFaces _).2 ⟨hi₂, hc4₂.trans h4₂⟩
  have hne : q d ≠ q d₂ := fun e => by
    obtain ⟨w, hw⟩ := Canon.openFace_nonempty (K'.nonempty_of_mem_faces hf)
    have hn : q w ∉ S := isTetrahedralOrientation_pullback.openFace_map_notMem hq hX' hf h4 hw
    have hsub := eq_of_image_eq hq hf hf₂ hw hn (by simp [Finset.image_insert, e, hqa, hqb, hqc])
    have : a = a₂ := hq.injOn _ hf₂ (subset_convexHull ℝ _ (hsub (by simp)))
      (subset_convexHull ℝ _ (by simp)) hqa.symm
    exact Set.disjoint_left.1 hq.isSplitting.disjoint
      (show (⟨a, hq.left_subset ha⟩ : K'.space) ∈ Subtype.val ⁻¹' A from ha)
      (show a ∈ B from this ▸ ha₂)
  have hperm : ∀ {x : E}, ({x, q a, q b, q c} : Finset E) ∈ Canon.topFaces hK 3 →
      ({q a, q b, q c, x} : Finset E) ∈ Canon.topFaces hK 3 := fun h => by
    convert h using 1
    ext z
    simp
    tauto
  have h1 := apex_last_iff hP hQ
  have h2 := apex_last_iff hP hQ₂
  have h3 := hP.opposite _ _ _ _ _ (hperm hQ) (hperm hQ₂) hne
  tauto

/-- Points of the triangle of the surface off its first edge are off it on the copy. -/
theorem enters_copy [FiniteDimensional ℝ E'] {ι : Type} [Fintype ι] {p : ι → E}
    {L : AbstractSimplicialComplex ι} {D : Set K.space} (e : L.stdRealization ≃ₜ D)
    (heq : ∀ x, ((e x : K.space) : E) = ∑ i, (x : ι → ℝ) i • p i) {i j k : ι}
    (hf : ({i, j, k} : Finset ι) ∈ L.faces) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {side : Bool}
    {a b c : E'} (habc : ({a, b, c} : Finset E') ∈ K'.faces) (ha : q a = p i) (hb : q b = p j)
    (hc : q c = p k) (hA : a ∈ (if side then A else B)) (hB' : b ∈ (if side then A else B))
    (hC : c ∈ (if side then A else B)) {γ : unitInterval → K'.space} {ε : unitInterval}
    (hε : 0 < ε)
    (hz : ∀ t, 0 < t → t < ε → (γ t : E') ∈ (if side then A else B) ∧
      ∃ z : L.stdRealization, q (γ t : E') = ((e z : K.space) : E) ∧
        (z : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) :
    Enters (Subtype.val ∘ γ) a b c := by
  have hfullC : IsFullIn K' (if side then A else B) := by
    cases side <;> [exact hq.isFullIn_right; exact hq.isFullIn_left]
  refine ⟨ε, hε, fun t h0 ht => ?_⟩
  obtain ⟨hγC', z, hqz, hzf, hzk⟩ := hz t h0 ht
  obtain ⟨⟨hpos, hsum⟩, hsupp⟩ := hzf
  have hsum3 : ∑ m ∈ ({i, j, k} : Finset ι), (z : ι → ℝ) m = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => hsupp m hm).trans hsum
  set y := (z : ι → ℝ) i • a + (z : ι → ℝ) j • b + (z : ι → ℝ) k • c with hy
  have hyhull : y ∈ convexHull ℝ ({a, b, c} : Set E') := by
    have h := (convex_convexHull ℝ ({a, b, c} : Set E')).sum_mem (t := ({i, j, k} : Finset ι))
      (w := fun m => (z : ι → ℝ) m) (z := fun m => if m = i then a else if m = j then b else c)
      (fun m _ => hpos m) hsum3 fun m _ => subset_convexHull ℝ _ (by split_ifs <;> simp)
    simpa [Finset.sum_insert, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, hy, add_assoc]
      using h
  have hqy : q y = q (γ t : E') := by
    rw [show q (γ t : E') = ((e z : K.space) : E) from hqz, heq,
      ← Finset.sum_subset (Finset.subset_univ {i, j, k}) fun m _ hm => by
        rw [hsupp m hm, zero_smul], Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_pair hjk, hy, map_add, map_add, map_smul, map_smul, map_smul, ha, hb, hc,
      add_assoc]
  have hyC : y ∈ (if side then A else B) := hfullC.convexHull_subset habc (by simp [insert_subset_iff, hA, hB', hC])
    (by simpa using hyhull)
  have hyγ : y = (γ t : E') := eq_of_mem_copy hq side hyC hγC' hqy
  show (γ t : E') ∈ _ ∧ (γ t : E') ∉ _
  refine ⟨hyγ ▸ hyhull, fun hseg' => hzk ?_⟩
  obtain ⟨l, hl, hlγ⟩ := segment_eq_image_lineMap ℝ a b ▸ hseg'
  let x : ι → ℝ := fun m => if m = i then 1 - l else if m = j then l else 0
  have hx : x ∈ AbstractSimplicialComplex.closedFace ({i, j} : Finset ι) := by
    refine ⟨⟨fun m => ?_, ?_⟩, fun m hm => ?_⟩
    · dsimp only [x]
      split_ifs <;> linarith [hl.1, hl.2]
    · rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun m _ hm => by
        simp at hm; simp [x, hm], Finset.sum_pair hij]
      simp [x, hij.symm]
    · simp at hm
      simp [x, hm]
  have hxL : x ∈ L.stdRealization := mem_iUnion₂.2 ⟨{i, j}, L.toPreAbstractSimplicialComplex
    |>.isRelLowerSet_faces hf |>.2 (by intro m; simp +contextual [or_imp]) (by simp), hx⟩
  have hzx : e z = e ⟨x, hxL⟩ := Subtype.ext (Subtype.ext (by
    show ((e z : K.space) : E) = _
    rw [show ((e z : K.space) : E) = q (γ t : E') from hqz.symm,
      heq, ← Finset.sum_subset (Finset.subset_univ {i, j}) fun m _ hm => by
        simp at hm; simp [x, hm], Finset.sum_pair hij,
      show (γ t : E') = AffineMap.lineMap a b l from hlγ.symm, AffineMap.lineMap_apply_module]
    simp [x, hij.symm, ha, hb]))
  rw [e.injective hzx]
  simp [x, hik.symm, hjk.symm]

/-- A triangle with one tetrahedron on it is in the boundary. -/
theorem mem_boundaryTriangles_of_free {a b c d : E'}
    (hd : ({d, a, b, c} : Finset E') ∈ K'.faces) (h4 : ({d, a, b, c} : Finset E').card = 4)
    (hfree : ∀ x, ({x, a, b, c} : Finset E') ∈ K'.faces → x ∈ ({d, a, b, c} : Finset E')) :
    ({a, b, c} : Finset E') ∈
      Canon.TriangleSurface.boundaryTriangles (Canon.topFaces hq.finite_faces 3) := by
  obtain ⟨⟨hdn, _, _, _⟩, -, -⟩ := tetrahedron_faces hd h4
  have h3 : ({a, b, c} : Finset E').card = 3 := by
    rw [Finset.card_insert_of_notMem hdn] at h4
    omega
  refine Canon.TriangleSurface.mem_boundaryTriangles.2 ⟨h3, Finset.card_eq_one.2
    ⟨{d, a, b, c}, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
      ⟨(Canon.mem_topFaces _).2 ⟨hd, h4⟩, Finset.subset_insert _ _⟩, fun u hu => ?_⟩⟩⟩
  obtain ⟨huQ, hsub⟩ := Finset.mem_filter.1 hu
  obtain ⟨huf, hu4⟩ := (Canon.mem_topFaces _).1 huQ
  obtain ⟨x, hxn, rfl⟩ := Canon.TriangleSurface.exists_eq_insert hsub (by omega)
  rcases Finset.mem_insert.1 (hfree x huf) with rfl | h
  exacts [rfl, absurd h hxn]

/-- Two free triangles on one edge are not both positive in the same order. -/
theorem eq_of_free_positive [FiniteDimensional ℝ E'] (hK : K.faces.Finite)
    (hX' : IsTopologicalManifold 3 K'.space) {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (Canon.topFaces hK 3) P) {a b c c' d d' : E'}
    (hd : ({d, a, b, c} : Finset E') ∈ K'.faces) (h4 : ({d, a, b, c} : Finset E').card = 4)
    (hfree : ∀ x, ({x, a, b, c} : Finset E') ∈ K'.faces → x ∈ ({d, a, b, c} : Finset E'))
    (hp : P (q d) (q a) (q b) (q c))
    (hd' : ({d', a, b, c'} : Finset E') ∈ K'.faces) (h4' : ({d', a, b, c'} : Finset E').card = 4)
    (hfree' : ∀ x, ({x, a, b, c'} : Finset E') ∈ K'.faces → x ∈ ({d', a, b, c'} : Finset E'))
    (hp' : P (q d') (q a) (q b) (q c')) : c = c' := by
  by_contra hne
  have hP' := isTetrahedralOrientation_pullback hq hK hX' hP
  have hX := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hq.finite_faces
    hX'.toOther
  have hQ := Canon.isThreeManifoldComplex_topFaces hq.finite_faces hX
  obtain ⟨hS', -⟩ := Canon.TriangleSurface.isSurface_boundaryTriangles hQ
    (Canon.hasVertexLinks_topFaces hq.finite_faces hX)
  have hcoh := Canon.TriangleSurface.isCoherent_apexFirst hP' hQ.card_eq hQ.degree_le hS'
    fun u => Canon.TriangleSurface.mem_boundaryTriangles
  exact (hcoh.opposite a b c c' (mem_boundaryTriangles_of_free hq hd h4 hfree)
      (mem_boundaryTriangles_of_free hq hd' h4' hfree') hne).1
    ⟨d, (Canon.mem_topFaces _).2 ⟨hd, h4⟩, hp⟩ ⟨d', (Canon.mem_topFaces _).2 ⟨hd', h4'⟩, hp'⟩

/-- **The triangle beside an edge of a copy** in the boundary off the copies: a path in the boundary
that leaves the edge off the copies enters its image, and its sign is the opposite one. -/
theorem exists_beside [FiniteDimensional ℝ E'] (hK : K.faces.Finite)
    (hX' : IsTopologicalManifold 3 K'.space) {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (Canon.topFaces hK 3) P) {a b c d : E'}
    (hd : ({d, a, b, c} : Finset E') ∈ K'.faces) (h4 : ({d, a, b, c} : Finset E').card = 4)
    (hfree : ∀ x, ({x, a, b, c} : Finset E') ∈ K'.faces → x ∈ ({d, a, b, c} : Finset E'))
    (hcopy : convexHull ℝ ({a, b, c} : Set E') ⊆ A ∪ B) {x₀ : E'}
    (hmid : x₀ ∈ openFace ({a, b} : Finset E')) {γ : unitInterval → K'.space} (hγ : Continuous γ)
    (h0 : (γ 0 : E') = x₀) (hb' : range γ ⊆ boundary 3 K'.space) {ε : unitInterval} (hε : 0 < ε)
    (hout : ∀ t, 0 < t → t < ε → (γ t : E') ∉ A ∪ B) :
    ∃ m w, ({q w, q a, q b, q m} : Finset E) ∈ K.faces ∧
      ({q w, q a, q b, q m} : Finset E).card = 4 ∧
      (∀ x, ({x, q a, q b, q m} : Finset E) ∈ K.faces →
        x ∈ ({q w, q a, q b, q m} : Finset E)) ∧
      Enters (q ∘ Subtype.val ∘ γ) (q a) (q b) (q m) ∧
      (P (q w) (q a) (q b) (q m) ↔ ¬ P (q d) (q a) (q b) (q c)) := by
  have hP' := isTetrahedralOrientation_pullback hq hK hX' hP
  obtain ⟨⟨-, hab, -, -⟩, habc, -⟩ := tetrahedron_faces hd h4
  have hX := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hq.finite_faces
    hX'.toOther
  set Q := Canon.topFaces hq.finite_faces 3
  have hQ := Canon.isThreeManifoldComplex_topFaces hq.finite_faces hX
  obtain ⟨hS', -⟩ := Canon.TriangleSurface.isSurface_boundaryTriangles hQ
    (Canon.hasVertexLinks_topFaces hq.finite_faces hX)
  set Z := Canon.TriangleSurface.boundaryTriangles Q
  have hcoh := Canon.TriangleSurface.isCoherent_apexFirst hP' hQ.card_eq hQ.degree_le hS'
    fun u => Canon.TriangleSurface.mem_boundaryTriangles
  set U := ⋃ u ∈ Z.filter (fun u : Finset E' => x₀ ∉ convexHull ℝ (u : Set E')),
    convexHull ℝ (u : Set E') with hU
  have hUc : IsClosed U :=
    isClosed_biUnion_finset fun u _ => (Finset.finite_toSet u).isClosed_convexHull ℝ
  have hU0 : (γ 0 : E') ∉ U := fun h => by
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 h
    exact (Finset.mem_filter.1 hu).2 (h0 ▸ hyu)
  obtain ⟨ε', hε', hnear⟩ := exists_Ico_subset_of_mem_nhds
    ((continuous_subtype_val.comp hγ).continuousAt.preimage_mem_nhds
      (hUc.isOpen_compl.mem_nhds hU0)) ⟨1, zero_lt_one⟩
  have habd : ({a, b} : Finset E') ∈ K'.faces := (tetrahedron_faces hd h4).2.2
  have habcZ : ({a, b, c} : Finset E') ∈ Z := mem_boundaryTriangles_of_free hq hd h4 hfree
  -- one triangle beside the edge
  have hbeside : ∀ t, 0 < t → t < min ε ε' → ∃ u ∈ Z, u ≠ {a, b, c} ∧
      ({a, b} : Finset E') ⊆ u ∧ (γ t : E') ∈ convexHull ℝ (u : Set E') := by
    intro t ht0 ht
    obtain ⟨r, hr, hγr⟩ := Canon.exists_face_mem_openFace K' (γ t).2
    have hbt : γ t ∈ boundary 3 K'.space := hb' (mem_range_self t)
    rw [hX'.boundary_eq_other] at hbt
    obtain ⟨u, hu, hru⟩ := Canon.exists_boundaryTriangle_superset hq.finite_faces hX hr hγr
      ((Canon.mem_plBoundary_iff_mem_manifoldBoundary hX (γ t)).2 hbt)
    have hγu : (γ t : E') ∈ convexHull ℝ (u : Set E') :=
      convexHull_mono (Finset.coe_subset.2 hru) (Canon.openFace_subset_convexHull r hγr)
    refine ⟨u, hu, ?_, ?_, hγu⟩
    · rintro rfl
      exact hout t ht0 (ht.trans_le (min_le_left _ _)) (hcopy (by simpa using hγu))
    · refine Canon.face_subset_of_mem habd
        ((Canon.mem_boundaryTriangles_topFaces hq.finite_faces).1 hu).1 hmid ?_
      by_contra hn
      exact hnear ⟨ht0.le, ht.trans_le (min_le_right _ _)⟩
        (mem_biUnion (x := u) (Finset.mem_filter.2 ⟨hu, hn⟩) hγu)
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_between (lt_min hε hε')
  obtain ⟨u, hu, hune, habu, hγu⟩ := hbeside t₁ ht₁ ht₁'
  obtain ⟨huK, hu3, -⟩ := (Canon.mem_boundaryTriangles_topFaces hq.finite_faces).1 hu
  have hpair : ({a, b} : Finset E').card = 2 := Finset.card_pair hab
  obtain ⟨m, hm, hum⟩ := Canon.TriangleSurface.exists_eq_insert habu (by omega)
  obtain rfl : u = {a, b, m} := by
    rw [hum]
    ext z
    simp
    tauto
  have honly : ∀ t, 0 < t → t < min ε ε' →
      (γ t : E') ∈ convexHull ℝ (({a, b, m} : Finset E') : Set E') := by
    intro t ht0 ht
    obtain ⟨u', hu', hne', hab', hγu'⟩ := hbeside t ht0 ht
    have hedge : ({a, b} : Finset E') ∈ Canon.TriangleSurface.edges Z :=
      Canon.TriangleSurface.mem_edges.2 ⟨hpair, _, hu, habu⟩
    by_contra hn
    have hne'' : u' ≠ {a, b, m} := fun h => hn (h ▸ hγu')
    have hthree : ({{a, b, c}, {a, b, m}, u'} : Finset (Finset E')).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hune.symm, hne'.symm, hne''.symm, rfl⟩
    have hle := hS'.degree_le _ hedge
    have := Finset.card_le_card (show ({{a, b, c}, {a, b, m}, u'} : Finset (Finset E')) ⊆
        Z.filter (({a, b} : Finset E') ⊆ ·) by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [Finset.mem_filter.2 ⟨habcZ, by simp [Finset.insert_subset_iff]⟩,
        Finset.mem_filter.2 ⟨hu, habu⟩, Finset.mem_filter.2 ⟨hu', hab'⟩])
    rw [hthree] at this
    exact absurd (this.trans hle) (by norm_num)
  obtain ⟨-, hdeg⟩ := Canon.TriangleSurface.mem_boundaryTriangles.1 hu
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1 hdeg
  obtain ⟨hτQ, hτu⟩ := Finset.mem_filter.1 (hτ ▸ Finset.mem_singleton_self τ)
  obtain ⟨hτf, hτ4⟩ := (Canon.mem_topFaces _).1 hτQ
  obtain ⟨w, hw, rfl⟩ := Canon.TriangleSurface.exists_eq_insert hτu (by omega)
  have hwfree : ∀ x, ({x, a, b, m} : Finset E') ∈ K'.faces →
      x ∈ ({w, a, b, m} : Finset E') := by
    intro x hx
    by_cases hxm : x ∈ ({a, b, m} : Finset E')
    · exact Finset.mem_insert_of_mem hxm
    have hmem : ({x, a, b, m} : Finset E') ∈ Q.filter (({a, b, m} : Finset E') ⊆ ·) :=
      Finset.mem_filter.2 ⟨(Canon.mem_topFaces _).2
        ⟨hx, by rw [Finset.card_insert_of_notMem hxm, hu3]⟩, Finset.subset_insert _ _⟩
    rw [hτ, Finset.mem_singleton] at hmem
    exact hmem ▸ Finset.mem_insert_self x _
  have hcm : c ≠ m := fun h => hune (h ▸ rfl)
  have hopp : P (q w) (q a) (q b) (q m) ↔ ¬ P (q d) (q a) (q b) (q c) := by
    have h := hcoh.opposite a b c m habcZ hu hcm
    have hl : (∃ x, ({x, a, b, c} : Finset E') ∈ Q ∧ P (q x) (q a) (q b) (q c)) ↔
        P (q d) (q a) (q b) (q c) := by
      refine ⟨fun ⟨x, hxQ, hp⟩ => ?_, fun hp => ⟨d, (Canon.mem_topFaces _).2 ⟨hd, h4⟩, hp⟩⟩
      obtain ⟨hxf, hx4⟩ := (Canon.mem_topFaces _).1 hxQ
      exact (Finset.mem_insert.1 (hfree x hxf)).resolve_right (tetrahedron_faces hxf hx4).1.1 ▸ hp
    have hr : (∃ x, ({x, a, b, m} : Finset E') ∈ Q ∧ P (q x) (q a) (q b) (q m)) ↔
        P (q w) (q a) (q b) (q m) := by
      refine ⟨fun ⟨x, hxQ, hp⟩ => ?_, fun hp => ⟨w, hτQ, hp⟩⟩
      obtain ⟨hxf, hx4⟩ := (Canon.mem_topFaces _).1 hxQ
      exact (Finset.mem_insert.1 (hwfree x hxf)).resolve_right (tetrahedron_faces hxf hx4).1.1 ▸ hp
    rw [hl, hr] at h
    exact ⟨fun hw' hd' => h.1 hd' hw', fun hn => by_contra fun hw' => hn (h.2 hw')⟩
  obtain ⟨z, hz⟩ := Canon.openFace_nonempty (K'.nonempty_of_mem_faces huK)
  have hzS : q z ∉ S := map_notMem_of_mem_openFace hq huK hz hγu
    (hout t₁ ht₁ (ht₁'.trans_le (min_le_left _ _)))
  obtain ⟨himg, hcard⟩ := hq.image_mem_faces hτf
  simp only [Finset.image_insert, Finset.image_singleton] at himg hcard
  have hfreeK := free_image hq hτf hwfree hz hzS
  have hinK : Enters (q ∘ Subtype.val ∘ γ) (q a) (q b) (q m) := by
    refine ⟨min ε ε', lt_min hε hε', fun t ht0 ht => ⟨?_, fun h => ?_⟩⟩
    · have := mem_image_of_mem q (honly t ht0 ht)
      rw [hq.image_convexHull] at this
      simpa [Finset.image_insert] using this
    · rw [show segment ℝ (q a) (q b) = q '' segment ℝ a b from
        (image_segment ℝ q.toAffineMap a b).symm] at h
      obtain ⟨y, hy, hyt⟩ := h
      have hy' : y ∈ convexHull ℝ (({a, b, m} : Finset E') : Set E') :=
        segment_subset_convexHull (by simp) (by simp) hy
      obtain rfl : y = (γ t : E') := hq.injOn _ huK hy' (honly t ht0 ht) hyt
      exact hout t ht0 (ht.trans_le (min_le_left _ _))
        (hcopy (segment_subset_convexHull (by simp) (by simp) hy))
  exact ⟨m, w, himg, hcard.trans hτ4, hfreeK, hinK, hopp⟩

/-- **An orientation of the triangles of the surface fixes the left sides.** -/
theorem isLeftRule_boundaryLeft [FiniteDimensional ℝ E'] (hK : K.faces.Finite)
    (hX' : IsTopologicalManifold 3 K'.space) {P : E → E → E → E → Prop}
    (hP : IsTetrahedralOrientation (Canon.topFaces hK 3) P) {ι : Type} [Fintype ι] {p : ι → E}
    {L : AbstractSimplicialComplex ι} {D : Set K.space}
    (e : L.stdRealization ≃ₜ D) (hinj : Function.Injective p) (hpS : range p ⊆ S)
    (hfaces : ∀ s, s ∈ L.faces → ∃ t ∈ K.faces, (t : Set E) = p '' (s : Set ι))
    (heq : ∀ x, ((e x : K.space) : E) = ∑ i, (x : ι → ℝ) i • p i) (R T : Set (Finset ι)) :
    IsLeftRule {σ : (unitInterval → K.space) × (unitInterval → K.space) |
        (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ boundaryLeft K P}
      {σ : (unitInterval → K'.space) × (unitInterval → K'.space) |
        (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈
          boundaryLeft K' (fun a b c d => P (q a) (q b) (q c) (q d))}
      hq.mapsTo.restrict (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) e R T := by
  have htri : ∀ {i j k : ι}, ({i, j, k} : Finset ι) ∈ L.faces →
      ({p i, p j, p k} : Finset E) ∈ K.faces ∧ ((({p i, p j, p k} : Finset E)) : Set E) ⊆ S := by
    intro i j k h
    obtain ⟨t, ht, htimg⟩ := hfaces _ h
    have : t = {p i, p j, p k} := Finset.coe_injective (by simp [htimg, image_insert_eq])
    refine ⟨this ▸ ht, ?_⟩
    rw [← this, htimg]
    exact (image_subset_range p _).trans hpS
  refine ⟨fun i j k => ({i, j, k} : Finset ι) ∈ L.faces ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ a b c d : E', q a = p i ∧ q b = p j ∧ q c = p k ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
      ({d, a, b, c} : Finset E') ∈ K'.faces ∧ ({d, a, b, c} : Finset E').card = 4 ∧
      (∀ x, ({x, a, b, c} : Finset E') ∈ K'.faces → x ∈ ({d, a, b, c} : Finset E')) ∧
      P (q d) (q a) (q b) (q c), ?_, ?_, ?_⟩
  · have hP' := isTetrahedralOrientation_pullback hq hK hX' hP
    have hQ : ∀ {a b c d : E'}, ({d, a, b, c} : Finset E') ∈ K'.faces →
        ({d, a, b, c} : Finset E').card = 4 →
        ({d, a, b, c} : Finset E') ∈ Canon.topFaces hq.finite_faces 3 := fun h h' =>
      (Canon.mem_topFaces _).2 ⟨h, h'⟩
    have hrot : ∀ {α : Type} (x y z : α), ({y, z, x} : Finset α) = {x, y, z} := fun x y z => by
      ext w
      simp
      tauto
    refine ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1⟩, ?_, ?_, ?_⟩
    · rintro i j k ⟨hf, hij, hik, hjk, a, b, c, d, ha, hb, hc, hA, hB', hC, hd, h4, hfree, hp⟩
      refine ⟨by rwa [hrot i j k], hjk, hij.symm, hik.symm, b, c, a, d, hb, hc, ha, hB', hC, hA,
        by rwa [hrot a b c], by rwa [hrot a b c], fun x hx => ?_,
        (apex_rotate_iff hP' (hQ hd h4)).2 hp⟩
      rw [hrot a b c] at hx ⊢
      exact hfree x hx
    · rintro i j k ⟨-, -, -, -, a, b, c, d, ha, hb, hc, hA, hB', hC, hd, h4, hfree, hp⟩
        ⟨-, -, -, -, b₁, a₁, c₁, d₁, hb₁, ha₁, hc₁, hB₁, hA₁, hC₁, hd₁, h4₁, -, hp₁⟩
      obtain rfl : a₁ = a := eq_of_mem_copy hq true hA₁ hA (ha₁.trans ha.symm)
      obtain rfl : b₁ = b := eq_of_mem_copy hq true hB₁ hB' (hb₁.trans hb.symm)
      obtain rfl : c₁ = c := eq_of_mem_copy hq true hC₁ hC (hc₁.trans hc.symm)
      rw [Finset.insert_comm b₁ a₁] at hd₁ h4₁
      obtain rfl : d₁ = d := (Finset.mem_insert.1 (hfree d₁ hd₁)).resolve_right
        (tetrahedron_faces hd₁ h4₁).1.1
      exact (hP'.swap_mid d₁ a₁ b₁ c₁ (hQ hd h4)).1 hp₁ hp
    · intro i j k hij hik hjk hf
      obtain ⟨hKf, hfS⟩ := htri hf
      obtain ⟨a, b, c, d, ha, hb, hc, hA, hB', hC, hd, h4, hfree⟩ := exists_copy hq hX' true hKf
        (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk) hfS
      by_cases hp : P (q d) (q a) (q b) (q c)
      · exact .inl ⟨hf, hij, hik, hjk, a, b, c, d, ha, hb, hc, hA, hB', hC, hd, h4, hfree, hp⟩
      · refine .inr ⟨by rwa [Finset.insert_comm j i], hij.symm, hjk, hik, b, a, c, d, hb, ha, hc,
          hB', hA, hC, by rwa [Finset.insert_comm b a], by rwa [Finset.insert_comm b a],
          fun x hx => ?_, (hP'.swap_mid d a b c (hQ hd h4)).2 hp⟩
        rw [Finset.insert_comm b a] at hx ⊢
        exact hfree x hx
  · rintro i j k l ⟨-, -, -, -, a, b, c, d, ha, hb, hc, hA, hB', -, hd, h4, hfree, hp⟩
      ⟨-, -, -, -, a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hA₁, hB₁, -, hd₁, h4₁, hfree₁, hp₁⟩
    obtain rfl : a₁ = a := eq_of_mem_copy hq true hA₁ hA (ha₁.trans ha.symm)
    obtain rfl : b₁ = b := eq_of_mem_copy hq true hB₁ hB' (hb₁.trans hb.symm)
    exact hinj (hc.symm.trans ((congrArg q
      (eq_of_free_positive hq hK hX' hP hd h4 hfree hp hd₁ h4₁ hfree₁ hp₁)).trans hc₁))
  intro i j k ⟨hf, hij, hik, hjk, a₀, b₀, c₀, d₀, ha₀, hb₀, hc₀, hA₀, hB₀, hC₀, hd₀, h4₀, hfree₀,
    hp₀⟩ side α α' γ hα' hγ hαe hmono hqα hside hγ0
  obtain ⟨hKf, hfS⟩ := htri hf
  obtain ⟨a, b, c, d, ha, hb, hc, hA, hB', hC, hd, h4, hfree⟩ := exists_copy hq hX' side hKf
    (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk) hfS
  obtain ⟨⟨-, hab, -, -⟩, habc, -⟩ := tetrahedron_faces hd h4
  have hsign : P (q d) (q a) (q b) (q c) ↔ side = true := by
    cases side
    · have h := apex_opposite_iff hq hK hX' hP hA₀ hA (ha.trans ha₀.symm) (hb.trans hb₀.symm)
        (hc.trans hc₀.symm) hd₀ h4₀ hd h4
      rw [ha, hb, hc, ← ha₀, ← hb₀, ← hc₀]
      simp only [Bool.false_eq_true, iff_false]
      exact fun hp => h.1 hp hp₀
    · obtain rfl : a₀ = a := eq_of_mem_copy hq true hA₀ hA (ha₀.trans ha.symm)
      obtain rfl : b₀ = b := eq_of_mem_copy hq true hB₀ hB' (hb₀.trans hb.symm)
      obtain rfl : c₀ = c := eq_of_mem_copy hq true hC₀ hC (hc₀.trans hc.symm)
      obtain rfl : d₀ = d := (Finset.mem_insert.1 (hfree d₀ hd₀)).resolve_right
        (tetrahedron_faces hd₀ h4₀).1.1
      simpa using hp₀
  set C := if side then A else B with hC'
  have hfullC : IsFullIn K' C := by cases side <;> [exact hq.isFullIn_right; exact hq.isFullIn_left]
  have hαC : ∀ t, (α' t : E') ∈ C := fun t => by
    have := hside (mem_range_self t)
    cases side <;> exact this
  -- the arc runs along the edge
  have hij2 : ∀ x : L.stdRealization,
      (x : ι → ℝ) ∈ AbstractSimplicialComplex.closedFace ({i, j} : Finset ι) →
      (x : ι → ℝ) j ∈ Icc (0 : ℝ) 1 ∧
        ((e x : K.space) : E) = q (AffineMap.lineMap a b ((x : ι → ℝ) j)) := by
    intro x hx
    obtain ⟨⟨hpos, hsum⟩, hsupp⟩ := hx
    have hsum2 : (x : ι → ℝ) i + (x : ι → ℝ) j = 1 := by
      rw [← Finset.sum_pair hij (f := fun m => (x : ι → ℝ) m), ← hsum]
      exact Finset.sum_subset (Finset.subset_univ _) fun m _ hm => hsupp m hm
    refine ⟨⟨hpos j, by linarith [hpos i]⟩, ?_⟩
    rw [heq, ← Finset.sum_subset (Finset.subset_univ {i, j}) fun m _ hm => by
      rw [hsupp m hm, zero_smul], Finset.sum_pair hij, AffineMap.lineMap_apply_module, map_add,
      map_smul, map_smul, ha, hb]
    congr 2
    linarith
  have hseg : ∀ {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → AffineMap.lineMap a b l ∈ C := fun hl =>
    hfullC.convexHull_subset habc (by simp [insert_subset_iff, hA, hB', hC])
      (segment_subset_convexHull (by simp) (by simp)
        (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hl))
  have hval : ∀ t, q (α' t : E') = ((e (α t) : K.space) : E) := fun t =>
    congrArg Subtype.val (hqα t)
  have hrun : RunsAlong (Subtype.val ∘ α') a b := by
    refine ⟨0, 1, fun t => (α t : ι → ℝ) j, ?_, ?_, hmono.strictMonoOn _, fun t _ =>
      ⟨(hij2 _ (hαe t)).1, eq_of_mem_copy hq side (hαC t) (hseg (hij2 _ (hαe t)).1)
        ((hval t).trans (hij2 _ (hαe t)).2)⟩⟩
    · exact Subtype.mk_lt_mk.2 (by norm_num)
    · exact Subtype.mk_lt_mk.2 (by norm_num)
  have h0 : (γ 0 : E') = (α' midTime : E') := congrArg Subtype.val hγ0
  have hrev : ({d, b, a, c} : Finset E') = {d, a, b, c} := by rw [Finset.insert_comm b a]
  have hP' := isTetrahedralOrientation_pullback hq hK hX' hP
  refine ⟨fun _ ⟨ε, hε, hz⟩ => ?_, fun _ hb' ⟨ε, hε, hout⟩ => ?_⟩
  · -- a traced edge
    have hin : Enters (Subtype.val ∘ γ) a b c :=
      enters_copy hq e heq hf hij hik hjk habc ha hb hc hA hB' hC hε fun t h0 ht => by
        obtain ⟨hγC, z, hqz, hz'⟩ := hz t h0 ht
        exact ⟨by cases side <;> exact hγC, z, congrArg Subtype.val hqz, hz'⟩
    refine ⟨(mem_boundaryLeft_iff hd h4 hfree hrun h0 hin).trans hsign, ?_⟩
    refine (mem_boundaryLeft_iff (P := fun a b c d => P (q a) (q b) (q c) (q d))
      (a := b) (b := a) (c := c) (d := d) (hrev ▸ hd) (hrev ▸ h4) (fun x hx => ?_) hrun.symm
      (by simpa [symm_midTime] using h0) hin.symm).trans ?_
    · rw [Finset.insert_comm b a] at hx ⊢
      exact hfree x hx
    · rw [hP'.swap_mid d a b c ((Canon.mem_topFaces _).2 ⟨hd, h4⟩), hsign]
      cases side <;> simp
  · -- beside the rim
    have hcopy : convexHull ℝ ({a, b, c} : Set E') ⊆ A ∪ B := by
      have h := hfullC.convexHull_subset habc (by simp [insert_subset_iff, hA, hB', hC])
      simp only [Finset.coe_insert, Finset.coe_singleton] at h
      cases side
      exacts [h.trans subset_union_right, h.trans subset_union_left]
    obtain ⟨m, w, himg, hτ4, hfreeK, hinK, hopp'⟩ := exists_beside hq hK hX' hP hd h4 hfree
      hcopy (hrun.midTime_mem_openFace hab) hγ h0 hb' hε hout
    have hopp : P (q w) (q a) (q b) (q m) ↔ side = false := by
      rw [hopp', hsign]
      cases side <;> simp
    refine ⟨(mem_boundaryLeft_iff himg hτ4 hfreeK (hrun.map q) (congrArg q h0)
      hinK).trans hopp, ?_⟩
    have hrevK : ({q w, q b, q a, q m} : Finset E) = {q w, q a, q b, q m} := by
      rw [Finset.insert_comm (q b) (q a)]
    refine (mem_boundaryLeft_iff (P := P) (a := q b) (b := q a) (c := q m) (d := q w)
      (hrevK ▸ himg) (hrevK ▸ hτ4) (fun x hx => ?_) (hrun.map q).symm
      (by simpa [symm_midTime] using congrArg q h0) hinK.symm).trans ?_
    · rw [Finset.insert_comm (q b) (q a)] at hx ⊢
      exact hfreeK x hx
    · rw [hP.swap_mid (q w) (q a) (q b) (q m) ((Canon.mem_topFaces _).2 ⟨himg, hτ4⟩),
        hopp]
      cases side <;> simp

end Splitting

/-- **The left sides restrict to a subcomplex that has every face that meets it.** -/
theorem mem_boundaryLeft_subcomplex_iff {K L : SimplicialComplex ℝ E}
    (hsub : L.faces ⊆ K.faces)
    (hmem : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ L.space).Nonempty → s ∈ L.faces)
    (P : E → E → E → E → Prop) {α γ : unitInterval → E} (hα : α midTime ∈ L.space) :
    (α, γ) ∈ boundaryLeft L P ↔ (α, γ) ∈ boundaryLeft K P := by
  constructor
  · rintro ⟨a, b, c, d, hf, h4, hfree, hP, hr, h0, hin⟩
    refine ⟨a, b, c, d, hsub hf, h4, fun x hx => hfree x (hmem _ hx ⟨α midTime, ?_, hα⟩), hP, hr,
      h0, hin⟩
    exact segment_subset_convexHull (by simp) (by simp) hr.midTime_mem
  · rintro ⟨a, b, c, d, hf, h4, hfree, hP, hr, h0, hin⟩
    exact ⟨a, b, c, d, hmem _ hf ⟨α midTime,
      segment_subset_convexHull (by simp) (by simp) hr.midTime_mem, hα⟩, h4,
      fun x hx => hfree x (hsub hx), hP, hr, h0, hin⟩

/-- An orientation restricts to a subcomplex. -/
theorem IsOrientedBy.mono {K L : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hsub : L.faces ⊆ K.faces) {P : E → E → E → E → Prop} (hP : IsOrientedBy K P) :
    IsOrientedBy L P := fun hL => by
  have htop : ∀ {t : Finset E}, t ∈ Canon.topFaces hL 3 → t ∈ Canon.topFaces hK 3 := fun h =>
    (Canon.mem_topFaces _).2 ⟨hsub ((Canon.mem_topFaces _).1 h).1, ((Canon.mem_topFaces _).1 h).2⟩
  exact ⟨fun a b c d h => (hP hK).swap_fst a b c d (htop h),
    fun a b c d h => (hP hK).swap_mid a b c d (htop h),
    fun a b c d h => (hP hK).swap_last a b c d (htop h),
    fun a b c d d' h h' => (hP hK).opposite a b c d d' (htop h) (htop h')⟩

/-- A simplicial splitting pulls an orientation back. -/
theorem IsOrientedBy.pullback [FiniteDimensional ℝ E'] {K : SimplicialComplex ℝ E}
    {K' : SimplicialComplex ℝ E'} {q : E' →ₗ[ℝ] E} {S : Set E} {A B : Set E'}
    (hq : IsSimplicialSplitting K K' q S A B) (hK : K.faces.Finite)
    (hX' : IsTopologicalManifold 3 K'.space) {P : E → E → E → E → Prop} (hP : IsOrientedBy K P) :
    IsOrientedBy K' fun a b c d => P (q a) (q b) (q c) (q d) :=
  fun _ => isTetrahedralOrientation_pullback hq hK hX' (hP hK)

/-- The tetrahedra of an orientable manifold have an orientation. -/
theorem exists_isOrientedBy {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    [FiniteDimensional ℝ E] (hor : Canon.IsOrientableManifold 3 K.space) :
    ∃ P, IsOrientedBy K P := by
  rcases K.space.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · refine ⟨fun _ _ _ _ => True, fun hK => ?_⟩
    have hQ : ∀ s, s ∉ Canon.topFaces hK 3 := fun s hs => by
      obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces ((Canon.mem_topFaces _).1 hs).1
      exact he.subset (K.convexHull_subset_space ((Canon.mem_topFaces _).1 hs).1
        (subset_convexHull ℝ _ hx))
    exact ⟨fun _ _ _ _ h => absurd h (hQ _), fun _ _ _ _ h => absurd h (hQ _),
      fun _ _ _ _ h => absurd h (hQ _), fun _ _ _ _ _ h => absurd h (hQ _)⟩
  let ρ : E → K.space := fun x => if h : x ∈ K.space then ⟨x, h⟩ else ⟨x₀, hx₀⟩
  have hρ : ∀ x (h : x ∈ K.space), ρ x = ⟨x, h⟩ := fun x h => dif_pos h
  have hc : ContinuousOn ρ K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun x => (hρ x x.2).symm
  obtain ⟨P, hP⟩ := Canon.SphereTheorem.exists_tetrahedralOrientation hor hK hc fun x hx y hy h => by
    rw [hρ x hx, hρ y hy] at h
    exact congrArg Subtype.val h
  exact ⟨P, fun _ => hP⟩

end Manifold3.Pattern
