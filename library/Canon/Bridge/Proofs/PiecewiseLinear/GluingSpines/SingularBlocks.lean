/-
The blocks of the singular set of a triangulated special polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RegionDisc
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexKinds

/-!
# Blocks of the singular set

Let the singular set be a full subcomplex of a triangulated simple polyhedron.  The classes of
faces around a singular edge are its three triangles, its wings, and those around a singular
vertex answer to the arcs of the link, each of which holds two wings, on different edges.  So a
block or class is known by the wings in it, and matched singular edges, vertices and wings with
the same arcs give a piecewise affine bijection of the neighbourhoods of the singular sets.

## Main definitions and results

* `Canon.GluingSpines.IsSkeletonMatching`: matched skeletons.
* `Canon.GluingSpines.exists_singularBijection`: the bijection of the neighbourhoods.
-/

noncomputable section

open Set Geometry
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

/-- An edge in three triangles. -/
def IsSingularEdge (hK : K.faces.Finite) (e : Finset E) : Prop :=
  e ∈ K.faces ∧ e.card = 2 ∧ (trianglesAt hK e).card = 3

/-- The triangles on the singular edges. -/
def wings (hK : K.faces.Finite) : Set (Finset E) :=
  {t | ∃ e, IsSingularEdge hK e ∧ t ∈ trianglesAt hK e}

/-- The vertices in the singular set. -/
def singularVertices (hK : K.faces.Finite) : Set E :=
  {q | {q} ∈ K.faces ∧ q ∈ singularSet hK}

/-- The triangles on an edge, by membership. -/
theorem mem_trianglesAt_iff (hK : K.faces.Finite) {e t : Finset E} :
    t ∈ trianglesAt hK e ↔ t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t := by
  simp [trianglesAt, mem_topFaces, and_assoc]

/-- The vertices of a singular edge lie in the singular set. -/
theorem IsSingularEdge.coe_subset {hK : K.faces.Finite} {e : Finset E}
    (he : IsSingularEdge hK e) : ↑e ⊆ singularSet hK :=
  fun _ hv ↦ mem_biUnion (show e ∈ {e ∈ K.faces | e.card = 2 ∧ _} from he)
    (subset_convexHull ℝ _ hv)

/-- The link edges at a vertex are the triangles at it, less the vertex. -/
theorem mem_linkEdges_iff (hK : K.faces.Finite) {q : E} {f : Finset E} :
    f ∈ linkEdges hK q ↔ ∃ t ∈ K.faces, t.card = 3 ∧ q ∈ t ∧ t.erase q = f := by
  simp [linkEdges, mem_topFaces, and_assoc]

/-- A triangle at a vertex gives an edge of the link. -/
theorem erase_mem_linkEdges (hK : K.faces.Finite) {q : E} {t : Finset E} (ht : t ∈ K.faces)
    (ht3 : t.card = 3) (hq : q ∈ t) : t.erase q ∈ linkEdges hK q :=
  (mem_linkEdges_iff hK).2 ⟨t, ht, ht3, hq, rfl⟩

/-- The chains of one face give its centre. -/
theorem chainSet_singleton {c : Finset E → E} {t : Finset E} (ht : t ∈ K.faces) :
    chainSet K c {t} = {c t} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 (mem_iUnion₂.2
    ⟨{t}, ⟨⟨by simpa using ht, by simp⟩, by simp⟩, by simp⟩))
  obtain ⟨C, ⟨-, hC⟩, hxC⟩ := mem_iUnion₂.1 hx
  have hC' : C ⊆ {t} := fun σ hσ ↦ Finset.mem_singleton.2 (hC hσ)
  simpa using convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hC')) hxC

section Spine

variable {L : SimplicialComplex ℝ E} (hL : IsSpineComplex L) (hfull : IsFullSingular hL.finite)
  {c : Finset E → E} {q : E} {e e' s t u w : Finset E}

/-- A wing is a triangle of the complex. -/
theorem mem_faces_of_mem_wings (ht : t ∈ wings hL.finite) : t ∈ L.faces ∧ t.card = 3 := by
  obtain ⟨e, -, he⟩ := ht
  exact ⟨((mem_trianglesAt_iff hL.finite).1 he).1, ((mem_trianglesAt_iff hL.finite).1 he).2.1⟩

include hfull in
/-- The singular set is the subcomplex on the vertices in it. -/
theorem fullSet_singularSet : fullSet L (singularSet hL.finite) = singularSet hL.finite := by
  refine Subset.antisymm (iUnion₂_subset fun s hs ↦ hfull s hs.1 hs.2) fun y hy ↦ ?_
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨s, ⟨hs.1, fun z hz ↦ mem_biUnion hs (subset_convexHull ℝ _ hz)⟩, hys⟩

include hfull in
/-- A face in the singular set is part of a singular edge. -/
theorem exists_singularEdge_of_subset (hs : s ∈ L.faces) (hsA : ↑s ⊆ singularSet hL.finite) :
    ∃ e, IsSingularEdge hL.finite e ∧ s ⊆ e := by
  obtain ⟨z, hz⟩ := openFace_nonempty (L.nonempty_of_mem_faces hs)
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hfull s hs hsA (openFace_subset_convexHull s hz))
  exact ⟨e, he, face_subset_of_mem hs he.1 hz hze⟩

include hfull in
/-- An edge in the singular set is singular. -/
theorem isSingularEdge_of_subset (hs : s ∈ L.faces) (hs2 : s.card = 2)
    (hsA : ↑s ⊆ singularSet hL.finite) :
    IsSingularEdge hL.finite s := by
  obtain ⟨e, he, hse⟩ := exists_singularEdge_of_subset hL hfull hs hsA
  rwa [Finset.eq_of_subset_of_card_le hse (hs2 ▸ he.2.1.le)]

include hfull in
/-- No triangle lies in the singular set. -/
theorem not_subset_of_card_three (hs : s ∈ L.faces) (hs3 : s.card = 3) :
    ¬ ↑s ⊆ singularSet hL.finite := fun h ↦ by
  obtain ⟨e, he, hse⟩ := exists_singularEdge_of_subset hL hfull hs h
  have := Finset.card_le_card hse
  rw [hs3, he.2.1] at this
  omega

include hfull in
/-- A triangle on a singular edge has its other vertex off the singular set. -/
theorem mem_edge_of_mem (he : IsSingularEdge hL.finite e) (ht : t ∈ trianglesAt hL.finite e)
    (hq : q ∈ t) (hqA : q ∈ singularSet hL.finite) : q ∈ e := by
  obtain ⟨ht, ht3, het⟩ := (mem_trianglesAt_iff hL.finite).1 ht
  by_contra hqe
  have : insert q e = t := Finset.eq_of_subset_of_card_le (Finset.insert_subset hq het)
    (by rw [Finset.card_insert_of_notMem hqe, he.2.1, ht3])
  refine not_subset_of_card_three hL hfull ht ht3 ?_
  rw [← this, Finset.coe_insert]
  exact insert_subset hqA he.coe_subset

include hfull in
/-- A wing has one singular edge. -/
theorem singularEdge_unique (he : IsSingularEdge hL.finite e) (ht : t ∈ trianglesAt hL.finite e)
    (he' : IsSingularEdge hL.finite e') (het : e' ⊆ t) : e' = e :=
  Finset.eq_of_subset_of_card_le
    (fun _ hv ↦ mem_edge_of_mem hL hfull he ht (het hv) (he'.coe_subset hv))
    (by rw [he.2.1, he'.2.1])

include hfull in
/-- Two singular vertices of two wings on different edges are equal. -/
theorem eq_of_mem_two_edges (he : IsSingularEdge hL.finite e)
    (ht : t ∈ trianglesAt hL.finite e) (he' : IsSingularEdge hL.finite e')
    (hu : u ∈ trianglesAt hL.finite e') (hne : e ≠ e') {p : E} (hq : q ∈ singularVertices hL.finite)
    (hp : p ∈ singularVertices hL.finite) (hqt : q ∈ t) (hpt : p ∈ t) (hqu : q ∈ u)
    (hpu : p ∈ u) : p = q := by
  by_contra hpq
  have key : ∀ {d r}, IsSingularEdge hL.finite d → r ∈ trianglesAt hL.finite d → q ∈ r → p ∈ r →
      {p, q} = d := fun {d r} hd hr hqr hpr ↦ Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (mem_edge_of_mem hL hfull hd hr hpr hp.2)
      (Finset.singleton_subset_iff.2 (mem_edge_of_mem hL hfull hd hr hqr hq.2)))
    (by rw [hd.2.1, Finset.card_pair hpq])
  exact hne ((key he ht hqt hpt).symm.trans (key he' hu hqu hpu))

/-- An end of a singular edge is a singular vertex. -/
theorem mem_singularVertices (he : IsSingularEdge hL.finite e) (hq : q ∈ e) :
    q ∈ singularVertices hL.finite :=
  ⟨L.down_closed he.1 (Finset.singleton_subset_iff.2 hq) (Finset.singleton_nonempty q),
    he.coe_subset hq⟩

/-- The branch vertices of a link give the singular edges. -/
theorem mem_branchVertices_iff {a : E} (hq : {q} ∈ L.faces) :
    a ∈ branchVertices (linkEdges hL.finite q) ↔ a ≠ q ∧ IsSingularEdge hL.finite {q, a} := by
  obtain ⟨n, hn⟩ := hL.link q hq
  constructor
  · intro ha
    obtain ⟨f, hf, haf⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 ha).1
    obtain ⟨t, ht, -, hqt, rfl⟩ := (mem_linkEdges_iff hL.finite).1 hf
    obtain ⟨haq, hat⟩ := Finset.mem_erase.1 haf
    refine ⟨haq, L.down_closed ht (by simp [Finset.insert_subset_iff, hqt, hat])
      (Finset.insert_nonempty _ _), Finset.card_pair haq.symm, ?_⟩
    rw [← card_filter_linkEdges hL.finite haq, hn.branch_three a ha]
  · rintro ⟨haq, he⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [he.2.2]; norm_num :
      0 < (trianglesAt hL.finite {q, a}).card)
    obtain ⟨ht, ht3, hsub⟩ := (mem_trianglesAt_iff hL.finite).1 ht
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t.erase q,
      erase_mem_linkEdges hL.finite ht ht3 hsub.1, Finset.mem_erase.2 ⟨haq, hsub.2⟩⟩, ?_⟩
    rw [card_filter_linkEdges hL.finite haq, he.2.2]
    norm_num

include hfull in
/-- A singular vertex has a branched link and two singular edges. -/
theorem exists_two_edges (hq : q ∈ singularVertices hL.finite) :
    ∃ n, n ≠ 0 ∧ IsSpineLink (linkEdges hL.finite q) n ∧ ∃ e₁ e₂, IsSingularEdge hL.finite e₁ ∧
      IsSingularEdge hL.finite e₂ ∧ q ∈ e₁ ∧ q ∈ e₂ ∧ e₁ ≠ e₂ := by
  obtain ⟨n, hn⟩ := hL.link q hq.1
  obtain ⟨e, he, hqe⟩ := exists_singularEdge_of_subset hL hfull hq.1 (by simpa using hq.2)
  rw [Finset.singleton_subset_iff] at hqe
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (e.erase q).card = 1 by
    rw [Finset.card_erase_of_mem hqe, he.2.1])
  have hea : ({q, a} : Finset E) = e := by rw [← Finset.insert_erase hqe, ha]
  have haq : a ≠ q := Finset.ne_of_mem_erase (ha ▸ Finset.mem_singleton_self a)
  have hab := (mem_branchVertices_iff hL hq.1).2 ⟨haq, hea.symm ▸ he⟩
  have hpos := Finset.card_pos.2 ⟨a, hab⟩
  rw [hn.card_branch] at hpos
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne
    (show 1 < (branchVertices (linkEdges hL.finite q)).card by
      rw [hn.card_branch]; rcases hn.count with h | h | h <;> omega) a
  obtain ⟨hbq, hbe⟩ := (mem_branchVertices_iff hL hq.1).1 hb
  refine ⟨n, hpos.ne', hn, e, {q, b}, he, hbe, hqe, Finset.mem_insert_self q _, fun h ↦ ?_⟩
  have hmem : b ∈ ({q, a} : Finset E) := by rw [hea, h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.elim hbq hba

/-- The class of a triangle around a singular edge is the triangle. -/
theorem outerClass_edge (he : IsSingularEdge hL.finite e) {σ : Finset E}
    (hσ : IsOuterAt L (singularSet hL.finite) e σ) :
    σ ∈ trianglesAt hL.finite e ∧ outerClass L (singularSet hL.finite) e σ = {σ} := by
  have hcard : ∀ τ, IsOuterAt L (singularSet hL.finite) e τ → τ.card = 3 := fun τ hτ ↦ by
    have h1 := Finset.card_le_card hτ.2.1
    have h2 := hL.card_le τ hτ.1
    rw [he.2.1] at h1
    refine le_antisymm h2 (Nat.succ_le_of_lt (lt_of_le_of_ne h1 fun h ↦ hτ.2.2 ?_))
    rw [← Finset.eq_of_subset_of_card_le hτ.2.1 (by rw [he.2.1, h])]
    exact he.coe_subset
  refine ⟨(mem_trianglesAt_iff hL.finite).2 ⟨hσ.1, hcard σ hσ, hσ.2.1⟩,
    Subset.antisymm (fun τ hτ ↦ ?_) (singleton_subset_iff.2 .refl)⟩
  induction hτ with
  | refl => exact mem_singleton σ
  | @tail ρ τ _ h ih =>
    obtain rfl : ρ = σ := ih
    rcases h.2.2 with h' | h'
    · exact (Finset.eq_of_subset_of_card_le h' (by rw [hcard _ h.1, hcard _ h.2.1])).symm
    · exact Finset.eq_of_subset_of_card_le h' (by rw [hcard _ h.1, hcard _ h.2.1])

include hfull in
/-- A triangle at a vertex is outside the singular set. -/
theorem isOuterAt_triangle (ht : t ∈ L.faces) (ht3 : t.card = 3) (hqt : q ∈ t) :
    IsOuterAt L (singularSet hL.finite) {q} t :=
  ⟨ht, Finset.singleton_subset_iff.2 hqt, not_subset_of_card_three hL hfull ht ht3⟩

include hfull in
/-- Two triangles at a singular vertex are in one class exactly when they are on one arc. -/
theorem mem_outerClass_iff_arcLinked (hq : q ∈ singularVertices hL.finite) (ht : t ∈ L.faces)
    (ht3 : t.card = 3) (hqt : q ∈ t) :
    u ∈ outerClass L (singularSet hL.finite) {q} t ∧ u.card = 3 ↔ u ∈ L.faces ∧ u.card = 3 ∧ q ∈ u ∧
      ArcLinked (linkEdges hL.finite q) (t.erase q) (u.erase q) := by
  constructor
  · rintro ⟨hu, hu3⟩
    have hout := isOuterAt_of_mem (isOuterAt_triangle hL hfull ht ht3 hqt) hu
    refine ⟨hout.1, hu3, Finset.singleton_subset_iff.1 hout.2.1, ?_⟩
    suffices ∀ σ ∈ outerClass L (singularSet hL.finite) {q} t, ∀ v ∈ L.faces, v.card = 3 → σ ⊆ v →
        ArcLinked (linkEdges hL.finite q) (t.erase q) (v.erase q) from
      this u hu u hout.1 hu3 subset_rfl
    intro σ hσ
    induction hσ with
    | refl =>
      intro v _ hv3 htv
      rw [Finset.eq_of_subset_of_card_le htv (ht3 ▸ hv3.le)]
    | @tail ρ σ _ h ih =>
      intro v hv hv3 hσv
      rcases h.2.2 with h' | h'
      · exact ih v hv hv3 (h'.trans hσv)
      rcases eq_or_ne σ ρ with rfl | hne
      · exact ih v hv hv3 hσv
      have hqσ : q ∈ σ := Finset.singleton_subset_iff.1 h.2.1.2.1
      have hlt := Finset.card_lt_card (h'.ssubset_of_ne hne)
      have hρle := hL.card_le ρ h.1.1
      have hσ2 : σ.card = 2 := by
        refine le_antisymm (by omega) (Nat.lt_of_le_of_ne
          (Finset.card_pos.2 ⟨q, hqσ⟩) fun h1 ↦ h.2.1.2.2 ?_)
        rw [← Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hqσ)
          (by rw [← h1, Finset.card_singleton])]
        simpa using hq.2
      have hρ3 : ρ.card = 3 := by omega
      have hρv := ih ρ h.1.1 hρ3 subset_rfl
      obtain ⟨x, hx, hxA⟩ := Set.not_subset.1 h.2.1.2.2
      have hxq : x ≠ q := fun e ↦ hxA (e ▸ hq.2)
      have hsig : ({q, x} : Finset E) = σ := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hqσ (Finset.singleton_subset_iff.2 hx))
        (by rw [hσ2, Finset.card_pair hxq.symm])
      refine hρv.tail ⟨erase_mem_linkEdges hL.finite h.1.1 hρ3 (h' hqσ),
        erase_mem_linkEdges hL.finite hv hv3 (hσv hqσ), x, Finset.mem_erase.2 ⟨hxq, h' hx⟩,
        Finset.mem_erase.2 ⟨hxq, hσv hx⟩, ?_⟩
      rw [card_filter_linkEdges hL.finite hxq, hsig]
      exact card_trianglesAt_eq_two hL h.2.1.1 hσ2 hx hxA
  · rintro ⟨huL, hu3, hqu, hlink⟩
    refine ⟨?_, hu3⟩
    suffices ∀ f, ArcLinked (linkEdges hL.finite q) (t.erase q) f →
        ∀ v ∈ L.faces, v.card = 3 → q ∈ v → v.erase q = f →
          v ∈ outerClass L (singularSet hL.finite) {q} t from
      this _ hlink u huL hu3 hqu rfl
    intro f hf
    induction hf with
    | refl =>
      intro v _ _ hqv h
      rw [← Finset.insert_erase hqv, h, Finset.insert_erase hqt]
      exact .refl
    | @tail f g _ h ih =>
      intro v hv hv3 hqv hvg
      obtain ⟨hfΓ, -, x, hxf, hxg, hd⟩ := h
      obtain ⟨r, hr, hr3, hqr, rfl⟩ := (mem_linkEdges_iff hL.finite).1 hfΓ
      obtain ⟨hxq, hxr⟩ := Finset.mem_erase.1 hxf
      have hxv : x ∈ v := Finset.mem_of_mem_erase (hvg ▸ hxg)
      have hedge : ({q, x} : Finset E) ∈ L.faces := L.down_closed hr
        (by simp [Finset.insert_subset_iff, hqr, hxr]) (Finset.insert_nonempty _ _)
      have hout : IsOuterAt L (singularSet hL.finite) {q} {q, x} := ⟨hedge, by simp, fun hsub ↦ by
        have := (isSingularEdge_of_subset hL hfull hedge (Finset.card_pair hxq.symm) hsub).2.2
        rw [← card_filter_linkEdges hL.finite hxq, hd] at this
        omega⟩
      exact ((ih r hr hr3 hqr rfl).tail ⟨isOuterAt_triangle hL hfull hr hr3 hqr, hout,
        .inr (by simp [Finset.insert_subset_iff, hqr, hxr])⟩).tail ⟨hout,
          isOuterAt_triangle hL hfull hv hv3 hqv,
          .inl (by simp [Finset.insert_subset_iff, hqv, hxv])⟩

include hfull in
/-- The wings of a class at a vertex are those on its arc. -/
theorem mem_class_wings_iff (hq : q ∈ singularVertices hL.finite) (ht : t ∈ wings hL.finite)
    (hqt : q ∈ t) :
    w ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite ↔ w ∈ wings hL.finite ∧ q ∈ w ∧
      ArcLinked (linkEdges hL.finite q) (t.erase q) (w.erase q) := by
  obtain ⟨htL, ht3⟩ := mem_faces_of_mem_wings hL ht
  have key := mem_outerClass_iff_arcLinked hL hfull hq htL ht3 hqt (u := w)
  refine ⟨fun ⟨hw, hwW⟩ ↦ ⟨hwW, ?_⟩, fun ⟨hwW, h⟩ ↦ ⟨?_, hwW⟩⟩
  · exact (key.1 ⟨hw, (mem_faces_of_mem_wings hL hwW).2⟩).2.2
  · exact (key.2 ⟨(mem_faces_of_mem_wings hL hwW).1, (mem_faces_of_mem_wings hL hwW).2, h⟩).1

include hfull in
/-- An arc at a singular vertex holds two wings, on different edges. -/
theorem exists_other_wing (hq : q ∈ singularVertices hL.finite) (ht : t ∈ wings hL.finite)
    (hqt : q ∈ t) :
    ∃ u d d', outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite = {t, u} ∧ q ∈ u ∧
      IsSingularEdge hL.finite d ∧ IsSingularEdge hL.finite d' ∧ t ∈ trianglesAt hL.finite d ∧
      u ∈ trianglesAt hL.finite d' ∧ d ≠ d' := by
  obtain ⟨n, hn0, hn, -⟩ := exists_two_edges hL hfull hq
  -- a wing at the vertex has a branch vertex opposite
  have hend : ∀ {r}, r ∈ wings hL.finite → q ∈ r → ∃ a, a ∈ r.erase q ∧
      a ∈ branchVertices (linkEdges hL.finite q) ∧ IsSingularEdge hL.finite {q, a} ∧
      r ∈ trianglesAt hL.finite {q, a} := fun {r} hr hqr ↦ by
    obtain ⟨d, hd, hrd⟩ := hr
    have hqd := mem_edge_of_mem hL hfull hd hrd hqr hq.2
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (d.erase q).card = 1 by
      rw [Finset.card_erase_of_mem hqd, hd.2.1])
    obtain ⟨haq, had⟩ := Finset.mem_erase.1 (ha ▸ Finset.mem_singleton_self a : a ∈ d.erase q)
    have hda : ({q, a} : Finset E) = d := by rw [← Finset.insert_erase hqd, ha]
    subst hda
    exact ⟨a, Finset.mem_erase.2 ⟨haq, ((mem_trianglesAt_iff hL.finite).1 hrd).2.2 had⟩,
      (mem_branchVertices_iff hL hq.1).2 ⟨haq, hd⟩, hd, hrd⟩
  obtain ⟨htL, ht3⟩ := mem_faces_of_mem_wings hL ht
  have htΓ := erase_mem_linkEdges hL.finite htL ht3 hqt
  obtain ⟨a, hat, ha, hda, hta⟩ := hend ht hqt
  have haA : a ∈ arcEnds (linkEdges hL.finite q) (t.erase q) := mem_arcEnds_of_mem ha hat
  obtain ⟨p, r, hpr, hends⟩ := hn.ends hn0 _ htΓ
  obtain ⟨b, hba, hab⟩ : ∃ b, b ≠ a ∧
      arcEnds (linkEdges hL.finite q) (t.erase q) = {a, b} := by
    rw [hends] at haA
    rcases haA with rfl | rfl
    · exact ⟨r, hpr.symm, hends⟩
    · exact ⟨p, hpr, by rw [hends, pair_comm]⟩
  obtain ⟨hb, f, hf, hbf⟩ : b ∈ arcEnds (linkEdges hL.finite q) (t.erase q) := by simp [hab]
  obtain ⟨u, huL, hu3, hqu, rfl⟩ := (mem_linkEdges_iff hL.finite).1 (ArcLinked.mem hf htΓ)
  obtain ⟨hbq, hdb⟩ := (mem_branchVertices_iff hL hq.1).1 hb
  obtain ⟨-, hbu⟩ := Finset.mem_erase.1 hbf
  have hub : u ∈ trianglesAt hL.finite {q, b} := (mem_trianglesAt_iff hL.finite).2
    ⟨huL, hu3, by simp [Finset.insert_subset_iff, hqu, hbu]⟩
  have hne : ({q, a} : Finset E) ≠ {q, b} := fun h ↦ by
    have := (Finset.ext_iff.1 h b).2 (by simp)
    simp [hba, hbq] at this
  refine ⟨u, {q, a}, {q, b}, ?_, hqu, hda, hdb, hta, hub, hne⟩
  ext w
  rw [mem_class_wings_iff hL hfull hq ht hqt, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hwW, hqw, hlink⟩ ↦ ?_, ?_⟩
  · obtain ⟨hwL, hw3⟩ := mem_faces_of_mem_wings hL hwW
    have hwΓ := erase_mem_linkEdges hL.finite hwL hw3 hqw
    obtain ⟨d, hdw, hd, -, -⟩ := hend hwW hqw
    have : d ∈ arcEnds (linkEdges hL.finite q) (t.erase q) :=
      ⟨hd, w.erase q, hlink, hdw⟩
    rw [hab] at this
    have heq : ∀ {v}, q ∈ v → w.erase q = v.erase q → w = v := fun {v} hv h ↦ by
      rw [← Finset.insert_erase hqw, h, Finset.insert_erase hv]
    rcases this with rfl | rfl
    · exact .inl (heq hqt (hn.eq_of_linked_at hn0 ha hwΓ hdw hat (ArcLinked.symm hlink)))
    · exact .inr (heq hqu (hn.eq_of_linked_at hn0 hb hwΓ hdw hbf
        ((ArcLinked.symm hlink).trans hf)))
  · rintro (rfl | rfl)
    exacts [⟨ht, hqt, .refl⟩, ⟨⟨_, hdb, hub⟩, hqu, hf⟩]

include hfull in
/-- Each class around a singular vertex holds a wing. -/
theorem exists_wing_outerClass (hq : q ∈ singularVertices hL.finite) {σ : Finset E}
    (hσ : IsOuterAt L (singularSet hL.finite) {q} σ) :
    ∃ t ∈ wings hL.finite, q ∈ t ∧
      outerClass L (singularSet hL.finite) {q} t = outerClass L (singularSet hL.finite) {q} σ := by
  obtain ⟨n, hn0, hn, -⟩ := exists_two_edges hL hfull hq
  obtain ⟨r, hr, hσr, hr3⟩ := hL.exists_triangle σ hσ.1
  have hqr : q ∈ r := hσr (Finset.singleton_subset_iff.1 hσ.2.1)
  have hrσ : r ∈ outerClass L (singularSet hL.finite) {q} σ :=
    .single ⟨hσ, isOuterAt_triangle hL hfull hr hr3 hqr, .inl hσr⟩
  have hrΓ := erase_mem_linkEdges hL.finite hr hr3 hqr
  obtain ⟨a, b, -, hab⟩ := hn.ends hn0 _ hrΓ
  obtain ⟨ha, f, hf, haf⟩ : a ∈ arcEnds (linkEdges hL.finite q) (r.erase q) := by simp [hab]
  obtain ⟨t, ht, ht3, hqt, rfl⟩ := (mem_linkEdges_iff hL.finite).1 (ArcLinked.mem hf hrΓ)
  have htr := ((mem_outerClass_iff_arcLinked hL hfull hq hr hr3 hqr).2 ⟨ht, ht3, hqt, hf⟩).1
  refine ⟨t, ⟨{q, a}, ((mem_branchVertices_iff hL hq.1).1 ha).2,
    (mem_trianglesAt_iff hL.finite).2 ⟨ht, ht3, ?_⟩⟩, hqt, ?_⟩
  · simp [Finset.insert_subset_iff, hqt, Finset.mem_of_mem_erase haf]
  · rw [outerClass_eq htr, outerClass_eq hrσ]

include hfull in
/-- A class around a singular vertex is an arc from one of its wings to the other. -/
theorem isPLCell_chainSet_class (hc : IsCentreMap L c) (hq : q ∈ singularVertices hL.finite)
    (ht : t ∈ wings hL.finite) (hqt : q ∈ t)
    (hkey : outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite = {t, u}) :
    IsPLCell 0 (chainSet L c (outerClass L (singularSet hL.finite) {q} t)) {c t, c u} := by
  classical
  obtain ⟨htL, ht3⟩ := mem_faces_of_mem_wings hL ht
  set R := outerClass L (singularSet hL.finite) {q} t
  have hout : ∀ σ ∈ R, IsOuterAt L (singularSet hL.finite) {q} σ := fun σ hσ ↦
    isOuterAt_of_mem (isOuterAt_triangle hL hfull htL ht3 hqt) hσ
  have hsize : ∀ σ ∈ R, σ.card = 2 ∨ σ.card = 3 := fun σ hσ ↦ by
    obtain ⟨hσL, hqσ, hσA⟩ := hout σ hσ
    have := hL.card_le σ hσL
    have h1 : σ.card ≠ 1 := fun h ↦ hσA (by
      rw [← Finset.eq_of_subset_of_card_le hqσ (by rw [h, Finset.card_singleton])]
      simpa using hq.2)
    have := (L.nonempty_of_mem_faces hσL).card_pos
    omega
  -- the faces of the class around one of them are in it
  have hclass : ∀ σ ∈ R, ∀ τ, IsOuterAt L (singularSet hL.finite) {q} τ → (σ ⊆ τ ∨ τ ⊆ σ) → τ ∈ R :=
    fun σ hσ τ hτ h ↦ Relation.ReflTransGen.tail hσ ⟨hout σ hσ, hτ, h⟩
  set P := (hL.finite.toFinset ×ˢ hL.finite.toFinset).filter fun p : Finset E × Finset E ↦
    p.1 ∈ R ∧ p.2 ∈ R ∧ p.1.card = 2 ∧ p.2.card = 3 ∧ p.1 ⊆ p.2
  have hP : ∀ {p}, p ∈ P ↔ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1.card = 2 ∧ p.2.card = 3 ∧ p.1 ⊆ p.2 :=
    fun {p} ↦ ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hL.finite.mem_toFinset.2 (hout _ h.1).1,
        hL.finite.mem_toFinset.2 (hout _ h.2.1).1⟩, h⟩⟩
  set Z := P.image fun p ↦ ({c p.1, c p.2} : Finset E)
  have hinj : ∀ {σ τ}, σ ∈ R → τ ∈ R → c σ = c τ → σ = τ := fun {σ τ} h h' he ↦
    hc.injOn (hout σ h).1 (hout τ h').1 he
  have hZinj : InjOn (fun p : Finset E × Finset E ↦ ({c p.1, c p.2} : Finset E)) P := by
    intro p hp p' hp' h
    obtain ⟨h1, h2, h12, h23, -⟩ := hP.1 hp
    obtain ⟨h1', h2', h12', h23', -⟩ := hP.1 hp'
    have e1 : c p.1 ∈ ({c p'.1, c p'.2} : Finset E) :=
      (Finset.ext_iff.1 h _).1 (by simp)
    have e2 : c p.2 ∈ ({c p'.1, c p'.2} : Finset E) :=
      (Finset.ext_iff.1 h _).1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2
    refine Prod.ext ?_ ?_
    · exact e1.elim (hinj h1 h1') fun e ↦ absurd (congrArg Finset.card (hinj h1 h2' e)) (by omega)
    · exact e2.elim (fun e ↦ absurd (congrArg Finset.card (hinj h2 h1' e)) (by omega)) (hinj h2 h2')
  have hdeg : ∀ x, (Z.filter (x ∈ ·)).card = (P.filter fun p ↦ x = c p.1 ∨ x = c p.2).card := by
    intro x
    rw [Finset.filter_image, Finset.card_image_of_injOn (hZinj.mono fun p hp ↦
      (Finset.mem_filter.1 hp).1)]
    exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ by simp)
  have hpair : ∀ {σ}, σ ∈ R → σ.card = 3 → ∀ x ∈ σ.erase q, x ∉ singularSet hL.finite →
      (({q, x} : Finset E), σ) ∈ P := fun {σ} hσ hσ3 x hx hxA ↦ by
    obtain ⟨hxq, hxσ⟩ := Finset.mem_erase.1 hx
    have hsub : ({q, x} : Finset E) ⊆ σ := Finset.insert_subset
      (Finset.singleton_subset_iff.1 (hout σ hσ).2.1) (Finset.singleton_subset_iff.2 hxσ)
    have hxout : IsOuterAt L (singularSet hL.finite) {q} {q, x} :=
      ⟨L.down_closed (hout σ hσ).1 hsub (Finset.insert_nonempty _ _), by simp,
        fun h ↦ hxA (h (by simp))⟩
    exact hP.2 ⟨hclass σ hσ _ hxout (.inr hsub), hσ, Finset.card_pair hxq.symm, hσ3, hsub⟩
  -- the triangles at an edge and the edges of a triangle
  have hdeg2 : ∀ {σ}, σ ∈ R → σ.card = 2 → (Z.filter (c σ ∈ ·)).card = 2 := fun {σ} hσ hσ2 ↦ by
    obtain ⟨hσL, hqσ, hσA⟩ := hout σ hσ
    obtain ⟨x, hx, hxA⟩ := Set.not_subset.1 hσA
    rw [hdeg, ← card_trianglesAt_eq_two hL hσL hσ2 hx hxA]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p hp p' hp' h ↦ ?_) fun r hr ↦ ?_
    · obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, h12, h23, hsub⟩ := hP.1 hp
      have he := hx.resolve_right fun e ↦ absurd (congrArg Finset.card (hinj hσ h2 e)) (by omega)
      exact (mem_trianglesAt_iff hL.finite).2 ⟨(hout _ h2).1, h23, hinj hσ h1 he ▸ hsub⟩
    · have key : ∀ {p}, p ∈ P.filter (fun p ↦ c σ = c p.1 ∨ c σ = c p.2) → σ = p.1 := by
        intro p hp
        obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2, h12, h23, -⟩ := hP.1 hp
        exact hinj hσ h1 (hx.resolve_right fun e ↦
          absurd (congrArg Finset.card (hinj hσ h2 e)) (by omega))
      exact Prod.ext ((key hp).symm.trans (key hp')) h
    · obtain ⟨hrL, hr3, hσr⟩ := (mem_trianglesAt_iff hL.finite).1 hr
      have hrR := hclass σ hσ r (isOuterAt_triangle hL hfull hrL hr3
        (hσr (Finset.singleton_subset_iff.1 hqσ))) (.inl hσr)
      exact ⟨(σ, r), Finset.mem_filter.2 ⟨hP.2 ⟨hσ, hrR, hσ2, hr3, hσr⟩, .inl rfl⟩, rfl⟩
  have hdeg3 : ∀ {σ}, σ ∈ R → σ.card = 3 →
      (Z.filter (c σ ∈ ·)).card = ((σ.erase q).filter (· ∉ singularSet hL.finite)).card :=
    fun {σ} hσ hσ3 ↦ by
    rw [hdeg]
    symm
    refine Finset.card_bij (fun x _ ↦ (({q, x} : Finset E), σ)) (fun x hx ↦ ?_)
      (fun x hx x' hx' h ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨hx, hxA⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hpair hσ hσ3 x hx hxA, .inr rfl⟩
    · have : x ∈ ({q, x'} : Finset E) := (Finset.ext_iff.1 (Prod.ext_iff.1 h).1 x).1 (by simp)
      exact (Finset.mem_insert.1 this).elim
        (fun e ↦ absurd e (Finset.ne_of_mem_erase (Finset.mem_filter.1 hx).1))
        Finset.mem_singleton.1
    · obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, h12, h23, hsub⟩ := hP.1 hp
      obtain rfl : σ = p.2 := hinj hσ h2
        (hx.resolve_left fun e ↦ absurd (congrArg Finset.card (hinj hσ h1 e)) (by omega))
      obtain ⟨x, hx1, hxA⟩ := Set.not_subset.1 (hout _ h1).2.2
      have hxq : x ≠ q := fun e ↦ hxA (e ▸ hq.2)
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hxq, hsub hx1⟩, hxA⟩, Prod.ext ?_ rfl⟩
      exact Finset.eq_of_subset_of_card_le (Finset.insert_subset
        (Finset.singleton_subset_iff.1 (hout _ h1).2.1) (Finset.singleton_subset_iff.2 hx1))
        (by rw [h12, Finset.card_pair hxq.symm])
  have hwing : ∀ {σ}, σ ∈ R → σ.card = 3 →
      (((σ.erase q).filter (· ∉ singularSet hL.finite)).card = 1 ↔ σ ∈ wings hL.finite) :=
    fun {σ} hσ hσ3 ↦ by
    obtain ⟨hσL, hqσ, hσA⟩ := hout σ hσ
    rw [Finset.singleton_subset_iff] at hqσ
    obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1 (show (σ.erase q).card = 2 by
      rw [Finset.card_erase_of_mem hqσ, hσ3])
    have hσe : σ = {q, x, y} := by rw [← Finset.insert_erase hqσ, hxy']
    have hxq : x ≠ q := Finset.ne_of_mem_erase (show x ∈ σ.erase q by simp [hxy'])
    have hyq : y ≠ q := Finset.ne_of_mem_erase (show y ∈ σ.erase q by simp [hxy'])
    have hedge : ∀ z ∈ σ.erase q, z ∈ singularSet hL.finite → σ ∈ wings hL.finite :=
      fun z hz hzA ↦ by
      obtain ⟨hzq, hzσ⟩ := Finset.mem_erase.1 hz
      have hsub : ({q, z} : Finset E) ⊆ σ := by simp [Finset.insert_subset_iff, hqσ, hzσ]
      refine ⟨{q, z}, isSingularEdge_of_subset hL hfull
        (L.down_closed hσL hsub (Finset.insert_nonempty _ _)) (Finset.card_pair hzq.symm) ?_,
        (mem_trianglesAt_iff hL.finite).2 ⟨hσL, hσ3, hsub⟩⟩
      simp [Set.insert_subset_iff, hq.2, hzA]
    rw [hxy', Finset.filter_insert, Finset.filter_singleton]
    by_cases hx : x ∈ singularSet hL.finite <;> by_cases hy : y ∈ singularSet hL.finite
    · exact absurd (by simp [hσe, Set.insert_subset_iff, hq.2, hx, hy]) hσA
    · simpa [hx, hy] using hedge x (by simp [hxy']) hx
    · simpa [hx, hy] using hedge y (by simp [hxy']) hy
    · simp only [hx, hy, not_false_iff, if_true, Finset.card_pair hxy]
      refine iff_of_false (by norm_num) fun ⟨d, hd, hσd⟩ ↦ ?_
      obtain ⟨z, hz, hzq⟩ := Finset.exists_mem_ne (show 1 < d.card by rw [hd.2.1]; norm_num) q
      have hzσ := ((mem_trianglesAt_iff hL.finite).1 hσd).2.2 hz
      rw [hσe] at hzσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzσ
      rcases hzσ with rfl | rfl | rfl
      exacts [hzq rfl, hx (hd.coe_subset hz), hy (hd.coe_subset hz)]
  have hcentres : ∀ {x}, (Z.filter (x ∈ ·)).card ≠ 0 → ∃ σ ∈ R, x = c σ := fun {x} h ↦ by
    rw [hdeg] at h
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    obtain ⟨hp, hx⟩ := Finset.mem_filter.1 hp
    exact hx.elim (fun e ↦ ⟨_, (hP.1 hp).1, e⟩) fun e ↦ ⟨_, (hP.1 hp).2.1, e⟩
  have hZfaces : ∀ d ∈ Z, d ∈ (derived L c hc).faces ∧ d.card = 2 := fun d hd ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h12, h23, hsub⟩ := hP.1 hp
    exact ⟨pair_mem_derived (hout _ h1).1 (hout _ h2).1 (.inl hsub),
      Finset.card_pair fun e ↦ absurd (congrArg Finset.card (hinj h1 h2 e)) (by omega)⟩
  have hle : ∀ x, (Z.filter (x ∈ ·)).card ≤ 2 := fun x ↦ by
    by_contra! h
    obtain ⟨σ, hσ, rfl⟩ := hcentres (x := x) (by omega)
    rcases hsize σ hσ with hσ2 | hσ3
    · rw [hdeg2 hσ hσ2] at h
      omega
    · rw [hdeg3 hσ hσ3] at h
      have := (Finset.card_filter_le (σ.erase q) (· ∉ singularSet hL.finite)).trans_eq
        (Finset.card_erase_of_mem (Finset.singleton_subset_iff.1 (hout σ hσ).2.1))
      omega
  have hstart : (Z.filter (c t ∈ ·)).card = 1 := by
    rw [hdeg3 .refl ht3]
    exact (hwing .refl ht3).2 ht
  have hreach : ∀ σ ∈ R, Relation.ReflTransGen (EdgeLinked Z) (c t) (c σ) := fun σ hσ ↦ by
    induction hσ with
    | refl => exact .refl
    | @tail ρ σ hρ h ih =>
      rcases eq_or_ne ρ σ with rfl | hne
      · exact ih
      have hσR : σ ∈ R := Relation.ReflTransGen.tail hρ h
      refine ih.tail ?_
      have step : ∀ {a b}, a ∈ R → b ∈ R → a ⊆ b → a ≠ b → ({c a, c b} : Finset E) ∈ Z :=
        fun {a b} ha hb hab hne ↦ by
          have hlt := Finset.card_lt_card (hab.ssubset_of_ne hne)
          refine Finset.mem_image.2 ⟨(a, b), hP.2 ⟨ha, hb, ?_, ?_, hab⟩, rfl⟩ <;>
            rcases hsize a ha with h1 | h1 <;> rcases hsize b hb with h2 | h2 <;> omega
      rcases h.2.2 with h' | h'
      · exact ⟨_, step hρ hσR h' hne, by simp, by simp⟩
      · exact ⟨_, step hσR hρ h' hne.symm, by simp, by simp⟩
  have hcell := isPLCell_of_path hZfaces hle hstart fun d hd x hx ↦ by
    obtain ⟨σ, hσ, rfl⟩ := hcentres (x := x)
      (Finset.card_pos.2 ⟨d, Finset.mem_filter.2 ⟨hd, hx⟩⟩).ne'
    exact hreach σ hσ
  have hends : {x | (Z.filter (x ∈ ·)).card = 1} = {c t, c u} := by
    rw [← image_pair, ← hkey]
    ext x
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := hcentres (x := x) (by
        rw [show (Z.filter (x ∈ ·)).card = 1 from h]; norm_num)
      rcases hsize σ hσ with hσ2 | hσ3
      · exact absurd ((hdeg2 hσ hσ2).symm.trans h) (by norm_num)
      · exact ⟨σ, ⟨hσ, (hwing hσ hσ3).1 ((hdeg3 hσ hσ3).symm.trans h)⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, hσW⟩, rfl⟩
      have hσ3 := (mem_faces_of_mem_wings hL hσW).2
      exact (hdeg3 hσ hσ3).trans ((hwing hσ hσ3).2 hσW)
  rw [hends] at hcell
  convert hcell using 1
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun d hd x hx ↦ ?_)
  · obtain ⟨C, ⟨hC, hCR⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨τ, hτ, hle⟩ := hC.exists_top hne
    obtain ⟨p, hp, hsub⟩ : ∃ p ∈ P, C ⊆ {p.1, p.2} := by
      rcases hsize τ (hCR hτ) with hτ2 | hτ3
      · obtain ⟨r, hr, hτr, hr3⟩ := hL.exists_triangle τ (hC.1 τ hτ)
        refine ⟨(τ, r), hP.2 ⟨hCR hτ, hclass τ (hCR hτ) r (isOuterAt_triangle hL hfull hr hr3
          (hτr (Finset.singleton_subset_iff.1 (hout τ (hCR hτ)).2.1))) (.inl hτr), hτ2, hr3, hτr⟩,
          fun σ hσ ↦ ?_⟩
        rw [Finset.eq_of_subset_of_card_le (hle σ hσ)
          (by rcases hsize σ (hCR hσ) with h | h <;> omega)]
        exact Finset.mem_insert_self _ _
      · by_cases h : ∃ σ ∈ C, σ.card = 2
        · obtain ⟨σ, hσ, hσ2⟩ := h
          refine ⟨(σ, τ), hP.2 ⟨hCR hσ, hCR hτ, hσ2, hτ3, hle σ hσ⟩, fun ρ hρ ↦ ?_⟩
          rcases hsize ρ (hCR hρ) with h2 | h3
          · rw [eq_of_card_eq hC hρ hσ (h2.trans hσ2.symm)]
            exact Finset.mem_insert_self _ _
          · rw [eq_of_card_eq hC hρ hτ (h3.trans hτ3.symm)]
            simp
        · obtain ⟨y, hy, hyA⟩ := Set.not_subset.1 (hout τ (hCR hτ)).2.2
          refine ⟨_, hpair (hCR hτ) hτ3 y (Finset.mem_erase.2 ⟨fun e ↦ hyA (e ▸ hq.2), hy⟩) hyA,
            fun ρ hρ ↦ ?_⟩
          rw [eq_of_card_eq hC hρ hτ (((hsize ρ (hCR hρ)).resolve_left
            fun h2 ↦ h ⟨ρ, hρ, h2⟩).trans hτ3.symm)]
          simp
    refine mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hp, convexHull_mono ?_ hxC⟩
    exact Finset.coe_subset.2 ((Finset.image_subset_image hsub).trans_eq (by simp))
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, -, -, hsub⟩ := hP.1 hp
    refine mem_iUnion₂.2 ⟨{p.1, p.2}, ⟨⟨by simp [(hout _ h1).1, (hout _ h2).1],
      by simp [hsub]⟩, by simp [Set.insert_subset_iff, h1, h2]⟩, by simpa using hx⟩

include hfull in
/-- A block or outer part is one of four kinds. -/
theorem index_cases (i : BlockIndex L (singularSet hL.finite)) :
    (∃ t ∈ wings hL.finite, i.1 = {t}) ∨
    (∃ q ∈ singularVertices hL.finite, ∃ t ∈ wings hL.finite, q ∈ t ∧
      i.1 = outerClass L (singularSet hL.finite) {q} t) ∨
    (∃ e, IsSingularEdge hL.finite e ∧ i.1 = blockFaces L e) ∨
    ∃ q ∈ singularVertices hL.finite, i.1 = blockFaces L {q} := by
  have hface : ∀ r ∈ L.faces, ↑r ⊆ singularSet hL.finite →
      IsSingularEdge hL.finite r ∨ ∃ p ∈ singularVertices hL.finite, r = {p} := fun r hr hrA ↦ by
    obtain ⟨d, hd, hrd⟩ := exists_singularEdge_of_subset hL hfull hr hrA
    by_cases h : r = d
    · exact .inl (h ▸ hd)
    · have := Finset.card_lt_card (hrd.ssubset_of_ne h)
      rw [hd.2.1] at this
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1
        (le_antisymm (by omega) (L.nonempty_of_mem_faces hr).card_pos)
      exact .inr ⟨p, ⟨hr, by simpa using hrA⟩, rfl⟩
  obtain ⟨s, hs, hsA, hi⟩ | ⟨s, σ, hs, hsA, hσ, hi⟩ := i.2
  · rcases hface s hs hsA with he | ⟨p, hp, rfl⟩
    exacts [.inr (.inr (.inl ⟨s, he, hi⟩)), .inr (.inr (.inr ⟨p, hp, hi⟩))]
  · rcases hface s hs hsA with he | ⟨p, hp, rfl⟩
    · obtain ⟨h1, h2⟩ := outerClass_edge hL he hσ
      exact .inl ⟨σ, ⟨s, he, h1⟩, hi.trans h2⟩
    · obtain ⟨t, ht, hpt, h⟩ := exists_wing_outerClass hL hfull hp hσ
      exact .inr (.inl ⟨p, hp, t, ht, hpt, hi.trans h.symm⟩)

include hfull in
/-- A wing alone is an outer part. -/
theorem isOuter_wing (ht : t ∈ wings hL.finite) : IsOuter L (singularSet hL.finite) {t} := by
  obtain ⟨d, hd, htd⟩ := ht
  obtain ⟨htL, ht3, hdt⟩ := (mem_trianglesAt_iff hL.finite).1 htd
  have hσ : IsOuterAt L (singularSet hL.finite) d t :=
    ⟨htL, hdt, not_subset_of_card_three hL hfull htL ht3⟩
  exact ⟨d, t, hd.1, hd.coe_subset, hσ, (outerClass_edge hL hd hσ).2.symm⟩

include hfull in
/-- The class of a wing at a singular vertex is an outer part. -/
theorem isOuter_class (hq : q ∈ singularVertices hL.finite) (ht : t ∈ wings hL.finite)
    (hqt : q ∈ t) :
    IsOuter L (singularSet hL.finite) (outerClass L (singularSet hL.finite) {q} t) :=
  ⟨{q}, t, hq.1, by simpa using hq.2, isOuterAt_triangle hL hfull
    (mem_faces_of_mem_wings hL ht).1 (mem_faces_of_mem_wings hL ht).2 hqt, rfl⟩

include hfull in
/-- Blocks and outer parts are ordered as their wings are. -/
theorem le_iff_wings (i j : BlockIndex L (singularSet hL.finite)) :
    i ≤ j ↔ i.1 ∩ wings hL.finite ⊆ j.1 ∩ wings hL.finite := by
  refine ⟨fun h ↦ inter_subset_inter_left _ h, fun h ↦ ?_⟩
  replace h : ∀ w ∈ wings hL.finite, w ∈ i.1 → w ∈ j.1 := fun w hw hwi ↦ (h ⟨hwi, hw⟩).1
  show i.1 ⊆ j.1
  obtain ⟨t, ht, hi⟩ | ⟨q, hq, t, ht, hqt, hi⟩ | ⟨d, hd, hi⟩ | ⟨q, hq, hi⟩ :=
    index_cases hL hfull i <;> rw [hi] at h ⊢
  · exact singleton_subset_iff.2 (h t ht rfl)
  · obtain ⟨u, d, d', hkey, hqu, hd, hd', htd, hud, hne⟩ := exists_other_wing hL hfull hq ht hqt
    have hu : u ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite := hkey ▸ by simp
    have htj := h t ht .refl
    have huj := h u hu.2 hu.1
    have hout : ∀ σ ∈ outerClass L (singularSet hL.finite) {q} t, σ ∈ L.faces ∧ {q} ⊆ σ :=
      fun σ hσ ↦
      ⟨(isOuterAt_of_mem (isOuterAt_triangle hL hfull (mem_faces_of_mem_wings hL ht).1
        (mem_faces_of_mem_wings hL ht).2 hqt) hσ).1, (isOuterAt_of_mem (isOuterAt_triangle hL
        hfull (mem_faces_of_mem_wings hL ht).1 (mem_faces_of_mem_wings hL ht).2 hqt) hσ).2.1⟩
    obtain ⟨t', -, hj⟩ | ⟨p, hp, t', ht', hpt', hj⟩ | ⟨g, hg, hj⟩ | ⟨p, hp, hj⟩ :=
      index_cases hL hfull j <;> rw [hj] at htj huj ⊢
    · rw [show u = t from huj.trans htj.symm] at hud
      exact absurd (singularEdge_unique hL hfull hd htd hd'
        ((mem_trianglesAt_iff hL.finite).1 hud).2.2) hne.symm
    · have hpt : p ∈ t ∧ p ∈ u := ⟨((mem_class_wings_iff hL hfull hp ht' hpt').1 ⟨htj, ht⟩).2.1,
        ((mem_class_wings_iff hL hfull hp ht' hpt').1 ⟨huj, hu.2⟩).2.1⟩
      obtain rfl := eq_of_mem_two_edges hL hfull hd htd hd' hud hne hq hp hqt hpt.1 hqu hpt.2
      exact (outerClass_eq htj).subset
    · exact absurd ((singularEdge_unique hL hfull hd htd hg htj.2).symm.trans
        (singularEdge_unique hL hfull hd' hud hg huj.2)) hne
    · obtain rfl := eq_of_mem_two_edges hL hfull hd htd hd' hud hne hq hp hqt
        (Finset.singleton_subset_iff.1 htj.2) hqu (Finset.singleton_subset_iff.1 huj.2)
      exact hout
  · have hwing : ∀ w ∈ trianglesAt hL.finite d, w ∈ j.1 := fun w hw ↦
      h w ⟨d, hd, hw⟩ ⟨((mem_trianglesAt_iff hL.finite).1 hw).1,
        ((mem_trianglesAt_iff hL.finite).1 hw).2.2⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [hd.2.2]; norm_num :
      0 < (trianglesAt hL.finite d).card)
    obtain ⟨t', -, hj⟩ | ⟨p, hp, t', ht', hpt', hj⟩ | ⟨g, hg, hj⟩ | ⟨p, hp, hj⟩ :=
      index_cases hL hfull j <;> rw [hj] at hwing ⊢
    · obtain ⟨v, hv, hvt⟩ := Finset.exists_mem_ne
        (show 1 < (trianglesAt hL.finite d).card by rw [hd.2.2]; norm_num) t'
      exact absurd (hwing v hv) hvt
    · obtain ⟨u, -, -, hkey, -⟩ := exists_other_wing hL hfull hp ht' hpt'
      have hsub : trianglesAt hL.finite d ⊆ {t', u} := fun v hv ↦ by
        have hmem : v ∈ outerClass L (singularSet hL.finite) {p} t' ∩ wings hL.finite :=
          ⟨hwing v hv, d, hd, hv⟩
        simpa [hkey] using hmem
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [hd.2.2] at this
      omega
    · rw [singularEdge_unique hL hfull hd hw hg (hwing w hw).2]
    · have hpd := mem_edge_of_mem hL hfull hd hw
        (Finset.singleton_subset_iff.1 (hwing w hw).2) hp.2
      exact fun σ hσ ↦ ⟨hσ.1, Finset.singleton_subset_iff.2 (hσ.2 hpd)⟩
  · obtain ⟨-, -, -, e₁, e₂, he₁, he₂, hq₁, hq₂, hne⟩ := exists_two_edges hL hfull hq
    have hwing : ∀ d, IsSingularEdge hL.finite d → q ∈ d →
        ∀ w ∈ trianglesAt hL.finite d, w ∈ j.1 := fun d hd hqd w hw ↦ by
      obtain ⟨hwL, -, hdw⟩ := (mem_trianglesAt_iff hL.finite).1 hw
      exact h w ⟨d, hd, hw⟩ ⟨hwL, Finset.singleton_subset_iff.2 (hdw hqd)⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [he₁.2.2]; norm_num :
      0 < (trianglesAt hL.finite e₁).card)
    obtain ⟨w', hw'⟩ := Finset.card_pos.1 (by rw [he₂.2.2]; norm_num :
      0 < (trianglesAt hL.finite e₂).card)
    have h1 := hwing e₁ he₁ hq₁ w hw
    have h2 := hwing e₂ he₂ hq₂ w' hw'
    obtain ⟨t', -, hj⟩ | ⟨p, hp, t', ht', hpt', hj⟩ | ⟨g, hg, hj⟩ | ⟨p, hp, hj⟩ :=
      index_cases hL hfull j <;> rw [hj] at h1 h2 ⊢
    · rw [show w' = w from h2.trans h1.symm] at hw'
      exact absurd (singularEdge_unique hL hfull he₁ hw he₂
        ((mem_trianglesAt_iff hL.finite).1 hw').2.2).symm hne
    · obtain ⟨u, -, -, hkey, -⟩ := exists_other_wing hL hfull hp ht' hpt'
      have hsub : trianglesAt hL.finite e₁ ⊆ {t', u} := fun v hv ↦ by
        have hmem : v ∈ outerClass L (singularSet hL.finite) {p} t' ∩ wings hL.finite :=
          ⟨hj ▸ hwing e₁ he₁ hq₁ v hv, e₁, he₁, hv⟩
        simpa [hkey] using hmem
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [he₁.2.2] at this
      omega
    · exact absurd ((singularEdge_unique hL hfull he₁ hw hg h1.2).symm.trans
        (singularEdge_unique hL hfull he₂ hw' hg h2.2)) hne
    · obtain rfl := eq_of_mem_two_edges hL hfull he₁ hw he₂ hw' hne hq hp
        (((mem_trianglesAt_iff hL.finite).1 hw).2.2 hq₁) (Finset.singleton_subset_iff.1 h1.2)
        (((mem_trianglesAt_iff hL.finite).1 hw').2.2 hq₂) (Finset.singleton_subset_iff.1 h2.2)
      exact subset_rfl

include hfull in
/-- Below a class at a vertex are its two wings. -/
theorem lowerPart_class (hq : q ∈ singularVertices hL.finite) (ht : t ∈ wings hL.finite)
    (hqt : q ∈ t) (hkey : outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite = {t, u})
    (hut : u ≠ t) (i : BlockIndex L (singularSet hL.finite))
    (hi : i.1 = outerClass L (singularSet hL.finite) {q} t) :
    lowerPart (fun j : BlockIndex L (singularSet hL.finite) ↦ chainSet L c j.1) i = {c t, c u} := by
  have hu : u ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite := hkey ▸ by simp
  refine Subset.antisymm (iUnion₂_subset fun j hj ↦ ?_) ?_
  · have hlt : j.1 ⊂ outerClass L (singularSet hL.finite) {q} t :=
      hi ▸ Subtype.coe_lt_coe.2 (mem_Iio.1 hj)
    have hout : ∀ σ ∈ j.1, ¬ ↑σ ⊆ singularSet hL.finite := fun σ hσ ↦
      (isOuterAt_of_mem (isOuterAt_triangle hL hfull (mem_faces_of_mem_wings hL ht).1
        (mem_faces_of_mem_wings hL ht).2 hqt) (hlt.1 hσ)).2.2
    obtain ⟨v, hv, hj'⟩ | ⟨p, hp, t', ht', hpt', hj'⟩ | ⟨g, hg, hj'⟩ | ⟨p, hp, hj'⟩ :=
      index_cases hL hfull j
    · have hmem : v ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite :=
        ⟨hlt.1 (by rw [hj']; rfl), hv⟩
      rw [hkey] at hmem
      show chainSet L c j.1 ⊆ _
      rw [hj', chainSet_singleton (mem_faces_of_mem_wings hL hv).1, singleton_subset_iff]
      rcases hmem with rfl | h
      exacts [.inl rfl, .inr (congrArg c h)]
    · refine absurd ?_ hlt.2
      obtain ⟨u', d, d', hkey', hpu', hd, hd', htd, hud, hne⟩ :=
        exists_other_wing hL hfull hp ht' hpt'
      have h1 : t' ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite :=
        ⟨hlt.1 (by rw [hj']; exact .refl), ht'⟩
      have h2' : u' ∈ outerClass L (singularSet hL.finite) {p} t' ∩ wings hL.finite  :=
        hkey' ▸ by simp
      have h2 : u' ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite :=
        ⟨hlt.1 (by rw [hj']; exact h2'.1), h2'.2⟩
      obtain rfl := eq_of_mem_two_edges hL hfull hd htd hd' hud hne hp hq hpt'
        ((mem_class_wings_iff hL hfull hq ht hqt).1 h1).2.1 hpu'
        ((mem_class_wings_iff hL hfull hq ht hqt).1 h2).2.1
      rw [hj', outerClass_eq h1.1]
    · exact absurd hg.coe_subset (hout g (by rw [hj']; exact self_mem_blockFaces hg.1))
    · exact absurd (by simpa using hp.2) (hout {p} (by rw [hj']; exact self_mem_blockFaces hp.1))
  · have key : ∀ w ∈ outerClass L (singularSet hL.finite) {q} t ∩ wings hL.finite,
        ∀ w' ∈ outerClass L (singularSet hL.finite) {q} t, w' ≠ w →
        c w ∈ lowerPart (fun j : BlockIndex L (singularSet hL.finite) ↦ chainSet L c j.1) i := by
      intro w hw w' hw' hne
      have hlt :
          (⟨{w}, .inr (isOuter_wing hL hfull hw.2)⟩ : BlockIndex L (singularSet hL.finite)) <
            i := by
        rw [← Subtype.coe_lt_coe, hi]
        exact ⟨singleton_subset_iff.2 hw.1, fun h ↦ hne (h hw')⟩
      refine mem_iUnion₂.2 ⟨_, mem_Iio.2 hlt, ?_⟩
      simp [chainSet_singleton (mem_faces_of_mem_wings hL hw.2).1]
    exact insert_subset (key t (hkey ▸ mem_insert t {u}) u hu.1 hut)
      (singleton_subset_iff.2 (key u hu t .refl hut.symm))

end Spine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {L' : SimplicialComplex ℝ F} {hK : L.faces.Finite}
  {hK' : L'.faces.Finite} {η : E → F} {ω : Finset E → Finset F}

/-- Matched skeletons: a bijection of singular vertices carrying singular edges to singular edges,
and one of wings over it which keeps arcs at each vertex. -/
structure IsSkeletonMatching (hK : L.faces.Finite) (hK' : L'.faces.Finite) (η : E → F)
    (ω : Finset E → Finset F) : Prop where
  /-- The singular vertices correspond. -/
  vertex : BijOn η (singularVertices hK) (singularVertices hK')
  /-- The wings correspond. -/
  wing : BijOn ω (wings hK) (wings hK')
  /-- A singular edge goes to one, and its wings to wings on it. -/
  edge : ∀ e, IsSingularEdge hK e → IsSingularEdge hK' (e.image η) ∧
    ∀ t ∈ trianglesAt hK e, ω t ∈ trianglesAt hK' (e.image η)
  /-- Two wings at a vertex are on one arc exactly when their partners are. -/
  arc : ∀ q ∈ singularVertices hK, ∀ t ∈ wings hK, ∀ u ∈ wings hK, q ∈ t → q ∈ u →
    (ArcLinked (linkEdges hK q) (t.erase q) (u.erase q) ↔
      ArcLinked (linkEdges hK' (η q)) ((ω t).erase (η q)) ((ω u).erase (η q)))

section Pair

variable {c : Finset E → E} {c' : Finset F → F} (hL : IsSpineComplex L) (hL' : IsSpineComplex L')

/-- A wing at a vertex goes to a wing at its partner, and only such a one does. -/
theorem IsSkeletonMatching.mem_iff (h : IsSkeletonMatching hL.finite hL'.finite η ω)
    (hfull : IsFullSingular hL.finite) (hfull' : IsFullSingular hL'.finite) {q : E}
    (hq : q ∈ singularVertices hL.finite) {t : Finset E} (ht : t ∈ wings hL.finite) :
    η q ∈ ω t ↔ q ∈ t := by
  obtain ⟨d, hd, htd⟩ := ht
  obtain ⟨hd', hω⟩ := h.edge d hd
  refine ⟨fun hq' ↦ ?_, fun hqt ↦ ((mem_trianglesAt_iff hL'.finite).1 (hω t htd)).2.2
    (Finset.mem_image_of_mem η (mem_edge_of_mem hL hfull hd htd hqt hq.2))⟩
  obtain ⟨p, hp, hpq⟩ := Finset.mem_image.1
    (mem_edge_of_mem hL' hfull' hd' (hω t htd) hq' (h.vertex.mapsTo hq).2)
  rw [← h.vertex.injOn (mem_singularVertices hL hd hp) hq hpq]
  exact ((mem_trianglesAt_iff hL.finite).1 htd).2.2 hp

/-- The wings of an edge go onto those of its partner. -/
theorem IsSkeletonMatching.image_trianglesAt (h : IsSkeletonMatching hK hK' η ω) {e : Finset E}
    (he : IsSingularEdge hK e) :
    ω '' trianglesAt hK e = trianglesAt hK' (e.image η) := by
  rw [← Finset.coe_image]
  congr 1
  refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (h.edge e he).2) ?_
  have hsub : (trianglesAt hK e : Set (Finset E)) ⊆ wings hK := fun t ht ↦ ⟨e, he, ht⟩
  rw [(h.edge e he).1.2.2, Finset.card_image_of_injOn (h.wing.injOn.mono hsub), he.2.2]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Matched skeletons give a piecewise affine bijection of neighbourhoods of the singular sets. -/
theorem exists_singularBijection (hfull : IsFullSingular hL.finite)
    (hfull' : IsFullSingular hL'.finite) (hc : IsCentreMap L c) (hc' : IsCentreMap L' c')
    (h : IsSkeletonMatching hL.finite hL'.finite η ω) :
    ∃ g, IsPiecewiseAffineBijOn g
        (⋃ i : BlockIndex L (singularSet hL.finite), chainSet L c i.1)
        (⋃ i : BlockIndex L' (singularSet hL'.finite), chainSet L' c' i.1) ∧
      g '' singularSet hL.finite = singularSet hL'.finite ∧
      g '' (⋃ i ∈ {i : BlockIndex L (singularSet hL.finite) |
          IsOuter L (singularSet hL.finite) i.1}, chainSet L c i.1) =
        ⋃ i ∈ {i : BlockIndex L' (singularSet hL'.finite) |
          IsOuter L' (singularSet hL'.finite) i.1}, chainSet L' c' i.1 ∧
      (∀ q ∈ singularVertices hL.finite, g q = η q) ∧
      ∀ t ∈ wings hL.finite, g (c t) = c' (ω t) := by
  classical
  set A := singularSet hL.finite
  set A' := singularSet hL'.finite
  set W := wings hL.finite
  set W' := wings hL'.finite
  let P : BlockIndex L A → BlockIndex L' A' → Prop := fun i j ↦ ω '' (i.1 ∩ W) = j.1 ∩ W'
  -- the partners of the four kinds
  have pwing : ∀ i j, ∀ t ∈ W, i.1 = {t} → j.1 = {ω t} → P i j := fun i j t ht hi hj ↦ by
    have ht' : ω t ∈ W' := h.wing.mapsTo ht
    simp [P, hi, hj, ht, ht']
  have pclass : ∀ i j, ∀ q ∈ singularVertices hL.finite, ∀ t ∈ W, q ∈ t →
      i.1 = outerClass L A {q} t → j.1 = outerClass L' A' {η q} (ω t) → P i j := by
    intro i j q hq t ht hqt hi hj
    have hqt' : η q ∈ ω t := (h.mem_iff hL hL' hfull hfull' hq ht).2 hqt
    show ω '' (i.1 ∩ W) = j.1 ∩ W'
    rw [hi, hj]
    ext v
    rw [mem_class_wings_iff hL' hfull' (h.vertex.mapsTo hq) (h.wing.mapsTo ht) hqt']
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨huW, hqu, hlink⟩ := (mem_class_wings_iff hL hfull hq ht hqt).1 hu
      exact ⟨h.wing.mapsTo huW, (h.mem_iff hL hL' hfull hfull' hq huW).2 hqu,
        (h.arc q hq t ht u huW hqt hqu).1 hlink⟩
    · rintro ⟨hv, hqv, hlink⟩
      obtain ⟨u, hu, rfl⟩ := h.wing.surjOn hv
      have hqu := (h.mem_iff hL hL' hfull hfull' hq hu).1 hqv
      exact ⟨u, (mem_class_wings_iff hL hfull hq ht hqt).2
        ⟨hu, hqu, (h.arc q hq t ht u hu hqt hqu).2 hlink⟩, rfl⟩
  have pedge : ∀ i j, ∀ e, IsSingularEdge hL.finite e → i.1 = blockFaces L e →
      j.1 = blockFaces L' (e.image η) → P i j := by
    intro i j e he hi hj
    show ω '' (i.1 ∩ W) = j.1 ∩ W'
    have h1 : blockFaces L e ∩ W = trianglesAt hL.finite e := Subset.antisymm
      (fun t ⟨ht, htW⟩ ↦ (mem_trianglesAt_iff hL.finite).2
        ⟨ht.1, (mem_faces_of_mem_wings hL htW).2, ht.2⟩)
      fun t ht ↦ ⟨⟨((mem_trianglesAt_iff hL.finite).1 ht).1,
        ((mem_trianglesAt_iff hL.finite).1 ht).2.2⟩, e, he, ht⟩
    have h2 : blockFaces L' (e.image η) ∩ W' = trianglesAt hL'.finite (e.image η) :=
      Subset.antisymm (fun t ⟨ht, htW⟩ ↦ (mem_trianglesAt_iff hL'.finite).2
        ⟨ht.1, (mem_faces_of_mem_wings hL' htW).2, ht.2⟩)
      fun t ht ↦ ⟨⟨((mem_trianglesAt_iff hL'.finite).1 ht).1,
        ((mem_trianglesAt_iff hL'.finite).1 ht).2.2⟩, _, (h.edge e he).1, ht⟩
    rw [hi, hj, h1, h2, h.image_trianglesAt he]
  have pvertex : ∀ i j, ∀ q ∈ singularVertices hL.finite, i.1 = blockFaces L {q} →
      j.1 = blockFaces L' {η q} → P i j := by
    intro i j q hq hi hj
    show ω '' (i.1 ∩ W) = j.1 ∩ W'
    rw [hi, hj]
    ext v
    constructor
    · rintro ⟨u, ⟨hu, huW⟩, rfl⟩
      exact ⟨⟨(mem_faces_of_mem_wings hL' (h.wing.mapsTo huW)).1, Finset.singleton_subset_iff.2
        ((h.mem_iff hL hL' hfull hfull' hq huW).2 (Finset.singleton_subset_iff.1 hu.2))⟩,
        h.wing.mapsTo huW⟩
    · rintro ⟨hv, hvW⟩
      obtain ⟨u, hu, rfl⟩ := h.wing.surjOn hvW
      exact ⟨u, ⟨⟨(mem_faces_of_mem_wings hL hu).1, Finset.singleton_subset_iff.2
        ((h.mem_iff hL hL' hfull hfull' hq hu).1 (Finset.singleton_subset_iff.1 hv.2))⟩, hu⟩,
        rfl⟩
  have hexist : ∀ i, ∃ j, P i j := by
    intro i
    obtain ⟨t, ht, hi⟩ | ⟨q, hq, t, ht, hqt, hi⟩ | ⟨e, he, hi⟩ | ⟨q, hq, hi⟩ :=
      index_cases hL hfull i
    · exact ⟨⟨{ω t}, .inr (isOuter_wing hL' hfull' (h.wing.mapsTo ht))⟩, pwing _ _ t ht hi rfl⟩
    · exact ⟨⟨_, .inr (isOuter_class hL' hfull' (h.vertex.mapsTo hq) (h.wing.mapsTo ht)
        ((h.mem_iff hL hL' hfull hfull' hq ht).2 hqt))⟩, pclass _ _ q hq t ht hqt hi rfl⟩
    · exact ⟨⟨_, .inl ⟨_, (h.edge e he).1.1, (h.edge e he).1.coe_subset, rfl⟩⟩,
        pedge _ _ e he hi rfl⟩
    · exact ⟨⟨_, .inl ⟨{η q}, (h.vertex.mapsTo hq).1, by simpa using (h.vertex.mapsTo hq).2, rfl⟩⟩,
        pvertex _ _ q hq hi rfl⟩
  choose f hf using hexist
  have huniq : ∀ i j, P i j → f i = j := fun i j hij ↦ le_antisymm
    ((le_iff_wings hL' hfull' _ _).2 ((hf i).symm.trans hij).subset)
    ((le_iff_wings hL' hfull' _ _).2 (hij.symm.trans (hf i)).subset)
  have hle : ∀ i j, f i ≤ f j ↔ i ≤ j := fun i j ↦ by
    rw [le_iff_wings hL' hfull', le_iff_wings hL hfull, ← hf i, ← hf j]
    exact h.wing.injOn.image_subset_image_iff inter_subset_right inter_subset_right
  have hedge : ∀ d', IsSingularEdge hL'.finite d' →
      ∃ d, IsSingularEdge hL.finite d ∧ d.image η = d' := fun d' hd' ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [hd'.2.2]; norm_num :
      0 < (trianglesAt hL'.finite d').card)
    obtain ⟨t, ⟨d, hd, htd⟩, rfl⟩ := h.wing.surjOn ⟨d', hd', hv⟩
    exact ⟨d, hd, (singularEdge_unique hL' hfull' (h.edge d hd).1 ((h.edge d hd).2 t htd) hd'
      ((mem_trianglesAt_iff hL'.finite).1 hv).2.2).symm⟩
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨v, hv, hj⟩ | ⟨p, hp, v, hv, hpv, hj⟩ | ⟨d, hd, hj⟩ | ⟨p, hp, hj⟩ :=
      index_cases hL' hfull' j
    · obtain ⟨t, ht, rfl⟩ := h.wing.surjOn hv
      exact ⟨⟨{t}, .inr (isOuter_wing hL hfull ht)⟩, huniq _ _ (pwing _ _ t ht rfl hj)⟩
    · obtain ⟨t, ht, rfl⟩ := h.wing.surjOn hv
      obtain ⟨q, hq, rfl⟩ := h.vertex.surjOn hp
      have hqt := (h.mem_iff hL hL' hfull hfull' hq ht).1 hpv
      exact ⟨⟨_, .inr (isOuter_class hL hfull hq ht hqt)⟩,
        huniq _ _ (pclass _ _ q hq t ht hqt rfl hj)⟩
    · obtain ⟨e, he, rfl⟩ := hedge d hd
      exact ⟨⟨_, .inl ⟨e, he.1, he.coe_subset, rfl⟩⟩, huniq _ _ (pedge _ _ e he rfl hj)⟩
    · obtain ⟨q, hq, rfl⟩ := h.vertex.surjOn hp
      exact ⟨⟨_, .inl ⟨{q}, hq.1, by simpa using hq.2, rfl⟩⟩,
        huniq _ _ (pvertex _ _ q hq rfl hj)⟩
  let o : BlockIndex L A ≃o BlockIndex L' A' :=
    RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hle) hsurj
  have ho : ∀ i j, P i j → o i = j := huniq
  have hblock : ∀ i, IsBlock L A i.1 ↔ IsBlock L' A' (o i).1 := by
    intro i
    obtain ⟨t, ht, hi⟩ | ⟨q, hq, t, ht, hqt, hi⟩ | ⟨e, he, hi⟩ | ⟨q, hq, hi⟩ :=
      index_cases hL hfull i
    · rw [ho i ⟨{ω t}, .inr (isOuter_wing hL' hfull' (h.wing.mapsTo ht))⟩
        (pwing _ _ t ht hi rfl), hi]
      exact iff_of_false (fun hb ↦ hb.not_isOuter (isOuter_wing hL hfull ht))
        fun hb ↦ hb.not_isOuter (isOuter_wing hL' hfull' (h.wing.mapsTo ht))
    · have hout' := isOuter_class hL' hfull' (h.vertex.mapsTo hq) (h.wing.mapsTo ht)
        ((h.mem_iff hL hL' hfull hfull' hq ht).2 hqt)
      rw [ho i ⟨_, .inr hout'⟩ (pclass _ _ q hq t ht hqt hi rfl), hi]
      exact iff_of_false (fun hb ↦ hb.not_isOuter (isOuter_class hL hfull hq ht hqt))
        fun hb ↦ hb.not_isOuter hout'
    · have hb : IsBlock L' A' (blockFaces L' (e.image η)) :=
        ⟨_, (h.edge e he).1.1, (h.edge e he).1.coe_subset, rfl⟩
      rw [ho i ⟨_, .inl hb⟩ (pedge _ _ e he hi rfl), hi]
      exact iff_of_true ⟨e, he.1, he.coe_subset, rfl⟩ hb
    · have hb : IsBlock L' A' (blockFaces L' {η q}) :=
        ⟨_, (h.vertex.mapsTo hq).1, by simpa using (h.vertex.mapsTo hq).2, rfl⟩
      rw [ho i ⟨_, .inl hb⟩ (pvertex _ _ q hq hi rfl), hi]
      exact iff_of_true ⟨{q}, hq.1, by simpa using hq.2, rfl⟩ hb
  obtain ⟨g, hg, himg, hgA, hctr⟩ := exists_blocksBijection hL.finite hL'.finite hc hc' o hblock
    fun i hout ↦ by
      obtain ⟨t, ht, hi⟩ | ⟨q, hq, t, ht, hqt, hi⟩ | ⟨e, he, hi⟩ | ⟨q, hq, hi⟩ :=
        index_cases hL hfull i
      · have hj := congrArg Subtype.val (ho i ⟨{ω t}, .inr (isOuter_wing hL' hfull'
          (h.wing.mapsTo ht))⟩ (pwing _ _ t ht hi rfl))
        rw [hi, hj, chainSet_singleton (mem_faces_of_mem_wings hL ht).1,
          chainSet_singleton (mem_faces_of_mem_wings hL' (h.wing.mapsTo ht)).1]
        exact .inl ⟨subsingleton_singleton, subsingleton_singleton⟩
      · have hqt' := (h.mem_iff hL hL' hfull hfull' hq ht).2 hqt
        have hq' := h.vertex.mapsTo hq
        have ht' := h.wing.mapsTo ht
        have hj := congrArg Subtype.val (ho i ⟨_, .inr (isOuter_class hL' hfull' hq' ht' hqt')⟩
          (pclass _ _ q hq t ht hqt hi rfl))
        obtain ⟨u, d, d', hkey, -, hd, hd', htd, hud, hne⟩ :=
          exists_other_wing hL hfull hq ht hqt
        obtain ⟨u', e, e', hkey', -, he, he', hte, hue, hne'⟩ :=
          exists_other_wing hL' hfull' hq' ht' hqt'
        refine .inr ⟨0, ?_, ?_⟩
        · rw [lowerPart_class hL hfull hq ht hqt hkey (fun e₀ ↦ hne.symm
            (singularEdge_unique hL hfull hd htd hd'
              ((mem_trianglesAt_iff hL.finite).1 (e₀ ▸ hud)).2.2)) i hi, hi]
          exact isPLCell_chainSet_class hL hfull hc hq ht hqt hkey
        · rw [lowerPart_class hL' hfull' hq' ht' hqt' hkey' (fun e₀ ↦ hne'.symm
            (singularEdge_unique hL' hfull' he hte he'
              ((mem_trianglesAt_iff hL'.finite).1 (e₀ ▸ hue)).2.2)) (o i) hj, hj]
          exact isPLCell_chainSet_class hL' hfull' hc' hq' ht' hqt' hkey'
      · exact absurd hout (IsBlock.not_isOuter ⟨e, he.1, he.coe_subset, hi⟩)
      · exact absurd hout (IsBlock.not_isOuter ⟨{q}, hq.1, by simpa using hq.2, hi⟩)
  refine ⟨g, hg, ?_, ?_, fun q hq ↦ ?_, fun t ht ↦ ?_⟩
  · rwa [fullSet_singularSet hL hfull, fullSet_singularSet hL' hfull'] at hgA
  · have hiff : ∀ i, IsOuter L A i.1 ↔ IsOuter L' A' (o i).1 := fun i ↦
      ⟨fun hi ↦ (o i).2.resolve_left fun hb ↦ ((hblock i).2 hb).not_isOuter hi,
        fun hi ↦ i.2.resolve_left fun hb ↦ ((hblock i).1 hb).not_isOuter hi⟩
    rw [image_iUnion₂]
    refine Subset.antisymm (iUnion₂_subset fun i hi ↦ (himg i).subset.trans
      (subset_biUnion_of_mem (u := fun j : BlockIndex L' A' ↦ chainSet L' c' j.1)
        ((hiff i).1 hi))) (iUnion₂_subset fun j hj ↦ ?_)
    obtain ⟨i, rfl⟩ := o.surjective j
    exact (himg i).superset.trans (subset_biUnion_of_mem
      (u := fun i : BlockIndex L A ↦ g '' chainSet L c i.1) ((hiff i).2 hj))
  · have hq' := h.vertex.mapsTo hq
    have := hctr ⟨blockFaces L {q}, .inl ⟨{q}, hq.1, by simpa using hq.2, rfl⟩⟩ {q} {η q} rfl
      (congrArg Subtype.val (ho _ ⟨blockFaces L' {η q},
        .inl ⟨{η q}, hq'.1, by simpa using hq'.2, rfl⟩⟩ (pvertex _ _ q hq rfl rfl)))
      hq.1 (by simpa using hq.2) hq'.1 (by simpa using hq'.2)
    rwa [hc.apply_singleton hq.1, hc'.apply_singleton hq'.1] at this
  · have hj := congrArg Subtype.val (ho ⟨{t}, .inr (isOuter_wing hL hfull ht)⟩
      ⟨{ω t}, .inr (isOuter_wing hL' hfull' (h.wing.mapsTo ht))⟩ (pwing _ _ t ht rfl rfl))
    have h1 := himg ⟨{t}, .inr (isOuter_wing hL hfull ht)⟩
    rw [hj, chainSet_singleton (mem_faces_of_mem_wings hL ht).1,
      chainSet_singleton (mem_faces_of_mem_wings hL' (h.wing.mapsTo ht)).1, image_singleton] at h1
    exact singleton_eq_singleton_iff.1 h1

end Pair

end Canon.GluingSpines
