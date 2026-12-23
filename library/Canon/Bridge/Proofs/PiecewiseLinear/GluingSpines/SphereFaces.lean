/-
The outer parts at the vertices of a spine in a 3-manifold, and the thickened spine.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.EdgeFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall

/-!
# Spines with a 3-manifold around them

The derived link of a vertex of a spine in the interior of a 3-manifold is a sphere made of the
triangles of flags.  Those of a class around the vertex are joined, and so are the others, through
the link of the spine; so they make a disc, whose rim is what is below the outer part.  With this
the picture around the spine is that of a thickened spine.

## Main results

* `Canon.GluingSpines.IsInteriorSpine.isPLCell_chainSet_vertex`: outer parts at vertices are discs.
* `Canon.GluingSpines.isThickened_of_charts`: the thickened spine.
-/

noncomputable section

open Set Geometry
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E}
  {e e' t t' P P' u w : Finset E} {S : Set (Finset E)} {q : E}

/-- An edge at a vertex, a triangle and a tetrahedron, each in the next. -/
structure IsLinkFlag (K : SimplicialComplex ℝ E) (q : E) (e t P : Finset E) : Prop where
  /-- The tetrahedron is a face. -/
  mem_faces : P ∈ K.faces
  /-- It has four vertices. -/
  card_tetrahedron : P.card = 4
  /-- The triangle is in it. -/
  subset_tetrahedron : t ⊆ P
  /-- It has three vertices. -/
  card_triangle : t.card = 3
  /-- The edge is in it. -/
  subset_triangle : e ⊆ t
  /-- It has two vertices. -/
  card_edge : e.card = 2
  /-- One is the given vertex. -/
  mem_edge : q ∈ e

/-- The triangles of the derived link of a vertex. -/
abbrev derivedLink (hK : K.faces.Finite) (hc : IsCentreMap K c) (q : E) : Finset (Finset E) :=
  linkTriangles (finite_derived (hc := hc) hK) q

/-- Two edges of a set on one vertex and in one face. -/
def EdgeStep (K : SimplicialComplex ℝ E) (U : Set (Finset E)) (u w : Finset E) : Prop :=
  u ∈ U ∧ w ∈ U ∧ u ∪ w ∈ K.faces

omit [DecidableEq E] in
/-- The edge is a face. -/
theorem IsLinkFlag.edge_mem (hF : IsLinkFlag K q e t P) : e ∈ K.faces :=
  K.down_closed hF.mem_faces (hF.subset_triangle.trans hF.subset_tetrahedron) ⟨q, hF.mem_edge⟩

omit [DecidableEq E] in
/-- The triangle is a face. -/
theorem IsLinkFlag.triangle_mem (hF : IsLinkFlag K q e t P) : t ∈ K.faces :=
  K.down_closed hF.mem_faces hF.subset_tetrahedron ⟨q, hF.subset_triangle hF.mem_edge⟩

/-- The centres of a flag tell its faces apart. -/
theorem IsLinkFlag.eq_of_mem (hc : IsCentreMap K c) (hF : IsLinkFlag K q e t P) (hu : u ∈ K.faces)
    (hmem : c u ∈ ({c e, c t, c P} : Finset E)) : u = e ∨ u = t ∨ u = P := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.imp (hc.injOn hu hF.edge_mem)
    (Or.imp (hc.injOn hu hF.triangle_mem) (hc.injOn hu hF.mem_faces))

/-- The centres of a flag are three points. -/
theorem IsLinkFlag.card_eq (hc : IsCentreMap K c) (hF : IsLinkFlag K q e t P) :
    ({c e, c t, c P} : Finset E).card = 3 := by
  have h1 := hF.card_edge
  have h2 := hF.card_triangle
  have h3 := hF.card_tetrahedron
  refine Finset.card_eq_three.2 ⟨_, _, _, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, rfl⟩
  · rw [hc.injOn hF.edge_mem hF.triangle_mem h] at h1; omega
  · rw [hc.injOn hF.edge_mem hF.mem_faces h] at h1; omega
  · rw [hc.injOn hF.triangle_mem hF.mem_faces h] at h2; omega

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An edge at a vertex in two others is one of them. -/
theorem eq_or_eq_of_subset_union {x : Finset E} (hu : u.card = 2) (hqu : q ∈ u) (hw : w.card = 2)
    (hqw : q ∈ w) (hx : x.card = 2) (hqx : q ∈ x) (hsub : x ⊆ u ∪ w) : x = u ∨ x = w := by
  obtain ⟨y, hyx, hyq⟩ := Finset.exists_mem_ne (s := x) (by omega) q
  have hxy : ({q, y} : Finset E) = x := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hqx, hyx]) (by rw [Finset.card_pair hyq.symm, hx])
  subst hxy
  rcases Finset.mem_union.1 (hsub hyx) with h | h
  · exact .inl (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hqu, h])
      (by omega))
  · exact .inr (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hqw, h])
      (by omega))

/-- Being joined by steps is symmetric. -/
theorem edgeStep_symm {U : Set (Finset E)}
    (h : Relation.ReflTransGen (EdgeStep K U) u w) : Relation.ReflTransGen (EdgeStep K U) w u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.head ⟨hstep.2.1, hstep.1, by
      rw [Finset.union_comm]; exact hstep.2.2⟩

namespace IsInteriorSpine

variable [FiniteDimensional ℝ E] (h : IsInteriorSpine K A)
include h

/-- An edge at the spine and faces around it making a chain are in a flag. -/
theorem exists_flag (hqA : q ∈ A) (he : e ∈ K.faces) (he2 : e.card = 2) (hqe : q ∈ e)
    {C : Finset (Finset E)} (hC : IsFaceChain K C) (hsub : ∀ σ ∈ C, e ⊆ σ) :
    ∃ t P, IsLinkFlag K q e t P ∧ C ⊆ {e, t, P} := by
  classical
  have hC' : IsFaceChain K (insert e C) :=
    ⟨Finset.forall_mem_insert _ _ _ |>.2 ⟨he, hC.1⟩, fun a ha b hb ↦ by
      rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
      exacts [.inl subset_rfl, .inl (hsub _ hb), .inr (hsub _ ‹_›), hC.2 _ ‹_› _ hb]⟩
  obtain ⟨M, hM, hle⟩ := hC'.exists_top (Finset.insert_nonempty e C)
  have heM := hle e (Finset.mem_insert_self e C)
  obtain ⟨P, hP, hMP⟩ := h.exists_tetrahedron (hC'.1 M hM) (heM hqe) hqA
  obtain ⟨hPK, hP4⟩ := (mem_topFaces h.finite).1 hP
  obtain ⟨t, het, htP, ht3, hun⟩ : ∃ t, e ⊆ t ∧ t ⊆ P ∧ t.card = 3 ∧
      ∀ σ ∈ C, σ.card = 3 → σ = t := by
    by_cases h3 : ∃ t ∈ C, t.card = 3
    · obtain ⟨t, ht, ht3⟩ := h3
      exact ⟨t, hsub t ht, (hle t (Finset.mem_insert_of_mem ht)).trans hMP, ht3,
        fun σ hσ hσ3 ↦ (hC.2 σ hσ t ht).elim (fun hs ↦ Finset.eq_of_subset_of_card_le hs (by omega))
          fun hs ↦ (Finset.eq_of_subset_of_card_le hs (by omega)).symm⟩
    · obtain ⟨t, het, htP, ht3⟩ :=
        Finset.exists_subsuperset_card_eq (n := 3) (heM.trans hMP) (by omega) (by omega)
      exact ⟨t, het, htP, ht3, fun σ hσ hσ3 ↦ absurd ⟨σ, hσ, hσ3⟩ h3⟩
  refine ⟨t, P, ⟨hPK, hP4, htP, ht3, het, he2, hqe⟩, fun σ hσ ↦ ?_⟩
  have h4 := h.card_le_four (hC.1 σ hσ) (hsub σ hσ hqe) hqA
  have h2 := Finset.card_le_card (hsub σ hσ)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain hc' | hc' | hc' : σ.card = 2 ∨ σ.card = 3 ∨ σ.card = 4 := by omega
  · exact .inl (Finset.eq_of_subset_of_card_le (hsub σ hσ) (by omega)).symm
  · exact .inr (.inl (hun σ hσ hc'))
  · exact .inr (.inr (Finset.eq_of_subset_of_card_le
      ((hle σ (Finset.mem_insert_of_mem hσ)).trans hMP) (by omega)))

/-- Every class around a vertex reaches a triangle of the spine. -/
theorem exists_bounds_vertex (hq : {q} ∈ K.faces) (hqA : q ∈ A) (hS : IsClassAt K A {q} S) :
    ∃ f ∈ linkEdges h.spine.finite q, Bounds S (insert q f) := by
  classical
  obtain ⟨C, hC, hpat⟩ := h.exists_facePattern hq hqA
  obtain ⟨f, hf⟩ := hpat.nonempty S ((hC S).2 hS)
  exact ⟨f, (Finset.mem_filter.1 hf).1, (Finset.mem_filter.1 hf).2⟩

omit [FiniteDimensional ℝ E] h in
/-- The edges of a class around a vertex are joined by steps in it. -/
theorem edgeStep_class (hqA : q ∈ A) (hS : IsClassAt K A {q} S) (hu : u ∈ S)
    (hu2 : u.card = 2) (hw : w ∈ S) (hw2 : w.card = 2) :
    Relation.ReflTransGen (EdgeStep K {x | x ∈ S ∧ x.card = 2}) u w := by
  have hmem : ∀ {ρ}, ρ ∈ S → IsOuterAt K A {q} ρ := fun hρ ↦ (hS.eq_outerClass hρ).1
  have hout : ∀ {ρ}, ρ ∈ S → ∃ x ∈ S, x.card = 2 ∧ x ⊆ ρ := by
    intro ρ hρ
    obtain ⟨v, hvρ, hvA⟩ := Set.not_subset.1 (hmem hρ).2.2
    have hsub : ({q, v} : Finset E) ⊆ ρ :=
      Finset.insert_subset ((hmem hρ).2.1 (Finset.mem_singleton_self q))
        (Finset.singleton_subset_iff.2 hvρ)
    exact ⟨{q, v}, mem_of_comparable hS hρ ⟨K.down_closed (hmem hρ).1 hsub
      (Finset.insert_nonempty q _), by simp, fun hA ↦ hvA (hA (by simp))⟩ (.inr hsub),
      Finset.card_pair fun hqv ↦ hvA (hqv ▸ hqA), hsub⟩
  suffices ∀ ρ ∈ S, ∀ x ∈ S, x.card = 2 → x ⊆ ρ →
      Relation.ReflTransGen (EdgeStep K {x | x ∈ S ∧ x.card = 2}) u x from
    this w hw w hw hw2 subset_rfl
  intro ρ hρ
  rw [(hS.eq_outerClass hu).2] at hρ
  induction hρ with
  | refl =>
    intro x _ hx2 hxu
    rw [Finset.eq_of_subset_of_card_le hxu (by omega)]
  | @tail a b hua hab ih =>
    obtain ⟨ha, hb, hcomp⟩ := hab
    have haS : a ∈ S := (hS.eq_outerClass hu).2.symm ▸ hua
    have hbS : b ∈ S := mem_of_comparable hS haS hb hcomp
    intro x hx hx2 hxb
    obtain ⟨y, hyS, hy2, hya, hyb⟩ : ∃ y ∈ S, y.card = 2 ∧ y ⊆ a ∧ y ⊆ b := by
      rcases hcomp with hsub | hsub
      · obtain ⟨y, hy, hy2, hya⟩ := hout haS
        exact ⟨y, hy, hy2, hya, hya.trans hsub⟩
      · obtain ⟨y, hy, hy2, hyb⟩ := hout hbS
        exact ⟨y, hy, hy2, hyb.trans hsub, hyb⟩
    exact (ih y hyS hy2 hya).tail ⟨⟨hyS, hy2⟩, ⟨hx, hx2⟩,
      K.down_closed hb.1 (Finset.union_subset hyb hxb)
        ((K.nonempty_of_mem_faces (hmem hyS).1).mono Finset.subset_union_left)⟩

/-- The edges at a vertex outside a class are joined by steps outside it. -/
theorem edgeStep_compl (hq : {q} ∈ K.faces) (hqA : q ∈ A) (hS : IsClassAt K A {q} S)
    {U : Set (Finset E)} (hU : U = {x | x ∈ K.faces ∧ q ∈ x ∧ x.card = 2 ∧ x ∉ S})
    (hu : u ∈ U) (hw : w ∈ U) :
    Relation.ReflTransGen (EdgeStep K U) u w := by
  classical
  set Γ := linkEdges h.spine.finite q
  have hΓ : ∀ {f}, f ∈ Γ → insert q f ∈ K.faces ∧ ↑(insert q f) ⊆ A ∧
      ∀ a ∈ f, ({q, a} : Finset E) ∈ U := fun {f} hf ↦ by
    obtain ⟨hqf, -, hK, hA⟩ := (mem_linkEdges_restrict h.spine.finite).1 hf
    refine ⟨hK, hA, fun a ha ↦ hU.symm ▸ ?_⟩
    have hsub : ({q, a} : Finset E) ⊆ insert q f := by simp [Finset.insert_subset_iff, ha]
    exact ⟨K.down_closed hK hsub (Finset.insert_nonempty q _), by simp,
      Finset.card_pair fun hqa ↦ hqf (hqa ▸ ha),
      fun hS' ↦ (hS.eq_outerClass hS').1.2.2 ((Finset.coe_subset.2 hsub).trans hA)⟩
  -- the edges on the spine are joined along its link
  have hspine : ∀ {f g a b}, f ∈ Γ → g ∈ Γ → a ∈ f → b ∈ g →
      Relation.ReflTransGen (EdgeStep K U) {q, a} {q, b} := by
    intro f g a b hf hg ha hb
    obtain ⟨n, hn⟩ := h.spine.link q ⟨hq, by simpa using hqA⟩
    have hstep : ∀ {f a b}, f ∈ Γ → a ∈ f → b ∈ f → EdgeStep K U {q, a} {q, b} :=
      fun {f a b} hf ha hb ↦ ⟨(hΓ hf).2.2 a ha, (hΓ hf).2.2 b hb, K.down_closed (hΓ hf).1
        (by simp [Finset.insert_subset_iff, ha, hb]) ⟨q, by simp⟩⟩
    have key : ∀ b ∈ g, Relation.ReflTransGen (EdgeStep K U) {q, a} {q, b} := by
      have hfg := hn.connected f hf g hg
      clear hg hb b
      induction hfg with
      | refl => exact fun b hb ↦ .single (hstep hf ha hb)
      | tail _ hpr ih =>
        obtain ⟨-, hr, z, hz⟩ := hpr
        obtain ⟨hzp, hzr⟩ := Finset.mem_inter.1 hz
        exact fun b hb ↦ (ih z hzp).tail (hstep hr hzr hb)
    exact key b hb
  have hto : ∀ {u}, u ∈ U → ∃ f ∈ Γ, ∃ a ∈ f, Relation.ReflTransGen (EdgeStep K U) u {q, a} := by
    intro u hu
    obtain ⟨huK, hqu, hu2, huS⟩ : u ∈ K.faces ∧ q ∈ u ∧ u.card = 2 ∧ u ∉ S := by
      rw [hU] at hu
      exact hu
    by_cases huA : ↑u ⊆ A
    · obtain ⟨t, ⟨ht, htA⟩, hut, ht3⟩ := h.spine.exists_triangle u ⟨huK, huA⟩
      obtain ⟨a, ha, haq⟩ := Finset.exists_mem_ne (s := u) (by omega) q
      refine ⟨t.erase q, (mem_linkEdges_restrict h.spine.finite).2 ⟨Finset.notMem_erase q t,
        by rw [Finset.card_erase_of_mem (hut hqu), ht3],
        by rw [Finset.insert_erase (hut hqu)]; exact ⟨ht, htA⟩⟩, a,
        Finset.mem_erase.2 ⟨haq, hut ha⟩, ?_⟩
      rw [show ({q, a} : Finset E) = u from Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hqu, ha]) (by rw [Finset.card_pair haq.symm, hu2])]
    · set T := outerClass K A {q} u
      have hT : IsClassAt K A {q} T := ⟨u, ⟨huK, by simpa using hqu, huA⟩, rfl⟩
      obtain ⟨f, hf, σ, hσ, hfσ⟩ := h.exists_bounds_vertex hq hqA hT
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < f.card by
        rw [((mem_linkEdges_restrict h.spine.finite).1 hf).2.1]; norm_num)
      obtain ⟨v, hvσ, hvA⟩ := Set.not_subset.1 (hT.eq_outerClass hσ).1.2.2
      have hsub : ({q, v} : Finset E) ⊆ σ := Finset.insert_subset
        (hfσ (Finset.mem_insert_self q f)) (Finset.singleton_subset_iff.2 hvσ)
      have hvT : ({q, v} : Finset E) ∈ T := mem_of_comparable hT hσ
        ⟨K.down_closed (hT.eq_outerClass hσ).1.1 hsub (Finset.insert_nonempty q _), by simp,
          fun hA ↦ hvA (hA (by simp))⟩ (.inr hsub)
      have hv2 : ({q, v} : Finset E).card = 2 := Finset.card_pair fun hqv ↦ hvA (hqv ▸ hqA)
      have hin : ∀ {x}, x ∈ T → x.card = 2 → x ∈ U := fun {x} hx hx2 ↦ hU.symm ▸
        ⟨(hT.eq_outerClass hx).1.1, (hT.eq_outerClass hx).1.2.1 (Finset.mem_singleton_self q),
          hx2, fun hxS ↦ huS (hS.eq_of_mem hT hxS hx ▸ .refl)⟩
      refine ⟨f, hf, a, ha, (Relation.ReflTransGen.mono
        (fun x y hxy ↦ ⟨hin hxy.1.1 hxy.1.2, hin hxy.2.1.1 hxy.2.1.2, hxy.2.2⟩) _ _
        (edgeStep_class hqA hT .refl hu2 hvT hv2)).tail
        ⟨hin hvT hv2, (hΓ hf).2.2 a ha, K.down_closed (hT.eq_outerClass hσ).1.1
          (Finset.union_subset hsub (by
            simp [Finset.insert_subset_iff, hfσ (Finset.mem_insert_self q f),
              hfσ (Finset.mem_insert_of_mem ha)]))
          ⟨q, by simp⟩⟩⟩
  obtain ⟨f, hf, a, ha, hua⟩ := hto hu
  obtain ⟨g, hg, b, hb, hwb⟩ := hto hw
  exact (hua.trans (hspine hf hg ha hb)).trans (edgeStep_symm hwb)

section Link

variable (hc : IsCentreMap K c) (hq : {q} ∈ K.faces) (hqA : q ∈ A)


include hq hqA in
/-- The derived link of a vertex of the spine is a sphere of triangles. -/
theorem derivedLink_sphere : IsSurface (derivedLink h.finite hc q) ∧
    TriangleSurface.IsConnected (derivedLink h.finite hc q) ∧
    boundary (derivedLink h.finite hc q) = ∅ ∧ IsAcyclic (derivedLink h.finite hc q) := by
  obtain ⟨U, f, hf, hqU, hqb⟩ := h.chart q hqA hq
  have hsp := (isSubdivision_derived hc).space_eq
  have hq' : ({q} : Finset E) ∈ (derived K c hc).faces :=
    singleton_mem_derived.2 ⟨{q}, hq, hc.apply_singleton hq⟩
  rw [← hsp] at hf hqb
  have hfin := finite_derived (hc := hc) h.finite
  obtain ⟨hS, hconn⟩ := isSurface_linkTriangles hfin hf hq' hqU
  have hb : boundary (derivedLink h.finite hc q) = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne ↦ hqb ((boundary_linkTriangles_nonempty hfin hf hq' hqU).1 hne)
  refine ⟨hS, hconn, hb, hS.isAcyclic_of_eulerChar_eq_two hconn hb ?_⟩
  rw [eulerChar_linkTriangles hfin hf hq' hqU, if_neg hqb]

include hq hqA in
/-- The triangles of the derived link are those of the flags. -/
theorem mem_derivedLink {Y : Finset E} :
    Y ∈ derivedLink h.finite hc q ↔ ∃ e t P, IsLinkFlag K q e t P ∧ Y = {c e, c t, c P} := by
  classical
  rw [mem_linkTriangles]
  constructor
  · rintro ⟨hqY, ⟨C, hC, -, hCY⟩, hY3⟩
    have hinj : InjOn c (C : Set (Finset E)) := hc.injOn.mono hC.1
    have hC4 : C.card = 4 := by
      rw [← Finset.card_image_of_injOn hinj, hCY, Finset.card_insert_of_notMem hqY, hY3]
    obtain ⟨a, ha, hac⟩ := Finset.mem_image.1 (hCY.symm ▸ Finset.mem_insert_self q Y)
    have haq : a = {q} := face_eq_of_mem_openFace (hC.1 a ha) hq (hc a (hC.1 a ha))
      (by rw [hac, openFace_singleton]; rfl)
    subst haq
    have hmem : ∀ {σ}, σ ∈ C.erase {q} → q ∈ σ ∧ 2 ≤ σ.card ∧ σ.card ≤ 4 := by
      intro σ hσ
      obtain ⟨hne, hσC⟩ := Finset.mem_erase.1 hσ
      have hsub : {q} ⊆ σ := (hC.2 _ ha σ hσC).resolve_right fun hs ↦ hne
        ((Finset.subset_singleton_iff.1 hs).resolve_left
          (K.nonempty_of_mem_faces (hC.1 σ hσC)).ne_empty)
      have := Finset.card_lt_card (hsub.ssubset_of_ne hne.symm)
      have hqσ := Finset.singleton_subset_iff.1 hsub
      rw [Finset.card_singleton] at this
      exact ⟨hqσ, this, h.card_le_four (hC.1 σ hσC) hqσ hqA⟩
    have heq : ∀ {σ τ}, σ ∈ C.erase {q} → τ ∈ C.erase {q} → σ.card = τ.card → σ = τ :=
      fun {σ τ} hσ hτ hcard ↦ (hC.2 σ (Finset.mem_of_mem_erase hσ) τ
        (Finset.mem_of_mem_erase hτ)).elim (fun hs ↦ Finset.eq_of_subset_of_card_le hs hcard.ge)
        fun hs ↦ (Finset.eq_of_subset_of_card_le hs hcard.le).symm
    have himg : (C.erase {q}).image Finset.card = {2, 3, 4} := by
      refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hn
        have := hmem hσ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · rw [Finset.card_image_of_injOn fun σ hσ τ hτ ↦ heq hσ hτ, Finset.card_erase_of_mem ha, hC4]
        rfl
    have hget : ∀ n ∈ ({2, 3, 4} : Finset ℕ), ∃ σ ∈ C.erase {q}, σ.card = n := fun n hn ↦
      Finset.mem_image.1 (himg ▸ hn)
    obtain ⟨e, he, he2⟩ := hget 2 (by simp)
    obtain ⟨t, ht, ht3⟩ := hget 3 (by simp)
    obtain ⟨P, hP, hP4⟩ := hget 4 (by simp)
    have hsub : ∀ {σ τ}, σ ∈ C.erase {q} → τ ∈ C.erase {q} → σ.card < τ.card → σ ⊆ τ :=
      fun {σ τ} hσ hτ hlt ↦ (hC.2 σ (Finset.mem_of_mem_erase hσ) τ
        (Finset.mem_of_mem_erase hτ)).resolve_right fun hs ↦ (Finset.card_le_card hs).not_gt hlt
    have hF : IsLinkFlag K q e t P := ⟨hC.1 P (Finset.mem_of_mem_erase hP), hP4,
      hsub ht hP (by omega), ht3, hsub he ht (by omega), he2, (hmem he).1⟩
    refine ⟨e, t, P, hF, ?_⟩
    have hC3 : ({e, t, P} : Finset (Finset E)) = C.erase {q} := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, he, ht, hP])
      (by rw [Finset.card_erase_of_mem ha, hC4, Finset.card_eq_three.2 ⟨e, t, P,
        fun hh ↦ by rw [hh] at he2; omega, fun hh ↦ by rw [hh] at he2; omega,
        fun hh ↦ by rw [hh] at ht3; omega, rfl⟩])
    rw [← Finset.erase_insert hqY, ← hCY,
      show (C.image c).erase q = (C.erase {q}).image c by
        conv_lhs => rw [← Finset.insert_erase ha, Finset.image_insert, hac]
        refine Finset.erase_insert fun hin ↦ ?_
        obtain ⟨σ, hσ, hσq⟩ := Finset.mem_image.1 hin
        exact Finset.ne_of_mem_erase hσ (hinj (Finset.mem_of_mem_erase hσ) ha (hσq.trans hac.symm)),
      ← hC3]
    simp [Finset.image_insert]
  · rintro ⟨e, t, P, hF, rfl⟩
    have hqn : q ∉ ({c e, c t, c P} : Finset E) := fun hin ↦ by
      rw [← hc.apply_singleton hq] at hin
      have h1 := hF.card_edge
      have h2 := hF.card_triangle
      have h3 := hF.card_tetrahedron
      rcases hF.eq_of_mem hc hq hin with hh | hh | hh
      · rw [← hh, Finset.card_singleton] at h1; omega
      · rw [← hh, Finset.card_singleton] at h2; omega
      · rw [← hh, Finset.card_singleton] at h3; omega
    refine ⟨hqn, ⟨{{q}, e, t, P}, ⟨?_, ?_⟩, Finset.insert_nonempty _ _,
      by simp [Finset.image_insert, hc.apply_singleton hq]⟩, hF.card_eq hc⟩
    · simp [hq, hF.edge_mem, hF.triangle_mem, hF.mem_faces]
    · have h1 : ({q} : Finset E) ⊆ e := Finset.singleton_subset_iff.2 hF.mem_edge
      have h2 := hF.subset_triangle
      have h3 := hF.subset_tetrahedron
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      exacts [.inl subset_rfl, .inl h1, .inl (h1.trans h2), .inl ((h1.trans h2).trans h3),
        .inr h1, .inl subset_rfl, .inl h2, .inl (h2.trans h3), .inr (h1.trans h2), .inr h2,
        .inl subset_rfl, .inl h3, .inr ((h1.trans h2).trans h3), .inr (h2.trans h3), .inr h3,
        .inl subset_rfl]

include hq hqA in
/-- Flags at edges joined by steps in a set are joined across edges all of whose flags have
their edges in the set. -/
theorem reflTransGen_adj_derivedLink {U : Set (Finset E)}
    (hU : ∀ x ∈ U, q ∈ x ∧ x.card = 2) (hstep : Relation.ReflTransGen (EdgeStep K U) e e')
    (heU : e ∈ U) (hF : IsLinkFlag K q e t P) (hF' : IsLinkFlag K q e' t' P') :
    Relation.ReflTransGen
      (Adj (derivedLink h.finite hc q) fun X ↦ ∀ x y z,
        IsLinkFlag K q x y z → X ⊆ {c x, c y, c z} → x ∈ U)
      {c e, c t, c P} {c e', c t', c P'} := by
  classical
  obtain ⟨hS, -, -, -⟩ := h.derivedLink_sphere hc hq hqA
  have hY : ∀ {e t P}, IsLinkFlag K q e t P →
      ({c e, c t, c P} : Finset E) ∈ derivedLink h.finite hc q :=
    fun hF ↦ (h.mem_derivedLink hc hq hqA).2 ⟨_, _, _, hF, rfl⟩
  -- flags with one edge are joined around its centre
  have hsame : ∀ {e t P t' P'}, e ∈ U → IsLinkFlag K q e t P → IsLinkFlag K q e t' P' →
      Relation.ReflTransGen
        (Adj (derivedLink h.finite hc q) fun X ↦ ∀ x y z,
        IsLinkFlag K q x y z → X ⊆ {c x, c y, c z} → x ∈ U)
        {c e, c t, c P} {c e, c t', c P'} := by
    intro e t P t' P' heU hF hF'
    refine Relation.ReflTransGen.mono ?_ _ _
      (hS.star_connected (c e) _ (hY hF) (by simp) _ (hY hF') (by simp))
    rintro a b ⟨ha, hb, X, hX, heX, hXa, hXb⟩
    refine ⟨ha, hb, X, hX, fun x y z hF'' hsub ↦ ?_, hXa, hXb⟩
    have h2 := hF.card_edge
    rcases hF''.eq_of_mem hc hF.edge_mem (hsub heX) with rfl | rfl | rfl
    · exact heU
    · have := hF''.card_triangle; omega
    · have := hF''.card_tetrahedron; omega
  induction hstep generalizing t' P' with
  | refl => exact hsame heU hF hF'
  | @tail a b hea hab ih =>
    obtain ⟨haU, hbU, hK⟩ := hab
    obtain ⟨hqa, ha2⟩ := hU a haU
    obtain ⟨hqb, hb2⟩ := hU b hbU
    have haK : a ∈ K.faces := K.down_closed hK Finset.subset_union_left ⟨q, hqa⟩
    rcases eq_or_ne a b with rfl | hne
    · exact ih hF'
    obtain ⟨t₁, P₁, hF₁, hsub⟩ := h.exists_flag hqA haK ha2 hqa
      (C := {a ∪ b}) ⟨by simpa using hK, by simp⟩ (by simp)
    have hlt := Finset.card_lt_card ((Finset.subset_union_left (s₂ := b)).ssubset_of_ne
      (a := a) fun hh ↦ hne (Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans hh.ge) (by omega)).symm)
    have hle : (a ∪ b).card ≤ 3 := by
      have := Finset.card_union_add_card_inter a b
      have : 0 < (a ∩ b).card := Finset.card_pos.2 ⟨q, Finset.mem_inter.2 ⟨hqa, hqb⟩⟩
      omega
    have ht₁ : a ∪ b = t₁ := by
      simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with hh | hh | hh
      · rw [hh] at hlt; omega
      · exact hh
      · rw [hh, hF₁.card_tetrahedron] at hle; omega
    have hF₂ : IsLinkFlag K q b t₁ P₁ := ⟨hF₁.mem_faces, hF₁.card_tetrahedron,
      hF₁.subset_tetrahedron, hF₁.card_triangle, ht₁ ▸ Finset.subset_union_right, hb2, hqb⟩
    refine ((ih hF₁).tail ⟨hY hF₁, hY hF₂, {c t₁, c P₁}, mem_edges.2
      ⟨Finset.card_pair fun hh ↦ ?_, _, hY hF₁, by simp [Finset.subset_iff]⟩,
      fun x y z hF'' hXs ↦ ?_, by simp [Finset.subset_iff], by simp [Finset.subset_iff]⟩).trans
      (hsame hbU hF₂ hF')
    · have h3 := hF₁.card_triangle
      rw [hc.injOn hF₁.triangle_mem hF₁.mem_faces hh, hF₁.card_tetrahedron] at h3
      omega
    · have h3 := hF₁.card_triangle
      have hy : t₁ = y := by
        rcases hF''.eq_of_mem hc hF₁.triangle_mem (hXs (by simp)) with hh | hh | hh
        · rw [hh, hF''.card_edge] at h3; omega
        · exact hh
        · rw [hh, hF''.card_tetrahedron] at h3; omega
      rcases eq_or_eq_of_subset_union ha2 hqa hb2 hqb hF''.card_edge hF''.mem_edge
        (by rw [ht₁, hy]; exact hF''.subset_triangle) with rfl | rfl
      exacts [haU, hbU]

include hc hq hqA in
/-- An outer part at a vertex of the spine is a disc, its rim being what is below it. -/
theorem isPLCell_chainSet_vertex (i : BlockIndex K A) (hi : IsClassAt K A {q} i.1) :
    IsPLCell 1 (chainSet K c i.1) (lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i) := by
  classical
  rw [lowerPart_outer hq (by simpa using hqA) i hi]
  generalize i.1 = S at hi ⊢
  have hmem : ∀ {ρ}, ρ ∈ S → IsOuterAt K A {q} ρ := fun hρ ↦ (hi.eq_outerClass hρ).1
  have hqm : ∀ {ρ}, ρ ∈ S → q ∈ ρ := fun hρ ↦ (hmem hρ).2.1 (Finset.mem_singleton_self q)
  obtain ⟨hS, hconn, hb, hac⟩ := h.derivedLink_sphere hc hq hqA
  have hedge : ∀ {ρ}, ρ ∈ S → ∀ {v}, v ∈ ρ → v ∉ A →
      ({q, v} : Finset E) ∈ S ∧ ({q, v} : Finset E).card = 2 := by
    intro ρ hρ v hv hvA
    have hsub : ({q, v} : Finset E) ⊆ ρ :=
      Finset.insert_subset (hqm hρ) (Finset.singleton_subset_iff.2 hv)
    exact ⟨mem_of_comparable hi hρ ⟨K.down_closed (hmem hρ).1 hsub (Finset.insert_nonempty q _),
      by simp, fun hA ↦ hvA (hA (by simp))⟩ (.inr hsub),
      Finset.card_pair fun hqv ↦ hvA (hqv ▸ hqA)⟩
  set D := (derivedLink h.finite hc q).filter fun Y ↦ ∃ u ∈ S, u.card = 2 ∧ c u ∈ Y
  have hY : ∀ {e t P}, IsLinkFlag K q e t P →
      ({c e, c t, c P} : Finset E) ∈ derivedLink h.finite hc q :=
    fun hF ↦ (h.mem_derivedLink hc hq hqA).2 ⟨_, _, _, hF, rfl⟩
  have hD : ∀ {e t P}, IsLinkFlag K q e t P →
      (({c e, c t, c P} : Finset E) ∈ D ↔ e ∈ S) := by
    intro e t P hF
    simp only [D, Finset.mem_filter, hY hF, true_and]
    refine ⟨fun ⟨u, hu, hu2, hin⟩ ↦ ?_, fun he ↦ ⟨e, he, hF.card_edge, by simp⟩⟩
    rcases hF.eq_of_mem hc (hmem hu).1 hin with rfl | rfl | rfl
    · exact hu
    · have := hF.card_triangle; omega
    · have := hF.card_tetrahedron; omega
  have hDflag : ∀ {Y}, Y ∈ D → ∃ e t P, IsLinkFlag K q e t P ∧ e ∈ S ∧ t ∈ S ∧ P ∈ S ∧
      Y = {c e, c t, c P} := by
    intro Y hYD
    obtain ⟨e, t, P, hF, rfl⟩ := (h.mem_derivedLink hc hq hqA).1 (Finset.mem_filter.1 hYD).1
    have he := (hD hF).1 hYD
    have ht := mem_of_comparable hi he ⟨hF.triangle_mem, Finset.singleton_subset_iff.2
      (hF.subset_triangle hF.mem_edge), fun hA ↦ (hmem he).2.2
        ((Finset.coe_subset.2 hF.subset_triangle).trans hA)⟩ (.inl hF.subset_triangle)
    exact ⟨e, t, P, hF, he, ht, mem_of_comparable hi ht ⟨hF.mem_faces,
      Finset.singleton_subset_iff.2 (hF.subset_tetrahedron (hF.subset_triangle hF.mem_edge)),
      fun hA ↦ (hmem ht).2.2 ((Finset.coe_subset.2 hF.subset_tetrahedron).trans hA)⟩
        (.inl hF.subset_tetrahedron), rfl⟩
  have hUS : ∀ x ∈ {x | x ∈ S ∧ x.card = 2}, q ∈ x ∧ x.card = 2 := fun x hx ↦ ⟨hqm hx.1, hx.2⟩
  -- the triangles of the class are joined, and so are the others
  have hDconn : TriangleSurface.IsConnected D := by
    obtain ⟨σ, hσ⟩ := hi.nonempty
    obtain ⟨v, hv, hvA⟩ := Set.not_subset.1 (hmem hσ).2.2
    obtain ⟨t, P, hF, -⟩ := h.exists_flag hqA (hmem (hedge hσ hv hvA).1).1 (hedge hσ hv hvA).2
      (by simp) (C := ∅) ⟨by simp, by simp⟩ (by simp)
    refine ⟨⟨_, (hD hF).2 (hedge hσ hv hvA).1⟩, fun Y hYD Y' hYD' ↦ ?_⟩
    obtain ⟨e, t, P, hF, he, -, -, rfl⟩ := hDflag hYD
    obtain ⟨e', t', P', hF', he', -, -, rfl⟩ := hDflag hYD'
    have hpath := h.reflTransGen_adj_derivedLink hc hq hqA hUS
      (edgeStep_class hqA hi he hF.card_edge he' hF'.card_edge) ⟨he, hF.card_edge⟩ hF hF'
    refine Relation.ReflTransGen.mono ?_ _ _ hpath
    rintro a b ⟨ha, hb', X, hX, hall, hXa, hXb⟩
    have hin : ∀ {Y}, Y ∈ (derivedLink h.finite hc q) → X ⊆ Y → Y ∈ D := by
      intro Y hY' hXY
      obtain ⟨x, y, z, hF'', rfl⟩ := (h.mem_derivedLink hc hq hqA).1 hY'
      exact (hD hF'').2 (hall x y z hF'' hXY).1
    exact ⟨hin ha hXa, hin hb' hXb, X, mem_edges.2 ⟨(mem_edges.1 hX).1, a, hin ha hXa, hXa⟩,
      trivial, hXa, hXb⟩
  have hrest : ∀ Y ∈ derivedLink h.finite hc q, Y ∉ D → ∀ Y' ∈ derivedLink h.finite hc q,
      Y' ∉ D →
      Relation.ReflTransGen (Adj (derivedLink h.finite hc q) (· ∉ edges D)) Y Y' := by
    intro Y hY₁ hYD Y' hY₂ hYD'
    obtain ⟨e, t, P, hF, rfl⟩ := (h.mem_derivedLink hc hq hqA).1 hY₁
    obtain ⟨e', t', P', hF', rfl⟩ := (h.mem_derivedLink hc hq hqA).1 hY₂
    rw [hD hF] at hYD
    rw [hD hF'] at hYD'
    set U := {x | x ∈ K.faces ∧ q ∈ x ∧ x.card = 2 ∧ x ∉ S}
    have he : e ∈ U := ⟨hF.edge_mem, hF.mem_edge, hF.card_edge, hYD⟩
    have he' : e' ∈ U := ⟨hF'.edge_mem, hF'.mem_edge, hF'.card_edge, hYD'⟩
    refine Relation.ReflTransGen.mono ?_ _ _ (h.reflTransGen_adj_derivedLink hc hq hqA
      (U := U) (fun x hx ↦ ⟨hx.2.1, hx.2.2.1⟩) (h.edgeStep_compl hq hqA hi rfl he he') he hF hF')
    rintro a b ⟨ha, hb', X, hX, hall, hXa, hXb⟩
    refine ⟨ha, hb', X, hX, fun hXD ↦ ?_, hXa, hXb⟩
    obtain ⟨-, Z, hZ, hXZ⟩ := mem_edges.1 hXD
    obtain ⟨x, y, z, hF'', hx, -, -, rfl⟩ := hDflag hZ
    exact (hall x y z hF'' hXZ).2.2.2 hx
  have hout : ∃ Y ∈ derivedLink h.finite hc q, Y ∉ D := by
    obtain ⟨n, hn⟩ := h.spine.link q ⟨hq, by simpa using hqA⟩
    obtain ⟨f, hf⟩ := hn.nonempty
    obtain ⟨hqf, hf2, hK, hA⟩ := (mem_linkEdges_restrict h.spine.finite).1 hf
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < f.card by omega)
    have hsub : ({q, a} : Finset E) ⊆ insert q f := by simp [Finset.insert_subset_iff, ha]
    obtain ⟨t, P, hF, -⟩ := h.exists_flag hqA (K.down_closed hK hsub (Finset.insert_nonempty q _))
      (Finset.card_pair fun hqa ↦ hqf (hqa ▸ ha)) (by simp) (C := ∅) ⟨by simp, by simp⟩ (by simp)
    exact ⟨_, hY hF, fun hin ↦ (hmem ((hD hF).1 hin)).2.2
      ((Finset.coe_subset.2 hsub).trans hA)⟩
  have hdisc := isDisc_of_connected_sides hS hb hac hconn (Finset.filter_subset _ _) hDconn hout
    hrest
  have hK : ∀ Y ∈ D, Y ∈ (derived K c hc).faces := fun Y hYD ↦ by
    obtain ⟨e, t, P, hF, -, -, -, rfl⟩ := hDflag hYD
    exact (derived K c hc).down_closed ((mem_linkTriangles _).1 (hY hF)).2.1
      (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
  obtain ⟨j, hj, hrim⟩ := hdisc.exists_bijOn_plBall (g := id)
    (fun Y hYD ↦ (derived K c hc).indep (hK Y hYD)) fun Y hYD Y' hYD' ↦ by
      simp only [image_id, Finset.coe_inter]
      exact (derived K c hc).inter_subset_convexHull (hK Y hYD) (hK Y' hYD')
  simp only [image_id] at hj hrim
  refine ⟨j, ?_, hrim.trans ?_⟩
  · convert hj using 1
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun Y hYD ↦ ?_)
    · obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
      have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
      obtain ⟨m, hm, hle⟩ := exists_chain_bot hC hne
      obtain ⟨v, hv, hvA⟩ := Set.not_subset.1 (hmem (hCS hm)).2.2
      obtain ⟨hvS, hv2⟩ := hedge (hCS hm) hv hvA
      obtain ⟨t, P, hF, hsub⟩ := h.exists_flag hqA (hmem hvS).1 hv2 (by simp) hC fun σ hσ ↦
        Finset.insert_subset (hqm (hCS hσ)) (Finset.singleton_subset_iff.2 (hle σ hσ hv))
      refine mem_iUnion₂.2 ⟨_, (hD hF).2 hvS,
        convexHull_mono (Finset.coe_subset.2 ((Finset.image_subset_image hsub).trans ?_)) hxC⟩
      simp [Finset.image_insert]
    · obtain ⟨e, t, P, hF, he, ht, hP, rfl⟩ := hDflag hYD
      intro x hx
      refine mem_iUnion₂.2 ⟨{e, t, P}, ⟨⟨?_, ?_⟩, by simp [Set.insert_subset_iff, he, ht, hP]⟩,
        by simpa [Finset.image_insert] using hx⟩
      · simp [hF.edge_mem, hF.triangle_mem, hF.mem_faces]
      · simp [hF.subset_triangle, hF.subset_tetrahedron,
          hF.subset_triangle.trans hF.subset_tetrahedron]
  refine Subset.antisymm (iUnion₂_subset fun X hX ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨hXe, hX1⟩ := mem_boundary.1 hX
    obtain ⟨hX2, Y, hYD, hXY⟩ := mem_edges.1 hXe
    obtain ⟨e, t, P, hF, he, ht, hP, rfl⟩ := hDflag hYD
    have hone : ∀ {Z}, Z ∈ D → X ⊆ Z → Z = {c e, c t, c P} := fun hZ hXZ ↦
      Finset.card_le_one.1 hX1.le _ (Finset.mem_filter.2 ⟨hZ, hXZ⟩) _
        (Finset.mem_filter.2 ⟨hYD, hXY⟩)
    have hceX : c e ∉ X := by
      intro hin
      have h2 : degree (derivedLink h.finite hc q) X = 2 :=
        TriangleSurface.degree_eq_two hS.degree_le
        (Finset.mem_sdiff.2 ⟨mem_edges.2 ⟨hX2, _, hY hF, hXY⟩, by simp [hb]⟩)
      obtain ⟨Z, hZ, hZne⟩ := Finset.exists_mem_ne
        (s := (derivedLink h.finite hc q).filter (X ⊆ ·)) (by rw [← degree, h2]; norm_num)
        {c e, c t, c P}
      obtain ⟨hZL, hXZ⟩ := Finset.mem_filter.1 hZ
      obtain ⟨x, y, z, hF', rfl⟩ := (h.mem_derivedLink hc hq hqA).1 hZL
      refine hZne (hone ((hD hF').2 ?_) hXZ)
      have h2' := hF.card_edge
      rcases hF'.eq_of_mem hc hF.edge_mem (hXZ hin) with rfl | rfl | rfl
      · exact he
      · have := hF'.card_triangle; omega
      · have := hF'.card_tetrahedron; omega
    have hXeq : X = {c t, c P} := Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases Finset.mem_insert.1 (hXY hy) with rfl | hy'
      · exact absurd hy hceX
      · exact hy') (Finset.card_le_two.trans hX2.ge)
    obtain ⟨b, hbt, hbe⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := e) (t := t)
      (by rw [hF.card_edge, hF.card_triangle]; omega)
    have hqb : q ≠ b := fun hh ↦ hbe (hh ▸ hF.mem_edge)
    have hbA : b ∈ A := by
      by_contra hbA
      obtain ⟨hbS, hb2⟩ := hedge ht hbt hbA
      have hF' : IsLinkFlag K q {q, b} t P := ⟨hF.mem_faces, hF.card_tetrahedron,
        hF.subset_tetrahedron, hF.card_triangle,
        Finset.insert_subset (hqm ht) (Finset.singleton_subset_iff.2 hbt), hb2, by simp⟩
      have hin : c {q, b} ∈ ({c e, c t, c P} : Finset E) := by
        rw [← hone ((hD hF').2 hbS) (by rw [hXeq]; simp [Finset.subset_iff])]
        simp
      rcases hF.eq_of_mem hc hF'.edge_mem hin with hh | hh | hh
      · exact hbe (hh ▸ by simp)
      · have := hF.card_triangle; rw [← hh] at this; omega
      · have := hF.card_tetrahedron; rw [← hh] at this; omega
    have hrim : ∀ {ρ}, ρ ∈ S → t ⊆ ρ →
        ρ ∈ {ρ ∈ S | ∃ u, ↑u ⊆ A ∧ {q} ⊂ u ∧ u ⊆ ρ} := fun hρ hsub ↦
      ⟨hρ, {q, b}, by simp [Set.insert_subset_iff, hqA, hbA],
        (Finset.singleton_subset_iff.2 (by simp)).ssubset_of_ne fun hh ↦ hqb (by
          have : b ∈ ({q} : Finset E) := hh ▸ by simp
          exact (Finset.mem_singleton.1 this).symm),
        Finset.insert_subset (hqm hρ) (Finset.singleton_subset_iff.2 (hsub hbt))⟩
    intro x hx
    refine mem_iUnion₂.2 ⟨{t, P}, ⟨⟨by simp [hF.triangle_mem, hF.mem_faces],
      by simp [hF.subset_tetrahedron]⟩, ?_⟩, by simpa [hXeq] using hx⟩
    rw [Finset.coe_pair]
    exact Set.insert_subset (hrim ht subset_rfl)
      (Set.singleton_subset_iff.2 (hrim hP hF.subset_tetrahedron))
  · obtain ⟨C, ⟨hC, hCR⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨m, hm, hle⟩ := exists_chain_bot hC hne
    obtain ⟨hmS, u, huA, hqu, hum⟩ := hCR hm
    obtain ⟨b, hbu, hbq⟩ := Finset.exists_of_ssubset hqu
    rw [Finset.mem_singleton] at hbq
    obtain ⟨v, hv, hvA⟩ := Set.not_subset.1 (hmem hmS).2.2
    obtain ⟨hvS, hv2⟩ := hedge hmS hv hvA
    set t : Finset E := {q, v, b}
    have htm : t ⊆ m := by simp [t, Finset.insert_subset_iff, hqm hmS, Finset.mem_coe.1 hv, hum hbu]
    have ht3 : t.card = 3 := Finset.card_eq_three.2 ⟨q, v, b, fun hh ↦ hvA (hh ▸ hqA),
      Ne.symm hbq, fun hh ↦ hvA (hh ▸ huA hbu), rfl⟩
    have hevt : ({q, v} : Finset E) ⊆ t := by simp [t, Finset.insert_subset_iff]
    have hC' : IsFaceChain K (insert t C) :=
      ⟨Finset.forall_mem_insert _ _ _ |>.2
        ⟨K.down_closed (hmem hmS).1 htm ⟨q, by simp [t]⟩, hC.1⟩, fun a ha b' hb' ↦ by
      rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb' with rfl | hb'
      exacts [.inl subset_rfl, .inl (htm.trans (hle b' hb')), .inr (htm.trans (hle a ha)),
        hC.2 a ha b' hb']⟩
    obtain ⟨t', P, hF, hsub⟩ := h.exists_flag hqA (hmem hvS).1 hv2 (by simp) hC' fun σ hσ ↦ by
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      exacts [hevt, hevt.trans (htm.trans (hle σ hσ))]
    have ht' : t = t' := by
      have hin := hsub (Finset.mem_insert_self t C)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with hh | hh | hh
      · rw [hh, hv2] at ht3; omega
      · exact hh
      · rw [hh, hF.card_tetrahedron] at ht3; omega
    subst ht'
    refine mem_iUnion₂.2 ⟨{c t, c P}, mem_boundary.2 ⟨?_, ?_⟩,
      convexHull_mono (Finset.coe_subset.2 fun y hy ↦ ?_) hxC⟩
    · exact mem_edges.2 ⟨Finset.card_pair fun hh ↦ by
        rw [hc.injOn hF.triangle_mem hF.mem_faces hh, hF.card_tetrahedron] at ht3; omega,
        _, (hD hF).2 hvS, by simp [Finset.subset_iff]⟩
    · refine Finset.card_eq_one.2 ⟨{c {q, v}, c t, c P}, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨(hD hF).2 hvS, by simp [Finset.subset_iff]⟩, fun Z hZ ↦ ?_⟩⟩
      obtain ⟨hZD, hXZ⟩ := Finset.mem_filter.1 hZ
      obtain ⟨x', y, z, hF', hx', -, -, rfl⟩ := hDflag hZD
      have hy : t = y := by
        rcases hF'.eq_of_mem hc hF.triangle_mem (hXZ (by simp)) with hh | hh | hh
        · rw [hh, hF'.card_edge] at ht3; omega
        · exact hh
        · rw [hh, hF'.card_tetrahedron] at ht3; omega
      have hz : P = z := by
        have h4 := hF.card_tetrahedron
        rcases hF'.eq_of_mem hc hF.mem_faces (hXZ (by simp)) with hh | hh | hh
        · rw [hh, hF'.card_edge] at h4; omega
        · rw [hh, hF'.card_triangle] at h4; omega
        · exact hh
      subst hy hz
      rcases eq_or_eq_of_subset_union (w := {q, b}) hv2 (by simp)
          (Finset.card_pair (Ne.symm hbq)) (by simp) hF'.card_edge hF'.mem_edge
          (hF'.subset_triangle.trans (by simp [t])) with rfl | rfl
      · rfl
      · exact absurd (show (({q, b} : Finset E) : Set E) ⊆ A by
          simp [Set.insert_subset_iff, hqA, huA hbu]) (hmem hx').2.2
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hy
      have hin := hsub (Finset.mem_insert_of_mem hσ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin ⊢
      rcases hin with rfl | rfl | rfl
      · have := Finset.card_le_card (htm.trans (hle _ hσ)); omega
      · exact .inl rfl
      · exact .inr rfl

end Link

end IsInteriorSpine

/-- A spine whose points all have charts in the interior of a 3-manifold is thickened. -/
theorem isThickened_of_charts [FiniteDimensional ℝ E] (hK : K.faces.Finite)
    (hspine : IsSpineComplex (restrict K A)) (hfull : fullSet K A = A) (hc : IsCentreMap K c)
    (hchart : ∀ x ∈ A, x ∈ K.space →
      ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U ∧ x ∉ plBoundary 3 K.space) :
    IsThickened K c A := by
  have h : IsInteriorSpine K A := ⟨hK, hspine, fun q hqA hq ↦
    hchart q hqA (K.convexHull_subset_space hq (by simp))⟩
  have hvert : ∀ {q}, {q} ∈ (restrict K A).faces → {q} ∈ K.faces ∧ q ∈ A := fun hq ↦
    ⟨hq.1, hq.2 (by simp)⟩
  refine ⟨hK, hfull, hspine, fun t ht hc3 ↦ h.ncard_classes_triangle ht.1 ht.2 hc3, ?_,
    fun e he he2 U hU ↦ h.ncard_bounds_edge he.1 he.2 he2 hU,
    fun q hq U hU ↦ h.exists_bounds_vertex (hvert hq).1 (hvert hq).2 hU,
    fun q hq hn ↦ h.classes_zero (hvert hq).1 (hvert hq).2 hn,
    fun q hq hn ↦ h.classes_two (hvert hq).1 (hvert hq).2 hn,
    fun q hq hn ↦ h.classes_four (hvert hq).1 (hvert hq).2 hn, fun s hs i hi ↦ ⟨fun hc3 ↦
      h.subsingleton_chainSet_triangle hs.2 hc3 hi, fun n hn ↦ ?_⟩⟩
  · intro s t hs ht ht3 hst U S T hU hS hT hSU hTU
    obtain ⟨P, hP⟩ := hS.nonempty
    obtain ⟨P', hP'⟩ := hT.nonempty
    obtain ⟨hPo, rfl⟩ := hS.eq_outerClass hP
    obtain ⟨hPo', rfl⟩ := hT.eq_outerClass hP'
    by_contra hne
    exact h.outerClass_ne ht.1 ht.2 ht3 hst ((restrict K A).nonempty_of_mem_faces hs)
      ((mem_topFaces h.finite).2 ⟨hPo.1, h.card_eq_four ht.2 ht3 hPo⟩) hPo.2.1
      ((mem_topFaces h.finite).2 ⟨hPo'.1, h.card_eq_four ht.2 ht3 hPo'⟩) hPo'.2.1
      (fun hh ↦ hne (by rw [hh]))
      ((hU.eq_outerClass (hSU hP)).2.symm.trans (hU.eq_outerClass (hTU hP')).2)
  · obtain ⟨hsK, hsA⟩ := id hs
    have := (K.nonempty_of_mem_faces hsK).card_pos
    obtain ⟨h1, rfl⟩ | ⟨h2, rfl⟩ : s.card = 1 ∧ n = 1 ∨ s.card = 2 ∧ n = 0 := by omega
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
      exact h.isPLCell_chainSet_vertex hc hsK (hsA (by simp)) i hi
    · exact h.isPLCell_chainSet_edge hsK hsA h2 hc i hi

end Canon.GluingSpines
