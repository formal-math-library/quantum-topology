/-
The classes around a vertex of a spine in the interior of a 3-manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassPairs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SphereDisc
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkEuler

/-!
# The classes around a vertex of a spine in a 3-manifold

In the link sphere of a vertex every even set of edges of the link graph bounds, so the two
tetrahedra at a triangle of the spine are in different classes around each of its vertices and
edges, and the triangles reached by the classes are a face pattern of the link graph.  Hence there
are two, three or four classes, reaching what the faces of the graph reach.

## Main definitions and results

* `Canon.GluingSpines.IsInteriorSpine`: a spine in the interior of a 3-manifold.
* `Canon.GluingSpines.IsInteriorSpine.outerClass_ne`: the sides of a triangle are different.
* `Canon.GluingSpines.IsInteriorSpine.classes_zero`, `classes_two`, `classes_four`.
-/

noncomputable section

open Set Geometry
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {A : Set E} {q : E} {s σ τ t P P' : Finset E} {n : ℕ}

/-- A spine with a 3-manifold around each of its vertices, in its interior. -/
structure IsInteriorSpine (K : SimplicialComplex ℝ E) (A : Set E) : Prop where
  /-- There are finitely many faces. -/
  finite : K.faces.Finite
  /-- The subcomplex is a triangulated simple polyhedron. -/
  spine : IsSpineComplex (restrict K A)
  /-- Each vertex of the subcomplex is an interior point of a 3-manifold chart. -/
  chart : ∀ q ∈ A, {q} ∈ K.faces →
    ∃ U f, IsPLChartOn 3 K.space U f ∧ q ∈ U ∧ q ∉ plBoundary 3 K.space

/-- Membership among the edges of the link graph. -/
theorem mem_linkEdges_restrict (hL : (restrict K A).faces.Finite) {f : Finset E} :
    f ∈ linkEdges hL q ↔
      q ∉ f ∧ f.card = 2 ∧ insert q f ∈ K.faces ∧ ↑(insert q f) ⊆ A := by
  simp only [linkEdges, Finset.mem_image, Finset.mem_filter, mem_topFaces]
  constructor
  · rintro ⟨t, ⟨⟨⟨htK, htA⟩, hc⟩, hqt⟩, rfl⟩
    refine ⟨Finset.notMem_erase q t, by rw [Finset.card_erase_of_mem hqt, hc], ?_⟩
    rw [Finset.insert_erase hqt]
    exact ⟨htK, htA⟩
  · rintro ⟨hqf, hc, hK, hA⟩
    exact ⟨insert q f, ⟨⟨⟨hK, hA⟩, by rw [Finset.card_insert_of_notMem hqf, hc]⟩,
      Finset.mem_insert_self q f⟩, Finset.erase_insert hqf⟩

namespace IsInteriorSpine

variable [FiniteDimensional ℝ E] (h : IsInteriorSpine K A)
include h

omit [FiniteDimensional ℝ E] in
/-- Some point of the open face of a face at the spine has a chart around it. -/
theorem exists_chart (hs : s ∈ K.faces) (hqs : q ∈ s) (hqA : q ∈ A) :
    ∃ x ∈ openFace s, ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U := by
  obtain ⟨U, f, hf, hqU, -⟩ := h.chart q hqA
    (K.down_closed hs (Finset.singleton_subset_iff.2 hqs) (Finset.singleton_nonempty q))
  obtain ⟨x, hx, hxU⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (s : Set E) hqs)
    hf.isOpen hqU
  exact ⟨x, hx, U, f, hf, hxU⟩

/-- Each face at the spine is in a tetrahedron. -/
theorem exists_tetrahedron (hs : s ∈ K.faces) (hqs : q ∈ s) (hqA : q ∈ A) :
    ∃ P ∈ topFaces h.finite 3, s ⊆ P := by
  obtain ⟨x, hx, U, f, hf, hxU⟩ := h.exists_chart hs hqs hqA
  obtain ⟨P, hP, hsP⟩ := exists_facet_superset h.finite hs
  exact ⟨P, (mem_topFaces h.finite).2 ⟨hP.1, card_facet h.finite hf hx hxU hP hsP⟩, hsP⟩

/-- Faces at the spine have at most four vertices. -/
theorem card_le_four (hs : s ∈ K.faces) (hqs : q ∈ s) (hqA : q ∈ A) : s.card ≤ 4 := by
  obtain ⟨P, hP, hsP⟩ := h.exists_tetrahedron hs hqs hqA
  exact le_of_le_of_eq (Finset.card_le_card hsP) ((mem_topFaces h.finite).1 hP).2

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron is outside the spine. -/
theorem isOuterAt_tetrahedron (hP : P ∈ topFaces h.finite 3) (hsP : s ⊆ P) :
    IsOuterAt K A s P := by
  obtain ⟨hPK, hc⟩ := (mem_topFaces h.finite).1 hP
  refine ⟨hPK, hsP, fun hA ↦ ?_⟩
  have := h.spine.card_le P ⟨hPK, hA⟩
  omega

/-- The link of a vertex of the spine is a sphere of triangles. -/
theorem linkTriangles_sphere (hq : {q} ∈ K.faces) (hqA : q ∈ A) :
    IsSurface (linkTriangles h.finite q) ∧ TriangleSurface.IsConnected (linkTriangles h.finite q) ∧
      boundary (linkTriangles h.finite q) = ∅ ∧ IsAcyclic (linkTriangles h.finite q) := by
  obtain ⟨U, f, hf, hqU, hqb⟩ := h.chart q hqA hq
  obtain ⟨hS, hconn⟩ := isSurface_linkTriangles h.finite hf hq hqU
  have hb : boundary (linkTriangles h.finite q) = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne ↦ hqb ((boundary_linkTriangles_nonempty h.finite hf hq hqU).1 hne)
  refine ⟨hS, hconn, hb, hS.isAcyclic_of_eulerChar_eq_two hconn hb ?_⟩
  rw [eulerChar_linkTriangles h.finite hf hq hqU, if_neg hqb]

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron at the vertex as a triangle of the link. -/
theorem erase_mem_linkTriangles (hP : P ∈ topFaces h.finite 3) (hqP : q ∈ P) :
    P.erase q ∈ linkTriangles h.finite q :=
  Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨hP, hqP⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- An edge of the link as a triangle at the vertex. -/
theorem mem_edges_link (hP : P ∈ topFaces h.finite 3) (htP : t ⊆ P) (hc : t.card = 3)
    (hqt : q ∈ t) : t.erase q ∈ edges (linkTriangles h.finite q) :=
  mem_edges.2 ⟨by rw [Finset.card_erase_of_mem hqt, hc], P.erase q,
    h.erase_mem_linkTriangles hP (htP hqt), Finset.erase_subset_erase q htP⟩

/-- A triangle at a vertex of the spine is in exactly two tetrahedra, and they are the ones of
the link at its edge. -/
theorem coboundary_link (R : Finset E → ZMod 2) (hq : {q} ∈ K.faces) (hqA : q ∈ A)
    (ht : t ∈ K.faces) (hc : t.card = 3) (hqt : q ∈ t) :
    ∃ P₁ P₂, P₁ ≠ P₂ ∧ (topFaces h.finite 3).filter (t ⊆ ·) = {P₁, P₂} ∧
      coboundary (linkTriangles h.finite q) R (t.erase q) =
        R (P₁.erase q) + R (P₂.erase q) := by
  obtain ⟨hS, -, hb, -⟩ := h.linkTriangles_sphere hq hqA
  obtain ⟨P, hP, htP⟩ := h.exists_tetrahedron ht hqt hqA
  have he := h.mem_edges_link hP htP hc hqt
  have h2 := degree_linkTriangles h.finite (Finset.notMem_erase q t)
  rw [Finset.insert_erase hqt, TriangleSurface.degree_eq_two hS.degree_le
    (Finset.mem_sdiff.2 ⟨he, by simp [hb]⟩)] at h2
  obtain ⟨P₁, P₂, hne, hpair⟩ := Finset.card_eq_two.1 h2.symm
  refine ⟨P₁, P₂, hne, hpair, ?_⟩
  have hmem : ∀ {x}, x ∈ ({P₁, P₂} : Finset (Finset E)) → x ∈ topFaces h.finite 3 ∧ q ∈ x :=
    fun {x} hx ↦ by
      rw [← hpair, Finset.mem_filter] at hx
      exact ⟨hx.1, hx.2 hqt⟩
  have hfil : (linkTriangles h.finite q).filter (t.erase q ⊆ ·) =
      ({P₁, P₂} : Finset (Finset E)).image (·.erase q) := by
    rw [linkTriangles, Finset.filter_image, ← hpair, Finset.filter_filter]
    refine congrArg (Finset.image _) (Finset.filter_congr fun x _ ↦ ?_)
    constructor
    · rintro ⟨hqx, hsub⟩
      rw [← Finset.insert_erase hqt]
      exact Finset.insert_subset hqx (hsub.trans (Finset.erase_subset q x))
    · exact fun hsub ↦ ⟨hsub hqt, Finset.erase_subset_erase q hsub⟩
  rw [coboundary, hfil, Finset.image_insert, Finset.image_singleton,
    Finset.sum_pair fun he' ↦ hne ?_]
  rw [← Finset.insert_erase (hmem (x := P₁) (by simp)).2, he',
    Finset.insert_erase (hmem (x := P₂) (by simp)).2]

/-- A triangle at a vertex of the spine is in exactly two tetrahedra. -/
theorem card_tetrahedra (hqA : q ∈ A) (ht : t ∈ K.faces) (hc : t.card = 3) (hqt : q ∈ t) :
    ((topFaces h.finite 3).filter (t ⊆ ·)).card = 2 := by
  obtain ⟨P₁, P₂, hne, hpair, -⟩ := h.coboundary_link (fun _ ↦ 0)
    (K.down_closed ht (Finset.singleton_subset_iff.2 hqt) (Finset.singleton_nonempty q)) hqA ht hc
    hqt
  rw [hpair, Finset.card_pair hne]

/-- An even set of edges of the link graph bounds, and the side is constant on each class. -/
theorem exists_parity (hq : {q} ∈ K.faces) (hqA : q ∈ A) {z : Finset (Finset E)}
    (hz : IsEvenSet (linkEdges h.spine.finite q) z) :
    ∃ R : Finset E → ZMod 2,
      (∀ t ∈ K.faces, t.card = 3 → q ∈ t → ∀ P₁ P₂ : Finset E,
        (topFaces h.finite 3).filter (t ⊆ ·) = {P₁, P₂} → P₁ ≠ P₂ →
          R (P₁.erase q) + R (P₂.erase q) = if t.erase q ∈ z then 1 else 0) ∧
      ∀ σ, IsOuterAt K A {q} σ → ∀ τ ∈ outerClass K A {q} σ,
        ∀ P ∈ topFaces h.finite 3, σ ⊆ P → ∀ P' ∈ topFaces h.finite 3, τ ⊆ P' →
          R (P.erase q) = R (P'.erase q) := by
  classical
  obtain ⟨hS, -, hb, hac⟩ := h.linkTriangles_sphere hq hqA
  have hzsub : z ⊆ edges (linkTriangles h.finite q) := fun f hf ↦ by
    obtain ⟨hqf, hc, hK, -⟩ := (mem_linkEdges_restrict h.spine.finite).1 (hz.1 hf)
    obtain ⟨P, hP, htP⟩ := h.exists_tetrahedron hK (Finset.mem_insert_self q f) hqA
    have := h.mem_edges_link hP htP (by rw [Finset.card_insert_of_notMem hqf, hc])
      (Finset.mem_insert_self q f)
    rwa [Finset.erase_insert hqf] at this
  obtain ⟨R, hR⟩ := hac (fun f ↦ if f ∈ z then 1 else 0) fun v ↦ by
    rw [edgeSum, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]
    rw [Finset.filter_filter, show (edges (linkTriangles h.finite q)).filter
        (fun a ↦ v ∈ a ∧ a ∈ z) = z.filter (v ∈ ·) by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ha ↦ ⟨ha.2.2, ha.2.1⟩, fun ha ↦ ⟨hzsub ha.1, ha.2, ha.1⟩⟩]
    exact hz.2 v
  have htri : ∀ t ∈ K.faces, t.card = 3 → q ∈ t → ∀ P₁ P₂ : Finset E,
      (topFaces h.finite 3).filter (t ⊆ ·) = {P₁, P₂} → P₁ ≠ P₂ →
        R (P₁.erase q) + R (P₂.erase q) = if t.erase q ∈ z then 1 else 0 := by
    intro t ht hc hqt P₁ P₂ hpair hne
    obtain ⟨Q₁, Q₂, hne', hpair', hcob⟩ := h.coboundary_link R hq hqA ht hc hqt
    obtain ⟨P₀, hP₀, htP₀⟩ := h.exists_tetrahedron ht hqt hqA
    rw [hR _ (h.mem_edges_link hP₀ htP₀ hc hqt)] at hcob
    have hsum := congrArg (fun T : Finset (Finset E) ↦ ∑ x ∈ T, R (x.erase q))
      (hpair.symm.trans hpair')
    simp only [Finset.sum_pair hne, Finset.sum_pair hne'] at hsum
    rw [hsum]
    exact hcob.symm
  -- two tetrahedra at one outer face have one side
  have hbase : ∀ σ, IsOuterAt K A {q} σ → ∀ P ∈ topFaces h.finite 3, σ ⊆ P →
      ∀ P' ∈ topFaces h.finite 3, σ ⊆ P' → R (P.erase q) = R (P'.erase q) := by
    rintro σ ⟨hσ, hqσ, hσA⟩ P hP hσP P' hP' hσP'
    obtain ⟨x, hx, U, f, hf, hxU⟩ := h.exists_chart hσ (hqσ (Finset.mem_singleton_self q)) hqA
    rw [mem_topFaces] at hP hP'
    have := reflTransGen_adjAround h.finite hf hσ hx hxU hP.1 hσP hP.2 hP'.1 hσP' hP'.2
    clear hP' hσP'
    induction this with
    | refl => rfl
    | @tail a b _ hab ih =>
      obtain ⟨⟨ha, hσa, hac'⟩, ⟨hb', hσb, hbc⟩, hcard⟩ := hab
      rw [ih]
      rcases eq_or_ne a b with rfl | hne
      · rfl
      have hqt : q ∈ a ∩ b := Finset.mem_inter.2
        ⟨hσa (hqσ (Finset.mem_singleton_self q)), hσb (hqσ (Finset.mem_singleton_self q))⟩
      have htK : a ∩ b ∈ K.faces := K.down_closed ha Finset.inter_subset_left ⟨q, hqt⟩
      obtain ⟨P₁, P₂, hne', hpair, -⟩ := h.coboundary_link R hq hqA htK hcard hqt
      have hab' : (topFaces h.finite 3).filter (a ∩ b ⊆ ·) = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le ?_
          (by rw [hpair, Finset.card_pair hne, Finset.card_pair hne'])).symm
        simp [Finset.insert_subset_iff, mem_topFaces, ha, hb', hac', hbc]
      have h0 := htri _ htK hcard hqt a b hab' hne
      rw [if_neg, CharTwo.add_eq_zero] at h0
      · exact h0
      intro hmem
      obtain ⟨hqf, -, -, hA⟩ := (mem_linkEdges_restrict h.spine.finite).1 (hz.1 hmem)
      rw [Finset.insert_erase hqt] at hA
      exact hσA ((Finset.coe_subset.2 (Finset.subset_inter hσa hσb)).trans hA)
  refine ⟨R, htri, fun σ hσ τ hτ ↦ ?_⟩
  induction hτ with
  | refl => exact hbase σ hσ
  | @tail b b' _ hstep ih =>
    intro P hP hσP P' hP' hbP'
    obtain ⟨hb₁, hb₂, hcomp⟩ := hstep
    rcases hcomp with hbb | hbb
    · exact ih P hP hσP P' hP' (hbb.trans hbP')
    · obtain ⟨P'', hP'', hbP''⟩ :=
        h.exists_tetrahedron hb₁.1 (hb₁.2.1 (Finset.mem_singleton_self q)) hqA
      exact (ih P hP hσP P'' hP'' hbP'').trans
        (hbase b' hb₂ P'' hP'' (hbb.trans hbP'') P' hP' hbP')

/-- The two sides of a triangle of the spine are different classes at each of its faces. -/
theorem outerClass_ne (ht : t ∈ K.faces) (htA : ↑t ⊆ A) (hc : t.card = 3) (hst : s ⊆ t)
    (hs : s.Nonempty) (hP : P ∈ topFaces h.finite 3) (htP : t ⊆ P)
    (hP' : P' ∈ topFaces h.finite 3) (htP' : t ⊆ P') (hne : P ≠ P') :
    outerClass K A s P ≠ outerClass K A s P' := by
  obtain ⟨q, hqs⟩ := hs
  have hqt := hst hqs
  have hq : {q} ∈ K.faces :=
    K.down_closed ht (Finset.singleton_subset_iff.2 hqt) (Finset.singleton_nonempty q)
  have hqA : q ∈ A := htA hqt
  intro heq
  have hmem : P' ∈ outerClass K A {q} P :=
    outerClass_subset (Finset.singleton_subset_iff.2 hqs) (heq ▸ Relation.ReflTransGen.refl)
  have hf : t.erase q ∈ linkEdges h.spine.finite q := (mem_linkEdges_restrict h.spine.finite).2
    ⟨Finset.notMem_erase q t, by rw [Finset.card_erase_of_mem hqt, hc],
      by rw [Finset.insert_erase hqt]; exact ⟨ht, htA⟩⟩
  obtain ⟨n, hn⟩ := h.spine.link q ⟨hq, by simpa using hqA⟩
  obtain ⟨z, hz, hfz⟩ := hn.exists_isEvenSet hf
  obtain ⟨R, htri, hconst⟩ := h.exists_parity hq hqA hz
  have hpair : (topFaces h.finite 3).filter (t ⊆ ·) = {P, P'} :=
    (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hP, hP', htP, htP'])
      (by rw [h.card_tetrahedra hqA ht hc hqt, Finset.card_pair hne])).symm
  have h1 := htri t ht hc hqt P P' hpair hne
  rw [if_pos hfz, hconst P (h.isOuterAt_tetrahedron hP
    (Finset.singleton_subset_iff.2 (htP hqt))) P' hmem P hP subset_rfl P' hP' subset_rfl,
    CharTwo.add_self_eq_zero] at h1
  exact zero_ne_one h1

/-- The classes which reach a triangle of the spine are those of its two tetrahedra. -/
theorem bounds_iff (htA : ↑t ⊆ A) (hc : t.card = 3)
    {S : Set (Finset E)} (hS : IsClassAt K A s S) :
    Bounds S t ↔ ∃ P ∈ topFaces h.finite 3, t ⊆ P ∧ S = outerClass K A s P := by
  constructor
  · rintro ⟨σ, hσS, htσ⟩
    have hσ : IsOuterAt K A s σ := by
      obtain ⟨ρ, hρ, rfl⟩ := hS
      exact isOuterAt_of_mem hρ hσS
    refine ⟨σ, (mem_topFaces h.finite).2 ⟨hσ.1, ?_⟩, htσ, (hS.eq_outerClass hσS).2⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < t.card by omega)
    have := h.card_le_four hσ.1 (htσ hq) (htA hq)
    have := Finset.card_lt_card (htσ.ssubset_of_ne fun he ↦ hσ.2.2 (he ▸ htA))
    omega
  · rintro ⟨P, -, htP, rfl⟩
    exact ⟨P, Relation.ReflTransGen.refl, htP⟩

/-- A triangle of the spine is reached by exactly two classes around each of its faces. -/
theorem exists_two_classes (ht : t ∈ K.faces) (htA : ↑t ⊆ A) (hc : t.card = 3) (hst : s ⊆ t)
    (hs : s.Nonempty) :
    ∃ S₁ S₂, IsClassAt K A s S₁ ∧ IsClassAt K A s S₂ ∧ S₁ ≠ S₂ ∧ Bounds S₁ t ∧ Bounds S₂ t ∧
      ∀ S, IsClassAt K A s S → Bounds S t → S = S₁ ∨ S = S₂ := by
  obtain ⟨q, hq⟩ := hs
  obtain ⟨P₁, P₂, hne, hpair⟩ :=
    Finset.card_eq_two.1 (h.card_tetrahedra (htA (hst hq)) ht hc (hst hq))
  have hmem : ∀ {x}, x ∈ ({P₁, P₂} : Finset (Finset E)) → x ∈ topFaces h.finite 3 ∧ t ⊆ x :=
    fun {x} hx ↦ Finset.mem_filter.1 (hpair.symm ▸ hx)
  obtain ⟨h₁, ht₁⟩ := hmem (x := P₁) (by simp)
  obtain ⟨h₂, ht₂⟩ := hmem (x := P₂) (by simp)
  have hcls : ∀ {P}, P ∈ topFaces h.finite 3 → t ⊆ P →
      IsClassAt K A s (outerClass K A s P) ∧ Bounds (outerClass K A s P) t := fun hP htP ↦
    ⟨⟨_, h.isOuterAt_tetrahedron hP (hst.trans htP), rfl⟩, _, .refl, htP⟩
  refine ⟨_, _, (hcls h₁ ht₁).1, (hcls h₂ ht₂).1,
    h.outerClass_ne ht htA hc hst ⟨q, hq⟩ h₁ ht₁ h₂ ht₂ hne,
    (hcls h₁ ht₁).2, (hcls h₂ ht₂).2, fun S hS hb ↦ ?_⟩
  obtain ⟨P, hP, htP, rfl⟩ := (h.bounds_iff htA hc hS).1 hb
  have hP' : P ∈ ({P₁, P₂} : Finset (Finset E)) := hpair ▸ Finset.mem_filter.2 ⟨hP, htP⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP'
  rcases hP' with rfl | rfl
  exacts [.inl rfl, .inr rfl]

open Classical in
/-- The classes around a vertex reach a face pattern of its link graph. -/
theorem exists_facePattern (hq : {q} ∈ K.faces) (hqA : q ∈ A) :
    ∃ C : Finset (Set (Finset E)), (∀ S, S ∈ C ↔ IsClassAt K A {q} S) ∧
      IsFacePattern (linkEdges h.spine.finite q) C
        fun S ↦ (linkEdges h.spine.finite q).filter fun f ↦ Bounds S (insert q f) := by
  classical
  set Γ := linkEdges h.spine.finite q
  set T := linkTriangles h.finite q
  obtain ⟨hS, hconn, hb, -⟩ := h.linkTriangles_sphere hq hqA
  have hΓ : ∀ f ∈ Γ, insert q f ∈ K.faces ∧ ↑(insert q f) ⊆ A ∧ (insert q f).card = 3 :=
    fun f hf ↦ by
      obtain ⟨hqf, hc, hK, hA⟩ := (mem_linkEdges_restrict h.spine.finite).1 hf
      exact ⟨hK, hA, by rw [Finset.card_insert_of_notMem hqf, hc]⟩
  set C := ((topFaces h.finite 3).filter (q ∈ ·)).image (outerClass K A {q})
  have hC : ∀ S, S ∈ C ↔ IsClassAt K A {q} S := by
    intro S
    simp only [C, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨P, ⟨hP, hqP⟩, rfl⟩
      exact ⟨P, h.isOuterAt_tetrahedron hP (Finset.singleton_subset_iff.2 hqP), rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨P, hP, hσP⟩ :=
        h.exists_tetrahedron hσ.1 (hσ.2.1 (Finset.mem_singleton_self q)) hqA
      have hqP : q ∈ P := hσP (hσ.2.1 (Finset.mem_singleton_self q))
      exact ⟨P, ⟨hP, hqP⟩, outerClass_eq (Relation.ReflTransGen.single
        ⟨hσ, h.isOuterAt_tetrahedron hP (Finset.singleton_subset_iff.2 hqP), .inl hσP⟩)⟩
  refine ⟨C, hC, ⟨fun S hS' ↦ ⟨Finset.filter_subset _ _, fun v ↦ ?_⟩, fun S hS' ↦ ?_, fun f hf ↦ ?_,
    fun w hw ↦ ?_⟩⟩
  · -- the rim of a class has evenly many edges at each vertex
    let I : Finset E → ZMod 2 := fun x ↦ if insert q x ∈ S then 1 else 0
    have hI : ∀ e ∈ edges T, coboundary T I e = if e ∈ Γ ∧ Bounds S (insert q e) then 1 else 0 := by
      intro e he
      obtain ⟨hec, x, hx, hex⟩ := mem_edges.1 he
      obtain ⟨hqx, hxK, -⟩ := (mem_linkTriangles h.finite).1 hx
      have hqe : q ∉ e := fun hh ↦ hqx (hex hh)
      have hK : insert q e ∈ K.faces := K.down_closed hxK (Finset.insert_subset_insert q hex)
        (Finset.insert_nonempty q e)
      have hc3 : (insert q e).card = 3 := by rw [Finset.card_insert_of_notMem hqe, hec]
      obtain ⟨P₁, P₂, hne, hpair, hcob⟩ :=
        h.coboundary_link I hq hqA hK hc3 (Finset.mem_insert_self q e)
      rw [Finset.erase_insert hqe] at hcob
      have hmem : ∀ {x}, x ∈ ({P₁, P₂} : Finset (Finset E)) →
          x ∈ topFaces h.finite 3 ∧ insert q e ⊆ x :=
        fun {x} hx ↦ Finset.mem_filter.1 (hpair.symm ▸ hx)
      obtain ⟨h₁, he₁⟩ := hmem (x := P₁) (by simp)
      obtain ⟨h₂, he₂⟩ := hmem (x := P₂) (by simp)
      rw [hcob]
      simp only [I, Finset.insert_erase (he₁ (Finset.mem_insert_self q e)),
        Finset.insert_erase (he₂ (Finset.mem_insert_self q e))]
      have hScls := (hC S).1 hS'
      by_cases heΓ : e ∈ Γ
      · obtain ⟨-, hA, -⟩ := hΓ e heΓ
        have hdiff := h.outerClass_ne hK hA hc3 (s := {q}) (by simp) (Finset.singleton_nonempty q)
          h₁ he₁ h₂ he₂ hne
        have hb' := h.bounds_iff hA hc3 hScls
        by_cases h1 : P₁ ∈ S <;> by_cases h2 : P₂ ∈ S
        · exact absurd ((hScls.eq_outerClass h1).2.symm.trans (hScls.eq_outerClass h2).2)
            hdiff
        · rw [if_pos h1, if_neg h2, if_pos ⟨heΓ, hb'.2 ⟨P₁, h₁, he₁,
            (hScls.eq_outerClass h1).2⟩⟩, add_zero]
        · rw [if_neg h1, if_pos h2, if_pos ⟨heΓ, hb'.2 ⟨P₂, h₂, he₂,
            (hScls.eq_outerClass h2).2⟩⟩, zero_add]
        · rw [if_neg h1, if_neg h2, if_neg, add_zero]
          rintro ⟨-, hbd⟩
          obtain ⟨P, hP, heP, rfl⟩ := hb'.1 hbd
          have : P ∈ ({P₁, P₂} : Finset (Finset E)) := hpair ▸ Finset.mem_filter.2 ⟨hP, heP⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          exacts [h1 .refl, h2 .refl]
      · have hout : IsOuterAt K A {q} (insert q e) := ⟨hK, by simp, fun hA ↦ heΓ
          ((mem_linkEdges_restrict h.spine.finite).2 ⟨hqe, hec, hK, hA⟩)⟩
        have hsame : P₁ ∈ S ↔ P₂ ∈ S := by
          have h12 : P₂ ∈ outerClass K A {q} P₁ := Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single ⟨h.isOuterAt_tetrahedron h₁ (by
              simpa using he₁ (Finset.mem_insert_self q e)), hout, .inr he₁⟩)
            ⟨hout, h.isOuterAt_tetrahedron h₂ (by simpa using he₂ (Finset.mem_insert_self q e)),
              .inl he₂⟩
          constructor <;> intro hh <;> rw [(hScls.eq_outerClass hh).2]
          · exact h12
          · rw [outerClass_eq h12]
            exact .refl
        rw [if_neg (c := e ∈ Γ ∧ Bounds S (insert q e)) fun hh ↦ heΓ hh.1]
        simp only [hsame, CharTwo.add_self_eq_zero]
    have h0 := edgeSum_coboundary hS.card_eq I v
    rw [edgeSum, Finset.sum_congr rfl fun e he ↦ hI e (Finset.mem_filter.1 he).1, Finset.sum_boole,
      ZMod.natCast_eq_zero_iff_even, Finset.filter_filter] at h0
    convert h0 using 2
    ext e
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨⟨he, hbd⟩, hv⟩ ↦ ⟨?_, hv, he, hbd⟩, fun ⟨_, hv, he, hbd⟩ ↦ ⟨⟨he, hbd⟩, hv⟩⟩
    obtain ⟨hqe, hec, hK, -⟩ := (mem_linkEdges_restrict h.spine.finite).1 he
    obtain ⟨P, hP, hsub⟩ := h.exists_tetrahedron hK (Finset.mem_insert_self q e) hqA
    have := h.mem_edges_link hP hsub (hΓ e he).2.2 (Finset.mem_insert_self q e)
    rwa [Finset.erase_insert hqe] at this
  · -- a class which reaches nothing is everything
    by_contra hempty
    have hScls := (hC S).1 hS'
    obtain ⟨σ, hσ, hSσ⟩ := id hScls
    let I : Finset E → ZMod 2 := fun x ↦ if insert q x ∈ S then 1 else 0
    obtain ⟨n, hn⟩ := h.spine.link q ⟨hq, by simpa using hqA⟩
    obtain ⟨f, hf⟩ := hn.nonempty
    obtain ⟨hK, hA, hc3⟩ := hΓ f hf
    obtain ⟨P₁, P₂, hne, hpair, -⟩ :=
      h.coboundary_link I hq hqA hK hc3 (Finset.mem_insert_self q f)
    have hmem : ∀ {x}, x ∈ ({P₁, P₂} : Finset (Finset E)) →
        x ∈ topFaces h.finite 3 ∧ insert q f ⊆ x :=
      fun {x} hx ↦ Finset.mem_filter.1 (hpair.symm ▸ hx)
    obtain ⟨P, hP, hσP⟩ :=
        h.exists_tetrahedron hσ.1 (hσ.2.1 (Finset.mem_singleton_self q)) hqA
    have hqP : q ∈ P := hσP (hσ.2.1 (Finset.mem_singleton_self q))
    have hPS : P ∈ S := hSσ ▸ Relation.ReflTransGen.single
      ⟨hσ, h.isOuterAt_tetrahedron hP (Finset.singleton_subset_iff.2 hqP), .inl hσP⟩
    -- the class is closed under crossing triangles
    have hzero : ∀ e ∈ edges T, coboundary T I e = 0 := by
      intro e he
      obtain ⟨hec, x, hx, hex⟩ := mem_edges.1 he
      obtain ⟨hqx, hxK, -⟩ := (mem_linkTriangles h.finite).1 hx
      have hqe : q ∉ e := fun hh ↦ hqx (hex hh)
      have hK' : insert q e ∈ K.faces := K.down_closed hxK (Finset.insert_subset_insert q hex)
        (Finset.insert_nonempty q e)
      have hc' : (insert q e).card = 3 := by rw [Finset.card_insert_of_notMem hqe, hec]
      obtain ⟨Q₁, Q₂, hneQ, hpairQ, hcob⟩ :=
        h.coboundary_link I hq hqA hK' hc' (Finset.mem_insert_self q e)
      rw [Finset.erase_insert hqe] at hcob
      have hm : ∀ {x}, x ∈ ({Q₁, Q₂} : Finset (Finset E)) →
          x ∈ topFaces h.finite 3 ∧ insert q e ⊆ x :=
        fun {x} hx ↦ Finset.mem_filter.1 (hpairQ.symm ▸ hx)
      obtain ⟨g₁, e₁⟩ := hm (x := Q₁) (by simp)
      obtain ⟨g₂, e₂⟩ := hm (x := Q₂) (by simp)
      have hno : ∀ {Q : Finset E}, Q ∈ topFaces h.finite 3 → insert q e ⊆ Q → Q ∈ S →
          ¬ ↑(insert q e) ⊆ A := fun {Q} _ hsub hQS hA' ↦ hempty
        ⟨e, Finset.mem_filter.2 ⟨(mem_linkEdges_restrict h.spine.finite).2 ⟨hqe, hec, hK', hA'⟩,
          Q, hQS, hsub⟩⟩
      have hsame : ∀ {Q Q' : Finset E}, Q ∈ topFaces h.finite 3 → insert q e ⊆ Q →
          Q' ∈ topFaces h.finite 3 → insert q e ⊆ Q' → Q ∈ S → Q' ∈ S := by
        intro Q Q' hQ hsub hQ' hsub' hQS
        have hout : IsOuterAt K A {q} (insert q e) := ⟨hK', by simp, hno hQ hsub hQS⟩
        rw [(hScls.eq_outerClass hQS).2]
        exact (Relation.ReflTransGen.single ⟨h.isOuterAt_tetrahedron hQ
          (by simpa using hsub (Finset.mem_insert_self q e)), hout, .inr hsub⟩).tail
          ⟨hout, h.isOuterAt_tetrahedron hQ' (by simpa using hsub' (Finset.mem_insert_self q e)),
            .inl hsub'⟩
      rw [hcob]
      simp only [I, Finset.insert_erase (e₁ (Finset.mem_insert_self q e)),
        Finset.insert_erase (e₂ (Finset.mem_insert_self q e)),
        show Q₁ ∈ S ↔ Q₂ ∈ S from ⟨hsame g₁ e₁ g₂ e₂, hsame g₂ e₂ g₁ e₁⟩,
        CharTwo.add_self_eq_zero]
    have hall : ∀ Q ∈ topFaces h.finite 3, q ∈ Q → Q ∈ S := by
      intro Q hQ hqQ
      have := eq_of_coboundary_eq_zero hS.degree_le hconn
        (R := I) (fun e he ↦ hzero e (Finset.mem_sdiff.1 he).1)
        (h.erase_mem_linkTriangles hP hqP) (h.erase_mem_linkTriangles hQ hqQ)
      simp only [I, Finset.insert_erase hqP, Finset.insert_erase hqQ, if_pos hPS] at this
      by_contra hQS
      rw [if_neg hQS] at this
      exact one_ne_zero this
    obtain ⟨h₁, hf₁⟩ := hmem (x := P₁) (by simp)
    obtain ⟨h₂, hf₂⟩ := hmem (x := P₂) (by simp)
    exact h.outerClass_ne hK hA hc3 (s := {q}) (by simp) (Finset.singleton_nonempty q) h₁ hf₁ h₂ hf₂
      hne ((hScls.eq_outerClass (hall P₁ h₁ (hf₁ (Finset.mem_insert_self q f)))).2.symm.trans
        (hScls.eq_outerClass (hall P₂ h₂ (hf₂ (Finset.mem_insert_self q f)))).2)
  · obtain ⟨hK, hA, hc3⟩ := hΓ f hf
    obtain ⟨S₁, S₂, h₁, h₂, hne, hb₁, hb₂, honly⟩ :=
      h.exists_two_classes hK hA hc3 (s := {q}) (by simp) (Finset.singleton_nonempty q)
    refine Finset.card_eq_two.2 ⟨S₁, S₂, hne, ?_⟩
    ext S
    simp only [Finset.mem_filter, hC, Finset.mem_insert, Finset.mem_singleton, hf, true_and]
    refine ⟨fun ⟨hS', hbd⟩ ↦ honly S hS' hbd, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨h₁, hb₁⟩, ⟨h₂, hb₂⟩]
  · -- the classes on one side of an even set
    obtain ⟨R, htri, hconst⟩ := h.exists_parity hq hqA hw
    set D := C.filter fun S ↦ ∃ P ∈ topFaces h.finite 3, q ∈ P ∧ P ∈ S ∧ R (P.erase q) = 1
    refine ⟨D, Finset.filter_subset _ _, fun f hf ↦ ?_⟩
    obtain ⟨hK, hA, hc3⟩ := hΓ f hf
    obtain ⟨P₁, P₂, hne, hpair, -⟩ :=
      h.coboundary_link R hq hqA hK hc3 (Finset.mem_insert_self q f)
    have hmem : ∀ {x}, x ∈ ({P₁, P₂} : Finset (Finset E)) →
        x ∈ topFaces h.finite 3 ∧ insert q f ⊆ x :=
      fun {x} hx ↦ Finset.mem_filter.1 (hpair.symm ▸ hx)
    obtain ⟨h₁, hf₁⟩ := hmem (x := P₁) (by simp)
    obtain ⟨h₂, hf₂⟩ := hmem (x := P₂) (by simp)
    obtain ⟨hqf, -⟩ := (mem_linkEdges_restrict h.spine.finite).1 hf
    have hsum := htri _ hK hc3 (Finset.mem_insert_self q f) P₁ P₂ hpair hne
    rw [Finset.erase_insert hqf] at hsum
    have hcls : ∀ {P}, P ∈ topFaces h.finite 3 → insert q f ⊆ P →
        (outerClass K A {q} P ∈ D ↔ R (P.erase q) = 1) := by
      intro P hP hsub
      have hqP : q ∈ P := hsub (Finset.mem_insert_self q f)
      have hout := h.isOuterAt_tetrahedron hP (Finset.singleton_subset_iff.2 hqP)
      simp only [D, Finset.mem_filter, hC]
      refine ⟨fun ⟨_, Q, hQ, hqQ, hQP, hR1⟩ ↦ ?_,
        fun hR1 ↦ ⟨⟨P, hout, rfl⟩, P, hP, hqP, .refl, hR1⟩⟩
      rw [hconst P hout Q hQP P hP subset_rfl Q hQ subset_rfl, hR1]
    have hdiff := h.outerClass_ne hK hA hc3 (s := {q}) (by simp) (Finset.singleton_nonempty q)
      h₁ hf₁ h₂ hf₂ hne
    have hfil : D.filter (fun S ↦ f ∈ Γ.filter fun f ↦ Bounds S (insert q f)) =
        ({outerClass K A {q} P₁, outerClass K A {q} P₂} : Finset (Set (Finset E))).filter
          (· ∈ D) := by
      ext S
      simp only [Finset.mem_filter, hf, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hSD, hbd⟩
        have hScls := (hC S).1 (Finset.mem_filter.1 hSD).1
        obtain ⟨P, hP, hsub, rfl⟩ := (h.bounds_iff hA hc3 hScls).1 hbd
        have : P ∈ ({P₁, P₂} : Finset (Finset E)) := hpair ▸ Finset.mem_filter.2 ⟨hP, hsub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        exacts [⟨.inl rfl, hSD⟩, ⟨.inr rfl, hSD⟩]
      · rintro ⟨rfl | rfl, hSD⟩
        exacts [⟨hSD, P₁, .refl, hf₁⟩, ⟨hSD, P₂, .refl, hf₂⟩]
    show f ∈ w ↔ Odd (D.filter fun S ↦ f ∈ Γ.filter fun f ↦ Bounds S (insert q f)).card
    rw [hfil, Finset.filter_insert, Finset.filter_singleton]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (R (P₁.erase q)) with a₁ | a₁ <;> rcases h01 (R (P₂.erase q)) with a₂ | a₂ <;>
      by_cases hfw : f ∈ w <;>
      simp [hcls h₁ hf₁, hcls h₂ hf₂, a₁, a₂, hfw, hdiff, Nat.odd_iff] at hsum ⊢

/-- At a point of a region each class reaches all triangles there. -/
theorem classes_zero (hq : {q} ∈ K.faces) (hqA : q ∈ A)
    (hn : IsSpineLink (linkEdges h.spine.finite q) 0) :
    ∀ S, IsClassAt K A {q} S → ∀ f ∈ linkEdges h.spine.finite q, Bounds S (insert q f) := by
  classical
  obtain ⟨C, hC, hpat⟩ := h.exists_facePattern hq hqA
  intro S hS f hf
  have := (Finset.ext_iff.1 ((hpat.of_count_zero hn rfl).2 S ((hC S).2 hS)) f).2 hf
  exact (Finset.mem_filter.1 this).2

/-- At a point of a triple line there is one class for each arc, reaching the others. -/
theorem classes_two (hq : {q} ∈ K.faces) (hqA : q ∈ A)
    (hn : IsSpineLink (linkEdges h.spine.finite q) 2) :
    (∀ f ∈ linkEdges h.spine.finite q, ∃! S, IsClassAt K A {q} S ∧
      ∀ g ∈ linkEdges h.spine.finite q,
        (Bounds S (insert q g) ↔ ¬ ArcLinked (linkEdges h.spine.finite q) f g)) ∧
    ∀ S, IsClassAt K A {q} S → ∃ f ∈ linkEdges h.spine.finite q,
      ∀ g ∈ linkEdges h.spine.finite q,
        (Bounds S (insert q g) ↔ ¬ ArcLinked (linkEdges h.spine.finite q) f g) := by
  classical
  obtain ⟨C, hC, hpat⟩ := h.exists_facePattern hq hqA
  obtain ⟨h1, h2⟩ := hpat.of_count_two hn rfl
  simp +contextual only [Finset.mem_filter, true_and, hC] at h1 h2
  exact ⟨h1, h2⟩

/-- At a vertex there is one class for each branch vertex, reaching the arcs avoiding it. -/
theorem classes_four (hq : {q} ∈ K.faces) (hqA : q ∈ A)
    (hn : IsSpineLink (linkEdges h.spine.finite q) 4) :
    (∀ b ∈ branchVertices (linkEdges h.spine.finite q), ∃! S, IsClassAt K A {q} S ∧
      ∀ g ∈ linkEdges h.spine.finite q,
        (Bounds S (insert q g) ↔ b ∉ arcEnds (linkEdges h.spine.finite q) g)) ∧
    ∀ S, IsClassAt K A {q} S → ∃ b ∈ branchVertices (linkEdges h.spine.finite q),
      ∀ g ∈ linkEdges h.spine.finite q,
        (Bounds S (insert q g) ↔ b ∉ arcEnds (linkEdges h.spine.finite q) g) := by
  classical
  obtain ⟨C, hC, hpat⟩ := h.exists_facePattern hq hqA
  obtain ⟨h1, h2⟩ := hpat.of_count_four hn rfl
  simp +contextual only [Finset.mem_filter, true_and, hC] at h1 h2
  exact ⟨h1, h2⟩

end IsInteriorSpine

end Canon.GluingSpines
