/-
The core of a region of a triangulated special polyhedron is a disc.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Vocabulary
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cocycle
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover

/-!
# Cores of regions

Let a finite complex be a triangulated special polyhedron whose singular set is a full
subcomplex.  The core of a region, made of the derived triangles of the faces in it, is a
retract of the region: take away the weights of the centres on the singular set.  The region
being an open disc, every double cover of the core has a section, so the cocycles of the core are
coboundaries.  The core has a boundary, as the region is not compact, and so it is a disc with
the rim of the region as boundary.

## Main results

* `Canon.GluingSpines.isDisc_coreTriangles`: the core of a region is a disc of triangles.
* `Canon.GluingSpines.isPLCell_chainSet_region`: it is a cell with the rim as boundary.
-/

noncomputable section

open Set Geometry Topology
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E} {σ₀ σ τ e t : Finset E}
  {R : Set (Finset E)} {v : E}

omit [DecidableEq E] in
/-- An outer face comparable with a member of a class of regions is in the class. -/
theorem mem_outerClass_empty (h₀ : IsOuterAt L A ∅ σ₀) (hσ : σ ∈ outerClass L A ∅ σ₀)
    (hτ : τ ∈ L.faces) (hτA : ¬ ↑τ ⊆ A) (h : σ ⊆ τ ∨ τ ⊆ σ) :
    τ ∈ outerClass L A ∅ σ₀ :=
  hσ.tail ⟨isOuterAt_of_mem h₀ hσ, ⟨hτ, Finset.empty_subset _, hτA⟩, h⟩

/-- An edge with a vertex off the singular set is in exactly two triangles. -/
theorem card_trianglesAt_eq_two (hL : IsSpineComplex L) (he : e ∈ L.faces) (he2 : e.card = 2)
    (hv : v ∈ e) (hvA : v ∉ singularSet hL.finite) : (trianglesAt hL.finite e).card = 2 := by
  classical
  have hne3 : (trianglesAt hL.finite e).card ≠ 3 := fun h ↦
    hvA (mem_biUnion ⟨he, he2, h⟩ (subset_convexHull ℝ _ hv))
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he2
  obtain ⟨n, hn⟩ := hL.link x (L.down_closed he (by simp) (Finset.singleton_nonempty x))
  have hcount : ((linkEdges hL.finite x).filter (y ∈ ·)).card =
      (trianglesAt hL.finite {x, y}).card := by
    refine (congrArg Finset.card ?_).trans (Finset.card_image_of_injOn (f := (·.erase x)) ?_)
    · ext a
      simp only [linkEdges, trianglesAt, Finset.mem_filter, Finset.mem_image,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨⟨s, ⟨hs, hxs⟩, rfl⟩, hy⟩
        exact ⟨s, ⟨hs, hxs, Finset.mem_of_mem_erase hy⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hxs, hys⟩, rfl⟩
        exact ⟨⟨s, ⟨hs, hxs⟩, rfl⟩, Finset.mem_erase.2 ⟨hxy.symm, hys⟩⟩
    · intro a ha b hb h
      simp only [trianglesAt, Finset.coe_filter, mem_ofPred_eq, Finset.insert_subset_iff] at ha hb
      rw [← Finset.insert_erase ha.2.1, ← Finset.insert_erase hb.2.1]
      exact congrArg (insert x) h
  by_cases hb : y ∈ branchVertices (linkEdges hL.finite x)
  · exact absurd (hcount ▸ hn.branch_three y hb) hne3
  obtain ⟨s, hs, hes, hs3⟩ := hL.exists_triangle _ he
  have hmem : y ∈ (linkEdges hL.finite x).biUnion id :=
    Finset.mem_biUnion.2 ⟨s.erase x, Finset.mem_image.2 ⟨s, Finset.mem_filter.2
      ⟨(mem_topFaces hL.finite).2 ⟨hs, hs3⟩, hes (by simp)⟩, rfl⟩,
      Finset.mem_erase.2 ⟨hxy.symm, hes (by simp)⟩⟩
  rw [← hcount]
  exact by_contra fun h ↦ hb (Finset.mem_filter.2 ⟨hmem, h⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The sum over the sides of a triangle. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Finset E → M) {x y z : E} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ e ∈ ({x, y, z} : Finset E).powersetCard 2, f e = f {x, y} + (f {x, z} + f {y, z}) := by
  classical
  have n1 : ({x, y} : Finset E) ∉ ({{x, z}, {y, z}} : Finset (Finset E)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa [hxy.symm, hyz] using (Finset.ext_iff.1 h y).1 (by simp),
      fun h ↦ by simpa [hxy, hxz] using (Finset.ext_iff.1 h x).1 (by simp)⟩
  have n2 : ({x, z} : Finset E) ∉ ({{y, z}} : Finset (Finset E)) := fun h ↦ by
    simpa [hxy, hxz] using (Finset.ext_iff.1 (Finset.mem_singleton.1 h) x).1 (by simp)
  have hp : ({x, y, z} : Finset E).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
    refine (Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;>
        simp [Finset.mem_powersetCard, Finset.insert_subset_iff, hxy, hxz, hyz]
    · rw [Finset.card_powersetCard, Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩,
        Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_singleton]
      rfl
  rw [hp, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]

/-- A vertex, an edge and a triangle of a class, each in the next. -/
def IsRegionFlag (R : Set (Finset E)) (v : E) (e t : Finset E) : Prop :=
  {v} ∈ R ∧ e ∈ R ∧ t ∈ R ∧ v ∈ e ∧ e ⊆ t ∧ e.card = 2 ∧ t.card = 3

section Flags

variable (hc : IsCentreMap L c)

/-- The derived triangles of a class come from chains of three of its faces. -/
theorem mem_coreTriangles (hL : L.faces.Finite) {Y : Finset E} :
    Y ∈ coreTriangles hL c R ↔
      ∃ C, IsFaceChain L C ∧ C.card = 3 ∧ ↑C ⊆ R ∧ C.image c = Y := by
  simp only [coreTriangles, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨C, ⟨_, h1, h2, h3⟩, h⟩ ↦ ⟨C, h1, h2, h3, h⟩, fun ⟨C, h1, h2, h3, h⟩ ↦
    ⟨C, ⟨fun σ hσ ↦ hL.mem_toFinset.2 (h1.1 σ hσ), h1, h2, h3⟩, h⟩⟩

omit [DecidableEq E] in
/-- Two faces of one size in a chain are equal. -/
theorem eq_of_card_eq {C : Finset (Finset E)} (hC : IsFaceChain L C) (hσ : σ ∈ C) (hτ : τ ∈ C)
    (h : σ.card = τ.card) : σ = τ :=
  (hC.2 σ hσ τ hτ).elim (fun hs ↦ Finset.eq_of_subset_of_card_le hs h.ge)
    fun hs ↦ (Finset.eq_of_subset_of_card_le hs h.le).symm

/-- The chain of a flag. -/
theorem IsRegionFlag.chain (h : IsRegionFlag R v e t) (hR : ∀ σ ∈ R, σ ∈ L.faces) :
    IsFaceChain L {{v}, e, t} ∧ ({{v}, e, t} : Finset (Finset E)).card = 3 ∧
      ↑({{v}, e, t} : Finset (Finset E)) ⊆ R := by
  obtain ⟨hv, he, ht, hve, het, he2, ht3⟩ := h
  refine ⟨⟨by simpa using ⟨hR _ hv, hR _ he, hR _ ht⟩, ?_⟩, ?_, ?_⟩
  · have hve' : ({v} : Finset E) ⊆ e := Finset.singleton_subset_iff.2 hve
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    exacts [.inl subset_rfl, .inl hve', .inl (hve'.trans het), .inr hve', .inl subset_rfl,
      .inl het, .inr (hve'.trans het), .inr het, .inl subset_rfl]
  · have h1 : ({v} : Finset E) ≠ e := fun h ↦ by simp [← h] at he2
    have h2 : ({v} : Finset E) ≠ t := fun h ↦ by simp [← h] at ht3
    have h3 : e ≠ t := fun h ↦ by simp [h, ht3] at he2
    exact Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  · simp [Set.insert_subset_iff, hv, he, ht]

/-- Every chain of three faces of a class is a flag. -/
theorem exists_flag_of_card_three {C : Finset (Finset E)} (hle : ∀ s ∈ L.faces, s.card ≤ 3)
    (hC : IsFaceChain L C) (h3 : C.card = 3) (hCR : ↑C ⊆ R) :
    ∃ v e t, IsRegionFlag R v e t ∧ C = {{v}, e, t} := by
  classical
  have hinj : InjOn Finset.card (C : Set (Finset E)) := fun a ha b hb h ↦ eq_of_card_eq hC ha hb h
  have himg : C.image Finset.card = {1, 2, 3} := by
    refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
      have := (L.nonempty_of_mem_faces (hC.1 a ha)).card_pos
      have := hle a (hC.1 a ha)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [Finset.card_image_of_injOn hinj, h3]
      rfl
  have hget : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∃ a ∈ C, a.card = n := fun n hn ↦
    Finset.mem_image.1 (himg ▸ hn)
  obtain ⟨a, ha, ha1⟩ := hget 1 (by simp)
  obtain ⟨e, he, he2⟩ := hget 2 (by simp)
  obtain ⟨t, ht, ht3⟩ := hget 3 (by simp)
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 ha1
  have hsub : ∀ {p q}, p ∈ C → q ∈ C → p.card < q.card → p ⊆ q := fun hp hq h ↦
    (hC.2 _ hp _ hq).resolve_right fun h' ↦ (Finset.card_le_card h').not_gt h
  refine ⟨v, e, t, ⟨hCR ha, hCR he, hCR ht, Finset.singleton_subset_iff.1 (hsub ha he
      (by simp [he2])),
    hsub he ht (by omega), he2, ht3⟩, ?_⟩
  refine Finset.Subset.antisymm (fun a hC' ↦ ?_) (by simp [Finset.insert_subset_iff, ha, he, ht])
  have := (L.nonempty_of_mem_faces (hC.1 a hC')).card_pos
  have := hle a (hC.1 a hC')
  simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain h | h | h : a.card = 1 ∨ a.card = 2 ∨ a.card = 3 := by omega
  exacts [.inl (eq_of_card_eq hC hC' ha (h.trans ha1.symm)),
    .inr (.inl (eq_of_card_eq hC hC' he (h.trans he2.symm))),
    .inr (.inr (eq_of_card_eq hC hC' ht (h.trans ht3.symm)))]

include hc in
/-- The triangles on the derived edge of two faces answer to the faces between or beside them. -/
theorem degree_coreTriangles (hL : L.faces.Finite) (hR : ∀ σ ∈ R, σ ∈ L.faces) {a b : Finset E}
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ⊆ b) (hne : a ≠ b) {U : Finset (Finset E)}
    (hU : ∀ u, u ∈ U ↔ u ∈ R ∧ u.card ≠ a.card ∧ u.card ≠ b.card ∧
      (u ⊆ a ∨ a ⊆ u) ∧ (u ⊆ b ∨ b ⊆ u)) :
    degree (coreTriangles hL c R) {c a, c b} = U.card := by
  classical
  have hne' : ∀ u ∈ U, u ≠ a ∧ u ≠ b := fun u hu ↦
    ⟨fun h ↦ ((hU u).1 hu).2.1 (h ▸ rfl), fun h ↦ ((hU u).1 hu).2.2.1 (h ▸ rfl)⟩
  rw [degree, ← Finset.card_image_of_injOn (s := U) (f := fun u ↦ ({c u, c a, c b} : Finset E))]
  · congr 1
    ext Y
    simp only [Finset.mem_filter, mem_coreTriangles, Finset.mem_image]
    constructor
    · rintro ⟨⟨C, hC, h3, hCR, rfl⟩, hsub⟩
      have hmem : ∀ s ∈ R, c s ∈ C.image c → s ∈ C := fun s hs h ↦ by
        obtain ⟨s', hs', he⟩ := Finset.mem_image.1 h
        exact hc.injOn (hC.1 s' hs') (hR s hs) he ▸ hs'
      have haC := hmem a ha (hsub (by simp))
      have hbC := hmem b hb (hsub (by simp))
      obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({a, b} : Finset (Finset E))) (t := C)
        (by rw [h3, Finset.card_pair hne]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
      refine ⟨u, (hU u).2 ⟨hCR hu, fun h ↦ hu'.1 (eq_of_card_eq hC hu haC h),
        fun h ↦ hu'.2 (eq_of_card_eq hC hu hbC h), hC.2 u hu a haC, hC.2 u hu b hbC⟩, ?_⟩
      have : ({u, a, b} : Finset (Finset E)) = C := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hu, haC, hbC])
        (by rw [h3, Finset.card_eq_three.2 ⟨u, a, b, hu'.1, hu'.2, hne, rfl⟩])
      rw [← this]
      simp
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨huR, -, -, hua, hub⟩ := (hU u).1 hu
      refine ⟨⟨{u, a, b}, ⟨by simpa using ⟨hR u huR, hR a ha, hR b hb⟩, ?_⟩,
        Finset.card_eq_three.2 ⟨u, a, b, (hne' u hu).1, (hne' u hu).2, hne, rfl⟩,
        by simp [Set.insert_subset_iff, huR, ha, hb], by simp⟩,
        by simp⟩
      intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      exacts [.inl subset_rfl, hua, hub, hua.symm, .inl subset_rfl, .inl hab, hub.symm, .inr hab,
        .inl subset_rfl]
  · intro u hu w hw h
    simp only at h
    have huR := ((hU u).1 hu).1
    have : c u ∈ ({c w, c a, c b} : Finset E) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hc.injOn (hR u huR) (hR w ((hU w).1 hw).1) h'
    · exact absurd (hc.injOn (hR u huR) (hR a ha) h') (hne' u hu).1
    · exact absurd (hc.injOn (hR u huR) (hR b hb) h') (hne' u hu).2

include hc in
/-- A derived edge of a class joins two comparable faces of it. -/
theorem exists_pair_of_mem_edges (hL : L.faces.Finite) {X : Finset E}
    (hX : X ∈ edges (coreTriangles hL c R)) :
    ∃ a ∈ R, ∃ b ∈ R, a ⊂ b ∧ X = {c a, c b} := by
  obtain ⟨hX2, Y, hY, hXY⟩ := mem_edges.1 hX
  obtain ⟨C, hC, -, hCR, rfl⟩ := (mem_coreTriangles hL).1 hY
  obtain ⟨D, hDC, rfl⟩ := Finset.subset_image_iff.1 hXY
  rw [Finset.card_image_of_injOn (hc.injOn.mono fun s hs ↦ hC.1 s (hDC hs))] at hX2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hX2
  have ha : a ∈ C := hDC (by simp)
  have hb : b ∈ C := hDC (by simp)
  rcases hC.2 a ha b hb with h | h
  · exact ⟨a, hCR ha, b, hCR hb, h.ssubset_of_ne hab, by simp⟩
  · exact ⟨b, hCR hb, a, hCR ha, h.ssubset_of_ne hab.symm, by simp [Finset.pair_comm]⟩

end Flags

section Region

variable (hL : IsSpineComplex L) (hc : IsCentreMap L c)
  (h₀ : IsOuterAt L (singularSet hL.finite) ∅ σ₀)


include h₀ in
/-- A vertex of a region, an edge and a triangle each in the next make a flag of it. -/
theorem isRegionFlag_of_vertex (hv : {v} ∈ (outerClass L (singularSet hL.finite) ∅ σ₀)) (ht :
    t ∈ L.faces) (hve : v ∈ e) (het : e ⊆ t)
    (he2 : e.card = 2) (ht3 : t.card = 3) : IsRegionFlag (outerClass L
        (singularSet hL.finite) ∅ σ₀) v e t := by
  have hvA : v ∉ (singularSet hL.finite) := by simpa using (isOuterAt_of_mem h₀ hv).2.2
  exact ⟨hv, mem_outerClass_empty h₀ hv (L.down_closed ht het ⟨v, hve⟩) (fun h ↦ hvA (h hve))
    (.inl (Finset.singleton_subset_iff.2 hve)), mem_outerClass_empty h₀ hv ht
    (fun h ↦ hvA (h (het hve))) (.inl (Finset.singleton_subset_iff.2 (het hve))),
    hve, het, he2, ht3⟩

include h₀ in
/-- A chain of faces of a region extends to a flag of it. -/
theorem exists_flag {C : Finset (Finset E)} (hC : IsFaceChain L C) (hne : C.Nonempty)
    (hCR : ↑C ⊆ (outerClass L (singularSet hL.finite) ∅ σ₀)) : ∃ v e t, IsRegionFlag (outerClass L
        (singularSet hL.finite) ∅ σ₀) v e t ∧ C ⊆ {{v}, e, t} := by
  classical
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  have hmle : ∀ σ ∈ C, m ⊆ σ := fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge
  obtain ⟨M, hM, hle⟩ := hC.exists_top hne
  obtain ⟨v, hvm, hvA⟩ := Set.not_subset.1 (isOuterAt_of_mem h₀ (hCR hm)).2.2
  obtain ⟨t, ht, hMt, ht3⟩ := hL.exists_triangle M (hC.1 M hM)
  obtain ⟨e, hve, het, he2, hun⟩ : ∃ e, v ∈ e ∧ e ⊆ t ∧ e.card = 2 ∧
      ∀ u ∈ C, u.card = 2 → u = e := by
    by_cases h : ∃ e ∈ C, e.card = 2
    · obtain ⟨e, he, he2⟩ := h
      exact ⟨e, hmle e he hvm, (hle e he).trans hMt, he2,
        fun u hu h ↦ eq_of_card_eq hC hu he (h.trans he2.symm)⟩
    · have hvt : v ∈ t := hMt (hle m hm hvm)
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < (t.erase v).card by
        rw [Finset.card_erase_of_mem hvt, ht3]; omega)
      obtain ⟨hwv, hwt⟩ := Finset.mem_erase.1 hw
      exact ⟨{v, w}, by simp, by simp [Finset.insert_subset_iff, hvt, hwt],
        Finset.card_pair hwv.symm, fun u hu h' ↦ absurd ⟨u, hu, h'⟩ h⟩
  have hvL : {v} ∈ L.faces := L.down_closed (hC.1 m hm) (Finset.singleton_subset_iff.2 hvm)
    (Finset.singleton_nonempty v)
  have hv' : {v} ∈ (outerClass L (singularSet hL.finite) ∅ σ₀) := mem_outerClass_empty h₀
      (hCR hm) hvL
    (by simpa using hvA) (.inr (Finset.singleton_subset_iff.2 hvm))
  refine ⟨v, e, t, isRegionFlag_of_vertex hL h₀ hv' ht hve het he2 ht3, fun u hu ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h1 := hL.card_le u (hC.1 u hu)
  have h2 := (L.nonempty_of_mem_faces (hC.1 u hu)).card_pos
  obtain h | h | h : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
  · exact .inl (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 (hmle u hu hvm))
      (by simp [h])).symm
  · exact .inr (.inl (hun u hu h))
  · exact .inr (.inr (Finset.eq_of_subset_of_card_le ((hle u hu).trans hMt) (by omega)))

include hc h₀ in
/-- A derived edge between an edge and a triangle of a region is in as many derived triangles as
the edge has vertices off the singular set. -/
theorem degree_edge_triangle (he : e ∈ (outerClass L (singularSet hL.finite) ∅ σ₀)) (ht : t ∈
    (outerClass L (singularSet hL.finite) ∅ σ₀)) (he2 : e.card = 2) (ht3 : t.card = 3)
    (het : e ⊆ t) [DecidablePred (· ∉ (singularSet hL.finite))] :
    degree (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)) {c e, c t} =
        (e.filter (· ∉ (singularSet hL.finite))).card := by
  classical
  rw [degree_coreTriangles hc hL.finite (fun σ hσ ↦ (isOuterAt_of_mem h₀ hσ).1) he ht het
    (fun h ↦ by rw [h] at he2; omega) (U := (e.filter (· ∉ (singularSet hL.finite))).image singleton)]
  · exact Finset.card_image_of_injective _ Finset.singleton_injective
  intro u
  simp only [Finset.mem_image, Finset.mem_filter, he2, ht3]
  constructor
  · rintro ⟨x, ⟨hxe, hxA⟩, rfl⟩
    have hsub : {x} ⊆ e := Finset.singleton_subset_iff.2 hxe
    exact ⟨mem_outerClass_empty h₀ he (L.down_closed (isOuterAt_of_mem h₀ he).1 hsub
      (Finset.singleton_nonempty x)) (by simpa using hxA) (.inr hsub), by simp, by simp,
      .inl hsub, .inl (hsub.trans het)⟩
  · rintro ⟨hu, h2, h3, hue, -⟩
    obtain ⟨huL, -, huA⟩ := isOuterAt_of_mem h₀ hu
    have := hL.card_le u huL
    have := (L.nonempty_of_mem_faces huL).card_pos
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show u.card = 1 by omega)
    refine ⟨x, ⟨hue.elim (fun h ↦ h (Finset.mem_singleton_self x)) (fun h ↦ ?_), ?_⟩, rfl⟩
    · have := Finset.card_le_card h; simp [he2] at this
    · simpa using huA

include hc h₀ in
/-- A derived edge of a region is in at most two triangles, and in one only if it joins an edge
with a vertex on the singular set to a triangle. -/
theorem degree_le_two {X : Finset E} (hX : X ∈ edges (coreTriangles hL.finite c (outerClass L
    (singularSet hL.finite) ∅ σ₀))) :
    degree (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)) X ≤ 2 ∧ (degree
        (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)) X = 1 → ∃ e t, e ∈
        (outerClass L (singularSet hL.finite) ∅ σ₀) ∧ t ∈ (outerClass L
        (singularSet hL.finite) ∅ σ₀) ∧ e.card = 2 ∧ e ⊆ t ∧
      (∃ x ∈ e, x ∈ (singularSet hL.finite)) ∧ X = {c e, c t}) := by
  classical
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := exists_pair_of_mem_edges hc hL.finite hX
  have hR : ∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), σ ∈ L.faces := fun σ hσ ↦
      (isOuterAt_of_mem h₀ hσ).1
  have := Finset.card_lt_card hab
  have := hL.card_le b (hR b hb)
  have := (L.nonempty_of_mem_faces (hR a ha)).card_pos
  obtain ⟨ha1, hb2⟩ | ⟨ha1, hb3⟩ | ⟨ha2, hb3⟩ : (a.card = 1 ∧ b.card = 2) ∨
      (a.card = 1 ∧ b.card = 3) ∨ (a.card = 2 ∧ b.card = 3) := by omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 ha1
    have hxb : x ∈ b := hab.subset (Finset.mem_singleton_self x)
    have hxA : x ∉ (singularSet hL.finite) := by simpa using (isOuterAt_of_mem h₀ ha).2.2
    have hdeg : degree (coreTriangles hL.finite c (outerClass L
        (singularSet hL.finite) ∅ σ₀)) {c {x}, c b} = 2 := by
      rw [degree_coreTriangles hc hL.finite hR ha hb hab.subset hab.ne
        (U := trianglesAt hL.finite b), card_trianglesAt_eq_two hL (hR b hb) hb2 hxb hxA]
      intro u
      simp only [trianglesAt, Finset.mem_filter, mem_topFaces, Finset.card_singleton, hb2]
      constructor
      · rintro ⟨⟨huL, hu3⟩, hbu⟩
        exact ⟨mem_outerClass_empty h₀ hb huL (fun h ↦ hxA (h (hbu hxb))) (.inl hbu), by omega,
          by omega, .inr (hab.subset.trans hbu), .inr hbu⟩
      · rintro ⟨hu, h1, h2, -, hub⟩
        have := hL.card_le u (hR u hu)
        have := (L.nonempty_of_mem_faces (hR u hu)).card_pos
        refine ⟨⟨hR u hu, by omega⟩, hub.resolve_left fun h ↦ ?_⟩
        have := Finset.card_le_card h
        omega
    exact ⟨hdeg.le, fun h ↦ by omega⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 ha1
    have hxb : x ∈ b := hab.subset (Finset.mem_singleton_self x)
    have hxA : x ∉ (singularSet hL.finite) := by simpa using (isOuterAt_of_mem h₀ ha).2.2
    have hdeg : degree (coreTriangles hL.finite c (outerClass L
        (singularSet hL.finite) ∅ σ₀)) {c {x}, c b} = 2 := by
      rw [degree_coreTriangles hc hL.finite hR ha hb hab.subset hab.ne
        (U := (b.erase x).image fun w ↦ ({x, w} : Finset E)),
        Finset.card_image_of_injOn, Finset.card_erase_of_mem hxb, hb3]
      · intro p hp q hq h
        simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hp hq h
        have : p ∈ ({x, q} : Finset E) := h ▸ by simp
        simpa [hp.2] using this
      intro u
      simp only [Finset.mem_image, Finset.mem_erase, Finset.card_singleton, hb3]
      constructor
      · rintro ⟨w, ⟨hwx, hwb⟩, rfl⟩
        have hsub : {x, w} ⊆ b := by simp [Finset.insert_subset_iff, hxb, hwb]
        exact ⟨mem_outerClass_empty h₀ hb (L.down_closed (hR b hb) hsub
            (Finset.insert_nonempty _ _))
          (fun h ↦ hxA (h (by simp))) (.inr hsub), by simp [Finset.card_pair hwx.symm],
          by simp [Finset.card_pair hwx.symm], .inr (by simp), .inl hsub⟩
      · rintro ⟨hu, h1, h3, hux, hub⟩
        have := hL.card_le u (hR u hu)
        have := (L.nonempty_of_mem_faces (hR u hu)).card_pos
        have hu2 : u.card = 2 := by omega
        have hxu : x ∈ u := hux.elim (fun h ↦ absurd (Finset.card_le_card h) (by simp [hu2]))
          fun h ↦ h (Finset.mem_singleton_self x)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (u.erase x).card = 1 by
          rw [Finset.card_erase_of_mem hxu, hu2])
        have hwu : w ∈ u.erase x := hw ▸ Finset.mem_singleton_self w
        have hsub : u ⊆ b := hub.resolve_right fun h ↦ by
          have := Finset.card_le_card h; omega
        refine ⟨w, ⟨Finset.ne_of_mem_erase hwu, hsub (Finset.mem_of_mem_erase hwu)⟩, ?_⟩
        rw [← Finset.insert_erase hxu, hw]
    exact ⟨hdeg.le, fun h ↦ by omega⟩
  · rw [degree_edge_triangle hL hc h₀ ha hb ha2 hb3 hab.subset]
    refine ⟨(Finset.card_filter_le _ _).trans ha2.le, fun h ↦ ⟨a, b, ha, hb, ha2, hab.subset, ?_,
      rfl⟩⟩
    by_contra! hnone
    rw [Finset.filter_true_of_mem hnone] at h
    omega

include hc h₀ in
/-- The chains of a region with each face meeting the singular set are on the boundary of its
core. -/
theorem exists_boundary_of_chain {C : Finset (Finset E)} (hC : IsFaceChain L C)
    (hne : C.Nonempty) (hCR : ↑C ⊆ {σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀) | ∃ x ∈ σ, x ∈
        (singularSet hL.finite)}) :
    ∃ X ∈ boundary (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)),
        C.image c ⊆ X := by
  classical
  obtain ⟨v, e, t, hflag, hsub⟩ := exists_flag hL h₀ hC hne fun σ hσ ↦ (hCR hσ).1
  obtain ⟨hv, he, ht, hve, het, he2, ht3⟩ := hflag
  have hR : ∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), σ ∈ L.faces := fun σ hσ ↦
      (isOuterAt_of_mem h₀ hσ).1
  -- an edge of the triangle with one end on the singular set
  obtain ⟨e', he', het', he'2, hC', x, hxe, hxA⟩ : ∃ e' ∈ (outerClass L
      (singularSet hL.finite) ∅ σ₀), e' ⊆ t ∧ e'.card = 2 ∧
      C ⊆ {e', t} ∧ ∃ x ∈ e', x ∈ (singularSet hL.finite) := by
    have hv' : {v} ∉ C := fun h ↦ by
      obtain ⟨x, hx, hxA⟩ := (hCR h).2
      exact (isOuterAt_of_mem h₀ hv).2.2 (by simpa [Finset.mem_singleton.1 hx] using hxA)
    have hsub' : C ⊆ {e, t} := fun u hu ↦
      (Finset.mem_insert.1 (hsub hu)).resolve_left fun h ↦ hv' (h ▸ hu)
    by_cases heC : e ∈ C
    · exact ⟨e, he, het, he2, hsub', (hCR heC).2⟩
    have hCt : C ⊆ {t} := fun u hu ↦
      (Finset.mem_insert.1 (hsub' hu)).resolve_left fun h ↦ heC (h ▸ hu)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨x, hx, hxA⟩ := (hCR hu).2
    rw [Finset.mem_singleton.1 (hCt hu)] at hx
    have hvA : v ∉ (singularSet hL.finite) := by simpa using (isOuterAt_of_mem h₀ hv).2.2
    have hsub2 : {v, x} ⊆ t := by simp [Finset.insert_subset_iff, het hve, hx]
    exact ⟨{v, x}, mem_outerClass_empty h₀ ht
      (L.down_closed (hR t ht) hsub2 (Finset.insert_nonempty _ _))
      (fun h ↦ hvA (h (by simp))) (.inr hsub2), hsub2,
      Finset.card_pair fun h ↦ hvA (h ▸ hxA), hCt.trans (by simp), x, by simp, hxA⟩
  obtain ⟨w, hw, hwA⟩ := Set.not_subset.1 (isOuterAt_of_mem h₀ he').2.2
  have hdeg : degree (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)) {c e',
      c t} = 1 := by
    rw [degree_edge_triangle hL hc h₀ he' ht he'2 ht3 het']
    have hlt : (e'.filter (· ∉ (singularSet hL.finite))).card < e'.card := Finset.card_lt_card
      (Finset.filter_ssubset.2 ⟨x, hxe, fun h ↦ h hxA⟩)
    have hpos : 0 < (e'.filter (· ∉ (singularSet hL.finite))).card :=
      Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, hwA⟩⟩
    omega
  refine ⟨{c e', c t}, Finset.mem_filter.2 ⟨mem_edges.2 ⟨?_, ?_⟩, hdeg⟩, ?_⟩
  · exact Finset.card_pair fun h ↦ by
      have := hc.injOn (hR e' he') (hR t ht) h
      rw [this] at he'2
      omega
  · obtain ⟨Y, hY⟩ := Finset.card_pos.1 (show 0 < degree (coreTriangles hL.finite c (outerClass L
        (singularSet hL.finite) ∅ σ₀)) {c e', c t} by omega)
    exact ⟨Y, (Finset.mem_filter.1 hY).1, (Finset.mem_filter.1 hY).2⟩
  · exact (Finset.image_subset_image hC').trans (by simp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Two triangles with two common vertices are next to each other. -/
theorem adj_of_common {T : Finset (Finset E)} {X Y : Finset E} (hX : X ∈ T) (hY : Y ∈ T) {a b : E}
    (hab : a ≠ b) (haX : a ∈ X) (hbX : b ∈ X) (haY : a ∈ Y) (hbY : b ∈ Y) :
    Adj T (fun _ ↦ True) X Y :=
  ⟨hX, hY, {a, b}, mem_edges.2 ⟨Finset.card_pair hab, X, hX,
    by simp [Finset.insert_subset_iff, haX, hbX]⟩, trivial,
    by simp [Finset.insert_subset_iff, haX, hbX], by simp [Finset.insert_subset_iff, haY, hbY]⟩

include hc h₀ in
/-- The derived triangles of a region are joined through shared edges. -/
theorem isConnected_coreTriangles : TriangleSurface.IsConnected (coreTriangles hL.finite c
    (outerClass L (singularSet hL.finite) ∅ σ₀)) := by
  classical
  have hR : ∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), σ ∈ L.faces := fun σ hσ ↦
      (isOuterAt_of_mem h₀ hσ).1
  let tri : E → Finset E → Finset E → Finset E := fun v e t ↦ {c {v}, c e, c t}
  have htri : ∀ {v e t}, IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e t →
      tri v e t ∈ (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)) :=
      fun {v e t} h ↦
    (mem_coreTriangles hL.finite).2 ⟨_, (h.chain hR).1, (h.chain hR).2.1, (h.chain hR).2.2,
      by simp [tri]⟩
  have hne : ∀ {a b : Finset E}, a ∈ (outerClass L (singularSet hL.finite) ∅ σ₀) → b ∈ (outerClass L
      (singularSet hL.finite) ∅ σ₀) → a.card ≠ b.card → c a ≠ c b :=
    fun ha hb h he ↦ h (congrArg _ (hc.injOn (hR _ ha) (hR _ hb) he))
  let J := Relation.ReflTransGen (Adj (coreTriangles hL.finite c (outerClass L
      (singularSet hL.finite) ∅ σ₀)) fun _ ↦ True)
  -- change of the triangle, of the edge, of the vertex
  have m₁ : ∀ {v e t t'}, IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e t →
      IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e t' →
      J (tri v e t) (tri v e t') := fun {v e t t'} h h' ↦
    .single (adj_of_common (htri h) (htri h') (hne h.1 h.2.1 (by simp [h.2.2.2.2.2.1]))
      (by simp [tri]) (by simp [tri]) (by simp [tri]) (by simp [tri]))
  have m₂ : ∀ {v e e' t}, IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e t →
      IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e' t →
      J (tri v e t) (tri v e' t) := fun {v e e' t} h h' ↦
    .single (adj_of_common (htri h) (htri h') (hne h.1 h.2.2.1 (by simp [h.2.2.2.2.2.2]))
      (by simp [tri]) (by simp [tri]) (by simp [tri]) (by simp [tri]))
  have m₃ : ∀ {v v' e t}, IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e t →
      IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v' e t →
      J (tri v e t) (tri v' e t) := fun {v v' e t} h h' ↦
    .single (adj_of_common (htri h) (htri h')
      (hne h.2.1 h.2.2.1 (by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2]; omega))
      (by simp [tri]) (by simp [tri]) (by simp [tri]) (by simp [tri]))
  have mk {v : E} {e t : Finset E} := isRegionFlag_of_vertex hL h₀ (v := v) (e := e) (t := t)
  -- the flags on one vertex
  have atVertex : ∀ {v e t e' t'}, IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e t →
      IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e' t' →
      J (tri v e t) (tri v e' t') := fun {v e t e' t'} h h' ↦ by
    obtain ⟨hv, -, -, hve, het, -, ht3⟩ := id h
    obtain ⟨n, hn⟩ := hL.link v (hR _ hv)
    have hlink : ∀ {s}, IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v s t' →
        t'.erase v ∈ linkEdges hL.finite v := fun h ↦
      Finset.mem_image.2 ⟨t', Finset.mem_filter.2 ⟨(mem_topFaces hL.finite).2
        ⟨hR _ h.2.2.1, h.2.2.2.2.2.2⟩, h.2.2.2.2.1 h.2.2.2.1⟩, rfl⟩
    have key : ∀ b, Relation.ReflTransGen (fun p q ↦ p ∈ linkEdges hL.finite v ∧
        q ∈ linkEdges hL.finite v ∧ (p ∩ q).Nonempty) (t.erase v) b →
        ∀ e'' t'', IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v e'' t'' →
            t''.erase v = b →
          J (tri v e t) (tri v e'' t'') := by
      intro b hb
      induction hb with
      | refl =>
        intro e'' t'' h'' heq
        have : t'' = t := by
          rw [← Finset.insert_erase (h''.2.2.2.2.1 h''.2.2.2.1), heq,
            Finset.insert_erase (het hve)]
        subst this
        exact m₂ h h''
      | tail _ hstep ih =>
        intro e'' t'' h'' heq
        obtain ⟨hp, hq, w, hw⟩ := hstep
        obtain ⟨hwp, hwq⟩ := Finset.mem_inter.1 hw
        obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨ht₁', hvt₁⟩ := Finset.mem_filter.1 ht₁
        obtain ⟨ht₁L, ht₁3⟩ := (mem_topFaces hL.finite).1 ht₁'
        have hvw : v ≠ w := (Finset.ne_of_mem_erase hwp).symm
        have f₁ : IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v {v, w} t₁ := mk hv ht₁L
            (by simp)
          (by simp [Finset.insert_subset_iff, hvt₁, Finset.mem_of_mem_erase hwp])
          (Finset.card_pair hvw) ht₁3
        have f₂ : IsRegionFlag (outerClass L (singularSet hL.finite) ∅ σ₀) v {v, w} t'' := mk hv
            (hR _ h''.2.2.1) (by simp)
          (by
            have : w ∈ t'' := Finset.mem_of_mem_erase (s := t'') (heq ▸ hwq)
            simp [Finset.insert_subset_iff, h''.2.2.2.2.1 h''.2.2.2.1, this])
          (Finset.card_pair hvw) h''.2.2.2.2.2.2
        exact ((ih _ _ f₁ rfl).trans (m₁ f₁ f₂)).trans (m₂ f₂ h'')
    refine key _ (hn.connected _ ?_ _ (hlink h')) _ _ h' rfl
    exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2
      ⟨(mem_topFaces hL.finite).2 ⟨hR _ h.2.2.1, ht3⟩, het hve⟩, rfl⟩
  -- the flags on one face
  have atFace : ∀ {u v e t v' e' t'}, IsRegionFlag (outerClass L
      (singularSet hL.finite) ∅ σ₀) v e t → IsRegionFlag (outerClass L
      (singularSet hL.finite) ∅ σ₀) v' e' t' →
      u ∈ ({{v}, e, t} : Finset (Finset E)) → u ∈ ({{v'}, e', t'} : Finset (Finset E)) →
      J (tri v e t) (tri v' e' t') := fun {u v e t v' e' t'} h h' hu hu' ↦ by
    obtain ⟨hv, -, ht, hve, het, he2, ht3⟩ := id h
    obtain ⟨hv', -, ht', hve', het', he2', ht3'⟩ := id h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
    have hn1 : ∀ {x : E} {p : Finset E}, p.card = 2 ∨ p.card = 3 → ({x} : Finset E) ≠ p :=
      fun hp h ↦ by simp [← h] at hp
    rcases hu with rfl | rfl | rfl <;> rcases hu' with h1 | h1 | h1
    · obtain rfl : v = v' := Finset.singleton_inj.1 h1
      exact atVertex h h'
    · exact absurd h1 (hn1 (.inl he2'))
    · exact absurd h1 (hn1 (.inr ht3'))
    · exact absurd h1.symm (hn1 (.inl he2))
    · subst h1
      exact (m₃ h (mk hv' (hR _ ht) hve' het he2 ht3)).trans
        (m₁ (mk hv' (hR _ ht) hve' het he2 ht3) h')
    · exact absurd (congrArg Finset.card h1) (by omega)
    · exact absurd h1.symm (hn1 (.inr ht3))
    · exact absurd (congrArg Finset.card h1) (by omega)
    · subst h1
      rcases eq_or_ne v v' with rfl | hvv
      · exact m₂ h h'
      · have hsub : {v, v'} ⊆ u := by simp [Finset.insert_subset_iff, het hve, het' hve']
        have f₁ := mk hv (hR _ ht) (by simp) hsub (Finset.card_pair hvv) ht3
        have f₂ := mk hv' (hR _ ht) (by simp) hsub (Finset.card_pair hvv) ht3
        exact ((m₂ h f₁).trans (m₃ f₁ f₂)).trans (m₂ f₂ h')
  -- all flags, along the class
  obtain ⟨v₀, e₀, t₀, f₀, hsub₀⟩ := exists_flag hL h₀ (C := {σ₀})
    ⟨by simpa using h₀.1, by simp⟩ (Finset.singleton_nonempty _)
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 .refl)
  have hP : ∀ σ, σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀) → ∀ v e t, IsRegionFlag
      (outerClass L (singularSet hL.finite) ∅ σ₀) v e t →
      σ ∈ ({{v}, e, t} : Finset (Finset E)) → J (tri v₀ e₀ t₀) (tri v e t) := by
    intro σ hσ
    induction hσ with
    | refl => exact fun v e t h hu ↦ atFace f₀ h (hsub₀ (by simp)) hu
    | @tail a b hab hstep ih =>
      intro v e t h hu
      obtain ⟨v₁, e₁, t₁, f₁, hsub₁⟩ := exists_flag hL h₀ (C := {a, b})
        ⟨by simpa using ⟨hstep.1.1, hstep.2.1.1⟩, by
          intro p hp q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          exacts [.inl subset_rfl, hstep.2.2, hstep.2.2.symm, .inl subset_rfl]⟩
        (Finset.insert_nonempty _ _) (by
          rw [Finset.coe_pair]
          exact Set.insert_subset hab (Set.singleton_subset_iff.2 (hab.tail hstep)))
      exact (ih v₁ e₁ t₁ f₁ (hsub₁ (by simp))).trans (atFace f₁ h (hsub₁ (by simp)) hu)
  have hsymm : ∀ {a b}, J a b → J b a := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      exact .head (show Adj (coreTriangles hL.finite c (outerClass L
          (singularSet hL.finite) ∅ σ₀)) _ _ _ from ⟨h.2.1, h.1, by
        obtain ⟨e, he, hp, h1, h2⟩ := h.2.2
        exact ⟨e, he, hp, h2, h1⟩⟩) ih
  have hall : ∀ Y ∈ (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)), J
      (tri v₀ e₀ t₀) Y := fun Y hY ↦ by
    obtain ⟨C, hC, h3, hCR, rfl⟩ := (mem_coreTriangles hL.finite).1 hY
    obtain ⟨v, e, t, f, rfl⟩ := exists_flag_of_card_three hL.card_le hC h3 hCR
    simpa [tri] using hP t f.2.2.1 v e t f (by simp)
  exact ⟨⟨_, htri f₀⟩, fun X hX Y hY ↦ (hsymm (hall X hX)).trans (hall Y hY)⟩

include h₀ in
/-- The core is the union of its derived triangles. -/
theorem iUnion_coreTriangles :
    ⋃ Y ∈ (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)), convexHull ℝ (Y :
        Set E) = chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀) := by
  refine Subset.antisymm (iUnion₂_subset fun Y hY ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨C, hC, -, hCR, rfl⟩ := (mem_coreTriangles hL.finite).1 hY
    exact fun x hx ↦ mem_iUnion₂.2 ⟨C, ⟨hC, hCR⟩, hx⟩
  · obtain ⟨C, ⟨hC, hCR⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨v, e, t, hf, hsub⟩ := exists_flag hL h₀ hC hne hCR
    obtain ⟨h1, h2, h3⟩ := hf.chain fun σ hσ ↦ (isOuterAt_of_mem h₀ hσ).1
    exact mem_iUnion₂.2 ⟨_, (mem_coreTriangles hL.finite).2 ⟨_, h1, h2, h3, rfl⟩,
      convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hsub)) hxC⟩

/-- A point is on the singular set exactly when all faces of its chain are. -/
theorem mem_singularSet_iff (hfull : IsFullSingular hL.finite) (hc : IsCentreMap L c)
    {C : Finset (Finset E)} {x : E} (hC : IsFaceChain L C) (hne : C.Nonempty)
    (hx : x ∈ openFace (C.image c)) : x ∈ (singularSet hL.finite) ↔ ∀ σ ∈ C,
        ↑σ ⊆ singularSet hL.finite := by
  have hA : (singularSet hL.finite) = fullSet L (singularSet hL.finite) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun s hs ↦ hfull s hs.1 hs.2)
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨s, ⟨hs.1, fun z hz ↦ mem_biUnion hs (subset_convexHull ℝ _ hz)⟩, hys⟩
  conv_lhs => rw [hA]
  rw [mem_fullSet_iff hc, mem_chainSet_iff hc hC hne hx]
  rfl

include hc h₀ in
/-- A retraction of the region onto its core, with a function positive exactly on the region. -/
theorem exists_retraction [FiniteDimensional ℝ E] (hfull : IsFullSingular hL.finite) :
    ∃ (w w' : E → ℝ) (r : E → E), ContinuousOn w L.space ∧ ContinuousOn w' L.space ∧
      ContinuousOn r (L.space ∩ {x | 0 < w x}) ∧
      (∀ x ∈ L.space \ (singularSet hL.finite), (0 < w x ↔ ¬ 0 < w' x) ∧ (0 < w x →
          r x ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀))) ∧
      (∀ x ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀), x ∈ L.space \
          (singularSet hL.finite) ∧ 0 < w x ∧ r x = x) ∧
      ((∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), ∀ v ∈ σ, v ∉ (singularSet hL.finite)) →
          ∀ x ∈ L.space, 0 < w x → x ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀)) :=
          by
  classical
  let K := derived L c hc
  let O : Set (Finset E) := {σ | σ ∈ L.faces ∧ ¬ ↑σ ⊆ singularSet hL.finite ∧ σ ∉ (outerClass L
      (singularSet hL.finite) ∅ σ₀)}
  let wt : Set (Finset E) → E → ℝ := fun S ↦ vertexMap K fun z ↦ if z ∈ c '' S then 1 else 0
  let num : E → E := vertexMap K fun z ↦ if z ∈ c '' (outerClass L
      (singularSet hL.finite) ∅ σ₀) then z else 0
  have hR : ∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), σ ∈ L.faces := fun σ hσ ↦
      (isOuterAt_of_mem h₀ hσ).1
  have hspace : K.space = L.space := (isSubdivision_derived hc).space_eq
  have hcont : ∀ S, ContinuousOn (wt S) L.space := fun S ↦
    hspace ▸ (isPiecewiseAffineOn_vertexMap (finite_derived hL.finite) _).1
  -- the weight of a class at a point
  have himg : ∀ {S : Set (Finset E)}, S ⊆ L.faces → ∀ {C : Finset (Finset E)}, IsFaceChain L C →
      ∀ σ ∈ C, (c σ ∈ c '' S ↔ σ ∈ S) := fun {S} hS {C} hC σ hσ ↦
    ⟨fun ⟨τ, hτ, h⟩ ↦ hc.injOn (hS hτ) (hC.1 σ hσ) h ▸ hτ, mem_image_of_mem c⟩
  have hwt : ∀ {S : Set (Finset E)}, S ⊆ L.faces → ∀ {C : Finset (Finset E)}, IsFaceChain L C →
      C.Nonempty → ∀ {x}, x ∈ openFace (C.image c) → (0 < wt S x ↔ ∃ σ ∈ C, σ ∈ S) := by
    intro S hS C hC hne x hx
    have hf : C.image c ∈ K.faces := mem_derived.2 ⟨C, hC, hne, rfl⟩
    simp only [wt, vertexMap_eq_sum hf (openFace_subset_convexHull _ hx), smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    constructor
    · intro h
      obtain ⟨z, hz⟩ := Finset.nonempty_of_sum_ne_zero h.ne'
      obtain ⟨hzC, hzS⟩ := Finset.mem_filter.1 hz
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hzC
      exact ⟨σ, hσ, (himg hS hC σ hσ).1 hzS⟩
    · rintro ⟨σ, hσ, hσS⟩
      exact Finset.sum_pos (fun z hz ↦ (bary_pos_iff hf hx z).2 (Finset.mem_filter.1 hz).1)
        ⟨c σ, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem c hσ, mem_image_of_mem c hσS⟩⟩
  refine ⟨wt (outerClass L (singularSet hL.finite) ∅ σ₀), wt O, fun x ↦ (wt (outerClass L
      (singularSet hL.finite) ∅ σ₀) x)⁻¹ • num x, hcont _, hcont _, ?_, ?_, ?_, ?_⟩
  · refine (((hcont _).mono inter_subset_left).inv₀ fun x hx ↦ hx.2.ne').smul ?_
    exact (hspace ▸ (isPiecewiseAffineOn_vertexMap (finite_derived hL.finite) _).1 :
      ContinuousOn num L.space).mono inter_subset_left
  · rintro x ⟨hxL, hxA⟩
    obtain ⟨C, hC, hne, hx⟩ := exists_chain_openFace hc hxL
    rw [mem_singularSet_iff hL hfull hc hC hne hx] at hxA
    push Not at hxA
    obtain ⟨ρ, hρ, hρA⟩ := hxA
    rw [hwt (S := (outerClass L (singularSet hL.finite) ∅ σ₀)) hR hC hne hx, hwt (S := O)
        (fun σ hσ ↦ hσ.1) hC hne hx]
    refine ⟨⟨fun ⟨σ, hσ, hσR⟩ ⟨τ, hτ, hτO⟩ ↦ hτO.2.2
      (mem_outerClass_empty h₀ hσR hτO.1 hτO.2.1 (hC.2 σ hσ τ hτ)), fun h ↦ ?_⟩, fun hpos ↦ ?_⟩
    · exact ⟨ρ, hρ, by_contra fun h' ↦ h ⟨ρ, hρ, hC.1 ρ hρ, hρA, h'⟩⟩
    · set D := C.filter (· ∈ (outerClass L (singularSet hL.finite) ∅ σ₀)) with hDdef
      refine mem_iUnion₂.2 ⟨D, ⟨hC.mono (Finset.filter_subset _ _), fun σ hσ ↦
        (Finset.mem_filter.1 hσ).2⟩, ?_⟩
      have hf : C.image c ∈ K.faces := mem_derived.2 ⟨C, hC, hne, rfl⟩
      have hxC := openFace_subset_convexHull _ hx
      have hD : (C.image c).filter (· ∈ c '' (outerClass L (singularSet hL.finite) ∅ σ₀)) =
          D.image c := by
        rw [Finset.filter_image]
        exact congrArg (Finset.image c) (Finset.filter_congr (himg hR hC))
      have hw : wt (outerClass L (singularSet hL.finite) ∅ σ₀) x = ∑ z ∈ D.image c, bary K z x := by
        simp only [wt, vertexMap_eq_sum hf hxC, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, hD]
      have hn : num x = ∑ z ∈ D.image c, bary K z x • z := by
        simp only [num, vertexMap_eq_sum hf hxC, smul_ite, smul_zero, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, hD]
      show (wt (outerClass L (singularSet hL.finite) ∅ σ₀) x)⁻¹ • num x ∈ _
      rw [hw, hn]
      refine Finset.centerMass_id_mem_convexHull (D.image c) (w := fun z ↦ bary K z x)
        (fun z hz ↦ ((bary_pos_iff hf hx z).2
          (Finset.image_subset_image (Finset.filter_subset _ _) hz)).le) (hw ▸ ?_)
      exact (hwt (S := (outerClass L (singularSet hL.finite) ∅ σ₀)) hR hC hne hx).2 hpos
  · intro x hxR
    have hxL := chainSet_subset_space hc hxR
    obtain ⟨C, hC, hne, hx⟩ := exists_chain_openFace hc hxL
    have hCR := (mem_chainSet_iff hc hC hne hx).1 hxR
    obtain ⟨σ, hσ⟩ := id hne
    refine ⟨⟨hxL, fun h ↦ (isOuterAt_of_mem h₀ (hCR hσ)).2.2
      ((mem_singularSet_iff hL hfull hc hC hne hx).1 h σ hσ)⟩,
      (hwt (S := (outerClass L (singularSet hL.finite) ∅ σ₀)) hR hC hne hx).2 ⟨σ, hσ, hCR hσ⟩, ?_⟩
    have hf : C.image c ∈ K.faces := mem_derived.2 ⟨C, hC, hne, rfl⟩
    have hxC := openFace_subset_convexHull _ hx
    obtain ⟨-, -, hsum, hpt⟩ := bary_spec hf hxC
    have hin : ∀ z ∈ C.image c, z ∈ c '' (outerClass L (singularSet hL.finite) ∅ σ₀) :=
        fun z hz ↦ by
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
      exact mem_image_of_mem c (hCR hτ)
    have hw : wt (outerClass L (singularSet hL.finite) ∅ σ₀) x = 1 := by
      rw [← hsum]
      simp only [wt, vertexMap_eq_sum hf hxC]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [hin z hz]
    show (wt (outerClass L (singularSet hL.finite) ∅ σ₀) x)⁻¹ • num x = x
    rw [hw, inv_one, one_smul]
    conv_rhs => rw [← hpt]
    simp only [num, vertexMap_eq_sum hf hxC]
    exact Finset.sum_congr rfl fun z hz ↦ by simp [hin z hz]
  · intro hoff x hxL hpos
    obtain ⟨C, hC, hne, hx⟩ := exists_chain_openFace hc hxL
    obtain ⟨σ, hσ, hσR⟩ := (hwt (S := (outerClass L
        (singularSet hL.finite) ∅ σ₀)) hR hC hne hx).1 hpos
    refine (mem_chainSet_iff hc hC hne hx).2 fun τ hτ ↦
      mem_outerClass_empty h₀ hσR (hC.1 τ hτ) (fun hτA ↦ ?_) (hC.2 σ hσ τ hτ)
    rcases hC.2 σ hσ τ hτ with h | h
    · exact (isOuterAt_of_mem h₀ hσR).2.2 ((Finset.coe_subset.2 h).trans hτA)
    · obtain ⟨y, hy⟩ := L.nonempty_of_mem_faces (hC.1 τ hτ)
      exact hoff σ hσR y (h hy) (hτA hy)

end Region

section Special

variable [FiniteDimensional ℝ E] (hL : IsSpineComplex L) (hc : IsCentreMap L c)
  (hfull : IsFullSingular hL.finite) (hspec : IsSpecialPolyhedron L.space)
  (hsing : Subtype.val '' spineSingularSet L.space = singularSet hL.finite)
  (h₀ : IsOuterAt L (singularSet hL.finite) ∅ σ₀)


include hc hfull hspec hsing h₀ in
/-- The core of a region is retracted onto from a plane, and if it has no boundary it is that
plane. -/
theorem exists_plane_retraction :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → E) (h : E → EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ (∀ y, f y ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀)) ∧
          ContinuousOn h (chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀)) ∧
      (∀ x ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀), f (h x) = x) ∧
      ((∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), ∀ v ∈ σ, v ∉ (singularSet hL.finite)) →
          h '' chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀) = univ) := by
  classical
  obtain ⟨w, w', r, hw, hw', hr, hsplit, hcore, hclosed⟩ := exists_retraction hL hc h₀ hfull
  set X := L.space
  set Z : Set X := (spineSingularSet X)ᶜ
  have hmemZ : ∀ x : X, x ∈ Z ↔ x.1 ∉ (singularSet hL.finite) := fun x ↦ by
    rw [← hsing]
    exact not_congr (Subtype.val_injective.mem_set_image).symm
  set S : Set X := Subtype.val ⁻¹' chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀)
  -- the core is connected and so in one component
  have hSval : Subtype.val '' S = chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀) := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 (chainSet_subset_space hc)]
  have hSpre : IsPreconnected S := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [hSval, ← iUnion_coreTriangles hL h₀]
    refine IsPreconnected.biUnion_of_reflTransGen (t := ((coreTriangles hL.finite c (outerClass L
        (singularSet hL.finite) ∅ σ₀)) : Set (Finset E)))
      (fun Y _ ↦ (convex_convexHull ℝ _).isPreconnected) fun X hX Y hY ↦ ?_
    refine Relation.ReflTransGen.mono ?_ _ _
      ((isConnected_coreTriangles hL hc h₀).2 X hX Y hY)
    rintro a b ⟨ha, -, e, he, -, hea, heb⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < e.card by rw [(mem_edges.1 he).1]; omega)
    exact ⟨⟨y, subset_convexHull ℝ _ (hea hy), subset_convexHull ℝ _ (heb hy)⟩, ha⟩
  obtain ⟨v, e, t, hflag, -⟩ := exists_flag hL h₀ (C := {σ₀}) ⟨by simpa using h₀.1, by simp⟩
    (Finset.singleton_nonempty _)
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 .refl)
  have hp : c {v} ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀) := mem_iUnion₂.2
    ⟨{{v}}, ⟨⟨by simpa using (isOuterAt_of_mem h₀ hflag.1).1, by simp⟩, by simpa using hflag.1⟩,
      by simp⟩
  set p : X := ⟨c {v}, chainSet_subset_space hc hp⟩
  have hSZ : S ⊆ Z := fun x hx ↦ (hmemZ x).2 (hcore x.1 hx).1.2
  set P := connectedComponentIn Z p
  have hSP : S ⊆ P := hSpre.subset_connectedComponentIn hp hSZ
  obtain ⟨φ⟩ := hspec.2.1 p (hSZ hp)
  -- the component is a part of the region
  set g : EuclideanSpace ℝ (Fin 2) → E := fun y ↦ (φ.symm y).1.1
  have hg : Continuous g := by fun_prop
  have hgmem : ∀ y, g y ∈ X \ (singularSet hL.finite) := fun y ↦
    ⟨(φ.symm y).1.2, (hmemZ _).1 (connectedComponentIn_subset Z p (φ.symm y).2)⟩
  have hpos : ∀ y, 0 < w (g y) := by
    have hgX : ∀ y, g y ∈ X := fun y ↦ (hgmem y).1
    have hcl : IsClopen {y | 0 < w (g y)} := by
      refine ⟨⟨?_⟩, isOpen_lt continuous_const (hw.comp_continuous hg hgX)⟩
      have : {y | 0 < w (g y)}ᶜ = {y | 0 < w' (g y)} := by
        ext y
        simp only [mem_compl_iff, mem_ofPred_eq, (hsplit _ (hgmem y)).1, not_not]
      rw [this]
      exact isOpen_lt continuous_const (hw'.comp_continuous hg hgX)
    have := hcl.eq_univ ⟨φ ⟨p, hSP hp⟩, by simpa [g] using (hcore _ hp).2.1⟩
    exact fun y ↦ (eq_univ_iff_forall.1 this) y
  let h : E → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if hx : x ∈ chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀) then φ ⟨⟨x,
        chainSet_subset_space hc hx⟩, hSP hx⟩ else 0
  refine ⟨fun y ↦ r (g y), h, hr.comp_continuous hg fun y ↦ ⟨(hgmem y).1, hpos y⟩,
    fun y ↦ (hsplit _ (hgmem y)).2 (hpos y), ?_, fun x hx ↦ ?_, fun hoff ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (φ.continuous.comp ((continuous_subtype_val.subtype_mk
      fun x : chainSet L c (outerClass L
          (singularSet hL.finite) ∅ σ₀) ↦ chainSet_subset_space hc x.2).subtype_mk
        fun x ↦ hSP x.2)).congr fun x ↦ ?_
    simp [h, x.2]
  · simp only [h, dif_pos hx, g, φ.symm_apply_apply]
    exact (hcore x hx).2.2
  · refine eq_univ_of_forall fun y ↦ ?_
    have hy := hclosed hoff _ (hgmem y).1 (hpos y)
    refine ⟨g y, hy, ?_⟩
    simp only [h, dif_pos hy, g]
    exact φ.apply_symm_apply y

include hc hfull hspec hsing h₀ in
/-- The cocycles on the core of a region are coboundaries. -/
theorem hasTrivialCocycles_coreTriangles : HasTrivialCocycles (coreTriangles hL.finite c
    (outerClass L (singularSet hL.finite) ∅ σ₀)) := by
  classical
  intro κ hκ
  obtain ⟨f, h, hf, hfm, hh, hfh, -⟩ := exists_plane_retraction hL hc hfull hspec hsing h₀
  set D := restrict (derived L c hc) (c '' (outerClass L (singularSet hL.finite) ∅ σ₀))
  have hDfin : D.faces.Finite := (finite_derived hL.finite).subset fun s hs ↦ hs.1
  have hR : ∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), σ ∈ L.faces := fun σ hσ ↦
      (isOuterAt_of_mem h₀ hσ).1
  have hface : ∀ s ∈ D.faces, ∃ C, IsFaceChain L C ∧ C.Nonempty ∧ ↑C ⊆ (outerClass L
      (singularSet hL.finite) ∅ σ₀) ∧ C.image c = s := by
    rintro s ⟨hs, hsR⟩
    obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hs
    refine ⟨C, hC, hne, fun σ hσ ↦ ?_, rfl⟩
    obtain ⟨τ, hτ, hτσ⟩ := hsR (Finset.mem_image_of_mem c hσ)
    exact hc.injOn (hR τ hτ) (hC.1 σ hσ) hτσ ▸ hτ
  have htri : ∀ Y ∈ (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)),
      Y ∈ D.faces := fun Y hY ↦ by
    obtain ⟨C, hC, h3, hCR, rfl⟩ := (mem_coreTriangles hL.finite).1 hY
    refine ⟨mem_derived.2 ⟨C, hC, Finset.card_pos.1 (by omega), rfl⟩, ?_⟩
    rw [Finset.coe_image]
    exact image_mono hCR
  have hspace : D.space = chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀) := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨C, hC, -, hCR, rfl⟩ := hface s hs
      exact mem_iUnion₂.2 ⟨C, ⟨hC, hCR⟩, hxs⟩
    · rw [← iUnion_coreTriangles hL h₀]
      exact iUnion₂_subset fun Y hY ↦ D.convexHull_subset_space (htri Y hY)
  let κ' : E → E → ZMod 2 := fun x y ↦ if x = y then 0 else κ {x, y}
  have hκ' : IsEdgeCocycle D κ' := by
    intro s hs x hx y hy z hz
    rcases eq_or_ne x y with rfl | hxy
    · simp [κ']
    rcases eq_or_ne y z with rfl | hyz
    · simp [κ']
    rcases eq_or_ne x z with rfl | hxz
    · simp [κ', hxy, hxy.symm, Finset.pair_comm, CharTwo.add_self_eq_zero]
    obtain ⟨C, hC, hne, hCR, rfl⟩ := hface s hs
    obtain ⟨v, e, t, hflag, hsub⟩ := exists_flag hL h₀ hC hne hCR
    obtain ⟨h1, h2, h3⟩ := hflag.chain hR
    have hY : ({x, y, z} : Finset E) ∈ (coreTriangles hL.finite c (outerClass L
        (singularSet hL.finite) ∅ σ₀)) := by
      refine (mem_coreTriangles hL.finite).2 ⟨_, h1, h2, h3,
          (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;>
          exact Finset.image_subset_image hsub (by assumption)
      · rw [Finset.card_image_of_injOn (hc.injOn.mono h1.1), h2,
          Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
    have hsum := hκ _ hY
    rw [sum_pairs κ hxy hxz hyz, add_left_comm] at hsum
    simp only [κ', hxy, hyz, hxz, if_false]
    exact (CharTwo.add_eq_zero.1 hsum).symm
  set V := hDfin.toFinset.biUnion id
  have hV : ∀ s ∈ D.faces, s ⊆ V := fun s hs x hx ↦
    Finset.mem_biUnion.2 ⟨s, hDfin.mem_toFinset.2 hs, hx⟩
  let G : C(EuclideanSpace ℝ (Fin 2), D.space) :=
    ⟨fun y ↦ ⟨f y, hspace.symm ▸ hfm y⟩, hf.subtype_mk _⟩
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (DoubleCover.complex V hκ' hV).space, z.1 = f 0 := by
    exact (DoubleCover.image_fst hκ' hV).symm.subset (G 0).2
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (DoubleCover.isCoveringMap_restrict hκ' hV hDfin).existsUnique_continuousMap_lifts G 0
      ⟨z, hz⟩ (Subtype.ext hz0)
  obtain ⟨ψ, hψ⟩ := DoubleCover.exists_coboundary_of_section hκ' hV hDfin
    (σ := fun x ↦ (F (h x)).1) (S := D.space)
    ((continuous_subtype_val.comp F.continuous).comp_continuousOn (hspace ▸ hh))
    (fun x _ ↦ (F (h x)).2) fun x hx ↦
      (congrArg Subtype.val (congrFun hF (h x))).trans (hfh x (hspace ▸ hx))
  refine ⟨ψ, fun X hX ↦ ?_⟩
  obtain ⟨hX2, Y, hY, hXY⟩ := mem_edges.1 hX
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hX2
  have := hψ Y (htri Y hY) (D.convexHull_subset_space (htri Y hY)) a (hXY (by simp)) b
    (hXY (by simp))
  rw [Finset.sum_pair hab, ← this]
  simp [κ', hab]

include hc hfull hspec hsing h₀ in
/-- The core of a region has a boundary. -/
theorem boundary_coreTriangles_nonempty : (boundary (coreTriangles hL.finite c (outerClass L
    (singularSet hL.finite) ∅ σ₀))).Nonempty := by
  by_contra hemp
  obtain ⟨f, h, -, -, hh, -, huniv⟩ := exists_plane_retraction hL hc hfull hspec hsing h₀
  have hoff : ∀ σ ∈ (outerClass L (singularSet hL.finite) ∅ σ₀), ∀ v ∈ σ, v ∉
      (singularSet hL.finite) := fun σ hσ v hv hvA ↦ hemp (by
    obtain ⟨X, hX, -⟩ := exists_boundary_of_chain hL hc h₀ (C := {σ})
      ⟨by simpa using (isOuterAt_of_mem h₀ hσ).1, by simp⟩ (Finset.singleton_nonempty _)
      (by simpa using ⟨hσ, v, hv, hvA⟩)
    exact ⟨X, hX⟩)
  exact noncompact_univ _ (huniv hoff ▸ (isCompact_chainSet hL.finite).image_of_continuousOn hh)

include hc hfull hspec hsing h₀ in
/-- **The core of a region of a special polyhedron is a disc.** -/
theorem isDisc_coreTriangles : TriangleSurface.IsDisc (coreTriangles hL.finite c (outerClass L
    (singularSet hL.finite) ∅ σ₀)) := by
  have h3 : ∀ Y ∈ (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)), Y.card =
      3 := fun Y hY ↦ by
    obtain ⟨C, hC, h3, -, rfl⟩ := (mem_coreTriangles hL.finite).1 hY
    rw [Finset.card_image_of_injOn (hc.injOn.mono hC.1), h3]
  have hd : ∀ X ∈ edges (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)),
      degree (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)) X ≤ 2 :=
      fun X hX ↦ (degree_le_two hL hc h₀ hX).1
  have hconn := isConnected_coreTriangles hL hc h₀
  have hb := boundary_coreTriangles_nonempty hL hc hfull hspec hsing h₀
  exact isDisc_of_eulerChar_eq_one h3 hd hconn hb
    ((isAcyclic_iff_eulerChar_eq_one h3 hd hconn hb).1
      (isAcyclic_of_cocycles (hasTrivialCocycles_coreTriangles hL hc hfull hspec hsing h₀)))

include hc hfull hspec hsing h₀ in
/-- **The core of a region is a cell whose boundary is the rim of the region.** -/
theorem isPLCell_chainSet_region :
    IsPLCell 1 (chainSet L c (outerClass L (singularSet hL.finite) ∅ σ₀)) (regionRim L c
        (singularSet hL.finite) (outerClass L (singularSet hL.finite) ∅ σ₀)) := by
  classical
  have hK : ∀ Y ∈ (coreTriangles hL.finite c (outerClass L (singularSet hL.finite) ∅ σ₀)), Y ∈
      (derived L c hc).faces := fun Y hY ↦ by
    obtain ⟨C, hC, h3, -, rfl⟩ := (mem_coreTriangles hL.finite).1 hY
    exact mem_derived.2 ⟨C, hC, Finset.card_pos.1 (by omega), rfl⟩
  obtain ⟨j, hj, hrim⟩ := (isDisc_coreTriangles hL hc hfull hspec hsing h₀).exists_bijOn_plBall
    (g := id) (fun Y hY ↦ (derived L c hc).indep (hK Y hY)) fun Y hY Y' hY' ↦ by
      simp only [image_id, Finset.coe_inter]
      exact (derived L c hc).inter_subset_convexHull (hK Y hY) (hK Y' hY')
  simp only [image_id] at hj hrim
  rw [iUnion_coreTriangles hL h₀] at hj
  refine ⟨j, hj, hrim.trans (Subset.antisymm (iUnion₂_subset fun X hX ↦ ?_) fun x hx ↦ ?_)⟩
  · obtain ⟨hXe, hX1⟩ := Finset.mem_filter.1 hX
    obtain ⟨e, t, he, ht, -, het, ⟨a, hae, haA⟩, rfl⟩ := (degree_le_two hL hc h₀ hXe).2 hX1
    intro x hx
    refine mem_iUnion₂.2 ⟨{e, t}, ⟨⟨by simpa using ⟨(isOuterAt_of_mem h₀ he).1,
      (isOuterAt_of_mem h₀ ht).1⟩, ?_⟩, ?_⟩, by simpa using hx⟩
    · intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [.inl subset_rfl, .inl het, .inr het, .inl subset_rfl]
    · rw [Finset.coe_pair]
      exact Set.insert_subset ⟨he, a, hae, haA⟩
        (Set.singleton_subset_iff.2 ⟨ht, a, het hae, haA⟩)
  · obtain ⟨C, ⟨hC, hCR⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨X, hX, hsub⟩ := exists_boundary_of_chain hL hc h₀ hC hne hCR
    exact mem_iUnion₂.2 ⟨X, hX, convexHull_mono (Finset.coe_subset.2 hsub) hxC⟩

end Special

end Canon.GluingSpines
