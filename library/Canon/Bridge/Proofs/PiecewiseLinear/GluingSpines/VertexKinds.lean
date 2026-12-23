/-
The links of the vertices of a triangulated simple polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FaceKinds

/-!
# Vertices of a triangulated simple polyhedron

Around a vertex the edges are lines and the triangles sheets, the lines in three sheets being
marked.  Comparison with the three models shows that the link graph is a subdivided circle, theta
graph or tetrahedral graph as the vertex is a point of the first, second or third kind.

## Main results

* `Canon.GluingSpines.isSpineLink_of_correspondence`: the criterion for graphs.
* `Canon.GluingSpines.vertex_kinds`: the link and the kind of a vertex.
-/

noncomputable section

open Set Filter Topology Metric Geometry SpineModel SpinePointKinds
open Canon.Ends

namespace Canon.GluingSpines

/-- A graph whose branch vertices and arcs correspond to a model with joined ends is a link of
that model. -/
theorem isSpineLink_of_correspondence {α β' σ' : Type*} [DecidableEq α] [Finite β'] [Nonempty σ']
    {Γ : Finset (Finset α)} {I' : β' → σ' → Prop} {n : ℕ}
    (hcard : ∀ e ∈ Γ, e.card = 2)
    (hthree : ∀ x ∈ branchVertices Γ, (Γ.filter (x ∈ ·)).card = 3)
    (g : {x // x ∈ branchVertices Γ} ≃ β') (f : Γ → σ') (hf : Function.Surjective f)
    (hker : ∀ e e', f e = f e' ↔ Relation.ReflTransGen (ArcAdj Γ) e.1 e'.1)
    (hinc : ∀ x k, I' (g x) k ↔ ∃ e : Γ, x.1 ∈ e.1 ∧ f e = k)
    (hjoin : ∀ k k', k = k' ∨ ∃ i i' m, I' i k ∧ I' i m ∧ I' i' m ∧ I' i' k')
    (hend : ∀ (_ : β') k, ∃ i j, i ≠ j ∧ ∀ l, I' l k ↔ l = i ∨ l = j)
    (hpair : ∀ i j, i ≠ j → ∃ k, ∀ l, I' l k ↔ l = i ∨ l = j)
    (hcount : n = 0 ∨ n = 2 ∨ n = 4) (hn : Nat.card β' = n) : IsSpineLink Γ n := by
  obtain ⟨e₀, he₀⟩ := hf (Classical.arbitrary σ')
  have hmem : ∀ e : Γ, ∀ z, Relation.ReflTransGen (ArcAdj Γ) e.1 z → z ∈ Γ := by
    intro e z hz
    induction hz with
    | refl => exact e.2
    | tail _ h _ => exact h.2.1
  have harc : ∀ (e : Γ) x, x ∈ arcEnds Γ e.1 ↔ ∃ hx, I' (g ⟨x, hx⟩) (f e) := by
    intro e x
    constructor
    · rintro ⟨hx, z, hez, hxz⟩
      exact ⟨hx, (hinc _ _).2 ⟨⟨z, hmem e z hez⟩, hxz, ((hker _ _).2 hez).symm⟩⟩
    · rintro ⟨hx, hI⟩
      obtain ⟨z, hxz, hz⟩ := (hinc _ _).1 hI
      exact ⟨hx, z.1, (hker _ _).1 hz.symm, hxz⟩
  let C : Finset α → Finset α → Prop :=
    Relation.ReflTransGen fun a b ↦ a ∈ Γ ∧ b ∈ Γ ∧ (a ∩ b).Nonempty
  have harcC : ∀ a b, Relation.ReflTransGen (ArcAdj Γ) a b → C a b :=
    fun a b hab ↦ by
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih =>
        obtain ⟨hb, hc, x, hxb, hxc, -⟩ := hbc
        exact ih.tail ⟨hb, hc, x, Finset.mem_inter.2 ⟨hxb, hxc⟩⟩
  have hshare : ∀ i (e e' : Γ), I' i (f e) → I' i (f e') → C e.1 e'.1 := by
    intro i e e' h h'
    obtain ⟨x, rfl⟩ := g.surjective i
    obtain ⟨z, hz, hze⟩ := (hinc _ _).1 h
    obtain ⟨z', hz', hze'⟩ := (hinc _ _).1 h'
    exact ((harcC _ _ ((hker _ _).1 hze.symm)).tail
      ⟨z.2, z'.2, x.1, Finset.mem_inter.2 ⟨hz, hz'⟩⟩).trans (harcC _ _ ((hker _ _).1 hze'))
  refine ⟨hcard, ⟨e₀.1, e₀.2⟩, fun a ha b hb ↦ ?_, hcount, ?_, hthree, fun hn0 e he ↦ ?_,
    fun a ha b hb hab ↦ ?_⟩
  · rcases hjoin (f ⟨a, ha⟩) (f ⟨b, hb⟩) with h | ⟨i, i', m, h1, h2, h3, h4⟩
    · exact harcC _ _ ((hker _ _).1 h)
    · obtain ⟨z, rfl⟩ := hf m
      exact (hshare i ⟨a, ha⟩ z h1 h2).trans (hshare i' z ⟨b, hb⟩ h3 h4)
  · rw [← hn, ← Nat.card_congr g, Nat.card_eq_fintype_card, Fintype.card_coe]
  · obtain ⟨i₀⟩ : Nonempty β' := (Nat.card_pos_iff.1 (hn.symm ▸ Nat.pos_of_ne_zero hn0)).1
    obtain ⟨i, j, hij, hk⟩ := hend i₀ (f ⟨e, he⟩)
    refine ⟨g.symm i, g.symm j, fun h ↦ hij (g.symm.injective (Subtype.ext h)), ?_⟩
    ext x
    rw [harc ⟨e, he⟩]
    constructor
    · rintro ⟨hx, hI⟩
      rcases (hk _).1 hI with h | h
      · exact Or.inl (by rw [← h, g.symm_apply_apply])
      · exact Or.inr (by rw [mem_singleton_iff, ← h, g.symm_apply_apply])
    · rintro (rfl | rfl)
      · exact ⟨(g.symm i).2, (hk _).2 (Or.inl (g.apply_symm_apply i))⟩
      · exact ⟨(g.symm j).2, (hk _).2 (Or.inr (g.apply_symm_apply j))⟩
  · obtain ⟨k, hk⟩ := hpair (g ⟨a, ha⟩) (g ⟨b, hb⟩)
      fun h ↦ hab (congrArg Subtype.val (g.injective h))
    obtain ⟨e, rfl⟩ := hf k
    refine ⟨e.1, e.2, ?_⟩
    ext x
    rw [harc e]
    constructor
    · rintro ⟨hx, hI⟩
      rcases (hk _).1 hI with h | h
      · exact Or.inl (congrArg Subtype.val (g.injective h))
      · exact Or.inr (congrArg Subtype.val (g.injective h))
    · rintro (rfl | rfl)
      · exact ⟨ha, (hk _).2 (Or.inl rfl)⟩
      · exact ⟨hb, (hk _).2 (Or.inr rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) {q : E}

/-- An edge opposite a vertex is two points that make a triangle with it. -/
theorem mem_linkEdges {ε : Finset E} :
    ε ∈ linkEdges hL q ↔ q ∉ ε ∧ ε.card = 2 ∧ insert q ε ∈ L.faces := by
  simp only [linkEdges, Finset.mem_image, Finset.mem_filter, mem_topFaces]
  constructor
  · rintro ⟨t, ⟨⟨ht, htc⟩, hqt⟩, rfl⟩
    exact ⟨Finset.notMem_erase q t, by rw [Finset.card_erase_of_mem hqt, htc],
      by rwa [Finset.insert_erase hqt]⟩
  · rintro ⟨hq, hc, hf⟩
    exact ⟨_, ⟨⟨hf, by rw [Finset.card_insert_of_notMem hq, hc]⟩, Finset.mem_insert_self q ε⟩,
      Finset.erase_insert hq⟩

/-- The edges at a point of a link are the triangles on the edge to it. -/
theorem card_filter_linkEdges {x : E} (hx : x ≠ q) :
    ((linkEdges hL q).filter (x ∈ ·)).card = (trianglesAt hL {q, x}).card := by
  refine Finset.card_nbij' (insert q ·) (·.erase q) (fun ε hε ↦ ?_) (fun t ht ↦ ?_)
    (fun ε hε ↦ ?_) fun t ht ↦ ?_
  · obtain ⟨hε, hxε⟩ := Finset.mem_filter.1 hε
    obtain ⟨hq, hc, hf⟩ := (mem_linkEdges hL).1 hε
    exact (mem_trianglesAt hL).2 ⟨⟨hf, by rw [Finset.card_insert_of_notMem hq, hc]⟩,
      Finset.insert_subset_insert q (Finset.singleton_subset_iff.2 hxε)⟩
  · obtain ⟨⟨hf, hc⟩, hsub⟩ := (mem_trianglesAt hL).1 ht
    have hq : q ∈ t := hsub (Finset.mem_insert_self _ _)
    exact Finset.mem_filter.2 ⟨(mem_linkEdges hL).2 ⟨Finset.notMem_erase q t,
      by rw [Finset.card_erase_of_mem hq, hc], by rwa [Finset.insert_erase hq]⟩,
      Finset.mem_erase.2 ⟨hx, hsub (by simp)⟩⟩
  · exact Finset.erase_insert ((mem_linkEdges hL).1 (Finset.mem_filter.1 hε).1).1
  · exact Finset.insert_erase (((mem_trianglesAt hL).1 ht).2 (Finset.mem_insert_self _ _))

/-- The ends of the link edges span edges with the vertex. -/
theorem pair_mem_faces_of_mem_link {x : E} (hx : x ∈ (linkEdges hL q).biUnion id) :
    x ≠ q ∧ ({q, x} : Finset E) ∈ L.faces := by
  obtain ⟨ε, hε, hxε : x ∈ ε⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨hq, -, hf⟩ := (mem_linkEdges hL).1 hε
  exact ⟨fun e ↦ hq (e ▸ hxε), L.down_closed hf
    (Finset.insert_subset_insert q (Finset.singleton_subset_iff.2 hxε)) (Finset.insert_nonempty _ _)⟩

variable [FiniteDimensional ℝ E] (h : IsSimpleSpine L.space)
include h

/-- A branch point of a link has three edges. -/
theorem branch_three {x : E} (hx : x ∈ branchVertices (linkEdges hL q)) :
    ((linkEdges hL q).filter (x ∈ ·)).card = 3 := by
  obtain ⟨hxV, hne⟩ := Finset.mem_filter.1 hx
  obtain ⟨hxq, he⟩ := pair_mem_faces_of_mem_link hL hxV
  obtain ⟨y, hy⟩ := openFace_nonempty (E := E) (s := {q, x}) (by simp)
  rw [card_filter_linkEdges hL hxq] at hne ⊢
  exact ((edge_kinds hL h he (Finset.card_pair hxq.symm) hy).resolve_left fun h' ↦ hne h'.1).1

/-- Around a vertex the open edges are lines and the open triangles are sheets. -/
theorem exists_vertexStrata (hq : {q} ∈ L.faces) :
    ∃ U, IsStrata L.space q U
      (fun x : ↥((linkEdges hL q).biUnion id) ↦ openFace ({q, x.1} : Finset E))
      (fun ε : ↥(linkEdges hL q) ↦ openFace (insert q ε.1))
      (fun x ε ↦ x.1 ∈ ε.1) (fun x ↦ x.1 ∈ branchVertices (linkEdges hL q))
      (notDiscIn L.space) := by
  have hqo : q ∈ openFace ({q} : Finset E) := by rw [openFace_singleton]; rfl
  obtain ⟨U, hU, hqU, hstar⟩ := exists_star_nhds hL hq hqo
  have hV : ∀ x : ↥((linkEdges hL q).biUnion id), x.1 ≠ q ∧ ({q, x.1} : Finset E) ∈ L.faces ∧
      ({q, x.1} : Finset E).card = 2 := fun x ↦
    ⟨(pair_mem_faces_of_mem_link hL x.2).1, (pair_mem_faces_of_mem_link hL x.2).2,
      Finset.card_pair (pair_mem_faces_of_mem_link hL x.2).1.symm⟩
  have hS : ∀ ε : ↥(linkEdges hL q), insert q ε.1 ∈ L.faces ∧ (insert q ε.1).card = 3 := fun ε ↦
    ⟨((mem_linkEdges hL).1 ε.2).2.2, by
      rw [Finset.card_insert_of_notMem ((mem_linkEdges hL).1 ε.2).1,
        ((mem_linkEdges hL).1 ε.2).2.1]⟩
  have hoff : ∀ {u : Finset E}, u ∈ L.faces → 1 < u.card → ∀ z ∈ openFace u, z ≠ q :=
    fun hu hc z hz e ↦ by
      have := congrArg Finset.card (face_eq_of_mem_openFace hu hq hz (e ▸ hqo))
      rw [Finset.card_singleton] at this
      omega
  have hclose : ∀ {u : Finset E} {z : E}, z ∈ convexHull ℝ (u : Set E) → z ∈ closure (openFace u) :=
    fun {u z} hz ↦ mem_closure_iff.2 fun V hV hzV ↦ by
      obtain ⟨w, hw, hwV⟩ := exists_mem_openFace_inter hz hV hzV
      exact ⟨w, hwV, hw⟩
  refine ⟨U,
    { isOpen := hU
      mem := ⟨openFace_subset_space hq hqo, hqU⟩
      cover := fun z hz hne ↦ ?_
      line_subset := fun x z hz ↦ ⟨openFace_subset_space (hV x).2.1 hz,
        hoff (hV x).2.1 (by rw [(hV x).2.2]; norm_num) z hz⟩
      sheet_subset := fun ε z hz ↦ ⟨openFace_subset_space (hS ε).1 hz,
        hoff (hS ε).1 (by rw [(hS ε).2]; norm_num) z hz⟩
      line_inj := fun x x' z hz hz' ↦ Subtype.ext <| by
        have he := face_eq_of_mem_openFace (hV x).2.1 (hV x').2.1 hz hz'
        have hx : x.1 ∈ ({q, x'.1} : Finset E) := he ▸ by simp
        simpa [(hV x).1] using hx
      sheet_inj := fun ε ε' z hz hz' ↦ Subtype.ext <| by
        have he := congrArg (·.erase q) (face_eq_of_mem_openFace (hS ε).1 (hS ε').1 hz hz')
        simpa [Finset.erase_insert ((mem_linkEdges hL).1 ε.2).1,
          Finset.erase_insert ((mem_linkEdges hL).1 ε'.2).1] using he
      line_notMem_sheet := fun x ε z hz hz' ↦ by
        have := congrArg Finset.card (face_eq_of_mem_openFace (hV x).2.1 (hS ε).1 hz hz')
        rw [(hV x).2.2, (hS ε).2] at this
        omega
      isConnected_line := fun x r hr ↦ isConnected_inter_ball (convex_openFace _)
        (hclose (subset_convexHull ℝ _ (by simp))) hr
      isConnected_sheet := fun ε r hr ↦ isConnected_inter_ball (convex_openFace _)
        (hclose (subset_convexHull ℝ _ (by simp))) hr
      sheet_nhds := fun ε z hz ↦ ?_
      line_nhds := fun x z hz ↦ ?_
      line_closure := fun x ε hxε z hz ↦ hclose (convexHull_mono (Finset.coe_subset.2
        (Finset.insert_subset_insert q (Finset.singleton_subset_iff.2 hxε)))
        (openFace_subset_convexHull _ hz))
      marked_line := fun x z hz ↦ ?_
      not_marked_sheet := fun ε z hz hm ↦
        hm.2 (disc_of_mem_triangle hL h (hS ε).1 (hS ε).2 hz) }⟩
  · obtain ⟨u, hu, hqu, hzu⟩ := hstar z hz
    rw [Finset.singleton_subset_iff] at hqu
    have hle := card_le_three h hu
    have hpos := Finset.card_pos.2 ⟨q, hqu⟩
    obtain h1 | h2 | h3 : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h1
      obtain rfl := Finset.mem_singleton.1 hqu
      rw [openFace_singleton] at hzu
      exact absurd hzu hne
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1
        (show (u.erase q).card = 1 by rw [Finset.card_erase_of_mem hqu, h2])
      have hu' : u = {q, x} := by rw [← Finset.insert_erase hqu, hx]
      obtain ⟨t, ht, hut, htc⟩ := exists_triangle_superset hL h hu
      have hxu : x ∈ u.erase q := by rw [hx]; exact Finset.mem_singleton_self x
      have hxV : x ∈ (linkEdges hL q).biUnion id := by
        refine Finset.mem_biUnion.2 ⟨t.erase q, (mem_linkEdges hL).2 ⟨Finset.notMem_erase q t,
          by rw [Finset.card_erase_of_mem (hut hqu), htc],
          by rwa [Finset.insert_erase (hut hqu)]⟩, ?_⟩
        exact Finset.erase_subset_erase q hut hxu
      exact Or.inl ⟨⟨x, hxV⟩, hu' ▸ hzu⟩
    · refine Or.inr ⟨⟨u.erase q, (mem_linkEdges hL).2 ⟨Finset.notMem_erase q u,
        by rw [Finset.card_erase_of_mem hqu, h3], by rwa [Finset.insert_erase hqu]⟩⟩, ?_⟩
      rwa [Finset.insert_erase hqu]
  · obtain ⟨V, hV, hzV, hVstar⟩ := exists_star_nhds hL (hS ε).1 hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV)]
      with w hw hwV
    obtain ⟨u, hu, htu, hwu⟩ := hVstar w ⟨hw, hwV⟩
    rwa [← Finset.eq_of_subset_of_card_le htu ((card_le_three h hu).trans (hS ε).2.ge)] at hwu
  · obtain ⟨V, hV', hzV, hVstar⟩ := exists_star_nhds hL (hV x).2.1 hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV'.mem_nhds hzV)]
      with w hw hwV
    obtain ⟨u, hu, hsu, hwu⟩ := hVstar w ⟨hw, hwV⟩
    rcases eq_or_ne u {q, x.1} with rfl | hne
    · exact Or.inl hwu
    · have hlt := Finset.card_lt_card (hsu.ssubset_of_ne hne.symm)
      rw [(hV x).2.2] at hlt
      have hqu : q ∈ u := hsu (Finset.mem_insert_self _ _)
      refine Or.inr ⟨⟨u.erase q, (mem_linkEdges hL).2 ⟨Finset.notMem_erase q u,
        ?_, by rwa [Finset.insert_erase hqu]⟩⟩,
        Finset.mem_erase.2 ⟨(hV x).1, hsu (by simp)⟩, by rwa [Finset.insert_erase hqu]⟩
      rw [Finset.card_erase_of_mem hqu]
      have := card_le_three h hu
      omega
  · show notDiscIn L.space z ↔ x.1 ∈ branchVertices (linkEdges hL q)
    rw [branchVertices, Finset.mem_filter, and_iff_right x.2, card_filter_linkEdges hL (hV x).1]
    rcases edge_kinds hL h (hV x).2.1 (hV x).2.2 hz with ⟨hd, hk⟩ | ⟨hd, hk⟩
    · exact iff_of_false (fun hm ↦ hm.2 hk) fun hne ↦ hne hd
    · exact iff_of_true ⟨_, not_disc_of_tripleLine hk⟩ (by omega)

/-- A vertex is of the disc kind, on a triple line or a cone point as its link is a circle, a
theta graph or a tetrahedral graph. -/
theorem vertex_kinds (hq : {q} ∈ L.faces) {hqQ : q ∈ L.space} :
    (IsSpinePointOfKind L.space disc ⟨q, hqQ⟩ ∧ IsSpineLink (linkEdges hL q) 0) ∨
      (IsSpinePointOfKind L.space tripleLine ⟨q, hqQ⟩ ∧ IsSpineLink (linkEdges hL q) 2) ∨
      (IsSpinePointOfKind L.space vertexCone ⟨q, hqQ⟩ ∧ IsSpineLink (linkEdges hL q) 4) := by
  have : T2Space L.space := h.2.2.1
  obtain ⟨U, hst⟩ := exists_vertexStrata hL h hq
  set Γ := linkEdges hL q
  have hcard : ∀ e ∈ Γ, e.card = 2 := fun e he ↦ ((mem_linkEdges hL).1 he).2.1
  have hthree : ∀ x ∈ branchVertices Γ, (Γ.filter (x ∈ ·)).card = 3 :=
    fun x hx ↦ branch_three hL h hx
  have hplain : ∀ b : ↥(Γ.biUnion id), ¬ b.1 ∈ branchVertices Γ → ∃ t : Γ, b.1 ∈ t.1 :=
    fun b _ ↦ (Finset.mem_biUnion.1 b.2).elim fun t ht ↦ ⟨⟨t, ht.1⟩, ht.2⟩
  let R : Γ → Γ → Prop := IsStrata.PlainAdj (fun (x : ↥(Γ.biUnion id)) (ε : Γ) ↦ x.1 ∈ ε.1)
    (fun x ↦ x.1 ∈ branchVertices Γ)
  have hR : ∀ e e' : Γ, Relation.ReflTransGen R e e' ↔
      Relation.ReflTransGen (ArcAdj Γ) e.1 e'.1 := fun e e' ↦ by
    constructor
    · refine fun he ↦ Relation.ReflTransGen.lift (Subtype.val : Γ → Finset E) ?_ e e' he
      rintro t t' ⟨x, hx, hxt, hxt'⟩
      refine ⟨t.2, t'.2, x.1, hxt, hxt', ?_⟩
      by_contra hne
      exact hx (Finset.mem_filter.2 ⟨x.2, hne⟩)
    · suffices ∀ z, Relation.ReflTransGen (ArcAdj Γ) e.1 z →
          ∃ hz : z ∈ Γ, Relation.ReflTransGen R e ⟨z, hz⟩ from fun he ↦ (this _ he).2
      intro z hz
      induction hz with
      | refl => exact ⟨e.2, .refl⟩
      | tail _ hbc ih =>
        obtain ⟨hb, hb'⟩ := ih
        obtain ⟨-, hc, x, hxb, hxc, hd⟩ := hbc
        exact ⟨hc, hb'.tail ⟨⟨x, Finset.mem_biUnion.2 ⟨_, hb, hxb⟩⟩,
          fun hx ↦ (Finset.mem_filter.1 hx).2 hd, hxb, hxc⟩⟩
  let e₁ : {b : ↥(Γ.biUnion id) // b.1 ∈ branchVertices Γ} ≃ {x // x ∈ branchVertices Γ} :=
    Equiv.subtypeSubtypeEquivSubtype fun {x} hx ↦ (Finset.mem_filter.1 hx).1
  rcases h.2.2.2 ⟨q, hqQ⟩ with hk | hk | hk
  · refine Or.inl ⟨hk, ?_⟩
    obtain ⟨V, V', φ, ψ, hg⟩ := exists_isGerm_of_kind isConeModel_disc disc_eq_discPlane hk
    obtain ⟨g, f, hf, hker, hinc⟩ := hst.exists_correspondence hplain isStrata_plane hg
    exact isSpineLink_of_correspondence (I' := fun (_ : Empty) (_ : Unit) ↦ True) hcard hthree
      (e₁.symm.trans g) f hf
      (fun e e' ↦ (hker e e').trans (hR e e')) (fun x k ↦ hinc (e₁.symm x) k)
      (fun _ _ ↦ Or.inl rfl) (fun i ↦ i.elim) (fun i ↦ i.elim) (Or.inl rfl) (by simp)
  · refine Or.inr (Or.inl ⟨hk, ?_⟩)
    obtain ⟨V, V', φ, ψ, hg⟩ := exists_isGerm_of_kind TetrahedralCone.isConeModel_tripleLine
      TetrahedralCone.tripleLine_eq hk
    obtain ⟨g, f, hf, hker, hinc⟩ := hst.exists_correspondence hplain isStrata_tripleSpace hg
    exact isSpineLink_of_correspondence (I' := fun (_ : Bool) (_ : Fin 3) ↦ True) hcard hthree
      (e₁.symm.trans g) f hf
      (fun e e' ↦ (hker e e').trans (hR e e')) (fun x k ↦ hinc (e₁.symm x) k)
      (fun k _ ↦ Or.inr ⟨true, true, k, trivial, trivial, trivial, trivial⟩)
      (fun _ _ ↦ ⟨true, false, by simp, fun l ↦ iff_of_true trivial (by cases l <;> simp)⟩)
      (fun i j hij ↦ ⟨0, fun l ↦ iff_of_true trivial
        (by cases i <;> cases j <;> cases l <;> simp at hij ⊢)⟩)
      (Or.inr (Or.inl rfl)) (by simp)
  · refine Or.inr (Or.inr ⟨hk, ?_⟩)
    obtain ⟨V, V', φ, ψ, hg⟩ := exists_isGerm_of_kind TetrahedralCone.isConeModel_vertexCone
      TetrahedralCone.vertexCone_eq hk
    obtain ⟨g, f, hf, hker, hinc⟩ := hst.exists_correspondence hplain isStrata_cone hg
    have hpair : ∀ i j : Fin 4, i ≠ j → ∃ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
        ∀ l : Fin 4, (l = p.1.1 ∨ l = p.1.2) ↔ (l = i ∨ l = j) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨⟨(i, j), hlt⟩, fun _ ↦ Iff.rfl⟩
      · exact ⟨⟨(j, i), hlt⟩, fun _ ↦ or_comm⟩
    have : Nonempty {p : Fin 4 × Fin 4 // p.1 < p.2} := ⟨⟨(0, 1), by decide⟩⟩
    exact isSpineLink_of_correspondence hcard hthree (e₁.symm.trans g) f hf
      (fun e e' ↦ (hker e e').trans (hR e e')) (fun x k ↦ hinc (e₁.symm x) k)
      (fun k k' ↦ by
        rcases eq_or_ne k.1.1 k'.1.1 with hkk | hkk
        · exact Or.inr ⟨k.1.1, k.1.1, k, .inl rfl, .inl rfl, .inl rfl, .inl hkk⟩
        · obtain ⟨m, hm⟩ := hpair _ _ hkk
          exact Or.inr ⟨k.1.1, k'.1.1, m, .inl rfl, (hm _).2 (.inl rfl), (hm _).2 (.inr rfl),
            .inl rfl⟩)
      (fun _ k ↦ ⟨k.1.1, k.1.2, k.2.ne, fun _ ↦ Iff.rfl⟩) hpair
      (Or.inr (Or.inr rfl)) (by simp)

end Canon.GluingSpines
