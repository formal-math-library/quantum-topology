/-
All regions of a child from those over the surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildCells

/-!
# All regions of a child

A region of a child has a point off the surface, and is one of the three known kinds, or lies
over the surface, where the drawing gives the cell: one with a new face whose kept faces are
pairwise adjacent.  A cell of kept faces, or one with two opposite kept faces and a new one,
which then is that of a crossing arc, belongs to the former, the others to the latter.  So each
region is that of a cell or a non-compact cusp and each cell has one region.

## Main results

* `Manifold3.Pattern.Cut.child_region_cases`: cells and non-compact cusps.
* `Manifold3.Pattern.Cut.child_cell_region`: one region for each cell.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern

/-- In a cell two faces that are not adjacent are opposite corners of a square. -/
theorem IsCell.exists_opposite {F : Type} {D : SimpleGraph F} {s : Set F} (hs : IsCell D s)
    {a b : F} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) (hn : ¬ D.Adj a b) :
    ∃ c d, c ≠ d ∧ s = {a, c, b, d} ∧ (D.Adj a c ∧ D.Adj b c) ∧ D.Adj a d ∧ D.Adj b d := by
  rcases hs with ⟨x, y, z, hxy, hyz, hzx, rfl⟩ | ⟨x, y, z, w, ⟨h1, h2, h3, h4, h5, h6, -, -⟩, rfl⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne | exact absurd hxy hn | exact absurd hxy.symm hn
        | exact absurd hyz hn | exact absurd hyz.symm hn | exact absurd hzx hn
        | exact absurd hzx.symm hn
  · simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne | exact absurd h1 hn | exact absurd h1.symm hn
        | exact absurd h2 hn | exact absurd h2.symm hn | exact absurd h3 hn
        | exact absurd h3.symm hn | exact absurd h4 hn | exact absurd h4.symm hn
        | exact ⟨y, w, h6, rfl, ⟨h1, h2.symm⟩, h4.symm, h3⟩
        | exact ⟨y, w, h6, by ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
            ⟨h2.symm, h1⟩, h3, h4.symm⟩
        | exact ⟨x, z, h5, by ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
            ⟨h1.symm, h4⟩, h2, h3.symm⟩
        | exact ⟨x, z, h5, by ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
            ⟨h4, h1.symm⟩, h3.symm, h2⟩

/-- Two faces with two common neighbours lie in one cell at most as opposite faces. -/
theorem IsCell.eq_of_encard {F : Type} {D : SimpleGraph F} {s t : Set F} (hs : IsCell D s)
    (ht : IsCell D t) {a b : F} (ha : a ∈ s) (hb : b ∈ s) (ha' : a ∈ t) (hb' : b ∈ t) (hne : a ≠ b)
    (hn : ¬ D.Adj a b) (hcard : {d | D.Adj a d ∧ D.Adj b d}.encard = 2) : s = t := by
  have key : ∀ {u : Set F}, IsCell D u → a ∈ u → b ∈ u →
      u = insert a (insert b {d | D.Adj a d ∧ D.Adj b d}) := fun {u} hu hau hbu => by
    obtain ⟨c, d, hcd, rfl, hc, hd⟩ := hu.exists_opposite hau hbu hne hn
    have hsub : ({c, d} : Set F) ⊆ {d | D.Adj a d ∧ D.Adj b d} :=
      insert_subset hc (singleton_subset_iff.2 hd)
    have hN : ({c, d} : Set F) = {d | D.Adj a d ∧ D.Adj b d} :=
      (Set.toFinite ({c, d} : Set F)).eq_of_subset_of_encard_le hsub
        (by rw [hcard, encard_pair hcd])
    rw [← hN, Set.insert_comm c b]
  rw [key hs ha hb, key ht ha' hb']

/-- A cell of faces in the range of an embedding is the image of a cell. -/
theorem IsCell.of_subset_range {F F' : Type} {D : SimpleGraph F} {D' : SimpleGraph F'}
    (f : D ↪g D') {s : Set F'} (hs : IsCell D' s) (hr : s ⊆ range f) : IsCell D (f ⁻¹' s) := by
  rcases hs with ⟨a, b, d, hab, hbd, hda, rfl⟩ | ⟨a, b, d, e, hsq, rfl⟩
  · obtain ⟨a, rfl⟩ := hr (mem_insert a _)
    obtain ⟨b, rfl⟩ := hr (show b ∈ _ by simp)
    obtain ⟨d, rfl⟩ := hr (show d ∈ _ by simp)
    refine .inl ⟨a, b, d, f.map_adj_iff.1 hab, f.map_adj_iff.1 hbd, f.map_adj_iff.1 hda, ?_⟩
    rw [← image_singleton, ← image_insert_eq, ← image_insert_eq, preimage_image_eq _ f.injective]
  · obtain ⟨a, rfl⟩ := hr (mem_insert a _)
    obtain ⟨b, rfl⟩ := hr (show b ∈ _ by simp)
    obtain ⟨d, rfl⟩ := hr (show d ∈ _ by simp)
    obtain ⟨e, rfl⟩ := hr (show e ∈ _ by simp)
    refine .inr ⟨a, b, d, e, (isSquare_map_iff f).1 hsq, ?_⟩
    rw [← image_singleton, ← image_insert_eq, ← image_insert_eq, ← image_insert_eq,
      preimage_image_eq _ f.injective]

namespace Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F F' : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [LocallyPathConnectedSpace W] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cut m m') (st : Stage m p G D)
  (hp : Canon.IsUniversalCover p) (w₀ : W) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
  {D' : SimpleGraph F'} {place : F' → Set (c.LiftedPiece hp w₀ v)}
  {link : F' → F' → Set (c.LiftedPiece hp w₀ v)}
  (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')
  (hmem : ∀ (u : F') (s : Set F'), ∀ y ∈ place u, y ∈ web D' place link s → u ∈ s)
  [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
  (hX : IsTopologicalManifold 3 X)
  (hf : ∀ u, place (f u) = {y | y.1.1.2 ∈ st.place u.1})
  (hl : ∀ u u', D.Adj u.1 u'.1 → link (f u) (f u') = {y | y.1.1.2 ∈ st.link u.1 u'.1})
  (hweb' : ∀ u ∈ web D' place link univ, p u.1.1.2 ∉ c.C.surface →
    u.1.1.2 ∈ web D st.place st.link univ)
  (hnew : ∀ u : c.LiftedPiece hp w₀ v, p u.1.1.2 ∈ c.newSides → u ∈ web D' place link univ)
  (hlink : ∀ u u', D'.Adj u u' → ∃ x ∈ link u u', p x.1.1.2 ∉ m.sides ∪ c.newSides)
  (face : W → F')
  (hband : ∀ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, a ≠ b →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty →
      ∃ B : CrossingBand c st hp w₀ z a b D' place link f, B.face = face z)
  (hsep : ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    c.IsCrossingPoint p z' → face z = face z' →
      z' ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z)
  (hnadj : ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    c.IsCrossingPoint p z' → z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z →
      ¬ D'.Adj (face z) (face z'))
  (hover : ∀ y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
      web D' place link univ,
    (∀ u ∈ connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
        web D' place link univ) y, p u.1.1.2 ∈ c.C.surface) →
    ∃ s, IsCell D' s ∧ IsCellRegion D' place link s (connectedComponentIn
        ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧
      (∃ n ∈ s, n ∉ range f) ∧ ∀ a b, f a ∈ s → f b ∈ s → a ≠ b → D.Adj a.1 b.1)

include hX hf hl hweb' hnew hband hsep hnadj hover in
/-- **Each region of a child is that of a cell or a non-compact lifted cusp.** -/
theorem child_region_cases :
    ∀ R ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) D' place link,
      (∃ s, IsCell D' s ∧ IsCellRegion D' place link s R) ∨
        ∃ y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp,
          ¬ IsCompact (connectedComponentIn
            ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp) y) ∧
          R = connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' m'.cusp) y \
            web D' place link univ := by
  rintro _ ⟨y, hy, rfl⟩
  by_cases hS : ∃ u ∈ connectedComponentIn
      ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ) y,
      p u.1.1.2 ∉ c.C.surface
  · obtain ⟨u, hu, huS⟩ := hS
    rw [connectedComponentIn_eq hu]
    rcases c.child_component_cases st hp w₀ f hX hf hl hweb' hnew face hband hsep hnadj
        (connectedComponentIn_subset _ _ hu) huS with ⟨s, hs, hsC, -⟩ | ⟨w, hw, hnc, hC, -⟩
    exacts [.inl ⟨s, hs, hsC⟩, .inr ⟨w, hw, hnc, hC⟩]
  · push Not at hS
    obtain ⟨s, hs, hsC, -⟩ := hover y hy hS
    exact .inl ⟨s, hs, hsC⟩

variable
  (huniq : ∀ s, IsCell D' s →
    ∀ R ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) D' place link,
    ∀ R' ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) D' place link,
    (∀ u ∈ R, p u.1.1.2 ∈ c.C.surface) → (∀ u ∈ R', p u.1.1.2 ∈ c.C.surface) →
    IsCellRegion D' place link s R → IsCellRegion D' place link s R' → R = R')
  (hexists : ∀ s, IsCell D' s → (∃ n ∈ s, n ∉ range f) →
    (∀ a b, f a ∈ s → f b ∈ s → a ≠ b → D.Adj a.1 b.1) →
    ∃ R ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) D' place link,
      IsCellRegion D' place link s R)
  (hcross : ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, ∀ n, a ≠ b → ¬ D.Adj a.1 b.1 →
    n ∉ range f → D'.Adj (f a) n → D'.Adj (f b) n →
    ∃ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty)
  (hcount : ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, ∀ n, a ≠ b → ¬ D.Adj a.1 b.1 →
    n ∉ range f → D'.Adj (f a) n → D'.Adj (f b) n →
    {d | D'.Adj (f a) d ∧ D'.Adj (f b) d}.encard = 2)

include hX hf hl hweb' hnew hlink hmem hband hsep hnadj hover huniq hexists hcross hcount in
/-- **Each cell of a child has one region.** -/
theorem child_cell_region {s : Set F'} (hs : IsCell D' s) :
    ∃! R, R ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) D' place link ∧
      IsCellRegion D' place link s R := by
  set A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ
  -- a region with a point off the surface has no cell of the other kind
  have hoff : ∀ y ∈ A, ∀ u ∈ connectedComponentIn A y, p u.1.1.2 ∉ c.C.surface →
      IsCellRegion D' place link s (connectedComponentIn A y) →
      s ⊆ range f ∨ ∃ a b, a ≠ b ∧ ¬ D.Adj a.1 b.1 ∧ f a ∈ s ∧ f b ∈ s := by
    intro y hy u hu huS h
    rw [connectedComponentIn_eq hu] at h
    exact (c.child_cell_component_cases st hp w₀ f hmem hX hf hl hweb' hnew hlink face hband hsep
      hnadj hs (connectedComponentIn_subset A y hu) huS h).imp (fun h => h.1) fun h => h.1
  have hon : ∀ y ∈ A, (∀ u ∈ connectedComponentIn A y, p u.1.1.2 ∈ c.C.surface) →
      IsCellRegion D' place link s (connectedComponentIn A y) →
      ¬ s ⊆ range f ∧ ∀ a b, f a ∈ s → f b ∈ s → a ≠ b → D.Adj a.1 b.1 := by
    intro y hy hS h
    obtain ⟨s', -, hs', ⟨n, hn, hnr⟩, hadj⟩ := hover y hy hS
    obtain rfl : s' = s := Subset.antisymm
      (fun u hu => let ⟨z, hz, hzu⟩ := hs'.meets_place u hu
        c.child_mem_of_mem_closure hp w₀ hmem h hzu hz)
      (fun u hu => let ⟨z, hz, hzu⟩ := h.meets_place u hu
        c.child_mem_of_mem_closure hp w₀ hmem hs' hzu hz)
    exact ⟨fun h => hnr (h hn), hadj⟩
  refine existsUnique_of_exists_of_unique ?_ ?_
  · by_cases hr : s ⊆ range f
    · have ht : IsCell D (Subtype.val '' (f ⁻¹' s)) := by
        rcases IsCell.of_subset_range f hs hr with
          ⟨a, b, d, hab, hbd, hda, he⟩ | ⟨a, b, d, e, hsq, he⟩
        · exact .inl ⟨a, b, d, hab, hbd, hda, by rw [he, image_insert_eq, image_insert_eq,
            image_singleton]⟩
        · exact .inr ⟨a, b, d, e, (isSquare_map_iff (SimpleGraph.Embedding.induce _)).2 hsq,
            by rw [he, image_insert_eq, image_insert_eq, image_insert_eq, image_singleton]⟩
      obtain ⟨y, hy, -, hyC⟩ := c.exists_child_cell_of_kept st hp w₀ f hX hf hl hweb' ht
        (fun u ⟨u', _, hu⟩ => hu ▸ u'.2)
      refine ⟨_, mem_image_of_mem _ hy, ?_⟩
      rwa [preimage_image_eq _ Subtype.val_injective, image_preimage_eq_of_subset hr] at hyC
    obtain ⟨n, hn, hnr⟩ := not_subset.1 hr
    by_cases hadj : ∀ a b, f a ∈ s → f b ∈ s → a ≠ b → D.Adj a.1 b.1
    · exact hexists s hs ⟨n, hn, hnr⟩ hadj
    push Not at hadj
    obtain ⟨a, b, ha, hb, hne, hnab⟩ := hadj
    obtain ⟨e, e', hee, hse, hec, hec'⟩ := hs.exists_opposite ha hb (f.injective.ne hne)
      fun h => hnab (f.map_adj_iff.1 h)
    have hnad : D'.Adj (f a) n ∧ D'.Adj (f b) n := by
      rw [hse] at hn
      simp only [mem_insert_iff, mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl
      exacts [absurd (mem_range_self _) hnr, hec, absurd (mem_range_self _) hnr, hec']
    obtain ⟨z, hzv, hz, hza, hzb⟩ := hcross a b n hne hnab hnr hnad.1 hnad.2
    obtain ⟨y, hy, -, s₀, hs₀, hyC, ha₀, hb₀, -⟩ := c.exists_child_cell_of_arc st hp w₀ f hmem hX
      hf hl hweb' hnew face hband hsep hnadj hzv hz hne hza hzb
    refine ⟨_, mem_image_of_mem _ hy, ?_⟩
    rwa [IsCell.eq_of_encard hs hs₀ ha hb ha₀ hb₀ (f.injective.ne hne)
      (fun h => hnab (f.map_adj_iff.1 h)) (hcount a b n hne hnab hnr hnad.1 hnad.2)]
  · rintro _ _ ⟨⟨y₁, hy₁, rfl⟩, h₁⟩ ⟨⟨y₂, hy₂, rfl⟩, h₂⟩
    by_cases hS₁ : ∃ u ∈ connectedComponentIn A y₁, p u.1.1.2 ∉ c.C.surface <;>
      by_cases hS₂ : ∃ u ∈ connectedComponentIn A y₂, p u.1.1.2 ∉ c.C.surface
    · obtain ⟨u₁, hu₁, huS₁⟩ := hS₁
      obtain ⟨u₂, hu₂, huS₂⟩ := hS₂
      rw [connectedComponentIn_eq hu₁] at h₁ ⊢
      rw [connectedComponentIn_eq hu₂] at h₂ ⊢
      exact c.child_cell_component_unique st hp w₀ f hmem hX hf hl hweb' hnew hlink face hband hsep
        hnadj hs (connectedComponentIn_subset A y₁ hu₁) huS₁ (connectedComponentIn_subset A y₂ hu₂)
        huS₂ h₁ h₂
    · push Not at hS₂
      obtain ⟨u₁, hu₁, huS₁⟩ := hS₁
      obtain ⟨hr, hadj⟩ := hon y₂ hy₂ hS₂ h₂
      exact ((hoff y₁ hy₁ u₁ hu₁ huS₁ h₁).elim hr
        fun ⟨a, b, hne, hn, ha, hb⟩ => hn (hadj a b ha hb hne)).elim
    · push Not at hS₁
      obtain ⟨u₂, hu₂, huS₂⟩ := hS₂
      obtain ⟨hr, hadj⟩ := hon y₁ hy₁ hS₁ h₁
      exact ((hoff y₂ hy₂ u₂ hu₂ huS₂ h₂).elim hr
        fun ⟨a, b, hne, hn, ha, hb⟩ => hn (hadj a b ha hb hne)).elim
    · push Not at hS₁ hS₂
      exact huniq s hs _ (mem_image_of_mem _ hy₁) _ (mem_image_of_mem _ hy₂) hS₁ hS₂ h₁ h₂

end Cut

end Manifold3.Pattern

end
